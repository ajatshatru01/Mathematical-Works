#include <algorithm>
#include <array>
#include <cmath>
#include <cfenv>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
using std::vector;
struct Split {};
struct I {
    double l,h;
    I(double x=0):l(x),h(x){}
    I(double a,double b):l(a),h(b){}
};
I outward(double a,double b){
    if (!std::isfinite(a)||!std::isfinite(b)) throw Split{};
    return I(std::nextafter(a,-INFINITY),std::nextafter(b,INFINITY));
}
I operator+(I a,I b){return outward(a.l+b.l,a.h+b.h);}
I operator-(I a){return I(-a.h,-a.l);}
I operator-(I a,I b){return a+(-b);}
I operator*(I a,I b){
    double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;
    return outward(std::min(std::min(p,q),std::min(r,s)),std::max(std::max(p,q),std::max(r,s)));
}
I operator/(I a,I b){
    if(b.l<=0&&b.h>=0) throw Split{};
    return a*outward(1/b.h,1/b.l);
}
double width(I a){return a.h-a.l;}
double mid(I a){return a.l+width(a)*0.5;}
bool intersect(I& a,I b){a=I(std::max(a.l,b.l),std::min(a.h,b.h));return a.l<=a.h;}
struct J {
    I a,b,c; // value, first derivative, second derivative (without factorial).
    J(I x=0,I y=0,I z=0):a(x),b(y),c(z){}
};
J operator+(J p,J q){return J(p.a+q.a,p.b+q.b,p.c+q.c);}
J operator*(J p,J q){return J(p.a*q.a,p.b*q.a+p.a*q.b,p.c*q.a+I(2)*p.b*q.b+p.a*q.c);}
J operator/(J p,J q){
    I a=p.a/q.a,b=(p.b-a*q.b)/q.a;
    return J(a,b,(p.c-I(2)*b*q.b-a*q.c)/q.a);
}
struct Term{std::array<int,4> powers;I coeff;};
struct Node{
    int axis=-1; I coeff; vector<Node> children;
    Node()=default;
    Node(const vector<Term>& terms,int j){
        if(terms.empty())return;
        if(j<0){if(terms.size()!=1)throw std::runtime_error("duplicate term");coeff=terms[0].coeff;return;}
        int n=0;for(const auto& t:terms)n=std::max(n,t.powers[j]);
        if(!n){*this=Node(terms,j-1);return;}
        axis=j;
        vector<vector<Term>> grouped(n+1);for(const auto& t:terms)grouped[t.powers[j]].push_back(t);
        for(auto& g:grouped)children.emplace_back(g,j-1);
    }
    template<class T>T eval(const std::array<T,4>& x)const{
        if(axis<0)return T(coeff);
        T v=children.back().eval(x);
        for(int k=int(children.size())-2;k>=0;--k)v=v*x[axis]+children[k].eval(x);
        return v;
    }
};
struct Flow{
    std::array<Node,10> p; double offset=0;
    void read(std::istream& f){
        for(auto& n:p){int count; if(!(f>>count)||count<1)throw std::runtime_error("missing polynomial");
            vector<Term> terms(count);for(auto& t:terms){for(int& i:t.powers)f>>i;
                std::string a,b; f>>a>>b;t.coeff=I(std::stod(a),std::stod(b));}
            n=Node(terms,3);}
    }
    template<class T> T ratio(int i,const std::array<T,4>& x)const{return p[i].eval(x)/p[i+1].eval(x);}
    std::array<I,2> solve(const std::array<I,4>& x,I e,I k)const{
        I a=p[2].eval(x),b=p[3].eval(x),c=p[4].eval(x),v=p[5].eval(x),det=a*v-b*c;
        return {(b*k-v*e)/det,(c*e-a*k)/det};
    }
};
// Mode 0: w=d*r. Mode 1: d=w*r. Mode 2: d=1-x. The second
// coordinate in mode 2 is w. All three charts use the physical q-fixed flow.
long leaves=0,nodes=0;
bool certify(const Flow& f,int mode,I size,I r,bool reverse=false){
    bool upper=mode==2;
    I d=upper?I(1)-size:(mode==0?size:size*r);
    I w=upper?r:(mode==0?size*r:size);
    I x=upper?I(f.offset)-size:d;
    if((!upper&&d.l>.25)||(w*(upper?size:d)).l>std::nextafter(.1,INFINITY))return true;
    I y(-.201,.551),z(-.161,.171); // centered enclosing initial exact tube
    std::array<I,4> pt={x,y,z,w};
    for(int iter=0;iter<9;++iter){
        if((w*(pt[2]+I(.5))-(upper?d:I(1)-d)).l>0)return true;
        auto ctr=pt;ctr[1]=mid(pt[1]);ctr[2]=mid(pt[2]);
        I e=f.p[0].eval(ctr),k=f.p[1].eval(ctr);
        auto step=f.solve(pt,e,k);
        double before=width(pt[1])+width(pt[2]);
        if(!intersect(pt[1],ctr[1]+step[0])||!intersect(pt[2],ctr[2]+step[1]))return true;
        if(width(pt[1])+width(pt[2])>.8*before)break;
    }
    I xd=upper?size:d,wd=upper?w:-w;
    std::array<J,4> jet={J(x,xd,upper?-size:d),J(pt[1]),J(pt[2]),J(w,wd,w)};
    auto vel=f.solve(pt,f.p[0].eval(jet).b,f.p[1].eval(jet).b);
    jet[1].b=vel[0];jet[2].b=vel[1];
    auto acc=f.solve(pt,f.p[0].eval(jet).c,f.p[1].eval(jet).c);
    jet[1].c=acc[0];jet[2].c=acc[1];
    J t=f.ratio(6,jet),m=f.ratio(8,jet);
    I slope,bend,pos,ts;
    if(upper){
        pos=I(1)/I(3)+(size*w)*(I(-25)/I(24)+size*m.a);
        ts=t.b-I(2)*t.a;
        slope=m.b-m.a;bend=m.c-m.b;
    }else{
        I w2=w*w,w3=w2*w,w4=w2*w2;
        I m0=-w2/I(48),m1=-I(3)/I(4)+w/I(12)-w4/I(128);
        I m1w=I(1)/I(12)-w3/I(32),m1ww=-I(3)*w2/I(32);
        pos=I(1)/I(3)+w*(m0+d*(m1+d*m.a));
        ts=t.a+t.b;
        I b=m.a+m.b,bd=m.b+m.c;
        if(mode==0){
            slope=r*r/I(16)-r*m1w+b;
            bend=-r*r/I(4)+I(2)*r*m1w+r*w*m1ww+bd;
        }else{
            slope=I(1)/I(16)-r*m1w+r*r*b;
            bend=-I(2)*r*m1w+r*w*m1ww+I(4)*r*r*b+r*r*bd;
        }
    }
    if(reverse)ts=-ts;
    if(pos.l<=0||ts.l<=0)return false;
    return slope.l>0||slope.h<0||(d.h<.599&&bend.h<0)||(d.l>.601&&bend.l>0);
}
void visit(const Flow& f,int mode,I size,I r,int depth){
    ++nodes;
    try{if(certify(f,mode,size,r)){++leaves;return;}}catch(const Split&){}
    if(depth==50||nodes>2500000){
        std::cerr<<std::setprecision(17)<<"unresolved "<<mode<<" "<<size.l<<" "<<size.h<<" "<<r.l<<" "<<r.h<<"\n";
        throw std::runtime_error("incomplete cover");
    }
    double sw=width(size)/(mode==0?.25:mode==1?2.5:.75);
    if(sw>=width(r)/(mode==2?3:1)){
        double m=mid(size);visit(f,mode,I(size.l,m),r,depth+1);visit(f,mode,I(m,size.h),r,depth+1);
    }else{
        double m=mid(r);visit(f,mode,size,I(r.l,m),depth+1);visit(f,mode,size,I(m,r.h),depth+1);
    }
}
int main(int argc,char** argv){
    static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
    if(argc<2||std::fegetround()!=FE_TONEAREST)return 2;
    std::ifstream in(argv[1]);Flow f[7];for(int i=0;i<7;++i){f[i].read(in);if(i)f[i].offset=(2*i-1)/16.0;}
    if(!certify(f[0],0,I(.125),I(.5))||certify(f[0],0,I(.125),I(.5),true))
        throw std::runtime_error("false-control failure");
    std::cout<<"rejected reversed interference derivative on certified physical root"<<std::endl;
    for(int mode=0;mode<3;mode++){
        if(argc>2&&std::stoi(argv[2])!=mode)continue;
        leaves=nodes=0;
        if(mode==2){for(int i=0;i<6;++i){visit(f[i+1],mode,I(i/8.0,(i+1)/8.0),I(0,3),0);std::cout<<"upper panel "<<i<<" cumulative leaves "<<leaves<<std::endl;}}
        else visit(f[0],mode,I(0,mode==0?.25:2.5),I(0,1),0);
        std::cout<<"certified chart "<<mode<<" leaves "<<leaves<<std::endl;
    }
}
