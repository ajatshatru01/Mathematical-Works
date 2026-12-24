"""Strict asymmetric preemption from the sparse exchange to the 0.79 band."""
from check_sparse_exchange import sp,s,h,d,f,g,Q,shape,axes,threshold,positive_cover,unit

nodes=[
(".76339",".84720171",".09770087",".88906208"),
(".765",".83560831",".09567066",".83171706"),
(".77",".81380074",".09112580",".73731313"),
(".775",".79795655",".08737186",".67759127"),
(".78",".78448975",".08396723",".63161602"),
(".785",".77236980",".08078154",".59348392"),
(".79",".76112666",".07775394",".56054666")]


def verify():
    asym=shape("++-+","++--")
    sym=threshold(-1,Q(1,2))
    numerator=sp.Poly(sp.cancel(96*d**2*(7-3*s)*(asym-sym)),d,f,g,s,h)
    x=sp.Symbol("x")
    for start,stop in zip(nodes,nodes[1:]):
        left=list(map(Q,start)); right=list(map(Q,stop))
        assert all(0<z<1 for z in left+right)
        inputs=[sp.Poly(left[i]+(right[i]-left[i])*x,x) for i in (1,2,3,0)]
        powers=[[p**i for i in range(n+1)] for p,n in zip(inputs,numerator.degree_list()[:4])]
        output={}
        for key,coeff in numerator.terms():
            value=sp.Poly(coeff,x)
            for i,pows in zip(key[:4],powers):
                value*=pows[i]
            for (j,),entry in value.terms():
                target=(j,key[4])
                output[target]=output.get(target,0)+entry
        gap=sp.Poly.from_dict(output,(x,h))
        print(left[0],right[0],positive_cover([gap],[unit,unit]),flush=True)


if __name__=="__main__":
    verify()
