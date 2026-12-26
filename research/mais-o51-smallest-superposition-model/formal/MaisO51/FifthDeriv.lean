import MaisO51.FifthShape

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def fiveValue (d h m : ℝ) :=
  (-16*d^6*h^8 + -128*d^5*h^4 + 480*d^4*h^5 + -288*d^4*h^4 + -2400*d^4*m + 640*d^4 + 1200*d^3*h^4*m + -768*d^3*h^4 + 1920*d^3*h + -1152*d^3 + 1200*d^2*h^3*m + -448*d^2*h^3 + -22500*d^2*h^2*m + 4800*d^2*h^2 + 27000*d^2*h*m + -5760*d^2*h + -13125*d^2*m + 2324*d^2 + 18000*d*h*m + -1920*d*h + -10800*d*m + 1152*d + -6000*m + 640) / 5625

def fiveD (d h m : ℝ) :=
  (-96*d^5*h^8 + -640*d^4*h^4 + 1920*d^3*h^5 + -1152*d^3*h^4 + -9600*d^3*m + 2560*d^3 + 3600*d^2*h^4*m + -2304*d^2*h^4 + 5760*d^2*h + -3456*d^2 + 2400*d*h^3*m + -896*d*h^3 + -45000*d*h^2*m + 9600*d*h^2 + 54000*d*h*m + -11520*d*h + -26250*d*m + 4648*d + 18000*h*m + -1920*h + -10800*m + 1152) / 5625

def fiveH (d h m : ℝ) :=
  (-128*d^6*h^7 + -512*d^5*h^3 + 2400*d^4*h^4 + -1152*d^4*h^3 + 4800*d^3*h^3*m + -3072*d^3*h^3 + 1920*d^3 + 3600*d^2*h^2*m + -1344*d^2*h^2 + -45000*d^2*h*m + 9600*d^2*h + 27000*d^2*m + -5760*d^2 + 18000*d*m + -1920*d) / 5625

def fiveXX (d h m : ℝ) :=
  (-480*d^4*h^8 + -2560*d^3*h^4 + 5760*d^2*h^5 + -3456*d^2*h^4 + -28800*d^2*m + 7680*d^2 + 7200*d*h^4*m + -4608*d*h^4 + 11520*d*h + -6912*d + 2400*h^3*m + -896*h^3 + -45000*h^2*m + 9600*h^2 + 54000*h*m + -11520*h + -26250*m + 4648) / 5625

def fiveYY (d h m : ℝ) :=
  (-896*d^6*h^6 + -1536*d^5*h^2 + 9600*d^4*h^3 + -3456*d^4*h^2 + 14400*d^3*h^2*m + -9216*d^3*h^2 + 7200*d^2*h*m + -2688*d^2*h + -45000*d^2*m + 9600*d^2) / 5625

def fiveXY (d h m : ℝ) :=
  (-768*d^5*h^7 + -2560*d^4*h^3 + 9600*d^3*h^4 + -4608*d^3*h^3 + 14400*d^2*h^3*m + -9216*d^2*h^3 + 5760*d^2 + 7200*d*h^2*m + -2688*d*h^2 + -90000*d*h*m + 19200*d*h + 54000*d*m + -11520*d + 18000*m + -1920) / 5625

theorem five_eq {d : ℝ} (hd : 0 < d) (h m : ℝ) : fifthF d h m = fiveValue d h m := by
  norm_num [fifthF,fifthR,fifthA0,fifthB0,chartA,chartB,commonA,commonB,
    affineA,affineB,rowVariance,offset,fiveValue]
  field_simp
  ring

theorem fiveValue_deriv {d h : ℝ → ℝ} {t u v : ℝ}
    (hd : HasDerivAt d u t) (hh : HasDerivAt h v t) (m : ℝ) :
    HasDerivAt (fun x => fiveValue (d x) (h x) m)
      (fiveD (d t) (h t) m*u+fiveH (d t) (h t) m*v) t := by
  unfold fiveValue fiveD fiveH
  convert ((((((((((((((((((((((((((hasDerivAt_const t (-16 : ℝ)).mul (hd.pow 6)).mul (hh.pow 8)).add
      (((hasDerivAt_const t (-128 : ℝ)).mul (hd.pow 5)).mul (hh.pow 4))).add
      (((hasDerivAt_const t (480 : ℝ)).mul (hd.pow 4)).mul (hh.pow 5))).add
      (((hasDerivAt_const t (-288 : ℝ)).mul (hd.pow 4)).mul (hh.pow 4))).add
      (((hasDerivAt_const t (-2400 : ℝ)).mul (hd.pow 4)).mul (hasDerivAt_const t m))).add
      ((hasDerivAt_const t (640 : ℝ)).mul (hd.pow 4))).add
      ((((hasDerivAt_const t (1200 : ℝ)).mul (hd.pow 3)).mul (hh.pow 4)).mul (hasDerivAt_const t m))).add
      (((hasDerivAt_const t (-768 : ℝ)).mul (hd.pow 3)).mul (hh.pow 4))).add
      (((hasDerivAt_const t (1920 : ℝ)).mul (hd.pow 3)).mul hh)).add
      ((hasDerivAt_const t (-1152 : ℝ)).mul (hd.pow 3))).add
      ((((hasDerivAt_const t (1200 : ℝ)).mul (hd.pow 2)).mul (hh.pow 3)).mul (hasDerivAt_const t m))).add
      (((hasDerivAt_const t (-448 : ℝ)).mul (hd.pow 2)).mul (hh.pow 3))).add
      ((((hasDerivAt_const t (-22500 : ℝ)).mul (hd.pow 2)).mul (hh.pow 2)).mul (hasDerivAt_const t m))).add
      (((hasDerivAt_const t (4800 : ℝ)).mul (hd.pow 2)).mul (hh.pow 2))).add
      ((((hasDerivAt_const t (27000 : ℝ)).mul (hd.pow 2)).mul hh).mul (hasDerivAt_const t m))).add
      (((hasDerivAt_const t (-5760 : ℝ)).mul (hd.pow 2)).mul hh)).add
      (((hasDerivAt_const t (-13125 : ℝ)).mul (hd.pow 2)).mul (hasDerivAt_const t m))).add
      ((hasDerivAt_const t (2324 : ℝ)).mul (hd.pow 2))).add
      ((((hasDerivAt_const t (18000 : ℝ)).mul hd).mul hh).mul (hasDerivAt_const t m))).add
      (((hasDerivAt_const t (-1920 : ℝ)).mul hd).mul hh)).add
      (((hasDerivAt_const t (-10800 : ℝ)).mul hd).mul (hasDerivAt_const t m))).add
      ((hasDerivAt_const t (1152 : ℝ)).mul hd)).add
      ((hasDerivAt_const t (-6000 : ℝ)).mul (hasDerivAt_const t m))).add
      (hasDerivAt_const t (640 : ℝ))).div_const 5625 using 1
  all_goals ring

theorem fiveD_deriv {d h : ℝ → ℝ} {t u v : ℝ}
    (hd : HasDerivAt d u t) (hh : HasDerivAt h v t) (m : ℝ) :
    HasDerivAt (fun x => fiveD (d x) (h x) m)
      (fiveXX (d t) (h t) m*u+fiveXY (d t) (h t) m*v) t := by
  unfold fiveD fiveXX fiveXY
  convert ((((((((((((((((((((((((hasDerivAt_const t (-96 : ℝ)).mul (hd.pow 5)).mul (hh.pow 8)).add
      (((hasDerivAt_const t (-640 : ℝ)).mul (hd.pow 4)).mul (hh.pow 4))).add
      (((hasDerivAt_const t (1920 : ℝ)).mul (hd.pow 3)).mul (hh.pow 5))).add
      (((hasDerivAt_const t (-1152 : ℝ)).mul (hd.pow 3)).mul (hh.pow 4))).add
      (((hasDerivAt_const t (-9600 : ℝ)).mul (hd.pow 3)).mul (hasDerivAt_const t m))).add
      ((hasDerivAt_const t (2560 : ℝ)).mul (hd.pow 3))).add
      ((((hasDerivAt_const t (3600 : ℝ)).mul (hd.pow 2)).mul (hh.pow 4)).mul (hasDerivAt_const t m))).add
      (((hasDerivAt_const t (-2304 : ℝ)).mul (hd.pow 2)).mul (hh.pow 4))).add
      (((hasDerivAt_const t (5760 : ℝ)).mul (hd.pow 2)).mul hh)).add
      ((hasDerivAt_const t (-3456 : ℝ)).mul (hd.pow 2))).add
      ((((hasDerivAt_const t (2400 : ℝ)).mul hd).mul (hh.pow 3)).mul (hasDerivAt_const t m))).add
      (((hasDerivAt_const t (-896 : ℝ)).mul hd).mul (hh.pow 3))).add
      ((((hasDerivAt_const t (-45000 : ℝ)).mul hd).mul (hh.pow 2)).mul (hasDerivAt_const t m))).add
      (((hasDerivAt_const t (9600 : ℝ)).mul hd).mul (hh.pow 2))).add
      ((((hasDerivAt_const t (54000 : ℝ)).mul hd).mul hh).mul (hasDerivAt_const t m))).add
      (((hasDerivAt_const t (-11520 : ℝ)).mul hd).mul hh)).add
      (((hasDerivAt_const t (-26250 : ℝ)).mul hd).mul (hasDerivAt_const t m))).add
      ((hasDerivAt_const t (4648 : ℝ)).mul hd)).add
      (((hasDerivAt_const t (18000 : ℝ)).mul hh).mul (hasDerivAt_const t m))).add
      ((hasDerivAt_const t (-1920 : ℝ)).mul hh)).add
      ((hasDerivAt_const t (-10800 : ℝ)).mul (hasDerivAt_const t m))).add
      (hasDerivAt_const t (1152 : ℝ))).div_const 5625 using 1
  all_goals ring

theorem fiveH_deriv {d h : ℝ → ℝ} {t u v : ℝ}
    (hd : HasDerivAt d u t) (hh : HasDerivAt h v t) (m : ℝ) :
    HasDerivAt (fun x => fiveH (d x) (h x) m)
      (fiveXY (d t) (h t) m*u+fiveYY (d t) (h t) m*v) t := by
  unfold fiveH fiveXY fiveYY
  convert (((((((((((((((((hasDerivAt_const t (-128 : ℝ)).mul (hd.pow 6)).mul (hh.pow 7)).add
      (((hasDerivAt_const t (-512 : ℝ)).mul (hd.pow 5)).mul (hh.pow 3))).add
      (((hasDerivAt_const t (2400 : ℝ)).mul (hd.pow 4)).mul (hh.pow 4))).add
      (((hasDerivAt_const t (-1152 : ℝ)).mul (hd.pow 4)).mul (hh.pow 3))).add
      ((((hasDerivAt_const t (4800 : ℝ)).mul (hd.pow 3)).mul (hh.pow 3)).mul (hasDerivAt_const t m))).add
      (((hasDerivAt_const t (-3072 : ℝ)).mul (hd.pow 3)).mul (hh.pow 3))).add
      ((hasDerivAt_const t (1920 : ℝ)).mul (hd.pow 3))).add
      ((((hasDerivAt_const t (3600 : ℝ)).mul (hd.pow 2)).mul (hh.pow 2)).mul (hasDerivAt_const t m))).add
      (((hasDerivAt_const t (-1344 : ℝ)).mul (hd.pow 2)).mul (hh.pow 2))).add
      ((((hasDerivAt_const t (-45000 : ℝ)).mul (hd.pow 2)).mul hh).mul (hasDerivAt_const t m))).add
      (((hasDerivAt_const t (9600 : ℝ)).mul (hd.pow 2)).mul hh)).add
      (((hasDerivAt_const t (27000 : ℝ)).mul (hd.pow 2)).mul (hasDerivAt_const t m))).add
      ((hasDerivAt_const t (-5760 : ℝ)).mul (hd.pow 2))).add
      (((hasDerivAt_const t (18000 : ℝ)).mul hd).mul (hasDerivAt_const t m))).add
      ((hasDerivAt_const t (-1920 : ℝ)).mul hd)).div_const 5625 using 1
  all_goals ring

#print axioms fiveValue
#print axioms fiveD
#print axioms fiveH
#print axioms fiveXX
#print axioms fiveYY
#print axioms fiveXY
#print axioms five_eq
#print axioms fiveValue_deriv
#print axioms fiveD_deriv
#print axioms fiveH_deriv

end
end MaisO51
