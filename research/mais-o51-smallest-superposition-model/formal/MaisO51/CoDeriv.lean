import MaisO51.CoPolynomial
import MaisO51.ThirdDeriv

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem coValue_deriv {d h k : ℝ → ℝ} {t u v w : ℝ}
    (hd : HasDerivAt d u t) (hh : HasDerivAt h v t) (hk : HasDerivAt k w t) :
    HasDerivAt (fun x => coValue (d x) (h x) (k x))
      (coX (d t) (h t) (k t)*u+coY (d t) (h t) (k t)*v+coZ (d t) (h t) (k t)*w) t := by
  unfold coValue coX coY coZ
  have t0 := (((hasDerivAt_const t (-50000000000000000000000 : ℝ)).mul (hd.pow 6)).mul (hh.pow 8))
  have t1 := t0.add ((((hasDerivAt_const t (-90000000000000000000000 : ℝ)).mul (hd.pow 6)).mul (hh.pow 4)).mul (hk.pow 4))
  have t2 := t1.add (((hasDerivAt_const t (-40500000000000000000000 : ℝ)).mul (hd.pow 6)).mul (hk.pow 8))
  have t3 := t2.add ((((hasDerivAt_const t (2700000000000000000000000 : ℝ)).mul (hd.pow 5)).mul (hh.pow 4)).mul hk)
  have t4 := t3.add (((hasDerivAt_const t (-1800000000000000000000000 : ℝ)).mul (hd.pow 5)).mul (hh.pow 4))
  have t5 := t4.add (((hasDerivAt_const t (2430000000000000000000000 : ℝ)).mul (hd.pow 5)).mul (hk.pow 5))
  have t6 := t5.add (((hasDerivAt_const t (-3906000000000000000000000 : ℝ)).mul (hd.pow 5)).mul (hk.pow 4))
  have t7 := t6.add (((hasDerivAt_const t (-13716000000000000000000000 : ℝ)).mul (hd.pow 5)).mul (hk.pow 3))
  have t8 := t7.add (((hasDerivAt_const t (3000000000000000000000000 : ℝ)).mul (hd.pow 4)).mul (hh.pow 5))
  have t9 := t8.add (((hasDerivAt_const t (-4560000000000000000000000 : ℝ)).mul (hd.pow 4)).mul (hh.pow 4))
  have t10 := t9.add ((((hasDerivAt_const t (2700000000000000000000000 : ℝ)).mul (hd.pow 4)).mul hh).mul (hk.pow 4))
  have t11 := t10.add (((hasDerivAt_const t (-4104000000000000000000000 : ℝ)).mul (hd.pow 4)).mul (hk.pow 4))
  have t12 := t11.add (((hasDerivAt_const t (135000000000000000000000000 : ℝ)).mul (hd.pow 4)).mul (hk.pow 2))
  have t13 := t12.add (((hasDerivAt_const t (-19980000000000000000000000 : ℝ)).mul (hd.pow 4)).mul hk)
  have t14 := t13.add ((hasDerivAt_const t (6660000000000000000000000 : ℝ)).mul (hd.pow 4))
  have t15 := t14.add (((hasDerivAt_const t (-4540000000000000000000000 : ℝ)).mul (hd.pow 3)).mul (hh.pow 4))
  have t16 := t15.add ((((hasDerivAt_const t (-81000000000000000000000000 : ℝ)).mul (hd.pow 3)).mul hh).mul hk)
  have t17 := t16.add (((hasDerivAt_const t (54000000000000000000000000 : ℝ)).mul (hd.pow 3)).mul hh)
  have t18 := t17.add (((hasDerivAt_const t (-1800000000000000000000000 : ℝ)).mul (hd.pow 3)).mul (hk.pow 4))
  have t19 := t18.add (((hasDerivAt_const t (-151200000000000000000000000 : ℝ)).mul (hd.pow 3)).mul hk)
  have t20 := t19.add ((hasDerivAt_const t (-27216000000000000000000000 : ℝ)).mul (hd.pow 3))
  have t21 := t20.add (((hasDerivAt_const t (-15240000000000000000000000 : ℝ)).mul (hd.pow 2)).mul (hh.pow 3))
  have t22 := t21.add (((hasDerivAt_const t (145500000000000000000000000 : ℝ)).mul (hd.pow 2)).mul (hh.pow 2))
  have t23 := t22.add (((hasDerivAt_const t (-168000000000000000000000000 : ℝ)).mul (hd.pow 2)).mul hh)
  have t24 := t23.add (((hasDerivAt_const t (54000000000000000000000000 : ℝ)).mul (hd.pow 2)).mul hk)
  have t25 := t24.add ((hasDerivAt_const t (135715444888529328243851969 : ℝ)).mul (hd.pow 2))
  have t26 := t25.add (((hasDerivAt_const t (-16200000000000000000000000 : ℝ)).mul hd).mul hh)
  have t27 := t26.add ((hasDerivAt_const t (-30240000000000000000000000 : ℝ)).mul hd)
  have t28 := t27.add (hasDerivAt_const t (5400000000000000000000000 : ℝ))
  refine third_path_eq (t28.div_const 281250000000000000000000000) ?_
  ring

theorem coX_deriv {d h k : ℝ → ℝ} {t u v w : ℝ}
    (hd : HasDerivAt d u t) (hh : HasDerivAt h v t) (hk : HasDerivAt k w t) :
    HasDerivAt (fun x => coX (d x) (h x) (k x))
      (coXX (d t) (h t) (k t)*u+coXY (d t) (h t) (k t)*v+coXZ (d t) (h t) (k t)*w) t := by
  unfold coX coXX coXY coXZ
  have t0 := (((hasDerivAt_const t (-150000000000000000000000 : ℝ)).mul (hd.pow 5)).mul (hh.pow 8))
  have t1 := t0.add ((((hasDerivAt_const t (-270000000000000000000000 : ℝ)).mul (hd.pow 5)).mul (hh.pow 4)).mul (hk.pow 4))
  have t2 := t1.add (((hasDerivAt_const t (-121500000000000000000000 : ℝ)).mul (hd.pow 5)).mul (hk.pow 8))
  have t3 := t2.add ((((hasDerivAt_const t (6750000000000000000000000 : ℝ)).mul (hd.pow 4)).mul (hh.pow 4)).mul hk)
  have t4 := t3.add (((hasDerivAt_const t (-4500000000000000000000000 : ℝ)).mul (hd.pow 4)).mul (hh.pow 4))
  have t5 := t4.add (((hasDerivAt_const t (6075000000000000000000000 : ℝ)).mul (hd.pow 4)).mul (hk.pow 5))
  have t6 := t5.add (((hasDerivAt_const t (-9765000000000000000000000 : ℝ)).mul (hd.pow 4)).mul (hk.pow 4))
  have t7 := t6.add (((hasDerivAt_const t (-34290000000000000000000000 : ℝ)).mul (hd.pow 4)).mul (hk.pow 3))
  have t8 := t7.add (((hasDerivAt_const t (6000000000000000000000000 : ℝ)).mul (hd.pow 3)).mul (hh.pow 5))
  have t9 := t8.add (((hasDerivAt_const t (-9120000000000000000000000 : ℝ)).mul (hd.pow 3)).mul (hh.pow 4))
  have t10 := t9.add ((((hasDerivAt_const t (5400000000000000000000000 : ℝ)).mul (hd.pow 3)).mul hh).mul (hk.pow 4))
  have t11 := t10.add (((hasDerivAt_const t (-8208000000000000000000000 : ℝ)).mul (hd.pow 3)).mul (hk.pow 4))
  have t12 := t11.add (((hasDerivAt_const t (270000000000000000000000000 : ℝ)).mul (hd.pow 3)).mul (hk.pow 2))
  have t13 := t12.add (((hasDerivAt_const t (-39960000000000000000000000 : ℝ)).mul (hd.pow 3)).mul hk)
  have t14 := t13.add ((hasDerivAt_const t (13320000000000000000000000 : ℝ)).mul (hd.pow 3))
  have t15 := t14.add (((hasDerivAt_const t (-6810000000000000000000000 : ℝ)).mul (hd.pow 2)).mul (hh.pow 4))
  have t16 := t15.add ((((hasDerivAt_const t (-121500000000000000000000000 : ℝ)).mul (hd.pow 2)).mul hh).mul hk)
  have t17 := t16.add (((hasDerivAt_const t (81000000000000000000000000 : ℝ)).mul (hd.pow 2)).mul hh)
  have t18 := t17.add (((hasDerivAt_const t (-2700000000000000000000000 : ℝ)).mul (hd.pow 2)).mul (hk.pow 4))
  have t19 := t18.add (((hasDerivAt_const t (-226800000000000000000000000 : ℝ)).mul (hd.pow 2)).mul hk)
  have t20 := t19.add ((hasDerivAt_const t (-40824000000000000000000000 : ℝ)).mul (hd.pow 2))
  have t21 := t20.add (((hasDerivAt_const t (-15240000000000000000000000 : ℝ)).mul hd).mul (hh.pow 3))
  have t22 := t21.add (((hasDerivAt_const t (145500000000000000000000000 : ℝ)).mul hd).mul (hh.pow 2))
  have t23 := t22.add (((hasDerivAt_const t (-168000000000000000000000000 : ℝ)).mul hd).mul hh)
  have t24 := t23.add (((hasDerivAt_const t (54000000000000000000000000 : ℝ)).mul hd).mul hk)
  have t25 := t24.add ((hasDerivAt_const t (135715444888529328243851969 : ℝ)).mul hd)
  have t26 := t25.add ((hasDerivAt_const t (-8100000000000000000000000 : ℝ)).mul hh)
  have t27 := t26.add (hasDerivAt_const t (-15120000000000000000000000 : ℝ))
  refine third_path_eq (t27.div_const 140625000000000000000000000) ?_
  ring

theorem coY_deriv {d h k : ℝ → ℝ} {t u v w : ℝ}
    (hd : HasDerivAt d u t) (hh : HasDerivAt h v t) (hk : HasDerivAt k w t) :
    HasDerivAt (fun x => coY (d x) (h x) (k x))
      (coXY (d t) (h t) (k t)*u+coYY (d t) (h t) (k t)*v+coYZ (d t) (h t) (k t)*w) t := by
  unfold coY coXY coYY coYZ
  have t0 := (((hasDerivAt_const t (-40 : ℝ)).mul (hd.pow 6)).mul (hh.pow 7))
  have t1 := t0.add ((((hasDerivAt_const t (-36 : ℝ)).mul (hd.pow 6)).mul (hh.pow 3)).mul (hk.pow 4))
  have t2 := t1.add ((((hasDerivAt_const t (1080 : ℝ)).mul (hd.pow 5)).mul (hh.pow 3)).mul hk)
  have t3 := t2.add (((hasDerivAt_const t (-720 : ℝ)).mul (hd.pow 5)).mul (hh.pow 3))
  have t4 := t3.add (((hasDerivAt_const t (1500 : ℝ)).mul (hd.pow 4)).mul (hh.pow 4))
  have t5 := t4.add (((hasDerivAt_const t (-1824 : ℝ)).mul (hd.pow 4)).mul (hh.pow 3))
  have t6 := t5.add (((hasDerivAt_const t (270 : ℝ)).mul (hd.pow 4)).mul (hk.pow 4))
  have t7 := t6.add (((hasDerivAt_const t (-1816 : ℝ)).mul (hd.pow 3)).mul (hh.pow 3))
  have t8 := t7.add (((hasDerivAt_const t (-8100 : ℝ)).mul (hd.pow 3)).mul hk)
  have t9 := t8.add ((hasDerivAt_const t (5400 : ℝ)).mul (hd.pow 3))
  have t10 := t9.add (((hasDerivAt_const t (-4572 : ℝ)).mul (hd.pow 2)).mul (hh.pow 2))
  have t11 := t10.add (((hasDerivAt_const t (29100 : ℝ)).mul (hd.pow 2)).mul hh)
  have t12 := t11.add ((hasDerivAt_const t (-16800 : ℝ)).mul (hd.pow 2))
  have t13 := t12.add ((hasDerivAt_const t (-1620 : ℝ)).mul hd)
  refine third_path_eq (t13.div_const 28125) ?_
  ring

theorem coZ_deriv {d h k : ℝ → ℝ} {t u v w : ℝ}
    (hd : HasDerivAt d u t) (hh : HasDerivAt h v t) (hk : HasDerivAt k w t) :
    HasDerivAt (fun x => coZ (d x) (h x) (k x))
      (coXZ (d t) (h t) (k t)*u+coYZ (d t) (h t) (k t)*v+coZZ (d t) (h t) (k t)*w) t := by
  unfold coZ coXZ coYZ coZZ
  have t0 := ((((hasDerivAt_const t (-20 : ℝ)).mul (hd.pow 6)).mul (hh.pow 4)).mul (hk.pow 3))
  have t1 := t0.add (((hasDerivAt_const t (-18 : ℝ)).mul (hd.pow 6)).mul (hk.pow 7))
  have t2 := t1.add (((hasDerivAt_const t (150 : ℝ)).mul (hd.pow 5)).mul (hh.pow 4))
  have t3 := t2.add (((hasDerivAt_const t (675 : ℝ)).mul (hd.pow 5)).mul (hk.pow 4))
  have t4 := t3.add (((hasDerivAt_const t (-868 : ℝ)).mul (hd.pow 5)).mul (hk.pow 3))
  have t5 := t4.add (((hasDerivAt_const t (-2286 : ℝ)).mul (hd.pow 5)).mul (hk.pow 2))
  have t6 := t5.add ((((hasDerivAt_const t (600 : ℝ)).mul (hd.pow 4)).mul hh).mul (hk.pow 3))
  have t7 := t6.add (((hasDerivAt_const t (-912 : ℝ)).mul (hd.pow 4)).mul (hk.pow 3))
  have t8 := t7.add (((hasDerivAt_const t (15000 : ℝ)).mul (hd.pow 4)).mul hk)
  have t9 := t8.add ((hasDerivAt_const t (-1110 : ℝ)).mul (hd.pow 4))
  have t10 := t9.add (((hasDerivAt_const t (-4500 : ℝ)).mul (hd.pow 3)).mul hh)
  have t11 := t10.add (((hasDerivAt_const t (-400 : ℝ)).mul (hd.pow 3)).mul (hk.pow 3))
  have t12 := t11.add ((hasDerivAt_const t (-8400 : ℝ)).mul (hd.pow 3))
  have t13 := t12.add ((hasDerivAt_const t (3000 : ℝ)).mul (hd.pow 2))
  refine third_path_eq (t13.div_const 15625) ?_
  ring

#print axioms coValue_deriv
#print axioms coX_deriv
#print axioms coY_deriv
#print axioms coZ_deriv

end
end MaisO51
