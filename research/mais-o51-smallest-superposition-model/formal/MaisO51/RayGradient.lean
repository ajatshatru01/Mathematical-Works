import MaisO51.RayPolynomial

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem rhN_deriv {d h k : ℝ → ℝ} {t u v w : ℝ}
    (hd : HasDerivAt d u t) (hh : HasDerivAt h v t) (hk : HasDerivAt k w t)
    (he : 0 < d t) (m : ℝ) :
    HasDerivAt (fun x => rhN (d x) (h x) (k x) m/(d x)^2)
      ((rhX (d t) (h t) (k t) m*u+rhY (d t) (h t) (k t) m*v+rhZ (d t) (h t) (k t) m*w)/(d t)^3) t := by
  unfold rhN rhX rhY rhZ
  have t0 := (((hasDerivAt_const t (-100 : ℝ)).mul (hd.pow 6)).mul (hh.pow 8))
  have t1 := t0.add ((((hasDerivAt_const t (-180 : ℝ)).mul (hd.pow 6)).mul (hh.pow 4)).mul (hk.pow 4))
  have t2 := t1.add (((hasDerivAt_const t (-81 : ℝ)).mul (hd.pow 6)).mul (hk.pow 8))
  have t3 := t2.add ((((hasDerivAt_const t (5400 : ℝ)).mul (hd.pow 5)).mul (hh.pow 4)).mul hk)
  have t4 := t3.add (((hasDerivAt_const t (-3600 : ℝ)).mul (hd.pow 5)).mul (hh.pow 4))
  have t5 := t4.add (((hasDerivAt_const t (4860 : ℝ)).mul (hd.pow 5)).mul (hk.pow 5))
  have t6 := t5.add ((((hasDerivAt_const t (-27000 : ℝ)).mul (hd.pow 5)).mul (hk.pow 4)).mul (hasDerivAt_const t m))
  have t7 := t6.add (((hasDerivAt_const t (-3240 : ℝ)).mul (hd.pow 5)).mul (hk.pow 4))
  have t8 := t7.add ((((hasDerivAt_const t (-162000 : ℝ)).mul (hd.pow 5)).mul (hk.pow 3)).mul (hasDerivAt_const t m))
  have t9 := t8.add (((hasDerivAt_const t (6000 : ℝ)).mul (hd.pow 4)).mul (hh.pow 5))
  have t10 := t9.add (((hasDerivAt_const t (-9120 : ℝ)).mul (hd.pow 4)).mul (hh.pow 4))
  have t11 := t10.add ((((hasDerivAt_const t (5400 : ℝ)).mul (hd.pow 4)).mul hh).mul (hk.pow 4))
  have t12 := t11.add (((hasDerivAt_const t (-8208 : ℝ)).mul (hd.pow 4)).mul (hk.pow 4))
  have t13 := t12.add ((((hasDerivAt_const t (2025000 : ℝ)).mul (hd.pow 4)).mul (hk.pow 2)).mul (hasDerivAt_const t m))
  have t14 := t13.add (((hasDerivAt_const t (-72900 : ℝ)).mul (hd.pow 4)).mul (hk.pow 2))
  have t15 := t14.add ((((hasDerivAt_const t (-810000 : ℝ)).mul (hd.pow 4)).mul hk).mul (hasDerivAt_const t m))
  have t16 := t15.add (((hasDerivAt_const t (97200 : ℝ)).mul (hd.pow 4)).mul hk)
  have t17 := t16.add (((hasDerivAt_const t (270000 : ℝ)).mul (hd.pow 4)).mul (hasDerivAt_const t m))
  have t18 := t17.add ((hasDerivAt_const t (-32400 : ℝ)).mul (hd.pow 4))
  have t19 := t18.add ((((hasDerivAt_const t (-30000 : ℝ)).mul (hd.pow 3)).mul (hh.pow 4)).mul (hasDerivAt_const t m))
  have t20 := t19.add (((hasDerivAt_const t (-4000 : ℝ)).mul (hd.pow 3)).mul (hh.pow 4))
  have t21 := t20.add ((((hasDerivAt_const t (-162000 : ℝ)).mul (hd.pow 3)).mul hh).mul hk)
  have t22 := t21.add (((hasDerivAt_const t (108000 : ℝ)).mul (hd.pow 3)).mul hh)
  have t23 := t22.add (((hasDerivAt_const t (-3600 : ℝ)).mul (hd.pow 3)).mul (hk.pow 4))
  have t24 := t23.add ((((hasDerivAt_const t (-3240000 : ℝ)).mul (hd.pow 3)).mul hk).mul (hasDerivAt_const t m))
  have t25 := t24.add (((hasDerivAt_const t (246240 : ℝ)).mul (hd.pow 3)).mul hk)
  have t26 := t25.add (((hasDerivAt_const t (648000 : ℝ)).mul (hd.pow 3)).mul (hasDerivAt_const t m))
  have t27 := t26.add ((hasDerivAt_const t (-164160 : ℝ)).mul (hd.pow 3))
  have t28 := t27.add ((((hasDerivAt_const t (-180000 : ℝ)).mul (hd.pow 2)).mul (hh.pow 3)).mul (hasDerivAt_const t m))
  have t29 := t28.add ((((hasDerivAt_const t (2250000 : ℝ)).mul (hd.pow 2)).mul (hh.pow 2)).mul (hasDerivAt_const t m))
  have t30 := t29.add (((hasDerivAt_const t (-90000 : ℝ)).mul (hd.pow 2)).mul (hh.pow 2))
  have t31 := t30.add ((((hasDerivAt_const t (-3600000 : ℝ)).mul (hd.pow 2)).mul hh).mul (hasDerivAt_const t m))
  have t32 := t31.add (((hasDerivAt_const t (273600 : ℝ)).mul (hd.pow 2)).mul hh)
  have t33 := t32.add (((hasDerivAt_const t (108000 : ℝ)).mul (hd.pow 2)).mul hk)
  have t34 := t33.add (((hasDerivAt_const t (3135000 : ℝ)).mul (hd.pow 2)).mul (hasDerivAt_const t m))
  have t35 := t34.add ((hasDerivAt_const t (-279936 : ℝ)).mul (hd.pow 2))
  have t36 := t35.add ((((hasDerivAt_const t (-900000 : ℝ)).mul hd).mul hh).mul (hasDerivAt_const t m))
  have t37 := t36.add (((hasDerivAt_const t (120000 : ℝ)).mul hd).mul hh)
  have t38 := t37.add (((hasDerivAt_const t (720000 : ℝ)).mul hd).mul (hasDerivAt_const t m))
  have t39 := t38.add ((hasDerivAt_const t (-182400 : ℝ)).mul hd)
  have t40 := t39.add ((hasDerivAt_const t (300000 : ℝ)).mul (hasDerivAt_const t m))
  have t41 := t40.add (hasDerivAt_const t (-40000 : ℝ))
  refine third_path_eq ((t41.div_const 562500).div (hd.pow 2) (by positivity)) ?_
  field_simp
  ring

theorem rhX_deriv {d h k : ℝ → ℝ} {t u v w : ℝ}
    (hd : HasDerivAt d u t) (hh : HasDerivAt h v t) (hk : HasDerivAt k w t)
    (he : 0 < d t) (m : ℝ) :
    HasDerivAt (fun x => rhX (d x) (h x) (k x) m/(d x)^3)
      ((rhXX (d t) (h t) (k t) m*u+rhXY (d t) (h t) (k t) m*v+rhXZ (d t) (h t) (k t) m*w)/(d t)^4) t := by
  unfold rhX rhXX rhXY rhXZ
  have t0 := (((hasDerivAt_const t (-100 : ℝ)).mul (hd.pow 6)).mul (hh.pow 8))
  have t1 := t0.add ((((hasDerivAt_const t (-180 : ℝ)).mul (hd.pow 6)).mul (hh.pow 4)).mul (hk.pow 4))
  have t2 := t1.add (((hasDerivAt_const t (-81 : ℝ)).mul (hd.pow 6)).mul (hk.pow 8))
  have t3 := t2.add ((((hasDerivAt_const t (4050 : ℝ)).mul (hd.pow 5)).mul (hh.pow 4)).mul hk)
  have t4 := t3.add (((hasDerivAt_const t (-2700 : ℝ)).mul (hd.pow 5)).mul (hh.pow 4))
  have t5 := t4.add (((hasDerivAt_const t (3645 : ℝ)).mul (hd.pow 5)).mul (hk.pow 5))
  have t6 := t5.add ((((hasDerivAt_const t (-20250 : ℝ)).mul (hd.pow 5)).mul (hk.pow 4)).mul (hasDerivAt_const t m))
  have t7 := t6.add (((hasDerivAt_const t (-2430 : ℝ)).mul (hd.pow 5)).mul (hk.pow 4))
  have t8 := t7.add ((((hasDerivAt_const t (-121500 : ℝ)).mul (hd.pow 5)).mul (hk.pow 3)).mul (hasDerivAt_const t m))
  have t9 := t8.add (((hasDerivAt_const t (3000 : ℝ)).mul (hd.pow 4)).mul (hh.pow 5))
  have t10 := t9.add (((hasDerivAt_const t (-4560 : ℝ)).mul (hd.pow 4)).mul (hh.pow 4))
  have t11 := t10.add ((((hasDerivAt_const t (2700 : ℝ)).mul (hd.pow 4)).mul hh).mul (hk.pow 4))
  have t12 := t11.add (((hasDerivAt_const t (-4104 : ℝ)).mul (hd.pow 4)).mul (hk.pow 4))
  have t13 := t12.add ((((hasDerivAt_const t (1012500 : ℝ)).mul (hd.pow 4)).mul (hk.pow 2)).mul (hasDerivAt_const t m))
  have t14 := t13.add (((hasDerivAt_const t (-36450 : ℝ)).mul (hd.pow 4)).mul (hk.pow 2))
  have t15 := t14.add ((((hasDerivAt_const t (-405000 : ℝ)).mul (hd.pow 4)).mul hk).mul (hasDerivAt_const t m))
  have t16 := t15.add (((hasDerivAt_const t (48600 : ℝ)).mul (hd.pow 4)).mul hk)
  have t17 := t16.add (((hasDerivAt_const t (135000 : ℝ)).mul (hd.pow 4)).mul (hasDerivAt_const t m))
  have t18 := t17.add ((hasDerivAt_const t (-16200 : ℝ)).mul (hd.pow 4))
  have t19 := t18.add ((((hasDerivAt_const t (-7500 : ℝ)).mul (hd.pow 3)).mul (hh.pow 4)).mul (hasDerivAt_const t m))
  have t20 := t19.add (((hasDerivAt_const t (-1000 : ℝ)).mul (hd.pow 3)).mul (hh.pow 4))
  have t21 := t20.add ((((hasDerivAt_const t (-40500 : ℝ)).mul (hd.pow 3)).mul hh).mul hk)
  have t22 := t21.add (((hasDerivAt_const t (27000 : ℝ)).mul (hd.pow 3)).mul hh)
  have t23 := t22.add (((hasDerivAt_const t (-900 : ℝ)).mul (hd.pow 3)).mul (hk.pow 4))
  have t24 := t23.add ((((hasDerivAt_const t (-810000 : ℝ)).mul (hd.pow 3)).mul hk).mul (hasDerivAt_const t m))
  have t25 := t24.add (((hasDerivAt_const t (61560 : ℝ)).mul (hd.pow 3)).mul hk)
  have t26 := t25.add (((hasDerivAt_const t (162000 : ℝ)).mul (hd.pow 3)).mul (hasDerivAt_const t m))
  have t27 := t26.add ((hasDerivAt_const t (-41040 : ℝ)).mul (hd.pow 3))
  have t28 := t27.add ((((hasDerivAt_const t (225000 : ℝ)).mul hd).mul hh).mul (hasDerivAt_const t m))
  have t29 := t28.add (((hasDerivAt_const t (-30000 : ℝ)).mul hd).mul hh)
  have t30 := t29.add (((hasDerivAt_const t (-180000 : ℝ)).mul hd).mul (hasDerivAt_const t m))
  have t31 := t30.add ((hasDerivAt_const t (45600 : ℝ)).mul hd)
  have t32 := t31.add ((hasDerivAt_const t (-150000 : ℝ)).mul (hasDerivAt_const t m))
  have t33 := t32.add (hasDerivAt_const t (20000 : ℝ))
  refine third_path_eq ((t33.div_const 140625).div (hd.pow 3) (by positivity)) ?_
  field_simp
  ring

theorem rhY_deriv {d h k : ℝ → ℝ} {t u v w : ℝ}
    (hd : HasDerivAt d u t) (hh : HasDerivAt h v t) (hk : HasDerivAt k w t)
    (he : 0 < d t) (m : ℝ) :
    HasDerivAt (fun x => rhY (d x) (h x) (k x) m/(d x)^3)
      ((rhXY (d t) (h t) (k t) m*u+rhYY (d t) (h t) (k t) m*v+rhYZ (d t) (h t) (k t) m*w)/(d t)^4) t := by
  unfold rhY rhXY rhYY rhYZ
  have t0 := (((hasDerivAt_const t (-40 : ℝ)).mul (hd.pow 7)).mul (hh.pow 7))
  have t1 := t0.add ((((hasDerivAt_const t (-36 : ℝ)).mul (hd.pow 7)).mul (hh.pow 3)).mul (hk.pow 4))
  have t2 := t1.add ((((hasDerivAt_const t (1080 : ℝ)).mul (hd.pow 6)).mul (hh.pow 3)).mul hk)
  have t3 := t2.add (((hasDerivAt_const t (-720 : ℝ)).mul (hd.pow 6)).mul (hh.pow 3))
  have t4 := t3.add (((hasDerivAt_const t (1500 : ℝ)).mul (hd.pow 5)).mul (hh.pow 4))
  have t5 := t4.add (((hasDerivAt_const t (-1824 : ℝ)).mul (hd.pow 5)).mul (hh.pow 3))
  have t6 := t5.add (((hasDerivAt_const t (270 : ℝ)).mul (hd.pow 5)).mul (hk.pow 4))
  have t7 := t6.add ((((hasDerivAt_const t (-6000 : ℝ)).mul (hd.pow 4)).mul (hh.pow 3)).mul (hasDerivAt_const t m))
  have t8 := t7.add (((hasDerivAt_const t (-800 : ℝ)).mul (hd.pow 4)).mul (hh.pow 3))
  have t9 := t8.add (((hasDerivAt_const t (-8100 : ℝ)).mul (hd.pow 4)).mul hk)
  have t10 := t9.add ((hasDerivAt_const t (5400 : ℝ)).mul (hd.pow 4))
  have t11 := t10.add ((((hasDerivAt_const t (-27000 : ℝ)).mul (hd.pow 3)).mul (hh.pow 2)).mul (hasDerivAt_const t m))
  have t12 := t11.add ((((hasDerivAt_const t (225000 : ℝ)).mul (hd.pow 3)).mul hh).mul (hasDerivAt_const t m))
  have t13 := t12.add (((hasDerivAt_const t (-9000 : ℝ)).mul (hd.pow 3)).mul hh)
  have t14 := t13.add (((hasDerivAt_const t (-180000 : ℝ)).mul (hd.pow 3)).mul (hasDerivAt_const t m))
  have t15 := t14.add ((hasDerivAt_const t (13680 : ℝ)).mul (hd.pow 3))
  have t16 := t15.add (((hasDerivAt_const t (-45000 : ℝ)).mul (hd.pow 2)).mul (hasDerivAt_const t m))
  have t17 := t16.add ((hasDerivAt_const t (6000 : ℝ)).mul (hd.pow 2))
  refine third_path_eq ((t17.div_const 28125).div (hd.pow 3) (by positivity)) ?_
  field_simp
  ring

theorem rhZ_deriv {d h k : ℝ → ℝ} {t u v w : ℝ}
    (hd : HasDerivAt d u t) (hh : HasDerivAt h v t) (hk : HasDerivAt k w t)
    (he : 0 < d t) (m : ℝ) :
    HasDerivAt (fun x => rhZ (d x) (h x) (k x) m/(d x)^3)
      ((rhXZ (d t) (h t) (k t) m*u+rhYZ (d t) (h t) (k t) m*v+rhZZ (d t) (h t) (k t) m*w)/(d t)^4) t := by
  unfold rhZ rhXZ rhYZ rhZZ
  have t0 := ((((hasDerivAt_const t (-20 : ℝ)).mul (hd.pow 7)).mul (hh.pow 4)).mul (hk.pow 3))
  have t1 := t0.add (((hasDerivAt_const t (-18 : ℝ)).mul (hd.pow 7)).mul (hk.pow 7))
  have t2 := t1.add (((hasDerivAt_const t (150 : ℝ)).mul (hd.pow 6)).mul (hh.pow 4))
  have t3 := t2.add (((hasDerivAt_const t (675 : ℝ)).mul (hd.pow 6)).mul (hk.pow 4))
  have t4 := t3.add ((((hasDerivAt_const t (-3000 : ℝ)).mul (hd.pow 6)).mul (hk.pow 3)).mul (hasDerivAt_const t m))
  have t5 := t4.add (((hasDerivAt_const t (-360 : ℝ)).mul (hd.pow 6)).mul (hk.pow 3))
  have t6 := t5.add ((((hasDerivAt_const t (-13500 : ℝ)).mul (hd.pow 6)).mul (hk.pow 2)).mul (hasDerivAt_const t m))
  have t7 := t6.add ((((hasDerivAt_const t (600 : ℝ)).mul (hd.pow 5)).mul hh).mul (hk.pow 3))
  have t8 := t7.add (((hasDerivAt_const t (-912 : ℝ)).mul (hd.pow 5)).mul (hk.pow 3))
  have t9 := t8.add ((((hasDerivAt_const t (112500 : ℝ)).mul (hd.pow 5)).mul hk).mul (hasDerivAt_const t m))
  have t10 := t9.add (((hasDerivAt_const t (-4050 : ℝ)).mul (hd.pow 5)).mul hk)
  have t11 := t10.add (((hasDerivAt_const t (-22500 : ℝ)).mul (hd.pow 5)).mul (hasDerivAt_const t m))
  have t12 := t11.add ((hasDerivAt_const t (2700 : ℝ)).mul (hd.pow 5))
  have t13 := t12.add (((hasDerivAt_const t (-4500 : ℝ)).mul (hd.pow 4)).mul hh)
  have t14 := t13.add (((hasDerivAt_const t (-400 : ℝ)).mul (hd.pow 4)).mul (hk.pow 3))
  have t15 := t14.add (((hasDerivAt_const t (-90000 : ℝ)).mul (hd.pow 4)).mul (hasDerivAt_const t m))
  have t16 := t15.add ((hasDerivAt_const t (6840 : ℝ)).mul (hd.pow 4))
  have t17 := t16.add ((hasDerivAt_const t (3000 : ℝ)).mul (hd.pow 3))
  refine third_path_eq ((t17.div_const 15625).div (hd.pow 3) (by positivity)) ?_
  field_simp
  ring

#print axioms rhN_deriv
#print axioms rhX_deriv
#print axioms rhY_deriv
#print axioms rhZ_deriv

end
end MaisO51
