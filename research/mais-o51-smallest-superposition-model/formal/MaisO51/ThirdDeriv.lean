import MaisO51.ThirdPolynomial

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096


theorem third_path_eq {f : ℝ → ℝ} {a b t : ℝ}
    (h : HasDerivAt f a t) (e : b = a) : HasDerivAt f b t := e.symm ▸ h

theorem thirdValue_deriv {d h k : ℝ → ℝ} {t u v w : ℝ}
    (hd : HasDerivAt d u t) (hh : HasDerivAt h v t) (hk : HasDerivAt k w t) (m : ℝ) :
    HasDerivAt (fun x => thirdValue (d x) (h x) (k x) m)
      (thirdX (d t) (h t) (k t) m*u+thirdY (d t) (h t) (k t) m*v+
        thirdZ (d t) (h t) (k t) m*w) t := by
  unfold thirdValue thirdX thirdY thirdZ
  have t0 := (((hasDerivAt_const t (-125000 : ℝ)).mul (hd.pow 6)).mul (hh.pow 8))
  have t1 := t0.add ((((hasDerivAt_const t (-250000 : ℝ)).mul (hd.pow 6)).mul (hh.pow 4)).mul (hk.pow 4))
  have t2 := t1.add (((hasDerivAt_const t (-125000 : ℝ)).mul (hd.pow 6)).mul (hk.pow 8))
  have t3 := t2.add ((((hasDerivAt_const t (4500000 : ℝ)).mul (hd.pow 5)).mul (hh.pow 4)).mul hk)
  have t4 := t3.add (((hasDerivAt_const t (-3000000 : ℝ)).mul (hd.pow 5)).mul (hh.pow 4))
  have t5 := t4.add (((hasDerivAt_const t (4500000 : ℝ)).mul (hd.pow 5)).mul (hk.pow 5))
  have t6 := t5.add ((((hasDerivAt_const t (13500000 : ℝ)).mul (hd.pow 5)).mul (hk.pow 4)).mul (hasDerivAt_const t m))
  have t7 := t6.add (((hasDerivAt_const t (-9000000 : ℝ)).mul (hd.pow 5)).mul (hk.pow 4))
  have t8 := t7.add ((((hasDerivAt_const t (27000000 : ℝ)).mul (hd.pow 5)).mul (hk.pow 3)).mul (hasDerivAt_const t m))
  have t9 := t8.add (((hasDerivAt_const t (-12000000 : ℝ)).mul (hd.pow 5)).mul (hk.pow 3))
  have t10 := t9.add (((hasDerivAt_const t (4500000 : ℝ)).mul (hd.pow 4)).mul (hh.pow 5))
  have t11 := t10.add (((hasDerivAt_const t (-6000000 : ℝ)).mul (hd.pow 4)).mul (hh.pow 4))
  have t12 := t11.add ((((hasDerivAt_const t (4500000 : ℝ)).mul (hd.pow 4)).mul hh).mul (hk.pow 4))
  have t13 := t12.add (((hasDerivAt_const t (-6000000 : ℝ)).mul (hd.pow 4)).mul (hk.pow 4))
  have t14 := t13.add ((((hasDerivAt_const t (-364500000 : ℝ)).mul (hd.pow 4)).mul (hk.pow 2)).mul (hasDerivAt_const t m))
  have t15 := t14.add (((hasDerivAt_const t (121500000 : ℝ)).mul (hd.pow 4)).mul (hk.pow 2))
  have t16 := t15.add ((((hasDerivAt_const t (243000000 : ℝ)).mul (hd.pow 4)).mul hk).mul (hasDerivAt_const t m))
  have t17 := t16.add (((hasDerivAt_const t (-54000000 : ℝ)).mul (hd.pow 4)).mul hk)
  have t18 := t17.add (((hasDerivAt_const t (-81000000 : ℝ)).mul (hd.pow 4)).mul (hasDerivAt_const t m))
  have t19 := t18.add ((hasDerivAt_const t (18000000 : ℝ)).mul (hd.pow 4))
  have t20 := t19.add ((((hasDerivAt_const t (13500000 : ℝ)).mul (hd.pow 3)).mul (hh.pow 4)).mul (hasDerivAt_const t m))
  have t21 := t20.add (((hasDerivAt_const t (-9000000 : ℝ)).mul (hd.pow 3)).mul (hh.pow 4))
  have t22 := t21.add ((((hasDerivAt_const t (-81000000 : ℝ)).mul (hd.pow 3)).mul hh).mul hk)
  have t23 := t22.add (((hasDerivAt_const t (54000000 : ℝ)).mul (hd.pow 3)).mul hh)
  have t24 := t23.add (((hasDerivAt_const t (-3000000 : ℝ)).mul (hd.pow 3)).mul (hk.pow 4))
  have t25 := t24.add ((((hasDerivAt_const t (486000000 : ℝ)).mul (hd.pow 3)).mul hk).mul (hasDerivAt_const t m))
  have t26 := t25.add (((hasDerivAt_const t (-108000000 : ℝ)).mul (hd.pow 3)).mul hk)
  have t27 := t26.add (((hasDerivAt_const t (-162000000 : ℝ)).mul (hd.pow 3)).mul (hasDerivAt_const t m))
  have t28 := t27.add ((((hasDerivAt_const t (27000000 : ℝ)).mul (hd.pow 2)).mul (hh.pow 3)).mul (hasDerivAt_const t m))
  have t29 := t28.add (((hasDerivAt_const t (-12000000 : ℝ)).mul (hd.pow 2)).mul (hh.pow 3))
  have t30 := t29.add ((((hasDerivAt_const t (-364500000 : ℝ)).mul (hd.pow 2)).mul (hh.pow 2)).mul (hasDerivAt_const t m))
  have t31 := t30.add (((hasDerivAt_const t (121500000 : ℝ)).mul (hd.pow 2)).mul (hh.pow 2))
  have t32 := t31.add ((((hasDerivAt_const t (486000000 : ℝ)).mul (hd.pow 2)).mul hh).mul (hasDerivAt_const t m))
  have t33 := t32.add (((hasDerivAt_const t (-108000000 : ℝ)).mul (hd.pow 2)).mul hh)
  have t34 := t33.add (((hasDerivAt_const t (54000000 : ℝ)).mul (hd.pow 2)).mul hk)
  have t35 := t34.add (((hasDerivAt_const t (-407906523 : ℝ)).mul (hd.pow 2)).mul (hasDerivAt_const t m))
  have t36 := t35.add ((hasDerivAt_const t (73291788 : ℝ)).mul (hd.pow 2))
  have t37 := t36.add ((((hasDerivAt_const t (243000000 : ℝ)).mul hd).mul hh).mul (hasDerivAt_const t m))
  have t38 := t37.add (((hasDerivAt_const t (-54000000 : ℝ)).mul hd).mul hh)
  have t39 := t38.add (((hasDerivAt_const t (-162000000 : ℝ)).mul hd).mul (hasDerivAt_const t m))
  have t40 := t39.add ((hasDerivAt_const t (-81000000 : ℝ)).mul (hasDerivAt_const t m))
  have t41 := t40.add (hasDerivAt_const t (18000000 : ℝ))
  refine third_path_eq (t41.div_const 91125000) ?_
  ring

theorem thirdX_deriv {d h k : ℝ → ℝ} {t u v w : ℝ}
    (hd : HasDerivAt d u t) (hh : HasDerivAt h v t) (hk : HasDerivAt k w t) (m : ℝ) :
    HasDerivAt (fun x => thirdX (d x) (h x) (k x) m)
      (thirdXX (d t) (h t) (k t) m*u+thirdXY (d t) (h t) (k t) m*v+
        thirdXZ (d t) (h t) (k t) m*w) t := by
  unfold thirdX thirdXX thirdXY thirdXZ
  have t0 := (((hasDerivAt_const t (-125000 : ℝ)).mul (hd.pow 5)).mul (hh.pow 8))
  have t1 := t0.add ((((hasDerivAt_const t (-250000 : ℝ)).mul (hd.pow 5)).mul (hh.pow 4)).mul (hk.pow 4))
  have t2 := t1.add (((hasDerivAt_const t (-125000 : ℝ)).mul (hd.pow 5)).mul (hk.pow 8))
  have t3 := t2.add ((((hasDerivAt_const t (3750000 : ℝ)).mul (hd.pow 4)).mul (hh.pow 4)).mul hk)
  have t4 := t3.add (((hasDerivAt_const t (-2500000 : ℝ)).mul (hd.pow 4)).mul (hh.pow 4))
  have t5 := t4.add (((hasDerivAt_const t (3750000 : ℝ)).mul (hd.pow 4)).mul (hk.pow 5))
  have t6 := t5.add ((((hasDerivAt_const t (11250000 : ℝ)).mul (hd.pow 4)).mul (hk.pow 4)).mul (hasDerivAt_const t m))
  have t7 := t6.add (((hasDerivAt_const t (-7500000 : ℝ)).mul (hd.pow 4)).mul (hk.pow 4))
  have t8 := t7.add ((((hasDerivAt_const t (22500000 : ℝ)).mul (hd.pow 4)).mul (hk.pow 3)).mul (hasDerivAt_const t m))
  have t9 := t8.add (((hasDerivAt_const t (-10000000 : ℝ)).mul (hd.pow 4)).mul (hk.pow 3))
  have t10 := t9.add (((hasDerivAt_const t (3000000 : ℝ)).mul (hd.pow 3)).mul (hh.pow 5))
  have t11 := t10.add (((hasDerivAt_const t (-4000000 : ℝ)).mul (hd.pow 3)).mul (hh.pow 4))
  have t12 := t11.add ((((hasDerivAt_const t (3000000 : ℝ)).mul (hd.pow 3)).mul hh).mul (hk.pow 4))
  have t13 := t12.add (((hasDerivAt_const t (-4000000 : ℝ)).mul (hd.pow 3)).mul (hk.pow 4))
  have t14 := t13.add ((((hasDerivAt_const t (-243000000 : ℝ)).mul (hd.pow 3)).mul (hk.pow 2)).mul (hasDerivAt_const t m))
  have t15 := t14.add (((hasDerivAt_const t (81000000 : ℝ)).mul (hd.pow 3)).mul (hk.pow 2))
  have t16 := t15.add ((((hasDerivAt_const t (162000000 : ℝ)).mul (hd.pow 3)).mul hk).mul (hasDerivAt_const t m))
  have t17 := t16.add (((hasDerivAt_const t (-36000000 : ℝ)).mul (hd.pow 3)).mul hk)
  have t18 := t17.add (((hasDerivAt_const t (-54000000 : ℝ)).mul (hd.pow 3)).mul (hasDerivAt_const t m))
  have t19 := t18.add ((hasDerivAt_const t (12000000 : ℝ)).mul (hd.pow 3))
  have t20 := t19.add ((((hasDerivAt_const t (6750000 : ℝ)).mul (hd.pow 2)).mul (hh.pow 4)).mul (hasDerivAt_const t m))
  have t21 := t20.add (((hasDerivAt_const t (-4500000 : ℝ)).mul (hd.pow 2)).mul (hh.pow 4))
  have t22 := t21.add ((((hasDerivAt_const t (-40500000 : ℝ)).mul (hd.pow 2)).mul hh).mul hk)
  have t23 := t22.add (((hasDerivAt_const t (27000000 : ℝ)).mul (hd.pow 2)).mul hh)
  have t24 := t23.add (((hasDerivAt_const t (-1500000 : ℝ)).mul (hd.pow 2)).mul (hk.pow 4))
  have t25 := t24.add ((((hasDerivAt_const t (243000000 : ℝ)).mul (hd.pow 2)).mul hk).mul (hasDerivAt_const t m))
  have t26 := t25.add (((hasDerivAt_const t (-54000000 : ℝ)).mul (hd.pow 2)).mul hk)
  have t27 := t26.add (((hasDerivAt_const t (-81000000 : ℝ)).mul (hd.pow 2)).mul (hasDerivAt_const t m))
  have t28 := t27.add ((((hasDerivAt_const t (9000000 : ℝ)).mul hd).mul (hh.pow 3)).mul (hasDerivAt_const t m))
  have t29 := t28.add (((hasDerivAt_const t (-4000000 : ℝ)).mul hd).mul (hh.pow 3))
  have t30 := t29.add ((((hasDerivAt_const t (-121500000 : ℝ)).mul hd).mul (hh.pow 2)).mul (hasDerivAt_const t m))
  have t31 := t30.add (((hasDerivAt_const t (40500000 : ℝ)).mul hd).mul (hh.pow 2))
  have t32 := t31.add ((((hasDerivAt_const t (162000000 : ℝ)).mul hd).mul hh).mul (hasDerivAt_const t m))
  have t33 := t32.add (((hasDerivAt_const t (-36000000 : ℝ)).mul hd).mul hh)
  have t34 := t33.add (((hasDerivAt_const t (18000000 : ℝ)).mul hd).mul hk)
  have t35 := t34.add (((hasDerivAt_const t (-135968841 : ℝ)).mul hd).mul (hasDerivAt_const t m))
  have t36 := t35.add ((hasDerivAt_const t (24430596 : ℝ)).mul hd)
  have t37 := t36.add (((hasDerivAt_const t (40500000 : ℝ)).mul hh).mul (hasDerivAt_const t m))
  have t38 := t37.add ((hasDerivAt_const t (-9000000 : ℝ)).mul hh)
  have t39 := t38.add ((hasDerivAt_const t (-27000000 : ℝ)).mul (hasDerivAt_const t m))
  refine third_path_eq (t39.div_const 15187500) ?_
  ring

theorem thirdY_deriv {d h k : ℝ → ℝ} {t u v w : ℝ}
    (hd : HasDerivAt d u t) (hh : HasDerivAt h v t) (hk : HasDerivAt k w t) (m : ℝ) :
    HasDerivAt (fun x => thirdY (d x) (h x) (k x) m)
      (thirdXY (d t) (h t) (k t) m*u+thirdYY (d t) (h t) (k t) m*v+
        thirdYZ (d t) (h t) (k t) m*w) t := by
  unfold thirdY thirdXY thirdYY thirdYZ
  have t0 := (((hasDerivAt_const t (-8 : ℝ)).mul (hd.pow 6)).mul (hh.pow 7))
  have t1 := t0.add ((((hasDerivAt_const t (-8 : ℝ)).mul (hd.pow 6)).mul (hh.pow 3)).mul (hk.pow 4))
  have t2 := t1.add ((((hasDerivAt_const t (144 : ℝ)).mul (hd.pow 5)).mul (hh.pow 3)).mul hk)
  have t3 := t2.add (((hasDerivAt_const t (-96 : ℝ)).mul (hd.pow 5)).mul (hh.pow 3))
  have t4 := t3.add (((hasDerivAt_const t (180 : ℝ)).mul (hd.pow 4)).mul (hh.pow 4))
  have t5 := t4.add (((hasDerivAt_const t (-192 : ℝ)).mul (hd.pow 4)).mul (hh.pow 3))
  have t6 := t5.add (((hasDerivAt_const t (36 : ℝ)).mul (hd.pow 4)).mul (hk.pow 4))
  have t7 := t6.add ((((hasDerivAt_const t (432 : ℝ)).mul (hd.pow 3)).mul (hh.pow 3)).mul (hasDerivAt_const t m))
  have t8 := t7.add (((hasDerivAt_const t (-288 : ℝ)).mul (hd.pow 3)).mul (hh.pow 3))
  have t9 := t8.add (((hasDerivAt_const t (-648 : ℝ)).mul (hd.pow 3)).mul hk)
  have t10 := t9.add ((hasDerivAt_const t (432 : ℝ)).mul (hd.pow 3))
  have t11 := t10.add ((((hasDerivAt_const t (648 : ℝ)).mul (hd.pow 2)).mul (hh.pow 2)).mul (hasDerivAt_const t m))
  have t12 := t11.add (((hasDerivAt_const t (-288 : ℝ)).mul (hd.pow 2)).mul (hh.pow 2))
  have t13 := t12.add ((((hasDerivAt_const t (-5832 : ℝ)).mul (hd.pow 2)).mul hh).mul (hasDerivAt_const t m))
  have t14 := t13.add (((hasDerivAt_const t (1944 : ℝ)).mul (hd.pow 2)).mul hh)
  have t15 := t14.add (((hasDerivAt_const t (3888 : ℝ)).mul (hd.pow 2)).mul (hasDerivAt_const t m))
  have t16 := t15.add ((hasDerivAt_const t (-864 : ℝ)).mul (hd.pow 2))
  have t17 := t16.add (((hasDerivAt_const t (1944 : ℝ)).mul hd).mul (hasDerivAt_const t m))
  have t18 := t17.add ((hasDerivAt_const t (-432 : ℝ)).mul hd)
  refine third_path_eq (t18.div_const 729) ?_
  ring

theorem thirdZ_deriv {d h k : ℝ → ℝ} {t u v w : ℝ}
    (hd : HasDerivAt d u t) (hh : HasDerivAt h v t) (hk : HasDerivAt k w t) (m : ℝ) :
    HasDerivAt (fun x => thirdZ (d x) (h x) (k x) m)
      (thirdXZ (d t) (h t) (k t) m*u+thirdYZ (d t) (h t) (k t) m*v+
        thirdZZ (d t) (h t) (k t) m*w) t := by
  unfold thirdZ thirdXZ thirdYZ thirdZZ
  have t0 := ((((hasDerivAt_const t (-8 : ℝ)).mul (hd.pow 6)).mul (hh.pow 4)).mul (hk.pow 3))
  have t1 := t0.add (((hasDerivAt_const t (-8 : ℝ)).mul (hd.pow 6)).mul (hk.pow 7))
  have t2 := t1.add (((hasDerivAt_const t (36 : ℝ)).mul (hd.pow 5)).mul (hh.pow 4))
  have t3 := t2.add (((hasDerivAt_const t (180 : ℝ)).mul (hd.pow 5)).mul (hk.pow 4))
  have t4 := t3.add ((((hasDerivAt_const t (432 : ℝ)).mul (hd.pow 5)).mul (hk.pow 3)).mul (hasDerivAt_const t m))
  have t5 := t4.add (((hasDerivAt_const t (-288 : ℝ)).mul (hd.pow 5)).mul (hk.pow 3))
  have t6 := t5.add ((((hasDerivAt_const t (648 : ℝ)).mul (hd.pow 5)).mul (hk.pow 2)).mul (hasDerivAt_const t m))
  have t7 := t6.add (((hasDerivAt_const t (-288 : ℝ)).mul (hd.pow 5)).mul (hk.pow 2))
  have t8 := t7.add ((((hasDerivAt_const t (144 : ℝ)).mul (hd.pow 4)).mul hh).mul (hk.pow 3))
  have t9 := t8.add (((hasDerivAt_const t (-192 : ℝ)).mul (hd.pow 4)).mul (hk.pow 3))
  have t10 := t9.add ((((hasDerivAt_const t (-5832 : ℝ)).mul (hd.pow 4)).mul hk).mul (hasDerivAt_const t m))
  have t11 := t10.add (((hasDerivAt_const t (1944 : ℝ)).mul (hd.pow 4)).mul hk)
  have t12 := t11.add (((hasDerivAt_const t (1944 : ℝ)).mul (hd.pow 4)).mul (hasDerivAt_const t m))
  have t13 := t12.add ((hasDerivAt_const t (-432 : ℝ)).mul (hd.pow 4))
  have t14 := t13.add (((hasDerivAt_const t (-648 : ℝ)).mul (hd.pow 3)).mul hh)
  have t15 := t14.add (((hasDerivAt_const t (-96 : ℝ)).mul (hd.pow 3)).mul (hk.pow 3))
  have t16 := t15.add (((hasDerivAt_const t (3888 : ℝ)).mul (hd.pow 3)).mul (hasDerivAt_const t m))
  have t17 := t16.add ((hasDerivAt_const t (-864 : ℝ)).mul (hd.pow 3))
  have t18 := t17.add ((hasDerivAt_const t (432 : ℝ)).mul (hd.pow 2))
  refine third_path_eq (t18.div_const 729) ?_
  ring

#print axioms third_path_eq
#print axioms thirdValue_deriv
#print axioms thirdX_deriv
#print axioms thirdY_deriv
#print axioms thirdZ_deriv

end
end MaisO51
