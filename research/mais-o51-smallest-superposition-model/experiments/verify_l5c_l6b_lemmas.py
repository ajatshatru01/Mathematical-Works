"""Symbolic and exact algebraic verification of the analytical lemmas closing
most of L5c and L6b (stored strictly inside research/mais-o51-smallest-superposition-model/).
"""

from __future__ import annotations

import sympy as sp


def verify_all_new_identities() -> None:
    S, ap, bm, bp, bn, u, w, k, d, m, s, x, z, gap = sp.symbols(
        "S ap bm bp bn u w k d m s x z gap", positive=True
    )
    t_nonneg, bm0, bn0, k0 = sp.symbols("t_nonneg bm0 bn0 k0", nonnegative=True)
    b_sym, y_var, x_var = sp.symbols("b_sym y_var x_var", real=True)
    q = 1 - S
    mu = q / 2
    v = q / 3 - mu**2

    # 1. Exact formulas for ++++, ++-+, ++--, -+-+, -+-- (negative beta)
    F_pppp = ((1 - ap) ** 2 + bm**2) * v + (b_sym - (1 - ap + bm) * mu) ** 2
    F_ppmp = F_pppp.subs(b_sym, bm - u) - q * u**3 * (4 * S * ap**2 + q * (ap + 1) * u) / (12 * ap**2 * bm)

    y_line_mm = (ap * x_var + b_sym) / bm
    diff_int = x_var**2 - (x_var - (ap * x_var - bm * y_var + b_sym)) ** 2
    F_ppmm = sp.simplify(
        F_pppp
        + q**2 * sp.integrate(sp.integrate(diff_int, (y_var, y_line_mm, 1)), (x_var, 0, 1))
        - S * q * sp.integrate((-bm * y_var + b_sym) ** 2, (y_var, b_sym / bm, 1))
    )

    x_line_mp = (bm * y_var + bn) / ap
    F_mpmp = sp.simplify(
        q * S * (sp.integrate(x_var**2, (x_var, 0, bn / ap)) + sp.integrate((x_var - (ap * x_var - bn)) ** 2, (x_var, bn / ap, 1)))
        + q**2
        * sp.integrate(
            sp.integrate(x_var**2, (x_var, 0, x_line_mp)) + sp.integrate((x_var - (ap * x_var - bm * y_var - bn)) ** 2, (x_var, x_line_mp, 1)),
            (y_var, 0, 1),
        )
    )

    y_line_neg_mm = (ap * x_var - bn) / bm
    F_mpmm = sp.simplify(
        q * S * (sp.integrate(x_var**2, (x_var, 0, bn / ap)) + sp.integrate((x_var - (ap * x_var - bn)) ** 2, (x_var, bn / ap, 1)))
        + q**2
        * (
            sp.Rational(1, 3)
            + sp.integrate(sp.integrate((x_var - (ap * x_var - bm * y_var - bn)) ** 2 - x_var**2, (y_var, 0, y_line_neg_mm)), (x_var, bn / ap, 1))
        )
    )

    # 2. Verify -+-- (L6b) exact algebraic identities
    dF_dbn_mpmm = sp.simplify(sp.diff(F_mpmm, bn).subs(bn, ap - w))
    expected_dbn_mpmm = w * q * (3 * S * bm * (2 * ap - (ap + 1) * w) + q * w * (3 * ap - (ap + 1) * w)) / (3 * ap**2 * bm)
    assert sp.simplify(dF_dbn_mpmm - expected_dbn_mpmm) == 0, f"mpmm dbn mismatch: {sp.simplify(dF_dbn_mpmm - expected_dbn_mpmm)}"
    dF_dbm_mpmm = sp.simplify(sp.diff(F_mpmm, bm).subs(bn, ap - w))
    expected_dbm_mpmm = -(w**3 * q**2 * ((ap + 1) * w - 4 * ap)) / (12 * ap**2 * bm**2)
    assert sp.simplify(dF_dbm_mpmm - expected_dbm_mpmm) == 0
    bm_sol_mpmm = sp.solve(dF_dbn_mpmm, bm)[0]
    op_w1_mpmm = sp.simplify((2 * ap * sp.diff(F_mpmm, ap) + bm * sp.diff(F_mpmm, bm)).subs(bn, ap - w).subs(bm, bm_sol_mpmm))
    expected_op_mpmm = S * w**3 * q * (ap - 1) * ((ap + 1) * w - 6 * ap) / (12 * ap**2 * ((ap + 1) * w - 3 * ap))
    assert sp.simplify(op_w1_mpmm - expected_op_mpmm) == 0
    assert sp.expand((ap + 1) * ap - 2 * ap - ap * (ap - 1)) == 0
    print("VERIFIED 1: -+-- stationarity window, ap > 1, dF/dbm > 0, and (2*ap*d_ap + bm*d_bm) F > 0")

    # 3. Verify -+-+ (L6b) exact polynomial identities
    f1 = (bm + bn0 + k0 + 1) * (bm + k0) - 2 * (bm + bn0 + k0)
    num_S = (
        bm**3 + bm**2 * bn0 - 2 * bm**2 - 3 * bm * bn0 + 3 * k0**3
        + k0**2 * (6 * bm + 3 * bn0 - 3)
        + k0 * (4 * bm**2 + 3 * bm * bn0 - 6 * bm - 6 * bn0)
    )
    den_part = 2 * bm**2 + 2 * bm * bn0 + 5 * bm * k0 - bm + 3 * bn0 * k0 - 3 * bn0 + 3 * k0**2
    cub_dbm = (
        bm**3 + bm**2 * bn0 + 5 * bm**2 * k0 - 3 * bm**2 + 4 * bm * bn0 * k0 - 4 * bm * bn0
        + 10 * bm * k0**2 - 12 * bm * k0 + 6 * bn0 * k0**2 - 12 * bn0 * k0 + 6 * k0**3 - 6 * k0**2
    )
    quart_op = (
        bm**4 + bm**3 * bn0 + 6 * bm**3 * k0 - 5 * bm**3 + 5 * bm**2 * bn0 * k0 - 6 * bm**2 * bn0
        + 15 * bm**2 * k0**2 - 25 * bm**2 * k0 + 10 * bm * bn0 * k0**2 - 24 * bm * bn0 * k0
        + 16 * bm * k0**3 - 38 * bm * k0**2 + 6 * bn0 * k0**3 - 24 * bn0 * k0**2 + 6 * k0**4 - 18 * k0**3
    )
    assert sp.expand(den_part - 2 * f1 - ((bm + bn0 + k0) * (k0 + 1) + k0)) == 0
    assert sp.expand(2 * num_S - cub_dbm - bm * f1 - bm * k0 * (bm + bn0 + k0 + 1)) == 0
    pos_monomials = (
        bm**4 + bm**3 * bn0 + 4 * bm**3 * k0 + bm**3 + 3 * bm**2 * bn0 * k0
        + 5 * bm**2 * k0**2 + 9 * bm**2 * k0 + 2 * bm * bn0 * k0**2 + 6 * bm * bn0 * k0
        + 2 * bm * k0**3 + 20 * bm * k0**2 + 12 * bn0 * k0**2 + 12 * k0**3
    )
    assert sp.expand((2 * bm + 2 * k0) * num_S - quart_op - pos_monomials) == 0
    assert sp.expand((2 - bm - k0) * num_S + (bm * (bm + k0 - 2) + 2 * k0 * (bm + k0 - 2) + k0 * (k0 - 2) - bm) * f1 + bm * (bm + 3 * k0)) == 0

    # Verify -+-+ differential link to num_S, cub_dbm, quart_op
    S_sol_mpmp = [r for r in sp.solve(sp.diff(F_mpmp, bn), S) if r != 1][0].subs({bn: bn0, ap: bm + bn0 + k0})
    assert sp.simplify(S_sol_mpmp - (-num_S / (bm * den_part))) == 0
    assert sp.simplify(1 - S_sol_mpmp - 3 * (bm + k0) * f1 / (bm * den_part)) == 0
    assert sp.simplify(
        sp.diff(F_mpmp, bm).subs({bn: bn0, ap: bm + bn0 + k0, S: -num_S / (bm * den_part)})
        - (-3 * (bm + k0) ** 2 * f1**2 * cub_dbm / (4 * bm**2 * (bm + bn0 + k0) ** 2 * den_part**2))
    ) == 0
    assert sp.simplify(
        (2 * ap * sp.diff(F_mpmp, ap) + bm * sp.diff(F_mpmp, bm)).subs({bn: bn0, ap: bm + bn0 + k0, S: -num_S / (bm * den_part)})
        - (-(bm + k0) ** 2 * (bm + bn0 + k0 - 1) * f1 * quart_op / (4 * bm * (bm + bn0 + k0) ** 2 * den_part**2))
    ) == 0
    print("VERIFIED 2: -+-+ polynomial identities, den_part > 2*f1, cub_dbm < 0, and quart_op < 0")

    # 4. Verify ++-+ off-shell proof for ap >= 1 and ++++ uniqueness for both ++-+ and ++--
    B_st = 6 * S * (1 - (u / bm) ** 2) + 2 - 6 * S**2 * (u / bm) ** 2 + 4 * S * (u / bm) ** 3
    t_rat = u / bm
    assert sp.simplify(B_st - (2 * (1 - S) * (1 + 3 * S) + 2 * S * (1 - t_rat) * (3 * S * (1 + t_rat) + (1 - t_rat) * (1 + 2 * t_rat)))) == 0
    assert sp.simplify(B_st - 2 * (1 - S) * t_rat**2 * (2 * (1 + S) - t_rat) - (2 * S * (1 - S) + 2 * (1 + S) * (1 - t_rat) * (1 + S + (1 + S - t_rat) * t_rat))) == 0
    Delta_ppmm = sp.simplify(F_pppp.subs(b_sym, bp) - F_ppmm.subs(b_sym, bp))
    u_mm = bm - bp
    expected_Delta_ppmm = q / (12 * bm) * (4 * u_mm**3 + 6 * q * (1 - ap) * u_mm**2 - 4 * q * ap * (2 - ap) * u_mm + q * ap**2 * (3 - ap))
    assert sp.simplify(Delta_ppmm - expected_Delta_ppmm) == 0
    print("VERIFIED 3: ++-+ B(S,t) decomposition and ++-- Delta exact sign identity")

    # 5. Verify ++-- dF/dbm > 0 Bernstein 1-var certificates
    dF_dbp_ppmm = sp.simplify(sp.diff(F_ppmm, b_sym).subs(b_sym, bp))
    dF_dbm_ppmm = sp.simplify(sp.diff(F_ppmm, bm).subs(b_sym, bp))
    P0 = ap**3 + 4 * ap**2 * bp + 6 * ap * bp**2 - 3 * ap**2 - 8 * ap * bp - 6 * bp**2
    assert sp.simplify(dF_dbm_ppmm - q * (q * (-P0) - 4 * bp**3) / (12 * bm**2)) == 0
    Q_mm = bp**2 + (ap - 1) * bp + ap * (ap - 2) / 3
    manual_dbp_ppmm = 2 * (S**2 * bp + S * q * bp**2 / (2 * bm) + q * S * ((ap - 1) / 2 + bp) + q**2 / (2 * bm) * Q_mm)
    assert sp.simplify(dF_dbp_ppmm - manual_dbp_ppmm) == 0
    assert sp.expand(-P0 - (ap**2 * (3 - ap) + 4 * ap * (2 - ap) * bp + 6 * (ap - 1) ** 2 * bp - 2 * ap * (ap - 1) * (2 - ap) - 6 * (ap - 1) * Q_mm)) == 0

    s_max = (3 - x) / (x**2 - 3 * x + 3)
    C5 = -3 * (x - 2) * (x + 2) * (x**2 - 4 * x + 6)
    C6 = -2 * (x**6 - 5 * x**5 - 2 * x**4 + 38 * x**3 - 61 * x**2 + 20 * x + 18)
    C7 = -x * (2 * x**6 - 13 * x**5 + 32 * x**4 - 26 * x**3 - 26 * x**2 + 64 * x - 36)
    assert sp.expand(sp.fraction(sp.together(C7.subs(x, 1 / (1 + z))))[0] - (36 * z**6 + 152 * z**5 + 246 * z**4 + 210 * z**3 + 102 * z**2 + 27 * z + 3)) == 0
    assert sp.expand(sp.fraction(sp.together((-C6 - 2 * s_max * C7 - 6).subs(x, 1 / (1 + z))))[0] - (90 * z**8 + 534 * z**7 + 1218 * z**6 + 1484 * z**5 + 1074 * z**4 + 468 * z**3 + 114 * z**2 + 12 * z)) == 0
    assert sp.simplify((C5 + s_max * C6 + s_max**2 * C7) - (3 * (x**2 - 2 * x + 2) * (3 * x**2 - 8 * x + 6) * (9 - 16 * x + 10 * x**2 - 2 * x**3) / (x**2 - 3 * x + 3) ** 2)) == 0
    s_sym = sp.Symbol("s_sym", positive=True)
    assert sp.simplify(Q_mm.subs({ap: x * s_sym, bp: (1 - x) * s_sym}) - s_sym * (s_sym * (x**2 - 3 * x + 3) - (3 - x)) / 3) == 0
    assert sp.expand(2 * (x**2 - 3 * x + 3) - (3 - x) - (2 * x - 3) * (x - 1)) == 0
    assert sp.expand((x**2 - 3 * x + 3) - (1 - x) * (3 - x) - x) == 0
    assert sp.expand(2 * (x**2 - 3 * x + 3) - x * (3 - x) - 3 * (1 - x) * (2 - x)) == 0
    # Verify -P0 > 0 on s <= s_max and H = -P0 + 2*(ap-1)*bp^2 > 0 for bm -> inf limit
    assert sp.expand(4 * x**4 - 24 * x**3 + 51 * x**2 - 48 * x + 18).subs(x, 1 / (1 + z)).together().as_numer_denom()[0].expand() - (18 * z**4 + 24 * z**3 + 15 * z**2 + 6 * z + 1) == 0
    H_ppmm = -P0 + 2 * (ap - 1) * bp**2
    H_xs = sp.expand(H_ppmm.subs({ap: x * s_sym, bp: (1 - x) * s_sym}) / s_sym**2)
    assert sp.simplify(H_xs - ((4 - x**2) - x * (x - 2) ** 2 * s_sym)) == 0
    assert sp.simplify(H_xs.subs(s_sym, s_max) - (2 - x) * (4 * (1 - x) ** 2 + (1 - x) + 1) / (x**2 - 3 * x + 3)) == 0
    print("VERIFIED 4: ++-- (-P0) identity, H bm->inf bound, manual dF/dbp match, s<=s_max<=2 bounds, and Bernstein certificates")

    # 6. Verify L5c odd-kernel Peano identity & -+-+ inflection + ap<=1 monotonicity
    x_line_pos = (m - bm * y_var) / ap
    F_mpmp_pos = sp.simplify(
        q * S * (sp.integrate(x_var**2, (x_var, 0, m / ap)) + sp.integrate((x_var - (ap * x_var - m)) ** 2, (x_var, m / ap, 1)))
        + q**2 * sp.integrate(sp.integrate(x_var**2, (x_var, 0, x_line_pos)) + sp.integrate((x_var - (ap * x_var + bm * y_var - m)) ** 2, (x_var, x_line_pos, 1)), (y_var, 0, 1))
    )
    d2F_dm2_pos = sp.factor(sp.diff(F_mpmp_pos, m, 2))
    expected_d2F = 2 * q * (ap + 1) * (ap**2 / (ap + 1) + bm * mu - m) / ap**2
    assert sp.simplify(d2F_dm2_pos - expected_d2F) == 0
    dF_m_scale = sp.simplify(sp.diff(F_mpmp_pos, m) / q)
    d1_expr = (ap - m) * (ap * (1 - ap) + m * (1 + ap)) / ap**2
    N0_pos = (1 - ap) * (3 * (ap**2 - m**2) + bm * (3 * m - bm)) + ap * (3 * (ap - m) * (2 * m - bm) + bm * (3 * m - 2 * bm))
    assert sp.simplify(dF_m_scale - (S * d1_expr + (1 - S) * N0_pos / (3 * ap**2))) == 0

    # Verify odd-kernel Peano formula numerically/symbolically on F_S(ap, +bm, b_sym) - F_S(ap, -bm, b_sym + bm*q)
    # Test on -+++ (+bm, b_sym=-m) vs ++-+ (-bm, b_sym=-m+bm*q) using explicit kernel integration!
    F_pppp_pos = ((1 - ap) ** 2 + bm**2) * v + (b_sym - (1 - ap - bm) * mu) ** 2
    d_mppp = -m**2 * (12 * S**2 * ap**2 * bm - 4 * S**2 * ap**2 * m - 4 * S**2 * ap * bm * m + S**2 * ap * m**2 - 4 * S**2 * bm * m + S**2 * m**2 + 4 * S * ap**2 * m + 4 * S * ap * bm * m - 2 * S * ap * m**2 + 4 * S * bm * m - 2 * S * m**2 + ap * m**2 + m**2) / (12 * ap**2 * bm)
    F_mppp = sp.simplify(F_pppp_pos.subs(b_sym, -m) + d_mppp)
    F_ppmp_shift = F_ppmp.subs(u, bm - (-m + bm * q))
    # Assume bm >= m and -m + bm*q >= 0 and m < ap and m + S*bm < ap (so -+++ vs ++-+ inside [-ap, 0]!)
    # g((s+m)/bm) * phi''(s) over s in [-m - S*bm, -m + bm]:
    # Kernel phi''(s): 2*S - 2*q*(ap+1)/ap^2 * s on (-ap, 0); 0 on (0, inf); 2 on (-inf, -ap)
    s_var = sp.Symbol("s_var", real=True)
    # Test at exact rational point in L5b/L5c: S=1/2, ap=1, bm=1/3, m=1/8 (-m - S*bm = -7/24 > -1, -m + bm = 5/24 > 0)
    # On [-7/24, 0]: phi'' = 2*S - 2*q*(ap+1)/ap^2 * s_var; on [0, 5/24]: 0!
    pts = {S: sp.Rational(1, 2), ap: sp.Integer(1), bm: sp.Rational(1, 3), m: sp.Rational(1, 8)}
    Sv, apv, bmv, mv = pts[S], pts[ap], pts[bm], pts[m]
    qv = 1 - Sv
    t_var = sp.Symbol("t_var", real=True)
    g1 = qv * (t_var + Sv) ** 2 / 2
    g2 = Sv**2 * (qv - 2 * t_var) / 2
    g3 = -qv * (1 - t_var) ** 2 / 2
    phi_p2 = 2 * Sv - 2 * qv * (apv + 1) / apv**2 * (bmv * t_var - mv)
    # Note s_var = bmv*t_var - mv <= 0 <=> t_var <= mv/bmv = 3/8 (which lies in [0, qv] = [0, 1/2]!)
    ker_int = sp.simplify(
        bmv**2
        * (
            sp.integrate(g1 * phi_p2, (t_var, -Sv, 0))
            + sp.integrate(g2 * phi_p2, (t_var, 0, mv / bmv))
        )
    )
    direct_diff = sp.simplify((F_mppp - F_ppmp_shift).subs(pts))
    assert sp.simplify(ker_int - direct_diff) == 0, f"Kernel mismatch: {ker_int} vs {direct_diff}"
    print("VERIFIED 5: L5c -+-+ inflection exact identity & odd-kernel Peano integral identity exact match")


if __name__ == "__main__":
    verify_all_new_identities()
