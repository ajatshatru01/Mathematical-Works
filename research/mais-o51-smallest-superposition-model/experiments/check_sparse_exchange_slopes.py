"""Separate the two penalty derivatives at the upper triple point."""
from check_sparse_exchange import Q, sp, d, f, g, s, den, pieces, local_box, band
from integer_bernstein_cover import coefficients


def verify():
    def moment(signal, coordinate, code):
        return next(B for chamber, A, B in pieces(-1, signal, coordinate)
                    if chamber == code)

    strong = moment(1, f, "++-+")
    for code, lo, hi in [("++-+", ".579", ".582"), ("++--", ".571", ".573")]:
        total = strong + moment(d*d, g, code)
        numerator, denominator = sp.fraction(sp.cancel(d*den/total))
        domain = local_box(code) + [band]
        for gap in (numerator - Q(lo)*denominator, Q(hi)*denominator - numerator):
            # Clear the denominator with its own sign, avoiding a sign assumption.
            coeff = coefficients(sp.Poly(gap*denominator, d, f, g, s), domain)
            assert coeff.min() > 0
        print(code, lo, "< interference <", hi)


if __name__ == "__main__":
    verify()
