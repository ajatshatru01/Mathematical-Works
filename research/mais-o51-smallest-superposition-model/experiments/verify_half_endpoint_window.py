from fractions import Fraction as Q
from check_half_endpoint_tail import verify as verify_tail

UPPER=Q(5,48)
WINDOW=(Q(1,40),Q(3,2),Q(1,40),Q(9))
def verify():
    verify_tail()
    if not 2*Q('0.0234143396')*WINDOW[1]**2>UPPER or not Q(1,6)*(WINDOW[3]-1)**2/(WINDOW[3]+1)**2>UPPER:
        raise ValueError('Compact window bounds failed')
