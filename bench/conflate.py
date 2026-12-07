"""conflate: desk items that need ratios or floats (K11). Exact Fractions beside IEEE doubles."""
from fractions import Fraction as F

# velocity composition, units of c: counting addition vs (u+v)/(1+uv)
def gal(u, v): return u + v
def rel(u, v): return (u + v) / (1 + u * v)
same = [(u, v) for u in [F(0), F(1, 10), F(1, 2)] for v in [F(0), F(1, 10), F(1, 2)] if gal(u, v) == rel(u, v)]
print("K11a agree exactly only where u*v = 0:", all(u * v == 0 for u, v in same), "| pairs agreeing:", len(same), "of 9")
print("K11a at u = v = 1/10: counting", gal(F(1, 10), F(1, 10)), "composed", rel(F(1, 10), F(1, 10)),
      "gap", gal(F(1, 10), F(1, 10)) - rel(F(1, 10), F(1, 10)))

def speed_for(k):
    """a rule: precision 1/k -> the largest speed u = 1/m (u = v) with gap below 1/k; gap = 2u^3/(1+u^2)"""
    m = 1
    while 2 * F(1, m) ** 3 / (1 + F(1, m) ** 2) >= F(1, k):
        m += 1
    return F(1, m)
for k in (100, 10_000, 1_000_000):
    print("K11a precision 1/%d: they agree within it for u = v up to %s" % (k, speed_for(k)))

# float sums vs ratios
a, b, c = 0.1, 0.2, 0.3
print("K11b floats: (0.1+0.2)+0.3 == 0.1+(0.2+0.3):", (a + b) + c == a + (b + c), "|", repr((a + b) + c), repr(a + (b + c)))
A, B, C = F(1, 10), F(2, 10), F(3, 10)
print("K11b ratios agree:", (A + B) + C == A + (B + C))
d = [0.5, 0.25, 0.125]
print("K11b dyadic floats agree:", (d[0] + d[1]) + d[2] == d[0] + (d[1] + d[2]))
