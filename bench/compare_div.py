"""compare_div: Lean vs C (identical unreduced lines), and both vs the textbook Fractions (same ratios, same refusals)."""
import sys
from fractions import Fraction as Fr
def load(p): return {int(l.split()[0]): l.split()[1:] for l in open(p) if l.strip()}
exp = load("bench/expected_div.txt")
def vs_textbook(name, got, has_back):
    ok = bad = over = 0
    for k, e in exp.items():
        g = got.get(k)
        if g is None or g[0] == "overflow": over += 1; continue
        if e[0] == "refuse" or g[0] == "refuse":
            ok += e[0] == g[0] == "refuse"; bad += not (e[0] == g[0] == "refuse"); continue
        nums = list(map(int, g[1:]))
        pairs = [nums[j:j + 2] for j in range(0, len(nums), 2)]
        want = [Fr(e[1])] + [Fr(x) for x in e[2:5]] + ([Fr(x) for x in e[2:5]] if has_back else [])
        same = all(t * w.denominator == w.numerator * b for (t, b), w in zip(pairs, want)) and len(pairs) == len(want)
        ok += same; bad += not same
    print("%s vs textbook: agree %d, differ %d, overflow %d" % (name, ok, bad, over))
    return bad == 0
lean, c = load("bench/lean_div.txt"), load("bench/c_div.txt")
same = sum(1 for k in lean if c.get(k) == lean[k]); ov = sum(1 for k in c if c[k][0] == "overflow")
print("Lean vs C: identical lines %d of %d (C overflow %d)" % (same, len(lean), ov))
ok = vs_textbook("Lean", lean, True) & vs_textbook("C", c, True)
if len(sys.argv) > 1:
    ok &= vs_textbook("C reduced", load(sys.argv[1]), False)
sys.exit(0 if ok and same + ov == len(lean) else 1)
