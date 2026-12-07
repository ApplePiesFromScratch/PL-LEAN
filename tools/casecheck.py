"""casecheck: fail if two paths in the tree differ only by letter case (Windows and macOS read them as one).
Usage: casecheck.py [--plant]. The plant adds a clashing pair to the list and must be caught."""
import os, sys
paths = []
for root, dirs, files in os.walk("."):
    dirs[:] = [d for d in dirs if d not in (".git", ".lake")]
    paths += [os.path.join(root, x) for x in dirs + files]
if "--plant" in sys.argv:
    paths += ["./Plantdir", "./plantdir"]
seen, clash = {}, []
for p in paths:
    k = p.lower()
    if k in seen and seen[k] != p:
        clash.append((seen[k], p))
    seen.setdefault(k, p)
print("case clashes:", clash if clash else "none")
sys.exit(1 if clash else 0)
