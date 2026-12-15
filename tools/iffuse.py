"""iffuse: every ↔ in PLC uses its premise in both directions.

Lean prints one line per theorem stated as A ↔ B (`#iffuse`, Price.lean) into iffuse.txt: for each direction, whether
its proof uses its premise. A direction that does not proves its side alone, and any two true statements, or any two
false ones, are joined that way: the ↔ links nothing. This script refuses any such line in PLC, and any PLC line it
could not read (NOTREAD), and requires the planted Plants.iff_unlinked to show both directions UNUSED.
It reads whether a premise is used, not what for: a direction that uses its premise only to reach a contradiction
passes (PLC.StmtPrice.equiv_uncond_vacuous, two false statements, is read so and says so in its docstring).

usage: iffuse.py [iffuse.txt]
"""
import sys

def main(path="iffuse.txt"):
    rows = {}
    for line in open(path, encoding="utf-8"):
        name, _, rest = line.strip().partition(" ")
        rows[name] = rest
    plc = {n: r for n, r in rows.items() if n.startswith("PLC.")}
    bad = [f"{n}: {r}" for n, r in plc.items() if "UNUSED" in r or "NOTREAD" in r]
    plant = rows.get("Plants.iff_unlinked", "")
    caught = plant.count("UNUSED") == 2
    for b in bad:
        print("UNLINKED", b)
    print(f"iffuse: {'PASS' if not bad and plc else 'FAIL'} ({len(plc)} bridges in PLC, each direction using its "
          f"premise: {len(plc) - len(bad)}); plant {'caught' if caught else 'MISSED'}")
    return 0 if (not bad and plc and caught) else 1

if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
