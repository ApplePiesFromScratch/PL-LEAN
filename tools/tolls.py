"""tolls: a theorem's hypotheses against the prose that cites it (rigor docs/BRIDGES.md, "the check this implies").

Lean prints each theorem's hypotheses, the binders whose type is a proposition, into tolls.txt (`#tolls`, Price.lean).
This script finds every paragraph that cites a theorem by name and, for each hypothesis, looks in that paragraph for a
wording of it. tools/toll_words.txt records the wordings: a pattern on the hypothesis as Lean prints it, then the
words that name it in prose. Three outcomes per hypothesis:
  paid      a wording is in the paragraph
  DROPPED   the paragraph states the result and no wording of the hypothesis is in it
  UNWORDED  no recorded wording matches the hypothesis, so the script cannot say what the prose owes (a refusal)
A table row (a line holding `&`) names a theorem without stating it, and is passed over; the count is printed.

usage: tolls.py [files...]   default: README.md and the module docs of PLC/*.lean
       tolls.py --plant      plants a summary with its toll dropped and a hypothesis with no wording; both must flag
"""
import re, sys, glob

def load_tolls(path="tolls.txt"):
    t = {}
    for line in open(path, encoding="utf-8"):
        name, _, hyps = line.rstrip("\n").partition(" | ")
        t[name] = [h for h in hyps.split(" ;; ") if h]
    return t

def load_words(path="tools/toll_words.txt"):
    out = []
    for line in open(path, encoding="utf-8"):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        pat, _, words = line.partition(" || ")
        out.append((re.compile(pat), [w.strip().lower() for w in words.split(" | ") if w.strip()]))
    return out

def paragraphs(path, text):
    """(first line, paragraph text) pairs; for .lean files only the doc comments are prose"""
    if path.endswith(".lean"):
        chunks = [(text.count("\n", 0, m.start()) + 1, m.group(1)) for m in re.finditer(r"/-[!-](.*?)-/", text, re.S)]
    else:
        chunks = [(1, text)]
    out = []
    for base, chunk in chunks:
        line = base
        for para in re.split(r"\n\s*\n", chunk):
            out.append((line, para))
            line += para.count("\n") + 2
    return out

def cited(para, names):
    """theorem names cited in a paragraph: \\texttt{...} in TeX, backticks elsewhere, matched on the full name or
    on its trailing components"""
    raw = re.findall(r"\\texttt\{([^}]*)\}", para) + re.findall(r"`([^`\s]+)`", para)
    found = set()
    for r in raw:
        r = r.replace("\\_", "_").replace("\\allowbreak", "").replace(" ", "")
        for n in names:
            if n == r or n.endswith("." + r):
                found.add(n)
    return found

def declared(pat="PLC/*.lean"):
    """theorem names written by hand; generated lemmas and structure fields are not cited as results"""
    out = set()
    for f in glob.glob(pat):
        out |= set(re.findall(r"^\s*theorem\s+([^\s:(\[{]+)", open(f, encoding="utf-8").read(), re.M))
    return out | {"thm"}

DECLARED = declared()

def check(files, tolls, words, skip_table=True):
    flags, paid, tables = [], 0, 0
    names = [n for n, h in tolls.items() if h and n.split(".")[-1] in DECLARED]
    for f in files:
        text = open(f, encoding="utf-8").read()
        for line, para in paragraphs(f, text):
            for n in sorted(cited(para, names)):
                rows = [l for l in para.splitlines() if re.search(re.escape(n.split(".")[-1].replace("_", "\\_")) + "|" + re.escape(n.split(".")[-1]), l)]
                if skip_table and rows and all("&" in l for l in rows):
                    tables += 1
                    continue
                low = " ".join(para.lower().split())   # a wording may wrap across lines
                for h in tolls[n]:
                    ws = [w for p, ws in words if p.search(h) for w in ws]
                    if not ws:
                        flags.append(f"{f}:{line}: UNWORDED {n}: hypothesis `{h}` has no recorded wording")
                    elif any(w in low for w in ws):
                        paid += 1
                    else:
                        flags.append(f"{f}:{line}: DROPPED {n}: hypothesis `{h}`; none of {ws} in the paragraph")
    return flags, paid, tables

def sanity(tolls):
    """the extraction itself: theorems whose hypotheses are known must arrive with them"""
    want = {"PLC.Z.no_zero_div": 2, "PLC.GD.valQ_ok": 1, "PLC.Bridge.crossing": 1, "PLC.Ring.sound": 1}
    return [f"tolls.txt: {n} arrived with {len(tolls.get(n, []))} hypotheses, expected {k}"
            for n, k in want.items() if len(tolls.get(n, [])) != k]

def main(argv):
    tolls, words = load_tolls(), load_words()
    bad = sanity(tolls)
    if bad:
        print("\n".join(bad)); print("tolls: FAIL (extraction)"); return 1
    if argv[:1] == ["--plant"]:
        import tempfile, os
        d = tempfile.mkdtemp()
        p1 = os.path.join(d, "dropped.md")
        open(p1, "w").write("The product of two signed counts is never still (`PLC.Z.no_zero_div`).\n")
        p2 = os.path.join(d, "unworded.md")
        open(p2, "w").write("Planted (`Planted.thm`).\n")
        tolls2 = dict(tolls); tolls2["Planted.thm"] = ["a ⊑ b"]
        f1, _, _ = check([p1], tolls, words)
        f2, _, _ = check([p2], tolls2, words)
        p3 = os.path.join(d, "wrapped.md")
        open(p3, "w").write("If neither factor is\nstill, the product is not still (`PLC.Z.no_zero_div`).\n")
        f3, _, _ = check([p3], tolls, words)
        ok = any("DROPPED" in x for x in f1) and any("UNWORDED" in x for x in f2) and not f3
        print("tolls plants:", "dropped toll caught;" if f1 else "dropped toll MISSED;",
              "unworded hypothesis caught;" if f2 else "unworded hypothesis MISSED;",
              "wrapped wording read" if not f3 else "wrapped wording MISSED")
        return 0 if ok else 1
    files = argv or (["README.md"] + sorted(glob.glob("PLC/*.lean")))
    flags, paid, tables = check(files, tolls, words)
    for x in flags: print(x)
    print(f"tolls: {'PASS' if not flags else 'FAIL'} ({paid} hypotheses worded where cited, {len(flags)} flags, "
          f"{tables} table rows passed over, {len(files)} files)")
    return 1 if flags else 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
