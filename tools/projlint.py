"""projlint: what a sentence calls primitive, against where the model has it.

A process model is read, a piece of it is reified, and the reification is read back as what the model starts from.
The piece matches by construction, being built from the model's own words, so this check does not ask whether a
description matches. For every sentence that calls something primitive, given, a ground, a foundation, or what
the model is built on or starts from, it asks where that item sits, cut by cut:
  P   in the cut's alphabet (stated in the cuts file, or a declared type or constructor in the cut's code)
  D   derived in the cut's code, at file:line
  -   absent from the cut
and reports:
  CROSSED   the item is P at one cut and D at another, and the sentence names no cut: primacy carried across cuts
  IMPORTED  the item is P at no cut and D at none: the reader supplied it
A sentence that names its cut, or calls the item derived, passes. An item is read only at the cuts the file lists:
a page about another repository's code needs that repository's cut, or a crossing into it goes unseen (rigor's
IDENTITY_VECTOR.md carried PL-LEAN's `mix` projection past a cuts file with no Lean cut). The check reads trigger words: a rewording that drops them
escapes it, so the count of primacy claims read is printed, and a drop in that count after an edit is read before a
pass is believed (it was how a false pass of this check's first run on PL-LEAN was found). Run on its own docstring it
reads none of its four primacy sentences. Read by hand it failed on its own premise: its first cuts files listed
theta as primitive at the book's cut, where the book has it as what `rate` returns, an output booked as primitive. The cuts file lists each cut on one line:
  cut NAME: word word ...            the cut's stated alphabet (P)
  cut NAME derived: word word ...    named derived at that cut (D, no file)
  cut NAME code: GLOB GLOB ...       read declarations from code (Lean inductive/structure and constructors: P;
                                     Lean def/theorem, Python def/class, C functions: D)
  cutword NAME: word word ...        words that name the cut in a sentence

usage: projlint.py [--unread] CUTS FILE...      projlint.py --plant
"""
import re, sys, glob, os

PRIMACY = re.compile(r"\b(primitive|primitives|is given|are given|taken as given|the ground|grounds? (?:of|for)|"
                     r"grounded in|foundation|founded on|built on|built from|starts? from|prior to|fundamental|"
                     r"underl(?:ies|ie|ying)|first principles?)\b", re.I)
DERIVED_SAID = re.compile(r"\b(derived|derives|defined from|built out of|is a definition)\b", re.I)

def read_cuts(path):
    cuts, words = {}, {}
    for line in open(path, encoding="utf-8"):
        line = line.split("#", 1)[0].strip()
        m = re.match(r"(cut|cutword)\s+(\S+)(?:\s+(derived|code))?:\s*(.*)", line)
        if not m:
            continue
        kind, name, mode, rest = m.groups()
        if kind == "cutword":
            words[name] = rest.lower().split()
            continue
        c = cuts.setdefault(name, {"P": {}, "D": {}})
        if mode == "code":
            for g in rest.split():
                for f in sorted(glob.glob(g, recursive=True)):   # code globs are read from the working directory
                    read_code(f, c, f)
        else:
            for w in rest.split():
                c["D" if mode == "derived" else "P"][w.lower()] = "stated"
    return cuts, words

def read_code(f, c, rel):
    text = open(f, encoding="utf-8", errors="replace").read()
    def put(kind, name, pos):
        c[kind].setdefault(name.split(".")[-1].lower(), f"{rel}:{text.count(chr(10), 0, pos) + 1}")
    if f.endswith(".lean"):
        for m in re.finditer(r"^\s*(?:inductive|structure)\s+([^\s:(\[{]+)", text, re.M):
            put("P", m[1], m.start())
        for m in re.finditer(r"^\s*\|\s*([A-Za-z_][\w']*)", text, re.M):
            put("P", m[1], m.start())
        for m in re.finditer(r"^\s*(?:def|theorem|abbrev|instance)\s+([^\s:(\[{]+)", text, re.M):
            put("D", m[1], m.start())
    elif f.endswith(".py"):
        for m in re.finditer(r"^\s*(?:def|class)\s+(\w+)", text, re.M):
            put("D", m[1], m.start())
    elif f.endswith((".c", ".h", ".ino")):
        for m in re.finditer(r"^[\w\s\*]+?\b(\w+)\s*\([^;{]*\)\s*\{", text, re.M):
            put("D", m[1], m.start())

def sentences(path):
    text = open(path, encoding="utf-8", errors="replace").read()
    if path.endswith(".lean"):
        spans = [(m.start(1), m.group(1)) for m in re.finditer(r"/-[!-](.*?)-/", text, re.S)]
    else:
        text = re.sub(r"```.*?```", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
        spans = [(0, text)]
    for off, chunk in spans:
        # a table row, a list item and a heading are units of their own
        chunk = re.sub(r"\n(?=\s*(?:\||#|[-*] |\d+\. ))", ".\n", chunk)
        for m in re.finditer(r"[^.!?]+[.!?]?", chunk):
            s = m.group(0)
            if s.strip():
                yield text.count("\n", 0, off + m.start() + len(s) - len(s.lstrip())) + 1, " ".join(s.split())

def clauses(s):
    """each clause holding a primacy word: cut at ; : , and brackets"""
    return [clause(s, m) for m in PRIMACY.finditer(s)]

def clause(s, m):
    a = max([s.rfind(c, 0, m.start()) for c in ";:,()"] + [-1]) + 1
    ends = [i for i in (s.find(c, m.end()) for c in ";:,()") if i >= 0]
    return s[a:min(ends) if ends else len(s)]

def items(s, vocab):
    return set().union(*[items1(c, vocab) for c in clauses(s)])

def items1(s, vocab):
    out = {i for i in re.findall(r"`([^`\s]+)`", s) if re.fullmatch(r"[\w.'θ]+", i)}
    low = s.lower()
    for w in vocab:
        if re.search(r"(?<![\w`])" + re.escape(w) + r"(?![\w`])", low):
            out.add(w)
    return {i.split(".")[-1].strip("()").lower() for i in out if i.strip("()")}

def check(files, cuts, words):
    vocab = {w for c in cuts.values() for k in ("P", "D") for w, v in c[k].items() if v == "stated"}
    flags, claims, unread = [], 0, []
    for f in files:
        for line, s in sentences(f):
            if not PRIMACY.search(s):
                continue
            low = s.lower()
            named = any(re.search(r"\b" + re.escape(w) + r"\b", low) for ws in words.values() for w in ws)
            found = items(s, vocab)
            if not found:
                unread.append(f"{f}:{line}: UNREAD (no item named in the clause): {s[:150]}")
            for it in sorted(found):
                st = {n: ("P", c["P"][it]) if it in c["P"] else ("D", c["D"][it]) if it in c["D"] else ("-", "")
                      for n, c in cuts.items()}
                P = [n for n, v in st.items() if v[0] == "P"]
                D = [n for n, v in st.items() if v[0] == "D"]
                claims += 1
                where = "; ".join(f"{n} {v[0]}{(' ' + v[1]) if v[1] and v[1] != 'stated' else ''}" for n, v in st.items())
                if P and D and not named and not DERIVED_SAID.search(s):
                    flags.append(f"{f}:{line}: CROSSED `{it}` ({where}): {s[:150]}")
                elif not P and not D:
                    flags.append(f"{f}:{line}: IMPORTED `{it}` (in no cut): {s[:150]}")
    return flags, claims, unread

def plant():
    import tempfile
    d = tempfile.mkdtemp()
    open(os.path.join(d, "m.lean"), "w").write("structure R where\n  v : Nat\ndef mix (a b : R) : R := a\n")
    open(os.path.join(d, "cuts.txt"), "w").write(f"cut book: mix isolate rate\ncut lean code: {d}/m.lean\ncutword book: book\ncutword lean: lean\n")
    open(os.path.join(d, "a.md"), "w").write("Here `mix` is primitive.\n")
    open(os.path.join(d, "b.md"), "w").write("The model is built on `substance`.\n")
    open(os.path.join(d, "c.md"), "w").write("In the book, `mix` is primitive. In the Lean, `mix` is derived.\n")
    cuts, words = read_cuts(os.path.join(d, "cuts.txt"))
    fa, _, _ = check([os.path.join(d, "a.md")], cuts, words)
    fb, _, _ = check([os.path.join(d, "b.md")], cuts, words)
    fc, _, _ = check([os.path.join(d, "c.md")], cuts, words)
    ok = any("CROSSED" in x for x in fa) and any("IMPORTED" in x for x in fb) and not fc
    print("projlint plants:", "crossed caught;" if fa else "crossed MISSED;", "imported caught;" if fb else
          "imported MISSED;", "cut named passes" if not fc else "cut named FLAGGED")
    return 0 if ok else 1

def main(argv):
    if argv[:1] == ["--plant"]:
        return plant()
    show = argv[:1] == ["--unread"]
    argv = argv[1:] if show else argv
    cuts, words = read_cuts(argv[0])
    flags, claims, unread = check(argv[1:], cuts, words)
    for x in flags + (unread if show else []):
        print(x)
    print(f"projlint: {'PASS' if not flags else 'FLAGS'} ({claims} items in primacy claims read, {len(flags)} flags, "
          f"{len(unread)} primacy sentences with no item it can name (theta; --unread lists them), "
          f"{len(argv) - 1} files)")
    return 1 if flags else 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
