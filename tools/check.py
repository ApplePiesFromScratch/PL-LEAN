"""gate: each check with a planted fault that must flip it; a plant on a check that already fails is reported vacuous."""
import re, glob, subprocess, sys

def rows(path="audit.txt"):
    out = []
    for line in open(path):
        m = re.match(r"(\S+) (\S+) axioms=\[([^\]]*)\] ctors=(\d+)", line)
        if m:
            r = dict(mod=m[1], name=m[2], ax=[a for a in m[3].split(",") if a], ctors=int(m[4]))
            r.update({k: int(v) for k, v in re.findall(r"(types|defs|thms|recs|quot)=(\d+)", line)})
            out.append(r)
    return out

def declared(globpat="PLC/*.lean"):
    names = set()
    for f in glob.glob(globpat):
        names |= set(re.findall(r"^\s*(?:theorem|def|structure|inductive|axiom|abbrev|instance)\s+([^\s:(\[{]+)",
                                open(f).read(), re.M))
    return names

DECL = declared()
hand = lambda r: r["mod"].startswith("PLC") and r["name"].split(".")[-1] in DECL

def A1(R): return len([r for r in R if hand(r)]) > 0 and all(not r["ax"] for r in R if hand(r))
def NOTAC(src=None):
    text = src if src is not None else "".join(re.sub(r"/-.*?-/|--[^\n]*", "", open(f).read(), flags=re.S)
                                               for f in glob.glob("PLC/*.lean"))
    return not re.search(r"\b(simp|omega|aesop|linarith|norm_num|grind)\b", text)
def A4(R):
    d = {r["name"]: r["ax"] for r in R}
    return ("propext" in d.get("Plants.core_assoc", []) and "propext" in d.get("Plants.by_simp", [])
            and "propext" in d.get("Plants.by_omega", []) and "sorryAx" in d.get("Plants.unpaid", [])
            and d.get("Plants.quietly") == ["Plants.quietly"]
            and "Quot.sound" in d.get("Plants.fun_identity", [])
            and d.get("Plants.lean_invalid") == ["Plants.decree"] and d.get("Plants.lean_valid") == ["Plants.decree"])
def KEY(R):
    d = {r["name"]: r["ax"] for r in R}
    keys = ["PLC.G.back_fwd", "PLC.G.fwd_v", "PLC.G.backAcc_back", "PLC.G.sweep", "PLC.G.x5_rate_backward",
            "PLC.G.rate_at_w1", "PLC.G.step", "PLC.Z.mul_assoc", "PLC.N.mul_assoc",
            "PLC.G.backV_annot", "PLC.G.tape_sweep", "PLC.K.mul_congr", "PLC.K.k4_plane_commutes",
            "PLC.K.k6_total_B", "PLC.K.k8_one_pin_same", "PLC.Ring.sound", "PLC.Ring.broken",
            "PLC.Z.no_zero_div", "PLC.GD.valQ_ok", "PLC.GD.backQ_rateQ", "PLC.GD.example_rate",
            "PLC.GD.example_back", "PLC.GD.hidden_refusal",
            "PLC.Identity.nudge_mix_self", "PLC.Identity.agree_everywhere", "PLC.Identity.distinct",
            "PLC.Bridge.crossing", "PLC.Bridge.pays", "PLC.Bridge.witness_differs", "PLC.Bridge.toll_dropped",
            "PLC.Bridge.stipulated_any", "PLC.Bridge.unpaid", "PLC.Bridge.no_free_crossing",
            "PLC.Godel.lawvere", "PLC.Godel.cantor", "PLC.Godel.first", "PLC.Godel.second",
            "PLC.Godel.lnot_fixed", "PLC.Godel.diagonal_refuses", "PLC.Godel.lists_own_diagonal",
            "PLC.Godel.liar_refuses", "PLC.Godel.grounded_holds", "PLC.Godel.special",
            "PLC.Godel.collapsed", "PLC.Godel.bool_model", "PLC.Identity.history_tells",
            "PLC.Slash.slash_same", "PLC.Slash.imp_is", "PLC.Slash.neg_is", "PLC.Slash.or_is", "PLC.Slash.and_is",
            "PLC.Slash.dia_is", "PLC.StmtPrice.maxN_eq_max", "PLC.StmtPrice.minN_eq_min",
            "PLC.StmtPrice.max_add_min_via_bridge", "PLC.StmtPrice.equiv_cond", "PLC.StmtPrice.not_equiv_uncond",
            "PLC.StmtPrice.not_endonly_eq_valQ", "PLC.StmtPrice.equiv_fwd_back5", "PLC.StmtPrice.equiv_rate_back",
            "PLC.StmtPrice.not_s_rate_uncond", "PLC.StmtPrice.not_s_back_uncond"]
    return all(d.get(k) == [] for k in keys)

def BARS(R):
    """PLC.StmtPrice's bars L1, L2, L7, read from the audit"""
    d = {r["name"]: r for r in R}
    g = lambda n: d.get(n, {})
    bridges = ["PLC.StmtPrice.maxN_eq_max", "PLC.StmtPrice.minN_eq_min", "PLC.StmtPrice.max_add_min_via_bridge"]
    L1 = all(g(n).get("ax") == [] for n in bridges) and g("PLC.StmtPrice.max_add_min_via_bridge").get("thms", 99) < 73
    L2 = g("Plants.stmtprice_maxN_eq_max_funext").get("ax") == ["Quot.sound"]
    t = g("PLC.StmtPrice.maxN_add_minN")
    L7 = (t.get("ax"), t.get("thms"), t.get("defs"), t.get("quot")) == ([], 10, 34, 0)
    return L1 and L2 and L7

def plant_bill(r):
    if r["name"] == "PLC.StmtPrice.max_add_min_via_bridge": r["thms"] = 73

def mutate(R, f):
    R = [dict(r) for r in R]
    for r in R: f(r)
    return R

def plant_axiom(r):
    if r["name"] == "PLC.G.back_fwd": r["ax"] = ["propext"]
def plant_hide(r):
    if r["name"] == "Plants.by_simp": r["ax"] = []
def plant_drop(r):
    if r["name"] == "PLC.G.sweep": r["name"] = "PLC.G.sweep_gone"

def NOLABEL(srcs=None):
    """R3: normal forms appear in no claim outside Ring.lean (they are a route inside proofs only)"""
    srcs = srcs if srcs is not None else {f: open(f).read() for f in glob.glob("PLC/*.lean") if not f.endswith("Ring.lean")}
    return not any(re.search(r"\bRing\.(norm|pinsert|padd|pmul|tmul|mmul|minsert)\b|\bnorm\s", s) for s in srcs.values())

CHECKS = [("A1 every PLC declaration written by hand: no axioms", A1, lambda R: A1(mutate(R, plant_axiom))),
          ("A1t no simp/omega/aesop/linarith/norm_num/grind in PLC code", lambda R: NOTAC(),
           lambda R: NOTAC("theorem t : 1 = 1 := by simp")),
          ("A3 key theorems present and axiom-free", KEY, lambda R: KEY(mutate(R, plant_drop))),
          ("A4 planted faults flagged", A4, lambda R: A4(mutate(R, plant_hide))),
          ("B1 StmtPrice bars L1, L2, L7 hold in the audit", BARS, lambda R: BARS(mutate(R, plant_bill))),
          ("R3 normal forms in no claim outside Ring.lean", lambda R: NOLABEL(),
           lambda R: NOLABEL({"x.lean": "theorem t : Ring.norm e = Ring.norm f := rfl"}))]

if __name__ == "__main__":
    R, ok = rows(), True
    for name, fn, bad in CHECKS:
        g, b = fn(R), bad(R)
        note = "plant vacuous: real check already fails" if not g else ("plant caught" if not b else "PLANT MISSED")
        ok &= g and not b
        print("[%s] %s (%s)" % ("PASS" if g else "FAIL", name, note))
    print("hand-written PLC declarations:", len([r for r in R if hand(r)]), "| rows:", len(R))
    print("verdict", "PASS" if ok else "FAIL")
