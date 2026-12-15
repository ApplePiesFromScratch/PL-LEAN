import Lean
/-! The auditor. For every theorem in the named modules: the axioms Lean reports (collectAxioms), and what Lean does not
price: the distinctions the proof stands on, transitively. A constructor is a distinction drawn (priced REIFY 1, as
PROCESS.py prices a reification); an inductive type is an alphabet declared; a definition unfolded is a step taken. -/
open Lean Elab Command

structure Bill where
  ctors : Nat := 0
  types : Nat := 0
  defs : Nat := 0
  thms : Nat := 0
  recs : Nat := 0
  quots : Nat := 0
  axioms : Array Name := #[]

def usedBy (ci : ConstantInfo) : Array Name :=
  let v := match ci with
    | .thmInfo t => t.value.getUsedConstants
    | .defnInfo d => d.value.getUsedConstants
    | .opaqueInfo o => o.value.getUsedConstants
    | _ => #[]
  let extra := match ci with
    | .ctorInfo c => #[c.induct]
    | .recInfo r => r.all.toArray
    | .inductInfo i => i.ctors.toArray
    | _ => #[]
  ci.type.getUsedConstants ++ v ++ extra

def bill (env : Environment) (start : Name) : Bill := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[start]
  let mut b : Bill := {}
  let mut fuel := 1000000
  while todo.size > 0 && fuel > 0 do
    fuel := fuel - 1
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => pure ()
    | some ci =>
      match ci with
      | .ctorInfo _ => b := { b with ctors := b.ctors + 1 }
      | .inductInfo _ => b := { b with types := b.types + 1 }
      | .defnInfo _ => b := { b with defs := b.defs + 1 }
      | .opaqueInfo _ => b := { b with defs := b.defs + 1 }
      | .thmInfo _ => b := { b with thms := b.thms + 1 }
      | .recInfo _ => b := { b with recs := b.recs + 1 }
      | .quotInfo _ => b := { b with quots := b.quots + 1 }
      | .axiomInfo _ => b := { b with axioms := b.axioms.push n }
      for c in usedBy ci do
        unless seen.contains c do todo := todo.push c
  return b

def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `_this

/-- `#audit Prefix`: one line per theorem whose module starts with Prefix -/
elab "#audit " p:ident : command => do
  let env ← getEnv
  let pre := p.getId
  let mut rows : Array (Name × Name) := #[]
  for (n, ci) in env.constants.toList do
    let carries := match ci with
      | .thmInfo _ => true
      | .defnInfo _ => true
      | .axiomInfo _ => true
      | _ => false
    if carries then
      let m := modOf env n
      if pre.isPrefixOf m && !n.isInternal then rows := rows.push (m, n)
  rows := rows.qsort (fun a b => toString a.2 < toString b.2)
  for (m, n) in rows do
    let ax ← Lean.collectAxioms n
    let b := bill env n
    logInfo m!"AUDIT {m} {n} axioms=[{String.intercalate "," (ax.toList.map toString)}] ctors={b.ctors} types={b.types} defs={b.defs} thms={b.thms} recs={b.recs} quot={b.quots}"

/-- `#why thm ax`: one path of constants from a theorem to an axiom -/
elab "#why " t:ident a:ident : command => do
  let env ← getEnv
  let mut parent : Std.HashMap Name Name := {}
  let mut q : Array Name := #[t.getId]
  let mut i := 0
  let mut seen : NameSet := ({} : NameSet).insert t.getId
  let mut found := false
  while i < q.size && !found do
    let n := q[i]!
    i := i + 1
    if n == a.getId then found := true; break
    if let some ci := env.find? n then
      for c in usedBy ci do
        unless seen.contains c do
          seen := seen.insert c; parent := parent.insert c n; q := q.push c
  let mut path : List Name := []
  let mut cur := a.getId
  while found && cur != t.getId do
    path := cur :: path
    cur := parent.getD cur t.getId
  if found then
    logInfo m!"WHY {t.getId} -> {a.getId}: {(t.getId :: path).map toString |> String.intercalate " > "}"
  else
    logInfo m!"WHY {t.getId} -> {a.getId}: no path"

/-- `#leans Prefix`: every theorem outside Prefix reached by the declarations in modules starting with Prefix:
what the work stands on that it did not prove itself -/
elab "#leans " p:ident : command => do
  let env ← getEnv
  let pre := p.getId
  let mut starts : Array Name := #[]
  for (n, ci) in env.constants.toList do
    match ci with
    | .thmInfo _ | .defnInfo _ =>
      if pre.isPrefixOf (modOf env n) && !n.isInternal then starts := starts.push n
    | _ => pure ()
  let mut seen : NameSet := {}
  let mut todo := starts
  let mut outside : NameSet := {}
  while todo.size > 0 do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      if let .thmInfo _ := ci then
        unless pre.isPrefixOf (modOf env n) do outside := outside.insert n
      for c in usedBy ci do
        unless seen.contains c do todo := todo.push c
  let names := outside.toList.map toString |>.toArray.qsort (· < ·)
  logInfo m!"LEANS {names.size}: {String.intercalate " " names.toList}"

/-- `#tolls Prefix`: one line per theorem whose module starts with Prefix, listing its hypotheses: the binders of its
type whose own type is a proposition, as the kernel holds them (no definition unfolded, so a conclusion `¬ P` or
`a ≠ b` stays a conclusion). tools/tolls.py compares them with the prose that cites the theorem. -/
elab "#tolls " p:ident : command => do
  let env ← getEnv
  let pre := p.getId
  let mut rows : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let .thmInfo _ := ci then
      if pre.isPrefixOf (modOf env n) && !n.isInternal then rows := rows.push n
  rows := rows.qsort (fun a b => toString a < toString b)
  for n in rows do
    let some ci := env.find? n | continue
    let hs ← liftTermElabM <| Meta.forallTelescope ci.type fun xs _ => do
      let mut out : Array String := #[]
      for x in xs do
        let t ← Meta.inferType x
        if ← Meta.isProp t then
          let f ← Meta.ppExpr t
          out := out.push (" ".intercalate (((toString f).splitOn "\n").map (fun s => s.trimAscii.toString)))
      return out
    logInfo m!"TOLL {n} | {" ;; ".intercalate hs.toList}"

/-- `#iffuse Prefix`: one line per theorem whose module starts with Prefix and whose proof term is `Iff.intro mp mpr`
under its binders: does each direction's proof use its premise? A direction that does not proves its side alone, and
any two true (or two false) statements are joined that way. A proof whose term is not `Iff.intro` at the head (a
lemma applied, `Iff.rfl`) is listed as NOTREAD. tools/iffuse.py reads the lines. -/
def iffDirs (e : Expr) : MetaM (Option (Bool × Bool)) := do
  let e ← instantiateMVars e
  Meta.lambdaTelescope e fun _ body => do
    let body := body.headBeta
    if body.isAppOfArity ``Iff.intro 4 then
      let uses (d : Expr) : Bool := match d with
        | .lam _ _ b _ => b.hasLooseBVar 0
        | _ => true
      return some (uses (body.getArg! 2), uses (body.getArg! 3))
    else return none

elab "#iffuse " p:ident : command => do
  let env ← getEnv
  let pre := p.getId
  let mut rows : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let .thmInfo t := ci then
      if pre.isPrefixOf (modOf env n) && !n.isInternal then
        let ty ← liftTermElabM <| Meta.forallTelescope t.type fun _ c => pure c
        if ty.isAppOfArity ``Iff 2 then rows := rows.push n
  rows := rows.qsort (fun a b => toString a < toString b)
  for n in rows do
    let some (.thmInfo t) := env.find? n | continue
    match ← liftTermElabM (iffDirs t.value) with
    | some (a, b) => logInfo m!"IFF {n} forward={if a then "uses" else "UNUSED"} backward={if b then "uses" else "UNUSED"}"
    | none => logInfo m!"IFF {n} NOTREAD"
