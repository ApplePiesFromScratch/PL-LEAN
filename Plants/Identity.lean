import PLC.Identity
/-! Planted: the step from agreement to identity. `funext` turns `agree_everywhere` into one procedure; Lean derives
`funext` from `Quot.sound`, and the gate must flag it. -/
namespace Plants
theorem fun_identity :
    (fun env i => PLC.G.fwd env i PLC.Identity.doubled) = (fun env i => PLC.G.fwd env i PLC.Identity.scaled) :=
  funext fun env => funext fun i => PLC.Identity.agree_everywhere env i
end Plants
