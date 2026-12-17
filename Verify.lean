import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Run after `lake build` with `lake env lean --run Verify.lean`.
Load only the dependencies of Topometric, replay its declarations in that
environment, then audit transitive axiom dependencies in the replayed environment.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (mod, _) ← readModuleData (← findOLean `Topometric)
  let base ← importModules mod.imports {} 0
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for c in mod.constants do
    if c.isUnsafe || c.isPartial then continue
    if let .axiomInfo _ := c then
      throw <| IO.userError s!"Local axiom {c.name}"
    decls := decls.insert c.name c
  for n in [`TopometricCounterexample.counterexample, `TopometricCounterexample.uniformMetric,
            `TopometricCounterexample.sublevel_closed, `TopometricCounterexample.refines,
            `TopometricCounterexample.countable, `TopometricCounterexample.infinite,
            `TopometricCounterexample.distance_spectrum, `TopometricCounterexample.bounded,
            `TopometricCounterexample.complete, `TopometricCounterexample.near,
            `TopometricCounterexample.individual_gap, `TopometricCounterexample.sharp_gap] do
    unless decls.contains n do
      throw <| IO.userError s!"Missing declaration {n}"
  let checked ← Environment.replay decls base
  let mut audit : CollectAxioms.State := {}
  for (n, _) in decls do
    unless checked.contains n do
      throw <| IO.userError s!"Replay omitted {n}"
    let (_, state) := ((CollectAxioms.collect n).run checked).run audit
    audit := state
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for ax in audit.axioms do
    unless allowed.contains ax do
      throw <| IO.userError s!"Unexpected dependency {ax}"
  IO.println s!"Kernel replay succeeded for {decls.size} safe, nonpartial declarations."
  IO.println s!"Axioms used: {audit.axioms}"
