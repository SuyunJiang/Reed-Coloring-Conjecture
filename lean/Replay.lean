import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Run with lake env lean --run Replay.lean after lake build.
Only external dependencies are imported into the new environment. All
local declarations are submitted to the Lean kernel again. The Lean
axiom collector is then run across the full set of local declarations.
-/

open Lean

def projectModules : Array Name := #[
  `Reed.Base, `Reed.Exposure, `Reed.Degree, `Reed.Core, `Reed.Merge,
  `Reed.Counting, `Reed.Finish, `Reed.Tail, `Reed.Reserve, `Reed.Main,
  `Reed.Statement, `Reed, `Reed.Equivalence, `Reed.PathChecks, `Reed.Probability]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for mod in projectModules do
    let (data, _) ← readModuleData (← findOLean mod)
    for i in data.imports do
      unless projectModules.contains i.module do
        if i.module.getRoot == `Reed then
          throw <| IO.userError s!"Missing local module {i.module}"
        unless deps.any (·.module == i.module) do deps := deps.push i
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Non-replayable declaration {ci.name}"
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Unexpected axiom {ci.name}"
      decls := decls.insert ci.name ci
  for name in [`Reed.paper, `Reed.paper_partial, `Reed.theorem1_real, `Reed.corollary,
      `Reed.chromatic_bound_iff, `Reed.list_bound_iff, `Reed.partial_iff_induced,
      `Reed.theorem1_finite, `Reed.proposition2_finite, `Reed.corollary_finite,
      `Reed.arc_iff_neighborhood, `Reed.lemma3_path, `Reed.lemma4,
      `Reed.rainbow_iff_path, `Reed.lemma5_adj, `Reed.lemma5, `Reed.path_counts,
      `Reed.equation4, `Reed.class_replacement, `Reed.Reserve.paper_probability] do
    unless decls.contains name do throw <| IO.userError s!"Missing theorem {name}"
  let base ← importModules deps {}
  for (n, _) in decls do
    if base.contains n then throw <| IO.userError s!"Duplicate constant {n}"
  let checked ← base.replay decls
  let mut state : CollectAxioms.State := {}
  for (n, _) in decls do
    unless checked.contains n do throw <| IO.userError s!"Unchecked constant {n}"
    state := (((CollectAxioms.collect n).run checked).run state).2
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  for a in state.axioms do
    unless allowed.contains a do throw <| IO.userError s!"Unapproved axiom {a}"
  IO.println s!"Kernel replay passed. Modules = {projectModules.size}, declarations = {decls.size}"
  IO.println s!"Axioms used across the project = {state.axioms}"
