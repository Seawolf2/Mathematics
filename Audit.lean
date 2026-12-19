import SP03
import RE03
import PF01
import IE27
import TR03
import TridiscBohr
import Nystrom

/-! Run after lake build. Check all imported project declarations, including
private lemmas and generated declarations, for unexpected axiom dependencies. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SP03).isPrefixOf mod || (`RE03).isPrefixOf mod || (`PF01).isPrefixOf mod || (`IE27).isPrefixOf mod || (`TridiscBohr).isPrefixOf mod || (`Nystrom).isPrefixOf mod || (`TR03).isPrefixOf mod then
      modules := modules + 1
      for name in data.constNames do
        declarations := declarations + 1
        let axs ← collectAxioms name
        unless axs.all (fun a => #[`Classical.choice, `propext, `Quot.sound].contains a) do
          throwError "Unexpected axioms in {mod}, {name}: {axs}"
  logInfo m!"Checked {declarations} declarations in {modules} project modules."
