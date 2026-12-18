import PF01
open PF01

-- Pin the principal statements to the matrix defined in Basic.lean.
example : ¬ Feasible (meet 9 4 5) 4 := no_four_nine
example : 5 ≤ psdRank (meet 9 4 5) ∧ psdRank (meet 9 4 5) ≤ 6 := interval_nine
example : 4 ≤ psdRank (meet 7 3 4) ∧ psdRank (meet 7 3 4) ≤ psdRank (meet 8 4 4) ∧
    psdRank (meet 8 4 4) ≤ 5 := seven_eight
example (n : ℕ) (h : 9 ≤ n) : 5 ≤ psdRank (meet n (n/2) (n-n/2)) := lower_from_nine h

open Lean in
run_cmd do
  let env ← getEnv
  let mut ds : Nat := 0
  let mut ms : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`PF01).isPrefixOf mod then
      ms := ms + 1
      for name in data.constNames do
        ds := ds + 1
        let axs ← collectAxioms name
        unless axs.all (fun a => #[`Classical.choice, `propext, `Quot.sound].contains a) do
          throwError "Unexpected axioms in {mod}, {name}: {axs}"
  unless ms ≥ 12 do
    throwError "Missing PF01 modules"
  logInfo m!"Checked {ds} declarations across {ms} PF01 modules."
