import RE03
open Lean

/- Check the transitive axiom set of every exported or private declaration in our modules. -/
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut count : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`RE03).isPrefixOf name then
      modules := modules + 1
      logInfo m!"{name}: {data.constNames.size} declarations"
      for c in data.constNames do
        count := count + 1
        let axs ← collectAxioms c
        unless axs.all (fun a => #[`propext, `Quot.sound, `Classical.choice].contains a) do
          throwError "unexpected dependencies for {c}: {axs}"
  unless modules ≥ 7 ∧ count > 0 do
    throwError "incomplete module inventory"
  logInfo m!"Audited {count} declarations from {modules} RE03 modules."
