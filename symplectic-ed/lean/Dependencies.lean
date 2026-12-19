import SP03

#print axioms SP03.std_blocks
#print axioms SP03.lie_iff
#print axioms SP03.polynomial_system
#print axioms SP03.normal_iff
#print axioms SP03.regular_quartic
#print axioms SP03.linear_reconstruction
#print axioms SP03.plane_count
#print axioms SP03.transverse_count
#print axioms SP03.generic_unique
#print axioms SP03.md_tangent
#print axioms SP03.radial_of_blocks
#print axioms SP03.scaled_no_pole
#print axioms SP03.vertex_recurrence
#print axioms SP03.stratum_coefficient
#print axioms SP03.collapse
#print axioms SP03.convolution
#print axioms SP03.invert_bundle
#print axioms SP03.degree_from_bundles
#print axioms SP03.four_tables
#print axioms SP03.invert_four
#print axioms SP03.degree_mod
#print axioms SP03.recover_four
#print axioms SP03.incompatible
#print axioms SP03.isolation
#print axioms SP03.separated
#print axioms SP03.no_kernel
#print axioms SP03.generic_near
#print axioms SP03.persist_one
#print axioms SP03.simple_lower_bound
#print axioms SP03.full_zero
#print axioms SP03.symplectic_lower_bound

open Lean
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SP03).isPrefixOf mod then
      for name in data.constNames do
        n := n+1
        let axs ← collectAxioms name
        unless axs.all (fun a => #[`Classical.choice, `propext, `Quot.sound].contains a) do
          throwError "Unexpected axioms in {mod}, {name}: {axs}"
  logInfo m!"Audited {n} declarations from SP03 modules."
