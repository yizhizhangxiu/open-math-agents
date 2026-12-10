# R2 spectral leaf counterexamples

Evidence for upstream issue #246130 and reduction #234817. The bodies of H1 and H2 in ExactR2SpectralSignatures.lean were compared with the upstream reduction. RawHierarchy.lean proves both negations and VacuumOnlyAxioms.lean verifies W0-W3 for the energy-zero model.

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Use a LEAN_PATH containing this directory and the built Mathlib and dependency modules. From this directory build each module with lean -o <module>.olean <module>.lean, in this order:

1. OMAStatements/S_wpc_yang_mills_existence_and_mass_gap
2. ZeroWilsonWitness, WilsonObstruction, ExactR2SpectralSignatures, DiracPVM, SpectralRepair, LeafModels, RawHierarchy, VacuumOnlyAxioms, DenseLateBound
3. Audit

The original root declaration has its upstream placeholder. Audit.lean checks 17 declarations; their only axioms are propext, Classical.choice and Quot.sound.
