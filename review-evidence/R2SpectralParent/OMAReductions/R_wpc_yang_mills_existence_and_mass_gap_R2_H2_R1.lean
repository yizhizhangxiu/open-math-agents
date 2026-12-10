import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set

/-- Step 1: For every physical gap scale `Δ_phys > 0`, the positive-energy spectral measure
`T.theory.energyMomentum.diagonal ψ` satisfies the 3HCP/V256 OS4 Laplace cluster-decay bound
`∫_{E > 0} exp(-t E) dμ_ψ(E) ≤ μ_ψ(univ) * exp(-Δ_phys * t)` for all `t ≥ 0`, and has
non-trivial spectrum below some finite energy `cutoff > 0`. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C) (Δ_phys : ℝ),
    0 < Δ_phys →
    (∀ (ψ : T.H.carrier) (t : ℝ), 0 ≤ t →
      (∫ p in {p : Spacetime | 0 < time p}, Real.exp (-t * time p)
        ∂(T.theory.energyMomentum.diagonal ψ)) ≤
        ((T.theory.energyMomentum.diagonal ψ).real Set.univ) * Real.exp (-Δ_phys * t)) ∧
    (∃ cutoff : ℝ, 0 < cutoff ∧
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < cutoff} ≠ 0)

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H2_R1
