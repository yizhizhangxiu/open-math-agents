import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set
namespace YMR2Spectral
/-! Exact definitions from the patch of PR #234817. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C) (Δ_phys : ℝ),
    0 < Δ_phys →
    (∀ (ψ : T.H.carrier) (t : ℝ), 0 ≤ t →
      (∫ p in {p : Spacetime | 0 < time p}, Real.exp (-t * time p)
        ∂(T.theory.energyMomentum.diagonal ψ)) ≤
        ((T.theory.energyMomentum.diagonal ψ).real Set.univ) * Real.exp (-Δ_phys * t))

/-- The rate-independent finite-cutoff non-triviality: the positive-energy
    spectral projection of `T` is non-zero below some finite energy
    `cutoff > 0`. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C),
    ∃ cutoff : ℝ, 0 < cutoff ∧
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < cutoff} ≠ 0


end YMR2Spectral
