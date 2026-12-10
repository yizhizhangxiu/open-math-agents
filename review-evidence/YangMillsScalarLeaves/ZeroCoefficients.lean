import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H3_R1
import Mathlib

/-! Archive item 07. The theorem uses the historical H1 declaration directly. -/

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter Set MeasureTheory Function
open scoped Topology BigOperators Classical

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H3_R1

noncomputable section

theorem solve_H1_zero_coefficients : H1 := by
  intro g hn hg hpre
  rcases hpre with ⟨C, hC, order, ho, T, hconv, hrec⟩
  let T' : Hierarchy C := { T with
    coefficient := by
      intros
      exact 0 }
  refine ⟨C, hC, order, ho, T', ?_, ?_, ?_⟩
  · exact hconv
  · exact ⟨hrec.wightman, hrec.faithful, hrec.injective,
      hrec.acts, hrec.covers, hrec.represents, hrec.normalized,
      hrec.fullSupport, hrec.permutation, hrec.smooth,
      hrec.characterContinuity, hrec.mixture, hrec.analytic,
      hrec.root, hrec.boundary⟩
  · intro I inst a M η ε hM hη hε j i
    have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r :=
      self_mem_nhdsWithin
    filter_upwards [hpos] with r hr
    intro x o hwithin
    change ‖(0 : ℂ)‖ ≤ r ^ ((j : ℝ) - T'.weight a - ε)
    rw [norm_zero]
    exact Real.rpow_nonneg hr.le _

#print axioms solve_H1_zero_coefficients

end
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H3_R1
