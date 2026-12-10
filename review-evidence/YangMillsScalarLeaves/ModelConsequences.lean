import ReductionEquivalence
import ZeroCoefficients
import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

namespace YangMillsReductionAudit

abbrev Leaf05 := OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H2_R1.H1
abbrev Leaf06 := OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H2_R1.H2
abbrev Leaf08 := OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H3_R1.H2

theorem second_iff_leaves : Second ↔ Leaf05 ∧ Leaf06 := by
  constructor
  · intro h
    constructor
    · intro g hn hg hw
      obtain ⟨C, hC, o, ho, T, hconv, hr⟩ := h g hn hg hw
      exact ⟨C, hC, o, ho, T, hconv, hr.wightman, hr.faithful, hr.injective,
        hr.acts, hr.covers, hr.represents, hr.normalized, hr.fullSupport⟩
    · rintro g hn hg ⟨C, hC, o, ho, T, hconv, _⟩
      exact h g hn hg ⟨C, hC, o, ho, T, hconv⟩
  · rintro ⟨ha, hb⟩
    exact OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H2_R1.main ha hb

theorem third_iff_leaf08 : Third ↔ Leaf08 := by
  constructor
  · rintro h g hn hg ⟨C, hC, o, ho, T, hc, hr, _⟩
    obtain ⟨C', hC', o', ho', T', hc', hr', hop⟩ := h g hn hg ⟨C, hC, o, ho, T, hc, hr⟩
    exact ⟨C', hC', o', ho', T', hc', hr', @hop.coefficients, @hop.remainder⟩
  · exact OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H3_R1.main
      OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H3_R1.solve_H1_zero_coefficients

/-- Document 12, section 6, with its common model construction as an explicit premise. -/
theorem leaves_of_model (build : ConstantModelExists) : Leaf05 ∧ Leaf06 ∧ Leaf08 := by
  obtain ⟨_, h2, h3⟩ := prefix_of_model build
  obtain ⟨h5, h6⟩ := second_iff_leaves.mp h2
  exact ⟨h5, h6, third_iff_leaf08.mp h3⟩

end YangMillsReductionAudit
