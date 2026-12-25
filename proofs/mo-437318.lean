import OMAStatements.S_mo_437318
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_437318.main := by
  refine ⟨?_, by decide, fun g hg ↦ ⟨by omega, by omega, by omega⟩⟩
  intro d hd
  constructor
  · intro h
    by_contra hne
    have hcases : d ≤ 3 ∨ 5 ≤ d := by omega
    rcases hcases with hle | hge
    · interval_cases d <;> norm_num at h
    · have h1 : 4 ≤ d - 1 := by omega
      have h2 : 3 ≤ d - 2 := by omega
      have : 12 ≤ (d - 1) * (d - 2) := by nlinarith
      omega
  · rintro rfl; norm_num
