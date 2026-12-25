import OMAStatements.S_mo_307630
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_307630.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R V V₀ _ _ _ _ _ I I₀ p E hsym horth hEE hpull D m
    have hEp : I E (p D) = 0 := by rw [hsym, horth]
    refine ⟨?_, ?_, ?_⟩
    · simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
        hpull, horth, hEp, hEE, smul_eq_mul]
      ring
    · simp only [map_sub, LinearMap.sub_apply, horth, map_smul, LinearMap.smul_apply,
        hEE, smul_eq_mul]
      ring
    · simp only [map_sub, LinearMap.sub_apply, hpull, horth, hEp, hEE]
      ring
  · intro R V _ _ _ I K E hKE hEE
    rw [map_add, LinearMap.add_apply, hKE, hEE]
    ring
  · intro R _ s c e d h
    exact ⟨by linear_combination h, by linear_combination d * h⟩
