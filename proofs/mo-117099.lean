import OMAStatements.S_mo_117099
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_117099.main := by
  constructor
  · intro A B _ _ _ _ d hd pull push hpp
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hinj : Function.Injective pull := by
      intro x y hxy
      have h1 := congrArg push hxy
      change (push.comp pull) x = (push.comp pull) y at h1
      rw [hpp] at h1
      change (d : ℚ) • x = (d : ℚ) • y at h1
      calc x = (d : ℚ)⁻¹ • ((d : ℚ) • x) := by rw [smul_smul, inv_mul_cancel₀ hd0, one_smul]
        _ = (d : ℚ)⁻¹ • ((d : ℚ) • y) := by rw [h1]
        _ = y := by rw [smul_smul, inv_mul_cancel₀ hd0, one_smul]
    refine ⟨hinj, LinearMap.finrank_le_finrank_of_injective hinj, fun hB a ↦ ?_⟩
    exact hinj (by rw [hB (pull a), map_zero])
  · intro D P Q _ _ _ cyc res hsurj hexact
    constructor
    · intro hQ p
      have hker : p ∈ res.ker := by change res p = 0; exact hQ (res p)
      rw [← hexact] at hker
      exact hker
    · intro hcyc q
      obtain ⟨p, rfl⟩ := hsurj q
      obtain ⟨d, rfl⟩ := hcyc p
      have hker : cyc d ∈ res.ker := by rw [← hexact]; exact ⟨d, rfl⟩
      exact hker
