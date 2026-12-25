import OMAStatements.S_mo_462827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462827.main := by
  intro R M _ _ _ D₁ D₂ hD1 _
  refine ⟨?_, ?_, ?_⟩
  · intro n₁ n₂ h1 h2 r m
    simp only [AddMonoidHom.sub_apply, h1 r m, h2 r m, smul_sub]
    abel
  · intro n₁ n₂ hcomm h1 h2 r m
    have h12 : n₁ (n₂ (r • m)) = D₁ (D₂ r) • m + D₂ r • n₁ m + D₁ r • n₂ m + r • n₁ (n₂ m) := by
      rw [h2 r m, map_add, h1 (D₂ r) m, h1 r (n₂ m)]
      abel
    have h21 : n₂ (n₁ (r • m)) = D₂ (D₁ r) • m + D₁ r • n₂ m + D₂ r • n₁ m + r • n₂ (n₁ m) := by
      rw [h1 r m, map_add, h2 (D₁ r) m, h2 r (n₁ m)]
      abel
    rw [h12, h21, hcomm r, smul_sub]
    abel
  · intro n₁ h1 k r m
    have hD1_one : D₁ 1 = 0 := by
      have h := hD1 1 1; rw [mul_one, one_mul, mul_one] at h
      exact add_left_cancel (a := D₁ 1) (by simpa using h.symm)
    cases k with
    | zero => simp [hD1_one]
    | succ t =>
      have hpow : ∀ n : ℕ, D₁ (r ^ (n + 1)) = ((n + 1 : ℕ) : R) * r ^ n * D₁ r := by
        intro n
        induction n with
        | zero => simp
        | succ u ihu =>
          rw [pow_succ, hD1, ihu, pow_succ]
          push_cast; ring
      rw [h1 (r ^ (t + 1)) m, Nat.add_sub_cancel, hpow t]
