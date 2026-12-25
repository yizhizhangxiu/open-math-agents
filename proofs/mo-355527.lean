import OMAStatements.S_mo_355527
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355527.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ D
    dsimp only
    refine ⟨fun x ↦ by simp, fun a ha b hb x ↦ ?_, fun a ha x ↦ ?_⟩
    · rw [ha x, hb (a + x), ← add_assoc, add_comm b a, add_assoc]
    · have := ha (-a + x)
      rw [add_neg_cancel_left] at this
      exact this.symm
  · intro A _ H D
    constructor
    · intro hinv
      refine ⟨QuotientAddGroup.mk '' D, ?_⟩
      ext x
      constructor
      · intro hx; exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, heq⟩
        have hdiff : -y + x ∈ H := QuotientAddGroup.eq.mp heq
        have hres := (hinv (-y + x) hdiff y).mp hy
        rwa [add_comm (-y) x, add_assoc, neg_add_cancel, add_zero] at hres
    · rintro ⟨D', rfl⟩ h hh x
      simp only [Set.mem_preimage]
      have heq : (QuotientAddGroup.mk (h + x) : A ⧸ H) = QuotientAddGroup.mk x := by
        rw [QuotientAddGroup.eq]
        have : -(h + x) + x = -h := by abel
        rw [this]
        exact H.neg_mem hh
      rw [heq]
  · intro R _ d h g₁ g₂ hg₂ hd
    have hpow0 : ∀ k : ℕ, g₁ + 1 ≤ k → d ^ k = 0 := fun k hk ↦ by
      obtain ⟨t, rfl⟩ : ∃ t, k = (g₁ + 1) + t := ⟨k - (g₁ + 1), by omega⟩
      rw [pow_add, hd, zero_mul]
    refine ⟨hpow0 (g₁ + g₂) (by omega), fun hh ↦ ?_⟩
    have hpowh0 : ∀ k : ℕ, g₂ + 1 ≤ k → h ^ k = 0 := fun k hk ↦ by
      obtain ⟨t, rfl⟩ : ∃ t, k = (g₂ + 1) + t := ⟨k - (g₂ + 1), by omega⟩
      rw [pow_add, hh, zero_mul]
    rw [add_pow]
    rw [Finset.sum_eq_single g₁]
    · rw [show g₁ + g₂ - g₁ = g₂ by omega]; ring
    · intro k hk hne
      have hk_le : k ≤ g₁ + g₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hgt : g₁ + 1 ≤ k
      · rw [hpow0 k hgt, zero_mul, zero_mul]
      · have hlt : g₂ + 1 ≤ g₁ + g₂ - k := by omega
        rw [hpowh0 (g₁ + g₂ - k) hlt, mul_zero, zero_mul]
    · intro habs
      exact absurd (Finset.mem_range.mpr (by omega)) habs
