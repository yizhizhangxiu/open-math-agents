import OMAStatements.S_mo_247624
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247624.main := by
  intro p hp B _
  have hsplit : ∀ (a : B) (k m : ℕ), Nat.Coprime p m → (p ^ k * m) • a = 0 →
      ∃ a₁ a₂ : B, a = a₁ + a₂ ∧ p ^ k • a₁ = 0 ∧ m • a₂ = 0 := by
    intro a k m hcop h0
    have hcp : Nat.Coprime (p ^ k) m := hcop.pow_left k
    have hbez := Nat.gcd_eq_gcd_ab (p ^ k) m
    rw [hcp.gcd_eq_one] at hbez
    let u : ℤ := Nat.gcdA (p ^ k) m
    let v : ℤ := Nat.gcdB (p ^ k) m
    refine ⟨(v * (m : ℤ)) • a, (u * ((p ^ k : ℕ) : ℤ)) • a, ?_, ?_, ?_⟩
    · rw [← add_zsmul]
      have h1 : v * (m : ℤ) + u * ((p ^ k : ℕ) : ℤ) = 1 := by
        calc v * (m : ℤ) + u * ((p ^ k : ℕ) : ℤ)
            = ((p ^ k : ℕ) : ℤ) * u + (m : ℤ) * v := by ring
          _ = 1 := by simpa [u, v] using hbez.symm
      rw [h1, one_zsmul]
    · rw [← natCast_zsmul, ← mul_zsmul]
      have : ((p ^ k : ℕ) : ℤ) * (v * (m : ℤ)) = v * ((p ^ k * m : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, mul_zsmul, natCast_zsmul, h0, smul_zero]
    · rw [← natCast_zsmul, ← mul_zsmul]
      have : (m : ℤ) * (u * ((p ^ k : ℕ) : ℤ)) = u * ((p ^ k * m : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, mul_zsmul, natCast_zsmul, h0, smul_zero]
  refine ⟨hsplit, fun htors ↦ ?_⟩
  constructor
  · intro hall
    exact ⟨fun a _ ↦ hall a, fun a _ ↦ hall a⟩
  · rintro ⟨hp0, hnp0⟩ a
    obtain ⟨n, hn1, hna⟩ := htors a
    set k := n.factorization p
    set m := n / p ^ k
    have hpk_dvd : p ^ k ∣ n := (hp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mpr le_rfl
    have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, mul_zero] at hmul
      exact (Nat.ne_of_gt hn1) hmul.symm
    have hnotdvd : ¬ p ∣ m := by
      intro hd
      have hsucc : p ^ (k + 1) ∣ n := by
        rw [← hmul, pow_succ]
        exact Nat.mul_dvd_mul_left (p ^ k) hd
      have : Fact p.Prime := ⟨hp⟩
      have hle : k + 1 ≤ k := by
        have := (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega : n ≠ 0)).mp hsucc
        exact this
      omega
    have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnotdvd
    obtain ⟨a₁, a₂, rfl, h1, h2⟩ := hsplit a k m hcop (by rwa [hmul])
    rw [hp0 a₁ ⟨k, h1⟩, hnp0 a₂ ⟨m, hm1, hnotdvd, h2⟩, add_zero]
