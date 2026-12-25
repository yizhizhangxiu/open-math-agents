import OMAStatements.S_mo_359738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_359738.main := by
  refine ⟨?_, ?_, fun r ↦ by omega⟩
  · intro A _ htors
    constructor
    · intro h _ _ a _; exact h a
    · intro hprim a
      obtain ⟨n, hn1, hna⟩ := htors a
      have hgen : ∀ m : ℕ, ∀ x : A, 1 ≤ m → m • x = 0 → x = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          intro x hm1 hmx
          by_cases h1 : m = 1
          · subst h1; simpa using hmx
          · have hmin_prime : Nat.Prime m.minFac := Nat.minFac_prime h1
            set p := m.minFac
            have hpdvd : p ∣ m := Nat.minFac_dvd m
            set k := m.factorization p
            set q := m / p ^ k
            have hpk_dvd : p ^ k ∣ m :=
              (hmin_prime.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
            have hmul : p ^ k * q = m := Nat.mul_div_cancel' hpk_dvd
            have hq1 : 1 ≤ q := by
              by_contra h0
              have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
              rw [hq0, mul_zero] at hmul
              exact (Nat.ne_of_gt hm1) hmul.symm
            have hq_lt : q < m := by
              have hk1 : 1 ≤ k := by
                have : Fact p.Prime := ⟨hmin_prime⟩
                exact Nat.Prime.factorization_pos_of_dvd hmin_prime (by omega) hpdvd
              have hpk_gt1 : 1 < p ^ k := by
                calc 1 < p := hmin_prime.one_lt
                  _ = p ^ 1 := (pow_one p).symm
                  _ ≤ p ^ k := Nat.pow_le_pow_right hmin_prime.pos hk1
              nlinarith
            have hpx : p ^ k • (q • x) = 0 := by rwa [← mul_smul, hmul]
            have hqx : q • x = 0 := hprim p hmin_prime (q • x) ⟨k, hpx⟩
            exact ih q hq_lt x hq1 hqx
      exact hgen n a hn1 hna
  · intro cd r
    constructor
    · constructor
      · intro h
        refine ⟨by omega, fun ⟨k, hk⟩ ↦ by omega⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.even_or_odd cd with hev | ⟨k, hk⟩
        · have := h2 hev; rcases hev with ⟨m, rfl⟩; omega
        · omega
    · intro hcd; subst hcd; omega
