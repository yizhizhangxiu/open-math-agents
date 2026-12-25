import OMAStatements.S_oeis_a067745

open Nat OMA.S_oeis_a067745

-- First Lean proof by @ShoQo (#23984), following Robert Israel's argument in OEIS.
theorem OMA.solution : type_of% @OMA.S_oeis_a067745.main := by
  intro n hn
  let N := 3 * n - 2
  let v := N.factorization 2
  let o := N / 2 ^ v
  have hn3 : 2 ≤ 3*n := by omega
  have hn2 : 1 ≤ 2*n := by omega
  have hN : 0 < N := by dsimp [N]; omega
  have ho : 2^v * o = N := ordProj_mul_ordCompl_eq_self N 2
  have c₂ : Coprime o 2 := (coprime_ordCompl prime_two hN.ne').symm
  have od : o ∣ N := ⟨2^v, by rw [← ho, mul_comm]⟩
  have cₙ : Coprime o n := by
    have e : N + 2 = 3*n := by dsimp [N]; omega
    exact ((coprime_add_iff_right od).2 c₂).coprime_dvd_right
      (e ▸ dvd_mul_left n 3)
  have cₘ : Coprime o (2*n-1) := by
    apply Coprime.coprime_dvd_left od
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-2, 3, ?_⟩
    push_cast [N, Nat.cast_sub hn3, Nat.cast_sub hn2]
    omega
  have growth (k : ℕ) : 3*k+1 ≤ 4^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have dvd₄ : 2^v ∣ 4^(n-1) := by
    have le : 2^v ≤ 4^(n-1) := (le_of_dvd hN ⟨o, ho.symm⟩).trans
      (by dsimp [N]; have := growth (n-1); omega)
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul] at le ⊢
    exact (pow_dvd_pow_iff_le_right (by decide)).2 ((Nat.pow_le_pow_iff_right (by decide)).1 le)
  let D := n^(2*n-1) * (2*n-1) * 4^(n-1)
  have cD : Coprime o D := ((cₙ.pow_right _).mul_right cₘ).mul_right ((c₂.pow_right 2).pow_right _)
  obtain ⟨q, hq⟩ : 2^v ∣ D := dvd₄.mul_left _
  have Dpos : 0 < D := Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (by omega)) (pow_pos (by decide) _)
  have qpos : 0 < q := by rw [hq] at Dpos; exact pos_of_mul_pos_right Dpos (zero_le _)
  have cq := cD.coprime_dvd_right (hq ▸ dvd_mul_left q (2^v))
  change a n = (o : ℤ)
  have ha : a n = (Rat.divInt (N : ℤ) (D : ℤ)).num := by
    rw [a, Rat.divInt_eq_div]
    push_cast [N, D, Nat.cast_sub hn3, Nat.cast_sub hn2]
    rfl
  have cancel : Rat.divInt (N : ℤ) (D : ℤ) = Rat.divInt (o : ℤ) (q : ℤ) := by
    rw [← ho, hq]
    push_cast
    exact Rat.divInt_mul_left (by positivity)
  rw [ha, cancel, Rat.divInt_eq_div, Rat.num_div_eq_of_coprime (by exact_mod_cast qpos)
    (by simpa using cq)]
