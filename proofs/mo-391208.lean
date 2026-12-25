import OMAStatements.S_mo_391208
import Mathlib

namespace OMA.P_mo_391208

open OMA.S_mo_391208

lemma weightSum_dvd {n r : ℕ} (a : Fin n → ℕ) (hsl : isSL r a) (k : ℕ) :
    r ∣ weightSum r a k ∧ r * age r a k = weightSum r a k := by
  have hd : r ∣ weightSum r a k := by
    have hmod : weightSum r a k ≡ ∑ i : Fin n, k * a i [MOD r] := by
      unfold weightSum nWeight
      refine Nat.ModEq.symm ?_
      change (∑ i : Fin n, k * a i) % r = (∑ i : Fin n, (k * a i) % r) % r
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih =>
        rw [Finset.sum_cons, Finset.sum_cons, Nat.add_mod, ih]
        rw [← Nat.mod_mod (k * a x) r, ← Nat.add_mod]
        simp only [Nat.mod_mod]
    have hsl' : r ∣ ∑ i : Fin n, k * a i := by
      rw [← Finset.mul_sum]; exact dvd_mul_of_dvd_right hsl k
    exact (Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hsl')))
  exact ⟨hd, Nat.mul_div_cancel' hd⟩

lemma nWeight_add_inv {n r : ℕ} (hr : 0 < r) (a : Fin n → ℕ) (k : ℕ) (hk1 : 0 < k) (hk2 : k < r) (i : Fin n) :
    nWeight r a k i + nWeight r a (r - k) i = if nWeight r a k i ≠ 0 then r else 0 := by
  unfold nWeight
  have hsum_dvd : r ∣ k * a i + (r - k) * a i := by
    have he : k * a i + (r - k) * a i = r * a i := by rw [← add_mul, Nat.add_sub_cancel' (le_of_lt hk2)]
    rw [he]; exact dvd_mul_right r (a i)
  have hlt1 : (k * a i) % r < r := Nat.mod_lt _ hr
  have hlt2 : ((r - k) * a i) % r < r := Nat.mod_lt _ hr
  have hmod : ((k * a i) % r + ((r - k) * a i) % r) % r = 0 := by
    rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd hsum_dvd
  by_cases h0 : (k * a i) % r = 0
  · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, zero_add] at hmod ⊢
    rw [Nat.mod_eq_of_lt hlt2] at hmod; exact hmod
  · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
    have hpos : 0 < (k * a i) % r + ((r - k) * a i) % r := by omega
    have hlt_2r : (k * a i) % r + ((r - k) * a i) % r < 2 * r := by omega
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hq1 : q = 1 := by nlinarith
    rw [hq1, mul_one] at hq
    exact hq

end OMA.P_mo_391208

open OMA.P_mo_391208 OMA.S_mo_391208 in
theorem OMA.solution : type_of% @OMA.S_mo_391208.main := by
  refine ⟨fun n r a hsl k => weightSum_dvd a hsl k, ?_, ?_, ?_, ?_, ?_⟩
  · intro n r a hr hsl k hk1 hk2
    have h1 := (weightSum_dvd a hsl k).2
    have h2 := (weightSum_dvd a hsl (r - k)).2
    have hadd : weightSum r a k + weightSum r a (r - k) =
        r * (Finset.univ.filter fun i : Fin n => nWeight r a k i ≠ 0).card := by
      unfold weightSum
      rw [← Finset.sum_add_distrib]
      simp_rw [nWeight_add_inv hr a k hk1 hk2]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
    have hmul : r * (age r a k + age r a (r - k)) =
        r * (Finset.univ.filter fun i : Fin n => nWeight r a k i ≠ 0).card := by
      rw [mul_add, h1, h2, hadd]
    exact Nat.eq_of_mul_eq_mul_left hr hmul
  · intro n
    have hsl : isSL 2 (fun _ : Fin n => 1) ↔ 2 ∣ n := by simp [isSL]
    have hage : 2 ∣ n → age 2 (fun _ : Fin n => 1) 1 = n / 2 := fun _ => by
      simp [age, weightSum, nWeight]
    refine ⟨hsl, hage, fun hd hn => ?_, ?_, ?_, ?_⟩
    · constructor
      · intro ht
        have := ht ⟨1, by omega⟩ (by simp)
        rw [hage hd] at this; omega
      · intro h4 k hk
        have hk1 : k.val = 1 := by omega
        rw [hk1, hage hd]; omega
    · intro k hk
      have hk1 : k.val = 1 := by omega
      rw [hk1]; decide
    · decide
    · intro ht
      have := ht ⟨1, by omega⟩ (by decide)
      norm_num [age, weightSum, nWeight] at this
  · intro r hr; dsimp only
    have hsl : isSL r ![1, r - 1] := by
      simp only [isSL, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have : 1 + (r - 1) = r := by omega
      rw [this]
    have hage : ∀ k : Fin r, k.val ≠ 0 → age r ![1, r - 1] k.val = 1 := fun k hk => by
      unfold age weightSum nWeight
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_one]
      have h1 : k.val % r = k.val := Nat.mod_eq_of_lt k.isLt
      have h2 : (k.val * (r - 1)) % r = r - k.val := by
        have he : k.val * (r - 1) + k.val = k.val * r := by
          rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
        have hlt : r - k.val < r := by omega
        have he2 : k.val * (r - 1) = (k.val - 1) * r + (r - k.val) := by
          zify [show 1 ≤ r by omega, show 1 ≤ k.val by omega, show k.val ≤ r by omega]; ring
        rw [he2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
      rw [h1, h2, show k.val + (r - k.val) = r by omega, Nat.div_self (by omega)]
    refine ⟨hsl, hage, ?_⟩
    unfold numJunior
    have hset : (Finset.univ.filter fun k : Fin r => k.val ≠ 0 ∧ age r ![1, r - 1] k.val = 1) =
        Finset.univ.erase ⟨0, by omega⟩ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        ne_eq, Fin.ext_iff, Fin.val_mk, and_true]
      constructor
      · intro h; exact h.1
      · intro hk; exact ⟨hk, hage k hk⟩
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  · intro r hr; dsimp only
    have hsl : isSL r ![1, 1, r - 2] := by
      simp only [isSL, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have : 1 + 1 + (r - 2) = r := by omega
      rw [this]
    have hage : ∀ k : Fin r, k.val ≠ 0 →
        age r ![1, 1, r - 2] k.val = if 2 * k.val ≤ r then 1 else 2 := fun k hk => by
      unfold age weightSum nWeight
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one]
      have h1 : k.val % r = k.val := Nat.mod_eq_of_lt k.isLt
      rw [h1]
      by_cases hle : 2 * k.val ≤ r
      · rw [if_pos hle]
        have h2 : (k.val * (r - 2)) % r = r - 2 * k.val := by
          have he : k.val * (r - 2) = (k.val - 1) * r + (r - 2 * k.val) := by
            zify [show 2 ≤ r by omega, show 1 ≤ k.val by omega, hle]; ring
          rw [he, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [h2, show k.val + k.val + (r - 2 * k.val) = r by omega, Nat.div_self (by omega)]
      · rw [if_neg hle]
        have h2 : (k.val * (r - 2)) % r = 2 * r - 2 * k.val := by
          have he : k.val * (r - 2) = (k.val - 2) * r + (2 * r - 2 * k.val) := by
            have hk2 : 2 ≤ k.val := by omega
            zify [show 2 ≤ r by omega, hk2, show 2 * k.val ≤ 2 * r by omega]; ring
          rw [he, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [h2, show k.val + k.val + (2 * r - 2 * k.val) = 2 * r by omega,
          Nat.mul_div_cancel _ (by omega)]
    refine ⟨hsl, ?_, fun h3 => by
      subst h3
      refine ⟨by decide, by decide, by simp [age, weightSum, nWeight, Fin.sum_univ_three],
        by intro ht; have h := ht ⟨1, by omega⟩ (by simp)
           simp [age, weightSum, nWeight, Fin.sum_univ_three] at h⟩⟩
    · unfold numJunior
      symm
      rw [← show (Finset.Icc 1 (r / 2)).card = r / 2 by rw [Nat.card_Icc]; omega]
      apply Finset.card_bij (fun m hm => (⟨m, by rw [Finset.mem_Icc] at hm; omega⟩ : Fin r))
      · intro m hm
        rw [Finset.mem_Icc] at hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by dsimp; omega, ?_⟩
        rw [hage ⟨m, by omega⟩ (by dsimp; omega)]
        simp [show 2 * m ≤ r by omega]
      · intro m1 _ m2 _ h; exact congrArg Fin.val h
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [hage k hk.1] at hk
        split_ifs at hk with hle
        · exact ⟨k.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext rfl⟩
        · omega
  · intro n r a hr hsl hcop k hk1 hk2
    have hdual : age r a k + age r a (r - k) =
        (Finset.univ.filter fun i : Fin n => nWeight r a k i ≠ 0).card := by
      have h1 := (weightSum_dvd a hsl k).2
      have h2 := (weightSum_dvd a hsl (r - k)).2
      have hadd : weightSum r a k + weightSum r a (r - k) =
          r * (Finset.univ.filter fun i : Fin n => nWeight r a k i ≠ 0).card := by
        unfold weightSum; rw [← Finset.sum_add_distrib]
        simp_rw [nWeight_add_inv hr a k hk1 hk2]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
      exact Nat.eq_of_mul_eq_mul_left hr (by rw [mul_add, h1, h2, hadd])
    rw [hdual]
    have hall : (Finset.univ.filter fun i : Fin n => nWeight r a k i ≠ 0) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => by
        intro h0
        have hd : r ∣ k * a i := Nat.dvd_of_mod_eq_zero h0
        have hdk : r ∣ k := (hcop i).symm.dvd_of_dvd_mul_right hd
        exact not_le_of_gt hk2 (Nat.le_of_dvd hk1 hdk)
    rw [hall, Finset.card_fin]
