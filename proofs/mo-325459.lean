import OMAStatements.S_mo_325459
import Mathlib

namespace OMA.P_mo_325459

open OMA.S_mo_325459

end OMA.P_mo_325459

open OMA.P_mo_325459 OMA.S_mo_325459 in
theorem OMA.solution : type_of% @OMA.S_mo_325459.main := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩
  · intro n d k
    cases k with
    | zero => simp [chernHyp]
    | succ m =>
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, ↓reduceIte, mul_one]
      have hrest : (∑ i ∈ Finset.range (m + 1),
          chernHyp n d i * (if m + 1 - i = 0 then (1 : ℤ) else if m + 1 - i = 1 then d else 0)) =
          chernHyp n d m * (d : ℤ) := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro i hi hne
          rw [Finset.mem_range] at hi
          have h1 : m + 1 - i ≠ 0 := by omega
          have h2 : m + 1 - i ≠ 1 := by omega
          simp [h1, h2]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim
      rw [hrest]
      have h1 : chernHyp n d (m + 1) = (Nat.choose (n + 2) (m + 1) : ℤ) +
          ∑ k ∈ Finset.range (m + 1), (Nat.choose (n + 2) (m - k) : ℤ) * (-d : ℤ) ^ (k + 1) := by
        rw [chernHyp, Finset.sum_range_succ']
        simp only [pow_zero, mul_one, Nat.sub_zero, add_comm]
        congr 1; apply Finset.sum_congr rfl; intro k _
        rw [show m + 1 - (k + 1) = m - k by omega]
      have h2 : chernHyp n d m * (d : ℤ) =
          ∑ k ∈ Finset.range (m + 1), (Nat.choose (n + 2) (m - k) : ℤ) * (-d : ℤ) ^ k * (d : ℤ) := by
        rw [chernHyp, Finset.sum_mul]
      rw [h1, h2]
      have hcancel : (∑ k ∈ Finset.range (m + 1), (Nat.choose (n + 2) (m - k) : ℤ) * (-d : ℤ) ^ (k + 1)) +
          (∑ k ∈ Finset.range (m + 1), (Nat.choose (n + 2) (m - k) : ℤ) * (-d : ℤ) ^ k * (d : ℤ)) = 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero; intro k _; rw [pow_succ]; ring
      linarith [hcancel]
  · intro n d
    refine ⟨by simp [chernHyp], ?_, ?_⟩
    · simp [chernHyp, Finset.sum_range_succ]; ring
    · simp [chernHyp, Finset.sum_range_succ]; omega
  · intro d
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp [eulerHyp, chernHyp, Finset.sum_range_succ]; try (left; trivial)
    · intro hd; simp [eulerHyp, chernHyp, Finset.sum_range_succ]; ring
    · simp only [eulerHyp, chernHyp, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.choose]; left; ring
    · simp only [eulerHyp, chernHyp, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.choose]; ring
