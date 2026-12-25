import OMAStatements.S_mo_445836
import Mathlib

open OMA.S_mo_445836

theorem OMA.solution : type_of% @OMA.S_mo_445836.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m E1 E2 E hr hd ha1 ha2 hm
    have hdeg : parDeg E = parDeg E1 + parDeg E2 := by
      unfold parDeg
      rw [hd, Int.cast_add]
      have hsum : ∑ i : Fin m, (E.mult i : ℚ) * E.alpha i =
          (∑ i : Fin m, (E1.mult i : ℚ) * E1.alpha i) +
          (∑ i : Fin m, (E2.mult i : ℚ) * E2.alpha i) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have h1 := congrFun ha1 i
        have h2 := congrFun ha2 i
        rw [hm i, Nat.cast_add, add_mul, ← h1, ← h2]
      rw [hsum]; ring
    have hr1 : (0 : ℚ) < (E1.rank : ℚ) := by exact_mod_cast E1.rank_pos
    have hr2 : (0 : ℚ) < (E2.rank : ℚ) := by exact_mod_cast E2.rank_pos
    have hrE : (E.rank : ℚ) = (E1.rank : ℚ) + (E2.rank : ℚ) := by exact_mod_cast hr
    have hrEpos : (0 : ℚ) < (E.rank : ℚ) := by linarith
    have hident : parSlope E - parSlope E1 =
        ((E2.rank : ℚ) / (E.rank : ℚ)) * (parSlope E2 - parSlope E1) ∧
        parSlope E2 - parSlope E =
        ((E1.rank : ℚ) / (E.rank : ℚ)) * (parSlope E2 - parSlope E1) := by
      unfold parSlope
      rw [hdeg, hrE]
      constructor <;> (field_simp [hr1.ne', hr2.ne', (by linarith : (E1.rank : ℚ) + E2.rank ≠ 0)]; ring)
    have hpos1 : (0 : ℚ) < (E2.rank : ℚ) / (E.rank : ℚ) := div_pos hr2 hrEpos
    have hpos2 : (0 : ℚ) < (E1.rank : ℚ) / (E.rank : ℚ) := div_pos hr1 hrEpos
    refine ⟨hdeg, ?_, ?_, ?_⟩
    · constructor <;> intro h
      · have hd1 : 0 < parSlope E2 - parSlope E1 := by nlinarith [hident.1]
        nlinarith [hident.2]
      · have hd1 : 0 < parSlope E2 - parSlope E1 := by nlinarith [hident.2]
        nlinarith [hident.1]
    · constructor <;> intro h
      · have hd1 : 0 ≤ parSlope E2 - parSlope E1 := by nlinarith [hident.1]
        nlinarith [hident.2]
      · have hd1 : 0 ≤ parSlope E2 - parSlope E1 := by nlinarith [hident.2]
        nlinarith [hident.1]
    · constructor <;> intro h
      · have hd1 : parSlope E2 - parSlope E1 = 0 := by nlinarith [hident.1]
        nlinarith [hident.2]
      · have hd1 : parSlope E2 - parSlope E1 = 0 := by nlinarith [hident.2]
        nlinarith [hident.1]
  · intro m E d
    have hr : (E.rank : ℚ) ≠ 0 := by exact_mod_cast (show E.rank ≠ 0 by have := E.rank_pos; omega)
    unfold parSlope parDeg twist
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp [hr]
    ring
  · intro m p E c hsum
    have hr : (E.rank : ℚ) ≠ 0 := by exact_mod_cast (show E.rank ≠ 0 by have := E.rank_pos; omega)
    have hsumQ : ∑ i : Fin m, (E.mult i : ℚ) = (p : ℚ) * (E.rank : ℚ) := by exact_mod_cast hsum
    unfold parSlope parDeg shiftWt
    have hwt : ∑ i : Fin m, (E.mult i : ℚ) * (E.alpha i + c) =
        (∑ i : Fin m, (E.mult i : ℚ) * E.alpha i) + (p : ℚ) * (E.rank : ℚ) * c := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsumQ]
    rw [hwt]
    field_simp [hr]
    ring
  · intro m
    unfold moduliDim
    norm_num
    omega
  · intro g r m hr hm
    unfold moduliDim
    have htri : (1 : ℤ) ≤ (r : ℤ) * ((r : ℤ) - 1) / 2 := by
      have h2 : (2 : ℤ) ≤ (r : ℤ) * ((r : ℤ) - 1) := by nlinarith
      omega
    have hmZ : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have h0 : (0 : ℤ) = (0 : ℕ) := rfl
    rw [← h0]
    nlinarith
