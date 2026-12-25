import OMAStatements.S_mo_284001
import Mathlib

open OMA.S_mo_284001

theorem OMA.solution : type_of% @OMA.S_mo_284001.main := by
  have hsgn_inv : ∀ q : ℝ, sgnSqrt q * |sgnSqrt q| = q := fun q => by
    unfold sgnSqrt
    split_ifs with hq
    · rw [abs_of_nonneg (Real.sqrt_nonneg q), ← sq, Real.sq_sqrt hq]
    · have hneg : 0 ≤ -q := by linarith
      rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg (-q)), neg_mul, ← sq, Real.sq_sqrt hneg, neg_neg]
  have hsgn_mono : StrictMono sgnSqrt := by
    intro a b hab
    unfold sgnSqrt
    split_ifs with ha hb hb
    · exact Real.sqrt_lt_sqrt ha hab
    · linarith
    · have h1 : 0 < Real.sqrt (-a) := Real.sqrt_pos.mpr (by linarith)
      have h2 : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
      linarith
    · have : Real.sqrt (-b) < Real.sqrt (-a) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      linarith
  refine ⟨?_, ?_, hsgn_mono, ?_, ?_⟩
  · -- (1) lam * |lam| = q <-> lam = sgnSqrt q
    intro lam q
    constructor
    · intro h
      have hmono : StrictMono (fun x : ℝ => x * |x|) := by
        intro a b hab
        dsimp only
        by_cases ha : 0 ≤ a
        · have hb : 0 ≤ b := le_trans ha hab.le
          rw [abs_of_nonneg ha, abs_of_nonneg hb]; nlinarith
        · by_cases hb : 0 ≤ b
          · rw [abs_of_neg (lt_of_not_ge ha), abs_of_nonneg hb]; nlinarith
          · rw [abs_of_neg (lt_of_not_ge ha), abs_of_neg (lt_of_not_ge hb)]; nlinarith
      exact hmono.injective (h.trans (hsgn_inv q).symm)
    · rintro rfl; exact hsgn_inv q
  · -- (2) sgnSqrt is odd
    intro q
    unfold sgnSqrt
    by_cases hq : q = 0
    · subst hq; simp
    · by_cases hpos : 0 < q
      · have h1 : ¬ 0 ≤ -q := by linarith
        have h2 : 0 ≤ q := hpos.le
        simp [h1, h2]
      · have hneg : q < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hq
        have h1 : 0 ≤ -q := by linarith
        have h2 : ¬ 0 ≤ q := by linarith
        simp [h1, h2]
  · -- (3) Vertical QV and horizontal QH operator identities
    intro m d hd
    have hdt : d.transpose * d.transpose = 0 := by
      rw [← Matrix.transpose_mul, hd, Matrix.transpose_zero]
    have hquad_pos : ∀ (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ),
        0 ≤ v ⬝ᵥ (A * A.transpose).mulVec v := fun A v => by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hquad_pos' : ∀ (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ),
        0 ≤ v ⬝ᵥ (A.transpose * A).mulVec v := fun A v => by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    let QV : Matrix (Fin m) (Fin m) ℝ := d * d.transpose - d.transpose * d
    let QH : Matrix (Fin m) (Fin m) ℝ := d + d.transpose
    change QV.transpose = QV ∧ QV * QV = (d * d.transpose) * (d * d.transpose) + (d.transpose * d) * (d.transpose * d) ∧
      (∀ v : Fin m → ℝ, d.mulVec v = 0 → 0 ≤ v ⬝ᵥ QV.mulVec v) ∧
      (∀ v : Fin m → ℝ, d.transpose.mulVec v = 0 → v ⬝ᵥ QV.mulVec v ≤ 0) ∧
      QH.transpose = QH ∧ QH * QH = d * d.transpose + d.transpose * d ∧
      (∀ v : Fin m → ℝ, 0 ≤ v ⬝ᵥ (QH * QH).mulVec v)
    have hQH2 : QH * QH = d * d.transpose + d.transpose * d := by
      dsimp only [QH]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hd, hdt, zero_add, add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, hQH2, ?_⟩
    · dsimp only [QV]
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    · dsimp only [QV]
      have hc1 : (d * d.transpose) * (d.transpose * d) = 0 := by
        calc (d * d.transpose) * (d.transpose * d) = d * (d.transpose * d.transpose) * d := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hdt, Matrix.mul_zero, Matrix.zero_mul]
      have hc2 : (d.transpose * d) * (d * d.transpose) = 0 := by
        calc (d.transpose * d) * (d * d.transpose) = d.transpose * (d * d) * d.transpose := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hd, Matrix.mul_zero, Matrix.zero_mul]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hc1, hc2]
      abel
    · intro v hv
      dsimp only [QV]
      rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec v d.transpose d, hv,
        Matrix.mulVec_zero, dotProduct_zero, sub_zero]
      exact hquad_pos d v
    · intro v hv
      dsimp only [QV]
      rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec v d d.transpose, hv,
        Matrix.mulVec_zero, dotProduct_zero, zero_sub, neg_nonpos]
      exact hquad_pos' d v
    · dsimp only [QH]
      rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
    · intro v
      rw [hQH2, Matrix.add_mulVec, dotProduct_add]
      exact add_nonneg (hquad_pos d v) (hquad_pos' d v)
  · -- (4) Fiber dimension n^2 - n(n-1)/2 = n(n+1)/2
    intro n
    have h1 : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
      have hev : Even (n * (n - 1)) := by
        cases n with
        | zero => simp
        | succ k =>
          simp only [Nat.add_sub_cancel]
          rw [mul_comm]; exact Nat.even_mul_succ_self k
      exact Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)
    have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
    have hsum : n * (n - 1) + n * (n + 1) = 2 * n ^ 2 := by
      cases n with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    omega
