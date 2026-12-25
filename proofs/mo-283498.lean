import OMAStatements.S_mo_283498
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

open OMA.S_mo_283498

namespace OMA.P_mo_283498

/-! ## General helpers for finSum, Matrix, and matDet -/

lemma finSumAux_eq_sum : ∀ (k n : Nat) (h : k ≤ n) (f : Fin n → Int),
    finSumAux k n h f = ∑ i : Fin k, f ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩
  | 0, _, _, _ => by simp [finSumAux]
  | k + 1, n, h, f => by
      rw [finSumAux, finSumAux_eq_sum k n (Nat.le_of_succ_le h) f, Fin.sum_univ_castSucc]
      rfl

lemma finSum_eq_sum {n : Nat} (f : Fin n → Int) :
    finSum f = ∑ i : Fin n, f i := by
  unfold finSum
  rw [finSumAux_eq_sum n n (Nat.le_refl n) f]

lemma skipIdx_eq_succAbove {n : Nat} (p : Fin (n + 1)) (i : Fin n) :
    skipIdx p i = p.succAbove i := by
  unfold skipIdx Fin.succAbove
  have hiff : (i.castSucc < p) ↔ (i.val < p.val) := Iff.rfl
  by_cases h : i.val < p.val
  · simp [h, hiff.mpr h]
    rfl
  · have h' : ¬ (i.castSucc < p) := fun hc => h (hiff.mp hc)
    simp [h, h']
    rfl

lemma skipIdx_zero {n : Nat} (i : Fin n) :
    skipIdx (0 : Fin (n + 1)) i = Fin.succ i := by
  rw [skipIdx_eq_succAbove, Fin.succAbove_zero]

lemma neg_one_pow_eq_ite (k : Nat) :
    ((-1 : Int) ^ k) = if k % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (m + m) % 2 = 0 := by omega
    rw [if_pos h1, ← two_mul, pow_mul]
    norm_num
  · have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
    rw [if_neg h1, pow_add, pow_mul]
    norm_num

lemma matDet_eq_det : ∀ (n : Nat) (A : Fin n → Fin n → Int),
    matDet n A = Matrix.det (Matrix.of A)
  | 0, A => by
      rw [matDet.eq_def]
      dsimp only
      rw [Matrix.det_isEmpty]
  | n + 1, A => by
      rw [matDet.eq_def]
      dsimp only
      rw [Matrix.det_succ_row_zero (Matrix.of A), finSum_eq_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← neg_one_pow_eq_ite j.val]
      have hminor : Matrix.of (matMinor A 0 j) = (Matrix.of A).submatrix Fin.succ j.succAbove := by
        ext i k
        simp [matMinor, skipIdx_zero, skipIdx_eq_succAbove]
      rw [matDet_eq_det n (matMinor A 0 j), hminor]
      rfl

lemma matMul_eq_mul {m n p : Nat} (A : Matrix (Fin m) (Fin n) Int) (B : Matrix (Fin n) (Fin p) Int) :
    matMul A B = A * B := by
  ext i k
  simp [matMul, finSum_eq_sum, Matrix.mul_apply]

lemma matVec_eq_mulVec {m n : Nat} (M : Fin m → Fin n → Int) (v : Fin n → Int) :
    matVec M v = Matrix.mulVec (Matrix.of M) v := by
  ext i
  simp [matVec, finSum_eq_sum, Matrix.mulVec, dotProduct]

lemma matTranspose_eq_transpose {m n : Nat} (A : Matrix (Fin m) (Fin n) Int) :
    matTranspose A = Matrix.transpose A := rfl

lemma matId_eq_one (n : Nat) :
    matId n = (1 : Matrix (Fin n) (Fin n) Int) := by
  ext i j
  simp [matId, Matrix.one_apply]

/-! ## Part 1: Discriminant functoriality, isomorphism invariance, and content scaling -/

def leftMul {n : Nat} (R : RankRing n) (x : Fin n → Int) : Matrix (Fin n) (Fin n) Int :=
  fun k i => ringMul R x (stdBasis i) k

lemma ringMul_add_left {n : Nat} (R : RankRing n) (x₁ x₂ y : Fin n → Int) :
    ringMul R (fun i => x₁ i + x₂ i) y = fun k => ringMul R x₁ y k + ringMul R x₂ y k := by
  ext k
  simp only [ringMul, finSum_eq_sum, add_mul, Finset.sum_add_distrib]

lemma ringMul_smul_left {n : Nat} (R : RankRing n) (a : Int) (x y : Fin n → Int) :
    ringMul R (fun i => a * x i) y = fun k => a * ringMul R x y k := by
  ext k
  simp only [ringMul, finSum_eq_sum, mul_assoc, Finset.mul_sum]

lemma leftMul_mulVec {n : Nat} (R : RankRing n) (x v : Fin n → Int) :
    Matrix.mulVec (leftMul R x) v = ringMul R x v := by
  ext k
  simp only [Matrix.mulVec, dotProduct, leftMul, ringMul, finSum_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  calc ∑ a : Fin n, (∑ j : Fin n, x a * stdBasis i j * R.c a j k) * v i
      = ∑ a : Fin n, (x a * R.c a i k) * v i := by
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          rw [Finset.sum_eq_single i]
          · simp [stdBasis]
          · intro j _ hj
            simp [stdBasis, hj]
          · intro hi; exact absurd (Finset.mem_univ i) hi
    _ = ∑ a : Fin n, x a * v i * R.c a i k := by
          refine Finset.sum_congr rfl fun a _ => by ring

lemma ringTrace_eq_trace {n : Nat} (R : RankRing n) (x : Fin n → Int) :
    ringTrace R x = (leftMul R x).trace := by
  simp [ringTrace, finSum_eq_sum, Matrix.trace, leftMul]

lemma ringTrace_add {n : Nat} (R : RankRing n) (x y : Fin n → Int) :
    ringTrace R (fun i => x i + y i) = ringTrace R x + ringTrace R y := by
  simp only [ringTrace, finSum_eq_sum, ringMul_add_left, Finset.sum_add_distrib]

lemma ringTrace_smul {n : Nat} (R : RankRing n) (a : Int) (x : Fin n → Int) :
    ringTrace R (fun i => a * x i) = a * ringTrace R x := by
  simp only [ringTrace, finSum_eq_sum, ringMul_smul_left, Finset.mul_sum]

lemma ringTrace_sum {n : Nat} {ι : Type*} (s : Finset ι) (R : RankRing n) (f : ι → Fin n → Int) :
    ringTrace R (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, ringTrace R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ringTrace, finSum_eq_sum, ringMul]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [ringTrace_add, ih]

lemma ringMul_sum_left {n : Nat} {ι : Type*} (s : Finset ι) (R : RankRing n) (f : ι → Fin n → Int) (y : Fin n → Int) :
    ringMul R (fun k => ∑ i ∈ s, f i k) y = fun m => ∑ i ∈ s, ringMul R (f i) y m := by
  classical
  induction s using Finset.induction_on with
  | empty => ext m; simp [ringMul, finSum_eq_sum]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [ringMul_add_left, ih]

lemma map_leftMul {n : Nat} {R₁ R₂ : RankRing n} (e : RingEmbedding R₁ R₂) (x : Fin n → Int) :
    Matrix.of e.mat * leftMul R₁ x =
      leftMul R₂ (matVec e.mat x) * Matrix.of e.mat := by
  ext k i
  have hmul := congr_fun (e.map_mul x (stdBasis i)) k
  rw [matVec_eq_mulVec e.mat, matVec_eq_mulVec e.mat, matVec_eq_mulVec e.mat] at hmul
  rw [matVec_eq_mulVec e.mat]
  have h1 : (Matrix.of e.mat * leftMul R₁ x) k i =
      Matrix.mulVec (Matrix.of e.mat) (Matrix.mulVec (leftMul R₁ x) (stdBasis i)) k := by
    rw [Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, stdBasis]
  have h2 : (leftMul R₂ (Matrix.mulVec (Matrix.of e.mat) x) * Matrix.of e.mat) k i =
      Matrix.mulVec (leftMul R₂ (Matrix.mulVec (Matrix.of e.mat) x)) (Matrix.mulVec (Matrix.of e.mat) (stdBasis i)) k := by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, stdBasis]
  rw [h1, leftMul_mulVec, hmul, ← leftMul_mulVec, h2]

lemma ringTrace_embedding {n : Nat} {R₁ R₂ : RankRing n} (e : RingEmbedding R₁ R₂) (x : Fin n → Int) :
    ringTrace R₂ (matVec e.mat x) = ringTrace R₁ x := by
  let E : Matrix (Fin n) (Fin n) Int := Matrix.of e.mat
  let M : Matrix (Fin n) (Fin n) Rat := Matrix.map E Int.cast
  let L1 : Matrix (Fin n) (Fin n) Rat := Matrix.map (leftMul R₁ x) Int.cast
  let L2 : Matrix (Fin n) (Fin n) Rat := Matrix.map (leftMul R₂ (matVec e.mat x)) Int.cast
  have hdet_int : Matrix.det E ≠ 0 := by
    rw [← matDet_eq_det n e.mat]
    exact e.det_ne_zero
  have hdet : Matrix.det M ≠ 0 := by
    have hdm : Matrix.det M = ((Matrix.det E : Int) : Rat) := by
      have hc := Int.cast_det (R := Rat) E
      rw [hc]
    rw [hdm]
    exact Int.cast_ne_zero.mpr hdet_int
  have hunit : IsUnit (Matrix.det M) := Ne.isUnit hdet
  have hconj : M * L1 = L2 * M := by
    have hm := congr_arg (Matrix.map · (Int.cast : Int → Rat)) (map_leftMul e x)
    have hmap : ∀ (A B : Matrix (Fin n) (Fin n) Int),
        Matrix.map (A * B) (Int.cast : Int → Rat) = Matrix.map A Int.cast * Matrix.map B Int.cast := by
      intro A B; ext i j; simp [Matrix.mul_apply]
    simpa [E, M, L1, L2, hmap] using hm
  have hL2 : L2 = M * L1 * M⁻¹ := by
    calc L2 = L2 * (M * M⁻¹) := by rw [Matrix.mul_nonsing_inv M hunit, Matrix.mul_one]
      _ = (L2 * M) * M⁻¹ := by rw [Matrix.mul_assoc]
      _ = M * L1 * M⁻¹ := by rw [hconj]
  have htr : Matrix.trace L2 = Matrix.trace L1 := by
    rw [hL2, Matrix.trace_mul_comm (M * L1) M⁻¹, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hunit,
        Matrix.one_mul]
  have htr_cast : ((ringTrace R₂ (matVec e.mat x) : Int) : Rat) = ((ringTrace R₁ x : Int) : Rat) := by
    simpa [L1, L2, ringTrace_eq_trace, Matrix.trace] using htr
  exact Int.cast_injective htr_cast

lemma gramMatrix_embedding {n : Nat} {R₁ R₂ : RankRing n} (e : RingEmbedding R₁ R₂) :
    Matrix.of (gramMatrix R₁) =
      Matrix.transpose (Matrix.of e.mat) * Matrix.of (gramMatrix R₂) * Matrix.of e.mat := by
  ext i j
  dsimp only [Matrix.of_apply]
  have h1 : gramMatrix R₁ i j = ringTrace R₂ (matVec e.mat (ringMul R₁ (stdBasis i) (stdBasis j))) := by
    unfold gramMatrix
    rw [ringTrace_embedding e]
  rw [h1, e.map_mul]
  have hcol : ∀ (idx : Fin n), matVec e.mat (stdBasis idx) = fun a => ∑ b : Fin n, e.mat b idx * stdBasis b a := by
    intro idx
    ext a
    rw [matVec_eq_mulVec e.mat]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single idx]
    · rw [Finset.sum_eq_single a]
      · simp [stdBasis]
      · intro b _ hb; simp [stdBasis, Ne.symm hb]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro k _ hk; simp [stdBasis, hk]
    · intro hidx; exact absurd (Finset.mem_univ idx) hidx
  rw [hcol i, hcol j, ringMul_sum_left]
  have hr : (fun m => ∑ a : Fin n, ringMul R₂ (fun a_1 => e.mat a i * stdBasis a a_1)
      (fun a => ∑ b : Fin n, e.mat b j * stdBasis b a) m) =
      (fun m => ∑ a : Fin n, ∑ b : Fin n, (e.mat a i * e.mat b j) * ringMul R₂ (stdBasis a) (stdBasis b) m) := by
    ext m
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ringMul_smul_left]
    have hright : ringMul R₂ (stdBasis a) (fun x => ∑ b : Fin n, e.mat b j * stdBasis b x) m =
        ∑ b : Fin n, e.mat b j * ringMul R₂ (stdBasis a) (stdBasis b) m := by
      simp only [ringMul, finSum_eq_sum]
      rw [Finset.sum_comm]
      calc ∑ x : Fin n, ∑ x_1 : Fin n, stdBasis a x_1 * (∑ b : Fin n, e.mat b j * stdBasis b x) * R₂.c x_1 x m
          = ∑ x : Fin n, ∑ b : Fin n, ∑ x_1 : Fin n, e.mat b j * (stdBasis a x_1 * stdBasis b x * R₂.c x_1 x m) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x_1 _ => by ring
        _ = ∑ b : Fin n, e.mat b j * ∑ x_1 : Fin n, ∑ x : Fin n, stdBasis a x_1 * stdBasis b x * R₂.c x_1 x m := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x_1 _ => ?_
              rw [Finset.mul_sum]
    dsimp only
    rw [hright, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hr, ringTrace_sum]
  have hterm : ∀ a : Fin n, ringTrace R₂ (fun k => ∑ b : Fin n, (e.mat a i * e.mat b j) * ringMul R₂ (stdBasis a) (stdBasis b) k) =
      ∑ b : Fin n, (e.mat a i * e.mat b j) * gramMatrix R₂ a b := by
    intro a
    rw [ringTrace_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ringTrace_smul]
    rfl
  simp_rw [hterm]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => by ring

theorem part1_disc_embedding :
    ∀ (n : Nat) (R₁ R₂ : RankRing n) (e : RingEmbedding R₁ R₂),
      ringDisc R₁ = matDet n e.mat * matDet n e.mat * ringDisc R₂ := by
  intro n R₁ R₂ e
  unfold ringDisc
  rw [matDet_eq_det n (gramMatrix R₁), matDet_eq_det n e.mat, matDet_eq_det n (gramMatrix R₂),
      gramMatrix_embedding e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

theorem part1_unimodular :
    ∀ (n : Nat) (R₁ R₂ : RankRing n) (e : RingEmbedding R₁ R₂),
      (matDet n e.mat = 1 ∨ matDet n e.mat = -1) → ringDisc R₁ = ringDisc R₂ := by
  intro n R₁ R₂ e h
  rw [part1_disc_embedding n R₁ R₂ e]
  rcases h with h1 | h1 <;> rw [h1] <;> ring

lemma rankRing_c_zero_left {n : Nat} (R : RankRing (n + 1)) (h1 : R.one = stdBasis 0)
    (j m : Fin (n + 1)) :
    R.c 0 j m = if m = j then 1 else 0 := by
  have hom := R.one_mul j m
  rw [h1, finSum_eq_sum] at hom
  rw [Finset.sum_eq_single 0] at hom
  · simpa [stdBasis] using hom
  · intro i _ hi; simp [stdBasis, hi]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

lemma rankRing_c_zero_right {n : Nat} (R : RankRing (n + 1)) (h1 : R.one = stdBasis 0)
    (i m : Fin (n + 1)) :
    R.c i 0 m = if m = i then 1 else 0 := by
  rw [R.c_comm, rankRing_c_zero_left R h1]

lemma contentStruct_zero_left {n : Nat} (R : RankRing (n + 1)) (k : Int) (j m : Fin (n + 1)) :
    contentStruct R k 0 j m = if m = j then 1 else 0 := by
  simp [contentStruct]

lemma contentStruct_zero_right {n : Nat} (R : RankRing (n + 1)) (k : Int) (i m : Fin (n + 1)) :
    contentStruct R k i 0 m = if m = i then 1 else 0 := by
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    simp [contentStruct]
  · simp [contentStruct, hi]

def contentRing {n : Nat} (R : RankRing (n + 1)) (h1 : R.one = stdBasis 0) (k : Int) :
    RankRing (n + 1) where
  c := contentStruct R k
  one := stdBasis 0
  c_comm := by
    intro i j m
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · have hi0 : i = 0 := Fin.ext hi
      have hj0 : j = 0 := Fin.ext hj
      subst hi0; subst hj0; rfl
    · simp [contentStruct, hi, hj]
    · simp [contentStruct, hi, hj]
    · simp [contentStruct, hi, hj, R.c_comm i j m]
  one_mul := by
    intro j m
    rw [finSum_eq_sum, Finset.sum_eq_single 0]
    · simp [stdBasis, contentStruct]
    · intro i _ hi; simp [stdBasis, hi]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  c_assoc := by
    intro i j l m
    rw [finSum_eq_sum, finSum_eq_sum]
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      simp only [contentStruct_zero_left]
      rw [Finset.sum_eq_single j, Finset.sum_eq_single m]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · intro hm; exact absurd (Finset.mem_univ m) hm
      · intro r _ hr; simp [hr]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · by_cases hj : j.val = 0
      · have hj0 : j = 0 := Fin.ext hj
        subst hj0
        simp only [contentStruct_zero_right, contentStruct_zero_left]
        rw [Finset.sum_eq_single i, Finset.sum_eq_single l]
        · simp
        · intro r _ hr; simp [hr]
        · intro hl; exact absurd (Finset.mem_univ l) hl
        · intro r _ hr; simp [hr]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      · by_cases hl : l.val = 0
        · have hl0 : l = 0 := Fin.ext hl
          subst hl0
          simp only [contentStruct_zero_right]
          rw [Finset.sum_eq_single m, Finset.sum_eq_single j]
          · simp
          · intro r _ hr; simp [hr]
          · intro hj'; exact absurd (Finset.mem_univ j) hj'
          · intro r _ hr; simp [Ne.symm hr]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        · have hassoc := R.c_assoc i j l m
          rw [finSum_eq_sum, finSum_eq_sum] at hassoc
          by_cases hm : m.val = 0
          · have hm0 : m = 0 := Fin.ext hm
            subst hm0
            have hL : ∑ r : Fin (n + 1), contentStruct R k i j r * contentStruct R k r l 0 =
                k * k * k * ∑ r : Fin (n + 1), R.c i j r * R.c r l 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hr : r.val = 0
              · have hr0 : r = 0 := Fin.ext hr
                subst hr0
                have hrl : R.c 0 l 0 = 0 := by
                  rw [rankRing_c_zero_left R h1]
                  exact if_neg (fun h => hl (congr_arg Fin.val h.symm))
                have hcrl : contentStruct R k 0 l 0 = 0 := by
                  rw [contentStruct_zero_left]
                  exact if_neg (fun h => hl (congr_arg Fin.val h.symm))
                simp [hrl, hcrl]
              · simp [contentStruct, hi, hj, hl, hr]
                ring
            have hR : ∑ r : Fin (n + 1), contentStruct R k i r 0 * contentStruct R k j l r =
                k * k * k * ∑ r : Fin (n + 1), R.c i r 0 * R.c j l r := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hr : r.val = 0
              · have hr0 : r = 0 := Fin.ext hr
                subst hr0
                have hir : R.c i 0 0 = 0 := by
                  rw [rankRing_c_zero_right R h1]
                  exact if_neg (fun h => hi (congr_arg Fin.val h.symm))
                have hcir : contentStruct R k i 0 0 = 0 := by
                  rw [contentStruct_zero_right]
                  exact if_neg (fun h => hi (congr_arg Fin.val h.symm))
                simp [hir, hcir]
              · simp [contentStruct, hi, hj, hl, hr]
                ring
            rw [hL, hR, hassoc]
          · have hL : ∑ r : Fin (n + 1), contentStruct R k i j r * contentStruct R k r l m =
                k * k * ∑ r : Fin (n + 1), R.c i j r * R.c r l m := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hr : r.val = 0
              · have hr0 : r = 0 := Fin.ext hr
                subst hr0
                rw [rankRing_c_zero_left R h1, contentStruct_zero_left]
                simp [contentStruct, hi, hj]
              · simp [contentStruct, hi, hj, hl, hm, hr]
                ring
            have hR : ∑ r : Fin (n + 1), contentStruct R k i r m * contentStruct R k j l r =
                k * k * ∑ r : Fin (n + 1), R.c i r m * R.c j l r := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hr : r.val = 0
              · have hr0 : r = 0 := Fin.ext hr
                subst hr0
                rw [rankRing_c_zero_right R h1, contentStruct_zero_right]
                simp [contentStruct, hj, hl]
              · simp [contentStruct, hi, hj, hl, hm, hr]
                ring
            rw [hL, hR, hassoc]

theorem part1_content :
    ∀ (n : Nat) (R : RankRing (n + 1)), R.one = stdBasis 0 →
      ∀ (k : Int), ∃ Rc : RankRing (n + 1),
        Rc.c = contentStruct R k ∧ Rc.one = stdBasis 0 ∧
        ringDisc Rc = k ^ (2 * n) * ringDisc R := by
  intro n R h1 k
  refine ⟨contentRing R h1 k, rfl, rfl, ?_⟩
  by_cases hk : k = 0
  · subst hk
    rcases n with _ | n
    · have hc : contentStruct R 0 = R.c := by
        ext i j m
        have hi : i = 0 := Fin.ext (by omega)
        have hj : j = 0 := Fin.ext (by omega)
        have hm : m = 0 := Fin.ext (by omega)
        subst hi; subst hj; subst hm
        rw [contentStruct_zero_left, rankRing_c_zero_left R h1]
      have hgm : gramMatrix (contentRing R h1 0) = gramMatrix R := by
        ext i j
        simp [gramMatrix, ringTrace, ringMul, contentRing, hc]
      simp [ringDisc, hgm]
    · let idx : Fin (n + 2) := ⟨1, by omega⟩
      have hidx_ne : idx.val ≠ 0 := by simp [idx]
      have hidx0 : idx ≠ 0 := fun h => hidx_ne (congr_arg Fin.val h)
      have hrow : ∀ j : Fin (n + 2), gramMatrix (contentRing R h1 0) idx j = 0 := by
        intro j
        unfold gramMatrix ringTrace
        rw [finSum_eq_sum]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hmul : ringMul (contentRing R h1 0) (stdBasis idx) (stdBasis j) =
            if j.val = 0 then stdBasis idx else fun _ => 0 := by
          ext m
          simp only [ringMul, finSum_eq_sum, contentRing]
          rw [Finset.sum_eq_single idx]
          · rw [Finset.sum_eq_single j]
            · by_cases hj0 : j.val = 0
              · have hj' : j = 0 := Fin.ext hj0
                subst hj'
                simp [stdBasis, contentStruct_zero_right]
              · simp [stdBasis, contentStruct, hidx_ne, hj0, hidx0]
            · intro b _ hb; simp [stdBasis, hb]
            · intro hj'; exact absurd (Finset.mem_univ j) hj'
          · intro a_1 _ ha1; simp [stdBasis, ha1]
          · intro h1'; exact absurd (Finset.mem_univ idx) h1'
        rw [hmul]
        split_ifs with hj0
        · simp only [ringMul, finSum_eq_sum, contentRing]
          rw [Finset.sum_eq_single idx]
          · rw [Finset.sum_eq_single a]
            · by_cases ha0 : a.val = 0
              · have ha' : a = 0 := Fin.ext ha0
                subst ha'
                simp [stdBasis, contentStruct_zero_right, hidx0.symm]
              · simp [stdBasis, contentStruct, hidx_ne, ha0, hidx0]
            · intro b _ hb; simp [stdBasis, hb]
            · intro ha'; exact absurd (Finset.mem_univ a) ha'
          · intro b _ hb; simp [stdBasis, hb]
          · intro h1'; exact absurd (Finset.mem_univ idx) h1'
        · simp [ringMul, finSum_eq_sum]
      have hdisc0 : ringDisc (contentRing R h1 0) = 0 := by
        unfold ringDisc
        rw [matDet_eq_det (n + 2) (gramMatrix (contentRing R h1 0))]
        exact Matrix.det_eq_zero_of_row_eq_zero idx hrow
      have hexp : (0 : Int) ^ (2 * (n + 1)) = 0 := zero_pow (by omega)
      rw [hdisc0, hexp, zero_mul]
  · let d : Fin (n + 1) → Int := fun i => if i.val = 0 then 1 else k
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) Int := Matrix.diagonal d
    have hdet : matDet (n + 1) (Matrix.of.symm M) = k ^ n := by
      rw [matDet_eq_det (n + 1) (Matrix.of.symm M), Equiv.apply_symm_apply, Matrix.det_diagonal,
          Fin.prod_univ_succ]
      simp [d]
    have hdet_ne : matDet (n + 1) (Matrix.of.symm M) ≠ 0 := by
      rw [hdet]
      exact pow_ne_zero n hk
    have hmv : ∀ (v : Fin (n + 1) → Int) (i : Fin (n + 1)), matVec (Matrix.of.symm M) v i = d i * v i := by
      intro v i
      have hM : ∀ j, (Matrix.of.symm M) i j = Matrix.diagonal d i j := fun _ => rfl
      simp only [matVec, finSum_eq_sum, hM, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    let e : RingEmbedding (contentRing R h1 k) R :=
      { mat := Matrix.of.symm M
        det_ne_zero := hdet_ne
        map_one := by
          ext i
          rw [hmv]
          simp [d, contentRing, stdBasis, h1]
          by_cases hi : i = 0 <;> simp [hi]
        map_mul := by
          intro x y
          ext m
          simp only [hmv, ringMul, finSum_eq_sum, contentRing]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hi : i.val = 0
          · have hi0 : i = 0 := Fin.ext hi
            subst hi0
            rw [contentStruct_zero_left, rankRing_c_zero_left R h1]
            by_cases hmj : m = j
            · subst hmj; simp [d]; ring
            · simp [hmj]
          · by_cases hj : j.val = 0
            · have hj0 : j = 0 := Fin.ext hj
              subst hj0
              rw [contentStruct_zero_right, rankRing_c_zero_right R h1]
              by_cases hmi : m = i
              · subst hmi; simp [d, hi]; ring
              · simp [hmi]
            · have hi' : i ≠ 0 := fun h => hi (congr_arg Fin.val h)
              have hj' : j ≠ 0 := fun h => hj (congr_arg Fin.val h)
              by_cases hm : m.val = 0
              · have hm0 : m = 0 := Fin.ext hm
                subst hm0
                simp [d, contentStruct, hi, hj, hi', hj']; ring
              · have hm' : m ≠ 0 := fun h => hm (congr_arg Fin.val h)
                simp [d, contentStruct, hi, hj, hm, hi', hj', hm']; ring }
    have hd := part1_disc_embedding (n + 1) (contentRing R h1 k) R e
    rw [hd]
    have hm : matDet (n + 1) e.mat = k ^ n := hdet
    rw [hm]
    have hpow : k ^ n * k ^ n = k ^ (2 * n) := by
      rw [← pow_add, two_mul]
    rw [hpow]

/-! ## Part 2: Bhargava space, GL_4 x SL_5 actions, Pfaffians, and Hodge duality -/

theorem part2_actions :
    ∀ (g4 h4 : Fin 4 → Fin 4 → Int) (g5 h5 : Fin 5 → Fin 5 → Int) (Q : BhargavaQuadruple),
      (IsBhargavaQuadruple Q → IsBhargavaQuadruple (actGL4 g4 Q)) ∧
      (IsBhargavaQuadruple Q → IsBhargavaQuadruple (actSL5 g5 Q)) ∧
      actGL4 (matId 4) Q = Q ∧
      actSL5 (matId 5) Q = Q ∧
      actGL4 g4 (actGL4 h4 Q) = actGL4 (matMul g4 h4) Q ∧
      actSL5 g5 (actSL5 h5 Q) = actSL5 (matMul g5 h5) Q ∧
      actGL4 g4 (actSL5 g5 Q) = actSL5 g5 (actGL4 g4 Q) := by
  intro g4 h4 g5 h5 Q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hQ k
    refine ⟨?_, ?_⟩
    · intro i
      simp only [actGL4, finSum_eq_sum]
      exact Finset.sum_eq_zero fun l _ => by rw [(hQ l).1 i, mul_zero]
    · intro i j
      simp only [actGL4, finSum_eq_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => by rw [(hQ l).2 i j]; ring
  · intro hQ k
    refine ⟨?_, ?_⟩
    · intro i
      have hsym : (actSL5 g5 Q k i i) = - (actSL5 g5 Q k i i) := by
        simp only [actSL5, matMul, matTranspose, finSum_eq_sum]
        calc ∑ x : Fin 5, (∑ a : Fin 5, g5 i a * Q k a x) * g5 i x
            = ∑ x : Fin 5, ∑ a : Fin 5, g5 i a * Q k a x * g5 i x := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_mul ..
          _ = ∑ a : Fin 5, ∑ x : Fin 5, g5 i a * Q k a x * g5 i x := Finset.sum_comm
          _ = - ∑ a : Fin 5, (∑ x : Fin 5, g5 i x * Q k x a) * g5 i a := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [(hQ k).2 a x]
                ring
      omega
    · intro i j
      simp only [actSL5, matMul, matTranspose, finSum_eq_sum]
      calc ∑ x : Fin 5, (∑ a : Fin 5, g5 i a * Q k a x) * g5 j x
          = ∑ x : Fin 5, ∑ a : Fin 5, g5 i a * Q k a x * g5 j x := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_mul ..
        _ = ∑ a : Fin 5, ∑ x : Fin 5, g5 i a * Q k a x * g5 j x := Finset.sum_comm
        _ = - ∑ a : Fin 5, (∑ x : Fin 5, g5 j x * Q k x a) * g5 i a := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [(hQ k).2 a x]
              ring
  · ext k i j
    simp only [actGL4, matId, finSum_eq_sum]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · ext k i j
    simp only [actSL5, matMul, matTranspose, matId, finSum_eq_sum]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro x _ hx; simp [Ne.symm hx]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · ext k i j
    simp only [actGL4, matMul, finSum_eq_sum]
    calc ∑ l : Fin 4, g4 k l * ∑ m : Fin 4, h4 l m * Q m i j
        = ∑ l : Fin 4, ∑ m : Fin 4, g4 k l * (h4 l m * Q m i j) := by
            refine Finset.sum_congr rfl fun l _ => Finset.mul_sum ..
      _ = ∑ m : Fin 4, ∑ l : Fin 4, g4 k l * (h4 l m * Q m i j) := Finset.sum_comm
      _ = ∑ m : Fin 4, (∑ l : Fin 4, g4 k l * h4 l m) * Q m i j := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
  · ext k i j
    simp only [actSL5, matMul, matTranspose, finSum_eq_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    have hcomm_ayb : ∀ G : Fin 5 → Fin 5 → Fin 5 → Int,
        (∑ a : Fin 5, ∑ y : Fin 5, ∑ b : Fin 5, G a y b) =
        (∑ y : Fin 5, ∑ b : Fin 5, ∑ a : Fin 5, G a y b) := by
      intro G
      calc ∑ a, ∑ y, ∑ b, G a y b
          = ∑ y, ∑ a, ∑ b, G a y b := Finset.sum_comm
        _ = ∑ y, ∑ b, ∑ a, G a y b := by refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
    have hcomm_xba : ∀ G : Fin 5 → Fin 5 → Fin 5 → Int,
        (∑ x : Fin 5, ∑ b : Fin 5, ∑ a : Fin 5, G x b a) =
        (∑ b : Fin 5, ∑ a : Fin 5, ∑ x : Fin 5, G x b a) := by
      intro G
      calc ∑ x, ∑ b, ∑ a, G x b a
          = ∑ b, ∑ x, ∑ a, G x b a := Finset.sum_comm
        _ = ∑ b, ∑ a, ∑ x, G x b a := by refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    calc ∑ x : Fin 5, ∑ a : Fin 5, ∑ y : Fin 5, ∑ b : Fin 5, g5 i a * (h5 a b * Q k b y * h5 x y) * g5 j x
        = ∑ x : Fin 5, ∑ y : Fin 5, ∑ b : Fin 5, ∑ a : Fin 5, g5 i a * (h5 a b * Q k b y * h5 x y) * g5 j x := by
            refine Finset.sum_congr rfl fun x _ => hcomm_ayb _
      _ = ∑ y : Fin 5, ∑ x : Fin 5, ∑ b : Fin 5, ∑ a : Fin 5, g5 i a * (h5 a b * Q k b y * h5 x y) * g5 j x :=
            Finset.sum_comm
      _ = ∑ y : Fin 5, ∑ b : Fin 5, ∑ a : Fin 5, ∑ x : Fin 5, g5 i a * (h5 a b * Q k b y * h5 x y) * g5 j x := by
            refine Finset.sum_congr rfl fun y _ => hcomm_xba _
      _ = ∑ y : Fin 5, ∑ b : Fin 5, ∑ a : Fin 5, ∑ x : Fin 5, g5 i a * h5 a b * Q k b y * (g5 j x * h5 x y) := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => by ring
  · ext k i j
    simp only [actGL4, actSL5, matMul, matTranspose, finSum_eq_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring

theorem part2_pfaffian4 :
    ∀ B : Fin 4 → Fin 4 → Int, IsSkew4 B → matDet 4 B = pfaffian4 B * pfaffian4 B := by
  intro B hB
  have hd : ∀ i : Fin 4, B i i = 0 := hB.1
  have hs : ∀ i j : Fin 4, B i j = -B j i := hB.2
  have h10 : B 1 0 = -B 0 1 := hs 1 0
  have h20 : B 2 0 = -B 0 2 := hs 2 0
  have h30 : B 3 0 = -B 0 3 := hs 3 0
  have h21 : B 2 1 = -B 1 2 := hs 2 1
  have h31 : B 3 1 = -B 1 3 := hs 3 1
  have h32 : B 3 2 = -B 2 3 := hs 3 2
  simp [matDet, matMinor, skipIdx, finSum, finSumAux, pfaffian4,
        hd 0, hd 1, hd 2, hd 3, h10, h20, h30, h21, h31, h32]
  ring

theorem part2_pfaffianVec5 :
    ∀ A : Fin 5 → Fin 5 → Int, IsSkew5 A → ∀ i : Fin 5, finSum (fun j => A i j * pfaffianVec5 A j) = 0 := by
  intro A hA i
  have hd : ∀ x : Fin 5, A x x = 0 := hA.1
  have hs : ∀ x y : Fin 5, A x y = -A y x := hA.2
  have h10 : A 1 0 = -A 0 1 := hs 1 0
  have h20 : A 2 0 = -A 0 2 := hs 2 0
  have h30 : A 3 0 = -A 0 3 := hs 3 0
  have h40 : A 4 0 = -A 0 4 := hs 4 0
  have h21 : A 2 1 = -A 1 2 := hs 2 1
  have h31 : A 3 1 = -A 1 3 := hs 3 1
  have h41 : A 4 1 = -A 1 4 := hs 4 1
  have h32 : A 3 2 = -A 2 3 := hs 3 2
  have h42 : A 4 2 = -A 2 4 := hs 4 2
  have h43 : A 4 3 = -A 3 4 := hs 4 3
  fin_cases i <;>
    simp [finSum, finSumAux, pfaffianVec5, pfaffian4, matMinor, skipIdx,
          hd 0, hd 1, hd 2, hd 3, hd 4,
          h10, h20, h30, h40, h21, h31, h41, h32, h42, h43] <;>
    ring

lemma pairSign_self (a : Fin 5) : pairSign a a = 0 := by
  simp [pairSign]

lemma pairSign_symm (a b : Fin 5) : pairSign a b = -pairSign b a := by
  unfold pairSign
  split_ifs <;> omega

lemma leviCivita5_swap12 (a b c d e : Fin 5) :
    leviCivita5 b a c d e = -leviCivita5 a b c d e := by
  unfold leviCivita5
  rw [pairSign_symm b a]
  ring

lemma leviCivita5_swap34 (a b c d e : Fin 5) :
    leviCivita5 a b d c e = -leviCivita5 a b c d e := by
  unfold leviCivita5
  rw [pairSign_symm d c]
  ring

lemma leviCivita5_swap45 (a b c d e : Fin 5) :
    leviCivita5 a b c e d = -leviCivita5 a b c d e := by
  unfold leviCivita5
  rw [pairSign_symm e d]
  ring

lemma leviCivita5_eq_zero_12 (a c d e : Fin 5) :
    leviCivita5 a a c d e = 0 := by
  simp [leviCivita5, pairSign_self]

lemma leviCivita5_eq_zero_34 (a b c e : Fin 5) :
    leviCivita5 a b c c e = 0 := by
  simp [leviCivita5, pairSign_self]

lemma leviCivita5_eq_zero_45 (a b c d : Fin 5) :
    leviCivita5 a b c d d = 0 := by
  simp [leviCivita5, pairSign_self]

lemma leviCivita5_eq_zero_35 (a b c d : Fin 5) :
    leviCivita5 a b c d c = 0 := by
  simp [leviCivita5, pairSign_self]

lemma hodge_left_kernel :
    ∀ p q p' q' : Fin 5, p'.val < q'.val →
      (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        if i.val < j.val ∧ j.val < k.val then
          leviCivita5 p q i j k * leviCivita5 p' q' i j k
        else 0) =
      if p = p' ∧ q = q' then 1 else if p = q' ∧ q = p' then -1 else 0 := by
  decide

lemma hodge_right_kernel_sorted :
    ∀ i j k i' j' k' : Fin 5,
      i.val < j.val → j.val < k.val → i'.val < j'.val → j'.val < k'.val →
      (∑ p : Fin 5, ∑ q : Fin 5,
        if p.val < q.val then
          leviCivita5 p q i j k * leviCivita5 p q i' j' k'
        else 0) =
      if i = i' ∧ j = j' ∧ k = k' then 1 else 0 := by
  decide

lemma quadrupleToResolvent_alt (Q : BhargavaQuadruple) :
    IsAltTrilinear5to4 (quadrupleToResolvent Q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i k r
    simp only [quadrupleToResolvent, finSum_eq_sum]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
      split_ifs <;> simp [leviCivita5_eq_zero_34]
  · intro i j r
    simp only [quadrupleToResolvent, finSum_eq_sum]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
      split_ifs <;> simp [leviCivita5_eq_zero_45]
  · intro i j r
    simp only [quadrupleToResolvent, finSum_eq_sum]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
      split_ifs <;> simp [leviCivita5_eq_zero_35]
  · intro i j k r
    simp only [quadrupleToResolvent, finSum_eq_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · rw [leviCivita5_swap34]; ring
    · simp
  · intro i j k r
    simp only [quadrupleToResolvent, finSum_eq_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · rw [leviCivita5_swap45]; ring
    · simp

lemma hodge_sorted_eq (g : Fin 5 → Fin 5 → Fin 5 → Int)
    (h12 : ∀ a c : Fin 5, g a a c = 0)
    (h23 : ∀ a b : Fin 5, g a b b = 0)
    (hs12 : ∀ a b c : Fin 5, g b a c = -g a b c)
    (hs23 : ∀ a b c : Fin 5, g a c b = -g a b c)
    (f : Fin 5 → Fin 5 → Fin 5 → Int)
    (f12 : ∀ a c : Fin 5, f a a c = 0)
    (f23 : ∀ a b : Fin 5, f a b b = 0)
    (fs12 : ∀ a b c : Fin 5, f b a c = -f a b c)
    (fs23 : ∀ a b c : Fin 5, f a c b = -f a b c)
    (hbase : ∀ a b c : Fin 5, a.val < b.val → b.val < c.val → g a b c = f a b c) :
    ∀ a b c : Fin 5, g a b c = f a b c := by
  have step12 : ∀ a b c : Fin 5, a.val ≤ b.val → b.val ≤ c.val → g a b c = f a b c := by
    intro a b c hab hbc
    by_cases hab' : a.val < b.val
    · by_cases hbc' : b.val < c.val
      · exact hbase a b c hab' hbc'
      · have heq : b = c := Fin.ext (by omega)
        subst heq; rw [h23, f23]
    · have heq : a = b := Fin.ext (by omega)
      subst heq; rw [h12, f12]
  have step_bc : ∀ a b c : Fin 5, a.val ≤ b.val → g a b c = f a b c := by
    intro a b c hab
    by_cases hbc : b.val ≤ c.val
    · exact step12 a b c hab hbc
    · have hcb : c.val ≤ b.val := by omega
      by_cases hac : a.val ≤ c.val
      · rw [hs23 a c b, fs23 a c b, step12 a c b hac hcb]
      · have hca : c.val ≤ a.val := by omega
        rw [hs23 a c b, fs23 a c b, hs12 c a b, fs12 c a b, step12 c a b hca hab]
  intro a b c
  by_cases hab : a.val ≤ b.val
  · exact step_bc a b c hab
  · have hba : b.val ≤ a.val := by omega
    rw [hs12 b a c, fs12 b a c, step_bc b a c hba]

theorem part2_hodge_Q :
    ∀ Q : BhargavaQuadruple, IsBhargavaQuadruple Q →
      IsAltTrilinear5to4 (quadrupleToResolvent Q) ∧
      resolventToQuadruple (quadrupleToResolvent Q) = Q := by
  intro Q hQ
  refine ⟨quadrupleToResolvent_alt Q, ?_⟩
  ext r p q
  simp only [resolventToQuadruple, quadrupleToResolvent, finSum_eq_sum]
  have hswap : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
      if i.val < j.val ∧ j.val < k.val then
        leviCivita5 p q i j k * ∑ p' : Fin 5, ∑ q' : Fin 5,
          if p'.val < q'.val then leviCivita5 p' q' i j k * Q r p' q' else 0
      else 0) =
    ∑ p' : Fin 5, ∑ q' : Fin 5,
      if p'.val < q'.val then
        (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
          if i.val < j.val ∧ j.val < k.val then
            leviCivita5 p q i j k * leviCivita5 p' q' i j k
          else 0) * Q r p' q'
      else 0 := by
    have h1 : ∀ i j k : Fin 5,
        (if i.val < j.val ∧ j.val < k.val then
          leviCivita5 p q i j k * ∑ p' : Fin 5, ∑ q' : Fin 5,
            if p'.val < q'.val then leviCivita5 p' q' i j k * Q r p' q' else 0
        else 0) =
        ∑ p' : Fin 5, ∑ q' : Fin 5,
          if p'.val < q'.val then
            (if i.val < j.val ∧ j.val < k.val then
              leviCivita5 p q i j k * leviCivita5 p' q' i j k
            else 0) * Q r p' q'
          else 0 := by
      intro i j k
      by_cases hijk : i.val < j.val ∧ j.val < k.val
      · simp only [hijk, ↓reduceIte, true_and]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q' _ => ?_
        split_ifs <;> ring
      · simp only [hijk, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun q' _ => ?_
        split_ifs <;> simp
    simp_rw [h1]
    have hcomm_jk : ∀ G : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Int,
        (∑ j : Fin 5, ∑ k : Fin 5, ∑ p' : Fin 5, ∑ q' : Fin 5, G j k p' q') =
        (∑ p' : Fin 5, ∑ q' : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, G j k p' q') := by
      intro G
      calc ∑ j, ∑ k, ∑ p', ∑ q', G j k p' q'
          = ∑ j, ∑ p', ∑ k, ∑ q', G j k p' q' := by refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ p', ∑ j, ∑ k, ∑ q', G j k p' q' := Finset.sum_comm
        _ = ∑ p', ∑ j, ∑ q', ∑ k, G j k p' q' := by refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ p', ∑ q', ∑ j, ∑ k, G j k p' q' := by refine Finset.sum_congr rfl fun p' _ => Finset.sum_comm
    calc ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ p' : Fin 5, ∑ q' : Fin 5, _
        = ∑ i : Fin 5, ∑ p' : Fin 5, ∑ q' : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, _ := by
            refine Finset.sum_congr rfl fun i _ => hcomm_jk _
      _ = ∑ p' : Fin 5, ∑ i : Fin 5, ∑ q' : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, _ := Finset.sum_comm
      _ = ∑ p' : Fin 5, ∑ q' : Fin 5, ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, _ := by
            refine Finset.sum_congr rfl fun p' _ => Finset.sum_comm
      _ = ∑ p' : Fin 5, ∑ q' : Fin 5,
            if p'.val < q'.val then
              (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
                if i.val < j.val ∧ j.val < k.val then
                  leviCivita5 p q i j k * leviCivita5 p' q' i j k
                else 0) * Q r p' q'
            else 0 := by
            refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => ?_
            by_cases hpq : p'.val < q'.val
            · simp only [hpq, ↓reduceIte, Finset.sum_mul]
            · simp [hpq]
  rw [hswap]
  have hker : ∀ p' q' : Fin 5,
      (if p'.val < q'.val then
        (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
          if i.val < j.val ∧ j.val < k.val then
            leviCivita5 p q i j k * leviCivita5 p' q' i j k
          else 0) * Q r p' q'
      else 0) =
      (if p'.val < q'.val then
        (if p = p' ∧ q = q' then 1 else if p = q' ∧ q = p' then -1 else 0) * Q r p' q'
      else 0) := by
    intro p' q'
    by_cases hpq : p'.val < q'.val
    · simp only [hpq, ↓reduceIte, hodge_left_kernel p q p' q' hpq]
    · simp [hpq]
  simp_rw [hker]
  by_cases hpq : p.val < q.val
  · rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp [hpq]
      · intro q' _ hq'
        split_ifs with hlt h1 h2
        · exfalso; exact hq' h1.2.symm
        · exfalso; rcases h2 with ⟨rfl, rfl⟩; omega
        · ring
        · rfl
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun q' _ => ?_
      split_ifs with hlt h1 h2
      · exfalso; exact hp' h1.1.symm
      · exfalso; rcases h2 with ⟨rfl, rfl⟩; omega
      · ring
      · rfl
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · by_cases hqp : q.val < p.val
    · rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single p]
        · have hne : ¬ (p = q ∧ q = p) := by rintro ⟨rfl, _⟩; omega
          simp [hqp, hne, (hQ r).2 p q]
        · intro q' _ hq'
          split_ifs with hlt h1 h2
          · exfalso; rcases h1 with ⟨rfl, rfl⟩; omega
          · exfalso; exact hq' h2.1.symm
          · ring
          · rfl
        · intro hp; exact absurd (Finset.mem_univ p) hp
      · intro p' _ hp'
        refine Finset.sum_eq_zero fun q' _ => ?_
        split_ifs with hlt h1 h2
        · exfalso; rcases h1 with ⟨rfl, rfl⟩; omega
        · exfalso; exact hp' h2.2.symm
        · ring
        · rfl
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · have heq : p = q := Fin.ext (by omega)
      subst heq
      rw [(hQ r).1 p]
      refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun q' _ => ?_
      split_ifs with hlt h1 h2
      · exfalso; rcases h1 with ⟨rfl, rfl⟩; omega
      · exfalso; rcases h2 with ⟨rfl, rfl⟩; omega
      · ring
      · rfl

theorem part2_hodge_f :
    ∀ f : Fin 5 → Fin 5 → Fin 5 → Fin 4 → Int, IsAltTrilinear5to4 f →
      IsBhargavaQuadruple (resolventToQuadruple f) ∧
      quadrupleToResolvent (resolventToQuadruple f) = f := by
  intro f hf
  refine ⟨?_, ?_⟩
  · intro r
    refine ⟨?_, ?_⟩
    · intro p
      simp only [resolventToQuadruple, finSum_eq_sum]
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => by split_ifs <;> simp [leviCivita5_eq_zero_12]
    · intro p q
      simp only [resolventToQuadruple, finSum_eq_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · rw [leviCivita5_swap12]; ring
      · simp
  · ext i j k r
    have hsort := hodge_sorted_eq
      (fun a b c => quadrupleToResolvent (resolventToQuadruple f) a b c r)
      (fun a c => (quadrupleToResolvent_alt (resolventToQuadruple f)).1 a c r)
      (fun a b => (quadrupleToResolvent_alt (resolventToQuadruple f)).2.1 a b r)
      (fun a b c => (quadrupleToResolvent_alt (resolventToQuadruple f)).2.2.2.1 a b c r)
      (fun a b c => (quadrupleToResolvent_alt (resolventToQuadruple f)).2.2.2.2 a b c r)
      (fun a b c => f a b c r)
      (fun a c => hf.1 a c r)
      (fun a b => hf.2.1 a b r)
      (fun a b c => hf.2.2.2.1 a b c r)
      (fun a b c => hf.2.2.2.2 a b c r)
    apply hsort
    intro a b c hab hbc
    simp only [quadrupleToResolvent, resolventToQuadruple, finSum_eq_sum]
    have h1 : ∀ p q : Fin 5,
        (if p.val < q.val then
          leviCivita5 p q a b c * ∑ i' : Fin 5, ∑ j' : Fin 5, ∑ k' : Fin 5,
            if i'.val < j'.val ∧ j'.val < k'.val then
              leviCivita5 p q i' j' k' * f i' j' k' r
            else 0
        else 0) =
        ∑ i' : Fin 5, ∑ j' : Fin 5, ∑ k' : Fin 5,
          if i'.val < j'.val ∧ j'.val < k'.val then
            (if p.val < q.val then leviCivita5 p q a b c * leviCivita5 p q i' j' k' else 0) * f i' j' k' r
          else 0 := by
      intro p q
      by_cases hpq : p.val < q.val
      · simp only [hpq, ↓reduceIte]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        split_ifs <;> ring
      · simp only [hpq, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_
        split_ifs <;> simp
    simp_rw [h1]
    have hswap : (∑ p : Fin 5, ∑ q : Fin 5, ∑ i' : Fin 5, ∑ j' : Fin 5, ∑ k' : Fin 5,
        if i'.val < j'.val ∧ j'.val < k'.val then
          (if p.val < q.val then leviCivita5 p q a b c * leviCivita5 p q i' j' k' else 0) * f i' j' k' r
        else 0) =
      ∑ i' : Fin 5, ∑ j' : Fin 5, ∑ k' : Fin 5,
        if i'.val < j'.val ∧ j'.val < k'.val then
          (∑ p : Fin 5, ∑ q : Fin 5,
            if p.val < q.val then leviCivita5 p q a b c * leviCivita5 p q i' j' k' else 0) * f i' j' k' r
        else 0 := by
      have hA : ∀ (G : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Int),
          (∑ p : Fin 5, ∑ q : Fin 5, ∑ j' : Fin 5, ∑ k' : Fin 5, G p q j' k') =
          (∑ j' : Fin 5, ∑ k' : Fin 5, ∑ p : Fin 5, ∑ q : Fin 5, G p q j' k') := by
        intro G
        calc ∑ p : Fin 5, ∑ q : Fin 5, ∑ j' : Fin 5, ∑ k' : Fin 5, G p q j' k'
            = ∑ p : Fin 5, ∑ j' : Fin 5, ∑ q : Fin 5, ∑ k' : Fin 5, G p q j' k' := by
                refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ j' : Fin 5, ∑ p : Fin 5, ∑ q : Fin 5, ∑ k' : Fin 5, G p q j' k' := Finset.sum_comm
          _ = ∑ j' : Fin 5, ∑ p : Fin 5, ∑ k' : Fin 5, ∑ q : Fin 5, G p q j' k' := by
                refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ j' : Fin 5, ∑ k' : Fin 5, ∑ p : Fin 5, ∑ q : Fin 5, G p q j' k' := by
                refine Finset.sum_congr rfl fun j' _ => Finset.sum_comm
      calc ∑ p : Fin 5, ∑ q : Fin 5, ∑ i' : Fin 5, ∑ j' : Fin 5, ∑ k' : Fin 5, _
          = ∑ p : Fin 5, ∑ i' : Fin 5, ∑ q : Fin 5, ∑ j' : Fin 5, ∑ k' : Fin 5, _ := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ i' : Fin 5, ∑ p : Fin 5, ∑ q : Fin 5, ∑ j' : Fin 5, ∑ k' : Fin 5, _ := Finset.sum_comm
        _ = ∑ i' : Fin 5, ∑ j' : Fin 5, ∑ k' : Fin 5, ∑ p : Fin 5, ∑ q : Fin 5, _ := by
              refine Finset.sum_congr rfl fun i' _ => hA _
        _ = ∑ i' : Fin 5, ∑ j' : Fin 5, ∑ k' : Fin 5,
              if i'.val < j'.val ∧ j'.val < k'.val then
                (∑ p : Fin 5, ∑ q : Fin 5,
                  if p.val < q.val then leviCivita5 p q a b c * leviCivita5 p q i' j' k' else 0) * f i' j' k' r
              else 0 := by
            refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ =>
              Finset.sum_congr rfl fun k' _ => ?_
            by_cases hijk : i'.val < j'.val ∧ j'.val < k'.val
            · simp only [hijk, ↓reduceIte, true_and]
              symm
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_mul]
            · rw [if_neg hijk]
              simp only [hijk, ↓reduceIte, Finset.sum_const_zero]
    rw [hswap]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single c]
        · rw [if_pos ⟨hab, hbc⟩, hodge_right_kernel_sorted a b c a b c hab hbc hab hbc]
          simp
        · intro k' _ hk'
          split_ifs with hijk
          · rw [hodge_right_kernel_sorted a b c a b k' hab hbc hijk.1 hijk.2]
            simp [Ne.symm hk']
          · rfl
        · intro hc; exact absurd (Finset.mem_univ c) hc
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun k' _ => ?_
        split_ifs with hijk
        · rw [hodge_right_kernel_sorted a b c a j' k' hab hbc hijk.1 hijk.2]
          simp [Ne.symm hj']
        · rfl
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_
      split_ifs with hijk
      · rw [hodge_right_kernel_sorted a b c i' j' k' hab hbc hijk.1 hijk.2]
        simp [Ne.symm hi']
      · rfl
    · intro ha; exact absurd (Finset.mem_univ a) ha

/-! ## Part 3: Split quintic-sextic resolvent, fundamental resolvent map, and S_5 -> S_6 -/

lemma ringDisc_splitQuintic : ringDisc splitQuintic = 1 := by decide

lemma gramMatrix_splitSextic_eq :
    gramMatrix splitSextic = fun i j : Fin 6 => if i = j then 1 else 0 := by
  decide

lemma ringDisc_splitSextic : ringDisc splitSextic = 1 := by
  unfold ringDisc
  rw [gramMatrix_splitSextic_eq]
  decide

lemma gramMatrix_splitSexticResolvent_eq :
    gramMatrix splitSexticResolvent = fun i j : Fin 6 =>
      if i.val = 0 then (if j.val = 0 then 6 else if j.val = 5 then 4 else 4)
      else if j.val = 0 then (if i.val = 5 then 4 else 4)
      else if i.val = 5 ∧ j.val = 5 then 16
      else if i.val = 5 ∨ j.val = 5 then 8
      else if i = j then 8 else 4 := by
  decide

lemma ringDisc_splitSexticResolvent : ringDisc splitSexticResolvent = 4096 := by
  unfold ringDisc
  rw [gramMatrix_splitSexticResolvent_eq]
  decide

lemma embedSWMat_det : matDet 6 embedSWMat = 64 := by decide

def embedSW : RingEmbedding splitSexticResolvent splitSextic where
  mat := embedSWMat
  det_ne_zero := by rw [embedSWMat_det]; decide
  map_one := by decide
  map_mul := by
    intro x y
    ext k
    fin_cases k <;>
      simp [matVec, ringMul, splitSexticResolvent, splitSextic, swStruct, embedSWMat, finSum, finSumAux] <;>
      ring

def edgeInSynthemeBool (r : Fin 5) (u v : Fin 6) : Bool :=
  let ((a1, b1), (a2, b2), (a3, b3)) := syntheme r
  ((u == a1 && v == b1) || (u == b1 && v == a1)) ||
  ((u == a2 && v == b2) || (u == b2 && v == a2)) ||
  ((u == a3 && v == b3) || (u == b3 && v == a3))

lemma edgeInSynthemeBool_iff (r : Fin 5) (u v : Fin 6) :
    edgeInSynthemeBool r u v = true ↔ edgeInSyntheme r u v := by
  simp only [edgeInSynthemeBool, edgeInSyntheme, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

lemma syntheme_partition_bool :
    ∀ u v : Fin 6, u ≠ v → ∃ r : Fin 5, edgeInSynthemeBool r u v = true ∧
      ∀ r' : Fin 5, edgeInSynthemeBool r' u v = true → r' = r := by
  decide

lemma syntheme_partition :
    ∀ u v : Fin 6, u ≠ v → ∃ r : Fin 5, edgeInSyntheme r u v ∧ ∀ r' : Fin 5, edgeInSyntheme r' u v → r' = r := by
  intro u v huv
  rcases syntheme_partition_bool u v huv with ⟨r, hr, huniq⟩
  exact ⟨r, (edgeInSynthemeBool_iff r u v).mp hr, fun r' hr' => huniq r' ((edgeInSynthemeBool_iff r' u v).mpr hr')⟩

lemma det3_div2_of_col_sum_even (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Int)
    (ha : 2 ∣ a0 + a1 + a2) (hb : 2 ∣ b0 + b1 + b2) (hc : 2 ∣ c0 + c1 + c2) :
    2 ∣ det3 a0 a1 a2 b0 b1 b2 c0 c1 c2 := by
  rcases ha with ⟨sa, hsa⟩
  rcases hb with ⟨sb, hsb⟩
  rcases hc with ⟨sc, hsc⟩
  have ha0 : a0 = 2 * sa - a1 - a2 := by omega
  have hb0 : b0 = 2 * sb - b1 - b2 := by omega
  have hc0 : c0 = 2 * sc - c1 - c2 := by omega
  rw [ha0, hb0, hc0]
  refine ⟨sa * (b1 * c2 - b2 * c1) - sb * (a1 * c2 - a2 * c1) + sc * (a1 * b2 - a2 * b1), ?_⟩
  simp only [det3]
  ring

lemma det3_scale2_div16 (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Int)
    (ha : 2 ∣ a0 + a1 + a2) (hb : 2 ∣ b0 + b1 + b2) (hc : 2 ∣ c0 + c1 + c2) :
    16 ∣ det3 (2 * a0) (2 * a1) (2 * a2) (2 * b0) (2 * b1) (2 * b2) (2 * c0) (2 * c1) (2 * c2) := by
  have hdet : det3 (2 * a0) (2 * a1) (2 * a2) (2 * b0) (2 * b1) (2 * b2) (2 * c0) (2 * c1) (2 * c2) =
      8 * det3 a0 a1 a2 b0 b1 b2 c0 c1 c2 := by
    simp only [det3]; ring
  rw [hdet]
  rcases det3_div2_of_col_sum_even a0 a1 a2 b0 b1 b2 c0 c1 c2 ha hb hc with ⟨q, hq⟩
  rw [hq]
  exact ⟨q, by ring⟩

lemma syntheme_all_distinct (r : Fin 5) :
    let ((a1, b1), (a2, b2), (a3, b3)) := syntheme r
    a1 ≠ b1 ∧ a1 ≠ a2 ∧ a1 ≠ b2 ∧ a1 ≠ a3 ∧ a1 ≠ b3 ∧
    b1 ≠ a2 ∧ b1 ≠ b2 ∧ b1 ≠ a3 ∧ b1 ≠ b3 ∧
    a2 ≠ b2 ∧ a2 ≠ a3 ∧ a2 ≠ b3 ∧
    b2 ≠ a3 ∧ b2 ≠ b3 ∧ a3 ≠ b3 := by
  fin_cases r <;> decide

lemma syntheme_sum_half (r : Fin 5) (u : Fin 6 → Int)
    (hsum : (∑ i : Fin 5, u i.succ) % 2 = 0) (hu0 : u 0 = 0) :
    let ((a1, b1), (a2, b2), (a3, b3)) := syntheme r
    2 ∣ (u a1 - u b1) + (u a2 - u b2) + (u a3 - u b3) := by
  fin_cases r <;>
    simp [syntheme, hu0] <;>
    (have h0 : (u 1 + u 2 + u 3 + u 4 + u 5) % 2 = 0 := by
      simpa [Fin.sum_univ_five, add_assoc] using hsum
     omega)

lemma synthemeDet_div16_of_inHyperplaneAll (r : Fin 5) (x y z : Fin 6 → Int)
    (hx : inHyperplaneSubring (fun _ => true) x)
    (hy : inHyperplaneSubring (fun _ => true) y)
    (hz : inHyperplaneSubring (fun _ => true) z) :
    16 ∣ synthemeDet r x y z := by
  let ux : Fin 6 → Int := fun i => (x i - x 0) / 2
  let uy : Fin 6 → Int := fun i => (y i - y 0) / 2
  let uz : Fin 6 → Int := fun i => (z i - z 0) / 2
  have hux : ∀ i, x i - x 0 = 2 * ux i := fun i => by
    have := hx.1 i; dsimp [ux]; omega
  have huy : ∀ i, y i - y 0 = 2 * uy i := fun i => by
    have := hy.1 i; dsimp [uy]; omega
  have huz : ∀ i, z i - z 0 = 2 * uz i := fun i => by
    have := hz.1 i; dsimp [uz]; omega
  have hux0 : ux 0 = 0 := by simp [ux]
  have huy0 : uy 0 = 0 := by simp [uy]
  have huz0 : uz 0 = 0 := by simp [uz]
  have hsx : (∑ i : Fin 5, ux i.succ) % 2 = 0 := by
    simpa [ux, finSum_eq_sum] using hx.2
  have hsy : (∑ i : Fin 5, uy i.succ) % 2 = 0 := by
    simpa [uy, finSum_eq_sum] using hy.2
  have hsz : (∑ i : Fin 5, uz i.succ) % 2 = 0 := by
    simpa [uz, finSum_eq_sum] using hz.2
  have hdiffx : ∀ a b : Fin 6, x a - x b = 2 * (ux a - ux b) := fun a b => by
    have ha := hux a; have hb := hux b; omega
  have hdiffy : ∀ a b : Fin 6, y a - y b = 2 * (uy a - uy b) := fun a b => by
    have ha := huy a; have hb := huy b; omega
  have hdiffz : ∀ a b : Fin 6, z a - z b = 2 * (uz a - uz b) := fun a b => by
    have ha := huz a; have hb := huz b; omega
  unfold synthemeDet
  simp only [hdiffx, hdiffy, hdiffz]
  exact det3_scale2_div16 _ _ _ _ _ _ _ _ _
    (syntheme_sum_half r ux hsx hux0)
    (syntheme_sum_half r uy hsy huy0)
    (syntheme_sum_half r uz hsz huz0)

lemma matVec_embedSW_inHyperplane (v : Fin 6 → Int) :
    inHyperplaneSubring (fun _ => true) (matVec embedSWMat v) := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;>
      (simp [matVec, embedSWMat, finSum, finSumAux]; try omega)
  · simp [matVec, embedSWMat, finSum, finSumAux]
    omega

lemma part3_div16 :
    ∀ r : Fin 5, ∀ x y z : Fin 6 → Int,
      16 ∣ synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z) := by
  intro r x y z
  exact synthemeDet_div16_of_inHyperplaneAll r _ _ _
    (matVec_embedSW_inHyperplane x)
    (matVec_embedSW_inHyperplane y)
    (matVec_embedSW_inHyperplane z)

lemma det3_swap12 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) :
    det3 a21 a22 a23 a11 a12 a13 a31 a32 a33 = -det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 := by
  simp only [det3]; ring

lemma det3_swap23 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) :
    det3 a11 a12 a13 a31 a32 a33 a21 a22 a23 = -det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 := by
  simp only [det3]; ring

lemma int_neg_ediv_of_dvd (A : Int) (h : (16 : Int) ∣ A) : (-A) / 16 = -(A / 16) := by
  rcases h with ⟨q, rfl⟩
  have h1 : -(16 * q) = 16 * (-q) := by ring
  rw [h1]
  omega

lemma part3_resolvent_alt :
    ∀ x y z : Fin 6 → Int, ∀ r : Fin 5,
      splitFundamentalResolvent y x z r = -splitFundamentalResolvent x y z r ∧
      splitFundamentalResolvent x z y r = -splitFundamentalResolvent x y z r ∧
      splitFundamentalResolvent (stdBasis 0) y z r = 0 := by
  intro x y z r
  refine ⟨?_, ?_, ?_⟩
  · unfold splitFundamentalResolvent
    have hsw : synthemeDet r (matVec embedSWMat y) (matVec embedSWMat x) (matVec embedSWMat z) =
        -synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z) := by
      unfold synthemeDet
      exact det3_swap12 ..
    rw [hsw]
    exact int_neg_ediv_of_dvd _ (part3_div16 r x y z)
  · unfold splitFundamentalResolvent
    have hsw : synthemeDet r (matVec embedSWMat x) (matVec embedSWMat z) (matVec embedSWMat y) =
        -synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z) := by
      unfold synthemeDet
      exact det3_swap23 ..
    rw [hsw]
    exact int_neg_ediv_of_dvd _ (part3_div16 r x y z)
  · unfold splitFundamentalResolvent
    have h0 : matVec embedSWMat (stdBasis 0) = fun _ => 1 := by decide
    rw [h0]
    simp [synthemeDet, det3]

lemma synthemeDet_sum_zero (X Y Z : Fin 6 → Int) :
    finSum (fun r : Fin 5 => synthemeDet r X Y Z) = 0 := by
  simp only [finSum, finSumAux, synthemeDet, syntheme, det3]
  ring

lemma part3_resolvent_sum_zero :
    ∀ x y z : Fin 6 → Int, finSum (splitFundamentalResolvent x y z) = 0 := by
  intro x y z
  have h16 : (16 : Int) * finSum (splitFundamentalResolvent x y z) = 0 := by
    rw [finSum_eq_sum, Finset.mul_sum]
    have hterm : ∀ r : Fin 5, 16 * splitFundamentalResolvent x y z r =
        synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z) := by
      intro r
      unfold splitFundamentalResolvent
      rcases part3_div16 r x y z with ⟨q, hq⟩
      rw [hq]
      omega
    simp_rw [hterm]
    rw [← finSum_eq_sum]
    exact synthemeDet_sum_zero _ _ _
  omega

lemma phi_basis1 : splitFundamentalResolvent (stdBasis 1) (stdBasis 4) (stdBasis 5) =
    fun r : Fin 5 => if r.val = 0 then 1 else if r.val = 3 then -1 else 0 := by decide
lemma phi_basis2 : splitFundamentalResolvent (stdBasis 1) (stdBasis 3) (stdBasis 5) =
    fun r : Fin 5 => if r.val = 1 then 1 else if r.val = 2 then -1 else 0 := by decide
lemma phi_basis3 : splitFundamentalResolvent (stdBasis 1) (stdBasis 3) (stdBasis 4) =
    fun r : Fin 5 => if r.val = 2 then -1 else if r.val = 3 then 1 else 0 := by decide
lemma phi_basis4 : splitFundamentalResolvent (stdBasis 2) (stdBasis 3) (stdBasis 4) =
    fun r : Fin 5 => if r.val = 3 then 1 else if r.val = 4 then -1 else 0 := by decide

lemma part3_resolvent_surj :
    ∀ v : Fin 5 → Int, finSum v = 0 →
      ∃ (a b c d : Int),
        ∀ r : Fin 5,
          v r = a * splitFundamentalResolvent (stdBasis 1) (stdBasis 4) (stdBasis 5) r +
                b * splitFundamentalResolvent (stdBasis 1) (stdBasis 3) (stdBasis 5) r +
                c * splitFundamentalResolvent (stdBasis 1) (stdBasis 3) (stdBasis 4) r +
                d * splitFundamentalResolvent (stdBasis 2) (stdBasis 3) (stdBasis 4) r := by
  intro v hv
  refine ⟨v 0, v 1, -v 1 - v 2, -v 4, ?_⟩
  have hvsum : v 0 + v 1 + v 2 + v 3 + v 4 = 0 := by
    simpa [finSum, finSumAux, add_assoc] using hv
  intro r
  rw [phi_basis1, phi_basis2, phi_basis3, phi_basis4]
  fin_cases r <;> (simp; try omega)

def mkPerm6 (f g : Fin 6 → Fin 6) (hl : ∀ i, g (f i) = i) (hr : ∀ i, f (g i) = i) : Perm6 :=
  ⟨f, g, hl, hr⟩

def sigma0 : Perm6 := mkPerm6 ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide)
def sigma1 : Perm6 := mkPerm6 ![1, 0, 2, 5, 4, 3] ![1, 0, 2, 5, 4, 3] (by decide) (by decide)
def sigma2 : Perm6 := mkPerm6 ![2, 0, 1, 4, 5, 3] ![1, 2, 0, 5, 3, 4] (by decide) (by decide)
def sigma3 : Perm6 := mkPerm6 ![3, 0, 1, 5, 2, 4] ![1, 2, 4, 0, 5, 3] (by decide) (by decide)
def sigma4 : Perm6 := mkPerm6 ![4, 0, 1, 2, 3, 5] ![1, 2, 3, 4, 0, 5] (by decide) (by decide)
def sigma5 : Perm6 := mkPerm6 ![5, 0, 1, 3, 4, 2] ![1, 2, 5, 3, 4, 0] (by decide) (by decide)

def perm6Inv (σ : Perm6) : Perm6 :=
  ⟨σ.invFun, σ.toFun, σ.right_inv, σ.left_inv⟩

def perm6Comp (τ σ : Perm6) : Perm6 :=
  ⟨fun i => τ.toFun (σ.toFun i), fun i => σ.invFun (τ.invFun i),
   fun i => by simp [τ.left_inv, σ.left_inv],
   fun i => by simp [σ.right_inv, τ.right_inv]⟩

def sigmaRep (i : Fin 6) : Perm6 :=
  match i with
  | 0 => sigma0
  | 1 => sigma1
  | 2 => sigma2
  | 3 => sigma3
  | 4 => sigma4
  | 5 => sigma5

def preservesSynthemesBool (σ : Perm6) : Bool :=
  (List.finRange 5).all fun r =>
    (List.finRange 5).any fun r' =>
      (List.finRange 6).all fun u =>
        (List.finRange 6).all fun v =>
          edgeInSynthemeBool r u v == edgeInSynthemeBool r' (σ.toFun u) (σ.toFun v)

lemma preservesSynthemes_of_bool (σ : Perm6) (h : preservesSynthemesBool σ = true) :
    PreservesSynthemes σ := by
  unfold preservesSynthemesBool at h
  simp only [List.all_eq_true, List.any_eq_true, List.mem_finRange, beq_iff_eq, forall_true_left, true_and] at h
  intro r
  rcases h r with ⟨r', hr'⟩
  refine ⟨r', fun u v => ?_⟩
  rw [← edgeInSynthemeBool_iff r u v, ← edgeInSynthemeBool_iff r' (σ.toFun u) (σ.toFun v), hr' u v]

lemma sigmaRep_preserves_bool (k : Fin 6) : preservesSynthemesBool (sigmaRep k) = true := by
  fin_cases k <;> decide

lemma sigmaRep_inv_preserves_bool (k : Fin 6) : preservesSynthemesBool (perm6Inv (sigmaRep k)) = true := by
  fin_cases k <;> decide

lemma sigmaRep_preserves (k : Fin 6) : PreservesSynthemes (sigmaRep k) :=
  preservesSynthemes_of_bool _ (sigmaRep_preserves_bool k)

lemma sigmaRep_inv_preserves (k : Fin 6) : PreservesSynthemes (perm6Inv (sigmaRep k)) :=
  preservesSynthemes_of_bool _ (sigmaRep_inv_preserves_bool k)

lemma perm6Comp_preserves {τ σ : Perm6} (hτ : PreservesSynthemes τ) (hσ : PreservesSynthemes σ) :
    PreservesSynthemes (perm6Comp τ σ) := by
  intro r
  rcases hσ r with ⟨r1, hr1⟩
  rcases hτ r1 with ⟨r2, hr2⟩
  refine ⟨r2, fun u v => ?_⟩
  simpa [perm6Comp] using (hr1 u v).trans (hr2 (σ.toFun u) (σ.toFun v))

lemma sigmaRep_zero (k : Fin 6) : (sigmaRep k).toFun 0 = k := by
  fin_cases k <;> decide

lemma part3_s5_transitive :
    ∀ i j : Fin 6, ∃ σ : Perm6, PreservesSynthemes σ ∧ σ.toFun i = j := by
  intro i j
  refine ⟨perm6Comp (sigmaRep j) (perm6Inv (sigmaRep i)),
    perm6Comp_preserves (sigmaRep_preserves j) (sigmaRep_inv_preserves i), ?_⟩
  simp [perm6Comp, perm6Inv]
  have h1 : (sigmaRep i).invFun i = 0 := by
    calc (sigmaRep i).invFun i = (sigmaRep i).invFun ((sigmaRep i).toFun 0) := by rw [sigmaRep_zero]
      _ = 0 := (sigmaRep i).left_inv 0
  rw [h1, sigmaRep_zero]

lemma part3_s5_preserves_SW (σ : Perm6) :
    ∀ x : Fin 6 → Int,
      inHyperplaneSubring (fun _ => true) x →
      inHyperplaneSubring (fun _ => true) (fun i => x (σ.toFun i)) := by
  intro x hx
  let u : Fin 6 → Int := fun i => (x i - x 0) / 2
  have hu : ∀ i, x i = x 0 + 2 * u i := fun i => by
    have := hx.1 i; dsimp [u]; omega
  have husum : (∑ i : Fin 6, u i) % 2 = 0 := by
    have hu0 : u 0 = 0 := by simp [u]
    have hsum5 : (∑ i : Fin 5, u i.succ) % 2 = 0 := by
      simpa [u, finSum_eq_sum] using hx.2
    rw [Fin.sum_univ_succ, hu0, zero_add]
    exact hsum5
  let e : Fin 6 ≃ Fin 6 := ⟨σ.toFun, σ.invFun, σ.left_inv, σ.right_inv⟩
  have hsum_eq : (∑ i : Fin 6, u (σ.toFun i)) = ∑ i : Fin 6, u i := by
    exact Equiv.sum_comp e u
  refine ⟨?_, ?_⟩
  · intro i
    dsimp only
    rw [hu (σ.toFun i), hu (σ.toFun 0)]
    omega
  · rw [finSum_eq_sum]
    have hterm : ∀ i : Fin 5, ((x (σ.toFun i.succ) - x (σ.toFun 0)) / 2) =
        u (σ.toFun i.succ) - u (σ.toFun 0) := by
      intro i
      rw [hu (σ.toFun i.succ), hu (σ.toFun 0)]
      omega
    simp only [↓reduceIte, hterm]
    have h6 : (∑ i : Fin 6, u (σ.toFun i)) = u (σ.toFun 0) + ∑ i : Fin 5, u (σ.toFun i.succ) :=
      Fin.sum_univ_succ _
    have h5 : (∑ i : Fin 5, (u (σ.toFun i.succ) - u (σ.toFun 0))) =
        (∑ i : Fin 6, u (σ.toFun i)) - 6 * u (σ.toFun 0) := by
      rw [h6, Finset.sum_sub_distrib]
      simp [Finset.sum_const]
      ring
    rw [h5, hsum_eq]
    omega

def pick3 {α : Type*} (m : Fin 3) (a b c : α) : α :=
  if m = 0 then a else if m = 1 then b else c

lemma det3_cols_perm_sign (m0 m1 m2 : Fin 3) (s0 s1 s2 : Int)
    (hs0 : s0 = 1 ∨ s0 = -1) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (hm01 : m0 ≠ m1) (hm02 : m0 ≠ m2) (hm12 : m1 ≠ m2) :
    ∃ s : Int, (s = 1 ∨ s = -1) ∧
      ∀ (u0 u1 u2 v0 v1 v2 : Int × Int × Int),
        v0 = (s0 * pick3 m0 u0.1 u1.1 u2.1,
              s0 * pick3 m0 u0.2.1 u1.2.1 u2.2.1,
              s0 * pick3 m0 u0.2.2 u1.2.2 u2.2.2) →
        v1 = (s1 * pick3 m1 u0.1 u1.1 u2.1,
              s1 * pick3 m1 u0.2.1 u1.2.1 u2.2.1,
              s1 * pick3 m1 u0.2.2 u1.2.2 u2.2.2) →
        v2 = (s2 * pick3 m2 u0.1 u1.1 u2.1,
              s2 * pick3 m2 u0.2.1 u1.2.1 u2.2.1,
              s2 * pick3 m2 u0.2.2 u1.2.2 u2.2.2) →
        det3 v0.1 v1.1 v2.1 v0.2.1 v1.2.1 v2.2.1 v0.2.2 v1.2.2 v2.2.2 =
          s * det3 u0.1 u1.1 u2.1 u0.2.1 u1.2.1 u2.2.1 u0.2.2 u1.2.2 u2.2.2 := by
  have hs012 : s0 * s1 * s2 = 1 ∨ s0 * s1 * s2 = -1 := by
    rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> decide
  fin_cases m0 <;> fin_cases m1 <;> fin_cases m2
  all_goals first
    | exact absurd rfl hm01
    | exact absurd rfl hm02
    | exact absurd rfl hm12
    | (rcases hs012 with hs | hs
       · first
         | exact ⟨1, Or.inl rfl, fun u0 u1 u2 v0 v1 v2 hv0 hv1 hv2 => by
             rw [hv0, hv1, hv2]; simp only [pick3, det3]; norm_num
             have : s0 * s1 * s2 = 1 := hs
             linear_combination u0.1 * u1.2.1 * u2.2.2 * this - u0.1 * u1.2.2 * u2.2.1 * this -
               u0.2.1 * u1.1 * u2.2.2 * this + u0.2.1 * u1.2.2 * u2.1 * this +
               u0.2.2 * u1.1 * u2.2.1 * this - u0.2.2 * u1.2.1 * u2.1 * this⟩
         | exact ⟨-1, Or.inr rfl, fun u0 u1 u2 v0 v1 v2 hv0 hv1 hv2 => by
             rw [hv0, hv1, hv2]; simp only [pick3, det3]; norm_num
             have : s0 * s1 * s2 = 1 := hs
             linear_combination -(u0.1 * u1.2.1 * u2.2.2 * this) + u0.1 * u1.2.2 * u2.2.1 * this +
               u0.2.1 * u1.1 * u2.2.2 * this - u0.2.1 * u1.2.2 * u2.1 * this -
               u0.2.2 * u1.1 * u2.2.1 * this + u0.2.2 * u1.2.1 * u2.1 * this⟩
       · first
         | exact ⟨-1, Or.inr rfl, fun u0 u1 u2 v0 v1 v2 hv0 hv1 hv2 => by
             rw [hv0, hv1, hv2]; simp only [pick3, det3]; norm_num
             have : s0 * s1 * s2 = -1 := hs
             linear_combination u0.1 * u1.2.1 * u2.2.2 * this - u0.1 * u1.2.2 * u2.2.1 * this -
               u0.2.1 * u1.1 * u2.2.2 * this + u0.2.1 * u1.2.2 * u2.1 * this +
               u0.2.2 * u1.1 * u2.2.1 * this - u0.2.2 * u1.2.1 * u2.1 * this⟩
         | exact ⟨1, Or.inl rfl, fun u0 u1 u2 v0 v1 v2 hv0 hv1 hv2 => by
             rw [hv0, hv1, hv2]; simp only [pick3, det3]; norm_num
             have : s0 * s1 * s2 = -1 := hs
             linear_combination -(u0.1 * u1.2.1 * u2.2.2 * this) + u0.1 * u1.2.2 * u2.2.1 * this +
               u0.2.1 * u1.1 * u2.2.2 * this - u0.2.1 * u1.2.2 * u2.1 * this -
               u0.2.2 * u1.1 * u2.2.1 * this + u0.2.2 * u1.2.1 * u2.1 * this⟩)

lemma edge_match_syntheme (r : Fin 5) (u v : Fin 6) (h : edgeInSyntheme r u v) :
    let ((a1, b1), (a2, b2), (a3, b3)) := syntheme r
    ∃ m : Fin 3, ∃ s : Int, (s = 1 ∨ s = -1) ∧
      ∀ f : Fin 6 → Int,
        f u - f v = s * pick3 m (f a1 - f b1) (f a2 - f b2) (f a3 - f b3) := by
  dsimp only
  unfold edgeInSyntheme at h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨0, 1, Or.inl rfl, fun f => by simp [pick3, syntheme]⟩
  · exact ⟨0, -1, Or.inr rfl, fun f => by simp [pick3, syntheme]⟩
  · exact ⟨1, 1, Or.inl rfl, fun f => by simp [pick3, syntheme]⟩
  · exact ⟨1, -1, Or.inr rfl, fun f => by simp [pick3, syntheme]⟩
  · exact ⟨2, 1, Or.inl rfl, fun f => by simp [pick3, syntheme]⟩
  · exact ⟨2, -1, Or.inr rfl, fun f => by simp [pick3, syntheme]⟩

lemma part3_s5_intertwine (σ : Perm6) (hσ : PreservesSynthemes σ) (r : Fin 5) :
    ∃ r' : Fin 5, ∃ s : Int, (s = 1 ∨ s = -1) ∧
      ∀ x y z : Fin 6 → Int,
        synthemeDet r' (fun i => x (σ.invFun i)) (fun i => y (σ.invFun i)) (fun i => z (σ.invFun i)) =
          s * synthemeDet r x y z := by
  rcases hσ r with ⟨r', hr'⟩
  have hdisj := syntheme_all_distinct r'
  dsimp only at hdisj
  have hedges : ∀ c d : Fin 6, edgeInSyntheme r' c d → edgeInSyntheme r (σ.invFun c) (σ.invFun d) := by
    intro c d hcd
    exact (hr' (σ.invFun c) (σ.invFun d)).mpr (by simpa [σ.right_inv] using hcd)
  have he1 : edgeInSyntheme r' (syntheme r').1.1 (syntheme r').1.2 := by
    unfold edgeInSyntheme; left; left; exact ⟨rfl, rfl⟩
  have he2 : edgeInSyntheme r' (syntheme r').2.1.1 (syntheme r').2.1.2 := by
    unfold edgeInSyntheme; right; left; left; exact ⟨rfl, rfl⟩
  have he3 : edgeInSyntheme r' (syntheme r').2.2.1 (syntheme r').2.2.2 := by
    unfold edgeInSyntheme; right; right; left; exact ⟨rfl, rfl⟩
  rcases edge_match_syntheme r _ _ (hedges _ _ he1) with ⟨m0, s0, hs0, hm0⟩
  rcases edge_match_syntheme r _ _ (hedges _ _ he2) with ⟨m1, s1, hs1, hm1⟩
  rcases edge_match_syntheme r _ _ (hedges _ _ he3) with ⟨m2, s2, hs2, hm2⟩
  have hinv_inj : Function.Injective σ.invFun := by
    intro a b hab
    have := congr_arg σ.toFun hab
    simpa [σ.right_inv] using this
  have hne_pair : ∀ (c1 d1 c2 d2 : Fin 6), c1 ≠ d1 → c1 ≠ c2 → c1 ≠ d2 →
      ∀ (m1 m2 : Fin 3) (s1 s2 : Int), (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
      (∀ f : Fin 6 → Int, f (σ.invFun c1) - f (σ.invFun d1) =
        s1 * pick3 m1 (f (syntheme r).1.1 - f (syntheme r).1.2)
                      (f (syntheme r).2.1.1 - f (syntheme r).2.1.2)
                      (f (syntheme r).2.2.1 - f (syntheme r).2.2.2)) →
      (∀ f : Fin 6 → Int, f (σ.invFun c2) - f (σ.invFun d2) =
        s2 * pick3 m2 (f (syntheme r).1.1 - f (syntheme r).1.2)
                      (f (syntheme r).2.1.1 - f (syntheme r).2.1.2)
                      (f (syntheme r).2.2.1 - f (syntheme r).2.2.2)) →
      m1 ≠ m2 := by
    intro c1 d1 c2 d2 hcd1 hc12 hc1d2 m1 m2 s1 s2 hs1 hs2 hmA hmB hm_eq
    subst hm_eq
    let f : Fin 6 → Int := fun i => if i = σ.invFun c1 then 1 else 0
    have hA := hmA f
    have hB := hmB f
    have hfc1 : f (σ.invFun c1) = 1 := if_pos rfl
    have hfd1 : f (σ.invFun d1) = 0 := if_neg (fun h => hcd1 (hinv_inj h.symm))
    have hfc2 : f (σ.invFun c2) = 0 := if_neg (fun h => hc12 (hinv_inj h.symm))
    have hfd2 : f (σ.invFun d2) = 0 := if_neg (fun h => hc1d2 (hinv_inj h.symm))
    rw [hfc1, hfd1, sub_zero] at hA
    rw [hfc2, hfd2, sub_zero] at hB
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega
  have hm01 : m0 ≠ m1 := hne_pair _ _ _ _ hdisj.1 hdisj.2.1 hdisj.2.2.1 m0 m1 s0 s1 hs0 hs1 hm0 hm1
  have hm02 : m0 ≠ m2 := hne_pair _ _ _ _ hdisj.1 hdisj.2.2.2.1 hdisj.2.2.2.2.1 m0 m2 s0 s2 hs0 hs2 hm0 hm2
  have hm12 : m1 ≠ m2 := hne_pair _ _ _ _ hdisj.2.2.2.2.2.2.2.2.2.1 hdisj.2.2.2.2.2.2.2.2.2.2.1 hdisj.2.2.2.2.2.2.2.2.2.2.2.1 m1 m2 s1 s2 hs1 hs2 hm1 hm2
  rcases det3_cols_perm_sign m0 m1 m2 s0 s1 s2 hs0 hs1 hs2 hm01 hm02 hm12 with ⟨s, hs, hdet⟩
  refine ⟨r', s, hs, fun x y z => ?_⟩
  unfold synthemeDet
  exact hdet
    (x (syntheme r).1.1 - x (syntheme r).1.2, y (syntheme r).1.1 - y (syntheme r).1.2, z (syntheme r).1.1 - z (syntheme r).1.2)
    (x (syntheme r).2.1.1 - x (syntheme r).2.1.2, y (syntheme r).2.1.1 - y (syntheme r).2.1.2, z (syntheme r).2.1.1 - z (syntheme r).2.1.2)
    (x (syntheme r).2.2.1 - x (syntheme r).2.2.2, y (syntheme r).2.2.1 - y (syntheme r).2.2.2, z (syntheme r).2.2.1 - z (syntheme r).2.2.2)
    (x (σ.invFun (syntheme r').1.1) - x (σ.invFun (syntheme r').1.2),
     y (σ.invFun (syntheme r').1.1) - y (σ.invFun (syntheme r').1.2),
     z (σ.invFun (syntheme r').1.1) - z (σ.invFun (syntheme r').1.2))
    (x (σ.invFun (syntheme r').2.1.1) - x (σ.invFun (syntheme r').2.1.2),
     y (σ.invFun (syntheme r').2.1.1) - y (σ.invFun (syntheme r').2.1.2),
     z (σ.invFun (syntheme r').2.1.1) - z (σ.invFun (syntheme r').2.1.2))
    (x (σ.invFun (syntheme r').2.2.1) - x (σ.invFun (syntheme r').2.2.2),
     y (σ.invFun (syntheme r').2.2.1) - y (σ.invFun (syntheme r').2.2.2),
     z (σ.invFun (syntheme r').2.2.1) - z (σ.invFun (syntheme r').2.2.2))
    (by rw [hm0 x, hm0 y, hm0 z]; simp [syntheme])
    (by rw [hm1 x, hm1 y, hm1 z]; simp [syntheme])
    (by rw [hm2 x, hm2 y, hm2 z]; simp [syntheme])

/-! ## Part 4: Sharp discriminant & index obstructions and separating non-resolvent witnesses -/

theorem part4_cube_div :
    ∀ dR dS : Int, dS = (16 * dR) ^ 3 →
      (∃ k : Int, dS = k ^ 3) ∧ (4096 : Int) ∣ dS := by
  intro dR dS h
  refine ⟨⟨16 * dR, h⟩, ⟨dR ^ 3, ?_⟩⟩
  rw [h]
  ring

lemma nat_two_pow_div_sq (k m : Nat) (h : 2 ^ (2 * k) ∣ m ^ 2) : 2 ^ k ∣ m := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
      have h4 : 4 ∣ m ^ 2 := by
        have hdvd : 4 ∣ 2 ^ (2 * (k + 1)) := by
          have : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
            rw [mul_add, pow_add]; norm_num; ring
          exact ⟨2 ^ (2 * k), this⟩
        exact dvd_trans hdvd h
      have h2m : 2 ∣ m := by
        rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t, by omega⟩
        · have : m ^ 2 = 4 * (t * t + t) + 1 := by rw [ht]; ring
          rcases h4 with ⟨q, hq⟩
          omega
      rcases h2m with ⟨m', rfl⟩
      have h' : 2 ^ (2 * k) ∣ m' ^ 2 := by
        rcases h with ⟨q, hq⟩
        have hmul : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
          rw [mul_add, pow_add]; norm_num; ring
        rw [hmul] at hq
        have hsq : (2 * m') ^ 2 = 4 * m' ^ 2 := by ring
        rw [hsq] at hq
        have h4eq : 4 * m' ^ 2 = 4 * (2 ^ (2 * k) * q) := by rw [hq]; ring
        exact ⟨q, Nat.eq_of_mul_eq_mul_left (by decide) h4eq⟩
      rcases ih m' h' with ⟨t, ht⟩
      exact ⟨t, by rw [ht, pow_succ]; ring⟩

lemma nat_sq_eq_cube {u d : Nat} (hu : 0 < u) (_hd : 0 < d) (heq : u ^ 2 = d ^ 3) :
    ∃ t : Nat, 0 < t ∧ u = t ^ 3 := by
  let g := Nat.gcd u d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hu
  have hgu : g ∣ u := Nat.gcd_dvd_left u d
  have hgd : g ∣ d := Nat.gcd_dvd_right u d
  rcases hgu with ⟨a, ha⟩
  rcases hgd with ⟨b, hb⟩
  have hcop : Nat.Coprime a b := by
    have := Nat.gcd_mul_left g a b
    have hgcd : Nat.gcd (g * a) (g * b) = g := by rw [← ha, ← hb]
    rw [hgcd] at this
    have hg1 : g * 1 = g * Nat.gcd a b := by rw [mul_one, ← this]
    exact (Nat.eq_of_mul_eq_mul_left hg hg1).symm
  have h1 : g ^ 2 * a ^ 2 = g ^ 3 * b ^ 3 := by
    calc g ^ 2 * a ^ 2 = (g * a) ^ 2 := by ring
      _ = u ^ 2 := by rw [← ha]
      _ = d ^ 3 := heq
      _ = (g * b) ^ 3 := by rw [← hb]
      _ = g ^ 3 * b ^ 3 := by ring
  have h2 : a ^ 2 = g * b ^ 3 := by
    have hg2 : 0 < g ^ 2 := sq_pos_of_pos hg
    have h1' : g ^ 2 * a ^ 2 = g ^ 2 * (g * b ^ 3) := by
      calc g ^ 2 * a ^ 2 = g ^ 3 * b ^ 3 := h1
        _ = g ^ 2 * (g * b ^ 3) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg2 h1'
  have hb_dvd : b ∣ a ^ 2 := ⟨g * b ^ 2, by rw [h2]; ring⟩
  have hcop_sq : Nat.Coprime (a ^ 2) b := hcop.pow_left 2
  have hb1 : b = 1 := hcop_sq.symm.eq_one_of_dvd hb_dvd
  have ha0 : 0 < a := by
    by_contra h0
    have ha_zero : a = 0 := by omega
    rw [ha_zero] at ha
    omega
  refine ⟨a, ha0, ?_⟩
  rw [hb1, one_pow, mul_one] at h2
  rw [ha, ← h2]
  ring

theorem part4_index_iff :
    ∀ (S : RankRing 6) (e : RingEmbedding S splitSextic),
      (∃ dR : Int, ringDisc S = (16 * dR) ^ 3) ↔
      (∃ t : Nat, t > 0 ∧ Int.natAbs (matDet 6 e.mat) = 64 * t ^ 3) := by
  intro S e
  have hdisc : ringDisc S = matDet 6 e.mat * matDet 6 e.mat := by
    rw [part1_disc_embedding 6 S splitSextic e, ringDisc_splitSextic, mul_one]
  let m := Int.natAbs (matDet 6 e.mat)
  have hm_pos : 0 < m := Int.natAbs_pos.mpr e.det_ne_zero
  have hm_sq : (m : Int) ^ 2 = ringDisc S := by
    rw [hdisc, ← sq, Int.natAbs_sq]
  constructor
  · rintro ⟨dR, hdR⟩
    have hdR_pos : 0 < dR := by
      have hpos : 0 < (16 * dR) ^ 3 := by rw [← hdR, ← hm_sq]; positivity
      by_contra hle
      have hle' : 16 * dR ≤ 0 := by omega
      have h3 : (16 * dR) ^ 3 ≤ 0 := by
        have hsq : 0 ≤ (16 * dR) ^ 2 := sq_nonneg _
        nlinarith
      omega
    let d := Int.natAbs dR
    have hd_cast : (d : Int) = dR := Int.natAbs_of_nonneg (by omega)
    have hd_pos : 0 < d := by omega
    have hnat : m ^ 2 = 4096 * d ^ 3 := by
      have hcast : ((m ^ 2 : Nat) : Int) = ((4096 * d ^ 3 : Nat) : Int) := by
        push_cast
        rw [hm_sq, hdR, hd_cast]
        ring
      exact Int.ofNat.inj hcast
    have h2_12 : 2 ^ (2 * 6) ∣ m ^ 2 := ⟨d ^ 3, by simpa using hnat⟩
    have h64 : 64 ∣ m := by simpa using nat_two_pow_div_sq 6 m h2_12
    rcases h64 with ⟨u, hu_eq⟩
    have hu_pos : 0 < u := by
      by_contra h0
      have : u = 0 := by omega
      rw [this, mul_zero] at hu_eq
      omega
    have hu_sq : u ^ 2 = d ^ 3 := by
      have h1 : 4096 * u ^ 2 = 4096 * d ^ 3 := by
        calc 4096 * u ^ 2 = (64 * u) ^ 2 := by ring
          _ = m ^ 2 := by rw [← hu_eq]
          _ = 4096 * d ^ 3 := hnat
      omega
    rcases nat_sq_eq_cube hu_pos hd_pos hu_sq with ⟨t, ht_pos, ht_eq⟩
    exact ⟨t, ht_pos, by change m = 64 * t ^ 3; rw [hu_eq, ht_eq]⟩
  · rintro ⟨t, _, ht⟩
    refine ⟨(t : Int) ^ 2, ?_⟩
    have ht' : m = 64 * t ^ 3 := ht
    rw [← hm_sq, ht']
    push_cast
    ring

def scaleSplitSexticStruct (k : Int) (i j m : Fin 6) : Int :=
  if i.val = 0 then (if m = j then 1 else 0)
  else if j.val = 0 then (if m = i then 1 else 0)
  else if i = j ∧ j = m then k else 0

def scaleSplitSextic2 : RankRing 6 where
  c := scaleSplitSexticStruct 2
  one := stdBasis 0
  c_comm := by decide
  c_assoc := by decide
  one_mul := by decide

def scaleSplitSextic4 : RankRing 6 where
  c := scaleSplitSexticStruct 4
  one := stdBasis 0
  c_comm := by decide
  c_assoc := by decide
  one_mul := by decide

def scaleEmbedMat (k : Int) : Fin 6 → Fin 6 → Int :=
  fun row col => if col.val = 0 then 1 else if row = col then k else 0

def scaleEmbed2 : RingEmbedding scaleSplitSextic2 splitSextic where
  mat := scaleEmbedMat 2
  det_ne_zero := by decide
  map_one := by decide
  map_mul := by
    intro x y
    ext k
    fin_cases k <;>
      simp [matVec, ringMul, scaleSplitSextic2, scaleSplitSexticStruct, splitSextic, scaleEmbedMat, finSum, finSumAux] <;>
      ring

def scaleEmbed4 : RingEmbedding scaleSplitSextic4 splitSextic where
  mat := scaleEmbedMat 4
  det_ne_zero := by decide
  map_one := by decide
  map_mul := by
    intro x y
    ext k
    fin_cases k <;>
      simp [matVec, ringMul, scaleSplitSextic4, scaleSplitSexticStruct, splitSextic, scaleEmbedMat, finSum, finSumAux] <;>
      ring

theorem part4_witnesses :
    (¬ ∃ dR : Int, ringDisc splitSextic = (16 * dR) ^ 3) ∧
    (∃ S2 : RankRing 6, (∃ e : RingEmbedding S2 splitSextic, matDet 6 e.mat = 32) ∧
      ringDisc S2 = 1024 ∧ ¬ ∃ dR : Int, ringDisc S2 = (16 * dR) ^ 3) ∧
    (∃ S4 : RankRing 6, (∃ e : RingEmbedding S4 splitSextic, matDet 6 e.mat = 1024) ∧
      ringDisc S4 = 1048576 ∧ (4096 : Int) ∣ ringDisc S4 ∧
      ¬ ∃ dR : Int, ringDisc S4 = (16 * dR) ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨dR, hdR⟩
    rw [ringDisc_splitSextic] at hdR
    have hdiv := (part4_cube_div dR 1 hdR).2
    omega
  · have hdet2 : matDet 6 scaleEmbed2.mat = 32 := by decide
    have hdisc2 : ringDisc scaleSplitSextic2 = 1024 := by
      rw [part1_disc_embedding 6 scaleSplitSextic2 splitSextic scaleEmbed2, hdet2, ringDisc_splitSextic]
      norm_num
    refine ⟨scaleSplitSextic2, ⟨scaleEmbed2, hdet2⟩, hdisc2, ?_⟩
    rintro ⟨dR, hdR⟩
    rw [hdisc2] at hdR
    have hdiv := (part4_cube_div dR 1024 hdR).2
    omega
  · have hdet4 : matDet 6 scaleEmbed4.mat = 1024 := by decide
    have hdisc4 : ringDisc scaleSplitSextic4 = 1048576 := by
      rw [part1_disc_embedding 6 scaleSplitSextic4 splitSextic scaleEmbed4, hdet4, ringDisc_splitSextic]
      norm_num
    refine ⟨scaleSplitSextic4, ⟨scaleEmbed4, hdet4⟩, hdisc4, ⟨256, by rw [hdisc4]; norm_num⟩, ?_⟩
    rintro ⟨dR, hdR⟩
    rw [hdisc4] at hdR
    have hcube : dR ^ 3 = 256 := by
      have : 4096 * dR ^ 3 = 4096 * 256 := by
        calc 4096 * dR ^ 3 = (16 * dR) ^ 3 := by ring
          _ = 1048576 := hdR.symm
          _ = 4096 * 256 := by norm_num
      omega
    have hle : dR ≤ 6 ∨ 7 ≤ dR := by omega
    rcases hle with h6 | h7
    · have : dR ^ 3 ≤ 216 := by
        by_cases hneg : dR ≤ 0
        · have : 0 ≤ dR ^ 2 := sq_nonneg dR
          nlinarith
        · have hsq : dR * dR ≤ 36 := by nlinarith
          have h3 : dR ^ 3 = dR * (dR * dR) := by ring
          nlinarith
      omega
    · have : 343 ≤ dR ^ 3 := by
        have hsq : 49 ≤ dR * dR := by nlinarith
        have h3 : dR ^ 3 = dR * (dR * dR) := by ring
        nlinarith
      omega

/-! ## Part 5: Exact uniqueness of S_W among all 31 index-64 hyperplane subrings of Z^6 -/

def b2n (b : Bool) : Nat := if b then 1 else 0

lemma b2n_lt_two (b : Bool) : b2n b < 2 := by
  cases b <;> decide

def boolsOf (m : Fin 32) : Fin 5 → Bool :=
  fun i => (m.val / 2 ^ i.val) % 2 = 1

def maskOf (c : Fin 5 → Bool) : Fin 32 :=
  ⟨b2n (c 0) + 2 * (b2n (c 1) + 2 * (b2n (c 2) + 2 * (b2n (c 3) + 2 * b2n (c 4)))), by
    have h0 := b2n_lt_two (c 0)
    have h1 := b2n_lt_two (c 1)
    have h2 := b2n_lt_two (c 2)
    have h3 := b2n_lt_two (c 3)
    have h4 := b2n_lt_two (c 4)
    omega⟩

lemma boolsOf_maskOf_aux (b0 b1 b2 b3 b4 : Bool) :
    boolsOf (maskOf (fun i : Fin 5 => match i with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4)) =
      (fun i : Fin 5 => match i with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

lemma boolsOf_maskOf (c : Fin 5 → Bool) : boolsOf (maskOf c) = c := by
  have hc : c = (fun i : Fin 5 => match i with | 0 => c 0 | 1 => c 1 | 2 => c 2 | 3 => c 3 | 4 => c 4) := by
    ext i
    fin_cases i <;> rfl
  conv_lhs => rw [hc]
  conv_rhs => rw [hc]
  exact boolsOf_maskOf_aux (c 0) (c 1) (c 2) (c 3) (c 4)

lemma hyperplaneBasisMat_det_mask :
    ∀ (m : Fin 32) (p : Fin 5), boolsOf m p = true →
      Int.natAbs (matDet 6 (hyperplaneBasisMat (boolsOf m) p)) = 64 := by
  decide +kernel

def basisWitnessCheck (c : Fin 5 → Bool) (p : Fin 5) : Bool :=
  (List.finRange 5).any fun r =>
    (List.finRange 6).any fun a =>
      (List.finRange 6).any fun b =>
        (List.finRange 6).any fun d =>
          decide (synthemeDet r
            (matVec (hyperplaneBasisMat c p) (stdBasis a))
            (matVec (hyperplaneBasisMat c p) (stdBasis b))
            (matVec (hyperplaneBasisMat c p) (stdBasis d)) % 16 ≠ 0)

lemma basisWitnessCheck_mask :
    ∀ (m : Fin 32) (p : Fin 5),
      boolsOf m p = true → m.val ≠ 31 → basisWitnessCheck (boolsOf m) p = true := by
  decide +kernel

lemma boolsOf_eq_true_of_val31 (m : Fin 32) (hm : m.val = 31) :
    ∀ i : Fin 5, boolsOf m i = true := by
  intro i
  fin_cases i <;> simp [boolsOf, hm]

lemma matVec_hyperplaneBasisMat_zero (c : Fin 5 → Bool) (p : Fin 5) (v : Fin 6 → Int) :
    matVec (hyperplaneBasisMat c p) v 0 = v 0 := by
  rw [matVec, finSum_eq_sum, Fin.sum_univ_succ]
  have h0 : hyperplaneBasisMat c p 0 0 = 1 := by simp [hyperplaneBasisMat]
  have hs : ∀ k : Fin 5, hyperplaneBasisMat c p 0 k.succ = 0 := by
    intro k
    by_cases hkp : k.succ.val = p.val + 1 <;> simp [hyperplaneBasisMat]
  simp [h0, hs]

lemma matVec_hyperplaneBasisMat_succ_ne (c : Fin 5 → Bool) (p i : Fin 5) (hip : i ≠ p) (v : Fin 6 → Int) :
    matVec (hyperplaneBasisMat c p) v i.succ = v 0 + 2 * v i.succ := by
  rw [matVec, finSum_eq_sum, Fin.sum_univ_succ]
  have h0 : hyperplaneBasisMat c p i.succ 0 = 1 := by simp [hyperplaneBasisMat]
  have hne_val : i.val ≠ p.val := Fin.val_ne_of_ne hip
  have hs : ∀ k : Fin 5, hyperplaneBasisMat c p i.succ k.succ * v k.succ =
      if k = i then 2 * v i.succ else 0 := by
    intro k
    have hk0 : k.val + 1 ≠ 0 := Nat.succ_ne_zero k.val
    by_cases hkp : k = p
    · subst hkp
      simp [hyperplaneBasisMat, Fin.val_succ, hne_val, hip.symm]
    · have hkpv : k.val ≠ p.val := Fin.val_ne_of_ne hkp
      by_cases hki : k = i
      · subst hki
        simp [hyperplaneBasisMat, Fin.val_succ, hkpv]
      · have hkiv : i.val ≠ k.val := Fin.val_ne_of_ne (Ne.symm hki)
        simp [hyperplaneBasisMat, Fin.val_succ, hkpv, hne_val, hkiv, hki]
  rw [h0, one_mul]
  simp_rw [hs]
  rw [Finset.sum_ite_eq']
  simp

lemma matVec_hyperplaneBasisMat_succ_eq (c : Fin 5 → Bool) (p : Fin 5) (v : Fin 6 → Int) :
    matVec (hyperplaneBasisMat c p) v p.succ =
      v 0 + 4 * v p.succ + ∑ k : Fin 5, if k = p then 0 else if c k then 2 * v k.succ else 0 := by
  rw [matVec, finSum_eq_sum, Fin.sum_univ_succ]
  have h0 : hyperplaneBasisMat c p p.succ 0 = 1 := by simp [hyperplaneBasisMat]
  have hsum : (∑ k : Fin 5, hyperplaneBasisMat c p p.succ k.succ * v k.succ) =
      4 * v p.succ + ∑ k : Fin 5, if k = p then 0 else if c k then 2 * v k.succ else 0 := by
    have hterm : ∀ k : Fin 5, hyperplaneBasisMat c p p.succ k.succ * v k.succ =
        (if k = p then 4 * v p.succ else 0) +
        (if k = p then 0 else if c k then 2 * v k.succ else 0) := by
      intro k
      have hk0 : k.val + 1 ≠ 0 := Nat.succ_ne_zero k.val
      by_cases hkp : k = p
      · subst hkp
        simp [hyperplaneBasisMat, Fin.val_succ]
      · have hkpv : k.val ≠ p.val := Fin.val_ne_of_ne hkp
        have hsub : hyperplaneBasisMat c p p.succ k.succ = if c k then 2 else 0 := by
          simp only [hyperplaneBasisMat, Fin.val_succ, hk0, Nat.add_right_cancel_iff, hkpv,
                     hkpv.symm, ↓reduceIte]
          rfl
        rw [hsub]
        cases c k <;> simp [hkp]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [h0, one_mul, hsum, add_assoc]

theorem part5_hyperplane :
    ∀ (c : Fin 5 → Bool) (p : Fin 5), c p = true →
      (inHyperplaneSubring c (fun _ => 1) ∧
        (∀ x y : Fin 6 → Int, inHyperplaneSubring c x → inHyperplaneSubring c y →
          inHyperplaneSubring c (fun i => x i + y i) ∧
          inHyperplaneSubring c (fun i => x i * y i)) ∧
        Int.natAbs (matDet 6 (hyperplaneBasisMat c p)) = 64 ∧
        (∀ v : Fin 6 → Int, inHyperplaneSubring c (matVec (hyperplaneBasisMat c p) v))) ∧
      ((∀ r : Fin 5, ∀ x y z : Fin 6 → Int,
          inHyperplaneSubring c x → inHyperplaneSubring c y → inHyperplaneSubring c z →
          16 ∣ synthemeDet r x y z) ↔ (∀ i : Fin 5, c i = true)) := by
  intro c p hcp
  have hmatVec : ∀ v : Fin 6 → Int, inHyperplaneSubring c (matVec (hyperplaneBasisMat c p) v) := by
    intro v
    have hrest_even : 2 ∣ ∑ k : Fin 5, if k = p then 0 else if c k then 2 * v k.succ else 0 := by
      refine Finset.dvd_sum fun k _ => ?_
      split_ifs <;> simp
    rcases hrest_even with ⟨qrest, hqrest⟩
    refine ⟨?_, ?_⟩
    · intro i
      rw [matVec_hyperplaneBasisMat_zero]
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rw [matVec_hyperplaneBasisMat_zero]; simp
      · by_cases hjp : j = p
        · subst hjp
          rw [matVec_hyperplaneBasisMat_succ_eq, hqrest]
          omega
        · rw [matVec_hyperplaneBasisMat_succ_ne c p j hjp]
          omega
    · rw [finSum_eq_sum]
      have hsum_eq : (∑ k : Fin 5, if k = p then 0 else if c k then 2 * v k.succ else 0) =
          2 * ∑ k : Fin 5, if k = p then 0 else if c k then v k.succ else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      have hterm : ∀ j : Fin 5,
          (if c j then (matVec (hyperplaneBasisMat c p) v j.succ - matVec (hyperplaneBasisMat c p) v 0) / 2 else 0) =
          (if j = p then 2 * v p.succ + ∑ k : Fin 5, if k = p then 0 else if c k then v k.succ else 0 else 0) +
          (if j = p then 0 else if c j then v j.succ else 0) := by
        intro j
        rw [matVec_hyperplaneBasisMat_zero]
        by_cases hjp : j = p
        · subst hjp
          rw [matVec_hyperplaneBasisMat_succ_eq, hsum_eq, hcp]
          simp
          omega
        · rw [matVec_hyperplaneBasisMat_succ_ne c p j hjp]
          simp only [hjp, ↓reduceIte, zero_add]
          split_ifs <;> omega
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      omega
  refine ⟨⟨?_, ?_, ?_, hmatVec⟩, ?_⟩
  · refine ⟨fun i => by simp, ?_⟩
    rw [finSum_eq_sum]
    simp
  · intro x y hx hy
    let ux : Fin 6 → Int := fun i => (x i - x 0) / 2
    let uy : Fin 6 → Int := fun i => (y i - y 0) / 2
    have hux : ∀ i, x i = x 0 + 2 * ux i := fun i => by
      have := hx.1 i; dsimp [ux]; omega
    have huy : ∀ i, y i = y 0 + 2 * uy i := fun i => by
      have := hy.1 i; dsimp [uy]; omega
    have hsx : (∑ i : Fin 5, if c i then ux i.succ else 0) % 2 = 0 := by
      simpa [ux, finSum_eq_sum] using hx.2
    have hsy : (∑ i : Fin 5, if c i then uy i.succ else 0) % 2 = 0 := by
      simpa [uy, finSum_eq_sum] using hy.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro i
      dsimp only
      rw [hux i, huy i]
      omega
    · rw [finSum_eq_sum]
      have hterm : ∀ i : Fin 5,
          (if c i then ((x i.succ + y i.succ) - (x 0 + y 0)) / 2 else 0) =
          (if c i then ux i.succ else 0) + (if c i then uy i.succ else 0) := by
        intro i
        rw [hux i.succ, huy i.succ]
        split_ifs <;> omega
      dsimp only
      simp_rw [hterm, Finset.sum_add_distrib]
      omega
    · intro i
      dsimp only
      have hdiff : x i * y i - x 0 * y 0 =
          2 * (y 0 * ux i + x 0 * uy i + 2 * ux i * uy i) := by
        rw [hux i, huy i]; ring
      rw [hdiff]
      omega
    · rw [finSum_eq_sum]
      have hterm : ∀ i : Fin 5,
          (if c i then (x i.succ * y i.succ - x 0 * y 0) / 2 else 0) =
          y 0 * (if c i then ux i.succ else 0) +
          x 0 * (if c i then uy i.succ else 0) +
          2 * (if c i then ux i.succ * uy i.succ else 0) := by
        intro i
        have hdiff : x i.succ * y i.succ - x 0 * y 0 =
            2 * (y 0 * ux i.succ + x 0 * uy i.succ + 2 * (ux i.succ * uy i.succ)) := by
          rw [hux i.succ, huy i.succ]; ring
        rw [hdiff]
        split_ifs <;> omega
      dsimp only
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rcases Int.dvd_of_emod_eq_zero hsx with ⟨qx, hqx⟩
      rcases Int.dvd_of_emod_eq_zero hsy with ⟨qy, hqy⟩
      rw [hqx, hqy]
      refine Int.emod_eq_zero_of_dvd ⟨y 0 * qx + x 0 * qy + ∑ i : Fin 5, if c i then ux i.succ * uy i.succ else 0, by ring⟩
  · rw [← boolsOf_maskOf c]
    exact hyperplaneBasisMat_det_mask (maskOf c) p (by rw [boolsOf_maskOf]; exact hcp)
  · constructor
    · intro hdiv
      by_contra hnot
      have hm31 : (maskOf c).val ≠ 31 := by
        intro h31
        apply hnot
        intro i
        rw [← boolsOf_maskOf c]
        exact boolsOf_eq_true_of_val31 (maskOf c) h31 i
      have hchk := basisWitnessCheck_mask (maskOf c) p (by rw [boolsOf_maskOf]; exact hcp) hm31
      rw [boolsOf_maskOf] at hchk
      unfold basisWitnessCheck at hchk
      simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq, true_and] at hchk
      rcases hchk with ⟨r, a, b, d, hne⟩
      have hdvd := hdiv r _ _ _ (hmatVec (stdBasis a)) (hmatVec (stdBasis b)) (hmatVec (stdBasis d))
      rcases hdvd with ⟨q, hq⟩
      rw [hq] at hne
      omega
    · intro hcall r x y z hx hy hz
      have hce : c = fun _ => true := funext hcall
      rw [hce] at hx hy hz
      exact synthemeDet_div16_of_inHyperplaneAll r x y z hx hy hz

end OMA.P_mo_283498

theorem OMA.solution : type_of% @OMA.S_mo_283498.main := by
  refine ⟨OMA.P_mo_283498.part1_disc_embedding,
    OMA.P_mo_283498.part1_unimodular,
    OMA.P_mo_283498.part1_content,
    OMA.P_mo_283498.part2_actions,
    OMA.P_mo_283498.part2_pfaffian4,
    OMA.P_mo_283498.part2_pfaffianVec5,
    OMA.P_mo_283498.part2_hodge_Q,
    OMA.P_mo_283498.part2_hodge_f,
    ⟨OMA.P_mo_283498.ringDisc_splitQuintic,
      OMA.P_mo_283498.ringDisc_splitSextic,
      OMA.P_mo_283498.ringDisc_splitSexticResolvent,
      by rw [OMA.P_mo_283498.ringDisc_splitSexticResolvent, OMA.P_mo_283498.ringDisc_splitQuintic]; decide,
      ⟨OMA.P_mo_283498.embedSW, rfl, OMA.P_mo_283498.embedSWMat_det⟩⟩,
    OMA.P_mo_283498.syntheme_partition,
    ⟨OMA.P_mo_283498.part3_div16,
      OMA.P_mo_283498.part3_resolvent_alt,
      OMA.P_mo_283498.part3_resolvent_sum_zero,
      OMA.P_mo_283498.part3_resolvent_surj⟩,
    ⟨OMA.P_mo_283498.part3_s5_transitive,
      fun σ hσ => ⟨OMA.P_mo_283498.part3_s5_preserves_SW σ,
        OMA.P_mo_283498.part3_s5_intertwine σ hσ⟩⟩,
    OMA.P_mo_283498.part4_cube_div,
    OMA.P_mo_283498.part4_index_iff,
    OMA.P_mo_283498.part4_witnesses,
    OMA.P_mo_283498.part5_hyperplane⟩
