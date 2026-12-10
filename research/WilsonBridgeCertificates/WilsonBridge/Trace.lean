import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import WilsonBridge.Algebra

/-!
# Finite real diagonal transfer matrices

A finite matrix model of the reflected Wilson trace, at integer time steps.
This file does not construct the Wilson transfer matrix.
-/
open scoped BigOperators
namespace WilsonBridge

noncomputable def stepDifference (h : ℕ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f => f
  | m+1, f => fun k => stepDifference h m f (k+h) - stepDifference h m f k

theorem stepDifference_sum {ι : Type*} [Fintype ι]
    (h m k : ℕ) (f : ι → ℕ → ℝ) :
    stepDifference h m (fun t => ∑ i, f i t) k =
      ∑ i, stepDifference h m (f i) k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
      simp only [stepDifference, ih, Finset.sum_sub_distrib]

theorem stepDifference_const_mul (h m k : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    stepDifference h m (fun t => c * f t) k = c * stepDifference h m f k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
      simp only [stepDifference, ih, mul_sub]

/-- All even and odd differences of one finite-temperature transition. -/
theorem stepDifference_transition (x y : ℝ) (h N m k : ℕ)
    (hw : k + m*h ≤ N) :
    stepDifference h m (fun t => x^t*y^(N-t)) k =
      x^k*y^(N-(k+m*h))*(x^h-y^h)^m := by
  induction m generalizing k with
  | zero => simp [stepDifference]
  | succ m ih =>
      have hw' : k + m*h + h ≤ N := by
        simpa [Nat.succ_mul, Nat.add_assoc] using hw
      have ha : k+h+m*h ≤ N := by omega
      have hb : k+m*h ≤ N := by omega
      have heq : N-(k+h+m*h) = N-(k+(m+1)*h) := by
        rw [Nat.add_mul]
        omega
      have hf : N-(k+m*h) = N-(k+(m+1)*h)+h := by
        rw [Nat.add_mul]
        omega
      simp only [stepDifference, ih _ ha, ih _ hb]
      rw [heq, hf, pow_add x k h, pow_add y _ h, pow_succ]
      ring

section Trace

variable {ι : Type*} [Fintype ι]

noncomputable def transitionSum (lam : ι → ℝ) (B : Matrix ι ι ℝ)
    (N k : ℕ) : ℝ :=
  ∑ i, ∑ j, B i j ^ 2 * (lam i ^ k * lam j ^ (N-k))

/-- A diagonal basis calculation of the exact two-sided finite trace. -/
theorem reflected_trace_diagonal [DecidableEq ι]
    (lam : ι → ℝ) (B : Matrix ι ι ℝ) (N k : ℕ) :
    Matrix.trace (B.transpose * Matrix.diagonal (fun i => lam i^k) * B *
      Matrix.diagonal (fun j => lam j^(N-k))) = transitionSum lam B N k := by
  let A := Matrix.diagonal (fun i => lam i^k)
  let D := Matrix.diagonal (fun j => lam j^(N-k))
  change Matrix.trace (B.transpose * A * B * D) = _
  rw [mul_assoc B.transpose A B]
  have he (i j : ι) :
      (B.transpose * (A * B)) i j = ∑ l, B l i * (lam l^k * B l j) := by
    rw [Matrix.mul_apply]
    simp only [A, Matrix.transpose_apply, Matrix.diagonal_mul]
  simp only [Matrix.trace, Matrix.diag_apply, D, Matrix.mul_diagonal, he, transitionSum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem stepDifference_trace (lam : ι → ℝ) (B : Matrix ι ι ℝ)
    (h N m k : ℕ) (hw : k + m*h ≤ N) :
    stepDifference h m (transitionSum lam B N) k =
      ∑ i, ∑ j, B i j^2 *
        (lam i^k * lam j^(N-(k+m*h)) * (lam i^h-lam j^h)^m) := by
  unfold transitionSum
  simp_rw [stepDifference_sum, stepDifference_const_mul,
    stepDifference_transition _ _ _ _ _ _ hw]

/-- Entrywise HS summands for the periodic even-difference formula. -/
theorem even_trace_as_weighted_squares (lam : ι → ℝ) (B : Matrix ι ι ℝ)
    (h N m k : ℕ) (hw : k + (2*m)*h ≤ N) :
    stepDifference h (2*m) (transitionSum lam B N) k =
      ∑ i, ∑ j, (lam i^k * lam j^(N-(k+(2*m)*h))) *
        (B i j * (lam i^h-lam j^h)^m)^2 := by
  rw [stepDifference_trace _ _ _ _ _ _ hw]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show (lam i^h-lam j^h)^(2*m) = ((lam i^h-lam j^h)^m)^2 by
    rw [mul_comm 2 m, pow_mul]]
  ring

theorem even_trace_nonneg (lam : ι → ℝ) (B : Matrix ι ι ℝ)
    (h N m k : ℕ) (hw : k + (2*m)*h ≤ N) (hl : ∀ i, 0 ≤ lam i) :
    0 ≤ stepDifference h (2*m) (transitionSum lam B N) k := by
  rw [even_trace_as_weighted_squares _ _ _ _ _ _ hw]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (pow_nonneg (hl i) _) (pow_nonneg (hl j) _)) (sq_nonneg _)))

/-- Diagonal centering (e.g. a multiple of the empty slab in this basis)
vanishes after a nonzero even filter. -/
theorem even_trace_add_diagonal [DecidableEq ι] (lam d : ι → ℝ)
    (B : Matrix ι ι ℝ) (h N m k : ℕ) (hm : m ≠ 0)
    (hw : k + (2*m)*h ≤ N) :
    stepDifference h (2*m) (transitionSum lam (B+Matrix.diagonal d) N) k =
      stepDifference h (2*m) (transitionSum lam B N) k := by
  rw [even_trace_as_weighted_squares _ _ _ _ _ _ hw,
    even_trace_as_weighted_squares _ _ _ _ _ _ hw]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp [hm]
  · simp [Matrix.diagonal_apply_ne _ hij]

end Trace
end WilsonBridge
