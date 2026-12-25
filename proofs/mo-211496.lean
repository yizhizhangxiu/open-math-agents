import OMAStatements.S_mo_211496
import Mathlib

open OMA.S_mo_211496

theorem OMA.solution : type_of% @OMA.S_mo_211496.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Poincare series of Omega S^n = (1 - t^{n-1})^{-1}
    intro n t hn ht
    have hlt : |t ^ (n - 1)| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg t) ht (by omega)
    constructor
    · have hgeom := hasSum_geometric_of_abs_lt_one hlt
      exact hgeom.congr_fun fun k => by rw [← pow_mul, mul_comm]
    · intro N
      have hgeom := mul_geom_sum (t ^ (n - 1)) (N + 1)
      have hsum : (∑ k ∈ Finset.range (N + 1), (t ^ (n - 1)) ^ k) =
          ∑ k ∈ Finset.range (N + 1), t ^ (k * (n - 1)) :=
        Finset.sum_congr rfl fun k _ => by rw [← pow_mul, mul_comm]
      rw [hsum] at hgeom
      have hpow : (t ^ (n - 1)) ^ (N + 1) = t ^ ((N + 1) * (n - 1)) := by
        rw [← pow_mul, mul_comm]
      rw [hpow] at hgeom
      linarith
  · -- (2) Existence of k with d = k*(n-1) <-> (n-1) | d
    intro n d _
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, mul_comm k (n - 1)⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, mul_comm (n - 1) k⟩
  · -- (3) Contractibility of R^n
    intro n X _ x₀ f hf0
    refine ⟨{
      toFun := fun p => f (p.1.1 • p.2)
      continuous_toFun := f.continuous.comp ((continuous_subtype_val.comp continuous_fst).smul continuous_snd)
    }, fun x => ?_, fun x => ?_⟩
    · change f ((0 : ℝ) • x) = x₀; simp [hf0]
    · change f ((1 : ℝ) • x) = f x; simp
  · -- (4) Based loop groupoid laws up to path homotopy
    intro X _ x₀ γ₁ γ₂ γ₃
    exact ⟨Path.Homotopic.refl_trans γ₁, Path.Homotopic.trans_refl γ₁,
      Path.Homotopic.trans_assoc γ₁ γ₂ γ₃, Path.Homotopic.trans_symm γ₁⟩
  · -- (5) 1 <= n - 1 <-> 2 <= n
    intro n; omega
