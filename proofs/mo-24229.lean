import OMAStatements.S_mo_24229
import Mathlib

open OMA.S_mo_24229

theorem OMA.solution : type_of% @OMA.S_mo_24229.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Energy-length Cauchy-Schwarz: (int_0^1 |v|)^2 <= int_0^1 |v|^2
    intro n v hv
    have hdot_cont : ContinuousOn (fun t => v t ⬝ᵥ v t) (Set.Icc 0 1) := by
      unfold dotProduct
      exact continuousOn_finsetSum _ fun i _ =>
        ((continuous_apply i).comp_continuousOn hv).mul ((continuous_apply i).comp_continuousOn hv)
    have hsq_cont : ContinuousOn (fun t => Real.sqrt (v t ⬝ᵥ v t)) (Set.Icc 0 1) :=
      hdot_cont.sqrt
    have hi_sq : IntervalIntegrable (fun t => Real.sqrt (v t ⬝ᵥ v t)) MeasureTheory.volume 0 1 :=
      hsq_cont.intervalIntegrable_of_Icc zero_le_one
    have hi_dot : IntervalIntegrable (fun t => v t ⬝ᵥ v t) MeasureTheory.volume 0 1 :=
      hdot_cont.intervalIntegrable_of_Icc zero_le_one
    set L : ℝ := ∫ t in (0 : ℝ)..1, Real.sqrt (v t ⬝ᵥ v t)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (Real.sqrt (v t ⬝ᵥ v t) - L) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
    have hexp : (fun t => (Real.sqrt (v t ⬝ᵥ v t) - L) ^ 2) =
        fun t => v t ⬝ᵥ v t - (2 * L) * Real.sqrt (v t ⬝ᵥ v t) + L ^ 2 := by
      ext t
      have hdt : 0 ≤ v t ⬝ᵥ v t := Finset.sum_nonneg fun i _ => mul_self_nonneg (v t i)
      rw [sub_sq, Real.sq_sqrt hdt]; ring
    rw [hexp] at hnn
    rw [intervalIntegral.integral_add (hi_dot.sub (hi_sq.const_mul (2 * L)))
          (intervalIntegrable_const (μ := MeasureTheory.volume)),
        intervalIntegral.integral_sub hi_dot (hi_sq.const_mul (2 * L)),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const] at hnn
    simp only [sub_zero, smul_eq_mul, one_mul] at hnn
    nlinarith
  · -- (2) Exact first variation formula
    intro n g w hg hw
    have hgg : ContinuousOn (fun t => g t ⬝ᵥ g t) (Set.Icc 0 1) := by
      unfold dotProduct
      exact continuousOn_finsetSum _ fun i _ =>
        ((continuous_apply i).comp_continuousOn hg).mul ((continuous_apply i).comp_continuousOn hg)
    have hgw : ContinuousOn (fun t => g t ⬝ᵥ w t) (Set.Icc 0 1) := by
      unfold dotProduct
      exact continuousOn_finsetSum _ fun i _ =>
        ((continuous_apply i).comp_continuousOn hg).mul ((continuous_apply i).comp_continuousOn hw)
    have hww : ContinuousOn (fun t => w t ⬝ᵥ w t) (Set.Icc 0 1) := by
      unfold dotProduct
      exact continuousOn_finsetSum _ fun i _ =>
        ((continuous_apply i).comp_continuousOn hw).mul ((continuous_apply i).comp_continuousOn hw)
    have hfn : (fun s : ℝ => ∫ t in (0 : ℝ)..1, (g t + s • w t) ⬝ᵥ (g t + s • w t)) =
        fun s : ℝ => (∫ t in (0 : ℝ)..1, g t ⬝ᵥ g t) +
          (2 * ∫ t in (0 : ℝ)..1, g t ⬝ᵥ w t) * s +
          (∫ t in (0 : ℝ)..1, w t ⬝ᵥ w t) * s ^ 2 := by
      ext s
      have heq : (fun t => (g t + s • w t) ⬝ᵥ (g t + s • w t)) =
          fun t => g t ⬝ᵥ g t + (2 * s) * (g t ⬝ᵥ w t) + s ^ 2 * (w t ⬝ᵥ w t) := by
        ext t
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, dotProduct_comm (w t) (g t)]
        ring
      rw [heq]
      have hig := hgg.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
      have hiw := hww.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
      have higw := hgw.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
      rw [intervalIntegral.integral_add (hig.add (higw.const_mul (2 * s))) (hiw.const_mul (s ^ 2)),
          intervalIntegral.integral_add hig (higw.const_mul (2 * s)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [hfn]
    have hd1 := hasDerivAt_const (0 : ℝ) (∫ t in (0 : ℝ)..1, g t ⬝ᵥ g t)
    have hd2 := (hasDerivAt_id (0 : ℝ)).const_mul (2 * ∫ t in (0 : ℝ)..1, g t ⬝ᵥ w t)
    have hd3 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (∫ t in (0 : ℝ)..1, w t ⬝ᵥ w t)
    simpa using (hd1.fun_add hd2).fun_add hd3
  · -- (3) Integration by parts for closed C^2 loops
    intro n γ' γ'' V V' hper hderiv hγ' hγ'' hV hV'
    have hsum : (∫ t in (0 : ℝ)..1, γ' t ⬝ᵥ V' t) + (∫ t in (0 : ℝ)..1, γ'' t ⬝ᵥ V t) = 0 := by
      have hi1 : IntervalIntegrable (fun t => γ' t ⬝ᵥ V' t) MeasureTheory.volume 0 1 := by
        refine (continuousOn_finsetSum _ fun i _ =>
          ((continuous_apply i).comp_continuousOn hγ').mul
          ((continuous_apply i).comp_continuousOn hV')).intervalIntegrable_of_Icc zero_le_one
      have hi2 : IntervalIntegrable (fun t => γ'' t ⬝ᵥ V t) MeasureTheory.volume 0 1 := by
        refine (continuousOn_finsetSum _ fun i _ =>
          ((continuous_apply i).comp_continuousOn hγ'').mul
          ((continuous_apply i).comp_continuousOn hV)).intervalIntegrable_of_Icc zero_le_one
      rw [← intervalIntegral.integral_add hi1 hi2]
      have hftc : ∫ t in (0 : ℝ)..1, (γ' t ⬝ᵥ V' t + γ'' t ⬝ᵥ V t) =
          γ' 1 ⬝ᵥ V 1 - γ' 0 ⬝ᵥ V 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => γ' s ⬝ᵥ V s) ?_ (hi1.add hi2)
        intro t ht
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
        have hsum_d : HasDerivAt (fun s => ∑ i : Fin n, γ' s i * V s i)
            (∑ i : Fin n, (γ'' t i * V t i + γ' t i * V' t i)) t :=
          HasDerivAt.fun_sum fun i _ => (hderiv i t ht).1.mul (hderiv i t ht).2
        have hval : (∑ i : Fin n, (γ'' t i * V t i + γ' t i * V' t i)) =
            γ' t ⬝ᵥ V' t + γ'' t ⬝ᵥ V t := by
          unfold dotProduct; rw [Finset.sum_add_distrib, add_comm]
        rwa [hval] at hsum_d
      rw [hftc]
      have hp1 : γ' 0 = γ' 1 := funext fun i => (hper i).1
      have hp2 : V 0 = V 1 := funext fun i => (hper i).2
      rw [hp1, hp2, sub_self]
    linarith
  · -- (4) Pointwise energy monotonicity
    intro n C v w hv hw hbd
    have hiv : IntervalIntegrable (fun t => v t ⬝ᵥ v t) MeasureTheory.volume 0 1 := by
      refine (continuousOn_finsetSum _ fun i _ =>
        ((continuous_apply i).comp_continuousOn hv).mul
        ((continuous_apply i).comp_continuousOn hv)).intervalIntegrable_of_Icc zero_le_one
    have hiw : IntervalIntegrable (fun t => w t ⬝ᵥ w t) MeasureTheory.volume 0 1 := by
      refine (continuousOn_finsetSum _ fun i _ =>
        ((continuous_apply i).comp_continuousOn hw).mul
        ((continuous_apply i).comp_continuousOn hw)).intervalIntegrable_of_Icc zero_le_one
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one hiw (hiv.const_mul (C ^ 2)) hbd
  · -- (5) Functoriality of bounded differentiability constants
    intro X Y Z EX EY EZ F G CF CG hCG _ _ hF hG x
    calc EZ (G (F x)) ≤ CG * EY (F x) := hG (F x)
      _ ≤ CG * (CF * EX x) := mul_le_mul_of_nonneg_left (hF x) hCG
      _ = (CG * CF) * EX x := by ring
