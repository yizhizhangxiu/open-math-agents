import OMAStatements.S_mo_436779
import Mathlib

open OMA.S_mo_436779

theorem OMA.solution : type_of% @OMA.S_mo_436779.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Lojasiewicz-Simon arc-length bound
    intro E u Estar c θ T hc hθ0 hθ1 hT hhyp hcont
    let Φ : ℝ → ℝ := fun t => -(((E (u t) - Estar) ^ (1 - θ)) / (c * (1 - θ)))
    have h1θ : 0 < 1 - θ := by linarith
    have hc1θ : 0 < c * (1 - θ) := mul_pos hc h1θ
    have hΦ : ∀ t ∈ Set.uIcc 0 T,
        HasDerivAt Φ ((-(c * (1 - θ))⁻¹) * ((1 - θ) * (E (u t) - Estar) ^ (-θ) * (-(deriv E (u t)) ^ 2))) t := by
      intro t ht
      obtain ⟨hdu, hdE, hflow, hpos, _⟩ := hhyp t ht
      have hEu : HasDerivAt (fun s => E (u s) - Estar) (-(deriv E (u t)) ^ 2) t := by
        have hcomp : HasDerivAt (fun s => E (u s)) (deriv E (u t) * deriv u t) t :=
          hdE.hasDerivAt.comp t hdu.hasDerivAt
        have hsub := hcomp.sub_const Estar
        have hv : deriv E (u t) * deriv u t = -(deriv E (u t)) ^ 2 := by rw [hflow]; ring
        rwa [hv] at hsub
      have hgap : E (u t) - Estar ≠ 0 := (sub_pos.mpr hpos).ne'
      have hpow : HasDerivAt (fun s => (E (u s) - Estar) ^ (1 - θ))
          ((1 - θ) * (E (u t) - Estar) ^ (-θ) * (-(deriv E (u t)) ^ 2)) t := by
        have := hEu.rpow_const (p := 1 - θ) (Or.inl hgap)
        have hrhs : (-(deriv E (u t)) ^ 2) * (1 - θ) * (E (u t) - Estar) ^ (1 - θ - 1) =
            (1 - θ) * (E (u t) - Estar) ^ (-θ) * (-(deriv E (u t)) ^ 2) := by
          rw [show (1 - θ : ℝ) - 1 = -θ by ring]; ring
        rwa [hrhs] at this
      have hsc := hpow.const_mul (-(c * (1 - θ))⁻¹)
      have hfn : Φ = fun s => (-(c * (1 - θ))⁻¹) * (E (u s) - Estar) ^ (1 - θ) :=
        funext fun s => by dsimp only [Φ]; ring
      rw [hfn]
      exact hsc
    have hder_eq : ∀ t ∈ Set.uIcc 0 T,
        deriv Φ t = (E (u t) - Estar) ^ (-θ) * (deriv E (u t)) ^ 2 / c := fun t ht => by
      rw [(hΦ t ht).deriv]
      field_simp [hc.ne', h1θ.ne']
    have hge : ∀ t ∈ Set.uIcc 0 T, |deriv u t| ≤ deriv Φ t := fun t ht => by
      obtain ⟨_, _, hflow, hpos, hlo⟩ := hhyp t ht
      rw [hder_eq t ht, hflow, abs_neg]
      have hgap_pos : 0 < E (u t) - Estar := sub_pos.mpr hpos
      have hpow_pos : 0 < (E (u t) - Estar) ^ θ := Real.rpow_pos_of_pos hgap_pos θ
      have hinv_eq : (E (u t) - Estar) ^ (-θ) = ((E (u t) - Estar) ^ θ)⁻¹ :=
        Real.rpow_neg hgap_pos.le θ
      rw [hinv_eq, show (deriv E (u t)) ^ 2 = |deriv E (u t)| ^ 2 from (sq_abs _).symm]
      have habs_nn : 0 ≤ |deriv E (u t)| := abs_nonneg _
      have hcp_pos : 0 < c * (E (u t) - Estar) ^ θ := mul_pos hc hpow_pos
      rw [le_div_iff₀ hc]
      have h1 : |deriv E (u t)| * c * (E (u t) - Estar) ^ θ ≤ |deriv E (u t)| ^ 2 := by
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpow_pos.le)
      have hlhs : ((E (u t) - Estar) ^ θ)⁻¹ * (|deriv E (u t)| * c * (E (u t) - Estar) ^ θ) =
          |deriv E (u t)| * c := by field_simp [hpow_pos.ne']
      linarith
    have hΦ_diff : ∀ t ∈ Set.uIcc 0 T, DifferentiableAt ℝ Φ t := fun t ht => (hΦ t ht).differentiableAt
    have hcont_icc : ContinuousOn (fun s => |deriv u s|) (Set.Icc 0 T) := by
      rwa [Set.uIcc_of_le hT] at hcont
    have hΦ_mono : MonotoneOn (fun t => Φ t - ∫ s in (0 : ℝ)..t, |deriv u s|) (Set.Icc 0 T) := by
      have hcont_lhs : ContinuousOn (fun t => Φ t - ∫ s in (0 : ℝ)..t, |deriv u s|) (Set.Icc 0 T) := by
        refine ContinuousOn.sub
          (fun t ht => (hΦ_diff t (Set.uIcc_of_le hT ▸ ht)).continuousAt.continuousWithinAt) ?_
        have hint : IntervalIntegrable (fun s => |deriv u s|) MeasureTheory.volume 0 T :=
          hcont.intervalIntegrable
        exact (intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc).mono
          (by rw [Set.uIcc_of_le hT])
      have hdiff_lhs : ∀ t ∈ interior (Set.Icc 0 T),
          HasDerivAt (fun s => Φ s - ∫ τ in (0 : ℝ)..s, |deriv u τ|) (deriv Φ t - |deriv u t|) t := fun t ht => by
        have ht_icc : t ∈ Set.Icc 0 T := interior_subset ht
        have ht_uicc : t ∈ Set.uIcc 0 T := Set.uIcc_of_le hT ▸ ht_icc
        have ht_ioo : t ∈ Set.Ioo 0 T := by rwa [interior_Icc] at ht
        have hI : HasDerivAt (fun s => ∫ τ in (0 : ℝ)..s, |deriv u τ|) |deriv u t| t := by
          have hint_t : IntervalIntegrable (fun s => |deriv u s|) MeasureTheory.volume 0 t :=
            (hcont.mono (by
              rw [Set.uIcc_of_le ht_ioo.1.le, Set.uIcc_of_le hT]
              exact Set.Icc_subset_Icc_right ht_ioo.2.le)).intervalIntegrable
          have hmeas : StronglyMeasurableAtFilter (fun s => |deriv u s|) (nhds t) MeasureTheory.volume :=
            ⟨Set.Icc 0 T, Icc_mem_nhds ht_ioo.1 ht_ioo.2,
              hcont_icc.aestronglyMeasurable isClosed_Icc.measurableSet⟩
          have hca : ContinuousAt (fun s => |deriv u s|) t :=
            hcont_icc.continuousAt (Icc_mem_nhds ht_ioo.1 ht_ioo.2)
          exact intervalIntegral.integral_hasDerivAt_right hint_t hmeas hca
        exact (hΦ_diff t ht_uicc).hasDerivAt.sub hI
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hcont_lhs
        (fun t ht => (hdiff_lhs t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      rw [(hdiff_lhs t ht).deriv]
      linarith [hge t (Set.uIcc_of_le hT ▸ interior_subset ht)]
    have hstep := hΦ_mono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    simp only [intervalIntegral.integral_same, sub_zero] at hstep
    have hΦT_le : Φ T ≤ 0 := by
      dsimp only [Φ]
      have hposT := (hhyp T (Set.right_mem_uIcc)).2.2.2.1
      have : 0 ≤ (E (u T) - Estar) ^ (1 - θ) / (c * (1 - θ)) :=
        div_nonneg (Real.rpow_nonneg (sub_pos.mpr hposT).le _) hc1θ.le
      linarith
    have hΦ0 : Φ 0 = -((E (u 0) - Estar) ^ (1 - θ) / (c * (1 - θ))) := rfl
    linarith
  · -- (2) Exact Lojasiewicz exponent for E(x) = x^{2k}
    intro k x hk
    dsimp only
    have hder : deriv (fun s : ℝ => s ^ (2 * k)) x = (2 * (k : ℝ)) * x ^ (2 * k - 1) := by
      simp [(hasDerivAt_pow (2 * k) x).deriv]
    rw [hder, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))]
    congr 1
    have hx2k_eq : x ^ (2 * k) = |x| ^ (2 * k) := by
      rw [pow_mul, pow_mul, sq_abs]
    have hxm1 : |x ^ (2 * k - 1)| = |x| ^ (2 * k - 1) := abs_pow x (2 * k - 1)
    rw [hxm1, hx2k_eq, ← Real.rpow_natCast |x| (2 * k), ← Real.rpow_natCast |x| (2 * k - 1),
      ← Real.rpow_mul (abs_nonneg x)]
    congr 1
    have hk_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hk_ne]
  · -- (3) Free-boundary minimal chords in unit disk
    intro h hh0 hh1
    have hsq_pos : 0 < 1 - h ^ 2 := by nlinarith
    have hrt_lt : Real.sqrt (1 - h ^ 2) < 1 := by
      conv_rhs => rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hsq_pos.le (by nlinarith)
    have hrt_pos : 0 ≤ Real.sqrt (1 - h ^ 2) := Real.sqrt_nonneg _
    refine ⟨by linarith, ?_⟩
    have hprod : (1 - Real.sqrt (1 - h ^ 2)) * (1 + Real.sqrt (1 - h ^ 2)) = h ^ 2 := by
      have := Real.sq_sqrt hsq_pos.le
      nlinarith
    nlinarith
  · -- (4) Limit as h -> 0+
    have hcont : Continuous (fun h : ℝ => 2 * Real.sqrt (1 - h ^ 2)) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
    have h := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
