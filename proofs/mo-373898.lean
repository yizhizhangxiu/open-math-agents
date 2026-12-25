import OMAStatements.S_mo_373898
import Mathlib

open OMA.S_mo_373898

theorem OMA.solution : type_of% @OMA.S_mo_373898.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Geodesic cone radius rho(r) = r^beta and exact cone angle 2 pi beta
    intro β r hβ hr
    have hint : ∀ ε : ℝ, 0 < ε → ε < r →
        (∫ s in ε..r, β * s ^ (β - 1)) = r ^ β - ε ^ β := fun ε hε0 hεr => by
      have hF : ∀ s ∈ Set.uIcc ε r, HasDerivAt (fun t : ℝ => t ^ β) (β * s ^ (β - 1)) s :=
        fun s hs => by
          rw [Set.uIcc_of_le hεr.le] at hs
          exact Real.hasDerivAt_rpow_const (p := β) (Or.inl (lt_of_lt_of_le hε0 hs.1).ne')
      have hc : ContinuousOn (fun s : ℝ => β * s ^ (β - 1)) (Set.uIcc ε r) := by
        rw [Set.uIcc_of_le hεr.le]
        intro s hs
        have hs0 : 0 < s := lt_of_lt_of_le hε0 hs.1
        exact (continuousAt_const.mul (Real.continuousAt_rpow_const s (β - 1) (Or.inl hs0.ne'))).continuousWithinAt
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable (μ := MeasureTheory.volume))
    have hlim : Filter.Tendsto (fun ε : ℝ => ∫ s in ε..r, β * s ^ (β - 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (r ^ β)) := by
      have hp : Filter.Tendsto (fun ε : ℝ => ε ^ β) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc := Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)
        simpa [Real.zero_rpow hβ.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hsub := hp.const_sub (r ^ β)
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (isOpen_Iio.mem_nhds hr)] with ε hε
      exact (hint ε hε.1 hε.2).symm
    have hang : 2 * Real.pi * r * (β * r ^ (β - 1)) = 2 * Real.pi * β * r ^ β := by
      have hp : r * r ^ (β - 1) = r ^ β := by
        conv_lhs => arg 1; rw [← Real.rpow_one r]
        rw [← Real.rpow_add hr]; congr 1; ring
      calc 2 * Real.pi * r * (β * r ^ (β - 1)) = 2 * Real.pi * β * (r * r ^ (β - 1)) := by ring
        _ = 2 * Real.pi * β * r ^ β := by rw [hp]
    exact ⟨hint, hlim, hang⟩
  · -- (2) Radial Laplacian of phi(r) = r^(2 beta) is 4 beta^2 r^(2 beta - 2) > 0
    intro β r hβ hr
    have hd1_all : ∀ s : ℝ, 0 < s → s * deriv (fun t : ℝ => t ^ (2 * β)) s = 2 * β * s ^ (2 * β) :=
      fun s hs => by
        rw [(Real.hasDerivAt_rpow_const (p := 2 * β) (Or.inl hs.ne')).deriv]
        have hp : s * s ^ (2 * β - 1) = s ^ (2 * β) := by
          conv_lhs => arg 1; rw [← Real.rpow_one s]
          rw [← Real.rpow_add hs]; congr 1; ring
        calc s * (2 * β * s ^ (2 * β - 1)) = 2 * β * (s * s ^ (2 * β - 1)) := by ring
          _ = 2 * β * s ^ (2 * β) := by rw [hp]
    have hfd1 : (fun s : ℝ => s * deriv (fun t : ℝ => t ^ (2 * β)) s) =ᶠ[nhds r]
        fun s : ℝ => 2 * β * s ^ (2 * β) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
      exact hd1_all s hs
    have heq : r⁻¹ * deriv (fun s : ℝ => s * deriv (fun t : ℝ => t ^ (2 * β)) s) r =
        4 * β ^ 2 * r ^ (2 * β - 2) := by
      rw [hfd1.deriv_eq]
      have hd2 := (Real.hasDerivAt_rpow_const (p := 2 * β) (Or.inl hr.ne')).const_mul (2 * β)
      rw [hd2.deriv]
      have hp : r⁻¹ * r ^ (2 * β - 1) = r ^ (2 * β - 2) := by
        rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]; congr 1; ring
      calc r⁻¹ * (2 * β * (2 * β * r ^ (2 * β - 1))) = 4 * β ^ 2 * (r⁻¹ * r ^ (2 * β - 1)) := by ring
        _ = 4 * β ^ 2 * r ^ (2 * β - 2) := by rw [hp]
    exact ⟨heq, by positivity [Real.rpow_pos_of_pos hr (2 * β - 2)]⟩
  · -- (3) Local L^1 integrability of cone volume measure -> beta / 2
    intro β hβ
    have hint : ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∫ r in ε..(1 : ℝ), β ^ 2 * r ^ (2 * β - 2) * r) = β / 2 * (1 - ε ^ (2 * β)) :=
      fun ε hε0 hε1 => by
        let F : ℝ → ℝ := fun r => β / 2 * r ^ (2 * β)
        have hF : ∀ r ∈ Set.uIcc ε (1 : ℝ), HasDerivAt F (β ^ 2 * r ^ (2 * β - 2) * r) r :=
          fun r hr => by
            rw [Set.uIcc_of_le hε1.le] at hr
            have hr0 : 0 < r := lt_of_lt_of_le hε0 hr.1
            have hd := (Real.hasDerivAt_rpow_const (p := 2 * β) (Or.inl hr0.ne')).const_mul (β / 2)
            have hp : r ^ (2 * β - 2) * r = r ^ (2 * β - 1) := by
              conv_lhs => arg 2; rw [← Real.rpow_one r]
              rw [← Real.rpow_add hr0]; congr 1; ring
            have hv : β / 2 * (2 * β * r ^ (2 * β - 1)) = β ^ 2 * r ^ (2 * β - 2) * r := by
              calc β / 2 * (2 * β * r ^ (2 * β - 1)) = β ^ 2 * r ^ (2 * β - 1) := by ring
                _ = β ^ 2 * (r ^ (2 * β - 2) * r) := by rw [← hp]
                _ = β ^ 2 * r ^ (2 * β - 2) * r := by ring
            rwa [hv] at hd
        have hc : ContinuousOn (fun r : ℝ => β ^ 2 * r ^ (2 * β - 2) * r) (Set.uIcc ε (1 : ℝ)) := by
          rw [Set.uIcc_of_le hε1.le]
          intro r hr
          have hr0 : 0 < r := lt_of_lt_of_le hε0 hr.1
          exact ((continuousAt_const.mul (Real.continuousAt_rpow_const r (2 * β - 2) (Or.inl hr0.ne'))).mul
            continuousAt_id).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable (μ := MeasureTheory.volume))]
        dsimp only [F]; simp [Real.one_rpow]; ring
    refine ⟨hint, ?_⟩
    have hp : Filter.Tendsto (fun ε : ℝ => ε ^ (2 * β)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc := Real.continuousAt_rpow_const 0 (2 * β) (Or.inr (by linarith))
      simpa [Real.zero_rpow (by linarith : 2 * β ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hsub := (hp.const_sub 1).const_mul (β / 2)
    rw [sub_zero, mul_one] at hsub
    refine hsub.congr' ?_
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (isOpen_Iio.mem_nhds one_pos)] with ε hε
    exact (hint ε hε.1 hε.2).symm
  · -- (4) Local L^1 integrability of r log r -> -1/4
    have hint : ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∫ r in ε..(1 : ℝ), r * Real.log r) = -(1 / 4 : ℝ) - (ε ^ 2 / 2 * Real.log ε - ε ^ 2 / 4) :=
      fun ε hε0 hε1 => by
        let F : ℝ → ℝ := fun r => r ^ 2 / 2 * Real.log r - r ^ 2 / 4
        have hF : ∀ r ∈ Set.uIcc ε (1 : ℝ), HasDerivAt F (r * Real.log r) r := fun r hr => by
          rw [Set.uIcc_of_le hε1.le] at hr
          have hr0 : 0 < r := lt_of_lt_of_le hε0 hr.1
          have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) r r := by
            have h := (hasDerivAt_pow 2 r).div_const 2
            have hv : (2 : ℕ) * r ^ (2 - 1) / 2 = r := by norm_num
            rwa [hv] at h
          have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 4) (r / 2) r := by
            have h := (hasDerivAt_pow 2 r).div_const 4
            have hv : (2 : ℕ) * r ^ (2 - 1) / 4 = r / 2 := by norm_num; ring
            rwa [hv] at h
          have htot := (h1.fun_mul (Real.hasDerivAt_log hr0.ne')).fun_sub h2
          have hv : r * Real.log r + r ^ 2 / 2 * r⁻¹ - r / 2 = r * Real.log r := by
            field_simp [hr0.ne']; ring
          rwa [hv] at htot
        have hc : ContinuousOn (fun r : ℝ => r * Real.log r) (Set.uIcc ε (1 : ℝ)) :=
          Real.continuous_mul_log.continuousOn
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable (μ := MeasureTheory.volume))]
        dsimp only [F]; norm_num [Real.log_one]
    refine ⟨hint, ?_⟩
    have hml : Filter.Tendsto (fun ε : ℝ => ε * Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hid : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : Filter.Tendsto (fun ε : ℝ => ε ^ 2 / 2 * Real.log ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hm := (hid.mul hml).div_const 2
      have h0 : (0 : ℝ) * 0 / 2 = 0 := by norm_num
      rw [h0] at hm
      exact hm.congr fun ε => by ring
    have h2 : Filter.Tendsto (fun ε : ℝ => ε ^ 2 / 4)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (hid.pow 2).div_const 4
    have htot := (h1.sub h2).const_sub (-(1 / 4 : ℝ))
    simp only [sub_zero] at htot
    refine htot.congr' ?_
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (isOpen_Iio.mem_nhds one_pos)] with ε hε
    exact (hint ε hε.1 hε.2).symm
