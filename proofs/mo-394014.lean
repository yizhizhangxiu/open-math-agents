import OMAStatements.S_mo_394014
import Mathlib

open OMA.S_mo_394014

theorem OMA.solution : type_of% @OMA.S_mo_394014.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Group closure of exact symplectomorphisms
    intro M F _ act d lam hid hcomp hd
    refine ⟨by rw [hid, AddMonoidHom.id_apply, sub_self, map_zero], ?_, ?_⟩
    · intro φ ψ f g hφ hψ
      have h1 : act (ψ ∘ φ) lam = act φ (act ψ lam) := by rw [hcomp]; rfl
      have h2 : act φ (d g) = d (act φ g) := congr_arg (fun h : F →+ F => h g) (hd φ)
      rw [h1, map_add, ← h2, ← hφ, ← hψ, map_sub]
      abel
    · intro φ φinv f _ hrinv hφ
      have h1 : act φinv (act φ lam) = lam := by
        have := congr_arg (fun h : F →+ F => h lam) (hcomp φinv φ)
        rw [hrinv, hid] at this
        exact this.symm
      have h2 : act φinv (d f) = d (act φinv f) := congr_arg (fun h : F →+ F => h f) (hd φinv)
      have h3 : act φinv (act φ lam - lam) = d (act φinv f) := by rw [hφ, h2]
      rw [map_sub, h1] at h3
      rw [map_neg, ← h3]
      abel
  · -- (2) Zero signed area and >= 2 zeros of f' on [0, 2 pi)
    intro f hdiff hcont hper
    have hftc : (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv f θ) = f (2 * Real.pi) - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hdiff x).hasDerivAt)
        (hcont.intervalIntegrable 0 (2 * Real.pi))
    have harea : (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv f θ) = 0 := by
      rw [hftc, show f (2 * Real.pi) = f (0 + 2 * Real.pi) by ring_nf, hper 0, sub_self]
    refine ⟨harea, ?_⟩
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    by_cases hconst : ∀ θ : ℝ, f θ = f 0
    · have hd0 : ∀ θ : ℝ, deriv f θ = 0 := fun θ => by
        have hf : f = fun _ => f 0 := funext hconst
        rw [hf, deriv_const]
      exact ⟨0, Real.pi, ⟨le_rfl, hpi⟩, ⟨Real.pi_pos.le, by linarith⟩,
        Real.pi_pos.ne, hd0 0, hd0 Real.pi⟩
    · push Not at hconst
      obtain ⟨θ₀, hθ₀⟩ := hconst
      have hcf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hdiff x).continuousAt
      have hshift : ∀ y : ℝ, ∃ y' ∈ Set.Icc (0 : ℝ) (2 * Real.pi), f y' = f y := fun y => by
        let k : ℤ := ⌊y / (2 * Real.pi)⌋
        refine ⟨y - (k : ℝ) * (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
        · have hk := Int.floor_le (y / (2 * Real.pi))
          have := (le_div_iff₀ hpi).mp hk
          linarith
        · have hk := Int.lt_floor_add_one (y / (2 * Real.pi))
          have := (div_lt_iff₀ hpi).mp hk
          linarith
        · have := hper.int_mul (-k) y
          have heq : y + ((-k : ℤ) : ℝ) * (2 * Real.pi) = y - (k : ℝ) * (2 * Real.pi) := by
            push_cast; ring
          rwa [heq] at this
      obtain ⟨xm, _, hxm_min⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr hpi.le) hcf.continuousOn
      obtain ⟨xM, _, hxM_max⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr hpi.le) hcf.continuousOn
      have hmin_all : ∀ y : ℝ, f xm ≤ f y := fun y => by
        obtain ⟨y', hy', hfy⟩ := hshift y
        rw [← hfy]; exact hxm_min hy'
      have hmax_all : ∀ y : ℝ, f y ≤ f xM := fun y => by
        obtain ⟨y', hy', hfy⟩ := hshift y
        rw [← hfy]; exact hxM_max hy'
      let r1 : ℝ := xm - (⌊xm / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
      let r2 : ℝ := xM - (⌊xM / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
      have hr1_mem : r1 ∈ Set.Ico 0 (2 * Real.pi) := by
        constructor
        · have := (le_div_iff₀ hpi).mp (Int.floor_le (xm / (2 * Real.pi))); dsimp only [r1]; linarith
        · have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (xm / (2 * Real.pi))); dsimp only [r1]; linarith
      have hr2_mem : r2 ∈ Set.Ico 0 (2 * Real.pi) := by
        constructor
        · have := (le_div_iff₀ hpi).mp (Int.floor_le (xM / (2 * Real.pi))); dsimp only [r2]; linarith
        · have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (xM / (2 * Real.pi))); dsimp only [r2]; linarith
      have hfr1 : f r1 = f xm := by
        have := hper.int_mul (-⌊xm / (2 * Real.pi)⌋) xm
        have heq : xm + ((-⌊xm / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) = r1 := by
          dsimp only [r1]; push_cast; ring
        rwa [heq] at this
      have hfr2 : f r2 = f xM := by
        have := hper.int_mul (-⌊xM / (2 * Real.pi)⌋) xM
        have heq : xM + ((-⌊xM / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) = r2 := by
          dsimp only [r2]; push_cast; ring
        rwa [heq] at this
      have hdm : deriv f r1 = 0 :=
        IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => by rw [hfr1]; exact hmin_all y)
      have hdM : deriv f r2 = 0 :=
        IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y => by rw [hfr2]; exact hmax_all y)
      have hne : r1 ≠ r2 := fun heq => by
        have hfm : f xm = f xM := by rw [← hfr1, heq, hfr2]
        have h0_eq : f 0 = f xm := le_antisymm (by rw [hfm]; exact hmax_all 0) (hmin_all 0)
        have hθ_eq : f θ₀ = f xm := le_antisymm (by rw [hfm]; exact hmax_all θ₀) (hmin_all θ₀)
        exact hθ₀ (hθ_eq.trans h0_eq.symm)
      exact ⟨r1, r2, hr1_mem, hr2_mem, hne, hdm, hdM⟩
  · -- (3) Stokes circulation on rectangle
    intro a b c d hab hcd
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    nlinarith
  · -- (4) Dehn twist det = 1, fixed circles mod 2 pi, count = k - 1
    intro k hk
    refine ⟨by rw [Matrix.det_fin_two]; simp, ?_, ?_⟩
    · intro r
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      constructor
      · rintro ⟨m, hm⟩; exact ⟨m, by rw [mul_assoc, hm]⟩
      · rintro ⟨m, hm⟩
        refine ⟨m, ?_⟩
        rw [show 2 * Real.pi * (k : ℝ) * r = 2 * Real.pi * ((k : ℝ) * r) by ring] at hm
        exact mul_left_cancel₀ hpi hm
    · have heq : Finset.filter (fun j : ℕ => 0 < j ∧ j < k) (Finset.range k) = Finset.Ico 1 k := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [heq, Nat.card_Ico]
