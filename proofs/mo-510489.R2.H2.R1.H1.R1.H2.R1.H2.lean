import OMAReductions.R_mo_510489_R2_H2_R1_H1_R1_H2_R1

namespace BoundaryDisk23
open Set Metric OMA.S_mo_510489
theorem isPath_map {f : Plane → Plane} (hf : Continuous f)
    {U : Set Plane} {x y : Plane} {γ : Curve} (h : IsPath U x y γ) :
    IsPath (f '' U) (f x) (f y) (f ∘ γ) :=
  ⟨hf.comp_continuousOn h.1, fun _ ht => ⟨γ _, h.2.1 ht, rfl⟩,
    congrArg f h.2.2.1, congrArg f h.2.2.2⟩

theorem simplyConnected_image (e : Plane ≃ₜ Plane) {U : Set Plane}
    (hU : OMA.S_mo_510489.IsSimplyConnected U) : OMA.S_mo_510489.IsSimplyConnected (e '' U) := by
  refine ⟨hU.1.image e, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨γ, hγ⟩ := hU.2.1 x hx y hy
    exact ⟨e ∘ γ, isPath_map e.continuous hγ⟩
  · rintro _ ⟨x, hx, rfl⟩ γ hγ
    have hback : IsPath U x x (e.symm ∘ γ) := by
      simpa [Set.image_image, Function.comp_def] using isPath_map e.symm.continuous hγ
    obtain ⟨H, hH, hHU, hh, hv⟩ := hU.2.2 x hx (e.symm ∘ γ) hback
    refine ⟨e ∘ H, e.continuous.comp_continuousOn hH,
      fun _ ht => ⟨H _, hHU ht, rfl⟩, ?_, ?_⟩
    · intro s hs
      obtain ⟨h0, h1⟩ := hh s hs
      exact ⟨by simp [h0], congrArg e h1⟩
    · intro t ht
      obtain ⟨h0, h1⟩ := hv t ht
      exact ⟨congrArg e h0, congrArg e h1⟩

theorem registered_simplyConnected_of_convex {V : Set Plane} (hc : Convex ℝ V)
    (hne : V.Nonempty) : OMA.S_mo_510489.IsSimplyConnected V := by
  refine ⟨hne, ?_, ?_⟩
  · intro x hx y hy
    refine ⟨AffineMap.lineMap x y, ?_, ?_, AffineMap.lineMap_apply_zero _ _,
      AffineMap.lineMap_apply_one _ _⟩
    · apply Continuous.continuousOn
      change Continuous fun t : ℝ => AffineMap.lineMap x y t
      simp only [AffineMap.lineMap_apply_module]
      fun_prop
    · exact fun _ ht => hc.segment_subset hx hy (lineMap_mem_segment ℝ x y ht)
  · intro x hx γ hγ
    let H (p : ℝ × ℝ) := AffineMap.lineMap (γ p.2) x p.1
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    · have hγ' : ContinuousOn (fun p : ℝ × ℝ => γ p.2) (interval ×ˢ interval) :=
        hγ.1.comp continuous_snd.continuousOn (fun _ ht => ht.2)
      unfold H
      simp only [AffineMap.lineMap_apply_module]
      exact (((continuous_const.sub continuous_fst).continuousOn.smul hγ').add
        (continuous_fst.smul continuous_const).continuousOn)
    · exact fun _ ht => hc.segment_subset (hγ.2.1 ht.2) hx (lineMap_mem_segment ℝ _ _ ht.1)
    · exact fun _ _ => ⟨AffineMap.lineMap_apply_zero _ _, AffineMap.lineMap_apply_one _ _⟩
    · intro t _
      change AffineMap.lineMap (γ 0) x t = x ∧ AffineMap.lineMap (γ 1) x t = x
      simp [hγ.2.2.1, hγ.2.2.2]

private theorem eq_ball_of_frontier_sphere {V : Set Plane} (ho : IsOpen V)
    (hb : Bornology.IsBounded V) (hne : V.Nonempty) (hF : frontier V = sphere (0 : Plane) 1) :
    V = ball (0 : Plane) 1 := by
  have hside {S : Set Plane} (hs : IsPreconnected S) (hds : Disjoint S (sphere (0 : Plane) 1))
      (hmeet : (S ∩ V).Nonempty) : S ⊆ V := by
    apply hs.subset_of_closure_inter_subset ho hmeet
    intro y hy
    by_contra hout
    exact disjoint_left.mp hds hy.2 (hF ▸ (ho.frontier_eq.symm ▸ ⟨hy.1, hout⟩))
  have hin : V ⊆ ball (0 : Plane) 1 := by
    intro x hx
    rw [mem_ball_zero_iff]
    by_contra! hle
    have hlt : 1 < ‖x‖ := lt_of_le_of_ne hle (fun heq =>
      disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho)
        (hF.symm ▸ mem_sphere_zero_iff_norm.mpr heq.symm) hx)
    let S := (fun t : ℝ => t • x) '' Ici (1 : ℝ)
    have hs : IsPreconnected S := isPreconnected_Ici.image _ (continuous_id.smul continuous_const).continuousOn
    have hdis : Disjoint S (sphere (0 : Plane) 1) := by
      apply disjoint_left.mpr
      rintro _ ⟨t, ht, rfl⟩ hrs
      have htn : 0 ≤ t := zero_le_one.trans ht
      have heq := mem_sphere_zero_iff_norm.mp hrs
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htn] at heq
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (norm_nonneg x)]
    have hmeet : (S ∩ V).Nonempty := ⟨x, ⟨1, self_mem_Ici, one_smul ℝ x⟩, hx⟩
    have hSV := hside hs hdis hmeet
    obtain ⟨R, hR⟩ := hb.exists_norm_le
    let t := max 1 (R + 1)
    have ht : 1 ≤ t := le_max_left _ _
    have hlt' : R + 1 ≤ t := le_max_right _ _
    have hlarge := hR (t • x) (hSV ⟨t, ht, rfl⟩)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ht)] at hlarge
    nlinarith [mul_nonneg (zero_le_one.trans ht) (sub_nonneg.mpr hle)]
  apply subset_antisymm hin
  apply hside (convex_ball _ _).isPreconnected
  · exact disjoint_left.mpr (fun _ hx hy =>
      (mem_ball_zero_iff.mp hx).ne (mem_sphere_zero_iff_norm.mp hy))
  · exact hne.mono (fun _ hx => ⟨hin hx, hx⟩)

/-- A plane homeomorphism carrying the unit sphere onto the boundary of a
bounded open domain carries the disk onto that domain. -/
theorem image_ball_of_sphere_extension {V : Set Plane} (ho : IsOpen V)
    (hc : IsCompact (closure V)) (hne : V.Nonempty)
    (F : Plane ≃ₜ Plane) (hF : F '' sphere (0 : Plane) 1 = frontier V) :
    F '' ball (0 : Plane) 1 = V := by
  let W := F.symm '' V
  have hw : IsOpen W := F.symm.isOpenMap V ho
  have hWc : IsCompact (closure W) := by
    rw [← F.symm.image_closure]
    exact hc.image F.symm.continuous
  have hWne : W.Nonempty := hne.image _
  have hf : frontier W = sphere (0 : Plane) 1 := by
    rw [← F.symm.image_frontier, ← hF, ← image_comp]
    simp
  have hWB := eq_ball_of_frontier_sphere hw (hWc.isBounded.subset subset_closure) hWne hf
  rw [← hWB, ← image_comp]
  simp

theorem registered_simplyConnected_of_sphere_extension {V : Set Plane} (ho : IsOpen V)
    (hc : IsCompact (closure V)) (hne : V.Nonempty)
    (F : Plane ≃ₜ Plane) (hF : F '' sphere (0 : Plane) 1 = frontier V) :
    OMA.S_mo_510489.IsSimplyConnected V := by
  rw [← image_ball_of_sphere_extension ho hc hne F hF]
  exact simplyConnected_image F (registered_simplyConnected_of_convex (convex_ball _ _)
    ⟨0, mem_ball_self zero_lt_one⟩)


end BoundaryDisk23

theorem OMA.solution : OMA.R_mo_510489_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro V ho hc hn F hf
  exact BoundaryDisk23.registered_simplyConnected_of_sphere_extension ho hc hn F hf
