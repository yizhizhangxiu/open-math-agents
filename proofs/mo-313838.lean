import OMAStatements.S_mo_313838

open OMA.S_mo_313838 Set Filter Topology

private noncomputable def tooth (n : ℕ) : ℝ := 1 / (n + 1 : ℕ)

private theorem tooth_pos (n : ℕ) : 0 < tooth n := by
  unfold tooth
  positivity

private theorem tooth_le (n : ℕ) : tooth n ≤ 1 := by
  unfold tooth
  exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity)

private theorem tooth_lim : Tendsto tooth atTop (𝓝 0) := by
  unfold tooth
  simpa [tooth, Nat.cast_add, Nat.cast_one, one_div, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))

private theorem comb_eq :
    comb = Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ∪
      insert 0 (range tooth) ×ˢ Icc (0 : ℝ) 1 := by
  ext p
  simp only [comb, mem_union, mem_setOf_eq, mem_iUnion, mem_prod, mem_singleton_iff,
    mem_insert_iff, mem_range, tooth]
  aesop

private theorem comb_compact : IsCompact comb := by
  rw [comb_eq]
  exact (isCompact_Icc.prod isCompact_singleton).union
    ((tooth_lim.isCompact_insert_range).prod isCompact_Icc)

private theorem comb_path : IsPathConnected comb := by
  rw [comb_eq]
  let B := Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)
  let T (x : ℝ) := ({x} : Set ℝ) ×ˢ Icc (0 : ℝ) 1
  have hB : IsPathConnected B :=
    ((convex_Icc _ _).prod (convex_singleton _)).isPathConnected ⟨(0, 0), by
      simp [B]⟩
  have hx (x : ↑(insert 0 (range tooth) : Set ℝ)) : (x : ℝ) ∈ Icc (0 : ℝ) 1 := by
    rcases mem_insert_iff.mp x.property with h | ⟨n, h⟩
    · simp [h]
    · rw [← h]
      exact ⟨(tooth_pos n).le, tooth_le n⟩
  have hT (x : ↑(insert 0 (range tooth) : Set ℝ)) : IsPathConnected (B ∪ T x) := by
    apply hB.union
    · exact ((convex_singleton _).prod (convex_Icc _ _)).isPathConnected ⟨(x, 0), by
        simp [T]⟩
    · exact ⟨(x, 0), ⟨⟨hx x, rfl⟩, by simp [T]⟩⟩
  have hzero (x : ↑(insert 0 (range tooth) : Set ℝ)) : (0, 0) ∈ B ∪ T x := by
    left
    simp [B]
  have heq : B ∪ insert 0 (range tooth) ×ˢ Icc (0 : ℝ) 1 =
      ⋃ x : ↑(insert 0 (range tooth) : Set ℝ), B ∪ T x := by
    ext p
    simp only [mem_union, mem_prod, mem_iUnion, T, mem_singleton_iff]
    constructor
    · rintro (h | ⟨h₁, h₂⟩)
      · exact ⟨⟨0, mem_insert _ _⟩, Or.inl h⟩
      · exact ⟨⟨p.1, h₁⟩, Or.inr ⟨rfl, h₂⟩⟩
    · rintro ⟨x, h | ⟨h₁, h₂⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨h₁.symm ▸ x.property, h₂⟩
  rw [heq]
  refine ⟨(0, 0), mem_iUnion.mpr ⟨⟨0, mem_insert _ _⟩, hzero _⟩, ?_⟩
  intro y hy
  obtain ⟨x, hy⟩ := mem_iUnion.mp hy
  exact ((hT x).joinedIn _ (hzero x) _ hy).mono (subset_iUnion (fun z : ↑(insert 0 (range tooth) : Set ℝ) => B ∪ T z) x)

private noncomputable def tip (n : ℕ) : comb :=
  ⟨(tooth n, 1), by
    rw [comb_eq]
    exact Or.inr ⟨mem_insert_of_mem _ (mem_range_self n), by norm_num⟩⟩

private theorem tips_lim : Tendsto tip atTop (𝓝 basePt) := by
  apply tendsto_subtype_rng.mpr
  exact tooth_lim.prodMk_nhds tendsto_const_nhds

private theorem gap (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < tooth n ∧ r ∉ insert 0 (range tooth) := by
  let r : ℝ := 1 / ((n : ℝ) + 3 / 2)
  have hn : (0 : ℝ) ≤ n := by positivity
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, ?_, ?_⟩
  · unfold tooth
    rw [Nat.cast_add, Nat.cast_one]
    dsimp [r]
    exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
  · rintro (h | ⟨k, hk⟩)
    · linarith
    · unfold tooth at hk
      rw [Nat.cast_add, Nat.cast_one] at hk
      dsimp [r] at hk
      have hden : (k : ℝ) + 1 = n + 3 / 2 := by
        simpa only [one_div] using inv_injective (by simpa only [one_div] using hk)
      by_cases h : k ≤ n
      · have h' : (k : ℝ) ≤ n := by exact_mod_cast h
        linarith
      · have h' : (n : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge h)
        linarith

private theorem comb_bad :
    ¬ ∀ U ∈ nhds basePt, ∃ V ∈ nhds basePt, V ⊆ U ∧ IsConnected V := by
  intro h
  let U : Set comb := {p | (1 : ℝ) / 2 < p.val.2}
  have hU : U ∈ nhds basePt :=
    (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)).mem_nhds
      (by norm_num [U, basePt])
  obtain ⟨V, hV, hVU, hc⟩ := h U hU
  have he : ∀ᶠ n in atTop, tip n ∈ V := tips_lim hV
  obtain ⟨n, hn⟩ := he.exists
  let f : comb → ℝ := fun p => p.val.1
  have hf : Continuous f := continuous_fst.comp continuous_subtype_val
  have hi := (hc.isPreconnected.image f hf.continuousOn).ordConnected
  obtain ⟨r, hr, hrn, hrnot⟩ := gap n
  have hrV : r ∈ f '' V :=
    hi.out ⟨basePt, mem_of_mem_nhds hV, rfl⟩ ⟨tip n, hn, rfl⟩ ⟨hr.le, hrn.le⟩
  obtain ⟨p, hp, hp'⟩ := hrV
  have hu : (1 : ℝ) / 2 < p.val.2 := hVU hp
  let q : ℝ × ℝ := p.val
  have hm : q ∈ comb := p.property
  rw [comb_eq] at hm
  rcases hm with hm | hm
  · have hz : p.val.2 = 0 := hm.2
    linarith
  · change q.1 = r at hp'
    exact hrnot (hp' ▸ hm.1)

theorem OMA.solution : type_of% @OMA.S_mo_313838.main := by
  refine ⟨comb_compact, comb_path, comb_bad, ⟨fun e => comb_bad ?_⟩⟩
  letI : LocallyPathConnectedSpace (Icc (0 : ℝ) 1) := (convex_Icc _ _).locallyPathConnectedSpace
  letI : LocallyConnectedSpace comb := e.locallyConnectedSpace
  intro U hU
  obtain ⟨V, ⟨ho, hv, hc⟩, hsub⟩ := (LocallyConnectedSpace.open_connected_basis basePt).mem_iff.mp hU
  exact ⟨V, ho.mem_nhds hv, hsub, hc⟩
