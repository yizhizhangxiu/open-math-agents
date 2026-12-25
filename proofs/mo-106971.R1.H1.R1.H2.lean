import OMAReductions.R_mo_106971_R1_H1_R1

/-
Proof of `mo-106971.R1.H1.R1.H2`:
Surjectivity of evaluation `ev : |Sing(TOP)| → TOP` on homotopy groups `π_n` for `n ≥ 4`.
We construct an explicit radial homeomorphism `e : Cube (Fin (m + 1)) ≃ₜ Delta (m + 1)`
between the `(m + 1)`-cube and the standard `(m + 1)`-simplex via their centered Minkowski
gauges `μ_I` and `μ_Δ`, sending `Cube.boundary (Fin (m + 1))` onto the boundary faces
`{s | ∃ j, s.1 j = 0}`. For any `f : GenLoop (Fin (m + 1)) TOP (Homeomorph.refl E)`,
the singular `(m + 1)`-simplex `u := f ∘ e⁻¹` defines a loop `g x := Quot.mk r ⟨m + 1, u, e x⟩`
which collapses to `y0` on `Cube.boundary` by the face and degeneracy relations of `Quot r`
and satisfies `ev ∘ g = f` on the nose.
-/

-- Credit: @GusEllerm

namespace OMA.R_mo_106971_R1_H1_R1

open OMA.S_mo_106971
open scoped Topology unitInterval BigOperators

noncomputable section

local instance : TopologicalSpace TOP := OMA.S_mo_106971.instTopologicalSpaceTOP

-- ============================================================================
-- Section 1: Centered Minkowski gauges for the cube I^n and simplex Δ^n (n = m + 1)
-- ============================================================================

private def muI {m : ℕ} (w : Fin (m + 1) → ℝ) : ℝ :=
  2 * Finset.univ.sup' Finset.univ_nonempty (fun i => |w i|)

private def muD {m : ℕ} (v : Fin (m + 1) → ℝ) : ℝ :=
  ((m : ℝ) + 2) * max (∑ i : Fin (m + 1), v i)
    (Finset.univ.sup' Finset.univ_nonempty (fun i => -v i))

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => s.sup' hs (fun i => f i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    have h1 : Continuous (f i) := hf i (Finset.mem_cons_self i s)
    have h2 : Continuous (fun a => s.sup' hs (fun j => f j a)) :=
      ih fun j hj => hf j (Finset.mem_cons_of_mem hj)
    have heq : (fun a => (s.cons i hi).sup' (Finset.cons_nonempty hi) (fun j => f j a)) =
        (fun a => max (f i a) (s.sup' hs (fun j => f j a))) := by
      funext a
      exact Finset.sup'_cons hs _
    rw [heq]
    exact h1.max h2

private lemma continuous_muI {m : ℕ} : Continuous (muI (m := m)) := by
  unfold muI
  refine continuous_const.mul ?_
  exact continuous_finset_sup' Finset.univ_nonempty fun i _ =>
    continuous_abs.comp (continuous_apply i)

private lemma continuous_muD {m : ℕ} : Continuous (muD (m := m)) := by
  unfold muD
  refine continuous_const.mul (Continuous.max ?_ ?_)
  · exact continuous_finsetSum Finset.univ fun i _ => continuous_apply i
  · exact continuous_finset_sup' Finset.univ_nonempty fun i _ => (continuous_apply i).neg

private lemma abs_le_muI_div_two {m : ℕ} (w : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    |w i| ≤ muI w / 2 := by
  unfold muI
  have hle : |w i| ≤ Finset.univ.sup' Finset.univ_nonempty (fun j => |w j|) :=
    Finset.le_sup' (fun j => |w j|) (Finset.mem_univ i)
  linarith

private lemma muI_nonneg {m : ℕ} (w : Fin (m + 1) → ℝ) : 0 ≤ muI w := by
  have h0 : 0 ≤ |w 0| := abs_nonneg _
  have h1 := abs_le_muI_div_two w 0
  linarith

private lemma muI_eq_zero_iff {m : ℕ} (w : Fin (m + 1) → ℝ) : muI w = 0 ↔ w = 0 := by
  constructor
  · intro h
    funext i
    have h1 := abs_le_muI_div_two w i
    rw [h] at h1
    exact abs_nonpos_iff.mp (by linarith)
  · rintro rfl
    unfold muI
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) => |(0 : Fin (m + 1) → ℝ) i|) = 0 := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun i _ => by simp
      · exact le_trans (by simp) (Finset.le_sup' (fun i : Fin (m + 1) => |(0 : Fin (m + 1) → ℝ) i|) (Finset.mem_univ 0))
    rw [hsup, mul_zero]

private lemma muI_smul {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (w : Fin (m + 1) → ℝ) :
    muI (c • w) = c * muI w := by
  unfold muI
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i => |(c • w) i|) =
      c * Finset.univ.sup' Finset.univ_nonempty (fun i => |w i|) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => |w j|) (Finset.mem_univ i)) hc
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => |w j|)
      rw [hi]
      have h1 : c * |w i| = |(c • w) i| := by
        simp [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
      rw [h1]
      exact Finset.le_sup' (fun j => |(c • w) j|) (Finset.mem_univ i)
  rw [hsup]
  ring

private lemma abs_le_muD {m : ℕ} (v : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    |v j| ≤ muD v := by
  let M : ℝ := max (∑ i : Fin (m + 1), v i) (Finset.univ.sup' Finset.univ_nonempty (fun i => -v i))
  have hsum_le : ∑ i : Fin (m + 1), v i ≤ M := le_max_left _ _
  have hneg_le : ∀ i : Fin (m + 1), -v i ≤ M := fun i =>
    le_trans (Finset.le_sup' (fun k => -v k) (Finset.mem_univ i)) (le_max_right _ _)
  have hM_nonneg : 0 ≤ M := by
    have h0 : (0 : ℝ) = (∑ i : Fin (m + 1), v i) + ∑ i : Fin (m + 1), (-v i) := by
      rw [Finset.sum_neg_distrib, add_neg_cancel]
    have h1 : (∑ i : Fin (m + 1), v i) + ∑ i : Fin (m + 1), (-v i) ≤ M + ((m : ℝ) + 1) * M := by
      refine add_le_add hsum_le ?_
      calc ∑ i : Fin (m + 1), (-v i)
          ≤ ∑ _i : Fin (m + 1), M := Finset.sum_le_sum fun i _ => hneg_le i
        _ = ((m : ℝ) + 1) * M := by simp [Finset.sum_const, nsmul_eq_mul]
    have h2 : 0 ≤ ((m : ℝ) + 2) * M := by linarith
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    nlinarith
  have hv_le : v j ≤ ((m : ℝ) + 1) * M := by
    have hdecomp : v j = (∑ i : Fin (m + 1), v i) + ∑ i ∈ Finset.univ.erase j, (-v i) := by
      have hsplit := Finset.add_sum_erase Finset.univ v (Finset.mem_univ j)
      rw [Finset.sum_neg_distrib]
      linarith
    rw [hdecomp]
    have herase : ∑ i ∈ Finset.univ.erase j, (-v i) ≤ (m : ℝ) * M := by
      calc ∑ i ∈ Finset.univ.erase j, (-v i)
          ≤ ∑ _i ∈ Finset.univ.erase j, M := Finset.sum_le_sum fun i _ => hneg_le i
        _ = (m : ℝ) * M := by
          simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), nsmul_eq_mul]
    linarith
  have hmu : muD v = ((m : ℝ) + 2) * M := rfl
  rw [hmu, abs_le]
  constructor
  · have := hneg_le j
    have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    nlinarith
  · nlinarith

private lemma muD_nonneg {m : ℕ} (v : Fin (m + 1) → ℝ) : 0 ≤ muD v :=
  le_trans (abs_nonneg (v 0)) (abs_le_muD v 0)

private lemma muD_eq_zero_iff {m : ℕ} (v : Fin (m + 1) → ℝ) : muD v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext j
    have h1 := abs_le_muD v j
    rw [h] at h1
    exact abs_nonpos_iff.mp h1
  · rintro rfl
    unfold muD
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) => -(0 : Fin (m + 1) → ℝ) i) = 0 := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun i _ => by simp
      · exact le_trans (by simp) (Finset.le_sup' (fun i : Fin (m + 1) => -(0 : Fin (m + 1) → ℝ) i) (Finset.mem_univ 0))
    simp

private lemma muD_smul {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Fin (m + 1) → ℝ) :
    muD (c • v) = c * muD v := by
  unfold muD
  have hsum : ∑ i : Fin (m + 1), (c • v) i = c * ∑ i : Fin (m + 1), v i := by
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i => -(c • v) i) =
      c * Finset.univ.sup' Finset.univ_nonempty (fun i => -v i) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show -(c * v i) = c * (-v i) by ring]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => -v j) (Finset.mem_univ i)) hc
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => -v j)
      rw [hi]
      have h1 : c * (-v i) = -(c • v) i := by simp [Pi.smul_apply, smul_eq_mul]
      rw [h1]
      exact Finset.le_sup' (fun j => -(c • v) j) (Finset.mem_univ i)
  rw [hsum, hsup, ← mul_max_of_nonneg _ _ hc]
  ring

-- ============================================================================
-- Section 2: Radial homeomorphism between centered cube and centered simplex
-- ============================================================================

private def fwdVec {m : ℕ} (w : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  if muD w = 0 then 0 else (muI w / muD w) • w

private def bwdVec {m : ℕ} (v : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  if muI v = 0 then 0 else (muD v / muI v) • v

private lemma muD_fwdVec {m : ℕ} (w : Fin (m + 1) → ℝ) : muD (fwdVec w) = muI w := by
  unfold fwdVec
  by_cases h : muD w = 0
  · rw [if_pos h]
    have hw : w = 0 := (muD_eq_zero_iff w).mp h
    rw [hw, (muD_eq_zero_iff 0).mpr rfl, (muI_eq_zero_iff 0).mpr rfl]
  · rw [if_neg h]
    have hc : 0 ≤ muI w / muD w := div_nonneg (muI_nonneg w) (muD_nonneg w)
    rw [muD_smul hc, div_mul_cancel₀ _ h]

private lemma muI_bwdVec {m : ℕ} (v : Fin (m + 1) → ℝ) : muI (bwdVec v) = muD v := by
  unfold bwdVec
  by_cases h : muI v = 0
  · rw [if_pos h]
    have hv : v = 0 := (muI_eq_zero_iff v).mp h
    rw [hv, (muI_eq_zero_iff 0).mpr rfl, (muD_eq_zero_iff 0).mpr rfl]
  · rw [if_neg h]
    have hc : 0 ≤ muD v / muI v := div_nonneg (muD_nonneg v) (muI_nonneg v)
    rw [muI_smul hc, div_mul_cancel₀ _ h]

private lemma bwdVec_fwdVec {m : ℕ} (w : Fin (m + 1) → ℝ) : bwdVec (fwdVec w) = w := by
  by_cases h : w = 0
  · subst h
    simp [fwdVec, bwdVec, (muD_eq_zero_iff 0).mpr rfl, (muI_eq_zero_iff 0).mpr rfl]
  · have hD : muD w ≠ 0 := mt (muD_eq_zero_iff w).mp h
    have hI : muI w ≠ 0 := mt (muI_eq_zero_iff w).mp h
    have hc : 0 ≤ muI w / muD w := div_nonneg (muI_nonneg w) (muD_nonneg w)
    have hIf : muI (fwdVec w) = (muI w / muD w) * muI w := by
      unfold fwdVec
      rw [if_neg hD, muI_smul hc]
    have hIf_ne : muI (fwdVec w) ≠ 0 := by
      rw [hIf]
      exact mul_ne_zero (div_ne_zero hI hD) hI
    unfold bwdVec
    rw [if_neg hIf_ne, muD_fwdVec, hIf]
    unfold fwdVec
    rw [if_neg hD, smul_smul]
    have h1 : muI w / (muI w / muD w * muI w) * (muI w / muD w) = 1 := by
      field_simp
    rw [h1, one_smul]

private lemma fwdVec_bwdVec {m : ℕ} (v : Fin (m + 1) → ℝ) : fwdVec (bwdVec v) = v := by
  by_cases h : v = 0
  · subst h
    simp [fwdVec, bwdVec, (muD_eq_zero_iff 0).mpr rfl, (muI_eq_zero_iff 0).mpr rfl]
  · have hD : muD v ≠ 0 := mt (muD_eq_zero_iff v).mp h
    have hI : muI v ≠ 0 := mt (muI_eq_zero_iff v).mp h
    have hc : 0 ≤ muD v / muI v := div_nonneg (muD_nonneg v) (muI_nonneg v)
    have hDb : muD (bwdVec v) = (muD v / muI v) * muD v := by
      unfold bwdVec
      rw [if_neg hI, muD_smul hc]
    have hDb_ne : muD (bwdVec v) ≠ 0 := by
      rw [hDb]
      exact mul_ne_zero (div_ne_zero hD hI) hD
    unfold fwdVec
    rw [if_neg hDb_ne, muI_bwdVec, hDb]
    unfold bwdVec
    rw [if_neg hI, smul_smul]
    have h1 : muD v / (muD v / muI v * muD v) * (muD v / muI v) = 1 := by
      field_simp
    rw [h1, one_smul]

private lemma continuous_fwdVec {m : ℕ} : Continuous (fwdVec (m := m)) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : muD w = 0
  · have hw0 : w = 0 := (muD_eq_zero_iff w).mp hw
    subst hw0
    have hval : fwdVec (0 : Fin (m + 1) → ℝ) = 0 := by
      simp [fwdVec, (muD_eq_zero_iff 0).mpr rfl]
    rw [ContinuousAt, hval, tendsto_pi_nhds]
    intro j
    have hbound : ∀ u : Fin (m + 1) → ℝ, |fwdVec u j| ≤ muI u := by
      intro u
      unfold fwdVec
      by_cases hu : muD u = 0
      · rw [if_pos hu]; simp [muI_nonneg u]
      · rw [if_neg hu]
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg (div_nonneg (muI_nonneg u) (muD_nonneg u))]
        have hpos : 0 < muD u := lt_of_le_of_ne (muD_nonneg u) (Ne.symm hu)
        calc muI u / muD u * |u j|
            ≤ muI u / muD u * muD u :=
              mul_le_mul_of_nonneg_left (abs_le_muD u j) (div_nonneg (muI_nonneg u) (muD_nonneg u))
          _ = muI u := div_mul_cancel₀ _ hu
    have hmu0 : muI (0 : Fin (m + 1) → ℝ) = 0 := (muI_eq_zero_iff 0).mpr rfl
    have hmu_tend : Filter.Tendsto (muI (m := m)) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (muI (m := m)) 0 := continuous_muI.continuousAt
      rwa [ContinuousAt, hmu0] at hc
    have hneg_tend : Filter.Tendsto (fun u => -muI (m := m) u) (𝓝 0) (𝓝 0) := by
      simpa using hmu_tend.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hneg_tend hmu_tend
      (fun u => neg_le_of_abs_le (hbound u)) (fun u => le_of_abs_le (hbound u))
  · have hopen : IsOpen {u : Fin (m + 1) → ℝ | muD u ≠ 0} :=
      isOpen_ne.preimage continuous_muD
    have hcont : ContinuousAt (fun u : Fin (m + 1) → ℝ => (muI u / muD u) • u) w :=
      ((continuous_muI.continuousAt.div continuous_muD.continuousAt hw).smul continuous_id.continuousAt)
    refine hcont.congr ?_
    filter_upwards [hopen.mem_nhds hw] with u hu
    simp [fwdVec, hu]

private lemma continuous_bwdVec {m : ℕ} : Continuous (bwdVec (m := m)) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : muI v = 0
  · have hv0 : v = 0 := (muI_eq_zero_iff v).mp hv
    subst hv0
    have hval : bwdVec (0 : Fin (m + 1) → ℝ) = 0 := by
      simp [bwdVec, (muI_eq_zero_iff 0).mpr rfl]
    rw [ContinuousAt, hval, tendsto_pi_nhds]
    intro j
    have hbound : ∀ u : Fin (m + 1) → ℝ, |bwdVec u j| ≤ muD u / 2 := by
      intro u
      unfold bwdVec
      by_cases hu : muI u = 0
      · rw [if_pos hu]; simp; linarith [muD_nonneg u]
      · rw [if_neg hu]
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg (div_nonneg (muD_nonneg u) (muI_nonneg u))]
        calc muD u / muI u * |u j|
            ≤ muD u / muI u * (muI u / 2) :=
              mul_le_mul_of_nonneg_left (abs_le_muI_div_two u j) (div_nonneg (muD_nonneg u) (muI_nonneg u))
          _ = muD u / 2 := by field_simp
    have hmu0 : muD (0 : Fin (m + 1) → ℝ) = 0 := (muD_eq_zero_iff 0).mpr rfl
    have hmu_tend : Filter.Tendsto (fun u : Fin (m + 1) → ℝ => muD u / 2) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (muD (m := m)) 0 := continuous_muD.continuousAt
      rw [ContinuousAt, hmu0] at hc
      simpa using hc.div_const 2
    have hneg_tend : Filter.Tendsto (fun u : Fin (m + 1) → ℝ => -(muD u / 2)) (𝓝 0) (𝓝 0) := by
      simpa using hmu_tend.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hneg_tend hmu_tend
      (fun u => neg_le_of_abs_le (hbound u)) (fun u => le_of_abs_le (hbound u))
  · have hopen : IsOpen {u : Fin (m + 1) → ℝ | muI u ≠ 0} :=
      isOpen_ne.preimage continuous_muI
    have hcont : ContinuousAt (fun u : Fin (m + 1) → ℝ => (muD u / muI u) • u) v :=
      ((continuous_muD.continuousAt.div continuous_muI.continuousAt hv).smul continuous_id.continuousAt)
    refine hcont.congr ?_
    filter_upwards [hopen.mem_nhds hv] with u hu
    simp [bwdVec, hu]

-- ============================================================================
-- Section 3: Cube (Fin (m + 1)) ≃ₜ Delta (m + 1) preserving boundaries
-- ============================================================================

private def cubeToVec {m : ℕ} (x : Fin (m + 1) → I) : Fin (m + 1) → ℝ :=
  fun i => (x i : ℝ) - 1 / 2

private def deltaToVec {m : ℕ} (s : Delta (m + 1)) : Fin (m + 1) → ℝ :=
  fun i => s.1 i.castSucc - 1 / ((m : ℝ) + 2)

private def vecToDeltaFun {m : ℕ} (v : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ :=
  Fin.lastCases (1 / ((m : ℝ) + 2) - ∑ i : Fin (m + 1), v i) (fun i => 1 / ((m : ℝ) + 2) + v i)

private lemma muI_cubeToVec_le_one {m : ℕ} (x : Fin (m + 1) → I) :
    muI (cubeToVec x) ≤ 1 := by
  unfold muI cubeToVec
  have hle : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) => |(x i : ℝ) - 1 / 2|) ≤ 1 / 2 := by
    refine Finset.sup'_le _ _ fun i _ => ?_
    have h0 : (0 : ℝ) ≤ x i := (x i).2.1
    have h1 : (x i : ℝ) ≤ 1 := (x i).2.2
    rw [abs_le]
    constructor <;> linarith
  linarith

private lemma mem_boundary_iff_muI_eq_one {m : ℕ} (x : Fin (m + 1) → I) :
    x ∈ Cube.boundary (Fin (m + 1)) ↔ muI (cubeToVec x) = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    apply le_antisymm (muI_cubeToVec_le_one x)
    have habs : |(cubeToVec x) i| = 1 / 2 := by
      unfold cubeToVec
      rcases hi with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    have hle := abs_le_muI_div_two (cubeToVec x) i
    linarith
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => |cubeToVec x j|)
    have habs : |(x i : ℝ) - 1 / 2| = 1 / 2 := by
      unfold muI at h
      rw [hi] at h
      unfold cubeToVec at h
      linarith
    rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
    · exact ⟨i, Or.inr (Subtype.ext (by change (x i : ℝ) = 1; linarith))⟩
    · exact ⟨i, Or.inl (Subtype.ext (by change (x i : ℝ) = 0; linarith))⟩

private lemma vecToDeltaFun_mem {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : muD v ≤ 1) :
    vecToDeltaFun v ∈ stdSimplex ℝ (Fin (m + 2)) := by
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  unfold muD at hv
  have hmax : max (∑ i : Fin (m + 1), v i) (Finset.univ.sup' Finset.univ_nonempty (fun i => -v i)) ≤
      1 / ((m : ℝ) + 2) := by
    rw [le_div_iff₀ hm2]
    linarith
  constructor
  · intro k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [vecToDeltaFun, Fin.lastCases_last]
      have := le_trans (le_max_left _ _) hmax
      linarith
    · simp only [vecToDeltaFun, Fin.lastCases_castSucc]
      have := le_trans (Finset.le_sup' (fun j => -v j) (Finset.mem_univ i)) (le_trans (le_max_right _ _) hmax)
      linarith
  · rw [Fin.sum_univ_castSucc]
    simp only [vecToDeltaFun, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    push_cast
    ring

private lemma muD_deltaToVec_le_one {m : ℕ} (s : Delta (m + 1)) :
    muD (deltaToVec s) ≤ 1 := by
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  unfold muD deltaToVec
  have hsum : ∑ i : Fin (m + 1), (s.1 i.castSucc - 1 / ((m : ℝ) + 2)) =
      1 / ((m : ℝ) + 2) - s.1 (Fin.last (m + 1)) := by
    have hs1 : (∑ i : Fin (m + 1), s.1 i.castSucc) + s.1 (Fin.last (m + 1)) = 1 := by
      rw [← Fin.sum_univ_castSucc]
      exact s.2.2
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hfrac : 1 - ((m : ℝ) + 1) * (1 / ((m : ℝ) + 2)) = 1 / ((m : ℝ) + 2) := by
      field_simp; ring
    linarith
  have h1 : ∑ i : Fin (m + 1), (s.1 i.castSucc - 1 / ((m : ℝ) + 2)) ≤ 1 / ((m : ℝ) + 2) := by
    rw [hsum]
    linarith [s.2.1 (Fin.last (m + 1))]
  have h2 : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) => -(s.1 i.castSucc - 1 / ((m : ℝ) + 2))) ≤
      1 / ((m : ℝ) + 2) := by
    refine Finset.sup'_le _ _ fun i _ => ?_
    linarith [s.2.1 i.castSucc]
  have hmax : max _ _ ≤ 1 / ((m : ℝ) + 2) := max_le h1 h2
  calc ((m : ℝ) + 2) * max _ _
      ≤ ((m : ℝ) + 2) * (1 / ((m : ℝ) + 2)) := mul_le_mul_of_nonneg_left hmax hm2.le
    _ = 1 := by field_simp

private lemma exists_coord_zero_iff_muD_eq_one {m : ℕ} (s : Delta (m + 1)) :
    (∃ j : Fin (m + 2), s.1 j = 0) ↔ muD (deltaToVec s) = 1 := by
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hsum : ∑ i : Fin (m + 1), deltaToVec s i = 1 / ((m : ℝ) + 2) - s.1 (Fin.last (m + 1)) := by
    unfold deltaToVec
    have hs1 : (∑ i : Fin (m + 1), s.1 i.castSucc) + s.1 (Fin.last (m + 1)) = 1 := by
      rw [← Fin.sum_univ_castSucc]
      exact s.2.2
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hfrac : 1 - ((m : ℝ) + 1) * (1 / ((m : ℝ) + 2)) = 1 / ((m : ℝ) + 2) := by
      field_simp; ring
    linarith
  constructor
  · rintro ⟨j, hj⟩
    apply le_antisymm (muD_deltaToVec_le_one s)
    unfold muD
    suffices hge : 1 / ((m : ℝ) + 2) ≤ max (∑ i : Fin (m + 1), deltaToVec s i)
        (Finset.univ.sup' Finset.univ_nonempty (fun i => -deltaToVec s i)) by
      calc (1 : ℝ) = ((m : ℝ) + 2) * (1 / ((m : ℝ) + 2)) := by field_simp
        _ ≤ ((m : ℝ) + 2) * max _ _ := mul_le_mul_of_nonneg_left hge hm2.le
    induction j using Fin.lastCases with
    | last =>
      rw [le_max_iff]; left; rw [hsum, hj, sub_zero]
    | cast i =>
      rw [le_max_iff]; right
      refine le_trans ?_ (Finset.le_sup' (fun k => -deltaToVec s k) (Finset.mem_univ i))
      simp [deltaToVec, hj]
  · intro hmu
    unfold muD at hmu
    have hmax : max (∑ i : Fin (m + 1), deltaToVec s i)
        (Finset.univ.sup' Finset.univ_nonempty (fun i => -deltaToVec s i)) = 1 / ((m : ℝ) + 2) := by
      rw [eq_div_iff hm2.ne']
      linarith
    rcases max_choice (∑ i : Fin (m + 1), deltaToVec s i)
        (Finset.univ.sup' Finset.univ_nonempty (fun i => -deltaToVec s i)) with h1 | h2
    · rw [h1, hsum] at hmax
      exact ⟨Fin.last (m + 1), by linarith⟩
    · rw [h2] at hmax
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => -deltaToVec s k)
      rw [hi] at hmax
      refine ⟨i.castSucc, ?_⟩
      unfold deltaToVec at hmax
      linarith

private lemma deltaToVec_vecToDeltaFun {m : ℕ} (v : Fin (m + 1) → ℝ)
    (hv : vecToDeltaFun v ∈ stdSimplex ℝ (Fin (m + 2))) :
    deltaToVec ⟨vecToDeltaFun v, hv⟩ = v := by
  funext j
  simp [deltaToVec, vecToDeltaFun]

private lemma cubeToVec_mk {m : ℕ} (v : Fin (m + 1) → ℝ)
    (hv : ∀ i, 0 ≤ 1 / 2 + v i ∧ 1 / 2 + v i ≤ 1) :
    cubeToVec (fun i => (⟨1 / 2 + v i, hv i⟩ : I)) = v := by
  funext j
  simp [cubeToVec]

private def cubeEquivDelta (m : ℕ) : (Fin (m + 1) → I) ≃ₜ Delta (m + 1) where
  toFun x := ⟨vecToDeltaFun (fwdVec (cubeToVec x)), vecToDeltaFun_mem (by
    rw [muD_fwdVec]; exact muI_cubeToVec_le_one x)⟩
  invFun s := fun i => ⟨1 / 2 + bwdVec (deltaToVec s) i, by
    have hle := abs_le_muI_div_two (bwdVec (deltaToVec s)) i
    rw [muI_bwdVec] at hle
    have h1 := muD_deltaToVec_le_one s
    have habs : |bwdVec (deltaToVec s) i| ≤ 1 / 2 := by linarith
    rw [abs_le] at habs
    constructor <;> linarith⟩
  left_inv x := by
    funext i
    apply Subtype.ext
    dsimp only
    rw [deltaToVec_vecToDeltaFun, bwdVec_fwdVec]
    unfold cubeToVec
    ring
  right_inv s := by
    apply Subtype.ext
    funext k
    dsimp only
    rw [cubeToVec_mk, fwdVec_bwdVec]
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [vecToDeltaFun, Fin.lastCases_last, deltaToVec]
      have hs1 : (∑ i : Fin (m + 1), s.1 i.castSucc) + s.1 (Fin.last (m + 1)) = 1 := by
        rw [← Fin.sum_univ_castSucc]
        exact s.2.2
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hfrac : 1 / ((m : ℝ) + 2) + ((m : ℝ) + 1) * (1 / ((m : ℝ) + 2)) = 1 := by
        field_simp; ring
      linarith
    · simp [vecToDeltaFun, deltaToVec]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun k => ?_
    have hcube : Continuous (cubeToVec (m := m)) :=
      continuous_pi fun i => (continuous_subtype_val.comp (continuous_apply i)).sub continuous_const
    have hcomp : Continuous (fun x : Fin (m + 1) → I => fwdVec (cubeToVec x)) :=
      continuous_fwdVec.comp hcube
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [vecToDeltaFun, Fin.lastCases_last]
      exact continuous_const.sub (continuous_finsetSum Finset.univ fun i _ =>
        (continuous_apply i).comp hcomp)
    · simp only [vecToDeltaFun, Fin.lastCases_castSucc]
      exact continuous_const.add ((continuous_apply i).comp hcomp)
  continuous_invFun := by
    refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    have hdelta : Continuous (deltaToVec (m := m)) :=
      continuous_pi fun j => ((continuous_apply j.castSucc).comp continuous_subtype_val).sub continuous_const
    exact continuous_const.add ((continuous_apply i).comp (continuous_bwdVec.comp hdelta))

private lemma cubeEquivDelta_boundary_iff {m : ℕ} (x : Fin (m + 1) → I) :
    x ∈ Cube.boundary (Fin (m + 1)) ↔ ∃ j : Fin (m + 2), (cubeEquivDelta m x).1 j = 0 := by
  rw [mem_boundary_iff_muI_eq_one, exists_coord_zero_iff_muD_eq_one]
  have hdv : deltaToVec (cubeEquivDelta m x) = fwdVec (cubeToVec x) := by
    funext j
    simp [deltaToVec, cubeEquivDelta, vecToDeltaFun]
  rw [hdv, muD_fwdVec]

-- ============================================================================
-- Section 4: Face factorization in Delta (m + 1)
-- ============================================================================

private lemma stdSimplex_map_succAbove_self {m : ℕ} (j : Fin (m + 2)) (t : Delta m) :
    (stdSimplex.map (Fin.succAboveOrderEmb j) t).1 j = 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ (Fin.succAboveOrderEmb j) t.1 j = 0
  rw [FunOnFinite.linearMap_apply_apply]
  have hempty : Finset.univ.filter (fun i : Fin (m + 1) => Fin.succAboveOrderEmb j i = j) = ∅ := by
    ext i
    simp [Fin.succAbove_ne]
  rw [hempty, Finset.sum_empty]

private lemma stdSimplex_map_succAbove_eq {m : ℕ} (j : Fin (m + 2)) (s : Delta (m + 1))
    (hj : s.1 j = 0) (t : Delta m) (ht : ∀ i, t.1 i = s.1 (j.succAbove i)) :
    stdSimplex.map (Fin.succAboveOrderEmb j) t = s := by
  classical
  apply Subtype.ext
  funext k
  by_cases hk : k = j
  · subst hk
    rw [stdSimplex_map_succAbove_self, hj]
  · obtain ⟨i0, hi0⟩ := Fin.exists_succAbove_eq hk
    change FunOnFinite.linearMap ℝ ℝ (Fin.succAboveOrderEmb j) t.1 k = s.1 k
    rw [FunOnFinite.linearMap_apply_apply]
    have hfilt : Finset.univ.filter (fun i : Fin (m + 1) => Fin.succAboveOrderEmb j i = k) = {i0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.succAboveOrderEmb_apply]
      constructor
      · intro hi
        exact Fin.succAbove_right_injective (hi.trans hi0.symm)
      · rintro rfl; exact hi0
    rw [hfilt, Finset.sum_singleton, ht i0, hi0]

end

end OMA.R_mo_106971_R1_H1_R1

theorem OMA.solution :
    OMA.R_mo_106971_R1_H1_R1.H2 := by
  open OMA.S_mo_106971 OMA.R_mo_106971_R1_H1_R1 in
  open scoped Topology unitInterval BigOperators in
  let : TopologicalSpace TOP := OMA.S_mo_106971.instTopologicalSpaceTOP
  unfold OMA.R_mo_106971_R1_H1_R1.H2
  dsimp only
  intro n hn f
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  let r : Cells → Cells → Prop := fun a b =>
    ∃ (p k : ℕ) (φ : Fin (p + 1) →o Fin (k + 1)) (u : Family k) (t : Delta p),
      a = ⟨p, ⟨fun s => u (stdSimplex.map φ s), u.continuous.comp (stdSimplex.continuous_map φ)⟩, t⟩ ∧
      b = ⟨k, u, stdSimplex.map φ t⟩
  let T := Quot r
  let ev : C(T, TOP) := ⟨Quot.lift (fun c : Cells => c.2.1 c.2.2) (by
    rintro _ _ ⟨_, _, _, _, _, rfl, rfl⟩
    rfl),
    continuous_quot_lift _ (continuous_sigma fun _ => continuous_sigma fun u => u.continuous)⟩
  let pt0 : Delta 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  let u0 : Family 0 := ContinuousMap.const _ (Homeomorph.refl E)
  let y0 : T := Quot.mk r ⟨0, u0, pt0⟩
  let e : (Fin (m + 1) → I) ≃ₜ Delta (m + 1) := cubeEquivDelta m
  let u : Family (m + 1) := f.val.comp ⟨e.symm, e.symm.continuous⟩
  let gVal : C(Fin (m + 1) → I, T) :=
    ⟨fun x => Quot.mk r ⟨m + 1, u, e x⟩,
      continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_sigmaMk.comp e.continuous))⟩
  have hg_bdry : ∀ x ∈ Cube.boundary (Fin (m + 1)), gVal x = y0 := by
    intro x hx
    obtain ⟨j, hj⟩ := (cubeEquivDelta_boundary_iff x).mp hx
    let φ : Fin (m + 1) →o Fin (m + 2) := (Fin.succAboveOrderEmb j).toOrderHom
    let t : Delta m := ⟨fun i => (e x).1 (j.succAbove i),
      fun i => (e x).2.1 _,
      by
        have hsum := Fin.sum_univ_succAbove (fun k : Fin (m + 2) => (e x).1 k) j
        have htot : ∑ k : Fin (m + 2), (e x).1 k = 1 := (e x).2.2
        linarith⟩
    have hmap_t : stdSimplex.map φ t = e x :=
      stdSimplex_map_succAbove_eq j (e x) hj t (fun _ => rfl)
    let um : Family m := ⟨fun s => u (stdSimplex.map φ s), u.continuous.comp (stdSimplex.continuous_map φ)⟩
    have hrel1 : r ⟨m, um, t⟩ ⟨m + 1, u, e x⟩ := by
      refine ⟨m, m + 1, φ, u, t, rfl, ?_⟩
      rw [hmap_t]
    have hum_const : um = ContinuousMap.const (Delta m) (Homeomorph.refl E) := by
      apply ContinuousMap.ext
      intro s
      change f.val (e.symm (stdSimplex.map φ s)) = Homeomorph.refl E
      have hzero : (stdSimplex.map φ s).1 j = 0 := stdSimplex_map_succAbove_self j s
      have hbd : e.symm (stdSimplex.map φ s) ∈ Cube.boundary (Fin (m + 1)) := by
        rw [cubeEquivDelta_boundary_iff]
        refine ⟨j, ?_⟩
        simpa [e] using hzero
      exact f.property _ hbd
    let ψ : Fin (m + 1) →o Fin 1 := ⟨fun _ => 0, fun _ _ _ => le_refl _⟩
    have hmap_pt0 : stdSimplex.map ψ t = pt0 := by
      apply Subtype.ext
      funext z
      have hz : z = 0 := Subsingleton.elim z 0
      subst hz
      have hsum : ∑ i : Fin 1, (stdSimplex.map ψ t).1 i = 1 := (stdSimplex.map ψ t).2.2
      simpa [pt0] using hsum
    have hrel2 : r ⟨m, um, t⟩ ⟨0, u0, pt0⟩ := by
      refine ⟨m, 0, ψ, u0, t, ?_, ?_⟩
      · congr 1
        rw [hum_const]
        rfl
      · rw [hmap_pt0]
    exact (Quot.sound hrel1).symm.trans (Quot.sound hrel2)
  refine ⟨⟨gVal, hg_bdry⟩, ?_⟩
  have heq : ev.comp gVal = f.val := by
    apply ContinuousMap.ext
    intro x
    change f.val (e.symm (e x)) = f.val x
    rw [e.symm_apply_apply]
  rw [heq]
  exact ContinuousMap.HomotopicRel.refl _
