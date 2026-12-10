import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Function
open scoped InnerProductSpace
noncomputable section
namespace YMR2Spectral

variable (H : HilbertSpace)

open Classical in
def pointPVM (p : Spacetime) : EnergyMomentumMeasure H where
  projection s := if p ∈ s then ContinuousLinearMap.id ℂ _ else 0
  empty := by simp
  univ := by simp
  intersection := by
    intro a b _ _
    by_cases ha : p ∈ a <;> by_cases hb : p ∈ b <;> simp [ha, hb]
  selfAdjoint := by
    intro a _
    by_cases ha : p ∈ a <;> simp [ha, ContinuousLinearMap.adjoint_id]
  countablyAdditive := by
    intro a _ hd x
    by_cases h : p ∈ ⋃ n, a n
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      simp only [if_pos h, ContinuousLinearMap.id_apply]
      let g : ℕ → H.carrier := fun j =>
        (if p ∈ a j then ContinuousLinearMap.id ℂ _ else 0) x
      have hg : HasSum g (g i) := hasSum_single i (fun j hji => by
        have hj : p ∉ a j := fun h' => Set.disjoint_left.mp (hd hji) h' hi
        simp [g, hj])
      simpa [g, hi] using hg
    · have hna (i : ℕ) : p ∉ a i := fun hi => h (Set.mem_iUnion.mpr ⟨i,hi⟩)
      simp [h, hna]
  diagonal x := ENNReal.ofReal (‖x‖ ^ 2) • Measure.dirac p
  finite x := by
    refine ⟨?_⟩
    simp [Measure.smul_apply]
  diagonalIdentity := by
    intro S hS x
    by_cases h : p ∈ S
    · rw [if_pos h, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K,
        Measure.real, Measure.smul_apply, Measure.dirac_apply' _ hS]
      simp [h]
    · rw [if_neg h, zero_apply, inner_zero_right,
        Measure.real, Measure.smul_apply, Measure.dirac_apply' _ hS]
      simp [h]

theorem pointPVM_projection_of_mem (p : Spacetime) {s : Set Spacetime}
    (h : p ∈ s) : (pointPVM H p).projection s = ContinuousLinearMap.id ℂ _ := by
  simp [pointPVM, h]

theorem pointPVM_projection_of_notMem (p : Spacetime) {s : Set Spacetime}
    (h : p ∉ s) : (pointPVM H p).projection s = 0 := by
  simp [pointPVM, h]

end YMR2Spectral
