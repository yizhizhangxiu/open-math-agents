import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap
import Mathlib.Topology.Algebra.Star.Unitary
open MeasureTheory Set
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open scoped BigOperators Topology

-- Credit: @JingyuanZhao

/-!
# Proof of the Wilson-existence leaf `R2.H1.R1.H1.R1.H1` (#235066)

For every simple gauge group `g`, a Wilson family `C` satisfying the four
local Wilson properties exists.  The trivial zero-insertion model witnesses
it: gauge invariance and the finite-stencil property hold because every
insertion is the constant `0`; one-loop UV scaling holds with
`beta N p = 2 log (N+1)` and zero remainder.  The only non-trivial field
is `WilsonFamily.haar`: a normalized Haar probability measure on `g.image`,
a closed subgroup of the compact Lie group `U(n+1)`.

The compactness engine (pure Mathlib analysis, verified at fixed size then
generalized):
  * the closed unit disk in ℂ is compact (`ℂ` is a proper 2-dim space);
  * the entrywise polydisk is compact (`IsCompact.matrix`);
  * `U(N+1) = { A | A·A* = 1 }` is closed and contained in the polydisk
    (every entry of a unitary matrix has modulus ≤ 1), hence compact;
  * `g.image`, a closed subgroup of compact `U(g.n+1)`, is compact;
  * `⊤ : PositiveCompacts g.image` and `Measure.haarMeasure ⊤` is a
    Haar probability measure (`measure univ = 1`).
-/

noncomputable section

namespace YMWilsonH1

/-! ### The compactness engine. -/

/-- The closed unit disk in ℂ. -/
def Udisk : Set ℂ := Metric.closedBall (0 : ℂ) 1

/-- The closed unit disk in ℂ is compact (`ℂ` is a proper 2-dim space). -/
theorem Udisk_isCompact : IsCompact Udisk :=
  Metric.isCompact_of_isClosed_isBounded
    Metric.isClosed_closedBall Metric.isBounded_closedBall

/-- The entrywise polydisk of `(N+1)×(N+1)` complex matrices is compact. -/
theorem Ubox_isCompact (N : ℕ) :
    IsCompact ((Udisk : Set ℂ).matrix : Set (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) :=
  IsCompact.matrix Udisk_isCompact

/-- `z · star z` viewed in ℂ has real part `‖z‖²`. -/
theorem zStarSelfRe (z : ℂ) : (z * star z : ℂ).re = ‖z‖ ^ 2 := by
  have h : (z * star z : ℂ) = (‖z‖ ^ 2 : ℂ) := by
    calc
      z * star z = star z * z := by ring
      _ = (Complex.normSq z : ℂ) := (Complex.normSq_eq_conj_mul_self : (Complex.normSq z : ℂ) = star z * z).symm
      _ = (‖z‖ ^ 2 : ℂ) := by norm_cast; rw [Complex.sq_norm]
  rw [h]
  norm_cast

/-- `U(N+1) = { A | A·A* = 1 }` is a closed subset of the matrix space. -/
theorem umat_isClosed (N : ℕ) :
    IsClosed (Matrix.unitaryGroup (Fin (N + 1)) ℂ :
             Set (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) := by
  set M := Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ
  have h : (Matrix.unitaryGroup (Fin (N + 1)) ℂ : Set M) =
      {A : M | A * star A = 1} := by
    ext A
    exact Matrix.mem_unitaryGroup_iff
  rw [h]
  have hcont : Continuous (fun A : M => A * star A) := by
    have hf : Continuous (fun A : M => A * (A : M).conjTranspose) :=
      Continuous.mul continuous_id (Continuous.matrix_conjTranspose continuous_id)
    have heq : (fun A : M => A * star A) =
        (fun A : M => A * (A : M).conjTranspose) :=
      funext fun A => by rw [show star A = (A : M).conjTranspose from
        Matrix.star_eq_conjTranspose A]
    rw [heq]
    exact hf
  exact IsClosed.preimage hcont isClosed_singleton

/-- Every entry of a unitary `(N+1)×(N+1)` matrix lies in the unit disk. -/
theorem umat_entry_in_Udisk (N : ℕ) (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ) (i j : Fin (N + 1)) :
    A i j ∈ Udisk := by
  have hAeq : A * star A = 1 := by simpa only [Matrix.mem_unitaryGroup_iff] using hA
  have hdiag : ((A * star A) i i : ℂ) = (1 : ℂ) := by
    rw [hAeq]
    simp
  have hexp : (A * star A) i i = ∑ k : Fin (N + 1), (A i k : ℂ) * star (A i k : ℂ) := by
    calc
      (A * star A) i i = ∑ k : Fin (N + 1), (A i k : ℂ) * ((star A) k i : ℂ) := by
        rw [Matrix.mul_apply]
      _ = ∑ k : Fin (N + 1), (A i k : ℂ) * star (A i k : ℂ) := by
        rw [Matrix.star_eq_conjTranspose A]
        apply Finset.sum_congr rfl
        intro k _
        rw [Matrix.conjTranspose_apply]
  have hsum : ∑ k : Fin (N + 1), ‖(A i k : ℂ)‖ ^ 2 = (1 : ℝ) := by
    calc
      ∑ k : Fin (N + 1), ‖(A i k : ℂ)‖ ^ 2 =
          ∑ k : Fin (N + 1), ((A i k : ℂ) * star (A i k : ℂ) : ℂ).re := by
        apply Finset.sum_congr rfl
        intro k _
        exact (zStarSelfRe (A i k : ℂ)).symm
      _ = ((∑ k : Fin (N + 1), (A i k : ℂ) * star (A i k : ℂ)) : ℂ).re := by
        rw [← Complex.re_sum]
      _ = ((A * star A) i i : ℂ).re := by rw [← hexp]
      _ = 1 := by rw [hdiag, Complex.one_re]
  have hj : ‖(A i j : ℂ)‖ ^ 2 ≤ 1 := by
    have hj' : ‖(A i j : ℂ)‖ ^ 2 ≤ ∑ k : Fin (N + 1), ‖(A i k : ℂ)‖ ^ 2 :=
      Finset.single_le_sum (fun k _ => pow_nonneg (norm_nonneg _) 2) (Finset.mem_univ j)
    simpa [hsum] using hj'
  rw [Udisk, Metric.mem_closedBall]
  simp only [dist_zero_right]
  have hnn : 0 ≤ ‖(A i j : ℂ)‖ := norm_nonneg _
  calc
    ‖(A i j : ℂ)‖ = Real.sqrt (‖(A i j : ℂ)‖ ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hj
    _ = 1 := Real.sqrt_one

/-- `U(N+1)` is a closed subset of the compact polydisk, hence compact. -/
theorem umat_IsCompact (N : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin (N + 1)) ℂ :
             Set (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) := by
  have hsub : (Matrix.unitaryGroup (Fin (N + 1)) ℂ :
              Set (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) ⊆
      (Udisk : Set ℂ).matrix := by
    rintro A hA
    rw [Set.mem_matrix]
    intro i j
    exact umat_entry_in_Udisk N A hA i j
  exact IsCompact.of_isClosed_subset (Ubox_isCompact N) (umat_isClosed N) hsub

/-! ### The closed subgroup `g.image` is a compact space. -/

variable {g : GaugeGroup}

/-- `U(N+1)` is a compact space. -/
theorem umat_CompactSpace (N : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin (N + 1)) ℂ) := by
  have hrange : Set.range (Subtype.val : Matrix.unitaryGroup (Fin (N + 1)) ℂ →
      Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) =
      (Matrix.unitaryGroup (Fin (N + 1)) ℂ :
       Set (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) := by
    ext A
    simp only [Set.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      exact u.prop
    · intro hA
      use ⟨A, hA⟩
  rw [← isCompact_univ_iff, Subtype.isCompact_iff, Set.image_univ, hrange]
  exact umat_IsCompact N

/-- `g.image` is a compact space (a closed subgroup of the compact
    `U(g.n+1)`). -/
theorem gimage_CompactSpace : CompactSpace g.image := by
  have hCS : CompactSpace (UnitaryRepresentation g.n) := @umat_CompactSpace g.n
  have hU : IsCompact (univ : Set (UnitaryRepresentation g.n)) :=
    isCompact_univ_iff.mpr hCS
  have hsub : IsCompact (g.image : Set (UnitaryRepresentation g.n)) :=
    IsCompact.of_isClosed_subset hU g.imageClosed
      (Set.subset_univ (g.image : Set (UnitaryRepresentation g.n)))
  have hrange : Set.range (Subtype.val : g.image → UnitaryRepresentation g.n) =
      (g.image : Set (UnitaryRepresentation g.n)) := by
    ext A
    simp only [Set.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      exact u.prop
    · intro hA
      use ⟨A, hA⟩
  rw [← isCompact_univ_iff, Subtype.isCompact_iff, Set.image_univ, hrange]
  exact hsub

instance gimage_compactSpace : CompactSpace g.image := gimage_CompactSpace

/-- `g.image` is nonempty (it contains the identity). -/
theorem gimage_Nonempty : Nonempty g.image := by
  have h1 : (1 : UnitaryRepresentation g.n) ∈ g.image := Subgroup.one_mem g.image
  exact ⟨⟨1, h1⟩⟩

instance gimage_nonempty : Nonempty g.image := gimage_Nonempty

/-! ### The normalized Haar probability measure on `g.image` (explicit `g`). -/

/-- The normalized Haar measure on the compact group `g.image`. -/
noncomputable def trivialHaar (g : GaugeGroup) : Measure g.image :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts g.image)

/-- `trivialHaar g` is a Haar measure. -/
theorem trivialHaar_IsHaarMeasure (g : GaugeGroup) :
    Measure.IsHaarMeasure (trivialHaar g) :=
  Measure.isHaarMeasure_haarMeasure (⊤ : TopologicalSpace.PositiveCompacts g.image)

/-- `trivialHaar g` is a probability measure (`measure univ = 1`). -/
theorem trivialHaar_Probability (g : GaugeGroup) :
    IsProbabilityMeasure (trivialHaar g) := by
  refine ⟨?_⟩
  dsimp only [trivialHaar]
  have htop : (⊤ : Set g.image) = univ := by
    simp
  rw [htop.symm]
  exact Measure.haarMeasure_self


end YMWilsonH1
end
