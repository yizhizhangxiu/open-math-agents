import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R1_H1_R1
import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.SpecialFunctions.Exponential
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

/-! ### The trivial Wilson family (explicit `g`). -/

noncomputable def trivialWilsonFamily (g : GaugeGroup) : WilsonFamily g where
  period := fun p => ⟨p + 1, Nat.succ_pos p⟩
  denominator := fun N => ⟨N + 1, Nat.succ_pos N⟩
  periodStrict := by
    intro p q h
    exact Nat.add_lt_add_right h 1
  denominatorStrict := by
    intro N M h
    exact Nat.add_lt_add_right h 1
  beta := fun N _ => 2 * Real.log ((N + 1 : ℕ) : ℝ)
  haar := trivialHaar g
  probability := trivialHaar_Probability g
  invariantHaar := trivialHaar_IsHaarMeasure g
  Token := PUnit
  insertion := fun _ _ _ _ _ => 0

/-! ### The four local properties. -/

theorem trivialWilson_fourLocalProps (g : GaugeGroup) :
    (∃ (β₀ M_rem : ℝ) (R_rem : ℕ → ℕ → ℝ),
      0 < β₀ ∧ 0 ≤ M_rem ∧
      (∀ N p, (trivialWilsonFamily g).beta N p =
        2 * β₀ * Real.log (((trivialWilsonFamily g).denominator N).val : ℝ) + R_rem N p) ∧
      (∀ N p, |R_rem N p| ≤ M_rem)) ∧
    (∀ N p v x, Continuous ((trivialWilsonFamily g).insertion N p v x)) ∧
    (∀ N p v x (t : Site ((trivialWilsonFamily g).period p *
       (trivialWilsonFamily g).denominator N) → g.image) (U),
      (trivialWilsonFamily g).insertion N p v x
        (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) =
        (trivialWilsonFamily g).insertion N p v x U) ∧
    (∀ v : (trivialWilsonFamily g).Token,
      ∃ stencil : Finset (Axis → ℤ), ∀ N p
        (x : Site ((trivialWilsonFamily g).period p *
          (trivialWilsonFamily g).denominator N)),
        let sites := stencil.image fun z =>
          (fun i => (z i : ZMod ((trivialWilsonFamily g).period p *
            (trivialWilsonFamily g).denominator N).val)) + x
        ∀ U V, (∀ e, e.1 ∈ sites → e.1 + Pi.single e.2 1 ∈ sites → U e = V e) →
          (trivialWilsonFamily g).insertion N p v x U =
            (trivialWilsonFamily g).insertion N p v x V) := by
  dsimp only [trivialWilsonFamily]
  constructor
  · refine ⟨(1 : ℝ), (0 : ℝ), fun _ _ => 0, ?_⟩
    constructor
    · norm_num
    · constructor
      · norm_num
      · constructor
        · intro N p
          simp
        · intro N p
          norm_num
  · constructor
    · intro N p v x
      exact continuous_const
    · constructor
      · intro N p v x t U
        rfl
      · intro v
        use ∅
        intro N p x U V _
        rfl

end YMWilsonH1

end
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open Function
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace YMRepair
/-- Every engineering degree must occur among the tokens, irrespective of
the Wilson law, the vacuum or the limiting procedure. -/
theorem project_degree_surjective {g : GaugeGroup} {C : WilsonFamily g}
    {T : Hierarchy C} (h : T.Reconstructed) : Surjective (fun v => (T.project v).1) := by
  intro d
  obtain ⟨v, hv⟩ := h.represents ⟨d, 0⟩
  exact ⟨v, congrArg Sigma.fst hv⟩

theorem infinite_tokens_of_reconstructed {g : GaugeGroup} {C : WilsonFamily g}
    {T : Hierarchy C} (h : T.Reconstructed) : Infinite C.Token :=
  Infinite.of_surjective _ (project_degree_surjective h)

/-- The necessary size is stronger than infinite: the nonzero field from
`acts` has a full complex line, and every label on that line has a token. -/
theorem complex_embeds_in_tokens {g : GaugeGroup} {C : WilsonFamily g}
    {T : Hierarchy C} (h : T.Reconstructed) : Nonempty (ℂ ↪ C.Token) := by
  obtain ⟨a, f, ha⟩ := h.acts
  have hne : a.2 ≠ 0 := by
    intro hz
    apply ha
    simp [hz]
  obtain ⟨pick, hpick⟩ := h.represents.hasRightInverse
  let edge : ℂ → T.Tag := fun z => ⟨a.1, z • a.2⟩
  have hinj : Injective edge := by
    intro z w he
    have ht : z • a.2 = w • a.2 := by simpa [edge] using he
    exact smul_left_injective ℂ hne ht
  exact ⟨⟨pick ∘ edge, hpick.injective.comp hinj⟩⟩

theorem no_properties_of_finite_tokens {g : GaugeGroup} {C : WilsonFamily g}
    [Finite C.Token] (T : Hierarchy C) (order : ℕ → ℕ) : ¬ T.Properties order := by
  intro h
  let _ : Infinite C.Token := infinite_tokens_of_reconstructed h.reconstruction
  exact not_finite C.Token

theorem zeroWitness_does_not_extend (g : GaugeGroup) :
    ¬ ∃ (order : ℕ → ℕ) (T : Hierarchy (YMWilsonH1.trivialWilsonFamily g)),
        T.Properties order := by
  rintro ⟨order, T, h⟩
  let _ : Finite (YMWilsonH1.trivialWilsonFamily g).Token := inferInstanceAs (Finite PUnit)
  exact no_properties_of_finite_tokens T order h

theorem not_H2_of_group (g : GaugeGroup) : ¬ OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R1_H1_R1.H2 := by
  intro h
  obtain ⟨order, _, T, hT, _, _⟩ := h g (YMWilsonH1.trivialWilsonFamily g)
    (YMWilsonH1.trivialWilson_fourLocalProps g)
  exact zeroWitness_does_not_extend g ⟨order, T, hT⟩

/-- A group is needed because the original H2 quantifies over all gauge
groups (it does not require simplicity). Use the trivial subgroup of U(1). -/
def trivialGauge : GaugeGroup where
  n := 0
  image := ⊥
  imageClosed := by
    simp [Subgroup.coe_bot]
  lieAlgebra := ⊥
  generates := by
    intro X
    have h_one : (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ) ∈
        Set.range (fun u : (⊥ : Subgroup (UnitaryRepresentation 0)) =>
          (u.1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ)) :=
      ⟨1, rfl⟩
    constructor
    · intro hX t
      have : X = 0 := by simpa using hX
      rwa [this, smul_zero, NormedSpace.exp_zero]
    · intro h
      have heq : (fun t : ℝ => NormedSpace.exp (t • X)) = fun _ => 1 := by
        funext t
        obtain ⟨u, hu⟩ := h t
        have hm : u.1 = 1 := Subgroup.mem_bot.mp u.2
        change (u.val.val : Matrix (Fin 1) (Fin 1) ℂ) = _ at hu
        rw [hm] at hu
        exact hu.symm
      have hd := hasDerivAt_exp_smul_const X (0 : ℝ)
      have hd' := hd.congr_of_eventuallyEq (f₁ := fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (Filter.Eventually.of_forall fun t => (congrFun heq t).symm)
      have hz := hd'.unique (hasDerivAt_const (0 : ℝ) (1 : Matrix (Fin 1) (Fin 1) ℂ))
      simpa using hz

theorem not_H2 : ¬ OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R1_H1_R1.H2 := not_H2_of_group trivialGauge

end YMRepair

#print axioms YMRepair.not_H2
