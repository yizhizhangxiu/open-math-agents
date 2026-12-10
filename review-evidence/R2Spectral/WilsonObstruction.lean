import ZeroWilsonWitness
import Mathlib.Analysis.SpecialFunctions.Exponential

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open Function
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace YMRepair
/-! The definition is the H2 signature of PR #235066, copied verbatim. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple →
    ∃ C : WilsonFamily g,
      ((∃ (β₀ M_rem : ℝ) (R_rem : ℕ → ℕ → ℝ),
        0 < β₀ ∧ 0 ≤ M_rem ∧
        (∀ N p, C.beta N p = 2 * β₀ * Real.log ((C.denominator N).val : ℝ) + R_rem N p) ∧
        (∀ N p, |R_rem N p| ≤ M_rem)) ∧
       (∀ N p v x, Continuous (C.insertion N p v x)) ∧
       (∀ N p v x (t : Site (C.period p * C.denominator N) → g.image) (U),
         C.insertion N p v x (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) =
           C.insertion N p v x U) ∧
       (∀ v : C.Token, ∃ stencil : Finset (Axis → ℤ), ∀ N p (x : Site (C.period p * C.denominator N)),
         let sites := stencil.image fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x
         ∀ U V, (∀ e, e.1 ∈ sites → e.1 + Pi.single e.2 1 ∈ sites → U e = V e) →
           C.insertion N p v x U = C.insertion N p v x V))

def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g),
    ((∃ (β₀ M_rem : ℝ) (R_rem : ℕ → ℕ → ℝ),
      0 < β₀ ∧ 0 ≤ M_rem ∧
      (∀ N p, C.beta N p = 2 * β₀ * Real.log ((C.denominator N).val : ℝ) + R_rem N p) ∧
      (∀ N p, |R_rem N p| ≤ M_rem)) ∧
     (∀ N p v x, Continuous (C.insertion N p v x)) ∧
     (∀ N p v x (t : Site (C.period p * C.denominator N) → g.image) (U),
       C.insertion N p v x (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) =
         C.insertion N p v x U) ∧
     (∀ v : C.Token, ∃ stencil : Finset (Axis → ℤ), ∀ N p (x : Site (C.period p * C.denominator N)),
       let sites := stencil.image fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x
       ∀ U V, (∀ e, e.1 ∈ sites → e.1 + Pi.single e.2 1 ∈ sites → U e = V e) →
         C.insertion N p v x U = C.insertion N p v x V)) →
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T


theorem replay_H1 : H1 := by
  intro g _
  exact ⟨YMWilsonH1.trivialWilsonFamily g, YMWilsonH1.trivialWilson_fourLocalProps g⟩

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

theorem not_H2_of_group (g : GaugeGroup) : ¬ H2 := by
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

theorem not_H2 : ¬ H2 := not_H2_of_group trivialGauge

end YMRepair
