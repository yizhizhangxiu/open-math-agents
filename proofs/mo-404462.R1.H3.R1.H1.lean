import OMAReductions.R_mo_404462_R1_H3_R1
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The ideal-indexed series in the problem agrees with Mathlib's norm-indexed series. -/

open Filter Ideal Asymptotics nonZeroDivisors
open scoped NumberField Topology

namespace MO404462IdealSum

variable (K : Type*) [Field K] [NumberField K]

abbrev NonzeroIdeal := {I : Ideal (𝓞 K) // I ≠ ⊥}

theorem norm_ne_zero (I : NonzeroIdeal K) : absNorm I.val ≠ 0 := by
  simpa [absNorm_eq_zero_iff] using I.property

private theorem finite_norm_fiber (n : ℕ) :
    Set.Finite {I : Ideal (𝓞 K) | absNorm I = n} := by
  exact finite_setOfPred_absNorm_eq n

theorem lseriesSummable_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s := by
  classical
  have h := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ)) / n)
      atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
    refine (show Tendsto _ _ (𝓝 (NumberField.dedekindZeta_residue K)) from h).congr fun n => ?_
    change (Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm I.val ≤ (n : ℝ)} : ℝ) / n = _
    simp only [Nat.cast_le, ← Nat.cast_sum]
    congr 2
    rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => finite_norm_fiber K k)]
    simp [Set.coe_eq_subtype]
  exact_mod_cast LSeriesSummable_of_sum_norm_bigO_and_nonneg
    (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hsum))
    (f := fun n => (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ))
    (fun _ => Nat.cast_nonneg _) zero_le_one hs

set_option maxHeartbeats 1000000 in
theorem hasSum_dedekindZeta_ideals {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : NonzeroIdeal K => (absNorm I.val : ℂ) ^ (-s))
      (NumberField.dedekindZeta K s) := by
  classical
  let N : NonzeroIdeal K → ℕ := fun I => absNorm I.val
  let a : NonzeroIdeal K → ℂ := fun I => (N I : ℂ) ^ (-s)
  let c : ℕ → ℂ := fun n => Nat.card {I : Ideal (𝓞 K) // absNorm I = n}
  let e := Equiv.sigmaFiberEquiv N
  have hsum : LSeriesSummable c s := lseriesSummable_dedekindZeta K hs
  have hf (n : ℕ) :
      HasSum (fun i : {I // N I = n} => a i.val) (LSeries.term c s n) ∧
      HasSum (fun i : {I // N I = n} => ‖a i.val‖) ‖LSeries.term c s n‖ := by
    by_cases hn : n = 0
    · subst n
      have : IsEmpty {I // N I = 0} := ⟨fun i => norm_ne_zero K i.val i.property⟩
      simp [LSeries.term, hasSum_empty]
    · let eqv : {I // N I = n} ≃ {I : Ideal (𝓞 K) // absNorm I = n} :=
        { toFun := fun i => ⟨i.val.val, i.property⟩
          invFun := fun i => ⟨⟨i.val, fun h => hn (i.property.symm.trans (by simp [h]))⟩,
            i.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have : Finite {I : Ideal (𝓞 K) // absNorm I = n} := finite_norm_fiber K n
      let fbase : Fintype {I : Ideal (𝓞 K) // absNorm I = n} := Fintype.ofFinite _
      let ftype : Fintype {I // N I = n} := Fintype.ofEquiv _ eqv.symm
      have hc : Fintype.card {I // N I = n} =
          Nat.card {I : Ideal (𝓞 K) // absNorm I = n} :=
        Nat.card_eq_fintype_card.symm.trans (Nat.card_congr eqv)
      have hh (i : {I // N I = n}) : a i.val = (n : ℂ) ^ (-s) := by
        change (N i.val : ℂ) ^ (-s) = _
        rw [i.property]
      rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
      constructor
      · convert (hasSum_fintype (f := fun i : {I // N I = n} => a i.val)) using 1
        simp only [hh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, c]
      · convert (hasSum_fintype (f := fun i : {I // N I = n} => ‖a i.val‖)) using 1
        simp only [hh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, c,
          norm_mul, Complex.norm_natCast]
  have hsn : Summable (fun x : (Σ n, {I // N I = n}) => ‖a (e x)‖) := by
    refine (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr ⟨?_, ?_⟩
    · intro n
      exact (hf n).2.summable
    · refine hsum.norm.congr fun n => ?_
      exact (hf n).2.tsum_eq.symm
  exact e.hasSum_iff.mp (hsum.hasSum.sigma_of_hasSum (fun n => (hf n).1) hsn.of_norm)

end MO404462IdealSum

theorem OMA.solution : OMA.R_mo_404462_R1_H3_R1.H1 := by
  intro K _ _ s hs
  exact MO404462IdealSum.hasSum_dedekindZeta_ideals K hs
