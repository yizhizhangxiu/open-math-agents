import OMAReductions.R_mo_404462_R1
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace OMA.R_mo_404462_R1_H3_R1

open NumberField NumberField.InfinitePlace OMA.S_mo_404462 Real
open scoped NumberField

/-- On the half-plane of absolute convergence, indexing by ideals gives the norm-counting L-series. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (s : ℂ), 1 < s.re →
    HasSum (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} => (Ideal.absNorm I.val : ℂ) ^ (-s)) (dedekindZeta K s)

/-- Recover the ordinary zeta continuation from an entire pole-cleared symmetric completion.
The center order is preserved, finite and even. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (F : ℂ → ℂ), Differentiable ℂ F →
    F 2 ≠ 0 → (∀ s, F (1 - s) = F s) → (∀ s : ℂ, 1 < s.re → F s = s * (s - 1) *
        (((|discr K| : ℤ) : ℂ) ^ (s / 2) * Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s) →
    ∃ Z : ℂ → ℂ, AnalyticOnNhd ℂ Z ({1}ᶜ : Set ℂ) ∧
      (∀ s : ℂ, 1 < s.re → Z s = dedekindZeta K s) ∧
      ∃ m : ℕ, analyticOrderAt F (1 / 2) = (m : ℕ∞) ∧
        analyticOrderAt Z (1 / 2) = (m : ℕ∞) ∧ Even m

/-- The pole-cleared completion and the weighted Hadamard–Euler estimate for the target field. -/
def H3 : Prop :=
  ∀ h : Irreducible definingPolynomial,
    letI : Fact (Irreducible definingPolynomial) := ⟨h⟩
    let K := AdjoinRoot definingPolynomial
    ((nrRealPlaces K = 0 ∧ nrComplexPlaces K = 12) ∧
      |discr K| = (163 : ℤ)^16 ∧
      (∀ p ∈ ({2, 3} : Finset ℕ), ∃ P : Fin 8 ↪ IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        (∀ i, Ideal.absNorm (P i).asIdeal = p ^ 3) ∧
        (∏ i, (P i).asIdeal) = Ideal.span {(p : 𝓞 K)})) →
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F 2 ≠ 0 ∧ (∀ s, F (1 - s) = F s) ∧
      (∀ s : ℂ, 1 < s.re → F s = s * (s - 1) *
        (((|discr K| : ℤ) : ℂ) ^ (s / 2) * Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s) ∧
      (let weight : ℝ := (2/3) + (14949/10000)*(2/3)^2 + (4821/2500)*(2/3)^3 +
        (407/250)*(2/3)^4 + (6393/5000)*(2/3)^5
      let eulerPoly (x : ℝ) : ℝ := 1 + (14949/10000)*x + (4821/5000)*x^2 + (407/1500)*x^3 + (6393/120000)*x^4
      let primePart (p : ℕ) (x : ℝ) : ℝ := 8 * (3*x) * (eulerPoly (3*x)/(p:ℝ)^6 + eulerPoly (6*x)/(p:ℝ)^12 +
          eulerPoly (9*x)/(p:ℝ)^18)
      let zetaInteger (r : ℕ) : ℝ := ∑' n : ℕ, 1 / (n:ℝ)^r
      let arch : ℝ := (3/2 + 8*log 163 + 12*(1-eulerMascheroniConstant-log 2-log π)) +
        (14949/10000)*(5/4-12*(π^2/6-1)) +
        (4821/2500)*(9/8-12*(zetaInteger 3-1)) +
        (407/250)*(17/16-12*(π^4/90-1)) +
        (6393/5000)*(33/32-12*(zetaInteger 5-1))
      ((analyticOrderAt F (1 / 2)).toNat : ℝ)*weight ≤ arch - primePart 2 (log 2) - primePart 3 (log 3))

/-- A signed quartic completion with the correct square on the half-plane. The other zeta
factor is the ideal L-series of a degree-twelve intermediate field. -/
def H4 : Prop :=
  ∀ h : Irreducible definingPolynomial,
    letI : Fact (Irreducible definingPolynomial) := ⟨h⟩
    let K := AdjoinRoot definingPolynomial
    ∃ (E : IntermediateField ℚ K) (T Λ : ℂ → ℂ) (N : ℝ),
      Module.finrank ℚ E = 12 ∧ AnalyticOnNhd ℂ T ({1}ᶜ : Set ℂ) ∧
      (∀ s : ℂ, 1 < s.re → T s = dedekindZeta E s) ∧ Differentiable ℂ Λ ∧
      (∀ s : ℂ, Λ s = -((N : ℂ) ^ (1 / 2 - s) * Λ (1 - s))) ∧
      (∀ s : ℂ, 1 < s.re → dedekindZeta K s = (Λ s * (Complex.Gammaℝ (s + 1))⁻¹ ^ 6) ^ 2 * T s)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_404462_R1.H3 := by
  intro hseries hremove hweighted hartin
  refine fun h => ?_
  let _ : Fact (Irreducible definingPolynomial) := ⟨h⟩
  let K := AdjoinRoot definingPolynomial
  refine fun hd => ?_
  obtain ⟨F, hF, htwo, href, hright, hb⟩ := hweighted h hd
  obtain ⟨Z, hZ, hZR, m, hmF, hmZ, he⟩ := hremove K F hF htwo href hright
  obtain ⟨_, T, Λ, N, _, hT, _, hΛ, hfe, hsq⟩ := hartin h
  refine ⟨Z, ⟨hZ, fun s hs => hZR s hs ▸ hseries K s hs⟩, ⟨m, hmZ, he, ?_⟩,
    T, Λ, N, hT, hΛ, hfe, fun s hs => (hZR s hs).trans (hsq s hs)⟩
  simpa only [hmF, ENat.toNat_natCast] using hb

end OMA.R_mo_404462_R1_H3_R1
