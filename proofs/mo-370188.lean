import OMAStatements.S_mo_370188
import Mathlib

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace OMA.P_mo_370188

private lemma coeff_C_mul_T_eq {K : Type u} [Field K] (c : K) (d k : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T d).coeff k = if k = d then c else 0 := by
  change (AddMonoidAlgebra.single (0 : ℤ) c * AddMonoidAlgebra.single d (1 : K)).coeff k = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  change (Finsupp.single d c) k = _
  rw [Finsupp.single_apply]
  by_cases h : k = d
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

private lemma laurent_unit_eq_C_mul_T {K : Type u} [Field K] (u : (LaurentPolynomial K)ˣ) :
    ∃ (c : Kˣ) (d : ℤ), (u : LaurentPolynomial K) = LaurentPolynomial.C (c : K) * LaurentPolynomial.T d := by
  let fu : ℤ →₀ K := (u : LaurentPolynomial K).coeff
  let fv : ℤ →₀ K := ((u⁻¹ : (LaurentPolynomial K)ˣ) : LaurentPolynomial K).coeff
  have hmul : (u : LaurentPolynomial K) * ((u⁻¹ : (LaurentPolynomial K)ˣ) : LaurentPolynomial K) = 1 :=
    u.mul_inv
  have hne1 : fu.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    have h0' : (u : LaurentPolynomial K) = 0 := by
      ext k; exact congrFun (congrArg DFunLike.coe h0) k
    have : (0 : LaurentPolynomial K) = 1 := by simpa [h0'] using hmul
    exact zero_ne_one this
  have hne2 : fv.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    have h0' : ((u⁻¹ : (LaurentPolynomial K)ˣ) : LaurentPolynomial K) = 0 := by
      ext k; exact congrFun (congrArg DFunLike.coe h0) k
    have : (0 : LaurentPolynomial K) = 1 := by simpa [h0'] using hmul
    exact zero_ne_one this
  let a₁ := fu.support.min' hne1
  let b₁ := fu.support.max' hne1
  let a₂ := fv.support.min' hne2
  let b₂ := fv.support.max' hne2
  have ha₁_mem : a₁ ∈ fu.support := Finset.min'_mem _ _
  have hb₁_mem : b₁ ∈ fu.support := Finset.max'_mem _ _
  have ha₂_mem : a₂ ∈ fv.support := Finset.min'_mem _ _
  have hb₂_mem : b₂ ∈ fv.support := Finset.max'_mem _ _
  have hcoeff_add_min : ((u : LaurentPolynomial K) * ((u⁻¹ : (LaurentPolynomial K)ˣ) : LaurentPolynomial K)).coeff (a₁ + a₂) =
      fu a₁ * fv a₂ := by
    rw [AddMonoidAlgebra.coeff_mul]
    change (∑ x ∈ fu.support, ∑ y ∈ fv.support, if x + y = a₁ + a₂ then fu x * fv y else 0) = fu a₁ * fv a₂
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single a₂]
      · simp
      · intro y hy hne
        have hy_gt : a₂ < y := lt_of_le_of_ne (Finset.min'_le _ y hy) hne.symm
        simp [show a₁ + y ≠ a₁ + a₂ by omega]
      · intro hnot; exact absurd ha₂_mem hnot
    · intro x hx hne
      apply Finset.sum_eq_zero
      intro y hy
      have hx_gt : a₁ < x := lt_of_le_of_ne (Finset.min'_le _ x hx) hne.symm
      have hy_ge : a₂ ≤ y := Finset.min'_le _ y hy
      simp [show x + y ≠ a₁ + a₂ by omega]
    · intro hnot; exact absurd ha₁_mem hnot
  have hcoeff_add_max : ((u : LaurentPolynomial K) * ((u⁻¹ : (LaurentPolynomial K)ˣ) : LaurentPolynomial K)).coeff (b₁ + b₂) =
      fu b₁ * fv b₂ := by
    rw [AddMonoidAlgebra.coeff_mul]
    change (∑ x ∈ fu.support, ∑ y ∈ fv.support, if x + y = b₁ + b₂ then fu x * fv y else 0) = fu b₁ * fv b₂
    rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single b₂]
      · simp
      · intro y hy hne
        have hy_lt : y < b₂ := lt_of_le_of_ne (Finset.le_max' _ y hy) hne
        simp [show b₁ + y ≠ b₁ + b₂ by omega]
      · intro hnot; exact absurd hb₂_mem hnot
    · intro x hx hne
      apply Finset.sum_eq_zero
      intro y hy
      have hx_lt : x < b₁ := lt_of_le_of_ne (Finset.le_max' _ x hx) hne
      have hy_le : y ≤ b₂ := Finset.le_max' _ y hy
      simp [show x + y ≠ b₁ + b₂ by omega]
    · intro hnot; exact absurd hb₁_mem hnot
  have hmin0 : a₁ + a₂ = 0 := by
    by_contra hne
    have h0 : ((u : LaurentPolynomial K) * ((u⁻¹ : (LaurentPolynomial K)ˣ) : LaurentPolynomial K)).coeff (a₁ + a₂) = 0 := by
      rw [hmul]
      change (Finsupp.single (0 : ℤ) (1 : K)) (a₁ + a₂) = 0
      rw [Finsupp.single_apply, if_neg (Ne.symm hne)]
    rw [hcoeff_add_min] at h0
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha₁_mem) (Finsupp.mem_support_iff.mp ha₂_mem) h0
  have hmax0 : b₁ + b₂ = 0 := by
    by_contra hne
    have h0 : ((u : LaurentPolynomial K) * ((u⁻¹ : (LaurentPolynomial K)ˣ) : LaurentPolynomial K)).coeff (b₁ + b₂) = 0 := by
      rw [hmul]
      change (Finsupp.single (0 : ℤ) (1 : K)) (b₁ + b₂) = 0
      rw [Finsupp.single_apply, if_neg (Ne.symm hne)]
    rw [hcoeff_add_max] at h0
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hb₁_mem) (Finsupp.mem_support_iff.mp hb₂_mem) h0
  have hab1 : a₁ = b₁ := by
    have h1 : a₁ ≤ b₁ := Finset.min'_le _ b₁ hb₁_mem
    have h2 : a₂ ≤ b₂ := Finset.min'_le _ b₂ hb₂_mem
    omega
  have hc_ne : fu a₁ ≠ 0 := Finsupp.mem_support_iff.mp ha₁_mem
  refine ⟨Units.mk0 _ hc_ne, a₁, ?_⟩
  ext k
  change fu k = (LaurentPolynomial.C (fu a₁) * LaurentPolynomial.T a₁).coeff k
  rw [coeff_C_mul_T_eq]
  by_cases hk : k = a₁
  · subst hk; simp
  · rw [if_neg hk]
    by_contra hne
    have hmem : k ∈ fu.support := Finsupp.mem_support_iff.mpr hne
    have hle1 : a₁ ≤ k := Finset.min'_le _ k hmem
    have hle2 : k ≤ b₁ := Finset.le_max' _ k hmem
    omega

private lemma C_mul_T_eq_iff {K : Type u} [Field K] {c₁ c₂ : Kˣ} {d₁ d₂ : ℤ}
    (h : LaurentPolynomial.C (c₁ : K) * LaurentPolynomial.T d₁ =
      LaurentPolynomial.C (c₂ : K) * LaurentPolynomial.T d₂) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  have hd : d₁ = d₂ := by
    by_contra hne
    have hcoeff := congrArg (fun p : LaurentPolynomial K => p.coeff d₁) h
    rw [coeff_C_mul_T_eq, coeff_C_mul_T_eq, if_pos rfl, if_neg hne] at hcoeff
    exact c₁.ne_zero hcoeff
  subst hd
  refine ⟨Units.ext ?_, rfl⟩
  have hcoeff := congrArg (fun p : LaurentPolynomial K => p.coeff d₁) h
  rw [coeff_C_mul_T_eq, coeff_C_mul_T_eq, if_pos rfl, if_pos rfl] at hcoeff
  exact hcoeff

private lemma laurent_deg_spec {K : Type u} [Field K] (u : (LaurentPolynomial K)ˣ) :
    ∃! d : ℤ, ∃ c : Kˣ,
      (u : LaurentPolynomial K) = LaurentPolynomial.C (c : K) * LaurentPolynomial.T d := by
  obtain ⟨c, d, hcd⟩ := laurent_unit_eq_C_mul_T u
  refine ⟨d, ⟨c, hcd⟩, fun d' ⟨c', hcd'⟩ => (C_mul_T_eq_iff (hcd'.symm.trans hcd)).2⟩

private noncomputable def laurentDeg {K : Type u} [Field K] :
    (LaurentPolynomial K)ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (laurent_deg_spec u).choose
  map_one' := by
    have h := (laurent_deg_spec (1 : (LaurentPolynomial K)ˣ)).choose_spec.2 0 ⟨1, by simp⟩
    exact congrArg Multiplicative.ofAdd h.symm
  map_mul' u v := by
    obtain ⟨c₁, hc₁⟩ := (laurent_deg_spec u).choose_spec.1
    obtain ⟨c₂, hc₂⟩ := (laurent_deg_spec v).choose_spec.1
    let du := (laurent_deg_spec u).choose
    let dv := (laurent_deg_spec v).choose
    have hprod : ((u * v : (LaurentPolynomial K)ˣ) : LaurentPolynomial K) =
        LaurentPolynomial.C ((c₁ * c₂ : Kˣ) : K) * LaurentPolynomial.T (du + dv) :=
      calc ((u * v : (LaurentPolynomial K)ˣ) : LaurentPolynomial K)
        _ = (u : LaurentPolynomial K) * (v : LaurentPolynomial K) := Units.val_mul u v
        _ = (LaurentPolynomial.C (c₁ : K) * LaurentPolynomial.T du) *
            (LaurentPolynomial.C (c₂ : K) * LaurentPolynomial.T dv) := congrArg₂ (· * ·) hc₁ hc₂
        _ = (LaurentPolynomial.C (c₁ : K) * LaurentPolynomial.C (c₂ : K)) *
            (LaurentPolynomial.T du * LaurentPolynomial.T dv) := by ring
        _ = LaurentPolynomial.C ((c₁ * c₂ : Kˣ) : K) * LaurentPolynomial.T (du + dv) := by
          rw [← map_mul, ← LaurentPolynomial.T_add, Units.val_mul]
    have h := (laurent_deg_spec (u * v)).choose_spec.2 (du + dv) ⟨c₁ * c₂, hprod⟩
    exact congrArg Multiplicative.ofAdd h.symm

private lemma laurentDeg_TUnit {K : Type u} [Field K] (d : ℤ) :
    laurentDeg (OMA.S_mo_370188.TUnit K d) = Multiplicative.ofAdd d := by
  have h := (laurent_deg_spec (OMA.S_mo_370188.TUnit K d)).choose_spec.2 d ⟨1, by
    change LaurentPolynomial.T d = LaurentPolynomial.C (1 : K) * LaurentPolynomial.T d
    simp⟩
  exact congrArg Multiplicative.ofAdd h.symm

private lemma poly_unit_eq_C {K : Type u} [Field K] (g : (Polynomial K)ˣ) :
    ∃ c : Kˣ, (g : Polynomial K) = Polynomial.C (c : K) := by
  obtain ⟨r, hr, hgr⟩ := Polynomial.isUnit_iff.mp g.isUnit
  exact ⟨hr.unit, by simpa using hgr.symm⟩

private lemma ker_laurentDeg_eq {K : Type u} [Field K] :
    (laurentDeg (K := K)).ker = OMA.S_mo_370188.coboundarySubgroup K := by
  ext u
  rw [MonoidHom.mem_ker]
  constructor
  · intro hu
    have hd0 : (laurent_deg_spec u).choose = 0 := Multiplicative.ofAdd.injective hu
    obtain ⟨c, hc⟩ := (laurent_deg_spec u).choose_spec.1
    rw [hd0, LaurentPolynomial.T_zero, mul_one] at hc
    have hmem : u ∈ Subgroup.map (Units.map (OMA.S_mo_370188.res₀ K).toMonoidHom) ⊤ := by
      refine ⟨Units.map Polynomial.C.toMonoidHom c, trivial, Units.ext ?_⟩
      change OMA.S_mo_370188.res₀ K (Polynomial.C (c : K)) = (u : LaurentPolynomial K)
      rw [hc, OMA.S_mo_370188.res₀, Polynomial.toLaurent_C]
    exact Subgroup.mem_sup_left hmem
  · intro hu
    have hmem_le : OMA.S_mo_370188.coboundarySubgroup K ≤ (laurentDeg (K := K)).ker := by
      refine sup_le ?_ ?_
      · rintro _ ⟨g, -, rfl⟩
        obtain ⟨c, hc⟩ := poly_unit_eq_C g
        rw [MonoidHom.mem_ker]
        have hval : ((Units.map (OMA.S_mo_370188.res₀ K).toMonoidHom g : (LaurentPolynomial K)ˣ) :
            LaurentPolynomial K) = LaurentPolynomial.C (c : K) * LaurentPolynomial.T 0 := by
          change OMA.S_mo_370188.res₀ K (g : Polynomial K) = _
          rw [hc, OMA.S_mo_370188.res₀, Polynomial.toLaurent_C, LaurentPolynomial.T_zero, mul_one]
        have h := (laurent_deg_spec _).choose_spec.2 0 ⟨c, hval⟩
        exact congrArg Multiplicative.ofAdd h.symm
      · rintro _ ⟨g, -, rfl⟩
        obtain ⟨c, hc⟩ := poly_unit_eq_C g
        rw [MonoidHom.mem_ker]
        have hval : ((Units.map (OMA.S_mo_370188.res₁ K).toMonoidHom g : (LaurentPolynomial K)ˣ) :
            LaurentPolynomial K) = LaurentPolynomial.C (c : K) * LaurentPolynomial.T 0 := by
          change OMA.S_mo_370188.res₁ K (g : Polynomial K) = _
          rw [hc, OMA.S_mo_370188.res₁, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            LaurentPolynomial.T_zero, mul_one]
        have h := (laurent_deg_spec _).choose_spec.2 0 ⟨c, hval⟩
        exact congrArg Multiplicative.ofAdd h.symm
    exact hmem_le hu

private lemma exists_T_mul_eq_toLaurent {K : Type u} [Field K] (q : LaurentPolynomial K) :
    ∃ (m : ℤ) (r : Polynomial K), LaurentPolynomial.T m * q = Polynomial.toLaurent r := by
  by_cases hne : q.coeff.support.Nonempty
  · let a : ℤ := q.coeff.support.min' hne
    let r : Polynomial K := ∑ d ∈ q.coeff.support, Polynomial.monomial (d - a).toNat (q.coeff d)
    refine ⟨-a, r, ?_⟩
    ext k
    change (AddMonoidAlgebra.single (-a) (1 : K) * q).coeff k = (Polynomial.toLaurent r).coeff k
    rw [AddMonoidAlgebra.coeff_mul]
    have hsum1 : ((AddMonoidAlgebra.single (-a) (1 : K)).coeff.sum fun m₁ r₁ =>
        q.coeff.sum fun m₂ r₂ => if m₁ + m₂ = k then r₁ * r₂ else 0) =
        ∑ y ∈ q.coeff.support, if -a + y = k then q.coeff y else 0 := by
      change (Finsupp.single (-a) (1 : K)).sum _ = _
      rw [Finsupp.sum_single_index (by simp)]
      simp [Finsupp.sum]
    rw [hsum1]
    have hlhs : (∑ y ∈ q.coeff.support, if -a + y = k then q.coeff y else 0) = q.coeff (k + a) := by
      by_cases hmem : k + a ∈ q.coeff.support
      · rw [Finset.sum_eq_single (k + a)]
        · rw [if_pos (by omega)]
        · intro y _ hne'; rw [if_neg (by omega)]
        · intro hnot; exact absurd hmem hnot
      · have h0 : q.coeff (k + a) = 0 := by rwa [Finsupp.mem_support_iff, not_not] at hmem
        rw [h0]
        apply Finset.sum_eq_zero
        intro y hy
        have hne'' : -a + y ≠ k := fun heq => hmem (by have h := (by omega : y = k + a); subst h; exact hy)
        rw [if_neg hne'']
    rw [hlhs]
    simp only [r, map_sum, Polynomial.toLaurent_C_mul_T]
    change q.coeff (k + a) = (∑ d ∈ q.coeff.support, LaurentPolynomial.C (q.coeff d) *
      LaurentPolynomial.T ((d - a).toNat : ℤ)).coeff k
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hmem : k + a ∈ q.coeff.support
    · rw [Finset.sum_eq_single (k + a)]
      · rw [coeff_C_mul_T_eq]
        have hge : a ≤ k + a := Finset.min'_le _ (k + a) hmem
        have hk : k = ((k + a - a).toNat : ℤ) := by omega
        rw [if_pos hk]
      · intro d hd hne'
        rw [coeff_C_mul_T_eq]
        have hge : a ≤ d := Finset.min'_le _ d hd
        have hk : k ≠ ((d - a).toNat : ℤ) := by omega
        rw [if_neg hk]
      · intro hnot; exact absurd hmem hnot
    · have h0 : q.coeff (k + a) = 0 := by rwa [Finsupp.mem_support_iff, not_not] at hmem
      rw [h0]
      symm
      apply Finset.sum_eq_zero
      intro d hd
      rw [coeff_C_mul_T_eq]
      have hge : a ≤ d := Finset.min'_le _ d hd
      have hk : k ≠ ((d - a).toNat : ℤ) := fun heq =>
        hmem (by have h := (by omega : d = k + a); subst h; exact hd)
      rw [if_neg hk]
  · refine ⟨0, 0, ?_⟩
    rw [LaurentPolynomial.T_zero, one_mul, map_zero]
    ext k
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : k ∉ q.coeff.support := by simp [hne]
    rwa [Finsupp.mem_support_iff, not_not] at this

private lemma laurent_isPID {K : Type u} [Field K] : IsPrincipalIdealRing (LaurentPolynomial K) := by
  refine ⟨fun I => ?_⟩
  let J : Ideal (Polynomial K) := I.comap Polynomial.toLaurent
  obtain ⟨p, hp⟩ := Submodule.IsPrincipal.principal J
  refine ⟨⟨Polynomial.toLaurent p, ?_⟩⟩
  apply le_antisymm
  · intro q hq
    obtain ⟨m, r, hr⟩ := exists_T_mul_eq_toLaurent q
    have hrmem : r ∈ J := by
      change Polynomial.toLaurent r ∈ I
      rw [← hr]
      exact I.mul_mem_left _ hq
    rw [hp, Ideal.mem_span_singleton] at hrmem
    obtain ⟨s, hs⟩ := hrmem
    rw [Ideal.mem_span_singleton]
    refine ⟨LaurentPolynomial.T (-m) * Polynomial.toLaurent s, ?_⟩
    have : q = LaurentPolynomial.T (-m) * (LaurentPolynomial.T m * q) := by
      rw [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]
    rw [this, hr, hs, map_mul]
    ring
  · rw [Ideal.span_singleton_le_iff_mem]
    have hpmem : p ∈ J := by rw [hp]; exact Ideal.mem_span_singleton_self p
    exact hpmem

end OMA.P_mo_370188

theorem OMA.solution : type_of% @OMA.S_mo_370188.main := by
  intro K hK
  have hPicPoly : Subsingleton (CommRing.Pic (Polynomial K)) := inferInstance
  have hPicLaur : Subsingleton (CommRing.Pic (LaurentPolynomial K)) := by
    haveI : IsPrincipalIdealRing (LaurentPolynomial K) := OMA.P_mo_370188.laurent_isPID
    exact inferInstance
  let e : OMA.S_mo_370188.PicP1 K ≃* Multiplicative ℤ :=
    (QuotientGroup.quotientMulEquivOfEq OMA.P_mo_370188.ker_laurentDeg_eq.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective OMA.P_mo_370188.laurentDeg fun z =>
        ⟨OMA.S_mo_370188.TUnit K (Multiplicative.toAdd z),
          OMA.P_mo_370188.laurentDeg_TUnit _⟩)
  have hT1_ne : (QuotientGroup.mk (OMA.S_mo_370188.TUnit K 1) : OMA.S_mo_370188.PicP1 K) ≠ 1 := by
    intro h1
    have heq := congrArg e h1
    rw [map_one] at heq
    have : OMA.P_mo_370188.laurentDeg (OMA.S_mo_370188.TUnit K 1) = 1 := by
      simpa [e] using heq
    rw [OMA.P_mo_370188.laurentDeg_TUnit] at this
    exact one_ne_zero (Multiplicative.ofAdd.injective this)
  have hNoInj : ¬ ∃ f : OMA.S_mo_370188.PicP1 K →
      CommRing.Pic (Polynomial K) × CommRing.Pic (Polynomial K), Function.Injective f := by
    rintro ⟨f, hf⟩
    exact hT1_ne (hf (Subsingleton.elim _ _))
  refine ⟨hPicPoly, hPicLaur, ⟨e⟩, hT1_ne, hNoInj, ?_⟩
  intro X U₀ U₁ hcov F
  have hsep : Presheaf.IsSheaf (Opens.grothendieckTopology X) F →
      Function.Injective (fun s : F.obj (op ⊤) =>
        (F.map (homOfLE (le_top : U₀ ≤ ⊤)).op s, F.map (homOfLE (le_top : U₁ ≤ ⊤)).op s)) := by
    intro hF s₁ s₂ hpair
    have h0 : F.map (homOfLE (le_top : U₀ ≤ ⊤)).op s₁ =
        F.map (homOfLE (le_top : U₀ ≤ ⊤)).op s₂ := congrArg Prod.fst hpair
    have h1 : F.map (homOfLE (le_top : U₁ ≤ ⊤)).op s₁ =
        F.map (homOfLE (le_top : U₁ ≤ ⊤)).op s₂ := congrArg Prod.snd hpair
    let S : Sieve (⊤ : X.Opens) := Sieve.generate (Presieve.ofArrows
      (fun b : Bool => if b then U₀ else U₁) (fun _ => homOfLE le_top))
    have hS : S ∈ Opens.grothendieckTopology X ⊤ := by
      rw [Opens.mem_grothendieckTopology]
      intro x _
      have hx : x ∈ U₀ ⊔ U₁ := by rw [hcov]; trivial
      rcases hx with hx₀ | hx₁
      · exact ⟨U₀, homOfLE le_top, Sieve.le_generate _ U₀ _ (Presieve.ofArrows.mk true), hx₀⟩
      · exact ⟨U₁, homOfLE le_top, Sieve.le_generate _ U₁ _ (Presieve.ofArrows.mk false), hx₁⟩
    let mkP : ∀ {W : X.Opens}, F.obj (op W) → (F ⋙ coyoneda.obj (op PUnit)).obj (op W) :=
      fun s => TypeCat.ofHom (fun _ => s)
    let xFam : Presieve.FamilyOfElements (F ⋙ coyoneda.obj (op PUnit)) S.arrows :=
      fun _ f _ => mkP (F.map f.op s₁)
    have hcompat : xFam.Compatible := by
      intro _ _ _ g₁ g₂ f₁ f₂ _ _ heq
      apply ConcreteCategory.hom_ext
      intro ⟨⟩
      change (F.map f₁.op ≫ F.map g₁.op) s₁ = (F.map f₂.op ≫ F.map g₂.op) s₁
      rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, heq]
    have ham₁ : xFam.IsAmalgamation (mkP s₁) := fun _ _ _ => by
      apply ConcreteCategory.hom_ext; intro ⟨⟩; rfl
    have ham₂ : xFam.IsAmalgamation (mkP s₂) := fun V f hf => by
      obtain ⟨W, g, k, ⟨b⟩, rfl⟩ := hf
      apply ConcreteCategory.hom_ext; intro ⟨⟩
      cases b with
      | true =>
        change F.map (g ≫ homOfLE le_top).op s₂ = F.map (g ≫ homOfLE le_top).op s₁
        rw [op_comp, F.map_comp]
        exact congrArg (F.map g.op) h0.symm
      | false =>
        change F.map (g ≫ homOfLE le_top).op s₂ = F.map (g ≫ homOfLE le_top).op s₁
        rw [op_comp, F.map_comp]
        exact congrArg (F.map g.op) h1.symm
    have heq : (mkP s₁ : PUnit ⟶ F.obj (op ⊤)) = mkP s₂ :=
      (hF PUnit S hS xFam hcompat).unique ham₁ ham₂
    exact congrArg (fun φ : PUnit ⟶ F.obj (op ⊤) => φ PUnit.unit) heq
  refine ⟨hsep, ?_⟩
  rintro ⟨eTop⟩ ⟨e₀⟩ ⟨e₁⟩ hF
  have hinj := hsep hF
  exact hNoInj ⟨fun p => (e₀ (F.map (homOfLE le_top).op (eTop.symm p)),
    e₁ (F.map (homOfLE le_top).op (eTop.symm p))),
    fun p₁ p₂ hp => eTop.symm.injective (hinj (Prod.ext
      (e₀.injective (congrArg Prod.fst hp))
      (e₁.injective (congrArg Prod.snd hp))))⟩
