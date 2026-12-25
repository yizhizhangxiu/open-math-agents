import OMAStatements.S_mo_481073
import Mathlib

open scoped TensorProduct
open OMA.S_mo_481073

namespace OMA481073

lemma bott_sq : bottEl ^ 2 = 0 := by
  unfold bottEl Hclass
  rw [show (Ideal.Quotient.mk (Ideal.span {(Polynomial.X - 1 : Polynomial ℤ) ^ 2}) Polynomial.X - 1) =
      Ideal.Quotient.mk _ (Polynomial.X - 1) from by rw [map_sub, map_one], ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

lemma k0s2_equiv :
    ∃ (e : K0S2 ≃+* DualNumber ℤ), e Hclass = 1 + DualNumber.eps ∧ e bottEl = DualNumber.eps := by
  let ev : Polynomial ℤ →+* DualNumber ℤ :=
    Polynomial.eval₂RingHom (TrivSqZeroExt.inlHom ℤ ℤ) (1 + DualNumber.eps)
  have hev_X : ev Polynomial.X = 1 + DualNumber.eps := by
    change Polynomial.eval₂ (TrivSqZeroExt.inlHom ℤ ℤ) (1 + DualNumber.eps) Polynomial.X = _
    exact Polynomial.eval₂_X _ _
  have hker : Ideal.span {(Polynomial.X - 1 : Polynomial ℤ) ^ 2} ≤ RingHom.ker ev := by
    rw [Ideal.span_le]
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, map_sub, map_one, hev_X, add_sub_cancel_left,
      pow_two, DualNumber.eps_mul_eps]
  let fwd : K0S2 →+* DualNumber ℤ := Ideal.Quotient.lift _ ev hker
  have hb_mul : bottEl * bottEl = 0 := by rw [← pow_two]; exact bott_sq
  let inv : DualNumber ℤ →+* K0S2 :=
    { toFun := fun d => (d.fst : K0S2) + d.snd • bottEl
      map_one' := by
        change ((1 : ℤ) : K0S2) + (0 : ℤ) • bottEl = 1
        simp
      map_mul' := fun d₁ d₂ => by
        have hfst : (d₁ * d₂).fst = d₁.fst * d₂.fst := rfl
        have hsnd : (d₁ * d₂).snd = d₁.fst * d₂.snd + d₁.snd * d₂.fst := by
          change d₁.fst • d₂.snd + MulOpposite.op d₂.fst • d₁.snd = _
          simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        rw [hfst, hsnd]
        push_cast
        have h1 : (d₁.fst : K0S2) * (d₂.snd • bottEl) = (d₁.fst * d₂.snd) • bottEl := by
          rw [zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring
        have h2 : (d₁.snd • bottEl) * (d₂.fst : K0S2) = (d₁.snd * d₂.fst) • bottEl := by
          rw [zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring
        have h3 : (d₁.snd • bottEl) * (d₂.snd • bottEl) = 0 := by
          rw [smul_mul_assoc, mul_smul_comm, hb_mul, smul_zero, smul_zero]
        rw [add_mul, mul_add, mul_add, h1, h2, h3, add_zero, add_zsmul]
        abel
      map_zero' := by
        change ((0 : ℤ) : K0S2) + (0 : ℤ) • bottEl = 0
        simp
      map_add' := fun d₁ d₂ => by
        change ((d₁.fst + d₂.fst : ℤ) : K0S2) + (d₁.snd + d₂.snd) • bottEl = _
        push_cast
        rw [add_zsmul]
        abel }
  have hfwd_H : fwd Hclass = 1 + DualNumber.eps := hev_X
  have hfwd_b : fwd bottEl = DualNumber.eps := by
    change fwd (Hclass - 1) = DualNumber.eps
    rw [map_sub, map_one, hfwd_H, add_sub_cancel_left]
  have hinv_eps : inv DualNumber.eps = bottEl := by
    change ((0 : ℤ) : K0S2) + (1 : ℤ) • bottEl = bottEl
    simp
  have hleft : Function.LeftInverse inv fwd := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hcomp : inv.comp ev = Ideal.Quotient.mk (Ideal.span {(Polynomial.X - 1 : Polynomial ℤ) ^ 2}) := by
      apply Polynomial.ringHom_ext
      · intro z
        rw [RingHom.comp_apply, show ev (Polynomial.C z) = TrivSqZeroExt.inl z from Polynomial.eval₂_C _ _]
        change ((z : ℤ) : K0S2) + (0 : ℤ) • bottEl = Ideal.Quotient.mk _ (Polynomial.C z)
        simp
      · change inv (ev Polynomial.X) = Hclass
        rw [hev_X, map_add, map_one, hinv_eps, bottEl, add_sub_cancel]
    exact DFunLike.congr_fun hcomp p
  have hright : Function.RightInverse inv fwd := by
    intro d
    change fwd ((d.fst : K0S2) + d.snd • bottEl) = d
    rw [map_add, map_intCast, map_zsmul, hfwd_b]
    apply TrivSqZeroExt.ext
    · change d.fst + d.snd * 0 = d.fst; ring
    · change 0 + d.snd * 1 = d.snd; ring
  exact ⟨RingEquiv.ofBijective fwd ⟨hleft.injective, hright.surjective⟩, hfwd_H, hfwd_b⟩

lemma H_pow (n : ℕ) : Hclass ^ n = 1 + n • bottEl := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hH : Hclass = 1 + bottEl := by unfold bottEl; abel
    have hbb : bottEl * bottEl = 0 := by rw [← pow_two]; exact bott_sq
    rw [pow_succ, ih, hH]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, hbb, smul_zero, add_zero, succ_nsmul]
    abel

lemma H_inv : Hclass * (1 - bottEl) = 1 := by
  have hH : Hclass = 1 + bottEl := by unfold bottEl; abel
  rw [hH, show (1 + bottEl) * (1 - bottEl) = 1 - bottEl ^ 2 from by ring, bott_sq, sub_zero]

lemma ker_rank_char :
    (∀ x : K0S2, rankHom x = 0 ↔ ∃ n : ℤ, x = n • bottEl) ∧
    (∀ (x : K0S2) (n₁ n₂ : ℤ), n₁ • bottEl = n₂ • bottEl → n₁ = n₂) := by
  obtain ⟨e, heH, heb⟩ := k0s2_equiv
  have hrank : ∀ x : K0S2, rankHom x = (e x).fst := fun x => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hcomp : (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom.comp e.toRingHom = rankHom := by
      apply Ideal.Quotient.ringHom_ext
      apply Polynomial.ringHom_ext
      · intro z
        change (e (Ideal.Quotient.mk _ (Polynomial.C z))).fst = (Polynomial.C z).eval 1
        simp
      · change (e Hclass).fst = (Polynomial.X : Polynomial ℤ).eval 1
        rw [heH, Polynomial.eval_X]
        change (1 : ℤ) + 0 = 1; ring
    exact (DFunLike.congr_fun hcomp (Ideal.Quotient.mk _ p)).symm
  refine ⟨fun x => ⟨fun hx => ?_, fun ⟨n, hn⟩ => ?_⟩, fun _ n₁ n₂ h => ?_⟩
  · refine ⟨(e x).snd, e.injective ?_⟩
    rw [map_zsmul, heb]
    rw [hrank] at hx
    apply TrivSqZeroExt.ext
    · rw [hx]; change 0 = (e x).snd * 0; ring
    · change (e x).snd = (e x).snd * 1; ring
  · rw [hn, hrank, map_zsmul, heb]; change n * 0 = 0; ring
  · have := congrArg (fun y => (e y).snd) h
    rw [map_zsmul, map_zsmul, heb] at this
    change n₁ * 1 = n₂ * 1 at this
    linarith

lemma tensor_bott (M : Type u) [AddCommGroup M] :
    Nonempty (M ≃ₗ[ℤ] TensorProduct ℤ M (LinearMap.ker rankHom.toAddMonoidHom.toIntLinearMap)) := by
  obtain ⟨hker, hinj⟩ := ker_rank_char
  let K := LinearMap.ker rankHom.toAddMonoidHom.toIntLinearMap
  have hb_mem : bottEl ∈ K := by
    change rankHom bottEl = 0
    exact (hker bottEl).mpr ⟨1, by simp⟩
  let bK : K := ⟨bottEl, hb_mem⟩
  let c : K → ℤ := fun k => ((hker k.1).mp k.2).choose
  have hc : ∀ k : K, k.1 = c k • bottEl := fun k => ((hker k.1).mp k.2).choose_spec
  let coord : K →ₗ[ℤ] ℤ :=
    { toFun := c
      map_add' := fun x y => hinj 0 _ _ (by
        have h1 : x.1 + y.1 = c (x + y) • bottEl := hc (x + y)
        rw [← h1, hc x, hc y, add_zsmul])
      map_smul' := fun r x => hinj 0 _ _ (by
        have h1 : r • x.1 = c (r • x) • bottEl := hc (r • x)
        rw [← h1, hc x, ← mul_zsmul]; rfl) }
  have hcoord_spec : ∀ k : K, coord k • bK = k := fun k => Subtype.ext (hc k).symm
  have hcoord_b : coord bK = 1 := hinj 0 _ _ (by
    have h1 : bottEl = c bK • bottEl := hc bK
    rw [show coord bK = c bK from rfl, ← h1, one_zsmul])
  let fwd : M →ₗ[ℤ] TensorProduct ℤ M K :=
    { toFun := fun m => m ⊗ₜ[ℤ] bK
      map_add' := fun x y => TensorProduct.add_tmul x y bK
      map_smul' := fun r x => TensorProduct.smul_tmul' r x bK }
  let inv : TensorProduct ℤ M K →ₗ[ℤ] M :=
    TensorProduct.lift {
      toFun := fun m =>
        { toFun := fun k => coord k • m
          map_add' := fun x y => by rw [map_add, add_zsmul]
          map_smul' := fun r x => by rw [map_smul, smul_eq_mul, mul_zsmul]; rfl }
      map_add' := fun x y => by ext k; exact zsmul_add x y (coord k)
      map_smul' := fun r x => by
        ext k; change coord k • (r • x) = r • (coord k • x); exact smul_comm _ _ _ }
  refine ⟨LinearEquiv.ofLinearMap fwd inv ?_ ?_⟩
  · apply TensorProduct.ext'; intro m k
    change (coord k • m) ⊗ₜ[ℤ] bK = m ⊗ₜ[ℤ] k
    rw [TensorProduct.smul_tmul, hcoord_spec k]
  · ext m
    change coord bK • m = m
    rw [hcoord_b, one_zsmul]

lemma periodic_shift :
    ∃ (shift : LaurentPolynomial ℤ ≃+ LaurentPolynomial ℤ),
      (∀ x, shift x = x * LaurentPolynomial.T 1) ∧
      (∀ x, shift.symm x = x * LaurentPolynomial.T (-1)) := by
  let shift : LaurentPolynomial ℤ ≃+ LaurentPolynomial ℤ :=
    { toFun := fun x => x * LaurentPolynomial.T 1
      invFun := fun x => x * LaurentPolynomial.T (-1)
      left_inv := fun x => by
        dsimp only; rw [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
      right_inv := fun x => by
        dsimp only; rw [mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, mul_one]
      map_add' := fun x y => add_mul x y _ }
  exact ⟨shift, fun _ => rfl, fun _ => rfl⟩

lemma groth_props_ext (M : Type u) [AddCommMonoid M] :
    ∃ (gM : AddCommGroup (Groth M)) (ι : @AddMonoidHom M (Groth M) _ gM.toAddZero),
      (∀ m : M, ι m = Quotient.mk (grothSetoid M) (m, 0)) ∧
      (∀ p : M × M, Quotient.mk (grothSetoid M) p = gM.add (ι p.1) (gM.neg (ι p.2))) ∧
      (∀ (G : Type u) [AddCommGroup G] (f : M →+ G),
        ∃! Φ : @AddMonoidHom (Groth M) G gM.toAddZero _, ∀ m : M, Φ (ι m) = f m) ∧
      ((∀ a b c : M, a + c = b + c → a = b) → Function.Injective ι) := by
  let s := grothSetoid M
  let qZero : Groth M := Quotient.mk s (0, 0)
  let qAdd : Groth M → Groth M → Groth M :=
    Quotient.map₂ (fun p q => (p.1 + q.1, p.2 + q.2)) fun p₁ p₂ ⟨e₁, h₁⟩ q₁ q₂ ⟨e₂, h₂⟩ =>
      ⟨e₁ + e₂, by
        calc (p₁.1 + q₁.1) + (p₂.2 + q₂.2) + (e₁ + e₂)
            = (p₁.1 + p₂.2 + e₁) + (q₁.1 + q₂.2 + e₂) := by abel
          _ = (p₁.2 + p₂.1 + e₁) + (q₁.2 + q₂.1 + e₂) := by rw [h₁, h₂]
          _ = (p₁.2 + q₁.2) + (p₂.1 + q₂.1) + (e₁ + e₂) := by abel⟩
  let qNeg : Groth M → Groth M :=
    Quotient.map (fun p => (p.2, p.1)) fun p₁ p₂ ⟨e, h⟩ =>
      ⟨e, by simpa [add_comm] using h.symm⟩
  letI : Zero (Groth M) := ⟨qZero⟩
  letI : Add (Groth M) := ⟨qAdd⟩
  letI : Neg (Groth M) := ⟨qNeg⟩
  let gM : AddCommGroup (Groth M) :=
    { zero := qZero
      add := qAdd
      neg := qNeg
      nsmul := nsmulRec
      zsmul := zsmulRec
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      add_assoc := fun a b c => by
        induction a using Quotient.inductionOn with | h p =>
        induction b using Quotient.inductionOn with | h q =>
        induction c using Quotient.inductionOn with | h r =>
        exact Quotient.sound ⟨0, by simp only [add_zero]; abel⟩
      zero_add := fun a => by
        induction a using Quotient.inductionOn with | h p =>
        exact Quotient.sound ⟨0, by simp only [zero_add, add_zero]; abel⟩
      add_zero := fun a => by
        induction a using Quotient.inductionOn with | h p =>
        exact Quotient.sound ⟨0, by simp only [zero_add, add_zero]; abel⟩
      add_comm := fun a b => by
        induction a using Quotient.inductionOn with | h p =>
        induction b using Quotient.inductionOn with | h q =>
        exact Quotient.sound ⟨0, by simp only [add_zero]; abel⟩
      neg_add_cancel := fun a => by
        induction a using Quotient.inductionOn with | h p =>
        exact Quotient.sound ⟨0, by simp only [zero_add, add_zero]; abel⟩ }
  letI : AddCommGroup (Groth M) := gM
  let ι : M →+ Groth M :=
    { toFun := fun m => Quotient.mk s (m, 0)
      map_zero' := rfl
      map_add' := fun a b => Quotient.sound ⟨0, by simp only [zero_add, add_zero]⟩ }
  refine ⟨gM, ι, fun _ => rfl, fun p => Quotient.sound ⟨0, by simp only [add_zero]; abel⟩, fun G _ f => ?_, fun hcancel a b hab => ?_⟩
  · let Φfun : Groth M → G :=
      Quotient.lift (fun p => f p.1 - f p.2) fun p q ⟨e, h⟩ => by
        have hf := congrArg f h
        simp only [map_add] at hf
        have hsub : (f p.1 - f p.2) - (f q.1 - f q.2) =
            (f p.1 + f q.2 + f e) - (f p.2 + f q.1 + f e) := by abel
        exact sub_eq_zero.mp (by rw [hsub, hf, sub_self])
    let Φ : Groth M →+ G :=
      { toFun := Φfun
        map_zero' := by change f 0 - f 0 = 0; simp
        map_add' := fun a b => by
          induction a using Quotient.inductionOn with | h p =>
          induction b using Quotient.inductionOn with | h q =>
          change f (p.1 + q.1) - f (p.2 + q.2) = (f p.1 - f p.2) + (f q.1 - f q.2)
          rw [map_add, map_add]; abel }
    refine ⟨Φ, fun m => by change f m - f 0 = f m; simp, fun Φ' hΦ' => ?_⟩
    apply AddMonoidHom.ext; intro a
    induction a using Quotient.inductionOn with | h p =>
    have hsplit : Quotient.mk s p = ι p.1 + (-ι p.2) :=
      Quotient.sound ⟨0, by simp only [zero_add, add_zero]; abel⟩
    change Φ' (Quotient.mk s p) = f p.1 - f p.2
    rw [hsplit, map_add, map_neg, hΦ' p.1, hΦ' p.2, sub_eq_add_neg]
  · obtain ⟨e, he⟩ := Quotient.exact hab
    simp only [add_zero, zero_add] at he
    exact hcancel a b e he

lemma groth_props (M : Type u) [AddCommMonoid M] :
    ∃ (gM : AddCommGroup (Groth M)) (ι : @AddMonoidHom M (Groth M) _ gM.toAddZero),
      (∀ m : M, ι m = Quotient.mk (grothSetoid M) (m, 0)) ∧
      (∀ (G : Type u) [AddCommGroup G] (f : M →+ G),
        ∃! Φ : @AddMonoidHom (Groth M) G gM.toAddZero _, ∀ m : M, Φ (ι m) = f m) ∧
      ((∀ a b c : M, a + c = b + c → a = b) → Function.Injective ι) := by
  obtain ⟨gM, ι, h1, _, h2, h3⟩ := groth_props_ext M
  exact ⟨gM, ι, h1, h2, h3⟩

lemma groth_nat :
    ∃ (gN : AddCommGroup (Groth.{0} ℕ)) (eN : @AddEquiv (Groth.{0} ℕ) ℤ gN.toAdd _),
      ∀ n : ℕ, eN (Quotient.mk (grothSetoid.{0} ℕ) (n, 0)) = n := by
  obtain ⟨gN, ι, hι, hsplit0, huniv, _⟩ := groth_props_ext ℕ
  letI : AddCommGroup (Groth.{0} ℕ) := gN
  let mkN : ℕ × ℕ → Groth.{0} ℕ := Quotient.mk (grothSetoid.{0} ℕ)
  let f : ℕ →+ ℤ := Nat.castAddMonoidHom ℤ
  obtain ⟨Φ, hΦ, _⟩ := huniv ℤ f
  let ψ : ℤ → Groth.{0} ℕ := fun z =>
    if 0 ≤ z then mkN (z.toNat, 0) else mkN (0, (-z).toNat)
  have hΦ_mk : ∀ p : ℕ × ℕ, Φ (mkN p) = (p.1 : ℤ) - p.2 := fun p => by
    have hsplit : mkN p = ι p.1 + (-ι p.2) := hsplit0 p
    rw [hsplit, map_add, map_neg, hΦ p.1, hΦ p.2, sub_eq_add_neg]; rfl
  let eN : Groth.{0} ℕ ≃+ ℤ :=
    { toFun := Φ
      invFun := ψ
      map_add' := Φ.map_add'
      left_inv := fun a => by
        induction a using Quotient.inductionOn with | h p =>
        change ψ (Φ (mkN p)) = mkN p
        rw [hΦ_mk p]
        dsimp only [ψ]
        split_ifs with h
        · exact Quotient.sound ⟨0, by omega⟩
        · exact Quotient.sound ⟨0, by omega⟩
      right_inv := fun z => by
        change Φ (ψ z) = z
        dsimp only [ψ]
        split_ifs with h
        · rw [hΦ_mk]; omega
        · rw [hΦ_mk]; omega }
  exact ⟨gN, eN, fun n => by rw [← hι n]; exact hΦ n⟩

end OMA481073

theorem OMA.solution : type_of% @OMA.S_mo_481073.main :=
  ⟨OMA481073.k0s2_equiv, OMA481073.bott_sq, OMA481073.H_pow, OMA481073.H_inv,
   (OMA481073.ker_rank_char).1, (OMA481073.ker_rank_char).2,
   OMA481073.tensor_bott, OMA481073.periodic_shift,
   OMA481073.groth_props, OMA481073.groth_nat⟩
