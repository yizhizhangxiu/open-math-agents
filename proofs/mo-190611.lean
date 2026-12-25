import OMAStatements.S_mo_190611
import Mathlib

open OMA.S_mo_190611

namespace OMA190611

lemma bdeg_add_two (n : ℕ) : bdeg (n + 2) = bdeg n := by
  unfold bdeg
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, add_zero]

lemma cast_add_eq {α : ZMod 2 → Type u} (inst : ∀ p, AddCommGroup (α p))
    {p q : ZMod 2} (h : p = q) (x y : α p) :
    letI := inst q; letI := inst p
    cast (congrArg α h) (x + y) = cast (congrArg α h) x + cast (congrArg α h) y := by
  subst h; rfl

lemma cast_smul_eq {K : Type*} [CommRing K] {α : ZMod 2 → Type u}
    (instA : ∀ p, AddCommGroup (α p)) (instM : ∀ p, Module K (α p))
    {p q : ZMod 2} (h : p = q) (r : K) (x : α p) :
    letI := instM q; letI := instM p
    cast (congrArg α h) (r • x) = r • cast (congrArg α h) x := by
  subst h; rfl

lemma cast_zero_eq {α : ZMod 2 → Type u} (inst : ∀ p, AddCommGroup (α p))
    {p q : ZMod 2} (h : p = q) :
    letI := inst q; letI := inst p
    cast (congrArg α h) (0 : α p) = (0 : α q) := by
  subst h; rfl

lemma skew_gen {G : Z2CommAlg.{u} R} (c : R) {d₁ d₂ : ZMod 2} (hd : d₁ = d₂)
    {p q : ZMod 2} (x : G.A (p + q + d₁)) (y : G.A (q + p + d₁))
    (h1 : letI := G.instMod (p + q + d₁)
      x = (if (p + d₁) * (q + d₁) = 0 then (-1 : R) else 1) • cast (congrArg G.A (by ring)) y) :
    letI := G.instMod (p + q + d₂); letI := G.instMod (q + p + d₂)
    c • cast (congrArg G.A (by rw [hd])) x =
      (if (p + d₂) * (q + d₂) = 0 then (-1 : R) else 1) •
        cast (congrArg G.A (show q + p + d₂ = p + q + d₂ by ring))
          (c • cast (congrArg G.A (by rw [hd])) y) := by
  subst hd
  letI := G.instMod (p + q + d₁); letI := G.instMod (q + p + d₁)
  simp only [cast_eq]
  calc c • x
      = c • ((if (p + d₁) * (q + d₁) = 0 then (-1 : R) else 1) •
          cast (congrArg G.A (show q + p + d₁ = p + q + d₁ by ring)) y) :=
        congrArg (c • ·) h1
    _ = (if (p + d₁) * (q + d₁) = 0 then (-1 : R) else 1) •
          (c • cast (congrArg G.A (show q + p + d₁ = p + q + d₁ by ring)) y) :=
        smul_comm _ _ _
    _ = (if (p + d₁) * (q + d₁) = 0 then (-1 : R) else 1) •
          cast (congrArg G.A (show q + p + d₁ = p + q + d₁ by ring)) (c • y) := by
        rw [cast_smul_eq G.instACG G.instMod (show q + p + d₁ = p + q + d₁ by ring)]

lemma jacobi_gen {G : Z2CommAlg.{u} R} (c : R) {d₁ d₂ : ZMod 2} (hd : d₁ = d₂)
    {p q r : ZMod 2} (a : G.A p) (b : G.A q) (d : G.A r)
    (br' : ∀ {s t : ZMod 2}, G.A s → G.A t → G.A (s + t + d₁))
    (hsm : ∀ {s t : ZMod 2} (k : R) (u : G.A s) (v : G.A t),
      letI := G.instMod t; letI := G.instMod (s + t + d₁); br' u (k • v) = k • br' u v)
    (hJ : letI := G.instACG (p + q + r + d₁ + d₁); letI := G.instMod (p + q + r + d₁ + d₁)
      (if (p + d₁) * (r + d₁) = 0 then (1 : R) else -1) •
          cast (congrArg G.A (show p + (q + r + d₁) + d₁ = p + q + r + d₁ + d₁ by ring)) (br' a (br' b d)) +
        (if (q + d₁) * (p + d₁) = 0 then (1 : R) else -1) •
          cast (congrArg G.A (show q + (r + p + d₁) + d₁ = p + q + r + d₁ + d₁ by ring)) (br' b (br' d a)) +
        (if (r + d₁) * (q + d₁) = 0 then (1 : R) else -1) •
          cast (congrArg G.A (show r + (p + q + d₁) + d₁ = p + q + r + d₁ + d₁ by ring)) (br' d (br' a b)) = 0) :
    letI := G.instACG (p + q + r + d₂ + d₂); letI := G.instMod (p + q + r + d₂ + d₂)
    letI := G.instMod (p + (q + r + d₂) + d₂); letI := G.instMod (q + r + d₂)
    letI := G.instMod (q + (r + p + d₂) + d₂); letI := G.instMod (r + p + d₂)
    letI := G.instMod (r + (p + q + d₂) + d₂); letI := G.instMod (p + q + d₂)
    (if (p + d₂) * (r + d₂) = 0 then (1 : R) else -1) •
        cast (congrArg G.A (show p + (q + r + d₂) + d₂ = p + q + r + d₂ + d₂ by ring))
          (c • cast (congrArg G.A (by rw [hd])) (br' a (c • cast (congrArg G.A (by rw [hd])) (br' b d)))) +
      (if (q + d₂) * (p + d₂) = 0 then (1 : R) else -1) •
        cast (congrArg G.A (show q + (r + p + d₂) + d₂ = p + q + r + d₂ + d₂ by ring))
          (c • cast (congrArg G.A (by rw [hd])) (br' b (c • cast (congrArg G.A (by rw [hd])) (br' d a)))) +
      (if (r + d₂) * (q + d₂) = 0 then (1 : R) else -1) •
        cast (congrArg G.A (show r + (p + q + d₂) + d₂ = p + q + r + d₂ + d₂ by ring))
          (c • cast (congrArg G.A (by rw [hd])) (br' d (c • cast (congrArg G.A (by rw [hd])) (br' a b)))) = 0 := by
  subst hd
  letI := G.instACG (p + q + r + d₁ + d₁); letI := G.instMod (p + q + r + d₁ + d₁)
  letI := G.instMod (p + (q + r + d₁) + d₁); letI := G.instMod (q + r + d₁)
  letI := G.instMod (q + (r + p + d₁) + d₁); letI := G.instMod (r + p + d₁)
  letI := G.instMod (r + (p + q + d₁) + d₁); letI := G.instMod (p + q + d₁)
  have h1 : ∀ {x y z : ZMod 2} (u : G.A x) (v : G.A y) (w : G.A z)
      (he : x + (y + z + d₁) + d₁ = p + q + r + d₁ + d₁),
      letI := G.instMod (x + (y + z + d₁) + d₁); letI := G.instMod (y + z + d₁)
      cast (congrArg G.A he) (c • br' u (c • br' v w)) =
        (c * c) • cast (congrArg G.A he) (br' u (br' v w)) := by
    intro x y z u v w he
    letI := G.instMod (x + (y + z + d₁) + d₁); letI := G.instMod (y + z + d₁)
    rw [hsm, cast_smul_eq G.instACG G.instMod he, cast_smul_eq G.instACG G.instMod he, mul_smul]
  simp only [cast_eq]
  rw [h1 a b d (by ring), h1 b d a (by ring), h1 d a b (by ring)]
  rw [smul_comm _ (c * c), smul_comm _ (c * c), smul_comm _ (c * c)]
  rw [← smul_add, ← smul_add, hJ, smul_zero]

lemma leibniz_gen {G : Z2CommAlg.{u} R} (c : R) {d₁ d₂ : ZMod 2} (hd : d₁ = d₂)
    {p q r : ZMod 2} (a : G.A p) (b : G.A q) (d : G.A r)
    (br_bd : G.A (p + (q + r) + d₁)) (br_ab : G.A (p + q + d₁)) (br_ad : G.A (p + r + d₁))
    (hL : letI := G.instACG (p + (q + r) + d₁); letI := G.instMod (p + (q + r) + d₁)
      br_bd = cast (congrArg G.A (show p + q + d₁ + r = p + (q + r) + d₁ by ring)) (G.mul br_ab d) +
        (if (p + d₁) * q = 0 then (1 : R) else -1) •
          cast (congrArg G.A (show q + (p + r + d₁) = p + (q + r) + d₁ by ring)) (G.mul b br_ad)) :
    letI := G.instACG (p + (q + r) + d₂); letI := G.instMod (p + (q + r) + d₂)
    letI := G.instMod (p + q + d₂); letI := G.instMod (p + r + d₂)
    c • cast (congrArg G.A (by rw [hd])) br_bd =
      cast (congrArg G.A (show p + q + d₂ + r = p + (q + r) + d₂ by ring))
          (G.mul (c • cast (congrArg G.A (by rw [hd])) br_ab) d) +
        (if (p + d₂) * q = 0 then (1 : R) else -1) •
          cast (congrArg G.A (show q + (p + r + d₂) = p + (q + r) + d₂ by ring))
            (G.mul b (c • cast (congrArg G.A (by rw [hd])) br_ad)) := by
  subst hd
  letI := G.instACG (p + (q + r) + d₁); letI := G.instMod (p + (q + r) + d₁)
  letI := G.instMod (p + q + d₁); letI := G.instMod (p + r + d₁)
  letI := G.instMod (p + q + d₁ + r); letI := G.instMod (q + (p + r + d₁))
  simp only [cast_eq]
  rw [hL, smul_add, smul_comm c, G.smul_mul, G.mul_smul,
    cast_smul_eq G.instACG G.instMod (show p + q + d₁ + r = p + (q + r) + d₁ by ring),
    cast_smul_eq G.instACG G.instMod (show q + (p + r + d₁) = p + (q + r) + d₁ by ring)]

noncomputable def scaleStr {n m : ℕ} (hdeg : bdeg n = bdeg m) (G : Z2CommAlg.{u} R)
    (c : R) (P : ShiftedPoissonStr n G) : ShiftedPoissonStr m G where
  br := fun {p q} a b =>
    letI := G.instMod (p + q + bdeg m)
    c • cast (congrArg G.A (by rw [hdeg])) (P.br a b)
  br_add_right := fun {p q} a b c' => by
    letI := G.instACG q; letI := G.instACG (p + q + bdeg m)
    letI := G.instMod (p + q + bdeg m); letI := G.instACG (p + q + bdeg n)
    rw [P.br_add_right, cast_add_eq G.instACG (by rw [hdeg]), smul_add]
  br_add_left := fun {p q} a b c' => by
    letI := G.instACG p; letI := G.instACG (p + q + bdeg m)
    letI := G.instMod (p + q + bdeg m); letI := G.instACG (p + q + bdeg n)
    rw [P.br_add_left, cast_add_eq G.instACG (by rw [hdeg]), smul_add]
  br_smul_right := fun {p q} r a b => by
    letI := G.instACG q; letI := G.instMod q
    letI := G.instACG (p + q + bdeg m); letI := G.instMod (p + q + bdeg m)
    letI := G.instACG (p + q + bdeg n); letI := G.instMod (p + q + bdeg n)
    rw [P.br_smul_right, cast_smul_eq G.instACG G.instMod (by rw [hdeg]), smul_comm]
  br_smul_left := fun {p q} r a b => by
    letI := G.instACG p; letI := G.instMod p
    letI := G.instACG (p + q + bdeg m); letI := G.instMod (p + q + bdeg m)
    letI := G.instACG (p + q + bdeg n); letI := G.instMod (p + q + bdeg n)
    rw [P.br_smul_left, cast_smul_eq G.instACG G.instMod (by rw [hdeg]), smul_comm]
  skew := fun {p q} a b => skew_gen c hdeg (P.br a b) (P.br b a) (P.skew a b)
  jacobi := fun {p q r} a b d =>
    jacobi_gen c hdeg a b d (fun u v => P.br u v) (fun k u v => P.br_smul_right k u v) (P.jacobi a b d)
  leibniz := fun {p q r} a b d =>
    leibniz_gen c hdeg a b d (P.br a (G.mul b d)) (P.br a b) (P.br a d) (P.leibniz a b d)

lemma scaleStr_inv {n m : ℕ} (hdeg : bdeg n = bdeg m) (G : Z2CommAlg.{u} R)
    (c1 c2 : R) (hc : c2 * c1 = 1) (P : ShiftedPoissonStr n G) :
    scaleStr hdeg.symm G c2 (scaleStr hdeg G c1 P) = P := by
  have hbr : ∀ {p q : ZMod 2} (a : G.A p) (b : G.A q),
      (scaleStr hdeg.symm G c2 (scaleStr hdeg G c1 P)).br a b = P.br a b := fun {p q} a b => by
    letI := G.instACG (p + q + bdeg n); letI := G.instMod (p + q + bdeg n)
    letI := G.instACG (p + q + bdeg m); letI := G.instMod (p + q + bdeg m)
    change c2 • cast (congrArg G.A (by rw [hdeg.symm]))
        (c1 • cast (congrArg G.A (by rw [hdeg])) (P.br a b)) = P.br a b
    rw [cast_smul_eq G.instACG G.instMod (by rw [hdeg.symm]), ← mul_smul, hc, one_smul,
      cast_cast, cast_eq]
  cases P
  dsimp only [scaleStr] at hbr ⊢
  congr 1
  funext p q a b
  exact hbr a b

lemma equiv_and_func (n : ℕ) (G : Z2CommAlg.{u} R) :
    ∃ e : ShiftedPoissonStr n G ≃ ShiftedPoissonStr (n + 2) G,
      (∀ P {p q} (a : G.A p) (b : G.A q),
        letI := G.instACG (p + q + bdeg (n + 2)); letI := G.instMod (p + q + bdeg (n + 2))
        (e P).br a b = μ • cast (by rw [show bdeg n = bdeg (n + 2) from (bdeg_add_two n).symm]) (P.br a b)) ∧
      (∀ P {p q} (a : G.A p) (b : G.A q),
        letI := G.instACG (p + q + bdeg n); letI := G.instMod (p + q + bdeg n)
        (e.symm P).br a b = μinv • cast (by rw [bdeg_add_two n]) (P.br a b)) ∧
      (∀ (G' : Z2CommAlg.{u} R) (P : ShiftedPoissonStr n G) (P' : ShiftedPoissonStr n G')
          (Q' : ShiftedPoissonStr (n + 2) G') (f : ∀ p : ZMod 2, G.A p → G'.A p),
        (∀ {p q} (a : G'.A p) (b : G'.A q),
          letI := G'.instMod (p + q + bdeg (n + 2))
          Q'.br a b = μ • cast (congrArg G'.A (show p + q + bdeg n = p + q + bdeg (n + 2) by
            unfold bdeg; push_cast; rw [show (2 : ZMod 2) = 0 from rfl, add_zero])) (P'.br a b)) →
        (∀ {p} (r : R) (a : G.A p), letI := G.instMod p; letI := G'.instMod p; f p (r • a) = r • f p a) →
        ((∀ {p q} (a : G.A p) (b : G.A q), f (p + q + bdeg n) (P.br a b) = P'.br (f p a) (f q b)) ↔
         (∀ {p q} (a : G.A p) (b : G.A q), f (p + q + bdeg (n + 2)) ((e P).br a b) = Q'.br (f p a) (f q b)))) := by
  have h1 : μ * μinv = 1 := by
    unfold μ μinv; rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have h2 : μinv * μ = 1 := by
    unfold μ μinv; rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  have hdeg : bdeg n = bdeg (n + 2) := (bdeg_add_two n).symm
  let e : ShiftedPoissonStr n G ≃ ShiftedPoissonStr (n + 2) G :=
    { toFun := scaleStr hdeg G μ
      invFun := scaleStr hdeg.symm G μinv
      left_inv := scaleStr_inv hdeg G μ μinv h2
      right_inv := scaleStr_inv hdeg.symm G μinv μ h1 }
  refine ⟨e, fun P {p q} a b => ?_, fun P {p q} a b => ?_, ?_⟩
  · letI := G.instMod (p + q + bdeg (n + 2))
    change μ • cast _ (P.br a b) = μ • cast _ (P.br a b); rfl
  · letI := G.instMod (p + q + bdeg n)
    change μinv • cast _ (P.br a b) = μinv • cast _ (P.br a b); rfl
  intro G' P P' Q' f hQ' hlin
  constructor
  · intro hf p q a b
    letI := G.instMod (p + q + bdeg (n + 2))
    letI := G'.instMod (p + q + bdeg (n + 2))
    letI := G.instMod (p + q + bdeg n)
    letI := G'.instMod (p + q + bdeg n)
    change f (p + q + bdeg (n + 2)) (μ • cast _ (P.br a b)) = Q'.br (f p a) (f q b)
    rw [hlin μ, hQ' (f p a) (f q b)]
    congr 1
    have hcast : ∀ {s t : ZMod 2} (h : s = t) (x : G.A s) (y : G'.A s),
        f s x = y → f t (cast (congrArg G.A h) x) = cast (congrArg G'.A h) y := by
      intro s t h x y hxy; subst h; exact hxy
    exact hcast (by rw [hdeg]) (P.br a b) (P'.br (f p a) (f q b)) (hf a b)
  · intro hf p q a b
    letI := G.instMod (p + q + bdeg (n + 2))
    letI := G'.instMod (p + q + bdeg (n + 2))
    letI := G.instMod (p + q + bdeg n)
    letI := G'.instMod (p + q + bdeg n)
    have hstep := hf a b
    change f (p + q + bdeg (n + 2)) (μ • cast _ (P.br a b)) = Q'.br (f p a) (f q b) at hstep
    rw [hlin μ, hQ' (f p a) (f q b)] at hstep
    have hsmul := congrArg (fun z => μinv • z) hstep
    rw [← mul_smul, ← mul_smul, h2, one_smul, one_smul] at hsmul
    have hcast : ∀ {s t : ZMod 2} (h : s = t) (x : G.A s) (y : G'.A s),
        f t (cast (congrArg G.A h) x) = cast (congrArg G'.A h) y → f s x = y := by
      intro s t h x y hxy; subst h; exact hxy
    exact hcast (by rw [hdeg]) (P.br a b) (P'.br (f p a) (f q b)) hsmul

lemma poly_obstruction :
    ∃ (G₀ : Z2CommAlg.{0} (Polynomial ℚ)) (P₀ : ShiftedPoissonStr.{0} 1 G₀),
      ∀ Q : ShiftedPoissonStr.{0} 1 G₀,
        ¬ ∀ {p q} (a : G₀.A p) (b : G₀.A q),
          letI := G₀.instMod (p + q + bdeg 1); P₀.br a b = (Polynomial.X : Polynomial ℚ) • Q.br a b := by
  let K0 := Polynomial ℚ
  let A0 := MvPolynomial (Fin 2) K0
  let G₀ : Z2CommAlg.{0} K0 :=
    { A := fun _ => A0
      instACG := fun _ => inferInstance
      instMod := fun _ => inferInstance
      mul := fun {p q} a b => if p = 0 ∧ q = 0 then a * b else 0
      one := 1
      mul_add := fun {p q} a b c => by
        by_cases h : p = 0 ∧ q = 0 <;> simp [h, mul_add]
      add_mul := fun {p q} a b c => by
        by_cases h : p = 0 ∧ q = 0 <;> simp [h, add_mul]
      smul_mul := fun {p q} r a b => by
        by_cases h : p = 0 ∧ q = 0 <;> simp [h]
      mul_smul := fun {p q} r a b => by
        by_cases h : p = 0 ∧ q = 0 <;> simp [h]
      mul_comm := fun {p q} a b => by
        by_cases h : p = 0 ∧ q = 0
        · rcases h with ⟨rfl, rfl⟩; simp [mul_comm]
        · have h' : ¬(q = 0 ∧ p = 0) := fun ⟨hq, hp⟩ => h ⟨hp, hq⟩
          simp [h, h'] }
  let br0 : A0 → A0 → A0 := fun f g =>
    MvPolynomial.pderiv 0 f * MvPolynomial.pderiv 1 g -
      MvPolynomial.pderiv 1 f * MvPolynomial.pderiv 0 g
  have hdeg1 : bdeg 1 = 0 := by unfold bdeg; simp
  have hcomm : ∀ (i j : Fin 2) (f : A0),
      MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
        MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
    intro i j f
    induction f using MvPolynomial.induction_on with
    | C s => simp
    | add u v hu hv => simp [hu, hv]
    | mul_X u k hu =>
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add,
        hu, MvPolynomial.pderiv_X]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> ring
  let P₀ : ShiftedPoissonStr.{0} 1 G₀ :=
    { br := fun {p q} a b => if p = 0 ∧ q = 0 then br0 a b else 0
      br_add_right := fun {p q} a b c => by
        by_cases h : p = 0 ∧ q = 0
        · rw [if_pos h, if_pos h, if_pos h]; dsimp only [br0]; rw [map_add, map_add]; ring
        · simp [h]
      br_add_left := fun {p q} a b c => by
        by_cases h : p = 0 ∧ q = 0
        · rw [if_pos h, if_pos h, if_pos h]; dsimp only [br0]; rw [map_add, map_add]; ring
        · simp [h]
      br_smul_right := fun {p q} r a b => by
        by_cases h : p = 0 ∧ q = 0
        · rw [if_pos h, if_pos h]; dsimp only [br0]
          rw [Derivation.map_smul, Derivation.map_smul, mul_smul_comm, mul_smul_comm, smul_sub]
        · simp [h]
      br_smul_left := fun {p q} r a b => by
        by_cases h : p = 0 ∧ q = 0
        · rw [if_pos h, if_pos h]; dsimp only [br0]
          rw [Derivation.map_smul, Derivation.map_smul, smul_mul_assoc, smul_mul_assoc, smul_sub]
        · simp [h]
      skew := fun {p q} a b => by
        by_cases h : p = 0 ∧ q = 0
        · rcases h with ⟨rfl, rfl⟩
          simp only [hdeg1, and_self, ite_true, add_zero, zero_mul, neg_one_smul, br0, cast_eq]; ring
        · have h' : ¬(q = 0 ∧ p = 0) := fun ⟨hq, hp⟩ => h ⟨hp, hq⟩
          simp [h, h']
      jacobi := fun {p q r} a b c => by
        by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> by_cases hr : r = 0
        · subst hp; subst hq; subst hr
          simp only [hdeg1, and_self, ite_true, add_zero, zero_mul, one_smul, cast_eq,
            br0, map_sub, Derivation.leibniz, smul_eq_mul, hcomm 0 1]
          ring
        · simp [hp, hq, hr, hdeg1, br0]
        · simp [hp, hq, hr, hdeg1, br0]
        · simp [hp, hq, hr, hdeg1, br0]
        · simp [hp, hq, hr, hdeg1, br0]
        · simp [hp, hq, hr, hdeg1, br0]
        · simp [hp, hq, hr, hdeg1, br0]
        · simp [hp, hq, hr, hdeg1, br0]
      leibniz := fun {p q r} a b c => by
        by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> by_cases hr : r = 0
        · subst hp; subst hq; subst hr
          simp only [hdeg1, and_self, ite_true, add_zero, zero_mul, one_smul, cast_eq,
            G₀, br0, Derivation.leibniz, smul_eq_mul]
          ring
        · simp [hp, hq, hr, hdeg1, G₀, br0]
        · simp [hp, hq, hr, hdeg1, G₀, br0]
        · simp [hp, hq, hr, hdeg1, G₀, br0]
        · simp [hp, hq, hr, hdeg1, G₀, br0]
        · simp [hp, hq, hr, hdeg1, G₀, br0]
        · simp [hp, hq, hr, hdeg1, G₀, br0]
        · simp [hp, hq, hr, hdeg1, G₀, br0] }
  refine ⟨G₀, P₀, fun Q hQ => ?_⟩
  let x0 : G₀.A 0 := MvPolynomial.X 0
  let x1 : G₀.A 0 := MvPolynomial.X 1
  have hval : (br0 (MvPolynomial.X 0) (MvPolynomial.X 1) : A0) =
      (Polynomial.X : K0) • (Q.br x0 x1 : A0) := by
    simpa [P₀, x0, x1] using hQ x0 x1
  have hbr01 : br0 (MvPolynomial.X 0) (MvPolynomial.X 1) = (1 : A0) := by
    dsimp only [br0]
    rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      MvPolynomial.pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    ring
  rw [hbr01] at hval
  have hev := congrArg (fun f : A0 => MvPolynomial.constantCoeff f) hval
  have h1eq : (1 : K0) = Polynomial.X * MvPolynomial.constantCoeff (Q.br x0 x1 : A0) := by
    rw [Algebra.smul_def, map_mul,
      show algebraMap K0 A0 (Polynomial.X : K0) = MvPolynomial.C (Polynomial.X : K0) from rfl,
      MvPolynomial.constantCoeff_C, map_one] at hev
    exact hev
  have hev0 := congrArg (Polynomial.eval 0) h1eq
  rw [Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at hev0
  exact one_ne_zero hev0

end OMA190611

theorem OMA.solution : type_of% @OMA.S_mo_190611.main :=
  ⟨OMA190611.bdeg_add_two, OMA190611.equiv_and_func, OMA190611.poly_obstruction⟩
