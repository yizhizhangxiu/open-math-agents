import OMAStatements.S_mo_218045
import Mathlib

namespace OMA.P_mo_218045

open OMA.S_mo_218045

private lemma qa_re_mul_ (a b : QuaternionAlgebra ℝ (-1) 0 (-1)) : (a * b).re = a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK := by
  rw [QuaternionAlgebra.re_mul]; ring
private lemma qa_imI_mul_ (a b : QuaternionAlgebra ℝ (-1) 0 (-1)) : (a * b).imI = a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ := by
  rw [QuaternionAlgebra.imI_mul]; ring
private lemma qa_imJ_mul_ (a b : QuaternionAlgebra ℝ (-1) 0 (-1)) : (a * b).imJ = a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI := by
  rw [QuaternionAlgebra.imJ_mul]; ring
private lemma qa_imK_mul_ (a b : QuaternionAlgebra ℝ (-1) 0 (-1)) : (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re := by
  rw [QuaternionAlgebra.imK_mul]; ring

private lemma q_re_mul (a b : H) : (a * b).re = a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK := qa_re_mul_ a b
private lemma q_imI_mul (a b : H) : (a * b).imI = a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ := qa_imI_mul_ a b
private lemma q_imJ_mul (a b : H) : (a * b).imJ = a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI := qa_imJ_mul_ a b
private lemma q_imK_mul (a b : H) : (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re := qa_imK_mul_ a b
private lemma q_re_star (a : H) : (star a).re = a.re := by simp
private lemma q_imI_star (a : H) : (star a).imI = -a.imI := by simp
private lemma q_imJ_star (a : H) : (star a).imJ = -a.imJ := by simp
private lemma q_imK_star (a : H) : (star a).imK = -a.imK := by simp
private lemma q_re_neg (a : H) : (-a).re = -a.re := rfl
private lemma q_imI_neg (a : H) : (-a).imI = -a.imI := rfl
private lemma q_imJ_neg (a : H) : (-a).imJ = -a.imJ := rfl
private lemma q_imK_neg (a : H) : (-a).imK = -a.imK := rfl
private lemma q_re_add (a b : H) : (a + b).re = a.re + b.re := rfl
private lemma q_imI_add (a b : H) : (a + b).imI = a.imI + b.imI := rfl
private lemma q_imJ_add (a b : H) : (a + b).imJ = a.imJ + b.imJ := rfl
private lemma q_imK_add (a b : H) : (a + b).imK = a.imK + b.imK := rfl
private lemma q_re_sub (a b : H) : (a - b).re = a.re - b.re := rfl
private lemma q_imI_sub (a b : H) : (a - b).imI = a.imI - b.imI := rfl
private lemma q_imJ_sub (a b : H) : (a - b).imJ = a.imJ - b.imJ := rfl
private lemma q_imK_sub (a b : H) : (a - b).imK = a.imK - b.imK := rfl
private lemma q_re_smul (r : ℝ) (a : H) : (r • a).re = r * a.re := rfl
private lemma q_imI_smul (r : ℝ) (a : H) : (r • a).imI = r * a.imI := rfl
private lemma q_imJ_smul (r : ℝ) (a : H) : (r • a).imJ = r * a.imJ := rfl
private lemma q_imK_smul (r : ℝ) (a : H) : (r • a).imK = r * a.imK := rfl
private lemma q_re_one : (1 : H).re = 1 := rfl
private lemma q_imI_one : (1 : H).imI = 0 := rfl
private lemma q_imJ_one : (1 : H).imJ = 0 := rfl
private lemma q_imK_one : (1 : H).imK = 0 := rfl
private lemma q_re_zero : (0 : H).re = 0 := rfl
private lemma q_imI_zero : (0 : H).imI = 0 := rfl
private lemma q_imJ_zero : (0 : H).imJ = 0 := rfl
private lemma q_imK_zero : (0 : H).imK = 0 := rfl

private lemma h_ext {a b : H} (h0 : a.re = b.re) (h1 : a.imI = b.imI) (h2 : a.imJ = b.imJ) (h3 : a.imK = b.imK) : a = b :=
  QuaternionAlgebra.ext h0 h1 h2 h3

private lemma h_star_mul (a b : H) : star (a * b) = star b * star a :=
  h_ext (by simp only [q_re_star, q_re_mul, q_imI_star, q_imJ_star, q_imK_star]; ring)
        (by simp only [q_imI_star, q_imI_mul, q_re_star, q_imJ_star, q_imK_star]; ring)
        (by simp only [q_imJ_star, q_imJ_mul, q_re_star, q_imI_star, q_imK_star]; ring)
        (by simp only [q_imK_star, q_imK_mul, q_re_star, q_imI_star, q_imJ_star]; ring)

private lemma h_star_star (a : H) : star (star a) = a :=
  h_ext (by simp [q_re_star]) (by simp [q_imI_star]) (by simp [q_imJ_star]) (by simp [q_imK_star])

private lemma h_star_add (a b : H) : star (a + b) = star a + star b :=
  h_ext (by simp) (by simp [q_imI_star, q_imI_add])
        (by simp [q_imJ_star, q_imJ_add]) (by simp [q_imK_star, q_imK_add])

private lemma h_star_smul (r : ℝ) (a : H) : star (r • a) = r • star a :=
  h_ext (by simp [q_re_star, q_re_smul]) (by simp [q_imI_star, q_imI_smul])
        (by simp [q_imJ_star, q_imJ_smul]) (by simp [q_imK_star, q_imK_smul])

private lemma h_star_neg (a : H) : star (-a) = -star a :=
  h_ext (by simp [q_re_star, q_re_neg]) (by simp [q_imI_star, q_imI_neg])
        (by simp [q_imJ_star, q_imJ_neg]) (by simp [q_imK_star, q_imK_neg])

private lemma h_mul_star (a : H) : a * star a = hNormSq a • (1 : H) :=
  h_ext (by simp [q_re_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_smul, q_re_one, hNormSq]; ring)
        (by simp [q_imI_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_imI_smul, q_imI_one]; ring)
        (by simp [q_imJ_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_imJ_smul, q_imJ_one]; ring)
        (by simp [q_imK_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_imK_smul, q_imK_one]; ring)

private lemma h_star_mul_self (a : H) : star a * a = hNormSq a • (1 : H) :=
  h_ext (by simp [q_re_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_smul, q_re_one, hNormSq]; ring)
        (by simp [q_imI_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_imI_smul, q_imI_one]; ring)
        (by simp [q_imJ_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_imJ_smul, q_imJ_one]; ring)
        (by simp [q_imK_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_imK_smul, q_imK_one]; ring)

private lemma h_star_eq (a : H) : star a = (2 * a.re) • (1 : H) - a :=
  h_ext (by simp [q_re_star, q_re_sub, q_re_smul, q_re_one]; ring)
        (by simp [q_imI_star, q_imI_sub, q_imI_smul, q_imI_one])
        (by simp [q_imJ_star, q_imJ_sub, q_imJ_smul, q_imJ_one])
        (by simp [q_imK_star, q_imK_sub, q_imK_smul, q_imK_one])

private lemma o_conj_conj (x : O) : oConj (oConj x) = x :=
  Prod.ext (h_star_star x.1) (neg_neg x.2)

private lemma o_conj_mul (x y : O) : oConj (oMul x y) = oMul (oConj y) (oConj x) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  apply Prod.ext
  · simp only [oConj, oMul, h_star_star, h_star_neg, neg_mul, mul_neg, sub_neg_eq_add]
    have hss : star (a * c - star d * b) = star c * star a - star b * d := by
      have hs : star (a * c - star d * b) = star (a * c) - star (star d * b) :=
        h_ext (by simp) (by simp [q_imI_star, q_imI_sub])
              (by simp [q_imJ_star, q_imJ_sub]) (by simp [q_imK_star, q_imK_sub])
      rw [hs, h_star_mul, h_star_mul, h_star_star]
    rw [hss]; abel
  · simp only [oConj, oMul, h_star_star, neg_mul, mul_neg]; abel

private lemma o_normSq_mul (x y : O) : oNormSq (oMul x y) = oNormSq x * oNormSq y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [oNormSq, hNormSq, oMul, q_re_sub, q_imI_sub, q_imJ_sub, q_imK_sub,
    q_re_add, q_imI_add, q_imJ_add, q_imK_add,
    q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul,
    q_re_star, q_imI_star, q_imJ_star, q_imK_star]; ring

private lemma o_normSq_conj (x : O) : oNormSq (oConj x) = oNormSq x := by
  rcases x with ⟨a, b⟩
  simp only [oNormSq, oConj, hNormSq, q_re_star, q_imI_star, q_imJ_star, q_imK_star,
    q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg]; ring

private lemma o_normSq_smul (r : ℝ) (x : O) : oNormSq (oSmul r x) = r ^ 2 * oNormSq x := by
  rcases x with ⟨a, b⟩
  simp only [oNormSq, oSmul, hNormSq, q_re_smul, q_imI_smul, q_imJ_smul, q_imK_smul]; ring

private lemma o_smul_mul_left (r : ℝ) (x y : O) : oMul (oSmul r x) y = oSmul r (oMul x y) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  apply Prod.ext <;> (simp only [oMul, oSmul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add])

private lemma o_smul_mul_right (r : ℝ) (x y : O) : oMul x (oSmul r y) = oSmul r (oMul x y) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  apply Prod.ext <;> (simp only [oMul, oSmul, mul_smul_comm, smul_mul_assoc, h_star_smul, smul_sub, smul_add])

private lemma o_re_mul_comm (x y : O) : oRe (oMul x y) = oRe (oMul y x) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [oRe, oMul, q_re_sub, q_re_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star]; ring

private lemma o_re_mul_assoc (x y z : O) : oRe (oMul (oMul x y) z) = oRe (oMul x (oMul y z)) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  simp only [oRe, oMul, q_re_sub, q_imI_sub, q_imJ_sub, q_imK_sub,
    q_re_add, q_imI_add, q_imJ_add, q_imK_add,
    q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul,
    q_re_star, q_imI_star, q_imJ_star, q_imK_star]; ring

private lemma o_re_cyc (x y z : O) : oRe (oMul (oMul x y) z) = oRe (oMul (oMul y z) x) := by
  rw [o_re_mul_assoc, o_re_mul_comm]

private lemma o_inner_mul_conj (x y : O) : oInner x y = oRe (oMul x (oConj y)) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [oInner, oRe, oMul, oConj, q_re_sub, q_re_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star,
    q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg]; ring

private lemma o_inner_self (x : O) : oInner x x = oNormSq x := by
  rcases x with ⟨a, b⟩; simp only [oInner, oNormSq, hNormSq]; ring

private lemma o_inner_sub_right (x y z : O) : oInner x (oSub y z) = oInner x y - oInner x z := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  simp only [oInner, oSub, q_re_sub, q_imI_sub, q_imJ_sub, q_imK_sub]; ring

private lemma o_inner_smul_right (r : ℝ) (x y : O) : oInner x (oSmul r y) = r * oInner x y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [oInner, oSmul, q_re_smul, q_imI_smul, q_imJ_smul, q_imK_smul]; ring

private lemma o_left_alt_conj (x y : O) : oMul (oConj x) (oMul x y) = oSmul (oNormSq x) y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  apply Prod.ext
  · exact h_ext
      (by simp only [oMul, oConj, oSmul, oNormSq, hNormSq, q_re_sub, q_re_add, q_re_mul,
        q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg,
        q_re_smul, q_imI_sub, q_imJ_sub, q_imK_sub, q_imI_add, q_imJ_add, q_imK_add,
        q_imI_mul, q_imJ_mul, q_imK_mul]; ring)
      (by simp only [oMul, oConj, oSmul, oNormSq, hNormSq, q_re_sub, q_re_add, q_re_mul,
        q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg,
        q_imI_smul, q_imI_sub, q_imJ_sub, q_imK_sub, q_imI_add, q_imJ_add, q_imK_add,
        q_imI_mul, q_imJ_mul, q_imK_mul]; ring)
      (by simp only [oMul, oConj, oSmul, oNormSq, hNormSq, q_re_sub, q_re_add, q_re_mul,
        q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg,
        q_imJ_smul, q_imI_sub, q_imJ_sub, q_imK_sub, q_imI_add, q_imJ_add, q_imK_add,
        q_imI_mul, q_imJ_mul, q_imK_mul]; ring)
      (by simp only [oMul, oConj, oSmul, oNormSq, hNormSq, q_re_sub, q_re_add, q_re_mul,
        q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg,
        q_imK_smul, q_imI_sub, q_imJ_sub, q_imK_sub, q_imI_add, q_imJ_add, q_imK_add,
        q_imI_mul, q_imJ_mul, q_imK_mul]; ring)
  · exact h_ext
      (by simp only [oMul, oConj, oSmul, oNormSq, hNormSq, q_re_sub, q_re_add, q_re_mul,
        q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg,
        q_re_smul, q_imI_sub, q_imJ_sub, q_imK_sub, q_imI_add, q_imJ_add, q_imK_add,
        q_imI_mul, q_imJ_mul, q_imK_mul]; ring)
      (by simp only [oMul, oConj, oSmul, oNormSq, hNormSq, q_re_sub, q_re_add, q_re_mul,
        q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg,
        q_imI_smul, q_imI_sub, q_imJ_sub, q_imK_sub, q_imI_add, q_imJ_add, q_imK_add,
        q_imI_mul, q_imJ_mul, q_imK_mul]; ring)
      (by simp only [oMul, oConj, oSmul, oNormSq, hNormSq, q_re_sub, q_re_add, q_re_mul,
        q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg,
        q_imJ_smul, q_imI_sub, q_imJ_sub, q_imK_sub, q_imI_add, q_imJ_add, q_imK_add,
        q_imI_mul, q_imJ_mul, q_imK_mul]; ring)
      (by simp only [oMul, oConj, oSmul, oNormSq, hNormSq, q_re_sub, q_re_add, q_re_mul,
        q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg,
        q_imK_smul, q_imI_sub, q_imJ_sub, q_imK_sub, q_imI_add, q_imJ_add, q_imK_add,
        q_imI_mul, q_imJ_mul, q_imK_mul]; ring)

private lemma o_right_alt_conj (x y : O) : oMul (oMul x (oConj y)) y = oSmul (oNormSq y) x := by
  have h := congrArg oConj (o_left_alt_conj y (oConj x))
  rw [o_conj_mul, o_conj_mul, o_conj_conj, o_conj_conj] at h
  have hs : ∀ (r : ℝ) (w : O), oConj (oSmul r w) = oSmul r (oConj w) := fun r ⟨a, b⟩ =>
    Prod.ext (h_star_smul r a) (by simp [oConj, oSmul, smul_neg])
  rw [hs, o_conj_conj] at h
  exact h

private lemma o_inner_aut_props (q : H) (hq : hNormSq q = 1) :
    (∀ x y : O, oInnerAut q (oMul x y) = oMul (oInnerAut q x) (oInnerAut q y)) ∧
    (∀ x : O, oNormSq (oInnerAut q x) = oNormSq x) ∧
    (∀ x : O, oRe (oInnerAut q x) = oRe x) := by
  have hu : q * star q = 1 := by rw [h_mul_star, hq, one_smul]
  have hs : star q * q = 1 := by rw [h_star_mul_self, hq, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩
    apply Prod.ext
    · simp only [oInnerAut, oMul, mul_sub, sub_mul, h_star_mul, h_star_star]
      congr 1
      · calc q * (a * c) * star q = q * a * (star q * q) * c * star q := by rw [hs]; simp [mul_assoc]
          _ = q * a * star q * (q * c * star q) := by simp only [mul_assoc]
      · calc q * (star d * b) * star q = q * (star d * (1 * (b * star q))) := by simp only [mul_assoc, one_mul]
          _ = q * (star d * ((star q * q) * (b * star q))) := by rw [hs]
          _ = q * (star d * star q) * (q * b * star q) := by simp only [mul_assoc]
    · simp only [oInnerAut, oMul, mul_add, add_mul, h_star_mul, h_star_star]
      congr 1
      · calc q * (d * a) * star q = q * (d * (1 * (a * star q))) := by simp only [mul_assoc, one_mul]
          _ = q * (d * ((star q * q) * (a * star q))) := by rw [hs]
          _ = q * d * star q * (q * a * star q) := by simp only [mul_assoc]
      · calc q * (b * star c) * star q = q * (b * (1 * (star c * star q))) := by simp only [mul_assoc, one_mul]
          _ = q * (b * ((star q * q) * (star c * star q))) := by rw [hs]
          _ = q * b * star q * (q * (star c * star q)) := by simp only [mul_assoc]
  · rintro ⟨a, b⟩
    have hn : ∀ w : H, hNormSq (q * w * star q) = hNormSq w := fun w => by
      have hm : ∀ x y : H, hNormSq (x * y) = hNormSq x * hNormSq y := fun x y => by
        simp only [hNormSq, q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul]; ring
      have hst : hNormSq (star q) = hNormSq q := by
        simp only [hNormSq, q_re_star, q_imI_star, q_imJ_star, q_imK_star]; ring
      rw [hm, hm, hst, hq]; ring
    simp only [oNormSq, oInnerAut, hn]
  · rintro ⟨a, b⟩
    simp only [oRe, oInnerAut]
    have hc : (q * a * star q).re = a.re := by
      have hcomm : ∀ x y : H, (x * y).re = (y * x).re := fun x y => by simp only [q_re_mul]; ring
      rw [hcomm (q * a) (star q), ← mul_assoc, hs, one_mul]
    rw [hc]

private lemma o_finrank : Module.finrank ℝ O = 8 := by
  let e : O ≃ₗ[ℝ] (Fin 8 → ℝ) :=
    { toFun := fun ⟨a, b⟩ => ![a.re, a.imI, a.imJ, a.imK, b.re, b.imI, b.imJ, b.imK]
      invFun := fun v => (⟨v 0, v 1, v 2, v 3⟩, ⟨v 4, v 5, v 6, v 7⟩)
      left_inv := fun ⟨a, b⟩ => Prod.ext (h_ext rfl rfl rfl rfl) (h_ext rfl rfl rfl rfl)
      right_inv := fun v => by funext i; fin_cases i <;> rfl
      map_add' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by funext i; fin_cases i <;> rfl
      map_smul' := fun r ⟨a, b⟩ => by funext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma h_finrank : Module.finrank ℝ H = 4 := by
  let e : H ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun a => ![a.re, a.imI, a.imJ, a.imK]
      invFun := fun v => ⟨v 0, v 1, v 2, v 3⟩
      left_inv := fun a => h_ext rfl rfl rfl rfl
      right_inv := fun v => by funext i; fin_cases i <;> rfl
      map_add' := fun a b => by funext i; fin_cases i <;> rfl
      map_smul' := fun r a => by funext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma j27_finrank : Module.finrank ℝ J27 = 27 := by
  simp only [J27, O, Module.finrank_prod, Module.finrank_self, h_finrank]

private lemma f56_finrank : Module.finrank ℝ F56 = 56 := by
  simp only [F56, J27, O, Module.finrank_prod, Module.finrank_self, h_finrank]

private lemma jTrace_jAdj (X : J27) : jTrace X (jAdj X) = 3 * detJ X := by
  rcases X with ⟨⟨α, β, γ⟩, ⟨u, v, w⟩⟩
  simp only [jTrace, jAdj, detJ, o_inner_sub_right, o_inner_smul_right, o_inner_self]
  simp only [o_inner_mul_conj, o_conj_mul, o_conj_conj]
  rw [← o_re_mul_assoc, ← o_re_mul_assoc, ← o_re_mul_assoc, o_re_cyc u v w, o_re_cyc v w u]
  ring

private lemma jAdj_smul (t : ℝ) (X : J27) : jAdj (jSmul t X) = jSmul (t ^ 2) (jAdj X) := by
  rcases X with ⟨⟨α, β, γ⟩, ⟨u, v, w⟩⟩
  have hconj_s : ∀ (r : ℝ) (x : O), oConj (oSmul r x) = oSmul r (oConj x) := fun r ⟨a, b⟩ =>
    Prod.ext (h_star_smul r a) (by simp [oConj, oSmul, smul_neg])
  have hsub_s : ∀ (r : ℝ) (x y : O), oSub (oSmul r x) (oSmul r y) = oSmul r (oSub x y) := fun r ⟨a, b⟩ ⟨c, d⟩ =>
    Prod.ext (by simp [oSub, oSmul, smul_sub]) (by simp [oSub, oSmul, smul_sub])
  have hss : ∀ (r s : ℝ) (x : O), oSmul r (oSmul s x) = oSmul (r * s) x := fun r s ⟨a, b⟩ =>
    Prod.ext (smul_smul r s a) (smul_smul r s b)
  apply Prod.ext
  · simp only [jAdj, jSmul, o_normSq_smul]; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · have hmul_sq : ∀ (a : ℝ) (x : O), oSmul (t * a * t) x = oSmul (t ^ 2 * a) x := fun a x => by
      congr 1; ring
    have hcomp : ∀ (x y : O) (a : ℝ),
        oSub (oSmul (t ^ 2) x) (oSmul (t ^ 2 * a) y) = oSmul (t ^ 2) (oSub x (oSmul a y)) :=
      fun x y a => by rw [← hss (t ^ 2) a y, hsub_s]
    simp only [jAdj, jSmul, hconj_s, o_smul_mul_left, o_smul_mul_right, hss, ← sq, hmul_sq, hcomp]

private lemma detJ_smul (t : ℝ) (X : J27) : detJ (jSmul t X) = t ^ 3 * detJ X := by
  rcases X with ⟨⟨α, β, γ⟩, ⟨u, v, w⟩⟩
  have hre_s : ∀ (r : ℝ) (x : O), oRe (oSmul r x) = r * oRe x := fun r ⟨a, b⟩ => rfl
  simp only [detJ, jSmul, o_normSq_smul, o_smul_mul_left, o_smul_mul_right, hre_s]
  ring

private lemma jTrace_smul_left (t : ℝ) (X Y : J27) : jTrace (jSmul t X) Y = t * jTrace X Y := by
  rcases X with ⟨⟨a1, b1, c1⟩, ⟨u1, v1, w1⟩⟩; rcases Y with ⟨⟨a2, b2, c2⟩, ⟨u2, v2, w2⟩⟩
  have hi : ∀ x y : O, oInner (oSmul t x) y = t * oInner x y := fun ⟨p, q⟩ ⟨r, s⟩ => by
    simp only [oInner, oSmul, q_re_smul, q_imI_smul, q_imJ_smul, q_imK_smul]; ring
  simp only [jTrace, jSmul, hi]; ring

private lemma jTrace_smul_right (t : ℝ) (X Y : J27) : jTrace X (jSmul t Y) = t * jTrace X Y := by
  rcases X with ⟨⟨a1, b1, c1⟩, ⟨u1, v1, w1⟩⟩; rcases Y with ⟨⟨a2, b2, c2⟩, ⟨u2, v2, w2⟩⟩
  simp only [jTrace, jSmul, o_inner_smul_right]; ring

private lemma jTrace_comm (X Y : J27) : jTrace X Y = jTrace Y X := by
  rcases X with ⟨⟨a1, b1, c1⟩, ⟨u1, v1, w1⟩⟩; rcases Y with ⟨⟨a2, b2, c2⟩, ⟨u2, v2, w2⟩⟩
  have hi : ∀ x y : O, oInner x y = oInner y x := fun ⟨p, q⟩ ⟨r, s⟩ => by simp only [oInner]; ring
  simp only [jTrace, hi]; ring

end OMA.P_mo_218045

open OMA.P_mo_218045 OMA.S_mo_218045 in
theorem OMA.solution : type_of% @OMA.S_mo_218045.main := by
  refine ⟨⟨j27_finrank, f56_finrank, by omega, by omega, by omega⟩,
    detJ_smul, jTrace_jAdj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X h0
    have h := jTrace_jAdj X
    rw [h0] at h
    have hz : jTrace X ((0, 0, 0), ((0, 0), (0, 0), (0, 0))) = 0 := by
      rcases X with ⟨⟨a, b, c⟩, ⟨u, v, w⟩⟩
      simp [jTrace, oInner, q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero]
    rw [hz] at h; linarith
  · intro l1 l2 l3 ⟨⟨α, β, γ⟩, ⟨u, v, w⟩⟩ hprod
    have hre_s : ∀ (r : ℝ) (x : O), oRe (oSmul r x) = r * oRe x := fun r ⟨a, b⟩ => rfl
    simp only [detJ, sl3Diag, o_normSq_smul, o_smul_mul_left, o_smul_mul_right, hre_s]
    have hp : (l1 * l2 * l3) ^ 2 = 1 := by rw [hprod]; ring
    linear_combination (α * β * γ - α * oNormSq u - β * oNormSq v - γ * oNormSq w + 2 * oRe (oMul (oMul w u) v)) * hp
  · rintro ⟨⟨α, β, γ⟩, ⟨u, v, w⟩⟩
    simp only [detJ, jCycle]
    rw [o_re_cyc u v w, o_re_cyc v w u]; ring
  · intro q ⟨⟨α, β, γ⟩, ⟨u, v, w⟩⟩ hq
    obtain ⟨hm, hn, hr⟩ := o_inner_aut_props q hq
    simp only [detJ, jAut, hn, ← hm, hr]
  · intro a b
    have hsub0 : ∀ x : O, oSub x x = (0, 0) := fun ⟨p, q⟩ => Prod.ext (sub_self p) (sub_self q)
    have h1 : oMul (oConj (oMul a (oConj b))) (oConj (oConj a)) = oSmul (oNormSq a) b := by
      rw [o_conj_mul, o_conj_conj, o_conj_conj, o_right_alt_conj]
    have h2 : oMul (oConj b) (oConj (oMul a (oConj b))) = oSmul (oNormSq b) (oConj a) := by
      rw [o_conj_mul, o_conj_conj, o_left_alt_conj]
    have h3 : oMul (oConj (oConj a)) (oConj b) = oSmul 1 (oMul a (oConj b)) := by
      rw [o_conj_conj]; rcases oMul a (oConj b) with ⟨p, q⟩; exact Prod.ext (by simp [oSmul]) (by simp [oSmul])
    have hadj : jAdj (op2Chart a b) = ((0, 0, 0), ((0, 0), (0, 0), (0, 0))) := by
      simp only [jAdj, op2Chart, o_normSq_conj, o_normSq_mul, mul_one, one_mul, sub_self,
        h1, h2, h3, hsub0]
    refine ⟨hadj, ?_⟩
    have h := jTrace_jAdj (op2Chart a b)
    rw [hadj] at h
    have hz : jTrace (op2Chart a b) ((0, 0, 0), ((0, 0), (0, 0), (0, 0))) = 0 := by
      simp [jTrace, op2Chart, oInner, q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero]
    rw [hz] at h; linarith
  · intro t ⟨a, b, X, Y⟩
    simp only [cartanQ, fSmul, jTrace_smul_left, jTrace_smul_right, detJ_smul, jAdj_smul]; ring
  · rintro ⟨a, b, X, Y⟩ ⟨a', b', X', Y'⟩
    refine ⟨?_, ?_⟩
    · simp only [fOmega, fSymp, jNeg, jTrace_smul_left, jTrace_smul_right]; ring
    · simp only [cartanQ, fSymp, jNeg, jTrace_smul_right, detJ_smul, jAdj_smul]
      rw [jTrace_comm Y X, jTrace_comm (jAdj Y) (jAdj X)]; ring
  · intro t ⟨a, b, X, Y⟩ ht
    simp only [cartanQ, fTorus, jTrace_smul_left, jTrace_smul_right, detJ_smul, jAdj_smul]
    field_simp [ht]
  · refine ⟨?_, fun a b => ?_⟩
    · simp [cartanQ, jTrace, detJ, jAdj, oInner, oNormSq, oRe, oMul, oConj, oSub, oSmul, hNormSq,
        q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero]
    · simp [cartanQ, jTrace, detJ, jAdj, oInner, oNormSq, oRe, oMul, oConj, oSub, oSmul, hNormSq,
        q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero]
