import OMAStatements.S_mo_304639
import Mathlib

namespace OMA.P_mo_304639

open OMA.S_mo_304639

lemma dehn_val (v : ℤ × ℤ) (i j : Fin 2) : dehn v i j =
    match i.val, j.val with
    | 0, 0 => 1 - v.1 * v.2 | 0, 1 => v.1 ^ 2 | 1, 0 => -(v.2 ^ 2) | _, _ => 1 + v.1 * v.2 := by
  fin_cases i <;> fin_cases j <;> rfl

lemma dehn_equiv (g : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) (hg : g.det = 1) :
    dehn (act2 g v) * g = g * dehn v := by
  rw [Matrix.det_fin_two] at hg
  apply Matrix.ext; intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, dehn_val, act2]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one];
     first
     | linear_combination (-(g 0 0 * v.1 + g 0 1 * v.2) * v.2) * hg
     | linear_combination ((g 0 0 * v.1 + g 0 1 * v.2) * v.1) * hg
     | linear_combination (-(g 1 0 * v.1 + g 1 1 * v.2) * v.2) * hg
     | linear_combination ((g 1 0 * v.1 + g 1 1 * v.2) * v.1) * hg)

lemma act2_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (x : ℤ × ℤ) :
    act2 (M * N) x = act2 M (act2 N x) := by
  apply Prod.ext <;>
    (simp only [act2, Matrix.mul_apply, Fin.sum_univ_two]; ring)

lemma gcd_of_sl2 (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = 1) (v : ℤ × ℤ) :
    Int.gcd (act2 M v).1 (act2 M v).2 = Int.gcd v.1 v.2 := by
  have hdvd : ∀ (N : Matrix (Fin 2) (Fin 2) ℤ) (w : ℤ × ℤ),
      (Int.gcd w.1 w.2 : ℤ) ∣ (Int.gcd (act2 N w).1 (act2 N w).2 : ℤ) := fun N w => by
    have h1 : (Int.gcd w.1 w.2 : ℤ) ∣ w.1 := Int.gcd_dvd_left w.1 w.2
    have h2 : (Int.gcd w.1 w.2 : ℤ) ∣ w.2 := Int.gcd_dvd_right w.1 w.2
    exact Int.natCast_dvd_natCast.mpr (Int.dvd_gcd (dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _))
                      (dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)))
  let Minv : Matrix (Fin 2) (Fin 2) ℤ := ![![M 1 1, -M 0 1], ![-M 1 0, M 0 0]]
  have hinv : Minv * M = 1 := by
    rw [Matrix.det_fin_two] at hM
    have hm : ∀ i j : Fin 2, Minv i j = match i.val, j.val with
        | 0, 0 => M 1 1 | 0, 1 => -M 0 1 | 1, 0 => -M 1 0 | _, _ => M 0 0 := fun i j => by
      fin_cases i <;> fin_cases j <;> rfl
    apply Matrix.ext; intro i j
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, hm]
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte,
         zero_ne_one, one_ne_zero];
       first | exact (by linarith) | ring)
  have hback : act2 Minv (act2 M v) = v := by
    rw [← act2_mul, hinv]; apply Prod.ext <;> simp [act2]
  have hd1 := hdvd M v
  have hd2 := hdvd Minv (act2 M v)
  rw [hback] at hd2
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hd2) (Int.natCast_dvd_natCast.mp hd1)

end OMA.P_mo_304639

open OMA.P_mo_304639 OMA.S_mo_304639 in
theorem OMA.solution : type_of% @OMA.S_mo_304639.main := by
  have hdet : ∀ v : ℤ × ℤ, (dehn v).det = 1 := fun v => by
    rw [Matrix.det_fin_two]; simp only [dehn_val, Fin.isValue, Fin.val_zero, Fin.val_one]; ring
  have heq : ∀ u v : ℤ × ℤ, dehn (hurwitz u v).1 * dehn (hurwitz u v).2 = dehn u * dehn v := by
    intro u v
    simp only [hurwitz]
    have h1 := dehn_equiv (dehn u) v (hdet u)
    have h2 : dehn (act2 (dehn u) v) * dehn u = dehn u * dehn v := h1
    exact h2
  refine ⟨?_, ?_, dehn_equiv, heq, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    refine ⟨hdet v,
      by simp [dehn, Matrix.trace, Matrix.diag, Fin.sum_univ_two],
      by apply Matrix.ext; intro i j
         simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply,
           Fin.sum_univ_two, dehn_val]
         fin_cases i <;> fin_cases j <;>
           (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte,
              zero_ne_one, one_ne_zero]; ring),
      by apply Prod.ext <;> (simp [dehn, act2]; ring)⟩
  · intro v x y
    exact ⟨by apply Prod.ext <;> (simp only [dehn_val, act2, symp, Fin.isValue, Fin.val_zero, Fin.val_one]; ring),
           by simp only [dehn_val, act2, symp, Fin.isValue, Fin.val_zero, Fin.val_one]; ring⟩
  · intro u v hv
    simp only [hurwitz, isPrim] at hv ⊢
    rw [gcd_of_sl2 (dehn u) (hdet u) v, hv]
  · rintro ⟨u, v, w⟩
    simp only [sigma1, sigma2, hurwitz]
    have hbraid : act2 (dehn (act2 (dehn u) v)) (act2 (dehn u) w) = act2 (dehn u) (act2 (dehn v) w) := by
      rw [← act2_mul, dehn_equiv (dehn u) v (hdet u), act2_mul]
    rw [hbraid]
  · have h3 : (dehn e1 * dehn e2) ^ 3 = -(1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> decide
    have h6 : (dehn e1 * dehn e2) ^ 6 = 1 := by
      rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, h3]; simp
    have h12 : (dehn e1 * dehn e2) ^ 12 = 1 := by
      rw [show (12 : ℕ) = 6 * 2 by rfl, pow_mul, h6]; simp
    exact ⟨h3, h6, h12⟩
  · refine ⟨by decide, ?_, ?_⟩
    · intro v hv
      have hmem : v = e1 ∨ v = e2 := by
        simp only [k3Cycles, List.mem_flatten, List.mem_replicate] at hv
        rcases hv with ⟨l, ⟨_, rfl⟩, hl⟩
        simpa using hl
      rcases hmem with rfl | rfl <;> simp [isPrim, e1, e2]
    · have hpair : ∀ (l : List (ℤ × ℤ)),
          monoProd ([e1, e2] ++ l) = (dehn e1 * dehn e2) * monoProd l := fun l => by
        simp [monoProd, Matrix.mul_assoc]
      have hrep : ∀ n : ℕ, monoProd (List.replicate n [e1, e2]).flatten = (dehn e1 * dehn e2) ^ n := by
        intro n; induction n with
        | zero => simp [monoProd]
        | succ k ih =>
          rw [List.replicate_succ, List.flatten_cons, hpair, ih, pow_succ']
      rw [k3Cycles, hrep 12]
      have h3 : (dehn e1 * dehn e2) ^ 3 = -(1 : Matrix (Fin 2) (Fin 2) ℤ) := by
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide
      rw [show (12 : ℕ) = 3 * 4 by rfl, pow_mul, h3, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
        neg_one_sq, one_pow]
  · intro u v x
    simp only [hurwitz]
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨b, a - b * symp u v, ?_⟩
      apply Prod.ext <;> (simp only [dehn_val, act2, symp, Fin.isValue, Fin.val_zero, Fin.val_one]; ring)
    · rintro ⟨c, d, rfl⟩
      refine ⟨d + c * symp u v, c, ?_⟩
      apply Prod.ext <;> (simp only [dehn_val, act2, symp, Fin.isValue, Fin.val_zero, Fin.val_one]; ring)
