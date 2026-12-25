import OMAStatements.S_mo_258460

open OMA.S_mo_258460
open BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_258460.main := by
  intro n hn A lam hs hz hc hmin
  let B (x y : Fin n → ℝ) := ∑ i, ∑ j, x i * A i j * y j
  have sym (x y : Fin n → ℝ) : B x y = B y x := by
    unfold B
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j i]
    ring
  have row (x y : Fin n → ℝ) : B x y = ∑ i, x i * (A.mulVec y) i := by
    unfold B
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have eig (x y : Fin n → ℝ) (l : ℝ) (h : A.mulVec y = l • y) :
      B x y = l * ∑ i, x i * y i := by
    rw [row, h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change x i * (l * y i) = _
    ring
  have term (u : Fin n → ℝ) (i j : Fin n) :
      |u i| * A i j * |u j| ≤ u i * A i j * u j := by
    by_cases h : i = j
    · subst j
      calc
        _ = A i i * |u i| ^ 2 := by ring
        _ = A i i * u i ^ 2 := by rw [sq_abs]
        _ = u i * A i i * u i := by ring
        _ ≤ u i * A i i * u i := le_rfl
    · have hh := mul_le_mul_of_nonpos_left (le_abs_self (u i * u j)) (hz i j h)
      rw [abs_mul] at hh
      calc
        |u i| * A i j * |u j| = A i j * (|u i| * |u j|) := by ring
        _ ≤ A i j * (u i * u j) := hh
        _ = u i * A i j * u j := by ring
  have kato (u : Fin n → ℝ) : B (fun i => |u i|) (fun i => |u i|) ≤ B u u :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => term u i j
  have pos (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (hv0 : v ≠ 0)
      (he : A.mulVec v = lam • v) : ∀ i, 0 < v i := by
    have step (i j : Fin n) (hij : A i j < 0) (hi : v i = 0) : v j = 0 := by
      have hr : ∑ k, A i k * v k = 0 := by
        have hh := congrFun he i
        change (∑ k, A i k * v k) = lam * v i at hh
        simpa [hi] using hh
      have hnon (k : Fin n) : A i k * v k ≤ 0 := by
        by_cases hk : i = k
        · subst k
          simp [hi]
        · exact mul_nonpos_of_nonpos_of_nonneg (hz i k hk) (hv k)
      have hj : 0 ≤ A i j * v j := by
        have hb := Finset.single_le_sum (s := Finset.univ)
          (f := fun k => -(A i k * v k)) (fun k _ => neg_nonneg.mpr (hnon k))
          (Finset.mem_univ j)
        simpa [Finset.sum_neg_distrib, hr] using hb
      by_contra h
      exact (not_lt_of_ge hj) (mul_neg_of_neg_of_pos hij (lt_of_le_of_ne (hv j) (Ne.symm h)))
    intro i
    by_contra hi
    have hzi : v i = 0 := le_antisymm (le_of_not_gt hi) (hv i)
    apply hv0
    funext j
    have hp := hc i j
    induction hp with
    | refl => exact hzi
    | @tail b c _ hbc ih => exact step b c hbc ih
  have unique (v w : Fin n → ℝ) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
      (l : ℝ) (hev : A.mulVec v = lam • v) (hew : A.mulVec w = l • w) : lam = l := by
    have h := (eig w v lam hev).symm.trans ((sym w v).trans (eig v w l hew))
    have hsums : (∑ i, w i * v i) = ∑ i, v i * w i := by simp [mul_comm]
    rw [hsums] at h
    have hp : 0 < ∑ i, v i * w i :=
      Finset.sum_pos (fun i _ => mul_pos (hv i) (hw i)) Finset.univ_nonempty
    exact mul_right_cancel₀ hp.ne' h
  let C (x y : Fin n → ℝ) := B x y - lam * ∑ i, x i * y i
  have csym (x y : Fin n → ℝ) : C x y = C y x := by
    simp only [C, sym x y, mul_comm (x _) (y _)]
  have lin (x y z : Fin n → ℝ) (t : ℝ) :
      C (fun i => x i + t * y i) z = C x z + t * C y z := by
    simp only [C, B, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have cnon (x : Fin n → ℝ) : 0 ≤ C x x := by
    have hh := hmin x
    unfold C B
    simpa only [pow_two, sub_nonneg] using hh
  have null (x : Fin n → ℝ) (hx : C x x = 0) : A.mulVec x = lam • x := by
    have orth (y : Fin n → ℝ) : C y x = 0 := by
      let a := C y y
      let b := C y x
      let t := -b / (a + 1)
      have ha : 0 ≤ a := cnon y
      have hd : a + 1 ≠ 0 := by positivity
      have ht : t * (a + 1) = -b := div_mul_cancel₀ _ hd
      have hh := cnon (fun i => x i + t * y i)
      rw [lin x y _ t, csym x _, lin x y x t,
        csym y (fun i => x i + t * y i), lin x y y t, hx, csym x y] at hh
      change 0 ≤ 0 + t * b + t * (b + t * a) at hh
      have ht' : t * a + t = -b := by linear_combination ht
      have heq : (0 + t * b + t * (b + t * a)) = -(t ^ 2 * (a + 2)) := by
        linear_combination 2 * t * ht'
      rw [heq] at hh
      have ht0 : t = 0 := by
        by_contra ht0
        have hneg : 0 < t ^ 2 * (a + 2) := mul_pos (sq_pos_of_ne_zero ht0) (by linarith)
        linarith
      change b = 0
      simpa [ht0] using ht.symm
    funext i
    have hh := orth (fun j => if j = i then 1 else 0)
    simpa [C, row, Pi.smul_apply, smul_eq_mul, sub_eq_zero] using hh
  have sign (u : Fin n → ℝ) (hu : u ≠ 0) (he : A.mulVec u = lam • u) :
      (∀ i, 0 < u i) ∨ (∀ i, u i < 0) := by
    let w : Fin n → ℝ := fun i => |u i|
    have hw0 : w ≠ 0 := by
      intro h
      apply hu
      funext i
      exact abs_eq_zero.mp (congrFun h i)
    have hnorm : (∑ i, w i * w i) = ∑ i, u i * u i := by
      simp only [w, ← pow_two, sq_abs]
    have hlow : lam * (∑ i, w i * w i) ≤ B w w := sub_nonneg.mp (cnon w)
    have hhigh : B w w ≤ B u u := kato u
    have heq : B w w = B u u := le_antisymm hhigh (by rwa [eig u u lam he, ← hnorm])
    have hw : ∀ i, 0 < w i := pos w (fun i => abs_nonneg _) hw0
      (null w (by simp [C, heq, eig u u lam he, hnorm]))
    have edges (i j : Fin n) (hij : A i j < 0) (hi : 0 < u i) : 0 < u j := by
      have hsum : (∑ k, ∑ l, (u k * A k l * u l - w k * A k l * w l)) = 0 := by
        simp only [Finset.sum_sub_distrib]
        change B u u - B w w = 0
        rw [heq, sub_self]
      have hnn (k l : Fin n) : 0 ≤ u k * A k l * u l - w k * A k l * w l :=
        sub_nonneg.mpr (term u k l)
      have hh : u i * A i j * u j - w i * A i j * w j ≤ 0 := by
        rw [← hsum]
        exact (Finset.single_le_sum (fun k _ => hnn i k) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hnn k l) (Finset.mem_univ i))
      by_contra hj
      have hj' : u j < 0 := lt_of_le_of_ne (le_of_not_gt hj) (abs_pos.mp (hw j))
      change u i * A i j * u j - |u i| * A i j * |u j| ≤ 0 at hh
      rw [abs_of_pos hi, abs_of_neg hj'] at hh
      have hp := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hi hij) hj'
      linarith
    by_cases hh : ∃ i, 0 < u i
    · obtain ⟨i, hi⟩ := hh
      left
      intro j
      have hp := hc i j
      induction hp with
      | refl => exact hi
      | @tail b c _ hbc ih => exact edges b c hbc ih
    · exact Or.inr fun i => lt_of_le_of_ne (le_of_not_gt fun h => hh ⟨i, h⟩) (abs_pos.mp (hw i))
  refine ⟨kato, pos, unique, sign, ?_⟩
  intro u v hu hv hu0
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let c := v i / u i
  have hi : u i ≠ 0 := (sign u hu0 hu).elim (fun h => (h i).ne') (fun h => (h i).ne)
  have hz' : (v - c • u) i = 0 := by
    change v i - c * u i = 0
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hi).symm
  have he : A.mulVec (v - c • u) = lam • (v - c • u) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hv, hu, smul_sub, smul_comm c lam]
  refine ⟨c, sub_eq_zero.mp ?_⟩
  by_contra hh
  rcases sign (v - c • u) hh he with hp | hp
  · simpa [hz'] using hp i
  · simpa [hz'] using hp i
