import OMAStatements.S_mo_489543

open OMA.S_mo_489543

theorem OMA.solution : type_of% @OMA.S_mo_489543.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P B _ _ πs ss hs
    let r : P →+ ss.ker :=
      { toFun := fun x => ⟨x - πs (ss x), by simp [hs]⟩
        map_zero' := by ext; simp
        map_add' := by
          intro x y
          apply Subtype.ext
          change x + y - πs (ss (x + y)) = (x - πs (ss x)) + (y - πs (ss y))
          simp only [map_add]
          abel }
    have hr (x : ss.ker) : r x = x := by
      apply Subtype.ext
      change (x : P) - πs (ss x) = x
      have hx : ss (x : P) = 0 := x.property
      simp [hx]
    refine ⟨⟨{
      toFun := fun x => (r x, ss x)
      invFun := fun x => x.1 + πs x.2
      left_inv := by intro x; change x - πs (ss x) + πs (ss x) = x; abel
      right_inv := by
        rintro ⟨x, b⟩
        have hx : ss (x : P) = 0 := x.property
        apply Prod.ext
        · change r ((x : P) + πs b) = x
          rw [map_add, hr]
          have hb : r (πs b) = 0 := by
            apply Subtype.ext
            change πs b - πs (ss (πs b)) = 0
            simp [hs]
          rw [hb, add_zero]
        · change ss ((x : P) + πs b) = b
          simp [hx, hs]
      map_add' := by intro x y; exact Prod.ext (map_add r x y) (map_add ss x y)
    }⟩, ?_⟩
    have hk : r.ker = πs.range := by
      ext x
      change r x = 0 ↔ ∃ b, πs b = x
      constructor
      · intro h
        have h' := congrArg Subtype.val h
        change x - πs (ss x) = 0 at h'
        exact ⟨ss x, (sub_eq_zero.mp h').symm⟩
      · rintro ⟨b, rfl⟩
        apply Subtype.ext
        change πs b - πs (ss (πs b)) = 0
        simp [hs]
    rw [← hk]
    exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective r (fun x => ⟨x, hr x⟩)⟩
  · intro P N _ _ c hc
    exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective c hc⟩
  · intro A _ f hd
    ext x
    change f x = 0
    let n := (f x).natAbs + 1
    obtain ⟨b, hb⟩ := hd x n (by dsimp [n]; omega)
    have he := congrArg f hb
    rw [map_nsmul, nsmul_eq_mul] at he
    have ha := congrArg Int.natAbs he
    rw [Int.natAbs_mul, Int.natAbs_natCast] at ha
    by_contra h
    have hp : 0 < (f b).natAbs := by
      by_contra hn
      have hz : (f b).natAbs = 0 := by omega
      simp [hz] at ha
      exact h (Int.natAbs_eq_zero.mp ha.symm)
    have hl : n ≤ n * (f b).natAbs := by
      simpa using Nat.mul_le_mul_left n hp
    dsimp [n] at ha hl
    omega
  · intro K V _ _ _ _
    let e := Module.evalEquiv K V
    exact ⟨⟨e⟩, e.finrank_eq.symm⟩
