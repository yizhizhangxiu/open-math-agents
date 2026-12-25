import OMAStatements.S_mo_232611

open OMA.S_mo_232611
open CategoryTheory

namespace OMA.P_mo_232611

section Defs

variable {R₁ R₂ : Type} [Ring R₁] [Ring R₂]

structure Part1 (R₁ R₂ : Type) [Ring R₁] [Ring R₂] (M : Type)
    [AddCommGroup M] [Module (R₁ × R₂) M] : Type where
  val : M
  ann : ((0 : R₁), (1 : R₂)) • val = 0

structure Part2 (R₁ R₂ : Type) [Ring R₁] [Ring R₂] (M : Type)
    [AddCommGroup M] [Module (R₁ × R₂) M] : Type where
  val : M
  ann : ((1 : R₁), (0 : R₂)) • val = 0

structure PairMod (M₁ M₂ : Type) : Type where
  fst : M₁
  snd : M₂

lemma Part1.ext {M : Type} [AddCommGroup M] [Module (R₁ × R₂) M]
    {x y : Part1 R₁ R₂ M} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

lemma Part2.ext {M : Type} [AddCommGroup M] [Module (R₁ × R₂) M]
    {x y : Part2 R₁ R₂ M} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

lemma PairMod.ext {M₁ M₂ : Type} {x y : PairMod M₁ M₂}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

lemma smul_one_zero_eq {M : Type} [AddCommGroup M] [Module (R₁ × R₂) M]
    (x : Part1 R₁ R₂ M) : ((1 : R₁), (0 : R₂)) • x.val = x.val := by
  have h : ((1 : R₁), (0 : R₂)) + ((0 : R₁), (1 : R₂)) = (1 : R₁ × R₂) := by
    ext <;> simp
  have hs := congrArg (fun r : R₁ × R₂ => r • x.val) h
  rw [add_smul, x.ann, add_zero, one_smul] at hs
  exact hs

lemma smul_zero_one_eq {M : Type} [AddCommGroup M] [Module (R₁ × R₂) M]
    (x : Part2 R₁ R₂ M) : ((0 : R₁), (1 : R₂)) • x.val = x.val := by
  have h : ((1 : R₁), (0 : R₂)) + ((0 : R₁), (1 : R₂)) = (1 : R₁ × R₂) := by
    ext <;> simp
  have hs := congrArg (fun r : R₁ × R₂ => r • x.val) h
  rw [add_smul, x.ann, zero_add, one_smul] at hs
  exact hs

lemma smul_eq_inl {M : Type} [AddCommGroup M] [Module (R₁ × R₂) M]
    (r : R₁ × R₂) (x : Part1 R₁ R₂ M) : r • x.val = (r.1, (0 : R₂)) • x.val := by
  have h : r = (r.1, (0 : R₂)) + ((0 : R₁), r.2) * ((0 : R₁), (1 : R₂)) := by
    ext <;> simp
  conv_lhs => rw [h]
  rw [add_smul, mul_smul, x.ann, smul_zero, add_zero]

lemma smul_eq_inr {M : Type} [AddCommGroup M] [Module (R₁ × R₂) M]
    (r : R₁ × R₂) (x : Part2 R₁ R₂ M) : r • x.val = ((0 : R₁), r.2) • x.val := by
  have h : r = ((0 : R₁), r.2) + (r.1, (0 : R₂)) * ((1 : R₁), (0 : R₂)) := by
    ext <;> simp
  conv_lhs => rw [h]
  rw [add_smul, mul_smul, x.ann, smul_zero, add_zero]

lemma ann_one_zero_smul {M : Type} [AddCommGroup M] [Module (R₁ × R₂) M] (m : M) :
    ((0 : R₁), (1 : R₂)) • (((1 : R₁), (0 : R₂)) • m) = 0 := by
  rw [← mul_smul]
  have h : ((0 : R₁), (1 : R₂)) * ((1 : R₁), (0 : R₂)) = (0 : R₁ × R₂) := by
    ext <;> simp
  rw [h, zero_smul]

lemma ann_zero_one_smul {M : Type} [AddCommGroup M] [Module (R₁ × R₂) M] (m : M) :
    ((1 : R₁), (0 : R₂)) • (((0 : R₁), (1 : R₂)) • m) = 0 := by
  rw [← mul_smul]
  have h : ((1 : R₁), (0 : R₂)) * ((0 : R₁), (1 : R₂)) = (0 : R₁ × R₂) := by
    ext <;> simp
  rw [h, zero_smul]

instance instAddCommGroupPart1 (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M] :
    AddCommGroup (Part1 R₁ R₂ M) where
  add a b := ⟨a.val + b.val, by rw [smul_add, a.ann, b.ann, add_zero]⟩
  zero := ⟨0, smul_zero _⟩
  neg a := ⟨-a.val, by rw [smul_neg, a.ann, neg_zero]⟩
  sub a b := ⟨a.val - b.val, by rw [smul_sub, a.ann, b.ann, sub_zero]⟩
  nsmul n a := ⟨n • a.val, by rw [smul_comm, a.ann, smul_zero]⟩
  zsmul n a := ⟨n • a.val, by rw [smul_comm, a.ann, smul_zero]⟩
  add_assoc a b c := Part1.ext (add_assoc a.val b.val c.val)
  zero_add a := Part1.ext (zero_add a.val)
  add_zero a := Part1.ext (add_zero a.val)
  nsmul_zero a := Part1.ext (zero_nsmul a.val)
  nsmul_succ n a := Part1.ext (succ_nsmul a.val n)
  zsmul_zero' a := Part1.ext (zero_zsmul a.val)
  zsmul_succ' n a := Part1.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := Part1.ext (SubNegMonoid.zsmul_neg' n a.val)
  sub_eq_add_neg a b := Part1.ext (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := Part1.ext (neg_add_cancel a.val)
  add_comm a b := Part1.ext (add_comm a.val b.val)

instance instModulePart1 (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M] :
    Module R₁ (Part1 R₁ R₂ M) where
  smul r a := ⟨(r, (0 : R₂)) • a.val, by
    rw [← mul_smul]
    have h : ((0 : R₁), (1 : R₂)) * (r, (0 : R₂)) = (0 : R₁ × R₂) := by ext <;> simp
    rw [h, zero_smul]⟩
  one_smul a := Part1.ext (smul_one_zero_eq a)
  mul_smul r s a := Part1.ext (by
    change (r * s, (0 : R₂)) • a.val = (r, (0 : R₂)) • ((s, (0 : R₂)) • a.val)
    rw [← mul_smul]
    congr 1
    ext <;> simp)
  smul_zero r := Part1.ext (smul_zero _)
  smul_add r a b := Part1.ext (smul_add _ _ _)
  add_smul r s a := Part1.ext (by
    change (r + s, (0 : R₂)) • a.val = (r, (0 : R₂)) • a.val + (s, (0 : R₂)) • a.val
    rw [← add_smul]
    congr 1
    ext <;> simp)
  zero_smul a := Part1.ext (zero_smul _ _)

instance instAddCommGroupPart2 (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M] :
    AddCommGroup (Part2 R₁ R₂ M) where
  add a b := ⟨a.val + b.val, by rw [smul_add, a.ann, b.ann, add_zero]⟩
  zero := ⟨0, smul_zero _⟩
  neg a := ⟨-a.val, by rw [smul_neg, a.ann, neg_zero]⟩
  sub a b := ⟨a.val - b.val, by rw [smul_sub, a.ann, b.ann, sub_zero]⟩
  nsmul n a := ⟨n • a.val, by rw [smul_comm, a.ann, smul_zero]⟩
  zsmul n a := ⟨n • a.val, by rw [smul_comm, a.ann, smul_zero]⟩
  add_assoc a b c := Part2.ext (add_assoc a.val b.val c.val)
  zero_add a := Part2.ext (zero_add a.val)
  add_zero a := Part2.ext (add_zero a.val)
  nsmul_zero a := Part2.ext (zero_nsmul a.val)
  nsmul_succ n a := Part2.ext (succ_nsmul a.val n)
  zsmul_zero' a := Part2.ext (zero_zsmul a.val)
  zsmul_succ' n a := Part2.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := Part2.ext (SubNegMonoid.zsmul_neg' n a.val)
  sub_eq_add_neg a b := Part2.ext (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := Part2.ext (neg_add_cancel a.val)
  add_comm a b := Part2.ext (add_comm a.val b.val)

instance instModulePart2 (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M] :
    Module R₂ (Part2 R₁ R₂ M) where
  smul r a := ⟨((0 : R₁), r) • a.val, by
    rw [← mul_smul]
    have h : ((1 : R₁), (0 : R₂)) * ((0 : R₁), r) = (0 : R₁ × R₂) := by ext <;> simp
    rw [h, zero_smul]⟩
  one_smul a := Part2.ext (smul_zero_one_eq a)
  mul_smul r s a := Part2.ext (by
    change ((0 : R₁), r * s) • a.val = ((0 : R₁), r) • (((0 : R₁), s) • a.val)
    rw [← mul_smul]
    congr 1
    ext <;> simp)
  smul_zero r := Part2.ext (smul_zero _)
  smul_add r a b := Part2.ext (smul_add _ _ _)
  add_smul r s a := Part2.ext (by
    change ((0 : R₁), r + s) • a.val = ((0 : R₁), r) • a.val + ((0 : R₁), s) • a.val
    rw [← add_smul]
    congr 1
    ext <;> simp)
  zero_smul a := Part2.ext (zero_smul _ _)

instance instAddCommGroupPairMod (M₁ M₂ : Type) [AddCommGroup M₁] [AddCommGroup M₂] :
    AddCommGroup (PairMod M₁ M₂) where
  add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  zero := ⟨0, 0⟩
  neg a := ⟨-a.fst, -a.snd⟩
  sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  zsmul n a := ⟨n • a.fst, n • a.snd⟩
  add_assoc a b c := PairMod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := PairMod.ext (zero_add _) (zero_add _)
  add_zero a := PairMod.ext (add_zero _) (add_zero _)
  nsmul_zero a := PairMod.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := PairMod.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := PairMod.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := PairMod.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' n a := PairMod.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  sub_eq_add_neg a b := PairMod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel a := PairMod.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := PairMod.ext (add_comm _ _) (add_comm _ _)

instance instModulePairMod (M₁ M₂ : Type)
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂] :
    Module (R₁ × R₂) (PairMod M₁ M₂) where
  smul r a := ⟨r.1 • a.fst, r.2 • a.snd⟩
  one_smul a := PairMod.ext (one_smul _ _) (one_smul _ _)
  mul_smul r s a := PairMod.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero r := PairMod.ext (smul_zero _) (smul_zero _)
  smul_add r a b := PairMod.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul r s a := PairMod.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul a := PairMod.ext (zero_smul _ _) (zero_smul _ _)

def mapPart1 {M N : Type} [AddCommGroup M] [Module (R₁ × R₂) M]
    [AddCommGroup N] [Module (R₁ × R₂) N] (f : M →ₗ[R₁ × R₂] N) :
    Part1 R₁ R₂ M →ₗ[R₁] Part1 R₁ R₂ N where
  toFun a := ⟨f a.val, by rw [← map_smul, a.ann, map_zero]⟩
  map_add' a b := Part1.ext (map_add f a.val b.val)
  map_smul' r a := Part1.ext (map_smul f (r, (0 : R₂)) a.val)

def mapPart2 {M N : Type} [AddCommGroup M] [Module (R₁ × R₂) M]
    [AddCommGroup N] [Module (R₁ × R₂) N] (f : M →ₗ[R₁ × R₂] N) :
    Part2 R₁ R₂ M →ₗ[R₂] Part2 R₁ R₂ N where
  toFun a := ⟨f a.val, by rw [← map_smul, a.ann, map_zero]⟩
  map_add' a b := Part2.ext (map_add f a.val b.val)
  map_smul' r a := Part2.ext (map_smul f ((0 : R₁), r) a.val)

def mapPairMod {M₁ N₁ M₂ N₂ : Type}
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup N₁] [Module R₁ N₁]
    [AddCommGroup M₂] [Module R₂ M₂] [AddCommGroup N₂] [Module R₂ N₂]
    (f₁ : M₁ →ₗ[R₁] N₁) (f₂ : M₂ →ₗ[R₂] N₂) :
    PairMod M₁ M₂ →ₗ[R₁ × R₂] PairMod N₁ N₂ where
  toFun a := ⟨f₁ a.fst, f₂ a.snd⟩
  map_add' a b := PairMod.ext (map_add f₁ _ _) (map_add f₂ _ _)
  map_smul' r a := PairMod.ext (map_smul f₁ _ _) (map_smul f₂ _ _)

instance projPart1 (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M]
    [Module.Projective (R₁ × R₂) M] :
    Module.Projective R₁ (Part1 R₁ R₂ M) := by
  refine Module.Projective.of_lifting_property'' fun f hf => ?_
  letI modF : Module (R₁ × R₂) (Part1 R₁ R₂ M →₀ R₁) :=
    Module.compHom _ (RingHom.fst R₁ R₂)
  letI modG : Module (R₁ × R₂) (Part1 R₁ R₂ M) :=
    Module.compHom _ (RingHom.fst R₁ R₂)
  let f' : (Part1 R₁ R₂ M →₀ R₁) →ₗ[R₁ × R₂] Part1 R₁ R₂ M :=
    { toFun := f
      map_add' := f.map_add'
      map_smul' := fun r x => f.map_smul' r.1 x }
  let g' : M →ₗ[R₁ × R₂] Part1 R₁ R₂ M :=
    { toFun := fun m => ⟨((1 : R₁), (0 : R₂)) • m, ann_one_zero_smul m⟩
      map_add' := fun a b => Part1.ext (smul_add _ a b)
      map_smul' := fun r m => Part1.ext (by
        change ((1 : R₁), (0 : R₂)) • (r • m) = (r.1, (0 : R₂)) • (((1 : R₁), (0 : R₂)) • m)
        rw [← mul_smul, ← mul_smul]
        congr 1
        ext <;> simp) }
  obtain ⟨h', hh'⟩ := Module.projective_lifting_property f' g' hf
  refine ⟨{ toFun := fun a => h' a.val
            map_add' := fun a b => map_add h' a.val b.val
            map_smul' := fun r a => h'.map_smul' (r, (0 : R₂)) a.val }, ?_⟩
  ext a
  have ha := congrArg (fun k : M →ₗ[R₁ × R₂] Part1 R₁ R₂ M => k a.val) hh'
  change f (h' a.val) = a
  exact ha.trans (Part1.ext (smul_one_zero_eq a))

instance projPart2 (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M]
    [Module.Projective (R₁ × R₂) M] :
    Module.Projective R₂ (Part2 R₁ R₂ M) := by
  refine Module.Projective.of_lifting_property'' fun f hf => ?_
  letI modF : Module (R₁ × R₂) (Part2 R₁ R₂ M →₀ R₂) :=
    Module.compHom _ (RingHom.snd R₁ R₂)
  letI modG : Module (R₁ × R₂) (Part2 R₁ R₂ M) :=
    Module.compHom _ (RingHom.snd R₁ R₂)
  let f' : (Part2 R₁ R₂ M →₀ R₂) →ₗ[R₁ × R₂] Part2 R₁ R₂ M :=
    { toFun := f
      map_add' := f.map_add'
      map_smul' := fun r x => f.map_smul' r.2 x }
  let g' : M →ₗ[R₁ × R₂] Part2 R₁ R₂ M :=
    { toFun := fun m => ⟨((0 : R₁), (1 : R₂)) • m, ann_zero_one_smul m⟩
      map_add' := fun a b => Part2.ext (smul_add _ a b)
      map_smul' := fun r m => Part2.ext (by
        change ((0 : R₁), (1 : R₂)) • (r • m) = ((0 : R₁), r.2) • (((0 : R₁), (1 : R₂)) • m)
        rw [← mul_smul, ← mul_smul]
        congr 1
        ext <;> simp) }
  obtain ⟨h', hh'⟩ := Module.projective_lifting_property f' g' hf
  refine ⟨{ toFun := fun a => h' a.val
            map_add' := fun a b => map_add h' a.val b.val
            map_smul' := fun r a => h'.map_smul' ((0 : R₁), r) a.val }, ?_⟩
  ext a
  have ha := congrArg (fun k : M →ₗ[R₁ × R₂] Part2 R₁ R₂ M => k a.val) hh'
  change f (h' a.val) = a
  exact ha.trans (Part2.ext (smul_zero_one_eq a))

instance projPairMod (M₁ M₂ : Type)
    [AddCommGroup M₁] [Module R₁ M₁] [Module.Projective R₁ M₁]
    [AddCommGroup M₂] [Module R₂ M₂] [Module.Projective R₂ M₂] :
    Module.Projective (R₁ × R₂) (PairMod M₁ M₂) := by
  refine Module.Projective.of_lifting_property'' fun f hf => ?_
  let f₁ : Part1 R₁ R₂ (PairMod M₁ M₂ →₀ R₁ × R₂) →ₗ[R₁] M₁ :=
    { toFun := fun x => (f x.val).fst
      map_add' := fun a b => congrArg PairMod.fst (map_add f a.val b.val)
      map_smul' := fun r a => congrArg PairMod.fst (map_smul f (r, (0 : R₂)) a.val) }
  have hf₁ : Function.Surjective f₁ := fun m₁ => by
    obtain ⟨x, hx⟩ := hf ⟨m₁, 0⟩
    refine ⟨⟨((1 : R₁), (0 : R₂)) • x, ann_one_zero_smul x⟩, ?_⟩
    change (f (((1 : R₁), (0 : R₂)) • x)).fst = m₁
    rw [map_smul, hx]
    exact one_smul R₁ m₁
  let f₂ : Part2 R₁ R₂ (PairMod M₁ M₂ →₀ R₁ × R₂) →ₗ[R₂] M₂ :=
    { toFun := fun x => (f x.val).snd
      map_add' := fun a b => congrArg PairMod.snd (map_add f a.val b.val)
      map_smul' := fun r a => congrArg PairMod.snd (map_smul f ((0 : R₁), r) a.val) }
  have hf₂ : Function.Surjective f₂ := fun m₂ => by
    obtain ⟨x, hx⟩ := hf ⟨0, m₂⟩
    refine ⟨⟨((0 : R₁), (1 : R₂)) • x, ann_zero_one_smul x⟩, ?_⟩
    change (f (((0 : R₁), (1 : R₂)) • x)).snd = m₂
    rw [map_smul, hx]
    exact one_smul R₂ m₂
  obtain ⟨h₁, hh₁⟩ := Module.projective_lifting_property f₁ LinearMap.id hf₁
  obtain ⟨h₂, hh₂⟩ := Module.projective_lifting_property f₂ LinearMap.id hf₂
  have hf₁_snd : ∀ m₁ : M₁, (f (h₁ m₁).val).snd = 0 := fun m₁ => by
    have h := congrArg PairMod.snd (map_smul f ((0 : R₁), (1 : R₂)) (h₁ m₁).val)
    rw [(h₁ m₁).ann, map_zero] at h
    exact (one_smul R₂ _).symm.trans h.symm
  have hf₂_fst : ∀ m₂ : M₂, (f (h₂ m₂).val).fst = 0 := fun m₂ => by
    have h := congrArg PairMod.fst (map_smul f ((1 : R₁), (0 : R₂)) (h₂ m₂).val)
    rw [(h₂ m₂).ann, map_zero] at h
    exact (one_smul R₁ _).symm.trans h.symm
  refine ⟨{ toFun := fun p => (h₁ p.fst).val + (h₂ p.snd).val
            map_add' := fun a b => by
              change (h₁ (a.fst + b.fst)).val + (h₂ (a.snd + b.snd)).val = _
              rw [map_add, map_add]
              exact add_add_add_comm _ _ _ _
            map_smul' := fun r p => by
              change (h₁ (r.1 • p.fst)).val + (h₂ (r.2 • p.snd)).val =
                r • ((h₁ p.fst).val + (h₂ p.snd).val)
              rw [map_smul, map_smul, smul_add, smul_eq_inl r (h₁ p.fst), smul_eq_inr r (h₂ p.snd)]
              rfl }, ?_⟩
  refine LinearMap.ext fun p => PairMod.ext ?_ ?_
  · change (f ((h₁ p.fst).val + (h₂ p.snd).val)).fst = p.fst
    rw [map_add]
    change (f (h₁ p.fst).val).fst + (f (h₂ p.snd).val).fst = p.fst
    rw [hf₂_fst p.snd, add_zero]
    exact congrArg (fun k : M₁ →ₗ[R₁] M₁ => k p.fst) hh₁
  · change (f ((h₁ p.fst).val + (h₂ p.snd).val)).snd = p.snd
    rw [map_add]
    change (f (h₁ p.fst).val).snd + (f (h₂ p.snd).val).snd = p.snd
    rw [hf₁_snd p.fst, zero_add]
    exact congrArg (fun k : M₂ →ₗ[R₂] M₂ => k p.snd) hh₂

abbrev ProjCat (R : Type) [Ring R] :=
  ObjectProperty.FullSubcategory (fun M : ModuleCat.{0} R => Module.Projective R M)

def functorProd (R₁ R₂ : Type) [Ring R₁] [Ring R₂] :
    ProjCat (R₁ × R₂) ⥤ ProjCat R₁ × ProjCat R₂ where
  obj M :=
    (⟨ModuleCat.of R₁ (Part1 R₁ R₂ M.obj), by
        haveI : Module.Projective (R₁ × R₂) M.obj := M.property
        infer_instance⟩,
     ⟨ModuleCat.of R₂ (Part2 R₁ R₂ M.obj), by
        haveI : Module.Projective (R₁ × R₂) M.obj := M.property
        infer_instance⟩)
  map f :=
    (ObjectProperty.homMk (ModuleCat.ofHom (mapPart1 f.hom.hom)),
     ObjectProperty.homMk (ModuleCat.ofHom (mapPart2 f.hom.hom)))
  map_id _ := Prod.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext rfl))
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext rfl))
  map_comp _ _ := Prod.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext rfl))
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext rfl))

def inverseProd (R₁ R₂ : Type) [Ring R₁] [Ring R₂] :
    ProjCat R₁ × ProjCat R₂ ⥤ ProjCat (R₁ × R₂) where
  obj P :=
    ⟨ModuleCat.of (R₁ × R₂) (PairMod P.1.obj P.2.obj), by
      haveI : Module.Projective R₁ P.1.obj := P.1.property
      haveI : Module.Projective R₂ P.2.obj := P.2.property
      infer_instance⟩
  map f :=
    ObjectProperty.homMk (ModuleCat.ofHom (mapPairMod f.1.hom.hom f.2.hom.hom))
  map_id _ := ObjectProperty.hom_ext _ (ModuleCat.hom_ext rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (ModuleCat.hom_ext rfl)

def unitHom (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M] :
    M →ₗ[R₁ × R₂] PairMod (Part1 R₁ R₂ M) (Part2 R₁ R₂ M) where
  toFun m := ⟨⟨((1 : R₁), (0 : R₂)) • m, ann_one_zero_smul m⟩,
              ⟨((0 : R₁), (1 : R₂)) • m, ann_zero_one_smul m⟩⟩
  map_add' a b := PairMod.ext (Part1.ext (smul_add _ a b)) (Part2.ext (smul_add _ a b))
  map_smul' r m := PairMod.ext
    (Part1.ext (by
      change ((1 : R₁), (0 : R₂)) • (r • m) = (r.1, (0 : R₂)) • (((1 : R₁), (0 : R₂)) • m)
      rw [← mul_smul, ← mul_smul]; congr 1; ext <;> simp))
    (Part2.ext (by
      change ((0 : R₁), (1 : R₂)) • (r • m) = ((0 : R₁), r.2) • (((0 : R₁), (1 : R₂)) • m)
      rw [← mul_smul, ← mul_smul]; congr 1; ext <;> simp))

def unitInv (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M] :
    PairMod (Part1 R₁ R₂ M) (Part2 R₁ R₂ M) →ₗ[R₁ × R₂] M where
  toFun p := p.fst.val + p.snd.val
  map_add' a b := add_add_add_comm a.fst.val b.fst.val a.snd.val b.snd.val
  map_smul' r p := by
    change (r.1, (0 : R₂)) • p.fst.val + ((0 : R₁), r.2) • p.snd.val = r • (p.fst.val + p.snd.val)
    rw [smul_add, smul_eq_inl r p.fst, smul_eq_inr r p.snd]

def counit1Hom (M₁ M₂ : Type) [AddCommGroup M₁] [Module R₁ M₁]
    [AddCommGroup M₂] [Module R₂ M₂] :
    Part1 R₁ R₂ (PairMod M₁ M₂) →ₗ[R₁] M₁ where
  toFun x := x.val.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def counit1Inv (M₁ M₂ : Type) [AddCommGroup M₁] [Module R₁ M₁]
    [AddCommGroup M₂] [Module R₂ M₂] :
    M₁ →ₗ[R₁] Part1 R₁ R₂ (PairMod M₁ M₂) where
  toFun m₁ := ⟨⟨m₁, 0⟩, PairMod.ext (zero_smul _ _) (by
    change (1 : R₂) • (0 : M₂) = 0; exact smul_zero _)⟩
  map_add' a b := Part1.ext (PairMod.ext rfl (add_zero 0).symm)
  map_smul' r a := Part1.ext (PairMod.ext rfl (smul_zero (0 : R₂)).symm)

def counit2Hom (M₁ M₂ : Type) [AddCommGroup M₁] [Module R₁ M₁]
    [AddCommGroup M₂] [Module R₂ M₂] :
    Part2 R₁ R₂ (PairMod M₁ M₂) →ₗ[R₂] M₂ where
  toFun x := x.val.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def counit2Inv (M₁ M₂ : Type) [AddCommGroup M₁] [Module R₁ M₁]
    [AddCommGroup M₂] [Module R₂ M₂] :
    M₂ →ₗ[R₂] Part2 R₁ R₂ (PairMod M₁ M₂) where
  toFun m₂ := ⟨⟨0, m₂⟩, PairMod.ext (by
    change (1 : R₁) • (0 : M₁) = 0; exact smul_zero _) (zero_smul _ _)⟩
  map_add' a b := Part2.ext (PairMod.ext (add_zero 0).symm rfl)
  map_smul' r a := Part2.ext (PairMod.ext (smul_zero (0 : R₁)).symm rfl)

def projEquiv (R₁ R₂ : Type) [Ring R₁] [Ring R₂] :
    ProjCat (R₁ × R₂) ≌ ProjCat R₁ × ProjCat R₂ :=
  CategoryTheory.Equivalence.mk (functorProd R₁ R₂) (inverseProd R₁ R₂)
    (NatIso.ofComponents
      (fun M => ObjectProperty.isoMk _
        { hom := ModuleCat.ofHom (unitHom M.obj)
          inv := ModuleCat.ofHom (unitInv M.obj)
          hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun m => by
            change ((1 : R₁), (0 : R₂)) • m + ((0 : R₁), (1 : R₂)) • m = m
            rw [← add_smul]
            have h : ((1 : R₁), (0 : R₂)) + ((0 : R₁), (1 : R₂)) = (1 : R₁ × R₂) := by
              ext <;> simp
            rw [h, one_smul])
          inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun p => PairMod.ext
            (Part1.ext (by
              change ((1 : R₁), (0 : R₂)) • (p.fst.val + p.snd.val) = p.fst.val
              rw [smul_add, smul_one_zero_eq p.fst, p.snd.ann, add_zero]))
            (Part2.ext (by
              change ((0 : R₁), (1 : R₂)) • (p.fst.val + p.snd.val) = p.snd.val
              rw [smul_add, p.fst.ann, smul_zero_one_eq p.snd, zero_add]))) })
      (fun f => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun m =>
        PairMod.ext
          (Part1.ext (map_smul f.hom.hom ((1 : R₁), (0 : R₂)) m).symm)
          (Part2.ext (map_smul f.hom.hom ((0 : R₁), (1 : R₂)) m).symm)))))
    (NatIso.ofComponents
      (fun P => Iso.prod
        (ObjectProperty.isoMk _
          { hom := ModuleCat.ofHom (counit1Hom P.1.obj P.2.obj)
            inv := ModuleCat.ofHom (counit1Inv P.1.obj P.2.obj)
            hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x =>
              Part1.ext (PairMod.ext rfl (by
                have h := congrArg PairMod.snd x.ann
                change (1 : R₂) • x.val.snd = 0 at h
                rw [one_smul] at h
                exact h.symm)))
            inv_hom_id := ModuleCat.hom_ext rfl })
        (ObjectProperty.isoMk _
          { hom := ModuleCat.ofHom (counit2Hom P.1.obj P.2.obj)
            inv := ModuleCat.ofHom (counit2Inv P.1.obj P.2.obj)
            hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x =>
              Part2.ext (PairMod.ext (by
                have h := congrArg PairMod.fst x.ann
                change (1 : R₁) • x.val.fst = 0 at h
                rw [one_smul] at h
                exact h.symm) rfl))
            inv_hom_id := ModuleCat.hom_ext rfl }))
      (fun _ => Prod.ext
        (ObjectProperty.hom_ext _ (ModuleCat.hom_ext rfl))
        (ObjectProperty.hom_ext _ (ModuleCat.hom_ext rfl))))

end Defs

end OMA.P_mo_232611

theorem OMA.solution : type_of% @OMA.S_mo_232611.main := by
  intro R₁ R₂ _ _ D₁ D₂ _ _ ⟨e₁⟩ ⟨e₂⟩
  exact ⟨(OMA.P_mo_232611.projEquiv R₁ R₂).trans (e₁.prod e₂)⟩
