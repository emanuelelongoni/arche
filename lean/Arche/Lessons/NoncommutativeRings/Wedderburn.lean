import Mathlib
namespace Arche.Lessons.NoncommutativeRings.Wedderburn

open Matrix Matrix.Module MulOpposite
noncomputable section
universe u
variable {R : Type u} [Ring R]

structure Blocks (R : Type u) [Ring R] where
  k : ℕ
  D : Fin k → Type u
  d : Fin k → ℕ
  div : ∀ i, DivisionRing (D i)
  pos : ∀ i, NeZero (d i)
  e : R ≃+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)

attribute [instance] Blocks.div Blocks.pos

namespace Blocks
variable (B : Blocks R)
def Col (i : Fin B.k) := Fin (B.d i) → B.D i
instance (i : Fin B.k) : AddCommGroup (B.Col i) :=
  inferInstanceAs (AddCommGroup (Fin (B.d i) → B.D i))
instance (i : Fin B.k) : Nontrivial (B.Col i) :=
  inferInstanceAs (Nontrivial (Fin (B.d i) → B.D i))
instance (i : Fin B.k) : Module R (B.Col i) :=
  Module.compHom (Fin (B.d i) → B.D i) ((Pi.evalRingHom _ i).comp B.e.toRingHom)

abbrev Mat (i : Fin B.k) := Matrix (Fin (B.d i)) (Fin (B.d i)) (B.D i)
def block (i : Fin B.k) (a : B.Mat i) := B.e.symm (Pi.single i a)
lemma action (i : Fin B.k) (a : B.Mat i) (v : B.Col i) :
    B.block i a • v = a *ᵥ v := by
  change B.e (B.block i a) i *ᵥ v = _
  rw [block, RingEquiv.apply_symm_apply, Pi.single_eq_same]

instance simple (i : Fin B.k) : IsSimpleModule R (B.Col i) := by
  apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
  refine ⟨inferInstance,fun v hv w => ?_⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  let a : B.Mat i := Matrix.of fun l m => if m = j then w l * (v j)⁻¹ else 0
  refine ⟨B.block i a, ?_⟩
  change B.block i a • v = w
  rw [action]
  funext l
  simp [a,mulVec,dotProduct,mul_assoc,hj]

def put (i : Fin B.k) (j : Fin (B.d i)) : B.Col i →ₗ[R] R where
  toFun v := B.block i (Matrix.of fun l m => if m = j then v l else 0)
  map_add' v w := by
    unfold block
    rw [← map_add, ← Pi.single_add]
    congr 2
    ext l m
    by_cases h : m = j <;> simp [h]; rfl
  map_smul' r v := by
    apply B.e.injective
    simp only [block,RingEquiv.apply_symm_apply,RingHom.id_apply,smul_eq_mul,map_mul]
    funext t
    by_cases h : t = i
    · subst t
      rw [Pi.mul_apply,Pi.single_eq_same,Pi.single_eq_same]
      ext l m
      change (if m = j then (B.e r i *ᵥ v) l else 0) = _
      by_cases h : m = j <;> simp [h,Matrix.mul_apply,mulVec,dotProduct]
    · simp [Pi.single_eq_of_ne h]

abbrev P (a : Σ i, Fin (B.d i)) := LinearMap.range (B.put a.1 a.2)

lemma cover : ⨆ a, B.P a = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  let v (a : Σ i, Fin (B.d i)) : B.Col a.1 := Pi.single a.2 1
  have eq : ∑ a, B.put a.1 a.2 (v a) = 1 := by
    apply B.e.injective
    rw [map_sum,map_one,Fintype.sum_sigma]
    funext i
    simp only [put,LinearMap.coe_mk,AddHom.coe_mk,block,RingEquiv.apply_symm_apply,
      Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same]
      ext l m
      simp [Matrix.sum_apply,v,Pi.single_apply,Matrix.one_apply]
    · intro t _ ht
      simp [Pi.single_eq_of_ne (Ne.symm ht)]
    · simp
  rw [← eq]
  exact Submodule.sum_mem _ fun a _ => Submodule.mem_iSup_of_mem a ⟨v a,rfl⟩

include B in
lemma semi : IsSemisimpleRing R :=
  isSemisimpleModule_of_isSemisimpleModule_submodule'
    (fun a => IsSemisimpleModule.range (B.put a.1 a.2)) B.cover
end Blocks

/-- ring.noncomm.wedderburn.proof (a): column ideals and regular endomorphisms. -/
theorem decomposition : IsSemisimpleRing R ↔ Nonempty (Blocks R) := by
  classical
  constructor
  · intro hs
    obtain ⟨s,ind,spans,simples⟩ :=
      IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top R R
    obtain ⟨t,sub,hit⟩ := Submodule.mem_sSup_iff_exists_finset.mp
      (show (1:R) ∈ sSup s by rw [spans]; trivial)
    have finiteSum : ⨆ I ∈ t, I = (⊤ : Ideal R) := (Ideal.eq_top_iff_one _).mpr hit
    have noCross (I J : Ideal R) (hi : I ∈ t) (hj : J ∈ t)
        (different : ¬ Nonempty (I ≃ₗ[R] J)) (f : I →ₗ[R] J) : f = 0 := by
      have := simples I (sub hi)
      have := simples J (sub hj)
      exact f.bijective_or_eq_zero.resolve_left fun h => different ⟨LinearEquiv.ofBijective f h⟩
    -- Group the simple summands by isomorphism class. The endomorphism
    -- equivalence restricts to each invariant component separately.
    choose sizes pos reps _ simple equiv using fun c : isotypicComponents R R =>
      (IsIsotypic.isotypicComponents c.property).submodule_linearEquiv_fun
    let reindex := Finite.equivFin (isotypicComponents R R)
    let k := Nat.card (isotypicComponents R R)
    let S (i : Fin k) := reps (reindex.symm i)
    let d (i : Fin k) := sizes (reindex.symm i)
    have hS (i : Fin k) : IsSimpleModule R (S i) := simple _
    have hd (i : Fin k) : NeZero (d i) := pos _
    let e : Module.End R R ≃+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (Module.End R (S i)) :=
      .trans (IsSemisimpleModule.endRingEquiv R R) <| .trans
        (.piCongrRight fun c => ((equiv c).some.conjRingEquiv.trans (endVecRingEquivMatrixEnd ..)))
        (.piCongrLeft' _ reindex)
    let g : R ≃+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (Module.End R (S i))ᵐᵒᵖ :=
      .trans (.opOp R) <| .trans (.op <| .trans (.moduleEndSelf R) e) <|
        .trans (.piMulOpposite _) (.piCongrRight fun _ => .symm .mopMatrix)
    exact ⟨⟨k,_,d,inferInstance,hd,g⟩⟩
  · rintro ⟨B⟩
    exact B.semi

namespace Blocks
variable (B : Blocks R)
lemma distinct (i j : Fin B.k) (e : B.Col i ≃ₗ[R] B.Col j) : i = j := by
  by_contra h
  obtain ⟨v,hv⟩ := exists_ne (0 : B.Col i)
  have a : B.block i 1 • v = v := by rw [action]; exact one_mulVec _
  have b : B.block i 1 • e v = 0 := by
    change B.e (B.block i 1) j *ᵥ e v = (0 : Fin (B.d j) → B.D j)
    rw [block,RingEquiv.apply_symm_apply,Pi.single_eq_of_ne (Ne.symm h)]
    exact zero_mulVec _
  exact hv (e.injective (by rw [map_zero,← b,← map_smul,a]))

/-- ring.noncomm.wedderburn.proof (b): the list of simple modules is exhaustive. -/
theorem classify (M : Type*) [AddCommGroup M] [Module R M] [IsSimpleModule R M] :
    ∃! i, Nonempty (B.Col i ≃ₗ[R] M) := by
  have := IsSimpleModule.nontrivial R M
  obtain ⟨x,hx⟩ := exists_ne (0:M)
  let f := LinearMap.toSpanSingleton R M x
  obtain ⟨a,ha⟩ : ∃ a : Σ i, Fin (B.d i), f.comp (B.put a.1 a.2) ≠ 0 := by
    by_contra! h
    have le : ⨆ a, B.P a ≤ LinearMap.ker f := by
      apply iSup_le
      rintro a _ ⟨v,rfl⟩
      exact LinearMap.congr_fun (h a) v
    rw [B.cover] at le
    exact hx (by simpa [f] using LinearMap.mem_ker.mp (le (show (1:R) ∈ (⊤ : Ideal R) from Submodule.mem_top)))
  let e := LinearEquiv.ofBijective _ ((f.comp (B.put a.1 a.2)).bijective_or_eq_zero.resolve_right ha)
  exact ⟨a.1,⟨e⟩,fun j ⟨g⟩ => B.distinct j _ (g.trans e.symm)⟩

include B in
/-- ring.noncomm.wedderburn.proof (b): sum the cyclic images of the regular module. -/
theorem allModules (M : Type*) [AddCommGroup M] [Module R M] : IsSemisimpleModule R M := by
  have := B.semi
  apply isSemisimpleModule_of_isSemisimpleModule_submodule'
    (fun x : M => IsSemisimpleModule.range (LinearMap.toSpanSingleton R M x))
  exact top_unique fun x _ => Submodule.mem_iSup_of_mem x ⟨1,one_smul R x⟩

def rightMul (i : Fin B.k) : (B.D i)ᵐᵒᵖ →+* Module.End R (B.Col i) where
  toFun d :=
    { toFun := fun v l => v l * d.unop
      map_add' := by
        intro v w
        funext l
        exact add_mul (v l) (w l) _
      map_smul' := by
        intro r v
        funext l
        change (∑ j, B.e r i l j * v j) * d.unop = ∑ j, B.e r i l j * (v j * d.unop)
        simp [Finset.sum_mul,mul_assoc] }
  map_one' := by
    apply LinearMap.ext
    intro v
    funext l
    exact mul_one (v l)
  map_zero' := by
    apply LinearMap.ext
    intro v
    funext l
    exact mul_zero (v l)
  map_add' a b := by
    apply LinearMap.ext
    intro v
    funext l
    exact mul_add (v l) a.unop b.unop
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    funext l
    exact (mul_assoc (v l) b.unop a.unop).symm

def endIso (i : Fin B.k) : (B.D i)ᵐᵒᵖ ≃+* Module.End R (B.Col i) := by
  apply RingEquiv.ofBijective (B.rightMul i)
  refine ⟨(B.rightMul i).injective, ?_⟩
  intro f
  let u : B.Col i := Pi.single 0 1
  let d := f u 0
  have act (v w : B.Col i) :
      B.block i (Matrix.of fun l m => if m = 0 then v l else 0) • w =
      (fun l => v l * w 0) := by
    rw [action]
    funext l
    simp [mulVec,dotProduct]
  have send (v : B.Col i) :
      B.block i (Matrix.of fun l m => if m = 0 then v l else 0) • u = v := by
    rw [act]
    funext l
    simp [u]
  have fixed : f u = (fun l => u l * d) := by
    exact (congrArg f (send u)).symm.trans ((map_smul f _ u).trans (act u (f u)))
  refine ⟨op d, ?_⟩
  apply LinearMap.ext
  intro v
  have e := (congrArg f (send v)).symm.trans ((map_smul f _ u).trans (act v (f u)))
  exact e.symm

lemma pair (C : Blocks R) (i : Fin B.k) (j : Fin C.k) (e : B.Col i ≃ₗ[R] C.Col j) :
    B.d i = C.d j ∧ Nonempty (B.D i ≃+* C.D j) := by
  let g := ((B.endIso i).trans e.conjRingEquiv).trans (C.endIso j).symm
  have compat (a : (B.D i)ᵐᵒᵖ) (x : B.Col i) :
      e (B.rightMul i a x) = C.rightMul j (g a) (e x) := by
    change e (B.endIso i a x) = C.endIso j (g a) (e x)
    simp [g]
  let t : (Fin (B.d i) → B.D i) ≃+ (Fin (C.d j) → C.D j) := e.toAddEquiv
  have ranks := rank_eq_of_equiv_equiv g t g.bijective compat
  refine ⟨?_,⟨(RingEquiv.opOp _).trans (g.op.trans (RingEquiv.opOp _).symm)⟩⟩
  have f : Module.finrank (B.D i)ᵐᵒᵖ (Fin (B.d i) → B.D i) =
      Module.finrank (C.D j)ᵐᵒᵖ (Fin (C.d j) → C.D j) := congrArg Cardinal.toNat ranks
  have dim (D : Type u) [DivisionRing D] (n : ℕ) :
      Module.finrank Dᵐᵒᵖ (Fin n → D) = n := by
    let l : (Fin n → D) ≃ₗ[Dᵐᵒᵖ] (Fin n → Dᵐᵒᵖ) :=
      { toFun := fun v j => op (v j)
        invFun := fun v j => (v j).unop
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [l.finrank_eq,Module.finrank_pi,Fintype.card_fin]
  simpa only [dim] using f

/-- ring.noncomm.wedderburn.proof (c): matching columns recovers both invariants. -/
theorem unique (C : Blocks R) : B.k = C.k ∧ ∃ f : Fin B.k ≃ Fin C.k,
    ∀ i, B.d i = C.d (f i) ∧ Nonempty (B.D i ≃+* C.D (f i)) := by
  choose f hf using fun i => (C.classify (B.Col i)).exists
  have bij : Function.Bijective f := by
    constructor
    · intro i j h
      obtain ⟨e⟩ := hf i
      rw [h] at e
      exact B.distinct i j (e.symm.trans (hf j).some)
    · intro j
      obtain ⟨i,⟨e⟩,_⟩ := B.classify (C.Col j)
      exact ⟨i,C.distinct _ _ ((hf i).some.trans e)⟩
  let p := Equiv.ofBijective f bij
  exact ⟨by simpa using Fintype.card_congr p,p,fun i => B.pair C i _ (hf i).some.symm⟩
end Blocks

/-- ring.noncomm.wedderburn.proof: existence, classification and uniqueness. -/
theorem certificate :
    (IsSemisimpleRing R ↔ Nonempty (Blocks R)) ∧
    ∀ B : Blocks R,
      (∀ i, IsSimpleModule R (B.Col i)) ∧
      (∀ (M : Type*) [AddCommGroup M] [Module R M] [IsSimpleModule R M],
        ∃! i, Nonempty (B.Col i ≃ₗ[R] M)) ∧
      (∀ (M : Type*) [AddCommGroup M] [Module R M], IsSemisimpleModule R M) ∧
      ∀ C : Blocks R, B.k = C.k ∧ ∃ f : Fin B.k ≃ Fin C.k,
        ∀ i, B.d i = C.d (f i) ∧ Nonempty (B.D i ≃+* C.D (f i)) :=
  ⟨decomposition,fun B => ⟨B.simple,fun M _ _ _ => B.classify M,
    fun M _ _ => B.allModules M,B.unique⟩⟩
end
end Arche.Lessons.NoncommutativeRings.Wedderburn
