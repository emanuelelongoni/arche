import Mathlib
namespace Arche.Lessons.Galois.Closure
noncomputable section
open Polynomial IntermediateField
universe u v w
variable (K : Type u) [Field K]

abbrev Index := {p : K[X] // 0 < p.degree}
abbrev R := MvPolynomial (Index K) K
def equation (i : Index K) : R K := aeval (MvPolynomial.X i) i.val

lemma proper : Ideal.span (Set.range (equation K)) ≠ ⊤ := by
  classical
  rw [Ideal.ne_top_iff_one,Ideal.span,← Set.image_univ,
    Finsupp.mem_span_image_iff_linearCombination]
  rintro ⟨v,_,hv⟩
  let P := ∏ i ∈ v.support, i.val
  have nz : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    ne_zero_of_degree_gt i.property
  have root (i : Index K) (hi : i ∈ v.support) :
      ∃ a : P.SplittingField, aeval a i.val = 0 := by
    have d : i.val ∣ P := Finset.dvd_prod_of_mem _ hi
    have sp := (SplittingField.splits P).of_dvd (Polynomial.map_ne_zero nz)
      ((map_dvd_map' _).mpr d)
    simp_rw [← eval_map_algebraMap]
    exact sp.exists_eval_eq_zero (by rw [degree_map]; exact i.property.ne')
  let points (i : Index K) := if h : i ∈ v.support then (root i h).choose else 0
  let φ : R K →ₐ[K] P.SplittingField := MvPolynomial.aeval points
  replace hv := congrArg φ hv
  rw [map_one,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,Finset.sum_eq_zero] at hv
  · exact zero_ne_one hv
  intro i hi
  rw [smul_eq_mul,map_mul,equation,← aeval_algHom_apply]
  simp only [φ,MvPolynomial.aeval_X,points,dite_eq_left hi,(root i hi).choose_spec,mul_zero]

structure Stage where
  E : Type u
  fld : Field E
attribute [instance] Stage.fld

def step : Stage.{u} :=
  let J := (Ideal.exists_le_maximal _ (proper K)).choose
  have : J.IsMaximal := (Ideal.exists_le_maximal _ (proper K)).choose_spec.1
  ⟨R K ⧸ J,Ideal.Quotient.field J⟩

def inc : K →+* (step K).E :=
  (Ideal.Quotient.mk (Ideal.exists_le_maximal _ (proper K)).choose).comp (algebraMap K (R K))

lemma nextRoot (p : K[X]) (hp : 0 < p.degree) :
    ∃ a : (step K).E, eval₂ (inc K) a p = 0 := by
  let J := (Ideal.exists_le_maximal _ (proper K)).choose
  let i : Index K := ⟨p,hp⟩
  let q := Ideal.Quotient.mk J
  refine ⟨q (MvPolynomial.X i),?_⟩
  have mem : equation K i ∈ J :=
    (Ideal.exists_le_maximal _ (proper K)).choose_spec.2 (Ideal.subset_span ⟨i,rfl⟩)
  have e := Ideal.Quotient.eq_zero_iff_mem.mpr mem
  rw [equation,aeval_def,hom_eval₂] at e
  exact e

def stage : ℕ → Stage.{u}
  | 0 => ⟨K,inferInstance⟩
  | n+1 => step (stage n).E

abbrev T (n : ℕ) := (stage K n).E
def arrow (i : ℕ) : T K i →+* T K (i+1) := inc (T K i)
def transition (i j : ℕ) (h : i ≤ j) : T K i →+* T K j :=
  Nat.leRec (motive := fun m _ => T K i →+* T K m) (RingHom.id _)
    (fun k _ f => (arrow K k).comp f) h

lemma succ (i j : ℕ) (h : i ≤ j) :
    transition K i (j+1) (Nat.le_succ_of_le h) = (arrow K j).comp (transition K i j h) := by
  unfold transition
  exact Nat.leRec_succ (motive := fun m _ => T K i →+* T K m) (RingHom.id _) (fun k _ f => (arrow K k).comp f) h

instance system : DirectedSystem (T K) (fun i j h => ⇑(transition K i j h)) where
  map_self := by intro i x; simp [transition,Nat.leRec_self]
  map_map := by
    intro k j i hij hjk x
    induction k,hjk using Nat.le_induction with
    | base => simp [transition,Nat.leRec_self]
    | succ k h ih =>
      rw [succ K j k h,succ K i k (hij.trans h),RingHom.comp_apply,RingHom.comp_apply,ih]

abbrev UnionF := Ring.DirectLimit (T K) (fun i j h => ⇑(transition K i j h))
instance unionField : Field (UnionF K) := Field.DirectLimit.field _ (transition K)
abbrev put := Ring.DirectLimit.of (T K) (fun i j h => ⇑(transition K i j h))
lemma closed : IsAlgClosed (UnionF K) := by
  apply IsAlgClosed.of_exists_root
  intro p _ irr
  obtain ⟨i,f,rfl⟩ := Ring.DirectLimit.Polynomial.exists_of (f' := transition K) p
  have pos := degree_pos_of_irreducible irr
  rw [degree_map] at pos
  obtain ⟨x,hx⟩ := nextRoot (T K i) f pos
  change T K (i+1) at x
  change eval₂ (arrow K i) x f = 0 at hx
  have link : (put K (i+1)).comp (arrow K i) = put K i := by
    ext a
    have h := Ring.DirectLimit.of_f (G := T K) (f := fun i j h => ⇑(transition K i j h))
      (Nat.le_succ i) a
    rw [succ K i i le_rfl] at h
    rw [RingHom.comp_apply]
    simpa [transition,put,Nat.leRec_self] using h
  refine ⟨put K (i+1) x,?_⟩
  have e := congrArg (put K (i+1)) hx
  rw [hom_eval₂,link,map_zero] at e
  rw [eval_map]; exact e

lemma algebraicPart (E : Type u) [Field E] [Algebra K E] [IsAlgClosed E] :
    IsAlgClosure K (algebraicClosure K E) := by
  refine ⟨IsAlgClosed.of_exists_root _ ?_,algebraicClosure.isAlgebraic K E⟩
  intro p hm hi
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero E p (degree_pos_of_irreducible hi).ne'
  have integral : IsIntegral (algebraicClosure K E) x := ⟨_,hm,hx⟩
  have mem : x ∈ algebraicClosure K E :=
    mem_algebraicClosure_iff'.mpr (isIntegral_trans x integral)
  refine ⟨⟨x,mem⟩,(algebraMap (algebraicClosure K E) E).injective ?_⟩
  rw [← eval₂_hom,map_zero]
  exact hx

/-- fld.galois.closure.proof-by-artin and fld.galois.closure.proof-by-a-large-set, uniqueness. -/
theorem uniqueness (C : Type v) (D : Type w) [Field C] [Field D] [Algebra K C] [Algebra K D]
    [IsAlgClosure K C] [IsAlgClosure K D] : Nonempty (C ≃ₐ[K] D) := by
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed D := IsAlgClosure.isAlgClosed K
  obtain ⟨m,hm⟩ := zorn_le_nonempty (α := Lifts K C D)
    (fun c hc _ => Lifts.exists_upper_bound c hc)
  have top : m.carrier = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,le,mem⟩ := m.exists_lift_of_splits (Algebra.IsIntegral.isIntegral (R := K) x)
      (IsAlgClosed.splits _)
    exact (hm le).1 mem
  let f : C →ₐ[K] D := m.emb.comp ((equivOfEq top).trans topEquiv).symm.toAlgHom
  let := f.toAlgebra
  have : IsScalarTower K C D := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have : Algebra.IsIntegral C D := ⟨fun x => (Algebra.IsIntegral.isIntegral (R := K) x).tower_top⟩
  exact ⟨AlgEquiv.ofBijective f (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := C))⟩

/-- fld.galois.closure.proof-by-artin. Iterate the simultaneous root quotient, then take the algebraic part. -/
theorem artin : ∃ (E : Type u) (_ : Field E) (_ : Algebra K E), IsAlgClosure K E := by
  let : Algebra K (UnionF K) := (show K →+* UnionF K from put K 0).toAlgebra
  have := closed K
  exact ⟨algebraicClosure K (UnionF K),inferInstance,inferInstance,algebraicPart K _⟩



open Cardinal
abbrev Ω := Set (K[X] × ℕ)

lemma size (E : Type u) [Field E] [Algebra K E] [Algebra.IsAlgebraic K E] :
    #E < #(Ω K) := by
  classical
  have b := Algebra.IsAlgebraic.cardinalMk_le_sigma_polynomial K E
  let code (p : K[X]) : {x : E // x ∈ p.aroots E} ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  let f : (Σ p : K[X], {x : E // x ∈ p.aroots E}) → K[X] × ℕ :=
    fun z => (z.1,code z.1 z.2)
  have inj : Function.Injective f := by
    rintro ⟨p,x⟩ ⟨q,y⟩ h
    obtain ⟨rfl,e⟩ := Prod.mk.inj h
    exact congrArg (Sigma.mk p) ((code p).injective e)
  unfold Ω
  rw [mk_set]
  exact (b.trans (mk_le_of_injective inj)).trans_lt (cantor _)

structure Copy where
  E : Type u
  fld : Field E
  alg : Algebra K E
  integral : Algebra.IsAlgebraic K E
  label : E ↪ Ω K
attribute [instance] Copy.fld Copy.alg Copy.integral
variable {K}

instance : Preorder (Copy K) where
  le A B := ∃ f : A.E →ₐ[K] B.E, ∀ x, B.label (f x) = A.label x
  le_refl _ := ⟨AlgHom.id _ _,fun _ => rfl⟩
  le_trans _ _ _ := by
    rintro ⟨f,h⟩ ⟨g,k⟩
    exact ⟨g.comp f,fun x => (k _).trans (h x)⟩

def up {A B : Copy K} (h : A ≤ B) : A.E →ₐ[K] B.E := Classical.choose h
lemma compat {A B : Copy K} (h : A ≤ B) (x : A.E) : B.label (up h x) = A.label x :=
  Classical.choose_spec h x

section Chain
variable (c : Set (Copy K)) [Nonempty c] [IsDirectedOrder c]
abbrev V (i : c) := i.val.E
def move (i j : c) (h : i ≤ j) : V c i →+* V c j := (up (A := i.val) (B := j.val) h).toRingHom
omit [Nonempty c] [IsDirectedOrder c] in
lemma labels {i j : c} (h : i ≤ j) (x : V c i) :
    j.val.label (move c i j h x) = i.val.label x := compat h x

instance coherent : DirectedSystem (V c) (fun i j h => ⇑(move c i j h)) where
  map_self := by intro i x; exact i.val.label.injective (labels c le_rfl x)
  map_map := by
    intro k j i h g x
    apply k.val.label.injective
    rw [labels,labels,labels]

abbrev D := Ring.DirectLimit (V c) (fun i j h => ⇑(move c i j h))
abbrev joinMap := Ring.DirectLimit.of (V c) (fun i j h => ⇑(move c i j h))
instance limitField : Field (D c) := Field.DirectLimit.field _ (move c)

lemma same {i j : c} (x : V c i) (y : V c j) :
    joinMap c i x = joinMap c j y ↔ i.val.label x = j.val.label y := by
  obtain ⟨k,hi,hj⟩ := exists_ge_ge i j
  have eq {a : c} (h : a ≤ k) (v : V c a) :
      joinMap c k (move c a k h v) = joinMap c a v := Ring.DirectLimit.of_f h v
  rw [← eq hi,← eq hj,(joinMap c k).injective.eq_iff,
    ← k.val.label.injective.eq_iff,labels,labels]

lemma bounded : BddAbove c := by
  classical
  choose i a ha using (fun z : D c => Ring.DirectLimit.exists_of z)
  let tag (z : D c) := (i z).val.label (a z)
  have inj : Function.Injective tag := by
    intro x y h
    exact (ha x).symm.trans (((same c _ _).mpr h).trans (ha y))
  let U := Set.range tag
  let e : U ≃ D c := (Equiv.ofInjective tag inj).symm
  let t := Classical.arbitrary c
  let base := (joinMap c t).comp (algebraMap K (V c t))
  let := base.toAlgebra
  have comm (j : c) (x : K) :
      joinMap c j (algebraMap K (V c j) x) = base x := by
    obtain ⟨k,hj,ht⟩ := exists_ge_ge j t
    apply (same c _ _).mpr
    rw [← labels c hj,← labels c ht]
    exact congrArg k.val.label (((up (A := j.val) (B := k.val) hj).commutes x).trans
      ((up (A := t.val) (B := k.val) ht).commutes x).symm)
  let f (j : c) : V c j →ₐ[K] D c := { joinMap c j with commutes' := comm j }
  have : Algebra.IsAlgebraic K (D c) := by
    constructor
    intro z
    rw [← ha z]
    exact IsAlgebraic.algHom (f (i z)) (Algebra.IsAlgebraic.isAlgebraic _)
  let : Field U := e.field
  let : Algebra K U := e.algebra K
  let iso : U ≃ₐ[K] D c := e.algEquiv K
  have alg : Algebra.IsAlgebraic K U := iso.symm.isAlgebraic
  refine ⟨⟨U,inferInstance,inferInstance,alg,Function.Embedding.subtype _⟩,?_⟩
  intro B hB
  let j : c := ⟨B,hB⟩
  refine ⟨iso.symm.toAlgHom.comp (f j),fun x => ?_⟩
  change tag (joinMap c j x) = j.val.label x
  exact (same c _ _).mp (ha _)
end Chain

lemma extendLabels (A : Copy K) (B : Type u) [Field B] [Algebra K B]
    [Algebra.IsAlgebraic K B] (f : A.E →ₐ[K] B) :
    ∃ g : B ↪ Ω K, ∀ x, g (f x) = A.label x := by
  classical
  have h : #(Set.range A.label) < #(Ω K) := mk_range_le.trans_lt (size K A.E)
  have room : #B ≤ #((Set.range A.label)ᶜ : Set (Ω K)) := by
    rw [mk_compl_of_infinite _ h]
    exact (size K B).le
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp room
  let g (y : B) := if h : ∃ x, f x = y then A.label h.choose else (j y).val
  have old (x : A.E) : g (f x) = A.label x := by
    unfold g
    rw [dite_eq_left (show ∃ y, f y = f x from ⟨x,rfl⟩)]
    exact congrArg A.label (f.injective (Classical.choose_spec (show ∃ y, f y = f x from ⟨x,rfl⟩)))
  refine ⟨⟨g,?_⟩,old⟩
  intro x y he
  unfold g at he
  split_ifs at he with hx hy hy
  · exact hx.choose_spec.symm.trans ((congrArg f (A.label.injective he)).trans hy.choose_spec)
  · exact ((j y).property ⟨_,he⟩).elim
  · exact ((j x).property ⟨_,he.symm⟩).elim
  · exact j.injective (Subtype.ext he)

lemma maximalClosed (A : Copy K) (maximal : IsMax A) : IsAlgClosed A.E := by
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  have : Fact (Irreducible p) := ⟨hp⟩
  let B := AdjoinRoot p
  have : FiniteDimensional A.E B := (AdjoinRoot.powerBasis hp.ne_zero).finite
  have := Algebra.IsAlgebraic.trans K A.E B
  let f := IsScalarTower.toAlgHom K A.E B
  obtain ⟨g,hg⟩ := extendLabels A B f
  let C : Copy K := ⟨B,inferInstance,inferInstance,inferInstance,g⟩
  have le : A ≤ C := ⟨f,hg⟩
  let a := AdjoinRoot.root p
  let b := up (maximal le) a
  have eq : f b = a := g.injective ((hg b).trans (compat (maximal le) a))
  refine ⟨b,f.injective ?_⟩
  change algebraMap A.E B (eval b p) = algebraMap A.E B 0
  rw [← eval₂_hom,map_zero,show algebraMap A.E B b = a from eq,AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.eval₂_root p

variable (K)
/-- fld.galois.closure.proof-by-a-large-set. Zorn on algebraic fields labelled in the powerset. -/
theorem largeSet : ∃ (E : Type u) (_ : Field E) (_ : Algebra K E), IsAlgClosure K E := by
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp (size K K).le
  have : Nonempty (Copy K) := ⟨⟨K,inferInstance,inferInstance,inferInstance,j⟩⟩
  obtain ⟨A,hA⟩ := zorn_le_nonempty (α := Copy K) (by
    intro c hc ne
    have := ne.to_subtype
    have := hc.directedOn.isDirectedOrder
    exact bounded c)
  exact ⟨A.E,A.fld,A.alg,⟨maximalClosed A hA,A.integral⟩⟩
