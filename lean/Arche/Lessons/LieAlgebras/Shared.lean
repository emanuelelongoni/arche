import Arche.Lessons.LieAlgebras.Sl2

/-! Representations of Lie algebras as homomorphisms `L → gl(V)`, their sums and isomorphisms, and the
passage between representations of `sl₂(ℂ)` and three operators with the three brackets of `Sl2.lean`. -/
noncomputable section
namespace Arche.Lessons.LieAlgebras.Shared
open Module Module.End
open Sl2 (Space up down wt unitVec)
attribute [local instance 100] LieRing.ofAssociativeRing

section general
variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]
variable {V W X : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X]

/-- A representation of `L` on `V`: a homomorphism of Lie algebras `L → gl(V)`. -/
abbrev Rep (K L V : Type*) [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V] :=
  L →ₗ⁅K⁆ Module.End K V

/-- Isomorphic representations. -/
def Iso (ρ : Rep K L V) (σ : Rep K L W) : Prop :=
  ∃ T : V ≃ₗ[K] W, ∀ x v, T (ρ x v) = σ x (T v)

lemma Iso.refl (ρ : Rep K L V) : Iso ρ ρ := ⟨.refl K V,fun _ _ => rfl⟩
lemma Iso.symm {ρ : Rep K L V} {σ : Rep K L W} (h : Iso ρ σ) : Iso σ ρ := by
  obtain ⟨T,h⟩ := h
  exact ⟨T.symm,fun x v => T.injective (by rw [h]; simp)⟩
lemma Iso.trans {ρ : Rep K L V} {σ : Rep K L W} {τ : Rep K L X} (h : Iso ρ σ) (g : Iso σ τ) :
    Iso ρ τ := by
  obtain ⟨T,h⟩ := h
  obtain ⟨S,g⟩ := g
  exact ⟨T.trans S,fun x v => by simp [h,g]⟩

/-- Irreducible: the space is not `0`, and only `0` and the whole space are invariant. -/
def Irreducible (ρ : Rep K L V) : Prop :=
  Nontrivial V ∧ ∀ S : Submodule K V, (∀ x, S ≤ S.comap (ρ x)) → S = ⊥ ∨ S = ⊤

variable {ι κ : Type*} {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]

/-- An operator on each of the spaces gives one on the product of finitely many (or all) of them. -/
def each (A : ∀ i, Module.End K (U i)) : Module.End K (∀ i, U i) :=
  LinearMap.pi fun i => (A i).comp (LinearMap.proj i)

@[simp] lemma each_apply (A : ∀ i, Module.End K (U i)) (x : ∀ i, U i) (i : ι) :
    each A x i = A i (x i) := rfl

/-- The direct sum of representations. For a finite index set the direct sum of the spaces is their
product. -/
def sum (σ : ∀ i, Rep K L (U i)) : Rep K L (∀ i, U i) where
  toFun x := each fun i => σ i x
  map_add' x y := by ext v i; simp
  map_smul' c x := by ext v i; simp
  map_lie' {x y} := by ext v i; simp [LieRing.of_associative_ring_bracket]

@[simp] lemma sum_apply (σ : ∀ i, Rep K L (U i)) (x : L) (v : ∀ i, U i) (i : ι) :
    sum σ x v i = σ i x (v i) := rfl

lemma sumIso {U' : ι → Type*} [∀ i, AddCommGroup (U' i)] [∀ i, Module K (U' i)]
    {σ : ∀ i, Rep K L (U i)} {σ' : ∀ i, Rep K L (U' i)} (h : ∀ i, Iso (σ i) (σ' i)) :
    Iso (sum σ) (sum σ') := by
  choose T h using h
  exact ⟨LinearEquiv.piCongrRight T,fun x v => by ext i; simp [h]⟩

/-- The order of the summands does not matter. -/
lemma sumReindex (σ : ∀ i, Rep K L (U i)) (e : κ ≃ ι) :
    Iso (sum fun k => σ (e k)) (sum σ) := by
  refine Iso.symm ⟨.ofBijective (LinearMap.pi fun k => LinearMap.proj (e k)) ⟨fun x y h => ?_,fun y => ?_⟩,
    fun x v => rfl⟩
  · funext i
    obtain ⟨k,rfl⟩ := e.surjective i
    exact congrFun h k
  · refine ⟨fun i => cast (congrArg U (e.apply_symm_apply i)) (y (e.symm i)),funext fun k => ?_⟩
    change cast _ (y (e.symm (e k))) = y k
    have (j : κ) (h : j = k) (h' : U (e j) = U (e k)) : cast h' (y j) = y k := by subst h; rfl
    exact this _ (e.symm_apply_apply k) _

/-- Two families of numbers in which each number occurs equally often differ by the order. -/
lemma reorder {ι κ : Type*} [Finite ι] [Finite κ] (l : ι → ℕ) (l' : κ → ℕ)
    (h : ∀ k, Nat.card {i // l i = k} = Nat.card {j // l' j = k}) :
    ∃ e : ι ≃ κ, ∀ i, l' (e i) = l i := by
  let e k := (Finite.card_eq.mp (h k)).some
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩
end general

section operators
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Three operators with `[h,e] = 2e`, `[h,f] = -2f` and `[e,f] = h`. -/
structure Triple (H E F : Module.End ℂ V) : Prop where
  he : ∀ x, H (E x) = E (H x) + (2:ℂ) • E x
  hf : ∀ x, H (F x) = F (H x) + (-2:ℂ) • F x
  ef : ∀ x, E (F x) = F (E x) + H x

lemma triple (m : ℕ) : Triple (wt m) (up m) (down m) :=
  ⟨fun x => (Sl2.relations m x).1,fun x => (Sl2.relations m x).2.1,fun x => (Sl2.relations m x).2.2⟩

lemma Triple.restrict {H E F : Module.End ℂ V} (t : Triple H E F) {S : Submodule ℂ V}
    (sh : ∀ x ∈ S, H x ∈ S) (se : ∀ x ∈ S, E x ∈ S) (sf : ∀ x ∈ S, F x ∈ S) :
    Triple (H.restrict sh) (E.restrict se) (F.restrict sf) :=
  ⟨fun x => Subtype.ext (t.he x),fun x => Subtype.ext (t.hf x),fun x => Subtype.ext (t.ef x)⟩

lemma Triple.each {ι : Type*} {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    {H E F : ∀ i, Module.End ℂ (U i)} (t : ∀ i, Triple (H i) (E i) (F i)) :
    Triple (each H) (Shared.each E) (Shared.each F) :=
  ⟨fun _ => funext fun i => (t i).he _,fun _ => funext fun i => (t i).hf _,
    fun _ => funext fun i => (t i).ef _⟩

/-- `sl₂(ℂ)`: the complex 2×2 matrices of trace 0. -/
abbrev sl2 := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ

lemma memSl2 {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A 0 0 + A 1 1 = 0) :
    A ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := by
  change Matrix.trace A = 0
  rw [Matrix.trace_fin_two,h]

def h : sl2 := ⟨!![1,0;0,-1],memSl2 (by simp)⟩
def e : sl2 := ⟨!![0,1;0,0],memSl2 (by simp)⟩
def f : sl2 := ⟨!![0,0;1,0],memSl2 (by simp)⟩

lemma trace (x : sl2) : x.val 1 1 = -x.val 0 0 := by
  have : Matrix.trace x.val = 0 := x.prop
  rw [Matrix.trace_fin_two] at this
  exact eq_neg_of_add_eq_zero_right this

lemma expand (x : sl2) : x = x.val 0 0 • h + x.val 0 1 • e + x.val 1 0 • f := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h,e,f,trace]

lemma brackets : ⁅h,e⁆ = (2:ℂ) • e ∧ ⁅h,f⁆ = (-2:ℂ) • f ∧ ⁅e,f⁆ = h := by
  refine ⟨?_,?_,?_⟩ <;> apply Subtype.ext <;>
    rw [LieAlgebra.SpecialLinear.sl_bracket] <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [h,e,f] <;> norm_num

/-- A representation of `sl₂(ℂ)` gives three such operators. -/
lemma ofRep (ρ : Rep ℂ sl2 V) : Triple (ρ h) (ρ e) (ρ f) := by
  have key {x y z : sl2} (g : ⁅x,y⁆ = z) (v : V) : ρ x (ρ y v) = ρ y (ρ x v) + ρ z v := by
    rw [← g,LieHom.map_lie,LieRing.of_associative_ring_bracket]
    simp
  exact ⟨fun v => by simpa using key brackets.1 v,fun v => by simpa using key brackets.2.1 v,
    key brackets.2.2⟩

lemma repExpand (ρ : Rep ℂ sl2 V) (x : sl2) (v : V) :
    ρ x v = x.val 0 0 • ρ h v + x.val 0 1 • ρ e v + x.val 1 0 • ρ f v := by
  conv_lhs => rw [expand x]
  simp

/-- Three such operators give a representation of `sl₂(ℂ)`. -/
def toRep {H E F : Module.End ℂ V} (t : Triple H E F) : Rep ℂ sl2 V where
  toFun x := x.val 0 0 • H + x.val 0 1 • E + x.val 1 0 • F
  map_add' x y := by
    have (i j : Fin 2) : (x + y).val i j = x.val i j + y.val i j := rfl
    simp only [this]; module
  map_smul' c x := by
    have (i j : Fin 2) : (c • x).val i j = c * x.val i j := rfl
    simp only [this,RingHom.id_apply]; module
  map_lie' {x y} := by
    ext v
    rw [LieAlgebra.SpecialLinear.sl_bracket,LieRing.of_associative_ring_bracket]
    simp only [Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two,trace,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.sub_apply,mul_apply_eq_comp,map_add,map_smul,t.he,t.hf,t.ef]
    module

@[simp] lemma toRep_h {H E F : Module.End ℂ V} (t : Triple H E F) : toRep t h = H := by
  ext v; simp [toRep,h]
@[simp] lemma toRep_e {H E F : Module.End ℂ V} (t : Triple H E F) : toRep t e = E := by
  ext v; simp [toRep,e]
@[simp] lemma toRep_f {H E F : Module.End ℂ V} (t : Triple H E F) : toRep t f = F := by
  ext v; simp [toRep,f]

/-- To compare two representations it is enough to look at `h`, `e` and `f`. -/
lemma isoOf {ρ : Rep ℂ sl2 V} {σ : Rep ℂ sl2 W} (T : V ≃ₗ[ℂ] W) (th : ∀ v, T (ρ h v) = σ h (T v))
    (te : ∀ v, T (ρ e v) = σ e (T v)) (tf : ∀ v, T (ρ f v) = σ f (T v)) : Iso ρ σ :=
  ⟨T,fun x v => by rw [repExpand ρ,repExpand σ]; simp [th,te,tf]⟩

/-- The representation `V_m` of ring.lie.sl2, with the basis `v_k = unitVec m k`. -/
def model (m : ℕ) : Rep ℂ sl2 (Space m) := toRep (triple m)

lemma modelIrreducible (m : ℕ) : Irreducible (model m) := by
  refine ⟨inferInstance,fun S hS => or_iff_not_imp_left.mpr fun ne => Sl2.irreducible m S ?_ ?_ ne⟩
  · change S ≤ _; simpa [model] using hS e
  · change S ≤ _; simpa [model] using hS f

lemma modelDim (m : ℕ) : finrank ℂ (Space m) = m + 1 := by simp

lemma modelIso {l m : ℕ} : Iso (model l) (model m) ↔ l = m := by
  refine ⟨fun ⟨T,_⟩ => ?_,fun h => h ▸ Iso.refl _⟩
  have := T.finrank_eq
  rw [modelDim,modelDim] at this
  omega

/-- ring.lie.sl2: an irreducible representation of finite dimension is some `V_m`. -/
lemma irreducibleIso [FiniteDimensional ℂ V] {ρ : Rep ℂ sl2 V} (ir : Irreducible ρ) :
    ∃ m, Iso (model m) ρ := by
  have := ir.1
  have t := ofRep ρ
  obtain ⟨a,v,hn,hv,hh⟩ := Sl2.highest (ρ h) (ρ e) t.he
  obtain ⟨m,T,rfl,inj,_,th,te,tf⟩ := Sl2.embedding (ρ h) (ρ e) (ρ f) hh hv hn t.hf t.ef
  have onto : LinearMap.range T = ⊤ := by
    refine (ir.2 _ fun x => ?_).resolve_left fun g => ?_
    · rintro _ ⟨y,rfl⟩
      refine Submodule.mem_comap.mpr ⟨model m x y,?_⟩
      rw [repExpand ρ,repExpand (model m)]
      simp only [model,toRep_h,toRep_e,toRep_f,map_add,map_smul]
      rw [← LinearMap.comp_apply T,← LinearMap.comp_apply T,← LinearMap.comp_apply T,th,te,tf]
      rfl
    · have z : T (unitVec m 0) = 0 := by
        have : T (unitVec m 0) ∈ LinearMap.range T := ⟨_,rfl⟩
        rwa [g,Submodule.mem_bot] at this
      have := congrFun (inj (z.trans (map_zero T).symm)) 0
      simp [unitVec] at this
  refine ⟨m,isoOf (.ofBijective T ⟨inj,LinearMap.range_eq_top.mp onto⟩) (fun y => ?_) (fun y => ?_)
    fun y => ?_⟩
  · rw [model,toRep_h]; exact LinearMap.congr_fun th y
  · rw [model,toRep_e]; exact LinearMap.congr_fun te y
  · rw [model,toRep_f]; exact LinearMap.congr_fun tf y

/-- If `H` has a basis of eigenvectors, the eigenvalues in this basis are the roots of the
characteristic polynomial, and they count the dimensions of the eigenspaces. -/
lemma diagonal [FiniteDimensional ℂ V] {κ : Type*} [Fintype κ] {H : Module.End ℂ V} (b : Basis κ ℂ V) (d : κ → ℂ)
    (hb : ∀ k, H (b k) = d k • b k) (μ : ℂ) :
    H.charpoly.roots = Finset.univ.val.map d ∧ maxGenEigenspace H μ = eigenspace H μ ∧
      finrank ℂ (eigenspace H μ) = Nat.card {k // d k = μ} := by
  classical
  have e : H = Matrix.toLin b b (Matrix.diagonal d) := by
    refine b.ext fun k => ?_
    simp [hb,Matrix.toLin_self,Matrix.diagonal_apply]
  have r : H.charpoly.roots = Finset.univ.val.map d := by
    rw [e,Matrix.charpoly_toLin,Matrix.charpoly_diagonal]
    exact Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map d) |> fun h => by
      simpa [Multiset.map_map] using h
  have g : maxGenEigenspace H μ = eigenspace H μ := by
    rw [e]; exact Matrix.maxGenEigenspace_toLin_diagonal_eq_eigenspace d b
  refine ⟨r,g,?_⟩
  rw [← g,LinearMap.finrank_maxGenEigenspace_eq,← Polynomial.count_roots,r,Multiset.count_map,
    Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [eq_comm (a := μ)]
  rfl
end operators

end Arche.Lessons.LieAlgebras.Shared
