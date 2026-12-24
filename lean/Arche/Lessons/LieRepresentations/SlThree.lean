import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Arche.Lessons.LieRepresentations.Highest

set_option linter.unusedSectionVars false
namespace Arche.Lessons.LieRepresentations.SlThree
open LieModule Module Sl3 Highest
open scoped TensorProduct
noncomputable section

/-! ### Step 1. Existence -/
/-- ℂ³ with the multiplication of matrices and vectors. -/
abbrev Column := Fin 3 → ℂ
lemma column (x : L) (w : Column) : ⁅x,w⁆ = x.val.mulVec w := rfl

/-- The dual space with (xφ)(w) = -φ(xw). -/
abbrev Row := Column →ₗ[ℂ] ℂ
lemma row (x : L) (φ : Row) (w : Column) : ⁅x,φ⁆ w = -φ ⁅x,w⁆ := rfl

/-- The basis u_1, u_2, u_3, with the indices 0, 1, 2. -/
def u (i : Fin 3) : Column := Pi.single i 1
/-- The three coordinates ζ_1, ζ_2, ζ_3. -/
def ζ (i : Fin 3) : Row := LinearMap.proj i

macro "columns" : tactic => `(tactic| (
  rw [column]
  simp only [h₁_val,h₂_val,e₁_val,e₂_val,f₁_val,f₂_val]
  ext i
  fin_cases i <;> simp [u,Matrix.mulVec,dotProduct,Fin.sum_univ_three]))

macro "rows" : tactic => `(tactic| (
  apply LinearMap.ext
  intro w
  rw [row,column]
  simp [ζ,h₁_val,h₂_val,e₁_val,e₂_val,f₁_val,f₂_val,Matrix.mulVec,dotProduct,Fin.sum_univ_three]))

/-- The first basis vector has the highest weight (1,0). -/
lemma u_highest : IsHighest (u 0) 1 0 := by
  refine ⟨fun z => ?_,⟨by columns,by columns⟩,by columns,by columns⟩
  have := congrFun z 0
  simp [u] at this

/-- The third coordinate has the highest weight (0,1). -/
lemma ζ_highest : IsHighest (ζ 2) 0 1 := by
  refine ⟨fun z => ?_,⟨by rows,by rows⟩,by rows,by rows⟩
  have := LinearMap.congr_fun z (u 2)
  simp [u,ζ] at this

section Tensor
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]

lemma tmul_ne {v : V} {w : W} (nv : v ≠ 0) (nw : w ≠ 0) : v ⊗ₜ[ℂ] w ≠ 0 := by
  obtain ⟨φ,hφ⟩ : ∃ φ : V →ₗ[ℂ] ℂ, φ v ≠ 0 := by
    by_contra c; push Not at c
    exact nv ((Module.forall_dual_apply_eq_zero_iff ℂ v).mp c)
  obtain ⟨ψ,hψ⟩ : ∃ ψ : W →ₗ[ℂ] ℂ, ψ w ≠ 0 := by
    by_contra c; push Not at c
    exact nw ((Module.forall_dual_apply_eq_zero_iff ℂ w).mp c)
  intro z
  have t := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map φ ψ) z
  rw [LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.mul'_apply,map_zero] at t
  exact mul_ne_zero hφ hψ t

/-- A product of vectors of highest weight is one again, and the weights add. -/
lemma tensor {v : V} {w : W} {a b c d : ℂ} (hv : IsHighest v a b) (hw : IsHighest w c d) :
    IsHighest (v ⊗ₜ[ℂ] w) (a+c) (b+d) := by
  obtain ⟨nv,⟨v1,v2⟩,v3,v4⟩ := hv
  obtain ⟨nw,⟨w1,w2⟩,w3,w4⟩ := hw
  refine ⟨tmul_ne nv nw,⟨?_,?_⟩,?_,?_⟩ <;> rw [TensorProduct.LieModule.lie_tmul_right]
  · rw [v1,w1,add_smul,TensorProduct.tmul_smul,← TensorProduct.smul_tmul']
  · rw [v2,w2,add_smul,TensorProduct.tmul_smul,← TensorProduct.smul_tmul']
  · rw [v3,w3,TensorProduct.zero_tmul,TensorProduct.tmul_zero,add_zero]
  · rw [v4,w4,TensorProduct.zero_tmul,TensorProduct.tmul_zero,add_zero]
end Tensor

/-- A representation of finite dimension together with its space. -/
structure Rep where
  V : Type
  [group : AddCommGroup V]
  [module : Module ℂ V]
  [ring : LieRingModule L V]
  [lie : LieModule ℂ L V]
  [finite : FiniteDimensional ℂ V]
attribute [instance] Rep.group Rep.module Rep.ring Rep.lie Rep.finite

/-- ℂ with the action zero. -/
def one : Rep :=
  letI := Maps.zeroRing L
  letI := Maps.zeroModule L
  { V := ℂ }
lemma one_lie (x : L) (c : one.V) : ⁅x,c⁆ = 0 := rfl
/-- Each vector except 0 has the highest weight (0,0) there. -/
lemma one_highest {c : one.V} (nc : c ≠ 0) : IsHighest c 0 0 :=
  ⟨nc,⟨by rw [one_lie,zero_smul],by rw [one_lie,zero_smul]⟩,one_lie _ _,one_lie _ _⟩
lemma one_exists : ∃ c : one.V, c ≠ 0 := ⟨(1:ℂ),(one_ne_zero : (1:ℂ) ≠ 0)⟩

/-- a copies of ℂ³ and b copies of the dual space, multiplied to ℂ with the action zero. -/
def duals : ℕ → Rep
  | 0 => one
  | b+1 => { V := Row ⊗[ℂ] (duals b).V }
@[inherit_doc duals]
def tensors : ℕ → ℕ → Rep
  | 0, b => duals b
  | a+1, b => { V := Column ⊗[ℂ] (tensors a b).V }

/-- The product of a factors u_1 and b factors ζ_3 has the highest weight (a,b). -/
lemma product (a b : ℕ) : ∃ v : (tensors a b).V, IsHighest v (a:ℂ) (b:ℂ) := by
  induction a with
  | zero =>
    induction b with
    | zero =>
      obtain ⟨c,nc⟩ := one_exists
      rw [Nat.cast_zero]
      exact ⟨c,one_highest nc⟩
    | succ b ih =>
      obtain ⟨v,hv⟩ := ih
      have t := tensor ζ_highest hv
      rw [zero_add,add_comm (1:ℂ)] at t
      change ∃ v : Row ⊗[ℂ] (duals b).V, IsHighest v _ _
      exact ⟨ζ 2 ⊗ₜ v,by rw [Nat.cast_succ]; exact t⟩
  | succ a ih =>
    obtain ⟨v,hv⟩ := ih
    have t := tensor u_highest hv
    rw [zero_add,add_comm (1:ℂ)] at t
    change ∃ v : Column ⊗[ℂ] (tensors a b).V, IsHighest v _ _
    exact ⟨u 0 ⊗ₜ v,by rw [Nat.cast_succ]; exact t⟩

/-- The representation V(a,b): the subspace that this product generates. -/
def Vab (a b : ℕ) : Rep := { V := gen (product a b).choose_spec }

instance (a b : ℕ) : IsIrreducible ℂ L (Vab a b).V := irreducible (product a b).choose_spec

lemma Vab_highest (a b : ℕ) : ∃ v : (Vab a b).V, IsHighest v (a:ℂ) (b:ℂ) := by
  have hv := (product a b).choose_spec
  exact ⟨⟨_,mem_gen hv⟩,fun z => hv.1 (congrArg Subtype.val z),
    ⟨Subtype.ext hv.2.1.1,Subtype.ext hv.2.1.2⟩,Subtype.ext hv.2.2.1,Subtype.ext hv.2.2.2⟩

/-! ### Step 2. Uniqueness -/
section Unique
universe u₁ u₂
variable {V : Type u₁} {V' : Type u₂} [AddCommGroup V] [Module ℂ V] [LieRingModule L V]
  [LieModule ℂ L V] [AddCommGroup V'] [Module ℂ V'] [LieRingModule L V'] [LieModule ℂ L V']

/-- The action on V ⊕ V' in both components. -/
instance sumRing : LieRingModule L (V × V') where
  bracket x p := (⁅x,p.1⁆,⁅x,p.2⁆)
  add_lie x y p := Prod.ext (add_lie x y p.1) (add_lie x y p.2)
  lie_add x p q := Prod.ext (lie_add x p.1 q.1) (lie_add x p.2 q.2)
  leibniz_lie x y p := Prod.ext (leibniz_lie x y p.1) (leibniz_lie x y p.2)
instance sumModule : LieModule ℂ L (V × V') where
  smul_lie c x p := Prod.ext (smul_lie c x p.1) (smul_lie c x p.2)
  lie_smul c x p := Prod.ext (lie_smul c x p.1) (lie_smul c x p.2)

def first : V × V' →ₗ⁅ℂ,L⁆ V := { LinearMap.fst ℂ V V' with map_lie' := rfl }
def second : V × V' →ₗ⁅ℂ,L⁆ V' := { LinearMap.snd ℂ V V' with map_lie' := rfl }

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] [IsIrreducible ℂ L V]
  [IsIrreducible ℂ L V']

/-- Step 2. The vector (v,v') generates an irreducible subspace W of V ⊕ V', and both
projections from W are isomorphisms. -/
lemma same_weight {v : V} {v' : V'} {a b : ℂ} (hv : IsHighest v a b) (hv' : IsHighest v' a b) :
    Nonempty (V ≃ₗ⁅ℂ,L⁆ V') := by
  have hw : IsHighest (v,v') a b := ⟨fun z => hv.1 (congrArg Prod.fst z),
    ⟨Prod.ext hv.2.1.1 hv'.2.1.1,Prod.ext hv.2.1.2 hv'.2.1.2⟩,Prod.ext hv.2.2.1 hv'.2.2.1,
    Prod.ext hv.2.2.2 hv'.2.2.2⟩
  have := irreducible hw
  let p : gen hw →ₗ⁅ℂ,L⁆ V := first.comp (gen hw).incl
  let q : gen hw →ₗ⁅ℂ,L⁆ V' := second.comp (gen hw).incl
  have hp : p ⟨_,mem_gen hw⟩ ≠ 0 := hv.1
  have hq : q ⟨_,mem_gen hw⟩ ≠ 0 := hv'.1
  exact ⟨(Maps.equivOf p ⟨Maps.injective_of_ne p hp,Maps.surjective_of_ne p hp⟩).symm.trans
    (Maps.equivOf q ⟨Maps.injective_of_ne q hq,Maps.surjective_of_ne q hq⟩)⟩

/-- An isomorphism keeps the weight of a vector of highest weight. -/
lemma transport (T : V ≃ₗ⁅ℂ,L⁆ V') {v : V} {a b : ℂ} (hv : IsHighest v a b) :
    IsHighest (T v) a b := by
  have m (y : L) : ⁅y,T v⁆ = T ⁅y,v⁆ := (T.toLieModuleHom.map_lie y v).symm
  refine ⟨fun z => hv.1 (T.injective (z.trans (map_zero T).symm)),⟨?_,?_⟩,?_,?_⟩
  · rw [m,hv.2.1.1,map_smul]
  · rw [m,hv.2.1.2,map_smul]
  · rw [m,hv.2.2.1,map_zero]
  · rw [m,hv.2.2.2,map_zero]

/-- Step 3. In an irreducible representation all vectors of highest weight have one weight. -/
lemma one_weight {v w : V} {a b c d : ℂ} (hv : IsHighest v a b) (hw : IsHighest w c d) :
    a = c ∧ b = d := by
  -- v generates V
  have all : gen hv = ⊤ := (eq_bot_or_eq_top (gen hv)).resolve_left (gen_ne hv)
  obtain ⟨r,rfl⟩ := unique hv hw (by rw [all]; trivial)
  have nr := smul_ne_zero_iff.mp hw.1
  constructor
  · have t := hw.2.1.1
    rw [lie_smul,hv.2.1.1,smul_comm r a] at t
    exact smul_left_injective ℂ hw.1 t
  · have t := hw.2.1.2
    rw [lie_smul,hv.2.1.2,smul_comm r b] at t
    exact smul_left_injective ℂ hw.1 t
end Unique

/-- ring.lie-representations.sl-three.proof. For all natural numbers a, b there is an irreducible
representation V(a,b) with a vector of highest weight (a,b); it is the only one up to isomorphism;
every irreducible representation of finite dimension is isomorphic to exactly one V(a,b). -/
theorem sl_three : ∃ F : ℕ → ℕ → Rep,
    (∀ a b, IsIrreducible ℂ L (F a b).V ∧ ∃ v : (F a b).V, IsHighest v (a:ℂ) (b:ℂ)) ∧
    (∀ (a b : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
      [FiniteDimensional ℂ V] [IsIrreducible ℂ L V], (∃ v : V, IsHighest v (a:ℂ) (b:ℂ)) →
      Nonempty (V ≃ₗ⁅ℂ,L⁆ (F a b).V)) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
      [FiniteDimensional ℂ V] [IsIrreducible ℂ L V],
      ∃! p : ℕ × ℕ, Nonempty (V ≃ₗ⁅ℂ,L⁆ (F p.1 p.2).V)) := by
  refine ⟨Vab,fun a b => ⟨inferInstance,Vab_highest a b⟩,?_,?_⟩
  · rintro a b V _ _ _ _ _ _ ⟨v,hv⟩
    obtain ⟨w,hw⟩ := Vab_highest a b
    exact same_weight hv hw
  · intro V _ _ _ _ _ _
    have : Nontrivial V := nontrivial_of_isIrreducible ℂ L V
    obtain ⟨v,a,b,hv⟩ := exists_highest (V := V)
    obtain ⟨⟨m,rfl⟩,⟨n,rfl⟩⟩ := natural hv
    obtain ⟨w,hw⟩ := Vab_highest m n
    refine ⟨(m,n),same_weight hv hw,?_⟩
    rintro ⟨i,j⟩ ⟨T⟩
    obtain ⟨z,hz⟩ := Vab_highest i j
    obtain ⟨p,q⟩ := one_weight (transport T.symm hz) hv
    exact Prod.ext (Nat.cast_injective (R := ℂ) p) (Nat.cast_injective (R := ℂ) q)
end
end Arche.Lessons.LieRepresentations.SlThree
