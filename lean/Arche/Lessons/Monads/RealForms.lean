import Mathlib

namespace Arche.Lessons.Monads.RealForms

open TensorProduct Complex
open scoped ComplexConjugate
noncomputable section
universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

lemma normal (x : ℂ ⊗[ℝ] V) :
    ∃ a b : V, x = (1 : ℂ) ⊗ₜ[ℝ] a + I ⊗ₜ[ℝ] b := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by rw [tmul_add, tmul_add]; abel⟩
  | tmul z v =>
    refine ⟨z.re • v, z.im • v, ?_⟩
    rw [← smul_tmul, ← smul_tmul, ← add_tmul]
    simp [Complex.real_smul]

abbrev Base (V : Type u) [AddCommGroup V] [Module ℝ V] := ℂ ⊗[ℝ] V

variable {N : Type u} [AddCommGroup N] [Module ℝ N] [Module ℂ N] [IsScalarTower ℝ ℂ N]

def P : Base N →ₗ[ℂ] N := (LinearMap.id : N →ₗ[ℝ] N).liftBaseChange ℂ
def Q : Base N →ₗ[ℝ] N :=
  (P.restrictScalars ℝ).comp (TensorProduct.map conjAe.toLinearMap LinearMap.id)

@[simp] lemma pt (z : ℂ) (x : N) : P (z ⊗ₜ[ℝ] x) = z • x := rfl
@[simp] lemma qt (z : ℂ) (x : N) : Q (z ⊗ₜ[ℝ] x) = conj z • x := rfl

lemma twisted (z : ℂ) (x : Base N) : Q (z • x) = conj z • Q x := by
  induction x using TensorProduct.inductionOn with
  | add x y h k => rw [smul_add, map_add, h, k, map_add, smul_add]
  | tmul w n =>
    change Q ((z*w) ⊗ₜ[ℝ] n) = _
    rw [qt, qt, map_mul, mul_smul]

lemma separate {x y : Base N} (p : P x = P y) (q : Q x = Q y) : x = y := by
  obtain ⟨a,b,e⟩ := normal (x-y)
  have l := congrArg P e
  have r := congrArg Q e
  simp only [map_sub,p,q,sub_self,map_add,pt,qt,map_one,one_smul,conj_I,neg_smul] at l r
  have ha : a = 0 := by
    have h : (2 : ℂ) • a = 0 := by rw [two_smul]; abel_nf at *; grind
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have hb : b = 0 := by
    rw [ha,zero_add] at l
    exact (smul_eq_zero.mp l.symm).resolve_left I_ne_zero
  apply sub_eq_zero.mp
  rw [e,ha,hb]; simp

lemma coords (x y : N) : ∃ t : Base N, P t = x ∧ Q t = y := by
  refine ⟨(1 : ℂ) ⊗ₜ[ℝ] ((2 : ℂ)⁻¹ • (x+y)) +
    I ⊗ₜ[ℝ] ((2*I)⁻¹ • (x-y)), ?_⟩
  have h : I * (2*I)⁻¹ = (2 : ℂ)⁻¹ := by field_simp
  simp only [map_add,pt,qt,map_one,one_smul,conj_I,neg_smul]
  simp only [smul_smul,h]
  constructor <;> module

def extend (r : N →ₗ[ℂ] Base N) : Base N →ₗ[ℝ] Base (Base N) :=
  TensorProduct.map LinearMap.id (r.restrictScalars ℝ)

def insertOne : Base N →ₗ[ℝ] Base (Base N) :=
  TensorProduct.map LinearMap.id (TensorProduct.mk ℝ ℂ N 1)

def Datum (r : N →ₗ[ℂ] Base N) : Prop :=
  (∀ x, P (r x) = x) ∧ ∀ x, extend r (r x) = insertOne (r x)

def Conjugation (s : N →+ N) : Prop :=
  (∀ z : ℂ, ∀ x, s (z • x) = conj z • s x) ∧ Function.Involutive s

lemma four (r : N →ₗ[ℂ] Base N) (s : N →+ N)
    (anti : ∀ z : ℂ, ∀ x, s (z • x) = conj z • s x)
    (p : ∀ x, P (r x) = x) (q : ∀ x, Q (r x) = s x) (t : Base N) :
    P (P (extend r t)) = P t ∧ Q (P (extend r t)) = s (P t) ∧
    P (Q (extend r t)) = Q t ∧ Q (Q (extend r t)) = s (Q t) ∧
    P (P (insertOne t)) = P t ∧ Q (P (insertOne t)) = Q t ∧
    P (Q (insertOne t)) = Q t ∧ Q (Q (insertOne t)) = P t := by
  induction t using TensorProduct.inductionOn with
  | tmul z x =>
    simp [extend,insertOne,twisted,p,q,anti]
  | add x y h k =>
    simp only [map_add]
    simp only [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2,k.1,k.2.1,k.2.2.1,k.2.2.2.1,k.2.2.2.2.1,
      k.2.2.2.2.2.1,k.2.2.2.2.2.2.1,k.2.2.2.2.2.2.2,and_self]

lemma second (r : N →ₗ[ℂ] Base N) (s : N →+ N)
    (anti : ∀ z : ℂ, ∀ x, s (z • x) = conj z • s x)
    (p : ∀ x, P (r x) = x) (q : ∀ x, Q (r x) = s x) :
    Datum r ↔ Function.Involutive s := by
  constructor
  · intro h x
    obtain ⟨_,_,_,a,_,_,_,b⟩ := four r s anti p q (r x)
    rw [h.2, b, p, q] at a
    exact a.symm
  · intro h
    refine ⟨p,fun x => ?_⟩
    obtain ⟨a,b,c,d,e,f,g,i⟩ := four r s anti p q (r x)
    apply separate <;> apply separate
    · rw [a,e]
    · rw [b,f,p,q]
    · rw [c,g]
    · rw [d,i,p,q,h x]

/-- x.cat.monads.real-forms.solution, step 1. The second coordinate bijects data with conjugations. -/
theorem correspondence :
    (∀ r : N →ₗ[ℂ] Base N, Datum r → ∃! s : N →+ N, Conjugation s ∧ ∀ x, Q (r x) = s x) ∧
    (∀ s : N →+ N, Conjugation s → ∃! r : N →ₗ[ℂ] Base N, Datum r ∧ ∀ x, Q (r x) = s x) := by
  constructor
  · intro r hr
    let s := Q.toAddMonoidHom.comp r.toAddMonoidHom
    have anti : ∀ z : ℂ, ∀ x, s (z • x) = conj z • s x := by
      intro z x
      change Q (r _) = _ • Q (r _)
      rw [map_smul,twisted]
    exact ⟨s,⟨⟨anti,(second r s anti hr.1 (fun _ => rfl)).mp hr⟩,fun _ => rfl⟩,
      fun t h => AddMonoidHom.ext fun x => (h.2 x).symm⟩
  · intro s hs
    choose t ht using fun x => coords x (s x)
    have p (x) := (ht x).1
    have q (x) := (ht x).2
    let r : N →ₗ[ℂ] Base N := {
      toFun := t
      map_add' := by intros; apply separate <;> simp [p,q]
      map_smul' := by intros; apply separate <;> simp [p,q,twisted,hs.1] }
    refine ⟨r,⟨(second r s hs.1 p q).mpr hs.2,q⟩,?_⟩
    intro u hu
    exact LinearMap.ext fun x => separate ((hu.1.1 x).trans (p x).symm)
      ((hu.2 x).trans (q x).symm)


def fixed (s : N →+ N) (hs : Conjugation s) : Submodule ℝ N where
  carrier := {x | s x = x}
  zero_mem' := map_zero _
  add_mem' := fun {x y} hx hy => (map_add s x y).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := by
    intro a x hx
    change s (a • x) = a • x
    change s x = x at hx
    have h : (a : ℂ) • x = a • x := IsScalarTower.algebraMap_smul ℂ a x
    rw [← h,hs.1,conj_ofReal,hx]

/-- x.cat.monads.real-forms.solution, step 2. Complexifying the fixed space recovers N. -/
theorem recover (s : N →+ N) (hs : Conjugation s) :
    Function.Bijective ((fixed s hs).subtype.liftBaseChange ℂ) := by
  let M := fixed s hs
  let L := M.subtype.liftBaseChange ℂ
  have sur : Function.Surjective L := by
    intro x
    let a : M := ⟨(2 : ℂ)⁻¹ • (x + s x), by
      change s _ = _
      rw [hs.1,map_add,hs.2 x,add_comm]
      rw [map_inv₀, map_ofNat]⟩
    let b : M := ⟨(2*I)⁻¹ • (x - s x), by
      change s _ = _
      rw [hs.1,map_sub,hs.2 x]
      rw [map_inv₀,map_mul,map_ofNat,conj_I,mul_neg,inv_neg,neg_smul,← smul_neg,neg_sub]⟩
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] a + I ⊗ₜ[ℝ] b, ?_⟩
    rw [map_add]
    change (1 : ℂ) • ((2 : ℂ)⁻¹ • (x + s x)) + I • ((2*I)⁻¹ • (x - s x)) = x
    rw [one_smul,smul_smul,show I * (2*I)⁻¹ = (2 : ℂ)⁻¹ by field_simp]
    module
  refine ⟨?_,sur⟩
  apply (injective_iff_map_eq_zero L).mpr
  intro t ht
  obtain ⟨a,b,rfl⟩ := normal t
  rw [map_add] at ht
  change (1 : ℂ) • (a : N) + I • (b : N) = 0 at ht
  rw [one_smul] at ht
  have k := congrArg s ht
  rw [map_add,hs.1,conj_I,neg_smul,show s a = a from a.property,
    show s b = b from b.property,map_zero] at k
  have ha : a = 0 := by
    apply Subtype.ext
    have e : (2 : ℂ) • (a : N) = 0 := by
      rw [two_smul]
      exact (show (a : N) + a = (a + I • (b : N)) + (a + -(I • (b : N))) by abel).trans
        ((congrArg₂ (· + ·) ht k).trans (zero_add _))
    exact (smul_eq_zero.mp e).resolve_left (by norm_num)
  have hb : b = 0 := by
    rw [ha,Submodule.coe_zero,zero_add] at ht
    exact Subtype.ext ((smul_eq_zero.mp ht).resolve_left I_ne_zero)
  simp [ha,hb]


def canonical : Base V →ₗ[ℝ] Base V :=
  TensorProduct.map conjAe.toLinearMap LinearMap.id

@[simp] lemma canonical_tmul (z : ℂ) (v : V) :
    canonical (z ⊗ₜ[ℝ] v) = conj z ⊗ₜ[ℝ] v := rfl

/-- x.cat.monads.real-forms.solution. The fixed space of a complexification is the original space. -/
theorem original (V : Type u) [AddCommGroup V] [Module ℝ V] :
    Conjugation (canonical (V := V)).toAddMonoidHom ∧
    ∀ x : Base V, canonical x = x ↔ ∃! a : V, x = (1 : ℂ) ⊗ₜ[ℝ] a := by
  constructor
  · constructor
    · intro z x
      change canonical (z • x) = conj z • canonical x
      induction x using TensorProduct.inductionOn with
      | add x y h k => rw [smul_add,map_add,h,k,map_add,smul_add]
      | tmul w v =>
        change canonical ((z*w) ⊗ₜ[ℝ] v) = (conj z * conj w) ⊗ₜ[ℝ] v
        rw [canonical_tmul,map_mul]
    · intro x
      change canonical (canonical x) = x
      induction x using TensorProduct.inductionOn with
      | add x y h k => rw [map_add,map_add,h,k]
      | tmul w v => simp
  intro x
  constructor
  · intro hx
    obtain ⟨a,b,rfl⟩ := normal x
    simp only [map_add,canonical_tmul,map_one,conj_I,neg_tmul,add_right_inj] at hx
    have e : I ⊗ₜ[ℝ] b = 0 := by
      have h : (2 : ℝ) • (I ⊗ₜ[ℝ] b) = 0 := by
        rw [two_smul]
        exact neg_eq_iff_add_eq_zero.mp hx
      exact (smul_eq_zero.mp h).resolve_left (by norm_num)
    rw [e,add_zero]
    refine ⟨a,rfl,?_⟩
    intro y hy
    have k := congrArg (fun t => TensorProduct.lid ℝ V
      (TensorProduct.map reLm LinearMap.id t)) hy
    simpa using k.symm
  · rintro ⟨a,rfl,_⟩
    simp

/-- x.cat.monads.real-forms.solution. Combined conclusions. -/
theorem certificate :
    ((∀ r : N →ₗ[ℂ] Base N, Datum r → ∃! s : N →+ N, Conjugation s ∧ ∀ x, Q (r x) = s x) ∧
    (∀ s : N →+ N, Conjugation s → ∃! r : N →ₗ[ℂ] Base N, Datum r ∧ ∀ x, Q (r x) = s x)) ∧
    (∀ (s : N →+ N) (hs : Conjugation s), Function.Bijective ((fixed s hs).subtype.liftBaseChange ℂ)) ∧
    (Conjugation (canonical (V := V)).toAddMonoidHom ∧
      ∀ x : Base V, canonical x = x ↔ ∃! a : V, x = (1 : ℂ) ⊗ₜ[ℝ] a) :=
  ⟨correspondence, recover, original V⟩

end
end Arche.Lessons.Monads.RealForms
