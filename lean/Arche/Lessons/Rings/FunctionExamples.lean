import Arche.Lessons.Rings.FirstExamples
import Arche.Lessons.Rings.LocalCriteria

namespace Arche.FunctionExamples

open Arche.Lessons.Rings.FirstExamples

theorem numbers :
    (RingLaws ℤ ∧ ∀ x y : ℤ, x*y = y*x) ∧
    (RingLaws ℚ ∧ ∀ x y : ℚ, x*y = y*x) ∧
    (RingLaws ℝ ∧ ∀ x y : ℝ, x*y = y*x) ∧
    (RingLaws ℂ ∧ ∀ x y : ℂ, x*y = y*x) ∧
    (∀ n : ℤ, IsUnit n ↔ n = 1 ∨ n = -1) := by
  have usual (K : Type) [CommRing K] : RingLaws K ∧ ∀ x y : K, x*y = y*x :=
    ⟨⟨add_assoc,add_comm,add_zero,add_neg_cancel,mul_assoc,one_mul,mul_one,mul_add,
      fun a b c => add_mul b c a⟩,mul_comm⟩
  refine ⟨usual ℤ,usual ℚ,usual ℝ,usual ℂ,fun n => ?_⟩
  constructor
  · intro hn
    obtain ⟨m,hm⟩ := isUnit_iff_exists_inv.mp hn
    have h : |n| * |m| = 1 := by rw [← abs_mul,hm,abs_one]
    have hn' := abs_nonneg n
    have hm' := abs_nonneg m
    have : |n| = 1 := by
      have : 0 < |m| := by
        by_contra! hle
        rw [le_antisymm hle hm',mul_zero] at h
        contradiction
      nlinarith
    rwa [abs_eq (by decide : (0 : ℤ) ≤ 1)] at this
  · rintro (rfl|rfl) <;> simp

theorem functionsOn (X R : Type*) [Ring R] :
    (∀ (f g : X → R) (x : X), (f+g) x = f x + g x ∧ (f*g) x = f x * g x ∧
      (-f) x = -f x ∧ (0 : X → R) x = 0 ∧ (1 : X → R) x = 1) ∧
    RingLaws (X → R) ∧
    ((∀ a b : R, a*b = b*a) → ∀ f g : X → R, f*g = g*f) ∧
    (IsEmpty X → ∀ f g : X → R, f = g) ∧
    RingLaws (ℝ → ℝ) ∧ (∀ f g : ℝ → ℝ, f*g = g*f) ∧
    ¬ (∀ f : ℝ → ℝ, iota * f = f ∧ f * iota = f) ∧
    (∀ f : ℝ → ℝ, f ∘ iota = f ∧ iota ∘ f = f) := by
  refine ⟨fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl⟩, ?_, fun h f g => funext fun x => h (f x) (g x),
    fun _ _ _ => funext fun x => isEmptyElim x, functions.2⟩
  exact ⟨fun f g h => funext fun x => add_assoc (f x) (g x) (h x),
    fun f g => funext fun x => add_comm (f x) (g x),
    fun f => funext fun x => add_zero (f x), fun f => funext fun x => add_neg_cancel (f x),
    fun f g h => funext fun x => mul_assoc (f x) (g x) (h x),
    fun f => funext fun x => one_mul (f x), fun f => funext fun x => mul_one (f x),
    fun f g h => funext fun x => mul_add (f x) (g x) (h x),
    fun f g h => funext fun x => add_mul (g x) (h x) (f x)⟩

theorem matricesOver (R : Type*) [Ring R] (n : ℕ) :
    (∀ (A B : Matrix (Fin n) (Fin n) R) (i j : Fin n),
      (A+B) i j = A i j + B i j ∧ (A*B) i j = ∑ k, A i k * B k j ∧
      (-A) i j = -A i j ∧ (0 : Matrix (Fin n) (Fin n) R) i j = 0 ∧
      (1 : Matrix (Fin n) (Fin n) R) i j = if i = j then 1 else 0) ∧
    RingLaws (Matrix (Fin n) (Fin n) R) ∧
    (2 ≤ n → (1 : R) ≠ 0 → ∃ A B : Matrix (Fin n) (Fin n) R, A*B ≠ B*A) := by
  refine ⟨fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,Matrix.one_apply⟩,matrixLaws R n,fun hn hr => ?_⟩
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : j ≠ i := fun e => Nat.one_ne_zero (congrArg Fin.val e)
  refine ⟨Matrix.single i i 1,Matrix.single i j 1,fun e => hr ?_⟩
  rw [Matrix.single_mul_single_same,Matrix.single_mul_single_of_ne _ _ _ _ ne] at e
  simpa using congrArg (fun A : Matrix (Fin n) (Fin n) R => A i j) e

theorem composition (R : Type*) [Ring R] [Nontrivial R] :
    (∀ f g h : R → R, (f+g) ∘ h = f ∘ h + g ∘ h) ∧
    ((fun _ : R => (1 : R)) ∘ ((id : R → R)+id) ≠
      (fun _ : R => (1 : R)) ∘ id + (fun _ : R => (1 : R)) ∘ id) ∧
    ¬ (∀ f g h : R → R, f ∘ (g+h) = f ∘ g + f ∘ h) := by
  have h : (fun _ : R => (1 : R)) ∘ ((id : R → R)+id) ≠
      (fun _ : R => (1 : R)) ∘ id + (fun _ : R => (1 : R)) ∘ id := by
    intro he
    have e : (1 : R) = 1+1 := congrFun he 0
    exact zero_ne_one (add_left_cancel ((add_zero (1 : R)).trans e))
  exact ⟨fun _ _ _ => rfl,h,fun H => h (H _ _ _)⟩

theorem additiveReal :
    (∀ f g h : ℝ → ℝ, f+g+h = f+(g+h)) ∧ (∀ f g : ℝ → ℝ, f+g = g+f) ∧
    (∀ f : ℝ → ℝ, f+0 = f) ∧ (∀ f : ℝ → ℝ, f + -f = 0) :=
  let h := (functionsOn ℝ ℝ).2.1
  ⟨h.add_assoc,h.add_comm,h.add_zero,h.add_neg⟩

theorem realFailure :
    ¬ (∀ f g h : ℝ → ℝ, f ∘ (g+h) = f ∘ g + f ∘ h) := (composition ℝ).2.2

theorem endRing (A : Type*) [AddCommGroup A] :
    (∀ (f g : AddMonoid.End A) (a : A), (f+g) a = f a + g a ∧ (-f) a = -f a ∧
      (0 : AddMonoid.End A) a = 0 ∧ (f*g) a = f (g a) ∧ (1 : AddMonoid.End A) a = a) ∧
    RingLaws (AddMonoid.End A) := by
  refine ⟨fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  exact ⟨fun f g h => AddMonoidHom.ext fun x => add_assoc (f x) (g x) (h x),
    fun f g => AddMonoidHom.ext fun x => add_comm (f x) (g x),
    fun f => AddMonoidHom.ext fun x => add_zero (f x),
    fun f => AddMonoidHom.ext fun x => add_neg_cancel (f x),
    fun _ _ _ => rfl,fun _ => rfl,fun _ => rfl,
    fun f g h => AddMonoidHom.ext fun x => map_add f (g x) (h x),fun _ _ _ => rfl⟩

theorem endExamples :
    (∀ f g : AddMonoid.End ℤ, f*g = g*f) ∧
    ∃ p s : AddMonoid.End (ℤ × ℤ), p*s ≠ s*p := by
  constructor
  · have eval (f : AddMonoid.End ℤ) (x : ℤ) : f x = x * f 1 := by
      simpa only [zsmul_eq_mul, Int.cast_id, mul_one] using (map_zsmul f x (1 : ℤ))
    intro f g
    apply AddMonoidHom.ext
    intro x
    change f (g x) = g (f x)
    rw [eval f (g x),eval g (f x),eval g x,eval f x]
    ring
  · let p : AddMonoid.End (ℤ × ℤ) :=
      { toFun := fun x => (x.1,0), map_zero' := rfl, map_add' := by intros; simp }
    let s : AddMonoid.End (ℤ × ℤ) :=
      { toFun := Prod.swap, map_zero' := rfl, map_add' := by intros; rfl }
    refine ⟨p,s,fun e => ?_⟩
    have h : (0 : ℤ) = 1 := congrArg (fun f : AddMonoid.End (ℤ × ℤ) => (f (1,0)).2) e
    contradiction

def linearMaps (F A : Type*) [Field F] [AddCommGroup A] [Module F A] :
    Subring (AddMonoid.End A) where
  carrier := {f | ∀ (c : F) (v : A), f (c • v) = c • f v}
  zero_mem' := fun c v => (smul_zero c).symm
  one_mem' := fun c v => rfl
  neg_mem' := by
    intro f hf c v
    change -f (c • v) = c • (-f v)
    rw [hf c v,smul_neg]
  add_mem' := by
    intro f g hf hg c v
    change f (c • v) + g (c • v) = c • (f v + g v)
    rw [hf c v,hg c v,smul_add]
  mul_mem' := by
    intro f g hf hg c v
    change f (g (c • v)) = c • f (g v)
    rw [hg c v,hf c (g v)]

theorem linearEndRing (F A : Type*) [Field F] [AddCommGroup A] [Module F A] :
    (∀ f : AddMonoid.End A, f ∈ linearMaps F A ↔ ∀ (c : F) (v : A), f (c • v) = c • f v) ∧
    (∀ (f g : linearMaps F A) (a : A), (f+g).val a = f.val a + g.val a ∧
      (-f).val a = -f.val a ∧ (0 : linearMaps F A).val a = 0 ∧
      (f*g).val a = f.val (g.val a) ∧ (1 : linearMaps F A).val a = a) ∧
    RingLaws (linearMaps F A) := by
  refine ⟨fun _ => Iff.rfl,fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  have laws := (endRing A).2
  exact ⟨fun f g h => Subtype.ext (laws.add_assoc f.val g.val h.val),
    fun f g => Subtype.ext (laws.add_comm f.val g.val),
    fun f => Subtype.ext (laws.add_zero f.val), fun f => Subtype.ext (laws.add_neg f.val),
    fun f g h => Subtype.ext (laws.mul_assoc f.val g.val h.val),
    fun f => Subtype.ext (laws.one_mul f.val),fun f => Subtype.ext (laws.mul_one f.val),
    fun f g h => Subtype.ext (laws.left_distrib f.val g.val h.val),
    fun f g h => Subtype.ext (laws.right_distrib f.val g.val h.val)⟩

def rightShift (F : Type*) [Field F] : Module.End F (ℕ → F) where
  toFun f n := Nat.casesOn n 0 f
  map_add' f g := by funext n; cases n <;> simp
  map_smul' c f := by funext n; cases n <;> simp

def leftShift (F : Type*) [Field F] : Module.End F (ℕ → F) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shifts (F : Type*) [Field F] :
    (∀ (f : ℕ → F) (n : ℕ), rightShift F f 0 = 0 ∧
      rightShift F f (n+1) = f n ∧ leftShift F f n = f (n+1)) ∧
    (∀ (c : F) (f g : ℕ → F), rightShift F (c • f + g) = c • rightShift F f + rightShift F g ∧
      leftShift F (c • f + g) = c • leftShift F f + leftShift F g) :=
  ⟨fun _ _ => ⟨rfl,rfl,rfl⟩, fun _ _ _ => by simp⟩

open scoped symmDiff

theorem powerSet (X : Type*) :
    RingLaws (AsBoolRing (Set X)) ∧ (∀ A B : Set X, A ∩ B = B ∩ A) ∧
    (∀ A B : Set X, ofBoolRing (toBoolRing A + toBoolRing B) = A ∆ B ∧
      ofBoolRing (toBoolRing A * toBoolRing B) = A ∩ B ∧
      ofBoolRing (-toBoolRing A) = A) ∧
    ofBoolRing (0 : AsBoolRing (Set X)) = ∅ ∧
    ofBoolRing (1 : AsBoolRing (Set X)) = Set.univ ∧
    (IsEmpty X → (0 : AsBoolRing (Set X)) = 1) := by
  have law (A B C : Set X) : A ∩ (B ∆ C) = (A ∩ B) ∆ (A ∩ C) := by
    ext x
    simp only [Set.mem_symmDiff,Set.mem_inter_iff]
    tauto
  have right (A B C : Set X) : (B ∆ C) ∩ A = (B ∩ A) ∆ (C ∩ A) := by
    rw [Set.inter_comm,law,Set.inter_comm A B,Set.inter_comm A C]
  refine ⟨⟨add_assoc,add_comm,add_zero,add_neg_cancel,Set.inter_assoc,Set.univ_inter,
    Set.inter_univ,law,right⟩, Set.inter_comm,fun _ _ => ⟨rfl,rfl,rfl⟩,rfl,rfl,?_⟩
  intro h
  change (∅ : Set X) = Set.univ
  ext x
  exact isEmptyElim x

def interval (a b : ℝ) : Subring (Set.Icc a b → ℝ) where
  carrier := {f | Continuous f}
  zero_mem' := continuous_const
  one_mem' := continuous_const
  neg_mem' := fun hf => Continuous.neg hf
  add_mem' := fun hf hg => Continuous.add hf hg
  mul_mem' := fun hf hg => Continuous.mul hf hg

theorem continuousInterval (a b : ℝ) :
    (∀ f, f ∈ interval a b ↔ Continuous f) ∧
    RingLaws (interval a b) ∧ ∀ f g : interval a b, f*g = g*f :=
  ⟨fun _ => Iff.rfl,⟨add_assoc,add_comm,add_zero,add_neg_cancel,mul_assoc,one_mul,mul_one,
    mul_add,fun f g h => add_mul g h f⟩,mul_comm⟩

open Filter Topology Arche.LocalCriteria

theorem germRing :
    Equivalence (fun f g : ℝ → ℝ => f =ᶠ[𝓝 0] g) ∧
    (∀ f g : ℝ → ℝ, ((f : G) = (g : G) ↔ f =ᶠ[𝓝 0] g)) ∧
    (∀ f f' g g' : ℝ → ℝ, f =ᶠ[𝓝 0] f' → g =ᶠ[𝓝 0] g' →
      (f+g =ᶠ[𝓝 0] f'+g') ∧ (f*g =ᶠ[𝓝 0] f'*g') ∧ (-f =ᶠ[𝓝 0] -f') ∧ f 0 = f' 0) ∧
    (∀ u : G, u ∈ germs ↔ ∃ f : ℝ → ℝ, (∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt f t) ∧ (f : G) = u) ∧
    (∀ f g : ℝ → ℝ, ((f+g : ℝ → ℝ) : G) = (f : G)+(g : G) ∧
      ((f*g : ℝ → ℝ) : G) = (f : G)*(g : G) ∧ ((-f : ℝ → ℝ) : G) = -(f : G)) ∧
    ((0 : ℝ → ℝ) : G) = 0 ∧ ((1 : ℝ → ℝ) : G) = 1 ∧
    RingLaws germs ∧ ∀ f g : germs, f*g = g*f := by
  refine ⟨⟨fun _ => EventuallyEq.rfl,fun h => h.symm,fun h k => (h.and k).mono (fun _ hx => hx.1.trans hx.2)⟩,
    fun _ _ => Germ.coe_eq,?_,fun _ => Iff.rfl,fun _ _ => ⟨rfl,rfl,rfl⟩,rfl,rfl,
    ⟨add_assoc,add_comm,add_zero,add_neg_cancel,
      mul_assoc,one_mul,mul_one,mul_add,fun f g h => add_mul g h f⟩,mul_comm⟩
  intro f f' g g' hf hg
  have both := hf.and hg
  exact ⟨both.mono fun _ hx => congrArg₂ (· + ·) hx.1 hx.2,
    both.mono fun _ hx => congrArg₂ (· * ·) hx.1 hx.2,hf.neg,hf.self_of_nhds⟩

end Arche.FunctionExamples
