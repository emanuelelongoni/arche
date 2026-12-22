import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Arche.Lessons.Products.TwistedPairs
open SemidirectProduct

variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)

-- s1 of the coordinate proof: closure is in the type.
def twist (x y : N × H) : N × H := (x.1 * φ x.2 y.1, x.2 * y.2)
def undo (x : N × H) : N × H := (φ x.2⁻¹ x.1⁻¹, x.2⁻¹)

def Laws : Prop :=
  (∀ x y z, twist φ (twist φ x y) z = twist φ x (twist φ y z)) ∧
  (∀ x, twist φ 1 x = x ∧ twist φ x 1 = x) ∧
  (∀ x, twist φ x (undo φ x) = 1 ∧ twist φ (undo φ x) x = 1) ∧
  Nat.card (N × H) = Nat.card N * Nat.card H

theorem coordinates : Laws φ := by
  -- s2
  refine ⟨?_, ?_, ?_, Nat.card_prod _ _⟩ -- s5
  · intro x y z
    simp [twist, map_mul, MulAut.mul_apply, mul_assoc]
  -- s3
  · intro x
    simp [twist]
  -- s4
  · intro x
    have solve (y : N × H) : twist φ x y = 1 ↔ y = undo φ x := by
      constructor
      · intro e
        have h : x.2 * y.2 = 1 := congrArg Prod.snd e
        have n : x.1 * φ x.2 y.1 = 1 := congrArg Prod.fst e
        refine Prod.ext ?_ (eq_inv_of_mul_eq_one_right h)
        apply (φ x.2).injective
        simp [undo, eq_inv_of_mul_eq_one_right n]
      · rintro rfl
        simp [twist, undo]
    refine ⟨(solve _).mpr rfl, ?_⟩
    simp [twist, undo]

def label (x : N × H) : Equiv.Perm N × H :=
  ((φ x.2).toEquiv.trans (Equiv.mulLeft x.1), x.2)

theorem permutations : Laws φ ∧ ∃ S : Subgroup (Equiv.Perm N × H),
    ∃ e : (N × H) ≃ S, (∀ x, (e x).val = label φ x) ∧
      ∀ x y, e (twist φ x y) = e x * e y := by
  -- s1, s2
  have inj : Function.Injective (label φ) := by
    intro x y h
    refine Prod.ext ?_ (by have e := congrArg Prod.snd h; exact e)
    have atOne := congrArg (fun p : Equiv.Perm N × H => p.1 1) h
    change x.1 * φ x.2 1 = y.1 * φ y.2 1 at atOne
    simpa using atOne
  -- s3
  have mul (x y) : label φ (twist φ x y) = label φ x * label φ y := by
    refine Prod.ext (Equiv.ext fun z => ?_) rfl
    change x.1 * φ x.2 y.1 * φ (x.2*y.2) z = x.1 * φ x.2 (y.1 * φ y.2 z)
    rw [map_mul, map_mul, MulAut.mul_apply, mul_assoc]
  -- s4
  have unit : label φ 1 = 1 := by
    refine Prod.ext (Equiv.ext fun z => ?_) rfl
    change 1 * φ 1 z = z
    simp
  have inv (x) : label φ (undo φ x) = (label φ x)⁻¹ := by
    refine Prod.ext (Equiv.ext fun z => ?_) rfl
    change φ x.2⁻¹ x.1⁻¹ * φ x.2⁻¹ z = (φ x.2).symm (x.1⁻¹ * z)
    rw [← map_mul, map_inv]
    rfl
  let S : Subgroup (Equiv.Perm N × H) :=
    { carrier := Set.range (label φ)
      one_mem' := ⟨1, unit⟩
      mul_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨_, mul x y⟩
      inv_mem' := by rintro _ ⟨x,rfl⟩; exact ⟨_, inv x⟩ }
  -- s5
  refine ⟨⟨?_, ?_, ?_, Nat.card_prod _ _⟩, S, Equiv.ofInjective _ inj,
    fun _ => rfl, fun x y => Subtype.ext (mul x y)⟩
  · intro x y z
    apply inj
    simp only [mul, mul_assoc]
  · intro x
    constructor <;> apply inj <;> simp [mul, unit]
  · intro x
    constructor <;> apply inj <;> simp [mul, unit, inv]

#print axioms coordinates
#print axioms permutations

local notation "S" => N ⋊[φ] H
local notation "i" => (inl : N →* S)
local notation "j" => (inr : H →* S)
local notation "p" => (rightHom : S →* H)

theorem factors :
    Function.Injective i ∧ Function.Injective j ∧ Function.Surjective p ∧
    (p).ker = (i).range ∧ (∃ normal : (i).range.Normal, letI := normal; Nonempty (S ⧸ (i).range ≃* H)) ∧
    (i).range ⊓ (j).range = ⊥ ∧ (∀ x : S, i x.left * j x.right = x ∧
      ∀ q : N × H, i q.1 * j q.2 = x → q = (x.left,x.right)) ∧
    (∀ h n, j h * i n * (j h)⁻¹ = i (φ h n)) ∧
    (∀ n m, i n * i m = i (n*m)) ∧ (∀ h k, j h * j k = j (h*k)) ∧
    ∀ x y, p (x*y) = p x * p y := by
  -- s1: bundled coordinate homomorphisms
  refine ⟨fun _ _ e => congrArg left e, fun _ _ e => congrArg right e, ?_⟩
  -- s2
  have onto : Function.Surjective p := fun h => ⟨j h,rfl⟩
  have ker : (p).ker = (i).range := by
    ext x
    constructor
    · exact fun e => ⟨x.left, SemidirectProduct.ext rfl (Eq.symm (show x.right = 1 from e))⟩
    · rintro ⟨n,rfl⟩
      rfl
  have normal : (i).range.Normal := ker ▸ (p).normal_ker
  refine ⟨onto,ker,⟨normal,⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective p onto)⟩⟩,?_,?_,?_⟩
  -- s3
  · apply bot_unique
    rintro x ⟨⟨n,hn⟩,⟨h,hh⟩⟩
    have a := congrArg left hh.symm
    have b := congrArg right hn.symm
    exact Subgroup.mem_bot.mpr (SemidirectProduct.ext a b)
  · intro x
    have pair (n h) : i n * j h = (⟨n,h⟩ : S) := by ext <;> simp
    refine ⟨pair _ _,?_⟩
    intro q e
    rw [pair] at e
    exact Prod.ext (congrArg left e) (congrArg right e)
  -- s4
  · refine ⟨?_,by intros; ext <;> simp,by intros; ext <;> simp,fun _ _ => rfl⟩
    intro h n
    rw [← map_inv]
    ext <;> simp [mul_left, mul_right]

-- A nontrivial twist already changes a square.
def SquareWitness : Prop :=
  ∃ (ψ : MulAut (Multiplicative (ZMod 3)) →* MulAut (Multiplicative (ZMod 3)))
    (x : Multiplicative (ZMod 3)) (u : MulAut (Multiplicative (ZMod 3))),
    (⟨x,u⟩ : Multiplicative (ZMod 3) ⋊[ψ] MulAut (Multiplicative (ZMod 3)))^2 ≠ ⟨x^2,u^2⟩

theorem powers (n : N) (h : H) :
    (∀ k : ℕ, 1 ≤ k → (⟨n,h⟩ : S)^k =
      ⟨((List.range k).map fun t => φ (h^t) n).prod,h^k⟩) ∧
    ((⟨n,h⟩ : S)⁻¹ = ⟨n⁻¹,h⁻¹⟩ ↔ φ h n = n) ∧
    (∀ k : ℕ, (⟨n,h⟩ : S)^(-(k : ℤ)) = ((⟨n,h⟩ : S)⁻¹)^k) ∧ SquareWitness := by
  constructor
  · intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp [List.range_succ] -- s1
    | succ k _ ih =>
      -- s2
      rw [pow_succ, ih, List.range_succ, List.map_append, List.prod_append, pow_succ]
      simp only [List.map_singleton, List.prod_singleton]
      rfl
  -- s3
  · refine ⟨?_,fun k => by rw [zpow_neg,zpow_natCast,inv_pow],?_⟩
    swap
    · let u : MulAut (Multiplicative (ZMod 3)) :=
        { toFun := Inv.inv, invFun := Inv.inv, left_inv := inv_inv, right_inv := inv_inv
          map_mul' := fun x y => by rw [mul_inv_rev,mul_comm] }
      refine ⟨MonoidHom.id _,Multiplicative.ofAdd 1,u,?_⟩
      rw [pow_two]
      intro e
      have bad := congrArg left e
      change (1 : ZMod 3) + -1 = 1 + 1 at bad
      exact (by decide : (1 : ZMod 3) + -1 ≠ 1 + 1) bad
    have cancel : φ h (φ h⁻¹ n⁻¹) = n⁻¹ := by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    constructor
    · intro e
      have eq : φ h (φ h⁻¹ n⁻¹) = φ h n⁻¹ := congrArg (φ h) (congrArg left e)
      rw [cancel,map_inv,inv_inj] at eq
      exact eq.symm
    · intro fix
      refine SemidirectProduct.ext ((φ h).injective ?_) rfl
      change φ h (φ h⁻¹ n⁻¹) = φ h n⁻¹
      rw [cancel,map_inv,fix]

#print axioms factors
#print axioms powers

variable {K : Type*} [Group K]

theorem universal :
    (∀ f : S →* K, (∀ h n, f (i (φ h n)) = f (j h) * f (i n) * (f (j h))⁻¹) ∧
      ∀ x : S, f x = f (i x.left) * f (j x.right)) ∧
    ∀ (a : N →* K) (b : H →* K), (∀ h n, a (φ h n) = b h * a n * (b h)⁻¹) →
      ∃ f : S →* K, (∀ x : S, f x = a x.left * b x.right) ∧
        f.comp i = a ∧ f.comp j = b ∧ ∀ g : S →* K, g.comp i = a → g.comp j = b → g = f := by
  -- s1
  have formula (f : S →* K) (x : S) : f x = f (i x.left) * f (j x.right) := by
    rw [← map_mul, inl_left_mul_inr_right]
  constructor
  · intro f
    refine ⟨?_,formula f⟩
    intro h n
    rw [← map_inv, ← map_mul, ← map_mul, (factors φ).2.2.2.2.2.2.2.1]
  -- s2
  · intro a b compat
    let f : S →* K :=
      { toFun := fun x => a x.left * b x.right
        map_one' := by change a 1 * b 1 = 1; simp
        map_mul' := by
          intro x y
          change a (x.left * φ x.right y.left) * b (x.right*y.right) =
            a x.left * b x.right * (a y.left * b y.right)
          rw [map_mul,map_mul,compat]
          simp only [mul_assoc,inv_mul_cancel_left] }
    refine ⟨f,fun _ => rfl,?_,?_,?_⟩
    · ext n
      change a n * b 1 = a n
      simp
    · ext h
      change a 1 * b h = b h
      simp
    · intro g ha hb
      ext x
      rw [formula g]
      exact congrArg₂ (· * ·) (DFunLike.congr_fun ha x.left) (DFunLike.congr_fun hb x.right)

#print axioms universal
end Arche.Lessons.Products.TwistedPairs

namespace Arche.Lessons.Products.TwistedPairs
open SemidirectProduct
variable {G : Type*} [Group G]

def Full (A B : Subgroup G) := ∀ g : G, ∃ a : A, ∃ b : B, (a : G) * b = g

-- s1, following InternalSemidirectProducts.internalConjugationAction.
section
variable (N H : Subgroup G)
def conjugationAt [N.Normal] (h : H) : MulAut N where
  toFun n := ⟨(h : G) * (n : G) * (h : G)⁻¹, ‹N.Normal›.conj_mem _ n.property h⟩
  invFun n := ⟨(h : G)⁻¹ * (n : G) * (h : G), by
    simpa only [inv_inv] using ‹N.Normal›.conj_mem _ n.property ((h : G)⁻¹)⟩
  left_inv n := Subtype.ext (by simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one])
  right_inv n := Subtype.ext (by simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one])
  map_mul' n m := Subtype.ext (by
    change (h : G) * ((n : G)*(m : G)) * (h : G)⁻¹ =
      ((h : G)*(n : G)*(h : G)⁻¹) * ((h : G)*(m : G)*(h : G)⁻¹)
    simp only [mul_assoc, inv_mul_cancel_left])

def conjugationAction [N.Normal] : H →* MulAut N where
  toFun := conjugationAt N H
  map_one' := by
    ext n
    change (1 : G)*(n : G)*1⁻¹ = n
    simp
  map_mul' h k := by
    ext n
    change ((h : G)*(k : G)) * (n : G) * ((h : G)*(k : G))⁻¹ =
      (h : G) * ((k : G)*(n : G)*(k : G)⁻¹) * (h : G)⁻¹
    rw [mul_inv_rev]
    simp only [mul_assoc]


end

theorem moving :
    (∀ (A B : Subgroup G) [A.Normal], Full A B → A ⊓ B = ⊥ →
      ∃ e : (A ⋊[conjugationAction A B] B) ≃* G,
        (∀ a b, e ⟨a,b⟩ = (a : G) * b) ∧
        (∀ a, e (inl a) = (a : G)) ∧ ∀ b, e (inr b) = (b : G)) ∧
    ∀ {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) (e : (N ⋊[φ] H) ≃* G),
      let a := e.toMonoidHom.comp (inl : N →* N ⋊[φ] H)
      let b := e.toMonoidHom.comp (inr : H →* N ⋊[φ] H)
      a.range.Normal ∧ a.range ⊓ b.range = ⊥ ∧ Full a.range b.range ∧
      Function.Injective a ∧ Function.Injective b ∧
      ∀ h n, a (φ h n) = b h * a n * (b h)⁻¹ := by
  constructor
  · intro A B normal full meet
    -- s2
    let f : (A ⋊[conjugationAction A B] B) →* G :=
      { toFun := fun x => (x.left : G) * x.right
        map_one' := one_mul 1
        map_mul' := by
          intro x y
          change (x.left : G) * ((x.right : G) * y.left * (x.right : G)⁻¹) *
            ((x.right : G) * y.right) = ((x.left : G) * x.right) * ((y.left : G) * y.right)
          simp only [mul_assoc, inv_mul_cancel_left] }
    -- s3
    have onto : Function.Surjective f := by
      intro g
      obtain ⟨a,b,h⟩ := full g
      exact ⟨⟨a,b⟩,h⟩
    -- s4
    have ker : f.ker = ⊥ := by
      apply bot_unique
      intro x hx
      have prod : (x.left : G) * x.right = 1 := hx
      have both : (x.left : G) ∈ A ⊓ B := ⟨x.left.property, by
        rw [eq_inv_of_mul_eq_one_left prod]; exact B.inv_mem x.right.property⟩
      rw [meet, Subgroup.mem_bot] at both
      rw [both, one_mul] at prod
      exact Subgroup.mem_bot.mpr (SemidirectProduct.ext (Subtype.ext both) (Subtype.ext prod))
    -- s5
    exact ⟨MulEquiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff f).mp ker,onto⟩,
      fun _ _ => rfl, fun _ => mul_one _, fun _ => one_mul _⟩
  -- s6
  · intro N H _ _ φ e
    dsimp only
    obtain ⟨ia,ib,_,_,⟨normal,_⟩,meet,unique,conj,_⟩ := factors φ
    refine ⟨?_,?_,?_,e.injective.comp ia,e.injective.comp ib,?_⟩
    · rw [← MonoidHom.map_range]
      exact Subgroup.Normal.map normal _ e.surjective
    · rw [← MonoidHom.map_range, ← MonoidHom.map_range,
        ← Subgroup.map_inf _ _ _ e.injective,meet,Subgroup.map_bot]
    · intro g
      obtain ⟨x,rfl⟩ := e.surjective g
      exact ⟨⟨e (inl x.left),⟨x.left,rfl⟩⟩,⟨e (inr x.right),⟨x.right,rfl⟩⟩,
        (map_mul e _ _).symm.trans (congrArg e (unique x).1)⟩
    · intro h n
      simp only [MonoidHom.comp_apply, ← conj h n, map_mul, map_inv]

#print axioms moving

-- The same isomorphism, with the homomorphism taken from the universal property.
theorem byUniversality (A B : Subgroup G) [A.Normal] (full : Full A B) (meet : A ⊓ B = ⊥) :
    (∃ e : (A ⋊[conjugationAction A B] B) ≃* G,
      (∀ a b, e ⟨a,b⟩ = (a : G) * b) ∧
      (∀ a, e (inl a) = (a : G)) ∧ ∀ b, e (inr b) = (b : G)) ∧
    ∃! θ : (A ⋊[conjugationAction A B] B) →* G,
      θ.comp inl = A.subtype ∧ θ.comp inr = B.subtype := by
  -- s1 is conjugationAction. s2: both sides of the compatibility condition are h n h⁻¹.
  obtain ⟨f,rule,fa,fb,only⟩ :=
    (universal (conjugationAction A B)).2 A.subtype B.subtype (fun _ _ => rfl)
  -- s3
  have onto : Function.Surjective f := by
    intro g
    obtain ⟨a,b,h⟩ := full g
    exact ⟨⟨a,b⟩,(rule _).trans h⟩
  -- s4
  have ker : f.ker = ⊥ := by
    apply bot_unique
    intro x hx
    have prod : (x.left : G) * x.right = 1 := (rule x).symm.trans hx
    have both : (x.left : G) ∈ A ⊓ B := ⟨x.left.property, by
      rw [eq_inv_of_mul_eq_one_left prod]; exact B.inv_mem x.right.property⟩
    rw [meet, Subgroup.mem_bot] at both
    rw [both, one_mul] at prod
    exact Subgroup.mem_bot.mpr (SemidirectProduct.ext (Subtype.ext both) (Subtype.ext prod))
  exact ⟨⟨MulEquiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff f).mp ker,onto⟩,
      fun a b => rule ⟨a,b⟩, fun a => DFunLike.congr_fun fa a, fun b => DFunLike.congr_fun fb b⟩,
    f,⟨fa,fb⟩,fun g h => only g h.1 h.2⟩

#print axioms byUniversality
end Arche.Lessons.Products.TwistedPairs
