import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.Tactic

/-! The ring of the partial maps `f : E → R` on the left ideals `E` of a family `F`, for the
certificates on Ore's condition (`F`: the nonzero left ideals) and on Goldie's theorem (`F`: the
essential left ideals), with the notions of Goldie's theorem. Maps are written on the right in the atoms: `x (f g) = (x f) g`. -/

namespace Arche.Lessons.MissingAlgebra.Modules.Shared

variable {R : Type*} [Ring R]

/-- `c` is regular: `r c = 0` or `c r = 0` is possible only for `r = 0`. -/
def Regular (c : R) : Prop := (∀ r, r * c = 0 → r = 0) ∧ ∀ r, c * r = 0 → r = 0

/-- `Q` is a ring of left fractions of `R`, where `R` sits in `Q` by `i`: regular elements become
units and every `q` is `c⁻¹ a`, that is `c q = a`, with `c` regular. -/
structure Fractions {Q : Type*} [Ring Q] (i : R →+* Q) : Prop where
  inj : Function.Injective i
  unit : ∀ c, Regular c → IsUnit (i c)
  frac : ∀ q, ∃ a c, Regular c ∧ i c * q = i a

/-- `R` is prime: `a R b = 0` implies `a = 0` or `b = 0`. -/
def Prime (R : Type*) [Ring R] : Prop := ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0

/-- `f` is a homomorphism of left modules on the left ideal `I`. Its values elsewhere are
disregarded. -/
structure LinOn (I : Ideal R) (f : R → R) : Prop where
  add : ∀ x ∈ I, ∀ y ∈ I, f (x + y) = f x + f y
  mul : ∀ r, ∀ x ∈ I, f (r * x) = r * f x

lemma LinOn.zero {I : Ideal R} {f : R → R} (h : LinOn I f) : f 0 = 0 := by
  simpa using h.mul 0 0 I.zero_mem

/-- The part of `I` that `f` maps into `J`. -/
def pre {I : Ideal R} {f : R → R} (h : LinOn I f) (J : Ideal R) : Ideal R where
  carrier := {x | x ∈ I ∧ f x ∈ J}
  zero_mem' := ⟨I.zero_mem, by rw [h.zero]; exact J.zero_mem⟩
  add_mem' := fun {x y} hx hy => ⟨I.add_mem hx.1 hy.1, by
    rw [h.add x hx.1 y hy.1]; exact J.add_mem hx.2 hy.2⟩
  smul_mem' := fun r x hx => ⟨I.mul_mem_left r hx.1, by
    change f (r * x) ∈ J
    rw [h.mul r x hx.1]; exact J.mul_mem_left r hx.2⟩

/-- What a family of left ideals must satisfy for sums and products to be defined. -/
class Large (F : Set (Ideal R)) : Prop where
  top : ⊤ ∈ F
  inf : ∀ I ∈ F, ∀ J ∈ F, I ⊓ J ∈ F
  pre : ∀ I ∈ F, ∀ (f : R → R) (h : LinOn I f), ∀ J ∈ F, pre h J ∈ F

/-- A partial map. -/
structure PMap (F : Set (Ideal R)) where
  dom : Ideal R
  mem : dom ∈ F
  map : R → R
  lin : LinOn dom map

variable {F : Set (Ideal R)} [Large F]

/-- Two partial maps are equivalent if they agree on a member of `F` in both domains. -/
instance equiv (F : Set (Ideal R)) [Large F] : Setoid (PMap F) where
  r f g := ∃ E ∈ F, E ≤ f.dom ⊓ g.dom ∧ ∀ x ∈ E, f.map x = g.map x
  iseqv :=
    ⟨fun f => ⟨f.dom, f.mem, by simp, fun _ _ => rfl⟩,
     fun ⟨E, h, le, e⟩ => ⟨E, h, by rwa [inf_comm], fun x hx => (e x hx).symm⟩,
     fun ⟨E, h, le, e⟩ ⟨E', h', le', e'⟩ => ⟨E ⊓ E', Large.inf _ h _ h',
       le_inf ((inf_le_left.trans le).trans inf_le_left)
         ((inf_le_right.trans le').trans inf_le_right),
       fun x hx => (e x hx.1).trans (e' x hx.2)⟩⟩

/-- The classes of partial maps. -/
def Q (F : Set (Ideal R)) [Large F] : Type _ := Quotient (equiv F)

def cl (f : PMap F) : Q F := Quotient.mk _ f

lemma cl_eq {f g : PMap F} : cl f = cl g ↔
    ∃ E ∈ F, E ≤ f.dom ⊓ g.dom ∧ ∀ x ∈ E, f.map x = g.map x := Quotient.eq (r := equiv F)

lemma cl_surj (q : Q F) : ∃ f, cl f = q := Quotient.exists_rep q

/-- Maps that agree where both are defined are equivalent. -/
lemma agree {f g : PMap F} (h : ∀ x ∈ f.dom, x ∈ g.dom → f.map x = g.map x) : cl f = cl g :=
  cl_eq.mpr ⟨f.dom ⊓ g.dom, Large.inf _ f.mem _ g.mem, le_rfl, fun x hx => h x hx.1 hx.2⟩

/-- `x (f + g) = x f + x g` on the intersection of the domains. -/
def sum (f g : PMap F) : PMap F where
  dom := f.dom ⊓ g.dom
  mem := Large.inf _ f.mem _ g.mem
  map x := f.map x + g.map x
  lin := ⟨fun x hx y hy => by rw [f.lin.add x hx.1 y hy.1, g.lin.add x hx.2 y hy.2]; abel,
    fun r x hx => by rw [f.lin.mul r x hx.1, g.lin.mul r x hx.2, mul_add]⟩

/-- `x (f g) = (x f) g` on the preimage of the domain of `g`. -/
def prod (f g : PMap F) : PMap F where
  dom := pre f.lin g.dom
  mem := Large.pre _ f.mem _ f.lin _ g.mem
  map x := g.map (f.map x)
  lin := ⟨fun x hx y hy => by rw [f.lin.add x hx.1 y hy.1, g.lin.add _ hx.2 _ hy.2],
    fun r x hx => by rw [f.lin.mul r x hx.1, g.lin.mul r _ hx.2]⟩

def opp (f : PMap F) : PMap F where
  dom := f.dom
  mem := f.mem
  map x := -f.map x
  lin := ⟨fun x hx y hy => by rw [f.lin.add x hx y hy]; abel,
    fun r x hx => by rw [f.lin.mul r x hx, mul_neg]⟩

/-- `ϱ_r`: the map `x ↦ x r` on all of `R`. -/
def rmul (r : R) : PMap F where
  dom := ⊤
  mem := Large.top
  map x := x * r
  lin := ⟨fun x _ y _ => add_mul x y r, fun s x _ => mul_assoc s x r⟩

instance : Zero (Q F) := ⟨cl (rmul 0)⟩
instance : One (Q F) := ⟨cl (rmul 1)⟩
instance : Neg (Q F) := ⟨Quotient.map opp fun _ _ ⟨E, h, le, e⟩ =>
  ⟨E, h, le, fun x hx => congrArg Neg.neg (e x hx)⟩⟩
instance : Add (Q F) := ⟨Quotient.map₂ sum fun _ _ ⟨E, h, le, e⟩ _ _ ⟨E', h', le', e'⟩ =>
  ⟨E ⊓ E', Large.inf _ h _ h', fun _ hx =>
    ⟨⟨(le hx.1).1, (le' hx.2).1⟩, ⟨(le hx.1).2, (le' hx.2).2⟩⟩,
    fun x hx => congrArg₂ (· + ·) (e x hx.1) (e' x hx.2)⟩⟩

/-- Restricting `f` or `g` changes the product only to an equivalent one. -/
instance : Mul (Q F) := ⟨Quotient.map₂ prod fun f f' ⟨E, h, le, e⟩ g g' ⟨E', h', le', e'⟩ => by
  have lin : LinOn E f.map := ⟨fun x hx y hy => f.lin.add x (le hx).1 y (le hy).1,
    fun r x hx => f.lin.mul r x (le hx).1⟩
  refine ⟨pre lin E', Large.pre _ h _ lin _ h', fun x hx => ⟨⟨(le hx.1).1, (le' hx.2).1⟩,
    ⟨(le hx.1).2, ?_⟩⟩, fun x hx => ?_⟩
  · rw [← e x hx.1]; exact (le' hx.2).2
  · change g.map (f.map x) = g'.map (f'.map x)
    rw [← e x hx.1, e' _ hx.2]⟩

lemma cl_add (f g : PMap F) : cl f + cl g = cl (sum f g) := rfl
lemma cl_mul (f g : PMap F) : cl f * cl g = cl (prod f g) := rfl
lemma cl_neg (f : PMap F) : -cl f = cl (opp f) := rfl
lemma zero_def : (0 : Q F) = cl (rmul 0) := rfl
lemma one_def : (1 : Q F) = cl (rmul 1) := rfl

/-- The laws of a ring hold, because they hold at each `x` at which all terms are defined. -/
instance : Ring (Q F) where
  add_assoc a b c := by
    obtain ⟨a, rfl⟩ := cl_surj a; obtain ⟨b, rfl⟩ := cl_surj b; obtain ⟨c, rfl⟩ := cl_surj c
    exact agree fun x _ _ => add_assoc _ _ _
  zero_add a := by
    obtain ⟨a, rfl⟩ := cl_surj a
    exact agree fun x _ _ => by change x * 0 + a.map x = _; rw [mul_zero, zero_add]
  add_zero a := by
    obtain ⟨a, rfl⟩ := cl_surj a
    exact agree fun x _ _ => by change a.map x + x * 0 = _; rw [mul_zero, add_zero]
  add_comm a b := by
    obtain ⟨a, rfl⟩ := cl_surj a; obtain ⟨b, rfl⟩ := cl_surj b
    exact agree fun x _ _ => add_comm _ _
  neg_add_cancel a := by
    obtain ⟨a, rfl⟩ := cl_surj a
    exact agree fun x _ _ => by change -a.map x + a.map x = x * 0; rw [mul_zero, neg_add_cancel]
  mul_assoc a b c := by
    obtain ⟨a, rfl⟩ := cl_surj a; obtain ⟨b, rfl⟩ := cl_surj b; obtain ⟨c, rfl⟩ := cl_surj c
    exact agree fun x _ _ => rfl
  one_mul a := by
    obtain ⟨a, rfl⟩ := cl_surj a
    exact agree fun x _ _ => by change a.map (x * 1) = _; rw [mul_one]
  mul_one a := by
    obtain ⟨a, rfl⟩ := cl_surj a
    exact agree fun x _ _ => by change a.map x * 1 = _; rw [mul_one]
  zero_mul a := by
    obtain ⟨a, rfl⟩ := cl_surj a
    exact agree fun x _ _ => by change a.map (x * 0) = x * 0; rw [mul_zero, a.lin.zero]
  mul_zero a := by
    obtain ⟨a, rfl⟩ := cl_surj a
    exact agree fun x _ _ => by change a.map x * 0 = x * 0; rw [mul_zero, mul_zero]
  left_distrib a b c := by
    obtain ⟨a, rfl⟩ := cl_surj a; obtain ⟨b, rfl⟩ := cl_surj b; obtain ⟨c, rfl⟩ := cl_surj c
    exact agree fun x _ _ => rfl
  right_distrib a b c := by
    obtain ⟨a, rfl⟩ := cl_surj a; obtain ⟨b, rfl⟩ := cl_surj b; obtain ⟨c, rfl⟩ := cl_surj c
    exact agree fun x h h' => c.lin.add _ h'.1.2 _ h'.2.2
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `r ↦ ϱ_r` is a homomorphism of rings. -/
def rho (F : Set (Ideal R)) [Large F] : R →+* Q F where
  toFun r := cl (rmul r)
  map_one' := rfl
  map_zero' := rfl
  map_mul' r s := agree fun x _ _ => (mul_assoc x r s).symm
  map_add' r s := agree fun x _ _ => mul_add x r s

/-- `ϱ_r` is zero in `Q` only if `x r = 0` for all `x` in a member of `F`. -/
lemma rho_zero {r : R} (h : rho F r = 0) : ∃ E ∈ F, ∀ x ∈ E, x * r = 0 := by
  obtain ⟨E, hE, _, e⟩ := cl_eq.mp h
  exact ⟨E, hE, fun x hx => (e x hx).trans (mul_zero x)⟩

/-- For `a` in the domain of `f` and `b = a f` one has `ϱ_a f = ϱ_b`. -/
lemma rho_mul (f : PMap F) {a : R} (ha : a ∈ f.dom) : rho F a * cl f = rho F (f.map a) :=
  agree fun x _ _ => f.lin.mul x a ha

end Arche.Lessons.MissingAlgebra.Modules.Shared
