import Mathlib.Init

/-!
# The type of equations, and transport

Certificate for `logic.typed.paths.proof`. The type of equations is an inductive type of our own with
the single constructor `refl`. Its recursor is the rule J of `logic.lambda.dependent-types`, and it
is the only thing used here to prove something about a proof of an equation: there is no pattern
matching, and Lean's own equality `=`, whose proofs are all equal, occurs only where the text says
that something computes. There the proof is `rfl`.
-/

namespace Arche.Lessons.First.W1Types.Paths

universe u v w

set_option inductive.autoPromoteIndices false in
/-- The type of the equation `a = a'`, for `a` and `a'` in the type `A`. Both ends are indices (Lean
is told not to turn the first one into a parameter), so the recursor is the rule J in the form of the
text, with a type `C(x, y, q)` for all `x`, `y` and `q`. -/
inductive Id {A : Type u} : A → A → Type u
  | refl (a : A) : Id a a

/-- The type of the equation `a = b` -/
scoped infix:50 " ≐ " => Id

/-- The element `refl_a` of `a = a` -/
abbrev refl {A : Type u} (a : A) : a ≐ a := Id.refl a

noncomputable section

variable {A : Type u}

/-- The rule J: if `C(x, y, q)` is a type for `x, y : A` and `q : x = y`, and `d(x) : C(x, x, refl_x)`,
then `J(d, q) : C(a, a', q)`. -/
def J {C : (x y : A) → x ≐ y → Type v} (d : ∀ x, C x x (refl x)) {a a' : A} (q : a ≐ a') :
    C a a' q :=
  Id.rec (motive := C) d q

/-- `J(d, refl_a) ≡ d(a)` -/
theorem J_refl {C : (x y : A) → x ≐ y → Type v} (d : ∀ x, C x x (refl x)) (a : A) :
    J d (refl a) = d a := rfl

/-! ### Transport -/

/-- The transport `p_* : B(a) → B(b)`: the rule J with `C(x, y, p) = (B(x) → B(y))` and
`d(x) = λ u. u` -/
def transport (B : A → Type v) {a b : A} (p : a ≐ b) : B a → B b :=
  J (C := fun x y _ => B x → B y) (fun _ u => u) p

/-- `(refl_a)_* u ≡ u` -/
theorem transport_refl (B : A → Type v) (a : A) (u : B a) : transport B (refl a) u = u := rfl

/-! ### Step 1: reversing and joining -/

/-- `p⁻¹`: the rule J with `C(x, y, p) = (y = x)` and `d(x) = refl_x` -/
def inv {a b : A} (p : a ≐ b) : b ≐ a :=
  J (C := fun x y _ => y ≐ x) (fun x => refl x) p

/-- `p · q = J(d, p) c q`, where `C(x, y, p) = ∏ z, (y = z → x = z)` and `d(x) = λ z. λ q. q` -/
def comp {a b c : A} (p : a ≐ b) (q : b ≐ c) : a ≐ c :=
  J (C := fun x y _ => ∀ z, y ≐ z → x ≐ z) (fun _ _ q => q) p c q

/-- `refl_a⁻¹ ≡ refl_a` -/
theorem inv_refl (a : A) : inv (refl a) = refl a := rfl

/-- `refl_a · q ≡ q` -/
theorem refl_comp {a c : A} (q : a ≐ c) : comp (refl a) q = q := rfl

/-! ### Step 2: the laws -/

/-- An element of `p · refl_b = p` -/
def compRefl {a b : A} (p : a ≐ b) : comp p (refl b) ≐ p :=
  J (C := fun _ y p => comp p (refl y) ≐ p) (fun x => refl (refl x)) p

/-- An element of `p⁻¹ · p = refl_b` -/
def invComp {a b : A} (p : a ≐ b) : comp (inv p) p ≐ refl b :=
  J (C := fun _ y p => comp (inv p) p ≐ refl y) (fun x => refl (refl x)) p

/-- An element of `p · p⁻¹ = refl_a` -/
def compInv {a b : A} (p : a ≐ b) : comp p (inv p) ≐ refl a :=
  J (C := fun x _ p => comp p (inv p) ≐ refl x) (fun x => refl (refl x)) p

/-- An element of `(p · q) · r = p · (q · r)`. Here `C(x, y, p)` begins with `∏` over `c`, `d`, `q`
and `r`. -/
def assoc {a b c d : A} (p : a ≐ b) (q : b ≐ c) (r : c ≐ d) :
    comp (comp p q) r ≐ comp p (comp q r) :=
  J (C := fun _ y p => ∀ (c d : A) (q : y ≐ c) (r : c ≐ d),
      comp (comp p q) r ≐ comp p (comp q r))
    (fun _ _ _ q r => refl (comp q r)) p c d q r

/-! ### Step 3: transport along a joined path -/

/-- An element of `(p · q)_* u = q_* (p_* u)`. Here `C(x, y, p)` begins with `∏` over `c`, `q` and
`u`. -/
def transportComp (B : A → Type v) {a b c : A} (p : a ≐ b) (q : b ≐ c) (u : B a) :
    transport B (comp p q) u ≐ transport B q (transport B p u) :=
  J (C := fun x y p => ∀ (c : A) (q : y ≐ c) (u : B x),
      transport B (comp p q) u ≐ transport B q (transport B p u))
    (fun _ _ q u => refl (transport B q u)) p c q u

/-- **logic.typed.paths.proof.** For the functions `inv`, `comp` and `transport`, which are defined
from the rule J alone: the computations in (a) and (c), each proved by `rfl`, and elements of the types
in (b) and (c), given by one function for all points and paths. -/
theorem paths (A : Type u) :
    -- (a) `refl_a⁻¹ ≡ refl_a` and `refl_a · q ≡ q`
    ((∀ a : A, inv (refl a) = refl a) ∧ (∀ (a c : A) (q : a ≐ c), comp (refl a) q = q)) ∧
    -- (b)
    (Nonempty (∀ (a b : A) (p : a ≐ b), comp p (refl b) ≐ p) ∧
      Nonempty (∀ (a b : A) (p : a ≐ b), comp (inv p) p ≐ refl b) ∧
      Nonempty (∀ (a b : A) (p : a ≐ b), comp p (inv p) ≐ refl a) ∧
      Nonempty (∀ (a b c d : A) (p : a ≐ b) (q : b ≐ c) (r : c ≐ d),
        comp (comp p q) r ≐ comp p (comp q r))) ∧
    -- (c) `(refl_a)_* u ≡ u`, and `(p · q)_* u = q_* (p_* u)` has an element
    (∀ B : A → Type v,
      (∀ (a : A) (u : B a), transport B (refl a) u = u) ∧
      Nonempty (∀ (a b c : A) (p : a ≐ b) (q : b ≐ c) (u : B a),
        transport B (comp p q) u ≐ transport B q (transport B p u))) :=
  ⟨⟨fun _ => rfl, fun _ _ _ => rfl⟩,
    ⟨⟨fun _ _ => compRefl⟩, ⟨fun _ _ => invComp⟩, ⟨fun _ _ => compInv⟩,
      ⟨fun _ _ _ _ => assoc⟩⟩,
    fun B => ⟨fun _ _ => rfl, ⟨fun _ _ _ => transportComp B⟩⟩⟩

end

end Arche.Lessons.First.W1Types.Paths
