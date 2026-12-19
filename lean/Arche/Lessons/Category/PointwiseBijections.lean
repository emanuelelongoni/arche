import Arche.Lessons.Category.Yoneda

/-!
# Pointwise bijections can fail naturality

For cat.yoneda.pointwise.witness, `Arche.Yoneda.H (PUnit : Type u)` models
Set(1, –) on `Type u`. Thus `(H PUnit).obj X` is `PUnit ⟶ X` and
`(H PUnit).map f g` is the prose composite f ∘ g.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.PointwiseBijections

open CategoryTheory
open Arche.Yoneda (H)

universe u

/-- cat.yoneda.pointwise.witness, step 1. The exceptional set. -/
abbrev B : Type u := ULift.{u} Bool

/-- cat.yoneda.pointwise.witness, step 1. The first member. -/
def zero : B.{u} := ⟨false⟩

/-- cat.yoneda.pointwise.witness, step 1. The second member. -/
def one : B.{u} := ⟨true⟩

/-- cat.yoneda.pointwise.witness, step 1. Exchange the two members. -/
def swap (b : B.{u}) : B.{u} := ⟨!b.down⟩

/-- cat.yoneda.pointwise.witness, step 1. Exchange zero for one. -/
theorem swap_zero : swap zero.{u} = one := rfl

/-- cat.yoneda.pointwise.witness, step 1. Exchange one for zero. -/
theorem swap_one : swap one.{u} = zero := rfl

/-- cat.yoneda.pointwise.witness, step 1. Two exchanges cancel. -/
theorem swap_swap (b : B.{u}) : swap (swap b) = b := by
  obtain ⟨v⟩ := b
  cases v <;> rfl

/-- cat.yoneda.pointwise.witness, step 1. The members are distinct. -/
theorem zero_ne_one : zero.{u} ≠ one := by
  intro h
  exact Bool.false_ne_true (congrArg ULift.down h)

variable {X : Type u}

/-- cat.yoneda.pointwise.witness, step 1. The constant code at x. -/
def code (x : X) : (H (PUnit : Type u)).obj X := ↾fun _ => x

/-- cat.yoneda.pointwise.witness, step 1. Apply the underlying arrow at the point. -/
abbrev star (g : (H (PUnit : Type u)).obj X) : X :=
  (show (PUnit : Type u) ⟶ X from g) PUnit.unit

/-- cat.yoneda.pointwise.witness, step 1. Read the constant at the point. -/
theorem code_star (x : X) : star (code x) = x := rfl

/-- cat.yoneda.pointwise.witness, step 2. Agreement at the only input suffices. -/
theorem code_eval (g : (H (PUnit : Type u)).obj X) : code (star g) = g := by
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  rfl

/-- cat.yoneda.pointwise.witness, step 1. Alter the encoding only at B. -/
noncomputable def encode (X : Type u) : X → (H (PUnit : Type u)).obj X := by
  classical
  exact Function.update (fun Y : Type u => @code Y) B (fun b => code (swap b)) X

/-- cat.yoneda.pointwise.witness, step 1. Ordinary codes away from B. -/
theorem encode_off (h : X ≠ B) (x : X) : encode X x = code x := by
  classical
  unfold encode
  rw [Function.update_of_ne h]

/-- cat.yoneda.pointwise.witness, step 1. Exchanged codes at B. -/
theorem encode_B (b : B.{u}) : encode B b = code (swap b) := by
  classical
  unfold encode
  rw [Function.update_self]

/-- cat.yoneda.pointwise.witness, step 2. Evaluate and exchange only at B. -/
noncomputable def decode (X : Type u) : (H (PUnit : Type u)).obj X → X := by
  classical
  exact Function.update (fun Y : Type u => fun g : (H (PUnit : Type u)).obj Y =>
    star g) B (fun g => swap (star g)) X

/-- cat.yoneda.pointwise.witness, step 2. Ordinary evaluation away from B. -/
theorem decode_off (h : X ≠ B) (g : (H (PUnit : Type u)).obj X) :
    decode X g = star g := by
  classical
  unfold decode
  rw [Function.update_of_ne h]

/-- cat.yoneda.pointwise.witness, step 2. Exchange the value at B. -/
theorem decode_B (g : (H (PUnit : Type u)).obj B) :
    decode B g = swap (star g) := by
  classical
  unfold decode
  rw [Function.update_self]

/-- cat.yoneda.pointwise.witness, step 2. Recover the input. -/
theorem decode_encode (X : Type u) (x : X) : decode X (encode X x) = x := by
  by_cases h : X = B
  · subst X
    calc
      decode B (encode B x) = swap (star (code (swap x))) := by rw [decode_B, encode_B]
      _ = swap (swap x) := congrArg swap (code_star _)
      _ = x := swap_swap x
  · rw [decode_off h, encode_off h, code_star]

/-- cat.yoneda.pointwise.witness, step 2. Recover the function. -/
theorem encode_decode (X : Type u) (g : (H (PUnit : Type u)).obj X) :
    encode X (decode X g) = g := by
  by_cases h : X = B
  · subst X
    calc
      encode B (decode B g) = code (swap (swap (star g))) := by rw [encode_B, decode_B]
      _ = code (star g) := congrArg code (swap_swap _)
      _ = g := code_eval g
  · rw [encode_off h, decode_off h, code_eval]

/-- cat.yoneda.pointwise.witness, step 2. Decode equal outputs and supply each preimage. -/
theorem encode_bijective (X : Type u) : Function.Bijective (encode X) := by
  constructor
  · intro x y h
    calc
      x = decode X (encode X x) := (decode_encode X x).symm
      _ = decode X (encode X y) := congrArg (decode X) h
      _ = y := decode_encode X y
  · intro g
    exact ⟨decode X g, encode_decode X g⟩

/-- cat.yoneda.pointwise.witness, step 3. Pick zero. -/
def f : (PUnit : Type u) ⟶ B.{u} := ↾fun _ => zero

/-- cat.yoneda.pointwise.witness, step 3. Every endomap of the singleton is its identity. -/
theorem encode_point : encode (PUnit : Type u) PUnit.unit = 𝟙 PUnit := by
  apply ConcreteCategory.hom_ext
  intro t
  exact Subsingleton.elim _ _

/-- cat.yoneda.pointwise.witness, step 3. Postcompose the identity with f. -/
theorem across : (H PUnit).map f.{u} (encode PUnit PUnit.unit) = code zero := by
  rw [encode_point]
  change 𝟙 PUnit ≫ f = code zero
  rw [Category.id_comp]
  rfl

/-- cat.yoneda.pointwise.witness, step 3. Encode the value of f at B. -/
theorem down : encode B (f.{u} PUnit.unit) = code one := by
  change encode B zero = code one
  rw [encode_B, swap_zero]

/-- cat.yoneda.pointwise.witness, step 3. The codes differ at the point. -/
theorem codes_ne : code zero.{u} ≠ code one := by
  intro h
  exact zero_ne_one (congrArg (fun g : (H (PUnit : Type u)).obj B => star g) h)

/-- cat.yoneda.pointwise.witness, step 3. The two paths disagree. -/
theorem square_fails :
    (H PUnit).map f.{u} (encode PUnit PUnit.unit) ≠ encode B (f PUnit.unit) := by
  rw [across, down]
  exact codes_ne

/-- cat.yoneda.pointwise.witness, steps 1–3 and conclusion. Refute cat.yoneda.pointwise
while retaining the natural isomorphism given by the ordinary codes. -/
theorem pointwise :
    (∀ X : Type u, X ≠ B → (∀ x : X, encode X x = code x) ∧
      ∀ g : (H PUnit).obj X, decode X g = star g) ∧
    ((∀ b : B.{u}, encode B b = code (swap b)) ∧
      ∀ g : (H (PUnit : Type u)).obj B.{u}, decode B g = swap (star g)) ∧
    (∀ X : Type u, (∀ x, decode X (encode X x) = x) ∧
      (∀ g, encode X (decode X g) = g) ∧ Function.Bijective (encode X)) ∧
    ((H PUnit).map f.{u} (encode PUnit PUnit.unit) = code zero ∧
      encode B (f.{u} PUnit.unit) = code one ∧ code zero.{u} ≠ code one) ∧
    (¬ ∃ α : 𝟭 (Type u) ⟶ H PUnit, ∀ (X : Type u) (x : X), α.app X x = encode X x) ∧
    (¬ ∀ θ : (X : Type u) → X → (H (PUnit : Type u)).obj X,
      (∀ X, Function.Bijective (θ X)) → ∀ {X Y : Type u} (j : X ⟶ Y) (x : X),
        (H PUnit).map j (θ X x) = θ Y (j x)) ∧
    Nonempty (𝟭 (Type u) ≅ H (PUnit : Type u)) := by
  refine ⟨fun _ h => ⟨encode_off h, decode_off h⟩, ⟨encode_B, decode_B⟩,
    fun X => ⟨decode_encode X, encode_decode X, encode_bijective X⟩,
    ⟨across, down, codes_ne⟩, ?_, ?_, ⟨Arche.Yoneda.point⟩⟩
  · rintro ⟨α, ha⟩
    apply square_fails.{u}
    rw [← ha, ← ha]
    exact (α.naturality_apply f PUnit.unit).symm
  · intro h
    exact square_fails.{u} (h encode encode_bijective f PUnit.unit)

end Arche.Lessons.Category.PointwiseBijections
