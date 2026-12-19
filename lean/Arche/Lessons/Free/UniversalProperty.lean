import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Free.UniversalProperty

universe u v
variable {X : Type u} {G : Type v} [Group G]

/-- grp.free.universal-property.proof-evaluate-words, cancel. The reduced form from grp.free.reduced-words. -/
noncomputable def rho (w : List (X × Bool)) : List (X × Bool) := by
  classical
  exact FreeGroup.reduce w

/-- grp.free.universal-property.proof-evaluate-words, generators. The carrier of grp.free.free-group. -/
def ReducedWord (X : Type u) : Type u :=
  {w : List (X × Bool) // FreeGroup.IsReduced w}

/-- grp.free.universal-property.proof-evaluate-words, extend. Group laws of grp.free.reduced-words-form-a-group via reduction identities. -/
noncomputable instance : Group (ReducedWord X) := by
  classical
  refine {
    mul := fun a b => ⟨rho (a.1 ++ b.1), FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem⟩
    one := ⟨[], FreeGroup.IsReduced.nil⟩
    inv := fun a => ⟨FreeGroup.invRev a.1, FreeGroup.IsReduced.of_reduce_eq (by
      rw [FreeGroup.reduce_invRev, a.2.reduce_eq])⟩
    mul_assoc := ?_
    one_mul := ?_
    mul_one := ?_
    inv_mul_cancel := ?_ }
  · intro a b c
    apply Subtype.ext
    change FreeGroup.reduce (FreeGroup.reduce (a.1 ++ b.1) ++ c.1) =
      FreeGroup.reduce (a.1 ++ FreeGroup.reduce (b.1 ++ c.1))
    conv => lhs; arg 1; arg 2; rw [← c.2.reduce_eq]
    conv => rhs; arg 1; arg 1; rw [← a.2.reduce_eq]
    rw [FreeGroup.reduce_append_reduce_reduce, FreeGroup.reduce_append_reduce_reduce,
      List.append_assoc]
  · intro a
    exact Subtype.ext a.2.reduce_eq
  · intro a
    apply Subtype.ext
    change FreeGroup.reduce (a.1 ++ []) = a.1
    rw [List.append_nil, a.2.reduce_eq]
  · intro a
    exact Subtype.ext FreeGroup.reduce_invRev_left_cancel

/-- grp.free.universal-property.proof-evaluate-words, extend. Multiplication reduces the concatenation. -/
theorem mul_val (a b : ReducedWord X) : (a * b).1 = rho (a.1 ++ b.1) := rfl

/-- grp.free.universal-property.proof-evaluate-words, values. The identity is empty. -/
theorem one_val : (1 : ReducedWord X).1 = [] := rfl

/-- grp.free.universal-property.proof-evaluate-words, unique. Inversion is formal reversal with signs flipped. -/
theorem inv_val (a : ReducedWord X) : (a⁻¹).1 = FreeGroup.invRev a.1 := rfl

/-- grp.free.universal-property.proof-evaluate-words, generators. Include a symbol as a positive singleton. -/
def incl (x : X) : ReducedWord X := ⟨[(x, true)], FreeGroup.IsReduced.singleton⟩

/-- grp.free.universal-property.proof-evaluate-words, values. Interpret both signs. -/
def letter (φ : X → G) (y : X × Bool) : G := if y.2 then φ y.1 else (φ y.1)⁻¹

/-- grp.free.universal-property.proof-evaluate-words, values. Evaluate in list order. -/
def val (φ : X → G) (w : List (X × Bool)) : G := (w.map (letter φ)).prod

/-- grp.free.universal-property.proof-evaluate-words, cancel. The normal form is reduced. -/
theorem rho_reduced (w : List (X × Bool)) : FreeGroup.IsReduced (rho w) := by
  classical
  exact FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem

/-- grp.free.universal-property.proof-evaluate-words, cancel. Deletions reach the normal form. -/
theorem rho_red (w : List (X × Bool)) : FreeGroup.Red w (rho w) := by
  classical
  exact FreeGroup.reduce.red

/-- grp.free.universal-property.proof-evaluate-words, cancel. Any reduced endpoint is the normal form. -/
theorem rho_unique {w r : List (X × Bool)} (hr : FreeGroup.IsReduced r)
    (h : FreeGroup.Red w r) : r = rho w := by
  classical
  exact hr.reduce_eq.symm.trans (FreeGroup.reduce.eq_of_red h).symm

/-- grp.free.universal-property.proof-evaluate-words, generators. Singletons distinguish symbols. -/
theorem incl_injective : Function.Injective (incl : X → ReducedWord X) := by
  intro x y h
  have e : [(x, true)] = [(y, true)] := congrArg (fun a : ReducedWord X => a.1) h
  simpa using e

variable (φ : X → G)

/-- grp.free.universal-property.proof-evaluate-words, values. Concatenation multiplies values even before reduction. -/
theorem val_append (p q : List (X × Bool)) : val φ (p ++ q) = val φ p * val φ q := by
  simp [val]

/-- grp.free.universal-property.proof-evaluate-words, cancel. Flipping either sign inverts its value. -/
theorem letter_inverse (x : X) (b : Bool) :
    letter φ (x, !b) = (letter φ (x, b))⁻¹ := by
  cases b <;> simp [letter]

/-- grp.free.universal-property.proof-evaluate-words, cancel. Delete one neighbouring inverse pair in context. -/
theorem val_delete (p q : List (X × Bool)) (x : X) (b : Bool) :
    val φ (p ++ (x, b) :: (x, !b) :: q) = val φ (p ++ q) := by
  calc
    _ = val φ p * (letter φ (x,b) * (letter φ (x,b))⁻¹) * val φ q := by
      rw [val_append]
      simp only [val, List.map_cons, List.prod_cons, letter_inverse, mul_assoc]
    _ = val φ (p ++ q) := by rw [mul_inv_cancel, mul_one, val_append]

/-- grp.free.universal-property.proof-evaluate-words, cancel. Iterate single deletions. -/
theorem val_red {w w' : List (X × Bool)} (h : FreeGroup.Red w w') :
    val φ w = val φ w' := by
  unfold FreeGroup.Red at h
  induction h with
  | refl => rfl
  | tail _ step ih =>
    cases step
    exact ih.trans (val_delete φ _ _ _ _)

/-- grp.free.universal-property.proof-evaluate-words, cancel. Reduction preserves the product. -/
theorem val_rho (w : List (X × Bool)) : val φ (rho w) = val φ w :=
  (val_red φ (rho_red w)).symm

/-- grp.free.universal-property.proof-evaluate-words, extend. Restrict evaluation to reduced words. -/
noncomputable def evaluate : ReducedWord X →* G where
  toFun w := val φ w.1
  map_one' := rfl
  map_mul' a b := by
    calc
      val φ (a * b).1 = val φ (rho (a.1 ++ b.1)) := by rw [mul_val]
      _ = val φ (a.1 ++ b.1) := val_rho φ _
      _ = val φ a.1 * val φ b.1 := val_append φ _ _

/-- grp.free.universal-property.proof-evaluate-words, extend. The homomorphism extends the assignment. -/
theorem evaluate_incl (x : X) : evaluate φ (incl x) = φ x := by
  change val φ [(x, true)] = _
  simp [val, letter]

/-- grp.free.universal-property.proof-evaluate-words, unique. The inverse generator is a negative singleton. -/
theorem incl_inv (x : X) : ((incl x)⁻¹ : ReducedWord X).1 = [(x, false)] := rfl

/-- grp.free.universal-property.proof-evaluate-words, unique. Package a reduced list. -/
def pack (w : List (X × Bool)) (h : FreeGroup.IsReduced w) : ReducedWord X := ⟨w, h⟩

/-- grp.free.universal-property.proof-evaluate-words, unique. Peel off a letter without changing an already reduced list. -/
theorem letters_product (y : X × Bool) (w : List (X × Bool))
    (h : FreeGroup.IsReduced (y :: w)) :
    pack (y :: w) h = pack [y] FreeGroup.IsReduced.singleton * pack w (List.IsChain.tail h) := by
  apply Subtype.ext
  rw [mul_val]
  exact rho_unique h FreeGroup.Red.refl

/-- grp.free.universal-property.proof-evaluate-words, unique. Agreement on signed letters propagates down a reduced list. -/
theorem unique (g : ReducedWord X →* G) (hg : ∀ x, g (incl x) = φ x) :
    g = evaluate φ := by
  have signed (y : X × Bool) :
      g (pack [y] FreeGroup.IsReduced.singleton) = letter φ y := by
    obtain ⟨x, b⟩ := y
    cases b
    · have neg : pack [(x, false)] FreeGroup.IsReduced.singleton =
          (incl x)⁻¹ := Subtype.ext (incl_inv x).symm
      rw [neg, map_inv, hg]
      rfl
    · exact hg x
  apply MonoidHom.ext
  rintro ⟨w, h⟩
  change g (pack w h) = val φ w
  induction w with
  | nil => exact map_one g
  | cons y w ih =>
    rw [letters_product y w h, map_mul, signed]
    exact congrArg (letter φ y * ·) (ih (List.IsChain.tail h))

/-- grp.free.universal-property.proof-evaluate-words, image. Products of signed letters lie in the least subgroup containing the images. -/
theorem image : (evaluate φ).range = Subgroup.closure (Set.range φ) := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    change (w.1.map (letter φ)).prod ∈ Subgroup.closure (Set.range φ)
    apply Subgroup.list_prod_mem
    intro z hz
    obtain ⟨⟨x, b⟩, _, rfl⟩ := List.mem_map.mp hz
    have hx : φ x ∈ Subgroup.closure (Set.range φ) := Subgroup.subset_closure ⟨x, rfl⟩
    cases b
    · exact (Subgroup.closure (Set.range φ)).inv_mem hx
    · exact hx
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨incl x, evaluate_incl φ x⟩

/-- grp.free.universal-property, all six steps of proof-evaluate-words. -/
theorem universal_property (φ : X → G) :
    Function.Injective (incl : X → ReducedWord X) ∧
    (∃! f : ReducedWord X →* G, ∀ x, f (incl x) = φ x) ∧
    ∀ f : ReducedWord X →* G, (∀ x, f (incl x) = φ x) →
      (∀ w : ReducedWord X, f w = (w.1.map fun y => if y.2 then φ y.1 else (φ y.1)⁻¹).prod) ∧
      f.range = Subgroup.closure (Set.range φ) := by
  have generators := incl_injective (X := X)
  have values := val_append φ
  have cancel := val_rho φ
  have extend := evaluate_incl φ
  have unique := unique φ
  have image := image φ
  refine ⟨generators, ⟨evaluate φ, extend, unique⟩, ?_⟩
  intro f hf
  rw [unique f hf]
  exact ⟨fun _ => rfl, image⟩

/-- grp.free.universal-property, freeness conclusion in the sense of grp.free.free-group. -/
def IsFreeOn (F : Type u) [Group F] (i : X → F) : Prop :=
  ∀ (H : Type v) [Group H] (ψ : X → H), ∃! f : F →* H, ∀ x, f (i x) = ψ x

/-- grp.free.universal-property, freeness for every target universe. -/
theorem reduced_words_free : IsFreeOn.{u,v} (ReducedWord X) incl := by
  intro H _ ψ
  exact (universal_property ψ).2.1

/-- grp.free.universal-property.proof-evaluate-words, extend. Closing remark on the empty alphabet and trivial extension. -/
theorem empty_alphabet [IsEmpty X] :
    (∀ w : ReducedWord X, w = 1) ∧ ∀ (φ : X → G) (w : ReducedWord X), evaluate φ w = 1 := by
  have trivialWord (w : ReducedWord X) : w = 1 := by
    obtain ⟨l, h⟩ := w
    cases l with
    | nil => rfl
    | cons y _ => exact isEmptyElim y.1
  refine ⟨trivialWord, fun ψ w => ?_⟩
  rw [trivialWord w, map_one]

end Arche.Lessons.Free.UniversalProperty
