import Arche.Lessons.Category.ContravariantHom

/-!
Yoneda's lemma for contravariant functors to sets. In Lean `f ≫ g` is the prose `g ∘ f`. The presheaf
`y(A)` is `contravariant A`, the contravariant hom-functor certified for `cat.yoneda.contravariant`.
Mathlib's Yoneda embedding, its Yoneda lemma and their consequences are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Looks.Lemma

open CategoryTheory Opposite Arche.Lessons.Category.ContravariantHom

universe u v

variable {C : Type u} [Category.{v} C]

/-- `x · h = P(h)(x)`, the element `x ∈ P(T)` moved along `h : S → T`. -/
def move (P : Cᵒᵖ ⥤ Type v) {S T : C} (x : P.obj (op T)) (h : S ⟶ T) : P.obj (op S) := P.map h.op x

/-- `P` respects identities: `x · 1 = x`. -/
theorem move_id (P : Cᵒᵖ ⥤ Type v) {T : C} (x : P.obj (op T)) : move P x (𝟙 T) = x := by
  change P.map (𝟙 (op T)) x = x
  rw [P.map_id]
  rfl

/-- `P` respects composition: `x · (h ∘ w) = (x · h) · w`. -/
theorem move_comp (P : Cᵒᵖ ⥤ Type v) {S S' T : C} (x : P.obj (op T)) (h : S ⟶ T) (w : S' ⟶ S) :
    move P x (w ≫ h) = move P (move P x h) w := by
  change P.map (h.op ≫ w.op) x = P.map w.op (P.map h.op x)
  rw [P.map_comp]
  rfl

/-- Step 1. The maps `h ↦ x · h` form a natural transformation `x̂ : y(A) ⇒ P`. -/
def hat (P : Cᵒᵖ ⥤ Type v) {A : C} (x : P.obj (op A)) : contravariant A ⟶ P where
  app S := ↾fun h : S.unop ⟶ A => move P x h
  naturality S S' w := by
    have step : ∀ h : S.unop ⟶ A, move P x (w.unop ≫ h) = move P (move P x h) w.unop :=
      fun h => move_comp P x h w.unop
    ext h
    exact step h

/-- Naturality of `α : P ⇒ Q`, read on elements: `α(x · h) = α(x) · h`. -/
theorem natural {P Q : Cᵒᵖ ⥤ Type v} (α : P ⟶ Q) {S T : C} (x : P.obj (op T)) (h : S ⟶ T) :
    α.app (op S) (move P x h) = move Q (α.app (op T) x) h :=
  congrArg (fun f : P.obj (op T) ⟶ Q.obj (op S) => f x) (α.naturality h.op)

/-- Step 2, first half. If `α : y(A) ⇒ P` is natural and `x = α_A(1_A)`, then `α = x̂`. -/
theorem eq_hat {P : Cᵒᵖ ⥤ Type v} {A : C} (α : contravariant A ⟶ P) :
    α = hat P (α.app (op A) (𝟙 A)) := by
  have step : ∀ (S : C) (h : S ⟶ A), α.app (op S) h = move P (α.app (op A) (𝟙 A)) h := by
    intro S h
    calc α.app (op S) h = α.app (op S) (h ≫ 𝟙 A) := by rw [Category.comp_id]
      _ = α.app (op S) (move (contravariant A) (𝟙 A) h) := rfl
      _ = move P (α.app (op A) (𝟙 A)) h := natural α (𝟙 A) h
  ext S h
  exact step S.unop h

/-- Step 2, second half. If `x̂ = ẑ`, then `x = x · 1 = z · 1 = z`. -/
theorem hat_injective {P : Cᵒᵖ ⥤ Type v} {A : C} {x z : P.obj (op A)} (same : hat P x = hat P z) :
    x = z := by
  have atOne : move P x (𝟙 A) = move P z (𝟙 A) :=
    congrArg (fun α : contravariant A ⟶ P => α.app (op A) (𝟙 A)) same
  rwa [move_id, move_id] at atOne

/-- Step 3, first claim. `(x · k) · h = x · (k ∘ h)`. -/
theorem hat_move (P : Cᵒᵖ ⥤ Type v) {A B : C} (x : P.obj (op A)) (k : B ⟶ A) (S : C) (h : S ⟶ B) :
    (hat P (move P x k)).app (op S) h = (hat P x).app (op S) (h ≫ k) :=
  (move_comp P x k h).symm

/-- Step 3, second claim. `β_A(x) · h = β_S(x · h)`, the naturality of `β`. -/
theorem hat_app {P Q : Cᵒᵖ ⥤ Type v} (β : P ⟶ Q) {A : C} (x : P.obj (op A)) :
    hat Q (β.app (op A) x) = hat P x ≫ β := by
  ext S h
  exact (natural β x h).symm

/-- Step 4. The transformation `ĵ : y(A) ⇒ y(B)` of an arrow `j : A → B`, an element of `y(B)(A)`. -/
def along {A B : C} (j : A ⟶ B) : contravariant A ⟶ contravariant B := hat (contravariant B) j

/-- Step 4. `ĵ(h) = j · h = j ∘ h`. -/
theorem along_app {A B : C} (j : A ⟶ B) (S : C) (h : S ⟶ A) : (along j).app (op S) h = h ≫ j := rfl

/-- Step 4. By (a), `j ↦ ĵ` is a bijection. -/
theorem along_bijective (A B : C) : Function.Bijective (along : (A ⟶ B) → _) :=
  ⟨fun _ _ same => hat_injective same, fun α => ⟨α.app (op A) (𝟙 A), (eq_hat α).symm⟩⟩

/-- Step 4. The identity gives `h ↦ h`. -/
theorem along_id (A : C) : along (𝟙 A) = 𝟙 (contravariant A) := by
  ext S h
  exact Category.comp_id (X := S.unop) h

/-- Step 4. The composite `k ∘ j` gives `h ↦ k ∘ (j ∘ h)`. -/
theorem along_comp {A B D : C} (j : A ⟶ B) (k : B ⟶ D) : along (j ≫ k) = along j ≫ along k := by
  ext S h
  exact (Category.assoc (W := S.unop) h j k).symm

/-- Step 4, the last claim. `y(A)` and `y(B)` are isomorphic if and only if `A` and `B` are. -/
theorem iso_iff (A B : C) : Nonempty (contravariant A ≅ contravariant B) ↔ Nonempty (A ≅ B) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨j, hj⟩ := (along_bijective A B).2 e.hom
    obtain ⟨k, hk⟩ := (along_bijective B A).2 e.inv
    have one : j ≫ k = 𝟙 A := by
      apply (along_bijective A A).1
      rw [along_comp, along_id, hj, hk, e.hom_inv_id]
    have two : k ≫ j = 𝟙 B := by
      apply (along_bijective B B).1
      rw [along_comp, along_id, hj, hk, e.inv_hom_id]
    exact ⟨⟨j, k, one, two⟩⟩
  · rintro ⟨j⟩
    refine ⟨⟨along j.hom, along j.inv, ?_, ?_⟩⟩
    · rw [← along_comp, j.hom_inv_id, along_id]
    · rw [← along_comp, j.inv_hom_id, along_id]

/-- **`cat.looks.lemma.proof`.** (a) For `x ∈ P(A)` the maps `h ↦ x · h` form a natural transformation
`x̂ : y(A) ⇒ P`, and a natural `α : y(A) ⇒ P` is `x̂` for exactly one `x`, namely `x = α_A(1_A)`.
(b) The transformation of `x · k` is `h ↦ x̂(k ∘ h)`, and that of `β_A(x)` is `β ∘ x̂`.
(c) `j ↦ (h ↦ j ∘ h)` is a bijection from the arrows `A → B` to the natural transformations
`y(A) ⇒ y(B)`; it respects identities and composition; and `y(A) ≅ y(B)` if and only if `A ≅ B`. -/
theorem yoneda :
    (∀ (P : Cᵒᵖ ⥤ Type v) (A : C),
      (∀ (x : P.obj (op A)) (S : C) (h : S ⟶ A), (hat P x).app (op S) h = P.map h.op x) ∧
      ∀ (α : contravariant A ⟶ P) (x : P.obj (op A)), α = hat P x ↔ x = α.app (op A) (𝟙 A)) ∧
    ((∀ (P : Cᵒᵖ ⥤ Type v) (A B : C) (k : B ⟶ A) (x : P.obj (op A)) (S : C) (h : S ⟶ B),
        (hat P (P.map k.op x)).app (op S) h = (hat P x).app (op S) (h ≫ k)) ∧
      ∀ (P Q : Cᵒᵖ ⥤ Type v) (β : P ⟶ Q) (A : C) (x : P.obj (op A)),
        hat Q (β.app (op A) x) = hat P x ≫ β) ∧
    ((∀ (A B : C) (j : A ⟶ B) (S : C) (h : S ⟶ A), (along j).app (op S) h = h ≫ j) ∧
      (∀ A B : C, Function.Bijective
        (along : (A ⟶ B) → (contravariant A ⟶ contravariant B))) ∧
      (∀ A : C, along (𝟙 A) = 𝟙 (contravariant A)) ∧
      (∀ (A B D : C) (j : A ⟶ B) (k : B ⟶ D), along (j ≫ k) = along j ≫ along k) ∧
      ∀ A B : C, Nonempty (contravariant A ≅ contravariant B) ↔ Nonempty (A ≅ B)) := by
  refine ⟨fun P A => ⟨fun _ _ _ => rfl, fun α x => ⟨fun h => ?_, fun h => ?_⟩⟩,
    ⟨fun P _ _ k x S h => hat_move P x k S h, fun _ _ β _ x => hat_app β x⟩,
    fun _ _ j S h => along_app j S h, along_bijective, along_id, fun _ _ _ => along_comp, iso_iff⟩
  · exact hat_injective (h.symm.trans (eq_hat α))
  · rw [h]
    exact eq_hat α

end Arche.Lessons.Next.N6Looks.Lemma
