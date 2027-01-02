import Arche.Lessons.Astra.LinearProjectiveSpace2.Plane

namespace Arche.Lessons.Astra.LinearProjectiveSpace2.Shared
open Plane

/-- An injective map of the finite set of lines is surjective. -/
theorem inverse (f : Equiv.Perm P) (h : ∀ s, Line s → Line (f '' s)) :
    ∀ s, Line s → Line (f.symm '' s) := by
  let L : {s : Set P // Line s} → {s : Set P // Line s} :=
    fun s => ⟨f '' s.1, h _ s.2⟩
  have inj : Function.Injective L :=
    fun _ _ e => Subtype.ext (Set.image_injective.mpr f.injective (congrArg Subtype.val e))
  intro s hs
  obtain ⟨t,ht⟩ := Finite.surjective_of_injective inj ⟨s,hs⟩
  have he : f '' t.val = s := congrArg Subtype.val ht
  rw [← he, Set.image_image]
  simpa [Set.image_id'] using t.property

def col : Subgroup (Equiv.Perm P) where
  carrier := {f | ∀ s, Line s → Line (f '' s)}
  one_mem' := by intro s hs; simpa
  mul_mem' := by
    intro f g hf hg s hs
    have := hf _ (hg s hs)
    rw [Set.image_image] at this
    exact this
  inv_mem' := fun {f} hf => inverse f hf

theorem mem_col {f : Equiv.Perm P} : f ∈ col ↔ ∀ s, Line s → Line (f '' s) := Iff.rfl

open Matrix
open scoped MatrixGroups
abbrev G := GL (Fin 3) K

noncomputable def act : G ≃* (V ≃ₗ[K] V) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv K V)

/-- Restriction of the matrix action to nonzero vectors. -/
noncomputable def perm (g : G) : Equiv.Perm P :=
  (act g).toEquiv.subtypeEquiv (fun x => by
    change x ≠ 0 ↔ act g x ≠ 0
    simp)

lemma perm_apply (g : G) (x : P) : (perm g x).val = act g x.val := rfl

theorem preserves (g : G) : perm g ∈ col := by
  rintro _ ⟨a,b,c,hab,hc,rfl⟩
  refine ⟨perm g a,perm g b,perm g c,(perm g).injective.ne hab,?_,?_⟩
  · rw [perm_apply, hc, map_add, perm_apply, perm_apply]
  · simp

noncomputable def action : G →* col where
  toFun g := ⟨perm g, preserves g⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change act 1 x.val = x.val
    rw [map_one]; rfl
  map_mul' g h := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change act (g*h) x.val = act g (act h x.val)
    rw [map_mul]; rfl

theorem faithful : Function.Injective action := by
  intro g h e
  apply act.injective
  ext x : 1
  by_cases hx : x = 0
  · simp [hx]
  exact congrArg (fun f : col => (f.val ⟨x,hx⟩).val) e

theorem order : Nat.card G = 168 := by
  rw [Matrix.card_GL_field, show Fintype.card K = 2 by simp [K]]
  decide

def Result : Prop :=
  (∀ (g : G) (x : P), ((action g).val x).val = g.val *ᵥ x.val) ∧
  Function.Bijective action ∧ Nonempty (G ≃* col) ∧ Nat.card col = 168 ∧
  Nat.card G = 168 ∧
  Function.Bijective (SpecialLinearGroup.toGL : SL(3,K) →* G) ∧
  Function.Bijective (ProjGenLinGroup.mk : G →* PGL(3,K)) ∧
  Function.Bijective (QuotientGroup.mk' (Subgroup.center SL(3,K)))

theorem conclude (onto : Function.Surjective action) : Result := by
  have one (u : Kˣ) : u = 1 := by
    have hc : Nat.card Kˣ = 1 := by rw [Nat.card_units]; simp [K]
    have := (Nat.card_eq_one_iff_unique.mp hc).1
    exact Subsingleton.elim _ _
  have proj : Function.Injective (ProjGenLinGroup.mk : G →* PGL(3,K)) := by
    intro g h he
    obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp he
    simpa [one u] using hu
  have sl : Function.Injective (SpecialLinearGroup.toGL : SL(3,K) →* G) :=
    SpecialLinearGroup.toGL_injective
  let e := MulEquiv.ofBijective action ⟨faithful,onto⟩
  refine ⟨fun _ _ => rfl, ⟨faithful,onto⟩, ⟨e⟩, (Nat.card_congr e.toEquiv).symm.trans order,
    order, ⟨sl, ?_⟩, ⟨proj, ProjGenLinGroup.mk_surjective⟩, ⟨?_,QuotientGroup.mk'_surjective _⟩⟩
  · intro g
    exact ⟨⟨g.val,congrArg Units.val (one (GeneralLinearGroup.det g))⟩,Units.ext rfl⟩
  · rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', ← SpecialLinearGroup.toPGL_ker,
      MonoidHom.ker_eq_bot_iff]
    exact proj.comp sl

end Arche.Lessons.Astra.LinearProjectiveSpace2.Shared
