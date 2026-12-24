import Arche.Lessons.Braids.SharedB

/-! # The group `G_β`

The definition from `grp.braids.link-group`, and the fact that `β(x_i)` is a conjugate of a generator. -/

namespace Arche.Lessons.Braids.LinkGroupDef

variable {n : ℕ}

/-- The relator `x_i β(x_i)⁻¹`. -/
def relator (b : Braid n) (i : Fin n) : FreeGroup (Fin n) :=
  .of i * (act n b (.of i))⁻¹

/-- The relators of `G_β`. -/
def rels (b : Braid n) : Set (FreeGroup (Fin n)) := Set.range (relator b)

/-- `G_β = ⟨x_1, …, x_n ∣ β(x_1) = x_1, …, β(x_n) = x_n⟩`. -/
abbrev G (b : Braid n) : Type := PresentedGroup (rels b)

/-- The generator `x_i` of `G_β`. -/
def x (b : Braid n) (i : Fin n) : G b := PresentedGroup.of i

/-- The projection of the free group to `G_β`. -/
def proj (b : Braid n) : FreeGroup (Fin n) →* G b := PresentedGroup.mk (rels b)

@[simp] lemma proj_of (b : Braid n) (i : Fin n) : proj b (.of i) = x b i := rfl

/-- The relations hold in `G_β`. -/
lemma relation (b : Braid n) (i : Fin n) : proj b (act n b (.of i)) = x b i := by
  have := PresentedGroup.one_of_mem (rels := rels b) ⟨i, rfl⟩
  rw [relator, map_mul, map_inv, mul_inv_eq_one] at this
  exact this.symm

/-- So `β(w) = w` holds in `G_β` for every `w` in the free group. -/
lemma proj_act (b : Braid n) (w : FreeGroup (Fin n)) : proj b (act n b w) = proj b w := by
  have : (proj b).comp (act n b).toMonoidHom = proj b := FreeGroup.ext_hom _ _ (relation b)
  exact DFunLike.congr_fun this w

/-- The universal property of `G_β`. -/
def lift {H : Type*} [Group H] (b : Braid n) (f : FreeGroup (Fin n) →* H)
    (h : ∀ i, f (act n b (.of i)) = f (.of i)) : G b →* H :=
  PresentedGroup.toGroup (f := fun i => f (.of i)) (by
    have e : FreeGroup.lift (fun i => f (.of i)) = f := FreeGroup.ext_hom _ _ fun i => by simp
    rintro _ ⟨i, rfl⟩
    rw [e, relator, map_mul, map_inv, h, mul_inv_cancel])

@[simp] lemma lift_x {H : Type*} [Group H] (b : Braid n) (f : FreeGroup (Fin n) →* H) (h)
    (i : Fin n) : lift b f h (x b i) = f (.of i) := PresentedGroup.toGroup.of _

lemma hom_ext {H : Type*} [Group H] {b : Braid n} {f g : G b →* H}
    (h : ∀ i, f (x b i) = g (x b i)) : f = g := PresentedGroup.ext h

/-- Each `β(x_i)` is a conjugate of some `x_j`. -/
lemma act_conj_gen (b : Braid n) (i : Fin n) :
    ∃ j, IsConj (FreeGroup.of j) (act n b (.of i)) := ⟨_, act_conj b i⟩

/-- An isomorphism of the groups that sends each `x_i` to a conjugate of some `x_j`. -/
def Respects {m : ℕ} {b : Braid n} {c : Braid m} (f : G b ≃* G c) : Prop :=
  ∀ i, ∃ j, IsConj (x c j) (f (x b i))

end Arche.Lessons.Braids.LinkGroupDef
