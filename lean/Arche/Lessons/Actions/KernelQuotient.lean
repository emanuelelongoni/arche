import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Finite.Perm

namespace Arche.Lessons.Actions.KernelQuotient
open MulAction
variable {G : Type*} [Group G]

variable {X : Type*}

def Result (ρ : G →* Equiv.Perm X) : Prop :=
  ∃ f : G ⧸ ρ.ker →* Equiv.Perm X, (∀ g : G, f ↑g = ρ g) ∧
    Function.Injective f ∧ f.range = ρ.range ∧
    (Finite X → Finite (G ⧸ ρ.ker) ∧ ρ.ker.index ∣ (Nat.card X).factorial ∧
      (ρ.ker = ⊥ → Finite G ∧ Nat.card G ∣ (Nat.card X).factorial))

-- First route s3–4, direct route s4–5.
lemma count (ρ : G →* Equiv.Perm X) (f : G ⧸ ρ.ker →* Equiv.Perm X)
    (inj : Function.Injective f) [Finite X] :
    Finite (G ⧸ ρ.ker) ∧ ρ.ker.index ∣ (Nat.card X).factorial ∧
      (ρ.ker = ⊥ → Finite G ∧ Nat.card G ∣ (Nat.card X).factorial) := by
  have fin := Finite.of_injective f inj
  have dvd : ρ.ker.index ∣ (Nat.card X).factorial := by
    rw [← Nat.card_perm]
    exact Subgroup.card_dvd_of_injective f inj
  refine ⟨fin,dvd,?_⟩
  intro h
  rw [h, Subgroup.index_bot] at dvd
  exact ⟨Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero _) dvd), dvd⟩

lemma sameImage (ρ : G →* Equiv.Perm X) (f : G ⧸ ρ.ker →* Equiv.Perm X)
    (e : ∀ g : G, f ↑g = ρ g) : f.range = ρ.range := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g,(e g).symm⟩
  · rintro ⟨g,rfl⟩
    exact ⟨↑g,e g⟩

theorem firstIso (G X : Type*) [Group G] [MulAction G X] : Result (toPermHom G X) := by
  let ρ := toPermHom G X
  let e := QuotientGroup.quotientKerEquivRange ρ -- s1
  let f := ρ.range.subtype.comp e.toMonoidHom
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have rule : ∀ g : G, f ↑g = ρ g := fun _ => rfl -- s2, action as permutations
  exact ⟨f,rule,inj,sameImage ρ f rule,fun _ => count ρ f inj⟩

theorem direct (G X : Type*) [Group G] [MulAction G X] : Result (toPermHom G X) := by
  let ρ := toPermHom G X
  have s1 (g h : G) (eq : (g : G ⧸ ρ.ker) = ↑h) : ρ g = ρ h := by
    have hk : ρ (g⁻¹*h) = 1 := QuotientGroup.eq.mp eq
    calc
      ρ g = ρ (g*(g⁻¹*h)) := by rw [map_mul, hk, mul_one]
      _ = ρ h := by simp
  let f : G ⧸ ρ.ker →* Equiv.Perm X := {
    toFun := Quotient.lift ρ (fun g h r => s1 g h (Quotient.sound r))
    map_one' := Equiv.ext (one_smul G) -- s2
    map_mul' := by
      intro q p
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective p
      exact Equiv.ext (mul_smul g h) }
  have s3 : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    apply bot_unique
    intro q hq
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    exact (QuotientGroup.eq_one_iff g).mpr (show g ∈ ρ.ker from hq)
  exact ⟨f,fun _ => rfl,s3,sameImage ρ f (fun _ => rfl),fun _ => count ρ f s3⟩ -- s6

end Arche.Lessons.Actions.KernelQuotient
