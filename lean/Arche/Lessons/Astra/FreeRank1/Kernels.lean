import Mathlib
import Arche.Lessons.Next.N7Chains.Generate
import Arche.Drills.Items.MoreThanPairs

namespace Arche.Lessons.Astra.FreeRank1.Kernels
open Function Arche.Lessons.Next.N7Chains Arche.Drills.Items.MoreThanPairs

abbrev Epi (G Q : Type*) [Group G] [Group Q] := {f : G →* Q // Surjective f}
abbrev NormalChoices (G Q : Type*) [Group G] [Group Q] :=
  {N : Subgroup G // ∃ _ : N.Normal, Nonempty ((G ⧸ N) ≃* Q)}

variable {G Q : Type*} [Group G] [Group Q]

def project (f : Epi G Q) : NormalChoices G Q :=
  ⟨f.val.ker, inferInstance, ⟨QuotientGroup.quotientKerEquivOfSurjective _ f.property⟩⟩

lemma onto : Surjective (project (G := G) (Q := Q)) := by
  rintro ⟨N,hN,⟨e⟩⟩
  refine ⟨⟨e.toMonoidHom.comp (QuotientGroup.mk' N), e.surjective.comp
    (QuotientGroup.mk'_surjective _)⟩, Subtype.ext ?_⟩
  change (e.toMonoidHom.comp (QuotientGroup.mk' N)).ker = N
  ext x
  simp

def act (a : MulAut Q) (f : Epi G Q) : Epi G Q :=
  ⟨a.toMonoidHom.comp f.val, a.surjective.comp f.property⟩

lemma fixed (a : MulAut Q) (f : Epi G Q) : project (act a f) = project f := by
  apply Subtype.ext
  change (a.toMonoidHom.comp f.val).ker = f.val.ker
  ext x
  simp

lemma orbit (f g : Epi G Q) : f.val.ker = g.val.ker ↔ ∃! a : MulAut Q, act a f = g := by
  constructor
  · intro h
    let u := QuotientGroup.liftEquiv f.val.ker f.property rfl
    let v := QuotientGroup.liftEquiv f.val.ker g.property h
    let a : MulAut Q := u.symm.trans v
    have ha : act a f = g := by
      apply Subtype.ext
      apply DFunLike.ext
      intro x
      change v (u.symm (u (QuotientGroup.mk x))) = v (QuotientGroup.mk x)
      rw [u.symm_apply_apply]
    refine ⟨a,ha,?_⟩
    intro b hb
    apply DFunLike.ext
    intro y
    obtain ⟨x,rfl⟩ := f.property y
    exact DFunLike.congr_fun (congrArg Subtype.val (hb.trans ha.symm)) x
  · rintro ⟨a,rfl,_⟩
    exact congrArg Subtype.val (fixed a f).symm

lemma count [Group.FG G] [Finite Q] :
    Finite (Epi G Q) ∧ Nat.card (NormalChoices G Q) = Nat.card (Epi G Q) / Nat.card (MulAut Q) := by
  classical
  obtain ⟨X,hX,f,hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp (inferInstance : Group.FG G)
  have fin : Finite (Epi G Q) := by
    refine Finite.of_injective (fun g : Epi G Q => FreeGroup.lift.symm (g.val.comp f)) ?_
    intro g k h
    have eq := FreeGroup.lift.symm.injective h
    refine Subtype.ext (DFunLike.ext _ _ fun x => ?_)
    obtain ⟨y,rfl⟩ := hf x
    exact DFunLike.congr_fun eq y
  let base : NormalChoices G Q → Epi G Q := surjInv onto
  have hb (N) : project (base N) = N := rightInverse_surjInv onto N
  let t : NormalChoices G Q × MulAut Q → Epi G Q := fun z => act z.2 (base z.1)
  have bij : Bijective t := by
    constructor
    · rintro ⟨N,a⟩ ⟨M,b⟩ h
      have eq := congrArg project h
      simp only [t, fixed, hb] at eq
      subst M
      have ex := (orbit (base N) (act b (base N))).mp (congrArg Subtype.val (fixed b _).symm)
      exact Prod.ext rfl (ex.unique h rfl)
    · intro g
      obtain ⟨a,ha,_⟩ := (orbit (base (project g)) g).mp (congrArg Subtype.val (hb _))
      exact ⟨⟨project g,a⟩,ha⟩
  refine ⟨fin,?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective t bij), Nat.card_prod,
    Nat.mul_div_cancel _ Nat.card_pos]

lemma tuples (n : ℕ) :
    Nat.card (Epi (FreeGroup (Fin n)) Q) = Shared.tuples n Q := by
  symm
  exact Nat.card_congr (Equiv.subtypeEquiv FreeGroup.lift fun _ =>
    FreeGroup.lift_surjective_iff_closure_range_eq_top.symm)

abbrev Cy (n : ℕ) := Multiplicative (ZMod n)
abbrev S := Equiv.Perm (Fin 3)

lemma examples :
    (Nat.card (Epi (FreeGroup (Fin 2)) (Cy 2)) = 3 ∧ Nat.card (MulAut (Cy 2)) = 1 ∧
      Nat.card (NormalChoices (FreeGroup (Fin 2)) (Cy 2)) = 3) ∧
    (Nat.card (Epi (FreeGroup (Fin 2)) (Cy 3)) = 8 ∧ Nat.card (MulAut (Cy 3)) = 2 ∧
      Nat.card (NormalChoices (FreeGroup (Fin 2)) (Cy 3)) = 4) ∧
    (Nat.card (Epi (FreeGroup (Fin 2)) S) = 18 ∧ Nat.card (MulAut S) = 6 ∧
      Nat.card (NormalChoices (FreeGroup (Fin 2)) S) = 3) := by
  classical
  have c2 : Shared.tuples 2 (Cy 2) = 3 := by
    let _ := Fintype.ofFinite (Subgroup (Cy 2))
    have h := Generate.cyclic_count (C := Cy 2) 2
    rw [show Nat.card (Cy 2) = 2 from Nat.card_zmod _, Nat.prime_two.primeFactors] at h
    norm_num at h
    exact_mod_cast h
  have c3 : Shared.tuples 2 (Cy 3) = 8 := by
    let _ := Fintype.ofFinite (Subgroup (Cy 3))
    have h := Generate.cyclic_count (C := Cy 3) 2
    rw [show Nat.card (Cy 3) = 3 from Nat.card_zmod _, Nat.prime_three.primeFactors] at h
    norm_num at h
    exact_mod_cast h
  have s3 : Shared.tuples 2 S = 18 := Generate.dials.2.2.2.2.1
  have a2 : Nat.card (MulAut (Cy 2)) = 1 := (card_aut_residues 2).trans (by decide)
  have a3 : Nat.card (MulAut (Cy 3)) = 2 := (card_aut_residues 3).trans (by decide)
  simp only [count.2, tuples, c2,c3,s3,a2,a3,card_aut_s3]
  decide

theorem certificate :
    (∀ (G Q : Type*) [Group G] [Group Q] [Group.FG G] [Finite Q],
      (∀ f : Epi G Q, Nonempty ((G ⧸ f.val.ker) ≃* Q)) ∧
      Surjective (project (G := G) (Q := Q)) ∧
      (∀ f g : Epi G Q, f.val.ker = g.val.ker ↔ ∃! a : MulAut Q, act a f = g) ∧
      Finite (Epi G Q) ∧ Nat.card (NormalChoices G Q) = Nat.card (Epi G Q) / Nat.card (MulAut Q)) ∧
    (∀ (Q : Type*) [Group Q] (n : ℕ), Nat.card (Epi (FreeGroup (Fin n)) Q) = Shared.tuples n Q) ∧
    (type_of% examples) :=
  ⟨fun _ _ _ _ _ _ => ⟨fun f => ⟨QuotientGroup.quotientKerEquivOfSurjective _ f.property⟩,
    onto,orbit,count⟩,fun _ _ => tuples,examples⟩

end Arche.Lessons.Astra.FreeRank1.Kernels
