import Arche.Lessons.Astra.TopCircle3.Half
import Arche.Lessons.CircleMaps.Denjoy
import Arche.Lessons.CircleMaps.Commuting

namespace Arche.Lessons.Astra.TopCircle3.Commute
open Arche.Lessons.CircleMaps Shared Semiconjugacy
noncomputable section

/-- Orientation preservation is expressed by admitting a strictly increasing degree-one lift. -/
def Z (F : Lift) : Subgroup (RZ ≃ₜ RZ) where
  carrier := {g | (∃ G : Lift, G.circle = g) ∧ ∀ z, F.circle (g z) = g (F.circle z)}
  one_mem' := ⟨⟨1, Homeomorph.ext (circle_ind fun _ => rfl)⟩,fun _ => rfl⟩
  mul_mem' := by
    rintro g k ⟨⟨G,rfl⟩,hg⟩ ⟨⟨K,rfl⟩,hk⟩
    refine ⟨⟨G*K,Homeomorph.ext (circle_ind fun _ => rfl)⟩,fun z => ?_⟩
    rw [Homeomorph.mul_apply,hg,hk,Homeomorph.mul_apply]
  inv_mem' := by
    rintro g ⟨⟨G,rfl⟩,hg⟩
    refine ⟨⟨G⁻¹,Homeomorph.ext (circle_ind fun _ => rfl)⟩,fun z => ?_⟩
    apply G.circle.injective
    rw [← hg,Homeomorph.inv_apply,Homeomorph.apply_symm_apply,Homeomorph.inv_apply,Homeomorph.apply_symm_apply]

def Regular (F : Lift) : Prop :=
  ∀ x y : RZ, ∃! g : Z F, g.val x = y

def RotationGroup (F : Lift) : Prop :=
  Nonempty (Z F ≃* Multiplicative RZ)

private lemma aperiodic (F : Lift) (no : ∀ n : ℕ, 0 < n → ∀ z, F.circle^[n] z ≠ z) :
    Irrational F.rho := by
  rintro ⟨q,hq⟩
  rw [Rat.cast_def] at hq
  obtain ⟨x,hx⟩ := (CircleDeg1Lift.translationNumber_eq_rat_iff
    (f := F.toCircleDeg1Lift) F.continuous q.den_pos).mp hq.symm
  rw [F.base_pow, Lift.pow_apply] at hx
  apply no q.den q.den_pos (x : RZ)
  rw [F.circle_iterate, hx]
  exact (coe_eq.mpr ⟨q.num,rfl⟩).symm

private lemma regular_of_turn (F P : Lift) (conj : Conjugates F P.circle)
    (turn : ∀ g : Z F, ∃ a : RZ, ∀ z, P.circle (g.val z) = P.circle z + a) :
    Regular F ∧ RotationGroup F := by
  let d (g : Z F) := P.circle (g.val 0) - P.circle 0
  have act (g : Z F) (z : RZ) : P.circle (g.val z) = P.circle z + d g := by
    obtain ⟨a,h⟩ := turn g
    unfold d
    rw [h,h]
    abel
  have inj : Function.Injective d := by
    intro g k h
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    apply P.circle.injective
    rw [act,act,h]
  have onto : Function.Surjective d := by
    apply circle_ind
    intro a
    let G := P⁻¹ * Lift.shift a * P
    have e (z : RZ) : P.circle (G.circle z) = P.circle z + (a : RZ) := by
      induction z using circle_ind with
      | h x => simp [G]
    have mem : G.circle ∈ Z F := by
      refine ⟨⟨G,rfl⟩,fun z => P.circle.injective ?_⟩
      rw [conj,e,e,conj]
      abel
    refine ⟨⟨G.circle,mem⟩,?_⟩
    change P.circle (G.circle 0) - P.circle 0 = _
    rw [e]; abel
  constructor
  · intro x y
    obtain ⟨g,hg⟩ := onto (P.circle y - P.circle x)
    refine ⟨g,P.circle.injective ?_,fun k hk => inj ?_⟩
    · rw [act,hg]; abel
    · rw [hg,← hk,act]; abel
  · refine ⟨{ toEquiv := (Equiv.ofBijective d ⟨inj,onto⟩).trans
                (Multiplicative.ofAdd : RZ ≃ Multiplicative RZ)
              map_mul' := ?_ }⟩
    intro g k
    change Multiplicative.ofAdd (d (g*k)) = Multiplicative.ofAdd (d g + d k)
    congr 1
    change P.circle (g.val (k.val 0)) - P.circle 0 = _
    rw [act,act]; abel

theorem positive (F : Lift) (smooth : ContDiff ℝ 2 F) (pos : ∀ x, 0 < deriv F x)
    (no : ∀ n : ℕ, 0 < n → ∀ z, F.circle^[n] z ≠ z) :
    Regular F ∧ RotationGroup F := by
  have irr := aperiodic F no
  have ex := ((Denjoy.denjoy F pos irr).2 smooth).1
  obtain ⟨h,c,H⟩ := (semiconjugacy F irr).1
  have strict := ((semiconjugacy F irr).2 h c H).2.2.1.mpr ex
  have conj := H.conjugates c strict
  apply regular_of_turn F _ conj
  rintro ⟨g,⟨G,rfl⟩,hg⟩
  exact ⟨G.rho, ((Commuting.commuting F G hg).2.2 irr h c H).2.2 _ conj⟩

theorem who_commutes :
    (∀ F : Lift, ContDiff ℝ 2 F → (∀ x, 0 < deriv F x) →
      (∀ n : ℕ, 0 < n → ∀ z, F.circle^[n] z ≠ z) → Regular F ∧ RotationGroup F) ∧
    (¬ Regular (Lift.shift (1/2))) ∧ (¬ RotationGroup (Lift.shift (1/2))) := by
  obtain ⟨G,K,hg,hk,fix,ne,diff⟩ := Half.half
  let g : Z (Lift.shift (1/2)) := ⟨G.circle,⟨G,rfl⟩,hg⟩
  let k : Z (Lift.shift (1/2)) := ⟨K.circle,⟨K,rfl⟩,hk⟩
  refine ⟨positive,fun reg => ne ?_,?_⟩
  · have eq : g = 1 := (reg 0 0).unique fix rfl
    exact congrArg Subtype.val eq
  · rintro ⟨e⟩
    have eq : g * k = k * g := e.injective (by rw [map_mul,map_mul,mul_comm])
    exact diff (congrArg Subtype.val eq)

end
end Arche.Lessons.Astra.TopCircle3.Commute
