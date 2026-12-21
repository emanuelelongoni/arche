import Mathlib

namespace Arche.Lessons.Cosets.CosetMapFibres
open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G]

-- W11
theorem cosetFibre (H : Subgroup G) (a : G) :
    {g : G | (g : G ⧸ H) = (a : G ⧸ H)} = a • (H : Set G) := by
  ext g
  change (g : G ⧸ H) = (a : G ⧸ H) ↔ _
  rw [eq_comm, QuotientGroup.eq, mem_leftCoset_iff, SetLike.mem_coe]

-- W12
variable {H K : Subgroup G} (le : K ≤ H)
def coarse : G ⧸ K → G ⧸ H :=
  Quotient.map' id fun _ _ h => QuotientGroup.leftRel_apply.mpr (le (QuotientGroup.leftRel_apply.mp h))

theorem coarseOnto : Function.Surjective (coarse le) := by
  intro c
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  exact ⟨QuotientGroup.mk g, rfl⟩

theorem coarseFibre (g x : G) :
    coarse le (QuotientGroup.mk x) = QuotientGroup.mk g ↔ x • (K : Set G) ⊆ g • (H : Set G) := by
  change (x : G ⧸ H) = (g : G ⧸ H) ↔ _
  rw [eq_comm, QuotientGroup.eq]
  constructor
  · intro hx y hy
    apply (mem_leftCoset_iff _).mpr
    simpa [mul_assoc] using H.mul_mem hx (le ((mem_leftCoset_iff _).mp hy))
  · intro h
    exact (mem_leftCoset_iff _).mp (h ((mem_leftCoset_iff _).mpr (by simp)))

def translate (g : G) : H ⧸ K.subgroupOf H → G ⧸ K :=
  Quotient.map' (fun h : H => g * h.val) (by
    intro x y he
    have rel := QuotientGroup.leftRel_apply.mp he
    have mem : x.val⁻¹ * y.val ∈ K := rel
    apply QuotientGroup.leftRel_apply.mpr
    simpa [mul_inv_rev, mul_assoc] using mem)

def fibreMap (g : G) (c : H ⧸ K.subgroupOf H) :
    {b : G ⧸ K // coarse le b = QuotientGroup.mk g} :=
  ⟨translate (K := K) g c, by
    refine Quotient.inductionOn' c ?_
    intro h
    change ((g * h.val : G) : G ⧸ H) = (g : G ⧸ H)
    exact Eq.symm (QuotientGroup.eq.mpr (by simp))⟩

noncomputable def fibreEquiv (g : G) :
    (H ⧸ K.subgroupOf H) ≃ {b : G ⧸ K // coarse le b = QuotientGroup.mk g} := by
  refine Equiv.ofBijective (fibreMap le g) ⟨?_, ?_⟩
  · intro c d
    refine Quotient.inductionOn₂' c d ?_
    intro x y he
    have eq : ((g * x.val : G) : G ⧸ K) = ((g * y.val : G) : G ⧸ K) := congrArg Subtype.val he
    apply QuotientGroup.eq.mpr
    change x.val⁻¹ * y.val ∈ K
    simpa [mul_inv_rev, mul_assoc] using QuotientGroup.eq.mp eq
  · rintro ⟨b, hb⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective b
    have mem : g⁻¹ * x ∈ H := QuotientGroup.eq.mp hb.symm
    refine ⟨QuotientGroup.mk (⟨g⁻¹ * x, mem⟩ : H), Subtype.ext ?_⟩
    change ((g * (g⁻¹ * x) : G) : G ⧸ K) = (x : G ⧸ K)
    rw [mul_inv_cancel_left]

theorem reverseTranslation (g x : G) (hx : coarse le (QuotientGroup.mk x) = QuotientGroup.mk g) :
    (fibreEquiv le g).symm ⟨QuotientGroup.mk x, hx⟩ =
      QuotientGroup.mk (⟨g⁻¹ * x, QuotientGroup.eq.mp hx.symm⟩ : H) := by
  apply (fibreEquiv le g).symm_apply_eq.mpr
  apply Subtype.ext
  change (x : G ⧸ K) = ((g * (g⁻¹ * x) : G) : G ⧸ K)
  rw [mul_inv_cancel_left]

-- Assemble the fibre bijections before taking cardinals.
noncomputable def coordinates {X Y D : Type*} (f : X → Y) (b : ∀ y, {x // f x = y} ≃ D) :
    X ≃ Y × D where
  toFun x := (f x, b (f x) ⟨x, rfl⟩)
  invFun p := ((b p.1).symm p.2).val
  left_inv x := by simp
  right_inv := by
    rintro ⟨y,d⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := (b y).surjective d
    dsimp only
    rw [Equiv.symm_apply_apply]
    subst y
    rfl

noncomputable def towerCoordinates : (G ⧸ K) ≃ (G ⧸ H) × (H ⧸ K.subgroupOf H) :=
  coordinates (coarse le) fun c => by
    have hc : QuotientGroup.mk c.out = c := Quotient.out_eq' c
    exact (Equiv.subtypeEquivRight (fun b => by rw [hc] : ∀ b, coarse le b = c ↔
      coarse le b = QuotientGroup.mk c.out)).trans (fibreEquiv le c.out).symm

include le in
theorem tower : Cardinal.mk (G ⧸ K) = Cardinal.mk (G ⧸ H) * Cardinal.mk (H ⧸ K.subgroupOf H) := by
  simpa only [Cardinal.mk_prod, Cardinal.lift_id] using Cardinal.mk_congr (towerCoordinates le)

-- The consequences follow the induction and singleton arguments of Index.
theorem towerFiniteIffBothFactorsFinite (H K : Subgroup G) (contained : K ≤ H) :
    Finite (G ⧸ K) ↔ Finite (G ⧸ H) ∧ Finite (H ⧸ K.subgroupOf H) := by
  let e := (towerCoordinates contained).symm
  constructor
  · intro h
    let : Finite (G ⧸ K) := h
    have : Finite ((G ⧸ H) × (H ⧸ K.subgroupOf H)) := Finite.of_injective e e.injective
    refine ⟨Finite.of_injective (fun c : G ⧸ H => (c, (QuotientGroup.mk (1 : H) : H ⧸ K.subgroupOf H))) ?_,
      Finite.of_injective (fun d : H ⧸ K.subgroupOf H => ((QuotientGroup.mk (1 : G) : G ⧸ H), d)) ?_⟩
    · exact fun _ _ he => congrArg Prod.fst he
    · exact fun _ _ he => congrArg Prod.snd he
  · rintro ⟨fH, fK⟩
    let : Finite (G ⧸ H) := fH
    let : Finite (H ⧸ K.subgroupOf H) := fK
    exact Finite.of_injective e.symm e.symm.injective

theorem cardinalGroupOrderFromTower (H : Subgroup G) :
    Cardinal.mk G = Cardinal.mk (G ⧸ H) * Cardinal.mk H := by
  have tower := tower (H := H) (K := ⊥) bot_le
  have eq : (⊥ : Subgroup G).subgroupOf H = ⊥ := by
    ext x
    change x.val ∈ (⊥ : Subgroup G) ↔ x ∈ (⊥ : Subgroup H)
    rw [Subgroup.mem_bot, Subgroup.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [eq, Cardinal.mk_congr QuotientGroup.quotientBot.toEquiv,
    Cardinal.mk_congr QuotientGroup.quotientBot.toEquiv] at tower
  exact tower

private def relativeIndexInsideLargerSubgroup (A B C : Subgroup G) (hBC : B ≤ C) :
    (B.subgroupOf C ⧸ (A.subgroupOf C).subgroupOf (B.subgroupOf C)) ≃ (B ⧸ A.subgroupOf B) where
  toFun := Quotient.map' (Subgroup.subgroupOfEquivOfLe hBC) (by
    intro x y he
    have mem := QuotientGroup.leftRel_apply.mp he
    exact QuotientGroup.leftRel_apply.mpr mem)
  invFun := Quotient.map' (Subgroup.subgroupOfEquivOfLe hBC).symm (by
    intro x y he
    have mem := QuotientGroup.leftRel_apply.mp he
    exact QuotientGroup.leftRel_apply.mpr mem)
  left_inv := fun coset => Quotient.inductionOn' coset fun x => by
    change QuotientGroup.mk ((Subgroup.subgroupOfEquivOfLe hBC).symm
      (Subgroup.subgroupOfEquivOfLe hBC x)) = QuotientGroup.mk x
    rw [MulEquiv.symm_apply_apply]
  right_inv := fun coset => Quotient.inductionOn' coset fun x => by
    change QuotientGroup.mk (Subgroup.subgroupOfEquivOfLe hBC
      ((Subgroup.subgroupOfEquivOfLe hBC).symm x)) = QuotientGroup.mk x
    rw [MulEquiv.apply_symm_apply]

private theorem relativeTower (A B C : Subgroup G) (hAB : A ≤ B) (hBC : B ≤ C) :
    Cardinal.mk (C ⧸ A.subgroupOf C) =
      Cardinal.mk (C ⧸ B.subgroupOf C) * Cardinal.mk (B ⧸ A.subgroupOf B) := by
  rw [tower (Subgroup.subgroupOf_mono C hAB)]
  rw [Cardinal.mk_congr (relativeIndexInsideLargerSubgroup A B C hBC)]

theorem cardinalChainIndexByInduction (chain : ℕ → Subgroup G) (descending : Antitone chain) (n : ℕ) :
    Cardinal.mk (chain 0 ⧸ (chain n).subgroupOf (chain 0)) =
      ∏ i ∈ Finset.range n, Cardinal.mk (chain i ⧸ (chain (i + 1)).subgroupOf (chain i)) := by
  induction n with
  | zero =>
    rw [Subgroup.subgroupOf_self, Finset.range_zero, Finset.prod_empty]
    let : Subsingleton (chain 0 ⧸ (⊤ : Subgroup (chain 0))) :=
      ⟨fun x y => Quotient.inductionOn₂' x y (fun _ _ => QuotientGroup.eq.mpr (mem_top _))⟩
    exact Cardinal.mk_eq_one _
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    exact relativeTower _ _ _ (descending (Nat.le_succ n)) (descending (Nat.zero_le n))

end Arche.Lessons.Cosets.CosetMapFibres
