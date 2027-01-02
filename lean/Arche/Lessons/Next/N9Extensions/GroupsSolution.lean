import Arche.Lessons.Next.N9Extensions.AmongGroups
import Arche.Lessons.Next.N9Extensions.AsMany

/-! `x.mod.glue.groups.solution`: the central extensions of a plane over three elements, and cyclic
quotients by a central subgroup. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.GroupsSolution

open Function Multiplicative Arche.Sections Arche.Lessons.LowDegree.BaerSum SharedGroups AmongGroups
open Arche.Lessons.Homological.BaerSum (Extension exists_classes)

universe u

/-- `Q = ℤ/3 ⊕ ℤ/3`. -/
abbrev W := ZMod 3 × ZMod 3

theorem split : ∀ x : W, x = x.1.val • (1, 0) + x.2.val • (0, 1) := by decide

/-! ### Step 1 -/

/-- A homomorphism `Q → ℤ/3` is given by two arbitrary values. -/
def homs : (W →ₗ[ℤ] ZMod 3) ≃ ZMod 3 × ZMod 3 where
  toFun v := (v (1, 0), v (0, 1))
  invFun c := (AddMonoidHom.mk' (fun x : W => c.1 * x.1 + c.2 * x.2) fun x y => by
    simp only [Prod.fst_add, Prod.snd_add]; ring).toIntLinearMap
  left_inv v := by
    refine LinearMap.ext fun x => ?_
    change v (1, 0) * x.1 + v (0, 1) * x.2 = v x
    conv_rhs => rw [split x]
    simp only [map_add, map_nsmul]
    simp only [nsmul_eq_mul, ZMod.natCast_val, ZMod.cast_id', id_eq]
    ring
  right_inv c := by
    change (c.1 * 1 + c.2 * 0, c.1 * 0 + c.2 * 1) = c
    simp

theorem card_homs : Nat.card (W →ₗ[ℤ] ZMod 3) = 9 := by
  rw [Nat.card_congr homs]
  simp

/-- `Ext(Q, A)` has as many elements as `Hom(Q, A)`, by `mod.glue.as-many`. -/
theorem card_ext : Nat.card (Ext W (ZMod 3)) = 9 := by
  let π := Finsupp.linearCombination ℤ (id : W → W)
  have sp : Surjective π := fun x => ⟨Finsupp.single x 1, by simp [π]⟩
  have ep : Exact (LinearMap.ker π).subtype π := LinearMap.exact_subtype_ker_map π
  have ik := (LinearMap.ker π).injective_subtype
  obtain ⟨c, -⟩ := exists_classes (A := ZMod 3) _ π ik ep sp
  rw [Nat.card_congr c, ← card_homs]
  exact ((AsMany.as_many.{0, 0, 0, 0, 0, 0, 0, 0}.1 _ π ik ep sp ⟨3, by decide, by
    change ∀ y : W, (3 : ℤ) • y = 0
    decide⟩).1 inferInstance).2.2

/-- The alternating map `(x, y) ↦ v (x₁ y₂ - x₂ y₁)`. -/
def alt (v : ZMod 3) : Alt W (ZMod 3) :=
  ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => v * (x.1 * y.2 - x.2 * y.1))
      fun y z => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    fun x y => AddMonoidHom.ext fun z => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Prod.fst_add, Prod.snd_add]
      ring,
    fun x => by change v * (x.1 * x.2 - x.2 * x.1) = 0; ring⟩

theorem alt_apply (v : ZMod 3) (x y : W) : (alt v).1 x y = v * (x.1 * y.2 - x.2 * y.1) := rfl

/-- An alternating map is determined by its value at the two generators, which is arbitrary. -/
def alts : Alt W (ZMod 3) ≃ ZMod 3 where
  toFun β := β.1 (1, 0) (0, 1)
  invFun := alt
  left_inv β := by
    refine Subtype.ext (AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => ?_)
    have d (a : W) : β.1 a a = 0 := β.2 a
    have h : β.1 (0, 1) (1, 0) = -β.1 (1, 0) (0, 1) := Alt.swap β _ _
    rw [alt_apply]
    conv_rhs => rw [split x, split y]
    simp only [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, d, h]
    simp only [nsmul_eq_mul, ZMod.natCast_val, ZMod.cast_id', id_eq]
    ring
  right_inv v := by
    change v * (1 * 1 - 0 * 0) = v
    ring

theorem card_alt : Nat.card (Alt W (ZMod 3)) = 3 := by
  rw [Nat.card_congr alts]
  simp

/-! ### Step 2 -/

/-- The bilinear map `f(x, y) = x₂ y₁`. -/
def errors : W →+ W →+ ZMod 3 :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x.2 * y.1)
      fun y z => by simp only [Prod.fst_add]; ring)
    fun x y => AddMonoidHom.ext fun z => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Prod.snd_add]
      ring

/-- The group of the pairs `(a, x)` for the table `f`. -/
abbrev Pairs := Twist (bilinear errors)

/-- The pair `(a, x)`. -/
def pt (a : ZMod 3) (x : W) : Pairs := ⟨a, up x⟩

theorem mul_pt (a b : ZMod 3) (x y : W) : pt a x * pt b y = pt (a + b + x.2 * y.1) (x + y) := rfl

/-! ### Step 3 -/

/-- If `Q` is cyclic, every alternating map on `Q` is `0`, so every class comes from an extension of
modules, whose middle group is commutative. -/
theorem commutative {Q : Type u} {A : Type u} [AddCommGroup Q] [AddCommGroup A] [IsAddCyclic Q]
    {G : Type*} [Group G] (T : GroupExtension (Multiplicative A) G (Up Q)) [Acts T] (g h : G) :
    g * h = h * g := by
  have zero (β : Alt Q A) : β = 0 :=
    Subtype.ext (AddMonoidHom.ext fun x => AddMonoidHom.ext fun y =>
      cyclic (AddMonoidHom.id Q) β x y)
  obtain ⟨⟨S⟩, hS⟩ : cls T ∈ (toH Q A).range := by
    rw [range_toH]
    exact zero _
  obtain ⟨e⟩ := equivalent (S := toGroup S) (S' := T) hS
  let f : Multiplicative S.E ≃* G := e.toMulEquiv
  exact f.symm.injective (by rw [map_mul, map_mul]; exact mul_comm _ _)

theorem center_cyclic (E : Type u) [Group E] (A : Subgroup E) [A.Normal]
    (hA : A ≤ Subgroup.center E) [IsCyclic (E ⧸ A)] (g h : E) : g * h = h * g := by
  let _ : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun a b => Subtype.ext ((Subgroup.mem_center_iff.mp (hA b.2) a)) }
  let _ : CommGroup (E ⧸ A) := IsCyclic.commGroup
  let T : GroupExtension (Multiplicative (Additive A)) E (Up (Additive (E ⧸ A))) :=
    { inl := A.subtype
      rightHom := QuotientGroup.mk' A
      inl_injective := A.subtype_injective
      range_inl_eq_ker_rightHom := A.range_subtype.trans (QuotientGroup.ker_mk' A).symm
      rightHom_surjective := QuotientGroup.mk'_surjective A }
  have : Acts T := ⟨fun e a => by
    change e * (a.toMul : E) * e⁻¹ = (a.toMul : E)
    rw [Subgroup.mem_center_iff.mp (hA a.toMul.2) e, mul_inv_cancel_right]⟩
  exact commutative T g h

/-- `x.mod.glue.groups.solution`.
(a) There are `27` classes of central extensions of `ℤ/3 ⊕ ℤ/3` by `ℤ/3`: `Ext` has as many elements
as `Hom`, which are `9`, and there are `3` alternating maps, one for each value at the two
generators. Exactly `9` classes belong to extensions with a commutative middle group.
(b) The table `f(x, y) = x₂ y₁` is a normalised cocycle. The pairs `(a, x)` with
`(a, x)(b, y) = (a + b + x₂ y₁, x + y)` form a group, which is a central extension with the class of
`f`, and for `x = (1, 0)` and `y = (0, 1)` the two products of `(0, x)` and `(0, y)` are
`(0, (1, 1))` and `(1, (1, 1))`.
(c) A group with a central subgroup `A` such that `E/A` is cyclic is commutative. -/
theorem groups_solution :
    -- (a)
    (Nat.card (H W (ZMod 3)) = 27 ∧
      Nat.card {c : H W (ZMod 3) // ∀ (G : Type) [Group G]
        (T : GroupExtension (Multiplicative (ZMod 3)) G (Up W)) [Acts T],
          cls T = c → ∀ g h : G, g * h = h * g} = 9 ∧
      Nat.card (Ext W (ZMod 3)) = Nat.card (W →ₗ[ℤ] ZMod 3) ∧ Nat.card (W →ₗ[ℤ] ZMod 3) = 9 ∧
      Bijective (fun β : Alt W (ZMod 3) => β.1 (1, 0) (0, 1)) ∧ Nat.card (Alt W (ZMod 3)) = 3) ∧
    -- (b)
    ((∀ x y : W, (bilinear errors).1 (up x) (up y) = x.2 * y.1) ∧
      (∀ z : Pairs, ∃ a x, z = pt a x) ∧
      (∀ (a b : ZMod 3) (x y : W), pt a x * pt b y = pt (a + b + x.2 * y.1) (x + y)) ∧
      (∃ (T : GroupExtension (Multiplicative (ZMod 3)) Pairs (Up W)) (_ : Acts T),
        (∀ a, inc T a = pt a 0) ∧ (∀ a x, T.rightHom (pt a x) = up x) ∧
          cls T = QuotientAddGroup.mk (bilinear errors)) ∧
      pt 0 (1, 0) * pt 0 (0, 1) = pt 0 (1, 1) ∧ pt 0 (0, 1) * pt 0 (1, 0) = pt 1 (1, 1) ∧
      pt 0 (1, 0) * pt 0 (0, 1) ≠ pt 0 (0, 1) * pt 0 (1, 0)) ∧
    -- (c)
    ∀ (E : Type u) [Group E] (A : Subgroup E) [A.Normal], A ≤ Subgroup.center E →
      IsCyclic (E ⧸ A) → ∀ g h : E, g * h = h * g := by
  have pick : ∀ c : H W (ZMod 3), c ∈ (toH W (ZMod 3)).range ↔ ∀ (G : Type) [Group G]
      (T : GroupExtension (Multiplicative (ZMod 3)) G (Up W)) [Acts T],
        cls T = c → ∀ g h : G, g * h = h * g := by
    intro c
    rw [range_toH, AddMonoidHom.mem_ker]
    constructor
    · rintro hc G _ T _ rfl
      exact (skew_eq_zero_iff T).mp hc
    · intro hc
      obtain ⟨G, _, T, _, rfl⟩ := realised c
      exact (skew_eq_zero_iff T).mpr (hc G T rfl)
  have p₁ : pt 0 (1, 0) * pt 0 (0, 1) = pt 0 (1, 1) :=
    (mul_pt 0 0 _ _).trans (congrArg₂ pt (by decide) (by decide))
  have p₂ : pt 0 (0, 1) * pt 0 (1, 0) = pt 1 (1, 1) :=
    (mul_pt 0 0 _ _).trans (congrArg₂ pt (by decide) (by decide))
  refine ⟨⟨?_, ?_, card_ext.trans card_homs.symm, card_homs, alts.bijective, card_alt⟩,
    ⟨fun _ _ => rfl, fun z => ⟨z.fst, z.snd, rfl⟩, mul_pt, ⟨Twist.ext' _, inferInstance,
      fun a => ?_, fun _ _ => rfl, ?_⟩, p₁, p₂, ?_⟩,
    fun E _ A _ hA _ => center_cyclic E A hA⟩
  · rw [((among_groups.{0, 0, 0} W (ZMod 3)).2.2 inferInstance inferInstance).2.2.2, card_ext,
      card_alt]
  · rw [← Nat.card_congr (Equiv.subtypeEquivRight pick), ← card_ext]
    exact (Nat.card_congr (AddMonoidHom.ofInjective (toH_injective (Q := W) (A := ZMod 3))).toEquiv).symm
  · rfl
  · rw [anySection (Twist.sect _) rfl]
    exact congrArg _ (Subtype.ext (funext fun x => funext fun y => Twist.factor_eq _ x y))
  · rw [p₁, p₂]
    exact fun h => absurd (congrArg Twist.fst h) (by decide)

end Arche.Lessons.Next.N9Extensions.GroupsSolution
