import Arche.Drills.Items.Brackets

set_option autoImplicit false

namespace Arche.Developments.TwelvePlaces.Claim1

/-!
Certificate for the claim `m1` of `dev.cat.product-examples.slice.twelve-places`, stated in "Where there is
at most one arrow" and in "Sets again". `ThinOb` makes a category from an order, with one arrow `a → b` if
`a ≤ b`, and none otherwise. `IsProductOf m a b` says that `m` with suitable arrows to `a` and `b` is a
product in the sense of the text, and `IsSumOf` the same with all arrows turned round.
-/

open CategoryTheory
open Arche.Lessons.Category.Universal (Coproduct)
open Arche.Lessons.Category.ProductExamples (ThinOb IsMeet IsJoin product_iff coproduct_iff)
open Arche.Drills.Items.Brackets (IsProductOf NumbersDivide)

universe u v

/-- `n`, with suitable arrows from `a` and from `b`, is a sum of `a` and `b`. -/
def IsSumOf {C : Type u} [Category.{v} C] (n a b : C) : Prop :=
  ∃ (i : a ⟶ n) (j : b ⟶ n), Coproduct i j

/-- The subsets of `M`, with one arrow `A → B` if `A ⊆ B`, and none otherwise. -/
abbrev SubsetsOf (M : Type u) : Type u :=
  ThinOb (P := Set M) (r := fun A B => A ⊆ B) (fun _ => subset_rfl) fun _ _ _ => subset_trans

/-- The subgroups of `G`, with one arrow `H → K` if `H` lies in `K`, and none otherwise. -/
abbrev SubgroupsOf (G : Type u) [Group G] : Type u :=
  ThinOb (P := Subgroup G) (r := fun H K => H ≤ K) (fun _ => le_rfl) fun _ _ _ => le_trans

/-- The real numbers, with one arrow `x → y` if `x ≤ y`, and none otherwise. -/
abbrev Reals : Type :=
  ThinOb (P := ℝ) (r := fun x y => x ≤ y) (fun _ => le_rfl) fun _ _ _ => le_trans

section Thin

variable {P : Type u} {r : P → P → Prop} {hr : ∀ a, r a a} {ht : ∀ a b c, r a b → r b c → r a c}

/-- In an order the only product is the greatest lower bound. -/
theorem product_eq (anti : ∀ a b, r a b → r b a → a = b) {a b g : P} (h : IsMeet r a b g)
    (m : ThinOb hr ht) : IsProductOf (C := ThinOb hr ht) m a b ↔ m = g := by
  refine (product_iff hr ht a b m).trans ⟨fun k => ?_, ?_⟩
  · exact anti _ _ (h.2 m k.1.1 k.1.2) (k.2 g h.1.1 h.1.2)
  · rintro rfl
    exact h

/-- In an order the only sum is the least upper bound. -/
theorem sum_eq (anti : ∀ a b, r a b → r b a → a = b) {a b l : P} (h : IsJoin r a b l)
    (n : ThinOb hr ht) : IsSumOf (C := ThinOb hr ht) n a b ↔ n = l := by
  refine (coproduct_iff hr ht a b n).trans ⟨fun k => ?_, ?_⟩
  · exact anti _ _ (k.2 l h.1.1 h.1.2) (h.2 n k.1.1 k.1.2)
  · rintro rfl
    exact h

end Thin

/-- Claim `m1`. Each line names the only product, or the only sum. For subgroups the product is the
intersection, and it is the largest subgroup that lies in both. -/
theorem certificate :
    (∀ (M : Type u) (A B X : Set M),
      (IsProductOf (C := SubsetsOf M) X A B ↔ X = A ∩ B) ∧ (IsSumOf (C := SubsetsOf M) X A B ↔ X = A ∪ B)) ∧
    (∀ (G : Type u) [Group G] (H K L : Subgroup G),
      (IsProductOf (C := SubgroupsOf G) L H K ↔ (L : Set G) = (H : Set G) ∩ K) ∧
      (IsProductOf (C := SubgroupsOf G) L H K ↔ (L ≤ H ∧ L ≤ K) ∧ ∀ U : Subgroup G, U ≤ H → U ≤ K → U ≤ L)) ∧
    (∀ a b n : ℕ, (IsProductOf (C := NumbersDivide) n a b ↔ n = Nat.gcd a b) ∧
      (IsSumOf (C := NumbersDivide) n a b ↔ n = Nat.lcm a b)) ∧
    (∀ n : ℕ, IsProductOf (C := NumbersDivide) n (12 : ℕ) (18 : ℕ) ↔ n = 6) ∧
    ∀ x y z : ℝ, (IsProductOf (C := Reals) z x y ↔ z = min x y) ∧ (IsSumOf (C := Reals) z x y ↔ z = max x y) := by
  have divide (a b n : ℕ) : IsProductOf (C := NumbersDivide) n a b ↔ n = Nat.gcd a b :=
    product_eq (r := fun a b : ℕ => a ∣ b) (fun _ _ => Nat.dvd_antisymm)
      ⟨⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩, fun _ => Nat.dvd_gcd⟩ n
  refine ⟨fun M A B X => ⟨?_, ?_⟩, fun G _ H K L => ⟨?_, product_iff _ _ _ _ _⟩,
    fun a b n => ⟨divide a b n, ?_⟩, fun n => divide 12 18 n, fun x y z => ⟨?_, ?_⟩⟩
  · exact product_eq (r := fun A B : Set M => A ⊆ B) (fun _ _ => Set.Subset.antisymm)
      ⟨⟨Set.inter_subset_left, Set.inter_subset_right⟩, fun _ => Set.subset_inter⟩ X
  · exact sum_eq (r := fun A B : Set M => A ⊆ B) (fun _ _ => Set.Subset.antisymm)
      ⟨⟨Set.subset_union_left, Set.subset_union_right⟩, fun _ => Set.union_subset⟩ X
  · refine (product_eq (r := fun H K : Subgroup G => H ≤ K) (fun _ _ => le_antisymm)
      (g := H ⊓ K) ⟨⟨inf_le_left, inf_le_right⟩, fun _ => le_inf⟩ L).trans ?_
    change (show Subgroup G from L) = H ⊓ K ↔ _
    rw [← Subgroup.coe_inf]
    exact SetLike.coe_injective.eq_iff.symm
  · exact sum_eq (r := fun a b : ℕ => a ∣ b) (fun _ _ => Nat.dvd_antisymm)
      ⟨⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩, fun _ => Nat.lcm_dvd⟩ n
  · exact product_eq (r := fun x y : ℝ => x ≤ y) (fun _ _ => le_antisymm)
      ⟨⟨min_le_left _ _, min_le_right _ _⟩, fun _ => le_min⟩ z
  · exact sum_eq (r := fun x y : ℝ => x ≤ y) (fun _ _ => le_antisymm)
      ⟨⟨le_max_left _ _, le_max_right _ _⟩, fun _ => max_le⟩ z

end Arche.Developments.TwelvePlaces.Claim1
