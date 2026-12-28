import Arche.Lessons.Products.ChineseRemainder

namespace Arche.Lessons.Astra.ProductsCrt1.Split

open Subgroup Arche.Lessons.Products.ChineseRemainder

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The components live inside the cyclic subgroup, so their product requires
no commutativity assumption on the ambient group. -/
theorem splitting (a : G) (d : ι → ℕ) (positive : ∀ i, 0 < d i)
    (cop : Pairwise (fun i j => (d i).Coprime (d j))) (ord : orderOf a = ∏ i, d i) :
    letI : CommGroup (zpowers a) := IsCyclic.commGroup
    let b := cyclicSplitComponent a d
    let Q := ∀ i, ↥(zpowers (b i))
    (∀ i, (b i : G) = a ^ (orderOf a / d i) ∧ orderOf (b i : G) = d i) ∧
    Nat.card Q = orderOf a ∧
    (∀ x : zpowers a, ∃ y : Q, x = ∏ i, (y i : zpowers a)) ∧
    (∃ (k : ι → ℤ) (μ : Q ≃* zpowers a),
      (∑ i, k i * ((orderOf a / d i : ℕ) : ℤ)) = 1 ∧
      (∀ y, μ y = ∏ i, (y i : zpowers a)) ∧
      (∀ j : ℤ, ∀ i, (μ.symm (generatorInCyclicSubgroup a ^ j) i : zpowers a) =
        b i ^ (j * k i)) ∧
      (∀ x, μ.symm x = 1 → x = 1)) ∧
    Nonempty (Multiplicative (ZMod (orderOf a)) ≃* ∀ i, Multiplicative (ZMod (d i))) := by
  let : CommGroup (zpowers a) := IsCyclic.commGroup
  intro b Q
  have quotient (i : ι) : orderOf a / d i = productOtherOrders d i := by
    rw [ord, ← productOtherOrdersMul d i, Nat.mul_div_cancel _ (positive i)]
  have orders (i : ι) : orderOf (b i) = d i := cyclicSplitComponentOrder a d positive ord i
  have sizes (i : ι) : Nat.card (zpowers (b i)) = d i := (Nat.card_zpowers _).trans (orders i)
  obtain ⟨k, φ, bezout, image, inverse⟩ := cyclicSplittingByBezoutMap a d positive cop ord
  refine ⟨?_, ?_, ?_, ⟨k, φ.symm, ?_, inverse, ?_, ?_⟩, ?_⟩
  · intro i
    rw [quotient]
    exact ⟨rfl, (orderOf_injective (zpowers a).subtype Subtype.val_injective (b i)).trans (orders i)⟩
  · unfold Q
    rw [Nat.card_pi, ord]
    exact Finset.prod_congr rfl fun i _ => sizes i
  · intro x
    exact ⟨φ x, (φ.symm_apply_apply x).symm.trans (inverse (φ x))⟩
  · simpa only [quotient] using bezout
  · intro j i
    apply Subtype.ext
    refine (image j i).trans ?_
    change a ^ _ = (a ^ productOtherOrders d i) ^ (j * k i)
    rw [← zpow_natCast, ← zpow_mul, mul_comm j, mul_assoc]
  · intro x hx
    exact φ.injective (hx.trans (map_one φ).symm)
  · let source : Multiplicative (ZMod (orderOf a)) ≃* zpowers a :=
      mulEquivOfCyclicCardEq ((Nat.card_zmod _).trans (Nat.card_zpowers a).symm)
    let factors (i : ι) : zpowers (b i) ≃* Multiplicative (ZMod (d i)) :=
      mulEquivOfCyclicCardEq ((sizes i).trans (Nat.card_zmod _).symm)
    exact ⟨(source.trans φ).trans (MulEquiv.piCongrRight factors)⟩

end Arche.Lessons.Astra.ProductsCrt1.Split
