import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Orders in a quotient, and unions of classes

Certificates for three proofs of the cosets cluster: finiteness, generation and periodicity pass from
`N` and `G/N` to `G`; a normal subgroup of order coprime to its index consists of the solutions of
`xᵐ = e`; and a normal subgroup is a disjoint union of conjugacy classes.
-/

namespace Arche.Lessons.GroupProofs.Cosets.QuotientOrdersAndClasses

open Subgroup

variable {G : Type*} [Group G]

/-- Each left coset `aH` has as many elements as `H`. -/
noncomputable def cosetEquiv (H : Subgroup G) (q : G ⧸ H) : {g : G // (g : G ⧸ H) = q} ≃ H where
  toFun g := ⟨q.out⁻¹ * g.1, QuotientGroup.eq.mp (q.out_eq'.trans g.2.symm)⟩
  invFun h := ⟨q.out * h.1, by
    refine Eq.trans ?_ q.out_eq'
    exact (QuotientGroup.eq.mpr (by simp)).symm⟩
  left_inv g := by simp
  right_inv h := by simp

/-- Part 1, for any subgroup: `G` is the disjoint union of `[G : H]` cosets with `|H|` elements. -/
theorem finite_of_finite_index (H : Subgroup G) (hH : Finite H) (hQ : Finite (G ⧸ H)) :
    Finite G ∧ Nat.card G = Nat.card H * Nat.card (G ⧸ H) := by
  have cosets : ∀ q : G ⧸ H, Finite {g : G // (g : G ⧸ H) = q} := fun q =>
    Finite.of_equiv _ (cosetEquiv H q).symm
  let split : (Σ q : G ⧸ H, {g : G // (g : G ⧸ H) = q}) ≃ G := Equiv.sigmaFiberEquiv _
  have := Fintype.ofFinite (G ⧸ H)
  refine ⟨Finite.of_equiv _ split, ?_⟩
  rw [← Nat.card_congr split, Nat.card_sigma,
    Finset.sum_congr rfl fun q _ => Nat.card_congr (cosetEquiv H q), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card (α := G ⧸ H)]

/-- Part 2: a word in the `gⱼN` equal to `gN` lifts to a word `w` with `w⁻¹g ∈ N`. -/
theorem generate_from_quotient (N : Subgroup G) [N.Normal] (S T : Set G) (hS : closure S = N)
    (hT : closure ((fun g : G => (g : G ⧸ N)) '' T) = ⊤) : closure (S ∪ T) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have word : (g : G ⧸ N) ∈ (closure T).map (QuotientGroup.mk' N) := by
    rw [MonoidHom.map_closure]
    exact (eq_top_iff.mp hT) (mem_top _)
  obtain ⟨w, hw, e⟩ := word
  have inN : w⁻¹ * g ∈ N := QuotientGroup.eq.mp e
  have h1 : w ∈ closure (S ∪ T) := closure_mono Set.subset_union_right hw
  have h2 : w⁻¹ * g ∈ closure (S ∪ T) := closure_mono Set.subset_union_left (hS.ge inN)
  simpa only [mul_inv_cancel_left] using mul_mem h1 h2

/-- `grp.cosets.lifting-from-quotient.proof-a-power-lands-in-n`.
The cosets are counted; a word in the quotient is lifted and corrected by an element of `N`; and a
power of `g` that lies in `N` has a power equal to `1`. -/
theorem lifting_from_quotient :
    (∀ H : Subgroup G, Finite H → Finite (G ⧸ H) →
      Finite G ∧ Nat.card G = Nat.card H * H.index) ∧
    (∀ (N : Subgroup G) [N.Normal],
      (Finite N → Finite (G ⧸ N) → Finite G ∧ Nat.card G = Nat.card N * Nat.card (G ⧸ N)) ∧
      (∀ (k l : ℕ) (n : Fin k → G) (g : Fin l → G), closure (Set.range n) = N →
        closure (Set.range fun j => (g j : G ⧸ N)) = ⊤ →
          closure (Set.range n ∪ Set.range g) = ⊤) ∧
      (Group.FG N → Group.FG (G ⧸ N) → Group.FG G) ∧
      ((∀ n : N, IsOfFinOrder n) → (∀ q : G ⧸ N, IsOfFinOrder q) → ∀ g : G, IsOfFinOrder g) ∧
      (∀ g : G, IsOfFinOrder (g : G ⧸ N) → IsOfFinOrder g →
        g ^ orderOf (g : G ⧸ N) ∈ N ∧
        orderOf g = orderOf (g : G ⧸ N) * orderOf (g ^ orderOf (g : G ⧸ N)))) := by
  refine ⟨fun H => finite_of_finite_index H, fun N _ => ⟨finite_of_finite_index N, ?_, ?_, ?_, ?_⟩⟩
  · intro k l n g hn hg
    refine generate_from_quotient N _ _ hn ?_
    rwa [← Set.range_comp]
  · intro hN hQ
    obtain ⟨S, hS, finS⟩ := (Subgroup.fg_iff N).mp ((Group.fg_iff_subgroup_fg N).mp hN)
    obtain ⟨T, hT, fin⟩ := Group.fg_iff.mp hQ
    have image : (fun g : G => (g : G ⧸ N)) '' (Quotient.out '' T) = T := by
      rw [Set.image_image]
      simp
    exact Group.fg_iff.mpr ⟨S ∪ Quotient.out '' T,
      generate_from_quotient N _ _ hS (by rw [image, hT]), finS.union (fin.image _)⟩
  all_goals
    have power : ∀ g : G, g ^ orderOf (g : G ⧸ N) ∈ N := fun g => by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, pow_orderOf_eq_one]
  · intro hN hQ g
    obtain ⟨m, hm, e⟩ := (hN ⟨_, power g⟩).exists_pow_eq_one
    refine isOfFinOrder_iff_pow_eq_one.mpr
      ⟨orderOf (g : G ⧸ N) * m, Nat.mul_pos (hQ g).orderOf_pos hm, ?_⟩
    rw [pow_mul]
    exact congrArg Subtype.val e
  · intro g hq hg
    refine ⟨power g, ?_⟩
    have dvd : orderOf (g : G ⧸ N) ∣ orderOf g := orderOf_map_dvd (QuotientGroup.mk' N) g
    rw [orderOf_pow' g hq.orderOf_pos.ne', Nat.gcd_eq_right dvd, Nat.mul_div_cancel' dvd]

/-- `grp.cosets.normal-coprime-index-unique.proof-measure-order-in-the-quotient`.
Lagrange in `N` gives one inclusion. If `xᵐ = 1`, the order of `xN` divides `m` and `[G : N]`, so it
is one. A subgroup of order `m` then lies in `N` and has as many elements. -/
theorem normal_coprime_index_unique [Finite G] (N : Subgroup G) [N.Normal] (m : ℕ)
    (hm : m = Nat.card N) (coprime : m.Coprime N.index) :
    (N : Set G) = {x | x ^ m = 1} ∧ ∀ H : Subgroup G, Nat.card H = m → H = N := by
  have lagrange : ∀ H : Subgroup G, Nat.card H = m → ∀ x ∈ H, x ^ m = 1 := by
    rintro H rfl x hx
    exact orderOf_dvd_iff_pow_eq_one.mp (H.orderOf_dvd_natCard hx)
  have converse : ∀ x : G, x ^ m = 1 → x ∈ N := by
    intro x hx
    have d1 : orderOf (x : G ⧸ N) ∣ m := by
      rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, hx, QuotientGroup.mk_one]
    have d2 : orderOf (x : G ⧸ N) ∣ N.index := orderOf_dvd_natCard _
    have one : orderOf (x : G ⧸ N) = 1 := Nat.eq_one_of_dvd_coprimes coprime d1 d2
    exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp one)
  refine ⟨Set.ext fun x => ⟨lagrange N hm.symm x, converse x⟩, fun H hH => ?_⟩
  exact eq_of_le_of_card_ge (fun x hx => converse x (lagrange H hH x hx)) (by rw [hH, hm])

/-- The conjugacy class of `x` in `G`. -/
def cls (x : G) : Set G := {y | ∃ g : G, y = g * x * g⁻¹}

/-- The classes in `G` of the elements of `N`. -/
def classesOf (N : Set G) : Set (Set G) := {C | ∃ x ∈ N, C = cls x}

theorem mem_cls_self (x : G) : x ∈ cls x := ⟨1, by simp⟩

theorem cls_one : cls (1 : G) = {1} := by
  ext y
  simp [cls]

/-- Conjugacy is an equivalence relation: a class is the class of each of its elements. -/
theorem cls_eq_of_mem {x y : G} (h : y ∈ cls x) : cls y = cls x := by
  obtain ⟨g, rfl⟩ := h
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a * g, by group⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a * g⁻¹, by group⟩

omit [Group G] in
theorem card_eq_finsum_one (s : Set G) (hs : s.Finite) : Nat.card s = ∑ᶠ x ∈ s, 1 := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, smul_eq_mul, mul_one]
  exact Set.ncard_eq_toFinset_card s hs

/-- `grp.cosets.normal-union-of-classes.proof-unwind-the-definition`.
A normal subgroup contains the class of each of its elements, distinct classes are disjoint, and the
sizes of finitely many finite disjoint sets add up. The converse and an example of a union of classes
that is no subgroup are included. -/
theorem normal_union_of_classes :
    (∀ N : Subgroup G, N.Normal →
      (⋃₀ classesOf (N : Set G) = N ∧ (classesOf (N : Set G)).PairwiseDisjoint id ∧
        cls (1 : G) = {1} ∧ ({1} : Set G) ∈ classesOf (N : Set G)) ∧
      (Finite N → (classesOf (N : Set G)).Finite ∧ (∀ C ∈ classesOf (N : Set G), C.Finite) ∧
        Nat.card N = ∑ᶠ C ∈ classesOf (N : Set G), Nat.card C ∧
        Nat.card N = 1 + ∑ᶠ C ∈ classesOf (N : Set G) \ {{1}}, Nat.card C) ∧
      (Finite G → Finite N ∧ Nat.card N ∣ Nat.card G)) ∧
    (∀ (H : Subgroup G) (A : Set G), (H : Set G) = ⋃ x ∈ A, cls x → H.Normal) ∧
    (∃ U : Set (Multiplicative (ZMod 4)), (∃ A : Set (Multiplicative (ZMod 4)), U = ⋃ x ∈ A, cls x) ∧
      1 ∈ U ∧ Nat.card U ∣ Nat.card (Multiplicative (ZMod 4)) ∧
      ¬ ∃ H : Subgroup (Multiplicative (ZMod 4)), (H : Set (Multiplicative (ZMod 4))) = U) := by
  refine ⟨fun N normal => ?_, ?_, ?_⟩
  · have sub : ∀ C ∈ classesOf (N : Set G), C ⊆ N := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨g, rfl⟩
      exact normal.conj_mem x hx g
    have union : ⋃₀ classesOf (N : Set G) = N := by
      apply Set.Subset.antisymm (Set.sUnion_subset sub)
      exact fun x hx => ⟨cls x, ⟨x, hx, rfl⟩, mem_cls_self x⟩
    have disjoint : (classesOf (N : Set G)).PairwiseDisjoint id := by
      rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ ne
      refine Set.disjoint_left.mpr fun z hx hy => ne ?_
      rw [← cls_eq_of_mem hx, ← cls_eq_of_mem hy]
    have one : ({1} : Set G) ∈ classesOf (N : Set G) := ⟨1, N.one_mem, cls_one.symm⟩
    refine ⟨⟨union, disjoint, cls_one, one⟩, fun fin => ?_, fun fin => ⟨inferInstance, N.card_subgroup_dvd_card⟩⟩
    have finN : (N : Set G).Finite := Set.toFinite _
    have finC : ∀ C ∈ classesOf (N : Set G), C.Finite := fun C hC => finN.subset (sub C hC)
    have finK : (classesOf (N : Set G)).Finite := finN.finite_subsets.subset sub
    have sum : Nat.card N = ∑ᶠ C ∈ classesOf (N : Set G), Nat.card C := by
      calc Nat.card N = ∑ᶠ x ∈ (N : Set G), 1 := by
            exact card_eq_finsum_one _ finN
        _ = ∑ᶠ C ∈ classesOf (N : Set G), ∑ᶠ x ∈ C, 1 := by
            conv_lhs => rw [← union]
            exact finsum_mem_sUnion disjoint finK finC
        _ = ∑ᶠ C ∈ classesOf (N : Set G), Nat.card C := by
            refine finsum_mem_congr rfl fun C hC => ?_
            exact (card_eq_finsum_one C (finC C hC)).symm
    refine ⟨finK, finC, sum, ?_⟩
    have e : classesOf (N : Set G) = insert {1} (classesOf (N : Set G) \ {{1}}) := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem one]
    rw [sum]
    conv_lhs => rw [e]
    rw [finsum_mem_insert _ (by simp) (finK.subset Set.sdiff_subset)]
    simp
  · intro H A h
    refine ⟨fun x hx g => ?_⟩
    rw [← SetLike.mem_coe, h] at hx ⊢
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
    refine Set.mem_iUnion₂.mpr ⟨a, ha, ?_⟩
    rw [← cls_eq_of_mem hxa]
    exact ⟨g, rfl⟩
  · let a : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
    refine ⟨{1, a}, ⟨{1, a}, ?_⟩, by simp, ?_, ?_⟩
    · have single : ∀ x : Multiplicative (ZMod 4), cls x = {x} := by
        intro x
        ext y
        simp [cls]
      simp [single, Set.pair_comm]
    · have h1 : Nat.card ({1, a} : Set (Multiplicative (ZMod 4))) = 2 :=
        Set.ncard_pair (by decide)
      have h2 : Nat.card (Multiplicative (ZMod 4)) = 4 := by
        rw [Nat.card_eq_fintype_card]; rfl
      rw [h1, h2]; decide
    · rintro ⟨H, h⟩
      have ha : a ∈ H := by
        rw [← SetLike.mem_coe, h]; simp
      have h2 := H.mul_mem ha ha
      rw [← SetLike.mem_coe, h] at h2
      exact (by decide : ¬ (a * a = 1 ∨ a * a = a)) h2

end Arche.Lessons.GroupProofs.Cosets.QuotientOrdersAndClasses
