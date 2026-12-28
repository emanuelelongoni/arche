import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.DeriveFintype

/-!
Worked solutions of the exercises `x.grp.pgroups.subgroups-of-every-order.01` to `.08`.
-/

namespace Arche.Lessons.Sol.L6.B04

open Subgroup

set_option maxRecDepth 20000

/-! ### Helpers -/

/-- A finite subset closed under multiplication and containing `1`, as a subgroup. -/
def ofFinset {G : Type*} [Group G] [Finite G] (s : Finset G) (h1 : (1 : G) ∈ s)
    (hm : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) : Subgroup G :=
  subgroupOfIdempotent (s : Set G) ⟨1, h1⟩ (by
    apply Set.Subset.antisymm
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hm a ha b hb
    · intro a ha
      exact ⟨a, ha, 1, h1, mul_one a⟩)

lemma coe_ofFinset {G : Type*} [Group G] [Finite G] (s : Finset G) (h1 hm) :
    (ofFinset s h1 hm : Set G) = s := rfl

lemma card_of_coe {G : Type*} [Group G] (H : Subgroup G) (s : Finset G) (h : (H : Set G) = s) :
    Nat.card H = s.card := by
  have : Nat.card H = Nat.card (H : Set G) := rfl
  rw [this, h, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- The criterion used to list the normal subgroups of a small group. -/
def IsNormalSet {G : Type*} [Group G] [Fintype G] [DecidableEq G] (s : Finset G) : Prop :=
  ((1 : G) ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) ∧ ∀ a ∈ s, ∀ g : G, g * a * g⁻¹ ∈ s

instance {G : Type*} [Group G] [Fintype G] [DecidableEq G] (s : Finset G) :
    Decidable (IsNormalSet s) := by unfold IsNormalSet; infer_instance

lemma normal_list {G : Type*} [Group G] [Fintype G] [DecidableEq G] (L : Finset (Finset G))
    (h : ∀ s : Finset G, IsNormalSet s ↔ s ∈ L) :
    (∀ H : Subgroup G, H.Normal ↔ ∃ s ∈ L, (H : Set G) = s) ∧
    (∀ s ∈ L, ∃ H : Subgroup G, H.Normal ∧ (H : Set G) = s) ∧
    ∀ d, Nat.card {H : Subgroup G // H.Normal ∧ Nat.card H = d} = (L.filter (·.card = d)).card := by
  classical
  have toSet : ∀ H : Subgroup G, H.Normal →
      ∃ s ∈ L, (H : Set G) = s := by
    intro H hH
    refine ⟨Finset.univ.filter (· ∈ H), (h _).1 ?_, by ext; simp⟩
    refine ⟨⟨by simp, ?_⟩, ?_⟩
    · intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
      exact H.mul_mem ha hb
    · intro a ha g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact hH.conj_mem a ha g
  have ofSet : ∀ s ∈ L, ∃ H : Subgroup G, H.Normal ∧ (H : Set G) = s := by
    intro s hs
    obtain ⟨⟨h1, hm⟩, hc⟩ := (h s).2 hs
    refine ⟨ofFinset s h1 hm, ⟨fun a ha g => ?_⟩, rfl⟩
    exact hc a ha g
  refine ⟨fun H => ⟨toSet H, ?_⟩, ofSet, fun d => ?_⟩
  · rintro ⟨s, hs, e⟩
    obtain ⟨K, hK, e'⟩ := ofSet s hs
    have : H = K := SetLike.coe_injective (e.trans e'.symm)
    rw [this]; exact hK
  · rw [← Nat.card_eq_finsetCard]
    symm
    have hf : ∀ s : (L.filter (·.card = d)), ∃ H : {H : Subgroup G // H.Normal ∧ Nat.card H = d},
        (H.1 : Set G) = (s.1 : Set G) := by
      rintro ⟨s, hs⟩
      rw [Finset.mem_filter] at hs
      obtain ⟨H, hH, e⟩ := ofSet s hs.1
      exact ⟨⟨H, hH, by rw [card_of_coe H s e, hs.2]⟩, e⟩
    choose f hf using hf
    refine Nat.card_eq_of_bijective f ⟨fun a b hab => ?_, fun H => ?_⟩
    · apply Subtype.ext
      apply Finset.coe_injective
      rw [← hf a, ← hf b, hab]
    · obtain ⟨s, hs, e⟩ := toSet H.1 H.2.1
      have hsd : s ∈ L.filter (·.card = d) := by
        rw [Finset.mem_filter]
        exact ⟨hs, by rw [← card_of_coe H.1 s e, H.2.2]⟩
      refine ⟨⟨s, hsd⟩, Subtype.ext (SetLike.coe_injective ?_)⟩
      rw [hf, e]

/-! ### Exercise 01 -/

abbrev C4C2 := Multiplicative (ZMod 4 × ZMod 2)

/-- The element `(a, b)` of `C₄ × C₂`. -/
def v (a : ZMod 4) (b : ZMod 2) : C4C2 := Multiplicative.ofAdd (a, b)

def L1 : Finset (Finset C4C2) :=
  { {v 0 0},
    {v 0 0, v 2 0}, {v 0 0, v 0 1}, {v 0 0, v 2 1},
    {v 0 0, v 1 0, v 2 0, v 3 0}, {v 0 0, v 1 1, v 2 0, v 3 1}, {v 0 0, v 2 0, v 0 1, v 2 1},
    Finset.univ }

open DihedralGroup in
def L2 : Finset (Finset (DihedralGroup 4)) :=
  { {1}, {1, r 2},
    {1, r 1, r 2, r 3}, {1, r 2, sr 0, sr 2}, {1, r 2, sr 1, sr 3},
    Finset.univ }

open QuaternionGroup in
def L3 : Finset (Finset (QuaternionGroup 2)) :=
  { {1}, {1, a 2},
    {1, a 1, a 2, a 3}, {1, xa 0, a 2, xa 2}, {1, xa 1, a 2, xa 3},
    Finset.univ }

lemma h1 : ∀ s : Finset C4C2, IsNormalSet s ↔ s ∈ L1 := by decide +kernel
lemma h2 : ∀ s : Finset (DihedralGroup 4), IsNormalSet s ↔ s ∈ L2 := by decide +kernel
lemma h3 : ∀ s : Finset (QuaternionGroup 2), IsNormalSet s ↔ s ∈ L3 := by decide +kernel

/-- The five subgroups of order 2 of `D₄`. -/
lemma d4_order_two : ∀ s : Finset (DihedralGroup 4),
    (((1 : DihedralGroup 4) ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) ∧ s.card = 2) ↔
      s ∈ ({ {1, .r 2}, {1, .sr 0}, {1, .sr 1}, {1, .sr 2}, {1, .sr 3} } :
        Finset (Finset (DihedralGroup 4))) := by decide +kernel

/-- x.grp.pgroups.subgroups-of-every-order.01.solution -/
theorem sol01 :
    ((∀ H : Subgroup C4C2, H.Normal ↔ ∃ s ∈ L1, (H : Set C4C2) = s) ∧
      (∀ s ∈ L1, ∃ H : Subgroup C4C2, H.Normal ∧ (H : Set C4C2) = s) ∧
      ∀ d ∈ [1, 2, 4, 8], Nat.card {H : Subgroup C4C2 // H.Normal ∧ Nat.card H = d}
        = if d = 1 then 1 else if d = 2 then 3 else if d = 4 then 3 else 1) ∧
    ((∀ H : Subgroup (DihedralGroup 4), H.Normal ↔ ∃ s ∈ L2, (H : Set (DihedralGroup 4)) = s) ∧
      (∀ s ∈ L2, ∃ H : Subgroup (DihedralGroup 4), H.Normal ∧ (H : Set (DihedralGroup 4)) = s) ∧
      ∀ d ∈ [1, 2, 4, 8], Nat.card {H : Subgroup (DihedralGroup 4) // H.Normal ∧ Nat.card H = d}
        = if d = 1 then 1 else if d = 2 then 1 else if d = 4 then 3 else 1) ∧
    ((∀ H : Subgroup (QuaternionGroup 2),
        H.Normal ↔ ∃ s ∈ L3, (H : Set (QuaternionGroup 2)) = s) ∧
      (∀ s ∈ L3, ∃ H : Subgroup (QuaternionGroup 2),
        H.Normal ∧ (H : Set (QuaternionGroup 2)) = s) ∧
      ∀ d ∈ [1, 2, 4, 8], Nat.card {H : Subgroup (QuaternionGroup 2) // H.Normal ∧ Nat.card H = d}
        = if d = 1 then 1 else if d = 2 then 1 else if d = 4 then 3 else 1) ∧
    (∀ H : Subgroup (DihedralGroup 4), Nat.card H = 2 ↔
      ∃ s ∈ ({ {1, .r 2}, {1, .sr 0}, {1, .sr 1}, {1, .sr 2}, {1, .sr 3} } :
        Finset (Finset (DihedralGroup 4))), (H : Set (DihedralGroup 4)) = s) ∧
    (∀ H : Subgroup C4C2, H.Normal) ∧
    (∀ H : Subgroup (QuaternionGroup 2), H.Normal) ∧
    (∀ H : Subgroup (DihedralGroup 4), Nat.card H = 4 → H.Normal) := by
  have q8 : ∀ s : Finset (QuaternionGroup 2),
      ((1 : QuaternionGroup 2) ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) →
        ∀ a ∈ s, ∀ g, g * a * g⁻¹ ∈ s := by decide +kernel
  have nq : ∀ H : Subgroup (QuaternionGroup 2), H.Normal := by
    classical
    intro H
    refine ⟨fun a ha g => ?_⟩
    have := q8 (Finset.univ.filter (· ∈ H)) ⟨by simp, fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
      exact H.mul_mem ha hb⟩ a (by simpa using ha) g
    simpa using this
  have d4 : ∀ H : Subgroup (DihedralGroup 4), Nat.card H = 4 → H.Normal := by
    intro H hH
    have := H.card_mul_index
    rw [hH, DihedralGroup.nat_card] at this
    exact normal_of_index_eq_two (by omega)
  obtain ⟨a1, b1, c1⟩ := normal_list L1 h1
  obtain ⟨a2, b2, c2⟩ := normal_list L2 h2
  obtain ⟨a3, b3, c3⟩ := normal_list L3 h3
  refine ⟨⟨a1, b1, fun d hd => ?_⟩, ⟨a2, b2, fun d hd => ?_⟩, ⟨a3, b3, fun d hd => ?_⟩, ?_,
    fun H => inferInstance, nq, d4⟩
  · rw [c1]; revert d; decide +kernel
  · rw [c2]; revert d; decide +kernel
  · rw [c3]; revert d; decide +kernel
  · classical
    intro H
    constructor
    · intro hH
      have e : (H : Set (DihedralGroup 4)) = (Finset.univ.filter (· ∈ H) : Finset _) := by
        ext; simp
      refine ⟨_, (d4_order_two _).1 ⟨⟨by simp, ?_⟩, ?_⟩, e⟩
      · intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
        exact H.mul_mem ha hb
      · rw [← card_of_coe H _ e, hH]
    · rintro ⟨s, hs, e⟩
      rw [card_of_coe H s e]
      exact ((d4_order_two s).2 hs).2

/-! ### Exercise 02: the Heisenberg group of order 27 -/

@[ext] structure Heis where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
deriving DecidableEq, Fintype

instance : Mul Heis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One Heis := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heis := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

instance : Group Heis where
  mul_assoc := by decide +kernel
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  inv_mul_cancel := by decide +kernel

def Zset : Finset Heis := Finset.univ.filter (fun x => x.a = 0 ∧ x.b = 0)
def Kset : Finset Heis := Finset.univ.filter (fun x => x.b = 0)

def ZH : Subgroup Heis := ofFinset Zset (by decide) (by decide +kernel)
def KH : Subgroup Heis := ofFinset Kset (by decide) (by decide +kernel)

lemma mem_ZH (x : Heis) : x ∈ ZH ↔ x.a = 0 ∧ x.b = 0 := by
  show x ∈ Zset ↔ _
  simp [Zset]
lemma mem_KH (x : Heis) : x ∈ KH ↔ x.b = 0 := by
  show x ∈ Kset ↔ _
  simp [Kset]

lemma center_eq : center Heis = ZH := by
  ext x
  rw [mem_center_iff, mem_ZH]
  revert x
  decide +kernel

lemma card_ZH : Nat.card ZH = 3 := by
  rw [card_of_coe ZH Zset rfl]; decide +kernel
lemma card_KH : Nat.card KH = 9 := by
  rw [card_of_coe KH Kset rfl]; decide +kernel

lemma conj_move : ∀ x : Heis, ¬ (x.a = 0 ∧ x.b = 0) → ∃ g h : Heis,
    ({1, x, g * x * g⁻¹, h * x * h⁻¹} : Finset Heis).card = 4 := by decide +kernel

/-- x.grp.pgroups.subgroups-of-every-order.02.solution -/
theorem sol02 :
    (∀ x : Heis, x ∈ center Heis ↔ x.a = 0 ∧ x.b = 0) ∧
    (∃ Z K : Subgroup Heis, Z = center Heis ∧ (∀ x, x ∈ K ↔ x.b = 0) ∧
      (⊥ : Subgroup Heis) < Z ∧ Z < K ∧ K < ⊤ ∧
      (⊥ : Subgroup Heis).Normal ∧ Z.Normal ∧ K.Normal ∧ (⊤ : Subgroup Heis).Normal ∧
      Nat.card (⊥ : Subgroup Heis) = 1 ∧ Nat.card Z = 3 ∧ Nat.card K = 9 ∧
      Nat.card (⊤ : Subgroup Heis) = 27) ∧
    (∀ N : Subgroup Heis, (N.Normal ∧ Nat.card N = 3) ↔ N = center Heis) ∧
    (∃ φ : Heis →* Multiplicative (ZMod 3), Function.Surjective φ ∧
      (∀ x, φ x = Multiplicative.ofAdd x.b) ∧ ∀ x, x ∈ φ.ker ↔ x.b = 0) := by
  have hom : ∃ φ : Heis →* Multiplicative (ZMod 3), Function.Surjective φ ∧
      (∀ x, φ x = Multiplicative.ofAdd x.b) ∧ ∀ x, x ∈ φ.ker ↔ x.b = 0 :=
    ⟨MonoidHom.mk' (fun x => Multiplicative.ofAdd x.b) (fun _ _ => rfl),
      fun y => ⟨⟨0, y.toAdd, 0⟩, rfl⟩, fun _ => rfl, fun _ => Iff.rfl⟩
  have hZn : ZH.Normal := by rw [← center_eq]; infer_instance
  have hKn : KH.Normal := ⟨fun x hx g => by
    rw [mem_KH] at hx ⊢
    show g.b + x.b + -g.b = 0
    rw [hx]; ring⟩
  have htop : Nat.card (⊤ : Subgroup Heis) = 27 := by
    rw [card_top, Nat.card_eq_fintype_card]; decide +kernel
  refine ⟨fun x => by rw [center_eq, mem_ZH], ⟨ZH, KH, center_eq.symm, mem_KH, ?_, ?_, ?_,
    inferInstance, hZn, hKn, inferInstance, card_bot, card_ZH, card_KH, htop⟩, fun N => ?_, hom⟩
  · rw [bot_lt_iff_ne_bot]
    intro h
    have := card_ZH
    rw [h, card_bot] at this
    omega
  · refine lt_of_le_of_ne (fun x hx => ?_) (fun h => ?_)
    · rw [mem_ZH] at hx; rw [mem_KH]; exact hx.2
    · have := card_ZH
      rw [h, card_KH] at this
      omega
  · refine lt_of_le_of_ne le_top (fun h => ?_)
    have := card_KH
    rw [h, htop] at this
    omega
  rw [center_eq]
  constructor
  · rintro ⟨hN, hc⟩
    have hle : N ≤ ZH := by
      intro x hx
      rw [mem_ZH]
      by_contra hne
      obtain ⟨g, h, hcard⟩ := conj_move x hne
      have hsub : (({1, x, g * x * g⁻¹, h * x * h⁻¹} : Finset Heis) : Set Heis) ⊆ N := by
        intro y hy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact N.one_mem
        · exact hx
        · exact hN.conj_mem x hx g
        · exact hN.conj_mem x hx h
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset, hcard, ← Nat.card_coe_set_eq] at this
      change 4 ≤ Nat.card N at this
      omega
    exact eq_of_le_of_card_ge hle (by rw [hc, card_ZH])
  · rintro rfl
    exact ⟨hZn, card_ZH⟩

/-! ### Exercise 03 -/

/-- x.grp.pgroups.subgroups-of-every-order.03.solution -/
theorem sol03 {G : Type*} [Group G] (Z : Subgroup G) [Z.Normal] (p m : ℕ) (hZ : Nat.card Z = p)
    (Nb : Subgroup (G ⧸ Z)) (hNb : Nat.card Nb = p ^ m) :
    let N : Subgroup G := Nb.comap (QuotientGroup.mk' Z)
    (∀ g : G, g ∈ N ↔ (g : G ⧸ Z) ∈ Nb) ∧
    ((N : Set G) = ⋃ q ∈ Nb, {h : G | (h : G ⧸ Z) = q}) ∧
    Nat.card Nb = p ^ m ∧
    (∀ q r : G ⧸ Z, q ≠ r →
      Disjoint {h : G | (h : G ⧸ Z) = q} {h : G | (h : G ⧸ Z) = r}) ∧
    (∀ g : G, {h : G | (h : G ⧸ Z) = (g : G ⧸ Z)} = (fun x => g * x) '' (Z : Set G) ∧
      Set.InjOn (fun x => g * x) (Z : Set G)) ∧
    (∀ q : G ⧸ Z, Nat.card {h : G | (h : G ⧸ Z) = q} = p) ∧
    Nat.card N = p ^ m * p := by
  intro N
  have coset : ∀ g : G, {h : G | (h : G ⧸ Z) = (g : G ⧸ Z)} = (fun x => g * x) '' (Z : Set G) := by
    intro g
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
    rw [eq_comm, QuotientGroup.eq]
    constructor
    · intro hh
      exact ⟨g⁻¹ * h, hh, by group⟩
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
  have inj : ∀ g : G, Set.InjOn (fun x => g * x) (Z : Set G) :=
    fun g => (mul_right_injective g).injOn
  refine ⟨fun g => Iff.rfl, ?_, hNb, ?_, fun g => ⟨coset g, inj g⟩, ?_, ?_⟩
  · ext g
    simp [N]
  · intro q r hqr
    rw [Set.disjoint_left]
    intro h h1 h2
    exact hqr (h1.symm.trans h2)
  · intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [coset g, Nat.card_coe_set_eq, (inj g).ncard_image, ← Nat.card_coe_set_eq]
    exact hZ
  · have e := Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet Z (Nb : Set (G ⧸ Z)))
    rw [Nat.card_prod, hZ] at e
    change Nat.card N = p * Nat.card Nb at e
    rw [e, hNb, mul_comm]

/-! ### Exercise 04 -/

lemma a4_no_six : ¬ ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 6 := by
  rintro ⟨H, hH⟩
  have hA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have hi : H.index = 2 := by
    have := H.card_mul_index
    rw [hH, hA] at this
    omega
  have hsub : ((Finset.univ.image (fun g : alternatingGroup (Fin 4) => g * g) :
      Finset _) : Set (alternatingGroup (Fin 4))) ⊆ H := by
    intro y hy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hy
    obtain ⟨g, rfl⟩ := hy
    exact mul_self_mem_of_index_two hi g
  have h9 : (Finset.univ.image (fun g : alternatingGroup (Fin 4) => g * g)).card = 9 := by
    decide +kernel
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, h9, ← Nat.card_coe_set_eq] at this
  change 9 ≤ Nat.card H at this
  omega

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)
abbrev C6 := Multiplicative (ZMod 6)

lemma c6_unique : ∀ d ∈ [1, 2, 3, 6], ∃ s : Finset C6, ∀ t : Finset C6,
    (((1 : C6) ∈ t ∧ ∀ a ∈ t, ∀ b ∈ t, a * b ∈ t) ∧ t.card = d) ↔ t = s := by
  intro d hd
  fin_cases hd
  · exact ⟨{1}, by decide +kernel⟩
  · exact ⟨{1, Multiplicative.ofAdd 3}, by decide +kernel⟩
  · exact ⟨{1, Multiplicative.ofAdd 2, Multiplicative.ofAdd 4}, by decide +kernel⟩
  · exact ⟨Finset.univ, by decide +kernel⟩

/-- x.grp.pgroups.subgroups-of-every-order.04.solution -/
theorem sol04 :
    -- (a) false, with three normal subgroups of order 2 in `V₄`
    ((¬ ∀ (G : Type) [Group G] [Finite G] (p n k : ℕ), p.Prime → Nat.card G = p ^ n →
        ∀ N M : Subgroup G, N.Normal → M.Normal → Nat.card N = p ^ k → Nat.card M = p ^ k →
          N = M) ∧
      Nat.card V4 = 2 ^ 2 ∧
      Nat.card {H : Subgroup V4 // H.Normal ∧ Nat.card H = 2} = 3) ∧
    -- (b) true
    (∀ (G : Type*) [Group G], Nat.card G = 32 → ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 16) ∧
    -- (c) true
    (∀ (G : Type*) [Group G], Nat.card G = 48 → ∀ P : Subgroup G, Nat.card P = 16 →
      ∃ Q : Subgroup G, Q ≤ P ∧ Nat.card Q = 8) ∧
    -- (d) false
    ((¬ ∀ (G : Type) [Group G], Nat.card G = 12 → ∃ H : Subgroup G, Nat.card H = 6) ∧
      Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      ¬ ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 6) ∧
    -- (e) false
    ((¬ ∀ (G : Type) [Group G] [Finite G],
        (∀ d, d ∣ Nat.card G → ∃ N : Subgroup G, N.Normal ∧ Nat.card N = d) →
          ∃ p : ℕ, p.Prime ∧ IsPGroup p G) ∧
      IsCyclic C6 ∧ Nat.card C6 = 6 ∧
      (∀ d, d ∣ 6 → ∃! H : Subgroup C6, Nat.card H = d) ∧
      (∀ H : Subgroup C6, H.Normal) ∧
      ¬ ∃ p : ℕ, p.Prime ∧ IsPGroup p C6) := by
  classical
  have hV : Nat.card V4 = 2 ^ 2 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have hV3 : Nat.card {H : Subgroup V4 // H.Normal ∧ Nat.card H = 2} = 3 := by
    let e : V4 := 1
    let x : V4 := Multiplicative.ofAdd (1, 0)
    let y : V4 := Multiplicative.ofAdd (0, 1)
    let z : V4 := Multiplicative.ofAdd (1, 1)
    have h : ∀ s : Finset V4, IsNormalSet s ↔
        s ∈ ({ {e}, {e, x}, {e, y}, {e, z}, Finset.univ } : Finset (Finset V4)) := by
      decide +kernel
    rw [(normal_list _ h).2.2 2]
    decide +kernel
  have hA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have h6 : Nat.card C6 = 6 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have c6 : ∀ d, d ∣ 6 → ∃! H : Subgroup C6, Nat.card H = d := by
    intro d hd
    have hd' : d ∈ [1, 2, 3, 6] := by
      have : d ∈ Nat.divisors 6 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
      rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at this
      simpa using this
    obtain ⟨s, hs⟩ := c6_unique d hd'
    obtain ⟨⟨h1, hm⟩, hc⟩ := (hs s).2 rfl
    refine ⟨ofFinset s h1 hm, by simp only; rw [card_of_coe _ s rfl, hc], fun H hH => ?_⟩
    have e : (H : Set C6) = (Finset.univ.filter (· ∈ H) : Finset _) := by
      ext; simp
    have : (Finset.univ.filter (· ∈ H)) = s := by
      refine (hs _).1 ⟨⟨by simp, ?_⟩, ?_⟩
      · intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
        exact H.mul_mem ha hb
      · rw [← card_of_coe H _ e, hH]
    apply SetLike.coe_injective
    rw [e, this]
    rfl
  have notp : ¬ ∃ p : ℕ, p.Prime ∧ IsPGroup p C6 := by
    rintro ⟨p, hp, hP⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hP
    rw [h6] at hn
    have h2 : 2 ∣ p ^ n := by rw [← hn]; norm_num
    have h3 : 3 ∣ p ^ n := by rw [← hn]; norm_num
    have a := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow h2)
    have b := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.prime_three.dvd_of_dvd_pow h3)
    omega
  refine ⟨⟨?_, hV, hV3⟩, ?_, ?_, ⟨?_, hA, a4_no_six⟩, ⟨?_, inferInstance, h6, c6,
    fun H => inferInstance, notp⟩⟩
  · intro h
    have : Subsingleton {H : Subgroup V4 // H.Normal ∧ Nat.card H = 2} := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      exact h V4 2 2 1 Nat.prime_two hV a.1 b.1 a.2.1 b.2.1 (by simpa using a.2.2)
        (by simpa using b.2.2)
    have := Finite.card_le_one_iff_subsingleton.2 this
    omega
  · intro G _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨N, hN⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 2 (n := 4) (by rw [hG]; norm_num)
    have hi : N.index = 2 := by
      have := N.card_mul_index
      rw [hN, hG] at this
      omega
    exact ⟨N, normal_of_index_eq_two hi, hN⟩
  · intro G _ hG P hP
    have : Finite P := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨Q, hQ⟩ := Sylow.exists_subgroup_card_pow_prime (G := P) 2 (n := 3) (by rw [hP]; norm_num)
    refine ⟨Q.map P.subtype, map_subtype_le Q, ?_⟩
    rw [card_map_of_injective P.subtype_injective, hQ]
    norm_num
  · intro h
    exact a4_no_six (h _ hA)
  · intro h
    exact notp (h C6 (fun d hd => by
      rw [h6] at hd
      obtain ⟨H, hH, -⟩ := c6 d hd
      exact ⟨H, inferInstance, hH⟩))

/-! ### Exercise 05 -/

open scoped Pointwise

/-- Words of length at most `n` in the generators. -/
def grow {G : Type*} [Group G] [DecidableEq G] (gens : Finset G) : ℕ → Finset G
  | 0 => {1}
  | n + 1 => grow gens n ∪ (grow gens n * gens)

lemma grow_sub {G : Type*} [Group G] [DecidableEq G] (gens : Finset G) (n : ℕ) :
    ∀ x ∈ grow gens n, x ∈ closure (gens : Set G) := by
  induction n with
  | zero => intro x hx; simp [grow] at hx; simp [hx]
  | succ n ih =>
    intro x hx
    rw [grow, Finset.mem_union, Finset.mem_mul] at hx
    rcases hx with hx | ⟨a, ha, b, hb, rfl⟩
    · exact ih x hx
    · exact mul_mem (ih a ha) (subset_closure hb)

lemma card_closure {G : Type*} [Group G] [Finite G] [DecidableEq G] (gens : Finset G) (n k : ℕ)
    (h : (grow gens n).card = k ∧ (1 : G) ∈ grow gens n ∧ gens ⊆ grow gens n ∧
      ∀ a ∈ grow gens n, ∀ b ∈ grow gens n, a * b ∈ grow gens n) :
    Nat.card (closure (gens : Set G)) = k := by
  obtain ⟨hk, h1, hg, hm⟩ := h
  have : closure (gens : Set G) = ofFinset (grow gens n) h1 hm := by
    apply le_antisymm
    · rw [closure_le]
      exact fun x hx => hg hx
    · exact fun x hx => grow_sub gens n x hx
  rw [this, card_of_coe _ (grow gens n) rfl, hk]

open Equiv

abbrev A4 := alternatingGroup (Fin 4)
abbrev A5 := alternatingGroup (Fin 5)

/-- `(1 2 3)`, `(1 2)(3 4)`, `(1 3)(2 4)` in `A₄`. -/
def t4 : A4 := ⟨swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.2 (by decide)⟩
def d4a : A4 := ⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.2 (by decide)⟩
def d4b : A4 := ⟨swap 0 2 * swap 1 3, Perm.mem_alternatingGroup.2 (by decide)⟩

/-- Elements of `A₅`, with the points numbered from 0. -/
def u : A5 := ⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.2 (by decide)⟩
def w : A5 := ⟨swap 0 2 * swap 1 3, Perm.mem_alternatingGroup.2 (by decide)⟩
def t : A5 := ⟨swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.2 (by decide)⟩
def f : A5 := ⟨swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4, Perm.mem_alternatingGroup.2 (by decide)⟩
def q : A5 := ⟨swap 0 1 * swap 3 4, Perm.mem_alternatingGroup.2 (by decide)⟩
def m : A5 := ⟨swap 1 4 * swap 2 3, Perm.mem_alternatingGroup.2 (by decide)⟩

lemma card_A5 : Nat.card A5 = 60 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

lemma a5_no (H : Subgroup A5) (h : H.index = 2 ∨ H.index = 3 ∨ H.index = 4) : False := by
  have hs : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have hne : H ≠ ⊤ := by
    rintro rfl
    rw [index_top] at h
    omega
  have hcore : H.normalCore = ⊥ := by
    rcases hs.eq_bot_or_eq_top_of_normal H.normalCore with h' | h'
    · exact h'
    · exact absurd (top_le_iff.1 (h' ▸ H.normalCore_le)) hne
  rw [normalCore_eq_ker] at hcore
  have hinj := (MonoidHom.ker_eq_bot_iff _).1 hcore
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_perm, card_A5, ← index_eq_card] at hle
  rcases h with h | h | h <;> rw [h] at hle <;> simp [Nat.factorial] at hle

/-- x.grp.pgroups.subgroups-of-every-order.05.solution -/
theorem sol05 :
    -- S₃
    (∀ d, d ∣ Nat.card (Perm (Fin 3)) → ∃ H : Subgroup (Perm (Fin 3)), Nat.card H = d) ∧
    -- A₄
    (Nat.card A4 = 12 ∧ ∀ d, d ∣ 12 → ((∃ H : Subgroup A4, Nat.card H = d) ↔ d ≠ 6)) ∧
    -- S₄
    (∀ d, d ∣ Nat.card (Perm (Fin 4)) → ∃ H : Subgroup (Perm (Fin 4)), Nat.card H = d) ∧
    -- D₆ of order 12
    (Nat.card (DihedralGroup 6) = 12 ∧
      ∀ d, d ∣ 12 → ∃ H : Subgroup (DihedralGroup 6), Nat.card H = d) ∧
    -- A₅
    (Nat.card A5 = 60 ∧
      ∀ d, d ∣ 60 → ((∃ H : Subgroup A5, Nat.card H = d) ↔ d ≠ 15 ∧ d ≠ 20 ∧ d ≠ 30)) := by
  have dv : ∀ n d : ℕ, n ≠ 0 → d ∣ n → d ∈ Nat.divisors n :=
    fun n d hn h => Nat.mem_divisors.2 ⟨h, hn⟩
  have bot : ∀ (G : Type) [Group G], ∃ H : Subgroup G, Nat.card H = 1 :=
    fun G _ => ⟨⊥, card_bot⟩
  have S3 : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]; rfl
  have S4 : Nat.card (Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm, Nat.card_fin]; rfl
  have hA4 : Nat.card A4 = 12 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have hD : Nat.card (DihedralGroup 6) = 12 := DihedralGroup.nat_card
  refine ⟨?_, ⟨hA4, ?_⟩, ?_, ⟨hD, ?_⟩, ⟨card_A5, ?_⟩⟩
  · intro d hd
    rw [S3] at hd
    have := dv 6 d (by norm_num) hd
    rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact bot _
    · exact ⟨_, card_closure {swap 0 1} 2 2 (by decide +kernel)⟩
    · exact ⟨_, card_closure {swap 0 1 * swap 1 2} 3 3 (by decide +kernel)⟩
    · exact ⟨⊤, by rw [card_top, S3]⟩
  · intro d hd
    constructor
    · rintro h rfl
      exact a4_no_six h
    · intro h6
      have := dv 12 d (by norm_num) hd
      rw [show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact bot _
      · exact ⟨_, card_closure {d4a} 2 2 (by decide +kernel)⟩
      · exact ⟨_, card_closure {t4} 3 3 (by decide +kernel)⟩
      · exact ⟨_, card_closure {d4a, d4b} 3 4 (by decide +kernel)⟩
      · exact absurd rfl h6
      · exact ⟨⊤, by rw [card_top, hA4]⟩
  · intro d hd
    rw [S4] at hd
    have := dv 24 d (by norm_num) hd
    rw [show Nat.divisors 24 = {1, 2, 3, 4, 6, 8, 12, 24} by decide] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bot _
    · exact ⟨_, card_closure {swap 0 1} 2 2 (by decide +kernel)⟩
    · exact ⟨_, card_closure {swap 0 1 * swap 1 2} 3 3 (by decide +kernel)⟩
    · exact ⟨_, card_closure {swap 0 1 * swap 1 2 * swap 2 3} 4 4 (by decide +kernel)⟩
    · exact ⟨_, card_closure {swap 0 1, swap 1 2} 4 6 (by decide +kernel)⟩
    · exact ⟨_, card_closure {swap 0 1 * swap 1 2 * swap 2 3, swap 0 2} 5 8 (by decide +kernel)⟩
    · refine ⟨alternatingGroup (Fin 4), ?_⟩
      rw [Nat.card_eq_fintype_card]; decide +kernel
    · exact ⟨⊤, by rw [card_top, S4]⟩
  · intro d hd
    have := dv 12 d (by norm_num) hd
    rw [show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact bot _
    · exact ⟨_, card_closure {DihedralGroup.sr 0} 2 2 (by decide +kernel)⟩
    · exact ⟨_, card_closure {DihedralGroup.r 2} 3 3 (by decide +kernel)⟩
    · exact ⟨_, card_closure {DihedralGroup.r 3, DihedralGroup.sr 0} 3 4 (by decide +kernel)⟩
    · exact ⟨_, card_closure {DihedralGroup.r 1} 6 6 (by decide +kernel)⟩
    · exact ⟨⊤, by rw [card_top, hD]⟩
  · intro d hd
    have no : ∀ k i : ℕ, k * i = 60 → (i = 2 ∨ i = 3 ∨ i = 4) →
        ¬ ∃ H : Subgroup A5, Nat.card H = k := by
      rintro k i hki hi ⟨H, hH⟩
      have := H.card_mul_index
      rw [hH, card_A5, ← hki] at this
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · simp [h] at hki
        · exact h
      have : H.index = i := Nat.eq_of_mul_eq_mul_left hk this
      exact a5_no H (this ▸ hi)
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
      · exact no 15 4 rfl (by omega) h
      · exact no 20 3 rfl (by omega) h
      · exact no 30 2 rfl (by omega) h
    · rintro ⟨h15, h20, h30⟩
      have := dv 60 d (by norm_num) hd
      rw [show Nat.divisors 60 = {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} by decide] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact bot _
      · exact ⟨_, card_closure {u} 2 2 (by decide +kernel)⟩
      · exact ⟨_, card_closure {t} 3 3 (by decide +kernel)⟩
      · exact ⟨_, card_closure {u, w} 3 4 (by decide +kernel)⟩
      · exact ⟨_, card_closure {f} 5 5 (by decide +kernel)⟩
      · exact ⟨_, card_closure {t, q} 4 6 (by decide +kernel)⟩
      · exact ⟨_, card_closure {f, m} 6 10 (by decide +kernel)⟩
      · exact ⟨_, card_closure {t, u} 6 12 (by decide +kernel)⟩
      · exact absurd rfl h15
      · exact absurd rfl h20
      · exact absurd rfl h30
      · exact ⟨⊤, by rw [card_top, card_A5]⟩

/-! ### Exercise 06 -/

/-- Normal subgroups of order 2 correspond to central elements of order 2. -/
lemma card_normal_two (G : Type*) [Group G] :
    Nat.card {N : Subgroup G // N.Normal ∧ Nat.card N = 2}
      = Nat.card {x : G // x ≠ 1 ∧ x * x = 1 ∧ ∀ g : G, g * x = x * g} := by
  have key : ∀ x : {x : G // x ≠ 1 ∧ x * x = 1 ∧ ∀ g : G, g * x = x * g},
      ∃ N : {N : Subgroup G // N.Normal ∧ Nat.card N = 2}, (N.1 : Set G) = {1, x.1} := by
    rintro ⟨x, hx1, hx2, hxc⟩
    have ho : orderOf x = 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime (by rw [pow_two]; exact hx2) hx1
    have hc : (zpowers x : Set G) = {1, x} := by
      ext y
      constructor
      · rintro ⟨n, rfl⟩
        show x ^ n ∈ ({1, x} : Set G)
        rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
        · left; rw [zpow_mul, zpow_two, hx2, one_zpow]
        · right
          rw [zpow_add_one, zpow_mul, zpow_two, hx2, one_zpow, one_mul]
          rfl
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact mem_zpowers _
    refine ⟨⟨zpowers x, ?_, by rw [Nat.card_zpowers, ho]⟩, hc⟩
    have : x ∈ center G := mem_center_iff.2 hxc
    refine ⟨fun a ha g => ?_⟩
    have hac : a ∈ center G := (zpowers_le.2 this) ha
    rw [mem_center_iff.1 hac g, mul_inv_cancel_right]
    exact ha
  choose f hf using key
  symm
  refine Nat.card_eq_of_bijective f ⟨fun a b hab => ?_, ?_⟩
  · have e : ({1, a.1} : Set G) = {1, b.1} := by rw [← hf a, ← hf b, hab]
    have : a.1 ∈ ({1, b.1} : Set G) := e ▸ Or.inr rfl
    rcases this with h | h
    · exact absurd h a.2.1
    · exact Subtype.ext h
  · rintro ⟨N, hN, hc⟩
    obtain ⟨y, hy, huniq⟩ := (Nat.card_eq_two_iff' (1 : N)).1 hc
    have hy1 : (y : G) ≠ 1 := fun h => hy (Subtype.ext h)
    have hmem : ∀ z ∈ N, z ≠ 1 → z = (y : G) := fun z hz h1 =>
      congrArg Subtype.val (huniq ⟨z, hz⟩ (fun h => h1 (congrArg Subtype.val h)))
    have hyy : (y : G) * y = 1 := by
      by_contra h
      have := hmem _ (mul_mem y.2 y.2) h
      exact hy1 (mul_left_cancel (this.trans (mul_one _).symm))
    have hcomm : ∀ g : G, g * (y : G) = y * g := by
      intro g
      have h1 : g * (y : G) * g⁻¹ ≠ 1 := by
        intro h
        apply hy1
        have := congrArg (fun z => g⁻¹ * z * g) h
        simpa [mul_assoc] using this
      have := hmem _ (hN.conj_mem _ y.2 g) h1
      exact mul_inv_eq_iff_eq_mul.1 this
    refine ⟨⟨y, hy1, hyy, hcomm⟩, Subtype.ext (SetLike.coe_injective ?_)⟩
    rw [hf]
    ext z
    constructor
    · rintro (rfl | rfl)
      · exact one_mem N
      · exact y.2
    · intro hz
      by_cases h : z = 1
      · exact Or.inl h
      · exact Or.inr (hmem z hz h)

lemma count16 (G : Type*) [Group G] (hG : Nat.card G = 16) :
    ∃ d, 1 ≤ d ∧ d ≤ 4 ∧ Nat.card {N : Subgroup G // N.Normal ∧ Nat.card N = 2} = 2 ^ d - 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E : Subgroup G :=
    { carrier := {x | x * x = 1 ∧ ∀ g : G, g * x = x * g}
      one_mem' := by simp
      mul_mem' := by
        rintro x y ⟨hx, cx⟩ ⟨hy, cy⟩
        refine ⟨?_, fun g => ?_⟩
        · rw [mul_assoc, ← mul_assoc y, cx y, mul_assoc x, hy, mul_one, hx]
        · rw [← mul_assoc, cx g, mul_assoc, cy g, mul_assoc]
      inv_mem' := by
        rintro x ⟨hx, cx⟩
        have : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
        rw [this]; exact ⟨hx, cx⟩ }
  have hdiv : Nat.card E ∣ 2 ^ 4 := by
    have := E.card_subgroup_dvd_card
    rwa [hG] at this
  obtain ⟨d, hd4, hd⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdiv
  have hcount : Nat.card {x : G // x ≠ 1 ∧ x * x = 1 ∧ ∀ g : G, g * x = x * g}
      = Nat.card E - 1 := by
    have h1 : {x : G | x ≠ 1 ∧ x * x = 1 ∧ ∀ g : G, g * x = x * g} = (E : Set G) \ {1} := by
      ext x
      show _ ↔ (x * x = 1 ∧ ∀ g : G, g * x = x * g) ∧ x ≠ 1
      exact and_comm
    have := Set.ncard_sdiff_singleton_of_mem (s := (E : Set G)) E.one_mem
    rw [← h1, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at this
    exact this
  have hd1 : 1 ≤ d := by
    have hP : IsPGroup 2 G := IsPGroup.of_card (n := 4) (by rw [hG]; norm_num)
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    have := hP.center_nontrivial
    have h2 : 2 ∣ Nat.card (center G) := by
      obtain ⟨n, hn0, hn⟩ := (hP.to_subgroup (center G)).nontrivial_iff_card.1 this
      rw [hn]
      exact dvd_pow_self 2 (by omega)
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := center G) 2 h2
    have hzE : (z : G) ∈ E := by
      refine ⟨?_, mem_center_iff.1 z.2⟩
      have := pow_orderOf_eq_one z
      rw [hz, pow_two] at this
      exact congrArg Subtype.val this
    have hz1 : (z : G) ≠ 1 := by
      intro h
      have : z = 1 := Subtype.ext h
      rw [this, orderOf_one] at hz
      omega
    by_contra h
    have : d = 0 := by omega
    rw [this, pow_zero] at hd
    have := card_eq_one.1 hd
    rw [this, mem_bot] at hzE
    exact hz1 hzE
  exact ⟨d, hd1, hd4, by rw [card_normal_two, hcount, hd]⟩

lemma cnt {G : Type*} [Group G] [Fintype G] [DecidableEq G] (k : ℕ)
    (h : (Finset.univ.filter (fun x : G => x ≠ 1 ∧ x * x = 1 ∧ ∀ g : G, g * x = x * g)).card = k) :
    Nat.card {N : Subgroup G // N.Normal ∧ Nat.card N = 2} = k := by
  rw [card_normal_two, Nat.card_eq_fintype_card, Fintype.card_subtype, h]

/-- x.grp.pgroups.subgroups-of-every-order.06.solution -/
theorem sol06 :
    (Nat.card (DihedralGroup 8) = 16 ∧
      Nat.card {N : Subgroup (DihedralGroup 8) // N.Normal ∧ Nat.card N = 2} = 1 ∧
      (∀ x : DihedralGroup 8, x ∈ center (DihedralGroup 8) ↔ x = 1 ∨ x = DihedralGroup.r 4)) ∧
    (Nat.card (Multiplicative (ZMod 16)) = 16 ∧
      Nat.card {N : Subgroup (Multiplicative (ZMod 16)) // N.Normal ∧ Nat.card N = 2} = 1) ∧
    (Nat.card (Multiplicative (ZMod 4 × ZMod 4)) = 16 ∧
      Nat.card {N : Subgroup (Multiplicative (ZMod 4 × ZMod 4)) //
        N.Normal ∧ Nat.card N = 2} = 3) ∧
    (Nat.card (Multiplicative (ZMod 2) × DihedralGroup 4) = 16 ∧
      Nat.card {N : Subgroup (Multiplicative (ZMod 2) × DihedralGroup 4) //
        N.Normal ∧ Nat.card N = 2} = 3 ∧
      (∀ x : Multiplicative (ZMod 2) × DihedralGroup 4,
        x ∈ center _ ↔ x.2 = 1 ∨ x.2 = DihedralGroup.r 2)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 16 →
      (∃ d, 1 ≤ d ∧ d ≤ 4 ∧
        Nat.card {N : Subgroup G // N.Normal ∧ Nat.card N = 2} = 2 ^ d - 1) ∧
      Nat.card {N : Subgroup G // N.Normal ∧ Nat.card N = 2} ≠ 2) := by
  have c1 : ∀ x : DihedralGroup 8, (∀ g, g * x = x * g) ↔ x = 1 ∨ x = DihedralGroup.r 4 := by
    decide +kernel
  have c2 : ∀ x : Multiplicative (ZMod 2) × DihedralGroup 4,
      (∀ g, g * x = x * g) ↔ x.2 = 1 ∨ x.2 = DihedralGroup.r 2 := by
    decide +kernel
  refine ⟨⟨DihedralGroup.nat_card, cnt 1 (by decide +kernel),
      fun x => mem_center_iff.trans (c1 x)⟩,
    ⟨by rw [Nat.card_eq_fintype_card]; rfl, cnt 1 (by decide +kernel)⟩,
    ⟨by rw [Nat.card_eq_fintype_card]; rfl, cnt 3 (by decide +kernel)⟩,
    ⟨by rw [Nat.card_eq_fintype_card]; rfl, cnt 3 (by decide +kernel),
      fun x => mem_center_iff.trans (c2 x)⟩, fun G _ hG => ?_⟩
  obtain ⟨d, h1, h4, hd⟩ := count16 G hG
  refine ⟨⟨d, h1, h4, hd⟩, ?_⟩
  rw [hd]
  interval_cases d <;> norm_num

/-! ### Exercise 07 -/

/-- x.grp.pgroups.subgroups-of-every-order.07.solution -/
theorem sol07 :
    -- A₄ has order 12, and step (2) fails for z = (1 2)(3 4)
    Nat.card A4 = 12 ∧ orderOf d4a = 2 ∧
    (t4 * d4a * t4⁻¹ = ⟨swap 1 2 * swap 0 3, Perm.mem_alternatingGroup.2 (by decide)⟩) ∧
    t4 * d4a * t4⁻¹ ∉ zpowers d4a ∧
    (∀ N : Subgroup A4, Nat.card N = 2 → ¬ N.Normal) ∧
    (¬ ∃ H : Subgroup A4, Nat.card H = 6) ∧
    (¬ ∀ (G : Type) [Group G], Nat.card G = 12 → ∃ H : Subgroup G, Nat.card H = 6) ∧
    center A4 = ⊥ ∧
    (∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] [Nontrivial G],
      IsPGroup p G → Nontrivial (center G)) ∧
    -- step (1)
    (∀ (G : Type*) [Group G], Nat.card G = 12 → ∃ z : G, orderOf z = 2) ∧
    -- steps (3) to (5), once Z is normal
    (∀ (G : Type*) [Group G], Nat.card G = 12 → ∀ (Z : Subgroup G) [Z.Normal], Nat.card Z = 2 →
      Nat.card (G ⧸ Z) = 6 ∧
      (∃ Kb : Subgroup (G ⧸ Z), Nat.card Kb = 3) ∧
      ∀ Kb : Subgroup (G ⧸ Z), Nat.card Kb = 3 →
        Z ≤ Kb.comap (QuotientGroup.mk' Z) ∧
        Nat.card (Kb.comap (QuotientGroup.mk' Z)) = 6) := by
  have hA4 : Nat.card A4 = 12 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have ho : orderOf d4a = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by rw [pow_two]; decide +kernel) (by decide +kernel)
  refine ⟨hA4, ho, by decide +kernel, ?_, ?_, a4_no_six, fun h => a4_no_six (h _ hA4), ?_,
    fun p _ G _ _ _ hP => hP.center_nontrivial, ?_, ?_⟩
  · intro h
    have hc := card_closure (G := A4) {d4a} 2 2 (by decide +kernel)
    rw [Finset.coe_singleton, ← zpowers_eq_closure] at hc
    have hsub : (({1, d4a, t4 * d4a * t4⁻¹} : Finset A4) : Set A4) ⊆ zpowers d4a := by
      intro y hy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact one_mem _
      · exact mem_zpowers _
      · exact h
    have h3 : ({1, d4a, t4 * d4a * t4⁻¹} : Finset A4).card = 3 := by decide +kernel
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, h3, ← Nat.card_coe_set_eq] at this
    change 3 ≤ Nat.card (zpowers d4a) at this
    omega
  · intro N hN hn
    have h2 := (card_normal_two A4)
    have : Nonempty {N : Subgroup A4 // N.Normal ∧ Nat.card N = 2} := ⟨⟨N, hn, hN⟩⟩
    have hpos := Nat.card_pos (α := {N : Subgroup A4 // N.Normal ∧ Nat.card N = 2})
    have h0 : (Finset.univ.filter
        (fun x : A4 => x ≠ 1 ∧ x * x = 1 ∧ ∀ g : A4, g * x = x * g)).card = 0 := by
      decide +kernel
    rw [cnt 0 h0] at hpos
    omega
  · rw [eq_bot_iff]
    intro x hx
    rw [mem_bot]
    have c : ∀ x : A4, (∀ g : A4, g * x = x * g) → x = 1 := by decide +kernel
    exact c x (mem_center_iff.1 hx)
  · intro G _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; norm_num)
  · intro G _ hG Z _ hZ
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h6 : Nat.card (G ⧸ Z) = 6 := by
      have := card_eq_card_quotient_mul_card_subgroup Z
      rw [hG, hZ] at this
      omega
    refine ⟨h6, ?_, fun Kb hK => ⟨?_, ?_⟩⟩
    · obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ Z) 3 (by rw [h6]; norm_num)
      exact ⟨zpowers y, by rw [Nat.card_zpowers, hy]⟩
    · intro z hz
      show (z : G ⧸ Z) ∈ Kb
      rw [(QuotientGroup.eq_one_iff z).2 hz]
      exact one_mem _
    · have e := Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet Z (Kb : Set (G ⧸ Z)))
      rw [Nat.card_prod, hZ] at e
      change Nat.card (Kb.comap (QuotientGroup.mk' Z)) = 2 * Nat.card Kb at e
      rw [e, hK]

/-! ### Exercise 08 -/

/-- x.grp.pgroups.subgroups-of-every-order.08.solution -/
theorem sol08.{v} :
    -- the lines E, C, A, B, D prove the inductive step
    (∀ (p n k : ℕ), p.Prime → ∀ (G : Type v) [Group G], Nat.card G = p ^ n → k ≤ n →
      (∀ (H : Type v) [Group H], Nat.card H = p ^ (n - 1) → ∀ j ≤ n - 1,
        ∃ M : Subgroup H, M.Normal ∧ Nat.card M = p ^ j) →
      ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ^ k) ∧
    -- line F is false
    (Nat.card (DihedralGroup 4) = 2 ^ 3 ∧
      (zpowers (DihedralGroup.r 2 : DihedralGroup 4)).Normal ∧
      Nat.card (zpowers (DihedralGroup.r 2 : DihedralGroup 4)) = 2 ∧
      (zpowers (DihedralGroup.r 2 : DihedralGroup 4)).index = 4 ∧
      ∀ (A B : Type) [Group A] [Group B], Nat.card A = 2 → Nat.card B = 4 →
        ¬ Nonempty (DihedralGroup 4 ≃* A × B)) ∧
    -- line G is false
    (Nat.card (DihedralGroup 8) = 2 ^ 4 ∧
      zpowers (DihedralGroup.r 4 : DihedralGroup 8) ≤ center (DihedralGroup 8) ∧
      Nat.card (zpowers (DihedralGroup.r 4 : DihedralGroup 8)) = 2 ∧
      zpowers (DihedralGroup.r 4 : DihedralGroup 8) ≤
        closure {DihedralGroup.sr 0, DihedralGroup.r 4} ∧
      ¬ (closure ({DihedralGroup.sr 0, DihedralGroup.r 4} : Set (DihedralGroup 8))).Normal) ∧
    (closure ({DihedralGroup.sr 0, DihedralGroup.r 2} : Set (DihedralGroup 4))).Normal ∧
    zpowers (DihedralGroup.r 2 : DihedralGroup 4) ≤
      closure {DihedralGroup.sr 0, DihedralGroup.r 2} := by
  have hz2 : orderOf (DihedralGroup.r 2 : DihedralGroup 4) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by rw [pow_two]; decide) (by decide)
  have hz4 : orderOf (DihedralGroup.r 4 : DihedralGroup 8) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by rw [pow_two]; decide) (by decide)
  have c2 : (DihedralGroup.r 2 : DihedralGroup 4) ∈ center (DihedralGroup 4) := by
    rw [mem_center_iff]; decide +kernel
  have c4 : (DihedralGroup.r 4 : DihedralGroup 8) ∈ center (DihedralGroup 8) := by
    rw [mem_center_iff]; decide +kernel
  have hn2 : (zpowers (DihedralGroup.r 2 : DihedralGroup 4)).Normal := by
    refine ⟨fun a ha g => ?_⟩
    have hac : a ∈ center (DihedralGroup 4) := (zpowers_le.2 c2) ha
    rw [mem_center_iff.1 hac g, mul_inv_cancel_right]
    exact ha
  refine ⟨?_, ⟨by rw [DihedralGroup.nat_card]; norm_num, hn2,
      by rw [Nat.card_zpowers, hz2], ?_, ?_⟩,
    ⟨by rw [DihedralGroup.nat_card]; norm_num, zpowers_le.2 c4,
      by rw [Nat.card_zpowers, hz4], zpowers_le.2 (subset_closure (by simp)), ?_⟩, ?_,
    zpowers_le.2 (subset_closure (by simp))⟩
  · intro p n k hp G _ hG hk ih
    have : Fact p.Prime := ⟨hp⟩
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
    -- E
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨⊥, inferInstance, by simp⟩
    -- C
    have hn : n ≠ 0 := by omega
    have hP : IsPGroup p G := IsPGroup.of_card hG
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by
      rw [hG]; exact Nat.one_lt_pow hn hp.one_lt)
    have := hP.center_nontrivial
    have hdvd : p ∣ Nat.card (center G) := by
      obtain ⟨m, hm0, hm⟩ := (hP.to_subgroup (center G)).nontrivial_iff_card.1 this
      rw [hm]
      exact dvd_pow_self p (by omega)
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := center G) p hdvd
    -- A
    have hzc : (z : G) ∈ center G := z.2
    have hZ : Nat.card (zpowers (z : G)) = p := by
      rw [Nat.card_zpowers, orderOf_coe, hz]
    have : (zpowers (z : G)).Normal := by
      refine ⟨fun a ha g => ?_⟩
      have hac : a ∈ center G := (zpowers_le.2 hzc) ha
      rw [mem_center_iff.1 hac g, mul_inv_cancel_right]
      exact ha
    -- B
    have hQ : Nat.card (G ⧸ zpowers (z : G)) = p ^ (n - 1) := by
      have h := card_eq_card_quotient_mul_card_subgroup (zpowers (z : G))
      rw [hG, hZ] at h
      have : p ^ n = p ^ (n - 1) * p := by
        rw [← pow_succ]; congr 1; omega
      exact Nat.eq_of_mul_eq_mul_right hp.pos (h.symm.trans this)
    obtain ⟨Nb, hNb, hc⟩ := ih _ hQ (k - 1) (by omega)
    -- D
    refine ⟨Nb.comap (QuotientGroup.mk' (zpowers (z : G))), hNb.comap _, ?_⟩
    have e := Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet
      (zpowers (z : G)) (Nb : Set (G ⧸ zpowers (z : G))))
    rw [Nat.card_prod, hZ] at e
    change Nat.card (Nb.comap (QuotientGroup.mk' (zpowers (z : G)))) = p * Nat.card Nb at e
    rw [e, hc, ← pow_succ']
    congr 1; omega
  · have h := (zpowers (DihedralGroup.r 2 : DihedralGroup 4)).card_mul_index
    rw [Nat.card_zpowers, hz2, DihedralGroup.nat_card] at h
    omega
  · rintro A B _ _ hA hB ⟨e⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic A := isCyclic_of_prime_card hA
    have cA : ∀ a b : A, a * b = b * a := fun a b => by
      let := IsCyclic.commGroup (α := A)
      exact mul_comm a b
    have cB : ∀ a b : B, a * b = b * a :=
      (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := B)
        (by rw [hB]; norm_num)).is_comm.comm
    have comm : ∀ x y : DihedralGroup 4, x * y = y * x := by
      intro x y
      apply e.injective
      rw [map_mul, map_mul]
      exact Prod.ext (cA _ _) (cB _ _)
    exact absurd (comm (DihedralGroup.r 1) (DihedralGroup.sr 0)) (by decide)
  · intro hn
    have hc := card_closure (G := DihedralGroup 8) {DihedralGroup.sr 0, DihedralGroup.r 4} 3 4
      (by decide +kernel)
    rw [Finset.coe_insert, Finset.coe_singleton] at hc
    have hmem := hn.conj_mem _ (subset_closure (Set.mem_insert (DihedralGroup.sr 0) _))
      (DihedralGroup.r 1)
    have hsub : closure ({DihedralGroup.sr 0, DihedralGroup.r 4} : Set (DihedralGroup 8))
        ≤ ofFinset (grow {DihedralGroup.sr 0, DihedralGroup.r 4} 3) (by decide +kernel)
          (by decide +kernel) := by
      rw [closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      have key : ∀ y ∈ ({DihedralGroup.sr 0, DihedralGroup.r 4} : Finset (DihedralGroup 8)),
          y ∈ grow ({DihedralGroup.sr 0, DihedralGroup.r 4} : Finset (DihedralGroup 8)) 3 := by decide +kernel
      exact key x (by simpa using hx)
    have := hsub hmem
    change _ ∈ grow ({DihedralGroup.sr 0, DihedralGroup.r 4} : Finset (DihedralGroup 8)) 3 at this
    exact absurd this (by decide +kernel)
  · have h : ∀ s : Finset (DihedralGroup 4), s = grow {DihedralGroup.sr 0, DihedralGroup.r 2} 3 →
        IsNormalSet s := by
      intro s hs; subst hs; decide +kernel
    obtain ⟨⟨h1, hm⟩, hc⟩ := h _ rfl
    have : closure ({DihedralGroup.sr 0, DihedralGroup.r 2} : Set (DihedralGroup 4))
        = ofFinset _ h1 hm := by
      apply le_antisymm
      · rw [closure_le]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        have key : ∀ y ∈ ({DihedralGroup.sr 0, DihedralGroup.r 2} : Finset (DihedralGroup 4)),
            y ∈ grow ({DihedralGroup.sr 0, DihedralGroup.r 2} : Finset (DihedralGroup 4)) 3 := by decide +kernel
        exact key x (by simpa using hx)
      · intro x hx
        have := grow_sub _ _ x hx
        simpa using this
    rw [this]
    exact ⟨fun a ha g => hc a ha g⟩

end Arche.Lessons.Sol.L6.B04
