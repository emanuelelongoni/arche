import Arche.Lessons.Catalogue.Actions.SharedA01
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic

/-! # Conjugacy classes inside a normal subgroup of prime index

`cl K x` is the set of the conjugates of `x` by elements of `K`, so `cl ⊤ x` is the class of `x` in `G`
and `cl H x` its class in `H`. The centraliser of `x` in `H` is `centralizer {x} ⊓ H`, as a subgroup of
`G`. -/

namespace Arche.Lessons.Catalogue.Actions.PrimeIndexClasses

open Subgroup

variable {G : Type*} [Group G]

/-- The class of `x` under conjugation by the elements of `K`. -/
def cl (K : Subgroup G) (x : G) : Set G := {y | ∃ k ∈ K, k * x * k⁻¹ = y}

/-- The classes of `H` that make up the class of `x` in `G`. -/
def pieces (H : Subgroup G) (x : G) : Set (Set G) := cl H '' cl ⊤ x

lemma mem_cent {x g : G} : g ∈ centralizer {x} ↔ g * x = x * g := by
  rw [mem_centralizer_iff]
  exact ⟨fun h => (h x rfl).symm, fun h y hy => by rw [Set.mem_singleton_iff.mp hy, h]⟩

lemma self_mem (K : Subgroup G) (x : G) : x ∈ cl K x := ⟨1, K.one_mem, by simp⟩

lemma cl_eq_of_mem {K : Subgroup G} {x y : G} (h : y ∈ cl K x) : cl K y = cl K x := by
  obtain ⟨k, hk, rfl⟩ := h
  ext z
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l * k, K.mul_mem hl hk, by group⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l * k⁻¹, K.mul_mem hl (K.inv_mem hk), by group⟩

lemma cl_subset (K : Subgroup G) (x : G) : cl K x ⊆ cl ⊤ x :=
  fun _ ⟨k, _, h⟩ => ⟨k, mem_top k, h⟩

/-- Conjugation by `g` carries the class of `x` in the normal subgroup `H` onto that of `gxg⁻¹`. -/
lemma cl_conj (H : Subgroup G) [hn : H.Normal] (g x : G) :
    cl H (g * x * g⁻¹) = (fun y => g * y * g⁻¹) '' cl H x := by
  ext z
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨_, ⟨g⁻¹ * h * g, by simpa using hn.conj_mem h hh g⁻¹, rfl⟩, ?_⟩
    simp only
    group
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨g * h * g⁻¹, hn.conj_mem h hh g, by group⟩

lemma conj_injective (g : G) : Function.Injective fun y : G => g * y * g⁻¹ :=
  fun _ _ h => mul_left_cancel (mul_right_cancel h)

lemma sUnion_pieces (H : Subgroup G) (x : G) : ⋃₀ pieces H x = cl ⊤ x := by
  ext z
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hz⟩
    exact cl_eq_of_mem hy ▸ cl_subset H y hz
  · exact fun hz => ⟨_, ⟨z, hz, rfl⟩, self_mem H z⟩

lemma disjoint_pieces (H : Subgroup G) (x : G) : (pieces H x).PairwiseDisjoint id := by
  rintro _ ⟨y, -, rfl⟩ _ ⟨z, -, rfl⟩ ne
  refine Set.disjoint_left.mpr fun w hy hz => ne ?_
  exact (cl_eq_of_mem hy).symm.trans (cl_eq_of_mem hz)

/-- Every piece is as large as the class of `x` in `H`. -/
lemma piece_equiv (H : Subgroup G) [H.Normal] (x : G) {A : Set G} (hA : A ∈ pieces H x) :
    Nonempty (cl H x ≃ A) := by
  obtain ⟨_, ⟨g, -, rfl⟩, rfl⟩ := hA
  rw [cl_conj]
  exact ⟨Equiv.Set.image _ _ (conj_injective g)⟩

/-- In a finite group the class is the number of pieces times the size of one piece. -/
lemma count_pieces [Finite G] (H : Subgroup G) [H.Normal] (x : G) :
    (cl ⊤ x).ncard = (pieces H x).ncard * (cl H x).ncard := by
  classical
  have := Fintype.ofFinite G
  have maps : ∀ y ∈ (cl ⊤ x).toFinset, cl H y ∈ (pieces H x).toFinset := fun y hy =>
    Set.mem_toFinset.mpr ⟨y, Set.mem_toFinset.mp hy, rfl⟩
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card' (pieces H x),
    Finset.card_eq_sum_card_fiberwise maps, Finset.sum_const_nat]
  intro A hA
  have hA := Set.mem_toFinset.mp hA
  have fibre : ({y ∈ (cl ⊤ x).toFinset | cl H y = A} : Finset G) = A.toFinset := by
    obtain ⟨z, hz, rfl⟩ := hA
    ext y
    simp only [Finset.mem_filter, Set.mem_toFinset]
    refine ⟨fun h => h.2 ▸ self_mem H y, fun h => ⟨?_, cl_eq_of_mem h⟩⟩
    exact cl_eq_of_mem hz ▸ cl_subset H z h
  rw [fibre, ← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (piece_equiv H x hA).some).symm

/-- When `H` contains the centraliser of `x`, the pieces correspond to the cosets of `H`. -/
lemma pieces_ncard (H : Subgroup G) [hn : H.Normal] (x : G) (hC : centralizer {x} ≤ H) :
    (pieces H x).ncard = H.index := by
  have key : ∀ g k : G, cl H (g * x * g⁻¹) = cl H (k * x * k⁻¹) ↔ (g : G ⧸ H) = (k : G ⧸ H) := by
    intro g k
    rw [QuotientGroup.eq]
    constructor
    · intro e
      obtain ⟨h, hh, e⟩ : k * x * k⁻¹ ∈ cl H (g * x * g⁻¹) := e ▸ self_mem H _
      -- `k⁻¹hg` commutes with `x`, so it lies in `H`
      have m : k⁻¹ * h * g ∈ H := hC (mem_cent.mpr (by
        have : k⁻¹ * (h * (g * x * g⁻¹) * h⁻¹) * k * (k⁻¹ * h * g) = x * (k⁻¹ * h * g) := by
          rw [e]; group
        rw [← this]; group))
      have m2 : g⁻¹ * h * g ∈ H := by simpa using hn.conj_mem h hh g⁻¹
      have : g⁻¹ * k = (g⁻¹ * h * g) * (k⁻¹ * h * g)⁻¹ := by group
      rw [this]
      exact H.mul_mem m2 (H.inv_mem m)
    · intro m
      have : k * x * k⁻¹ ∈ cl H (g * x * g⁻¹) :=
        ⟨k * g⁻¹, by simpa [mul_assoc] using hn.conj_mem _ m g, by group⟩
      exact (cl_eq_of_mem this).symm
  let f : G ⧸ H → pieces H x := Quotient.lift
    (fun g : G => (⟨cl H (g * x * g⁻¹), _, ⟨g, mem_top g, rfl⟩, rfl⟩ : pieces H x))
    fun g k h => Subtype.ext ((key g k).mpr (Quotient.sound h))
  have hf : Function.Bijective f := by
    constructor
    · intro a b
      induction a using QuotientGroup.induction_on with
      | H a =>
      induction b using QuotientGroup.induction_on with
      | H b => exact fun e => (key a b).mp (congrArg Subtype.val e)
    · rintro ⟨_, _, ⟨g, -, rfl⟩, rfl⟩
      exact ⟨(g : G ⧸ H), rfl⟩
  rw [index_eq_card, Nat.card_congr (Equiv.ofBijective f hf), Nat.card_coe_set_eq]

/-- `|cl_K(x)| |C_K(x)| = |K|`, by counting the cosets of the centraliser. -/
lemma class_size (K : Subgroup G) (x : G) :
    (cl K x).ncard * Nat.card (centralizer {x} ⊓ K : Subgroup G) = Nat.card K := by
  have key : ∀ g k : K, (g : G) * x * (g : G)⁻¹ = k * x * (k : G)⁻¹ ↔
      (g : K ⧸ (centralizer {x}).subgroupOf K) = k := by
    intro g k
    rw [QuotientGroup.eq, mem_subgroupOf, mem_cent]
    simp only [coe_mul, coe_inv]
    constructor
    · intro e
      have : (g : G)⁻¹ * (k * x * (k : G)⁻¹) * k = x * ((g : G)⁻¹ * k) := by rw [← e]; group
      rw [← this]; group
    · intro e
      have : (g : G) * ((g : G)⁻¹ * k * x) * (k : G)⁻¹ = k * x * (k : G)⁻¹ := by group
      rw [← this, e]; group
  let f : K ⧸ (centralizer {x}).subgroupOf K → cl K x := Quotient.lift
    (fun g : K => (⟨g * x * (g : G)⁻¹, g, g.2, rfl⟩ : cl K x))
    fun g k h => Subtype.ext ((key g k).mpr (Quotient.sound h))
  have hf : Function.Bijective f := by
    constructor
    · intro a b
      induction a using QuotientGroup.induction_on with
      | H a =>
      induction b using QuotientGroup.induction_on with
      | H b => exact fun e => (key a b).mp (congrArg Subtype.val e)
    · rintro ⟨_, g, hg, rfl⟩
      exact ⟨((⟨g, hg⟩ : K) : K ⧸ (centralizer {x}).subgroupOf K), rfl⟩
  have : (cl K x).ncard = (centralizer {x}).relIndex K := by
    rw [relIndex, index_eq_card, Nat.card_congr (Equiv.ofBijective f hf), Nat.card_coe_set_eq]
  rw [this, relIndex_mul_card]

/-- Atom: `grp.actions.class-in-normal-subgroup-of-prime-index.proof-subgroup-times-centraliser-is-everything`. -/
theorem prime_index (H : Subgroup G) [H.Normal] {p : ℕ} (hp : p.Prime) (hi : H.index = p)
    {x : G} (_ : x ∈ H) :
    (centralizer {x} ⊓ H < centralizer {x} ↔ ∃ g, g ∉ H ∧ g * x = x * g) ∧
    (((∃ g, g ∉ H ∧ g * x = x * g) ∨ centralizer {x} ≤ H) ∧
      ¬ ((∃ g, g ∉ H ∧ g * x = x * g) ∧ centralizer {x} ≤ H)) ∧
    ((∃ g, g ∉ H ∧ g * x = x * g) →
      (∀ g : G, ∃ h ∈ H, ∃ c ∈ centralizer {x}, g = h * c) ∧
      (centralizer {x} ⊓ H).relIndex (centralizer {x}) = p ∧
      (Finite (centralizer {x} : Subgroup G) → Nat.card (centralizer {x} : Subgroup G) =
        p * Nat.card (centralizer {x} ⊓ H : Subgroup G)) ∧
      cl ⊤ x = cl H x) ∧
    (centralizer {x} ≤ H →
      centralizer {x} = centralizer {x} ⊓ H ∧
      (pieces H x).ncard = p ∧ ⋃₀ pieces H x = cl ⊤ x ∧ (pieces H x).PairwiseDisjoint id ∧
      (∀ A ∈ pieces H x, ∀ B ∈ pieces H x, Nonempty (A ≃ B)) ∧
      (Finite G → ∀ A ∈ pieces H x, p * A.ncard = (cl ⊤ x).ncard)) := by
  set C : Subgroup G := centralizer {x} with hCdef
  have out : (∃ g, g ∉ H ∧ g * x = x * g) ↔ ¬ C ≤ H := by
    rw [not_le_iff_exists_mem_notMem]
    exact ⟨fun ⟨g, a, b⟩ => ⟨g, mem_cent.mpr b, a⟩, fun ⟨g, a, b⟩ => ⟨g, b, mem_cent.mp a⟩⟩
  refine ⟨?_, ?_, fun ha => ?_, fun hb => ?_⟩
  · rw [out, inf_lt_left]
  · rw [out]
    exact ⟨(em (C ≤ H)).symm, fun h => h.1 h.2⟩
  · -- `HC` lies between `H` and `G`, and is not `H`
    have mul : H.relIndex (H ⊔ C) * (H ⊔ C).index = p := by
      rw [relIndex_mul_index le_sup_left, hi]
    have top : H ⊔ C = ⊤ := by
      rcases (Nat.dvd_prime hp).mp (Dvd.intro _ mul) with h | h
      · exact absurd (le_sup_right.trans (relIndex_eq_one.mp h)) (out.mp ha)
      · rw [h] at mul
        exact index_eq_one.mp (Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul, mul_one]))
    have prod : ∀ g : G, ∃ h ∈ H, ∃ c ∈ C, g = h * c := by
      intro g
      have m : g ∈ ((H ⊔ C : Subgroup G) : Set G) := by rw [top]; exact mem_top g
      rw [normal_mul] at m
      obtain ⟨h, hh, c, hc, e⟩ := Set.mem_mul.mp m
      exact ⟨h, hh, c, hc, e.symm⟩
    have idx : (C ⊓ H).relIndex C = p := by
      rw [inf_relIndex_left, ← relIndex_sup_left, top, relIndex_top_right, hi]
    refine ⟨prod, idx, fun _ => ?_, Set.Subset.antisymm ?_ (cl_subset H x)⟩
    · have := relIndex_mul_card (C ⊓ H) C
      rwa [idx, inf_eq_left.mpr (inf_le_left : C ⊓ H ≤ C), eq_comm] at this
    · rintro _ ⟨g, -, rfl⟩
      obtain ⟨h, hh, d, hd, rfl⟩ := prod g
      refine ⟨h, hh, ?_⟩
      have : d * x * d⁻¹ = x := by rw [mem_cent.mp hd]; group
      calc h * x * h⁻¹ = h * (d * x * d⁻¹) * h⁻¹ := by rw [this]
        _ = h * d * x * (h * d)⁻¹ := by group
  · have num : (pieces H x).ncard = p := by rw [pieces_ncard H x hb, hi]
    refine ⟨(inf_eq_left.mpr hb).symm, num, sUnion_pieces H x, disjoint_pieces H x,
      fun A hA B hB => ⟨(piece_equiv H x hA).some.symm.trans (piece_equiv H x hB).some⟩,
      fun _ A hA => ?_⟩
    rw [count_pieces H x, num, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_congr (piece_equiv H x hA).some]

/-- Atom: `grp.actions.class-in-normal-subgroup-of-prime-index.proof-compare-the-two-class-sizes`. -/
theorem prime_index_finite [Finite G] (H : Subgroup G) [H.Normal] {p : ℕ} (hp : p.Prime)
    (hi : H.index = p) {x : G} (_ : x ∈ H) :
    ((∃ g, g ∉ H ∧ g * x = x * g) →
      (∀ g : G, ∃ h ∈ H, ∃ c ∈ centralizer {x}, g = h * c) ∧
      (centralizer {x} ⊓ H).relIndex (centralizer {x}) = p ∧ cl ⊤ x = cl H x) ∧
    (¬ (∃ g, g ∉ H ∧ g * x = x * g) →
      centralizer {x} = centralizer {x} ⊓ H ∧
      (pieces H x).ncard = p ∧ ⋃₀ pieces H x = cl ⊤ x ∧ (pieces H x).PairwiseDisjoint id ∧
      ∀ A ∈ pieces H x, ∀ B ∈ pieces H x, A.ncard = B.ncard) := by
  set C : Subgroup G := centralizer {x} with hCdef
  have cG : Nat.card G = p * Nat.card H := by rw [← hi, index_mul_card]
  have sG : (cl ⊤ x).ncard * Nat.card C = Nat.card G := by
    have := class_size (⊤ : Subgroup G) x
    rwa [inf_top_eq, card_top] at this
  have sH : (cl H x).ncard * Nat.card (C ⊓ H : Subgroup G) = Nat.card H := class_size H x
  have posH : 0 < Nat.card H := Nat.card_pos
  have posI : 0 < Nat.card (C ⊓ H : Subgroup G) := Nat.card_pos
  constructor
  · rintro ⟨c, hcH, hc⟩
    -- the order of `HC` is a multiple of `|H|`, divides `p|H|` and is not `|H|`
    obtain ⟨r, hr⟩ : Nat.card H ∣ Nat.card (H ⊔ C : Subgroup G) := card_dvd_of_le le_sup_left
    have rp : r ∣ p := by
      have := card_subgroup_dvd_card (H ⊔ C)
      rw [hr, cG, mul_comm p] at this
      exact Nat.dvd_of_mul_dvd_mul_left posH this
    have r1 : r ≠ 1 := by
      rintro rfl
      have e : H = H ⊔ C := eq_of_le_of_card_ge le_sup_left (by rw [hr, mul_one])
      exact hcH (e ▸ mem_sup_right (mem_cent.mpr hc))
    have cK : Nat.card (H ⊔ C : Subgroup G) = p * Nat.card H := by
      rw [hr, ((Nat.dvd_prime hp).mp rp).resolve_left r1, mul_comm]
    have top : H ⊔ C = ⊤ := eq_top_of_card_eq _ (by rw [cK, cG])
    -- the product formula
    have cC : Nat.card C = p * Nat.card (C ⊓ H : Subgroup G) := by
      have := SharedA01.card_sup_mul_card_inf H C
      rw [cK, inf_comm] at this
      refine Nat.eq_of_mul_eq_mul_left posH ?_
      rw [← this]
      ring
    refine ⟨fun g => ?_, ?_, ?_⟩
    · have m : g ∈ ((H ⊔ C : Subgroup G) : Set G) := by rw [top]; exact mem_top g
      rw [normal_mul] at m
      obtain ⟨h, hh, c, hc, e⟩ := Set.mem_mul.mp m
      exact ⟨h, hh, c, hc, e.symm⟩
    · have := relIndex_mul_card (C ⊓ H) C
      rw [inf_eq_left.mpr (inf_le_left : C ⊓ H ≤ C), cC] at this
      exact Nat.eq_of_mul_eq_mul_right posI this
    · refine (Set.eq_of_subset_of_ncard_le (cl_subset H x) (le_of_eq ?_)).symm
      refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hp.pos posI) ?_
      rw [← cC, sG, cG, ← sH, cC]
      ring
  · intro hb
    have hC : C ≤ H := fun c hc => by
      by_contra h
      exact hb ⟨c, h, mem_cent.mp hc⟩
    have eC : C ⊓ H = C := inf_eq_left.mpr hC
    rw [eC] at sH posI
    have ratio : (cl ⊤ x).ncard = p * (cl H x).ncard := by
      refine Nat.eq_of_mul_eq_mul_right posI ?_
      rw [sG, cG, ← sH]
      ring
    have same : ∀ A ∈ pieces H x, A.ncard = (cl H x).ncard := fun A hA => by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact (Nat.card_congr (piece_equiv H x hA).some).symm
    have posc : 0 < (cl H x).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, self_mem H x⟩
    refine ⟨eC.symm, Nat.eq_of_mul_eq_mul_right posc ?_, sUnion_pieces H x, disjoint_pieces H x,
      fun A hA B hB => (same A hA).trans (same B hB).symm⟩
    rw [← count_pieces, ratio]

end Arche.Lessons.Catalogue.Actions.PrimeIndexClasses
