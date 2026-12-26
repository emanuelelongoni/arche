import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Zorn
import Mathlib.Tactic

/-!
# Joins of subgroups, subgroups maximal with a property, and maps between quotients

Products of subgroups are products of subsets of `G`; `⨆ i, H i` and `H ⊔ K` are suprema in the
lattice of subgroups.
-/

namespace Arche.Lessons.GroupProofs.Order.JoinsAndMaximalSubgroups

open Subgroup
open scoped Pointwise

universe u v
variable {G : Type u} [Group G]

/-! ## Joins from the inside -/

/-- The finite products of elements of the members of a family form a subgroup. -/
def words {I : Type v} (H : I → Subgroup G) : Subgroup G where
  carrier := {x | ∃ l : List G, (∀ y ∈ l, ∃ i, y ∈ H i) ∧ l.prod = x}
  one_mem' := ⟨[], by simp, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨l, hl, rfl⟩ ⟨l', hl', rfl⟩
    refine ⟨l ++ l', fun y hy => ?_, List.prod_append⟩
    exact (List.mem_append.mp hy).elim (hl y) (hl' y)
  inv_mem' := by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨(l.map fun y => y⁻¹).reverse, fun y hy => ?_, (List.prod_inv_reverse l).symm⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
    obtain ⟨i, hi⟩ := hl z hz
    exact ⟨i, (H i).inv_mem hi⟩

/-- Statement 1. -/
lemma mem_join {I : Type v} (H : I → Subgroup G) (x : G) :
    x ∈ ⨆ i, H i ↔ ∃ l : List G, (∀ y ∈ l, ∃ i, y ∈ H i) ∧ l.prod = x := by
  have eq : ⨆ i, H i = words H := by
    refine le_antisymm (iSup_le fun i y hy => ⟨[y], ?_, List.prod_singleton⟩) ?_
    · intro z hz
      exact ⟨i, List.mem_singleton.mp hz ▸ hy⟩
    · rintro _ ⟨l, hl, rfl⟩
      refine Subgroup.list_prod_mem _ fun y hy => ?_
      obtain ⟨i, hi⟩ := hl y hy
      exact (le_iSup H i) hi
  rw [eq]
  rfl

/-- The alternating product `h₁k₁h₂k₂⋯hₙkₙ` of a list of pairs `(hⱼ, kⱼ)`. -/
def alternating {H K : Subgroup G} (l : List (H × K)) : G :=
  (l.map fun p => (p.1 : G) * (p.2 : G)).prod

lemma alternating_cons {H K : Subgroup G} (p : H × K) (l : List (H × K)) :
    alternating (p :: l) = p.1 * p.2 * alternating l := List.prod_cons

/-- Statement 2: a word in `H ∪ K` is read from its last factor to its first, each factor being
multiplied into the block it belongs to, or opening a new block. -/
lemma mem_join_two (H K : Subgroup G) (x : G) :
    x ∈ H ⊔ K ↔ ∃ l : List (H × K), l ≠ [] ∧ alternating l = x := by
  constructor
  · intro hx
    rw [sup_eq_iSup, mem_join] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    induction w with
    | nil => exact ⟨[(1, 1)], by simp, by simp [alternating]⟩
    | cons y w ih =>
      obtain ⟨l, ne, hl⟩ := ih fun z hz => hw z (List.mem_cons_of_mem y hz)
      obtain ⟨p, l, rfl⟩ := List.exists_cons_of_ne_nil ne
      rw [List.prod_cons, ← hl]
      obtain ⟨b, hb⟩ := hw y List.mem_cons_self
      cases b with
      | true =>
        refine ⟨(⟨y, hb⟩ * p.1, p.2) :: l, by simp, ?_⟩
        rw [alternating_cons, alternating_cons, coe_mul]
        simp only [mul_assoc]
      | false =>
        refine ⟨(1, ⟨y, hb⟩) :: p :: l, by simp, ?_⟩
        rw [alternating_cons, coe_one, one_mul]
  · rintro ⟨l, -, rfl⟩
    refine Subgroup.list_prod_mem _ fun y hy => ?_
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
    exact mul_mem ((le_sup_left : H ≤ H ⊔ K) p.1.2) ((le_sup_right : K ≤ H ⊔ K) p.2.2)

lemma product_subset (H K : Subgroup G) : (H : Set G) * K ⊆ (H ⊔ K : Subgroup G) := by
  rintro _ ⟨h, hh, k, hk, rfl⟩
  exact mul_mem ((le_sup_left : H ≤ H ⊔ K) hh) ((le_sup_right : K ≤ H ⊔ K) hk)

/-- If `HK = KH`, an alternating product collapses to a single `hk`, by induction on its length. -/
lemma collapse {H K : Subgroup G} (perm : (H : Set G) * K = (K : Set G) * H) (n : ℕ) :
    ∀ (p : H × K) (l : List (H × K)), l.length = n → alternating (p :: l) ∈ (H : Set G) * K := by
  induction n with
  | zero =>
    intro p l hl
    obtain rfl := List.length_eq_zero_iff.mp hl
    refine ⟨p.1, p.1.2, p.2, p.2.2, ?_⟩
    simp [alternating]
  | succ n ih =>
    rintro p (_ | ⟨q, l⟩) hl
    · simp at hl
    · have mid : (p.2 : G) * q.1 ∈ (H : Set G) * K := by
        rw [perm]
        exact ⟨p.2, p.2.2, q.1, q.1.2, rfl⟩
      obtain ⟨h', hh', k', hk', e⟩ := mid
      have shorter := ih (p.1 * ⟨h', hh'⟩, ⟨k', hk'⟩ * q.2) l (by simpa using hl)
      have same : alternating (p :: q :: l) =
          alternating ((p.1 * ⟨h', hh'⟩, ⟨k', hk'⟩ * q.2) :: l) := by
        simp only [alternating_cons, coe_mul]
        calc (p.1 : G) * p.2 * (q.1 * q.2 * alternating l)
            = p.1 * (p.2 * q.1) * q.2 * alternating l := by simp only [mul_assoc]
          _ = p.1 * (h' * k') * q.2 * alternating l := by rw [← show h' * k' = _ from e]
          _ = p.1 * h' * (k' * q.2) * alternating l := by simp only [mul_assoc]
      rw [same]
      exact shorter

/-- Statement 3, the criterion. -/
lemma join_eq_product_iff (H K : Subgroup G) :
    ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * K ↔ (H : Set G) * K = (K : Set G) * H := by
  constructor
  · intro e
    have inverse : ((H : Set G) * K)⁻¹ = (K : Set G) * H := by
      rw [mul_inv_rev, inv_coe_set, inv_coe_set]
    rw [← inverse, ← e, inv_coe_set]
  · intro perm
    refine Set.Subset.antisymm (fun x hx => ?_) (product_subset H K)
    obtain ⟨l, ne, rfl⟩ := (mem_join_two H K x).mp hx
    obtain ⟨p, l, rfl⟩ := List.exists_cons_of_ne_nil ne
    exact collapse perm l.length p l rfl

/-- The cited count of `HK`: the pairs with a given product correspond to the elements of `H ∩ K`. -/
lemma product_formula (H K : Subgroup G) :
    Nat.card ((H : Set G) * K : Set G) * Nat.card (H ⊓ K : Subgroup G) =
      Nat.card H * Nat.card K := by
  have rep (x : ((H : Set G) * K : Set G)) : ∃ p : H × K, (p.1 : G) * p.2 = x := by
    obtain ⟨h, hh, k, hk, e⟩ := x.2
    exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), e⟩
  choose r hr using rep
  let φ : ((H : Set G) * K : Set G) × (H ⊓ K : Subgroup G) → H × K := fun q =>
    ((r q.1).1 * ⟨q.2, q.2.2.1⟩, ⟨q.2, q.2.2.2⟩⁻¹ * (r q.1).2)
  have total (q) : ((φ q).1 : G) * (φ q).2 = q.1 := by
    rw [← hr q.1]
    simp only [φ, coe_mul, coe_inv]
    group
  have bij : Function.Bijective φ := by
    constructor
    · rintro ⟨x, t⟩ ⟨y, s⟩ e
      have xy : x = y := Subtype.ext (by rw [← total (x, t), e, total (y, s)])
      subst xy
      have ts := congrArg (fun p : H × K => (p.1 : G)) e
      simp only [φ, coe_mul, mul_right_inj] at ts
      rw [Subtype.ext ts]
    · rintro ⟨h, k⟩
      let x : ((H : Set G) * K : Set G) := ⟨h * k, h, h.2, k, k.2, rfl⟩
      have e : ((r x).1 : G) * (r x).2 = h * k := hr x
      have e' : ((r x).1 : G)⁻¹ * h = (r x).2 * (k : G)⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_inv_cancel_right]
      have tK : ((r x).1 : G)⁻¹ * h ∈ K := e' ▸ K.mul_mem (r x).2.2 (K.inv_mem k.2)
      have tH : ((r x).1 : G)⁻¹ * h ∈ H := H.mul_mem (H.inv_mem (r x).1.2) h.2
      refine ⟨(x, ⟨_, tH, tK⟩), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · simp [φ]
      · simp only [φ, coe_mul, coe_inv]
        rw [e']
        group
  rw [← Nat.card_prod, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective φ bij)

/-- Statement 4: if `hKh⁻¹ = K` for every `h ∈ H`, then `HK = KH`. -/
lemma permute_of_normalises {H K : Subgroup G}
    (norm : ∀ h ∈ H, (fun k => h * k * h⁻¹) '' (K : Set G) = K) :
    (H : Set G) * K = (K : Set G) * H := by
  have conj (h : G) (hh : h ∈ H) (k : G) (hk : k ∈ K) : h * k * h⁻¹ ∈ K := by
    have : h * k * h⁻¹ ∈ (K : Set G) := norm h hh ▸ ⟨k, hk, rfl⟩
    exact this
  ext x
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact ⟨h * k * h⁻¹, conj h hh k hk, h, hh, by group⟩
  · rintro ⟨k, hk, h, hh, rfl⟩
    refine ⟨h, hh, h⁻¹ * k * h, ?_, by group⟩
    simpa using conj h⁻¹ (H.inv_mem hh) k hk

lemma normalises_of_normal (H : Subgroup G) {K : Subgroup G} (hK : K.Normal) :
    ∀ h ∈ H, (fun k => h * k * h⁻¹) '' (K : Set G) = K := by
  refine fun h _ => Set.Subset.antisymm ?_ fun k hk => ⟨h⁻¹ * k * h, ?_, by group⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact hK.conj_mem k hk h
  · simpa using hK.conj_mem k hk h⁻¹

/-- Statement 5: the union of a directed family is a subgroup, and it is the join. -/
lemma directed_union {I : Type v} [Nonempty I] (H : I → Subgroup G)
    (dir : ∀ i j, ∃ k, H i ≤ H k ∧ H j ≤ H k) :
    ∃ U : Subgroup G, (U : Set G) = ⋃ i, (H i : Set G) ∧ U = ⨆ i, H i := by
  have quotient {x y : G} (hx : x ∈ ⋃ i, (H i : Set G)) (hy : y ∈ ⋃ i, (H i : Set G)) :
      x * y⁻¹ ∈ ⋃ i, (H i : Set G) := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    obtain ⟨k, ik, jk⟩ := dir i j
    exact Set.mem_iUnion.mpr ⟨k, (H k).mul_mem (ik hi) ((H k).inv_mem (jk hj))⟩
  have one : (1 : G) ∈ ⋃ i, (H i : Set G) :=
    Set.mem_iUnion.mpr ⟨Classical.arbitrary I, one_mem _⟩
  have inv {y : G} (hy : y ∈ ⋃ i, (H i : Set G)) : y⁻¹ ∈ ⋃ i, (H i : Set G) := by
    simpa using quotient one hy
  let U : Subgroup G :=
    { carrier := ⋃ i, (H i : Set G)
      one_mem' := one
      mul_mem' := fun {x y} hx hy => by simpa using quotient hx (inv hy)
      inv_mem' := inv }
  refine ⟨U, rfl, le_antisymm (fun x hx => ?_) (iSup_le fun i x hx => Set.mem_iUnion.mpr ⟨i, hx⟩)⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact (le_iSup H i) hi

/-- A non-empty chain of subgroups is directed. -/
lemma chain_directed {𝒞 : Set (Subgroup G)} (chain : ∀ H ∈ 𝒞, ∀ K ∈ 𝒞, H ≤ K ∨ K ≤ H) :
    ∀ i j : 𝒞, ∃ k : 𝒞, (i : Subgroup G) ≤ k ∧ (j : Subgroup G) ≤ k := fun i j =>
  (chain i i.2 j j.2).elim (fun h => ⟨j, h, le_rfl⟩) fun h => ⟨i, le_rfl, h⟩

/-- `grp.order.join-of-subgroups.proof-alternating-words-collapse`: the join is the set of words;
words in `H` and `K` are grouped into alternating blocks; if `HK = KH`, an alternating word collapses
to one `hk` by induction on its length. -/
theorem join_of_subgroups (G : Type u) [Group G] :
    -- 1
    (∀ (I : Type v) (H : I → Subgroup G) (x : G),
      x ∈ ⨆ i, H i ↔ ∃ l : List G, (∀ y ∈ l, ∃ i, y ∈ H i) ∧ l.prod = x) ∧
    -- 2
    (∀ (H K : Subgroup G) (x : G), x ∈ H ⊔ K ↔
      ∃ l : List (H × K), l ≠ [] ∧ (l.map fun p => (p.1 : G) * (p.2 : G)).prod = x) ∧
    -- 3
    (∀ H K : Subgroup G,
      (((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * K ↔ (H : Set G) * K = (K : Set G) * H) ∧
      ((H : Set G) * K = (K : Set G) * H → Finite H → Finite K →
        Finite (H ⊔ K : Subgroup G) ∧ (Nat.card (H ⊔ K : Subgroup G) : ℚ) =
          Nat.card H * Nat.card K / Nat.card (H ⊓ K : Subgroup G))) ∧
    -- 4
    (∀ H K : Subgroup G, (∀ h ∈ H, (fun k => h * k * h⁻¹) '' (K : Set G) = K) →
      (H : Set G) * K = (K : Set G) * H ∧ ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * K) ∧
    (∀ H K : Subgroup G, H.Normal ∨ K.Normal →
      ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * K) ∧
    -- 5
    (∀ (I : Type v) (H : I → Subgroup G), Nonempty I → (∀ i j, ∃ k, H i ≤ H k ∧ H j ≤ H k) →
      ∃ U : Subgroup G, (U : Set G) = ⋃ i, (H i : Set G) ∧ U = ⨆ i, H i) ∧
    (∀ 𝒞 : Set (Subgroup G), 𝒞.Nonempty → (∀ H ∈ 𝒞, ∀ K ∈ 𝒞, H ≤ K ∨ K ≤ H) →
      ∀ i j : 𝒞, ∃ k : 𝒞, (i : Subgroup G) ≤ k ∧ (j : Subgroup G) ≤ k) := by
  refine ⟨fun I H => mem_join H, mem_join_two, fun H K => ⟨join_eq_product_iff H K, ?_⟩,
    fun H K norm => ?_, fun H K => ?_, fun I H _ dir => directed_union H dir,
    fun 𝒞 _ chain => chain_directed chain⟩
  · intro perm _ _
    have e := (join_eq_product_iff H K).mpr perm
    have fin : ((H ⊔ K : Subgroup G) : Set G).Finite :=
      e ▸ (Set.toFinite (H : Set G)).mul (Set.toFinite (K : Set G))
    have : Finite (H ⊓ K : Subgroup G) :=
      Finite.of_injective _ (inclusion_injective (inf_le_left : H ⊓ K ≤ H))
    have pos : (Nat.card (H ⊓ K : Subgroup G) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    refine ⟨fin.to_subtype, ?_⟩
    have same : Nat.card (H ⊔ K : Subgroup G) = Nat.card ((H : Set G) * K : Set G) := by
      change Nat.card ((H ⊔ K : Subgroup G) : Set G) = _
      rw [e]
    rw [eq_div_iff pos, same]
    exact_mod_cast product_formula H K
  · have perm := permute_of_normalises norm
    exact ⟨perm, (join_eq_product_iff H K).mpr perm⟩
  · rintro (hH | hK)
    · exact (join_eq_product_iff H K).mpr (permute_of_normalises (normalises_of_normal K hH)).symm
    · exact (join_eq_product_iff H K).mpr (permute_of_normalises (normalises_of_normal H hK))

/-! ## Properties that pass to unions of chains -/

/-- A set of subgroups that is a chain: non-empty, any two members comparable. -/
def Chain (𝒞 : Set (Subgroup G)) : Prop :=
  𝒞.Nonempty ∧ ∀ H ∈ 𝒞, ∀ K ∈ 𝒞, H ≤ K ∨ K ≤ H

/-- `Φ` passes to unions of chains: the union of a chain of subgroups with `Φ` (a subgroup `U`) has
`Φ`. -/
def PassesToUnions (Φ : Subgroup G → Prop) : Prop :=
  ∀ 𝒞 : Set (Subgroup G), Chain 𝒞 → (∀ H ∈ 𝒞, Φ H) →
    ∀ U : Subgroup G, (U : Set G) = ⋃ H ∈ 𝒞, (H : Set G) → Φ U

/-- `M` is maximal with respect to `Φ`. -/
def MaximalFor (Φ : Subgroup G → Prop) (M : Subgroup G) : Prop :=
  Φ M ∧ ∀ N, Φ N → ¬ M < N

/-- The union of a chain of subgroups is a subgroup. -/
lemma chain_union {𝒞 : Set (Subgroup G)} (h : Chain 𝒞) :
    ∃ U : Subgroup G, (U : Set G) = ⋃ H ∈ 𝒞, (H : Set G) := by
  have : Nonempty 𝒞 := h.1.to_subtype
  obtain ⟨U, hU, -⟩ := directed_union (fun H : 𝒞 => (H : Subgroup G)) (chain_directed h.2)
  exact ⟨U, hU.trans (Set.biUnion_eq_iUnion 𝒞 fun H _ => (H : Set G)).symm⟩

/-- The general theorem, by Zorn's lemma for families of sets. -/
lemma exists_maximal {Φ : Subgroup G → Prop} (pass : PassesToUnions Φ) (A : Subgroup G)
    (hA : Φ A) : ∃ M, A ≤ M ∧ MaximalFor Φ M := by
  let F : Set (Set G) := {S | ∃ H : Subgroup G, Φ H ∧ (H : Set G) = S}
  obtain ⟨S, AS, ⟨M, hM, rfl⟩, top⟩ := zorn_subset_nonempty F (by
    intro c cF chain ne
    let 𝒞 : Set (Subgroup G) := {H | (H : Set G) ∈ c}
    have h𝒞 : Chain 𝒞 := by
      constructor
      · obtain ⟨S, hS⟩ := ne
        obtain ⟨H, -, rfl⟩ := cF hS
        exact ⟨H, hS⟩
      · exact fun H hH K hK => chain.total hH hK
    have Φ𝒞 : ∀ H ∈ 𝒞, Φ H := by
      intro H hH
      obtain ⟨K, hK, e⟩ := cF hH
      exact SetLike.coe_injective e ▸ hK
    obtain ⟨U, hU⟩ := chain_union h𝒞
    refine ⟨U, ⟨U, pass 𝒞 h𝒞 Φ𝒞 U hU, rfl⟩, fun S hS => ?_⟩
    obtain ⟨H, -, rfl⟩ := cF hS
    rw [hU]
    exact Set.subset_biUnion_of_mem (u := fun H : Subgroup G => (H : Set G)) (show H ∈ 𝒞 from hS))
    (A : Set G) ⟨A, hA, rfl⟩
  exact ⟨M, AS, hM, fun N hN lt => lt.not_ge (top ⟨N, hN, rfl⟩ lt.le)⟩

/-- (a) -/
def Abelian (H : Subgroup G) : Prop := ∀ x ∈ H, ∀ y ∈ H, x * y = y * x
/-- (b) every element has order a power of `p` (so none has infinite order). -/
def PSubgroup (p : ℕ) (H : Subgroup G) : Prop := ∀ x ∈ H, ∃ k : ℕ, orderOf x = p ^ k

/-- `grp.order.inductive-properties-of-subgroups.proof-zorn-on-subgroups-with-the-property`: Zorn's
lemma on the family of subgroups with the property; each of the four properties is a condition on one
or two elements, which lie in one member of the chain. -/
theorem inductive_properties_of_subgroups (G : Type u) [Group G] :
    (∀ Φ : Subgroup G → Prop, PassesToUnions Φ →
      ∀ A : Subgroup G, Φ A → ∃ M, A ≤ M ∧ MaximalFor Φ M) ∧
    (PassesToUnions (Abelian (G := G)) ∧
      (∀ p : ℕ, p.Prime → PassesToUnions (PSubgroup (G := G) p)) ∧
      (∀ x : G, PassesToUnions fun H : Subgroup G => x ∉ H) ∧
      (∀ K : Subgroup G, PassesToUnions fun H : Subgroup G => (H : Set G) ∩ K = {1})) ∧
    ((∀ A : Subgroup G, Abelian A → ∃ M, A ≤ M ∧ MaximalFor Abelian M) ∧
      (∀ p : ℕ, p.Prime → ∀ A : Subgroup G, PSubgroup p A →
        ∃ M, A ≤ M ∧ MaximalFor (PSubgroup p) M) ∧
      (∀ (x : G) (A : Subgroup G), x ∉ A → ∃ M, A ≤ M ∧ MaximalFor (fun H : Subgroup G => x ∉ H) M) ∧
      (∀ K A : Subgroup G, (A : Set G) ∩ K = {1} →
        ∃ M, A ≤ M ∧ MaximalFor (fun H : Subgroup G => (H : Set G) ∩ K = {1}) M)) := by
  have member {𝒞 : Set (Subgroup G)} {U : Subgroup G} (hU : (U : Set G) = ⋃ H ∈ 𝒞, (H : Set G))
      {x : G} : x ∈ U ↔ ∃ H ∈ 𝒞, x ∈ H := by
    rw [← SetLike.mem_coe, hU]
    simp
  have a : PassesToUnions (Abelian (G := G)) := by
    intro 𝒞 h𝒞 all U hU x hx y hy
    obtain ⟨H, hH, xH⟩ := (member hU).mp hx
    obtain ⟨K, hK, yK⟩ := (member hU).mp hy
    rcases h𝒞.2 H hH K hK with le | le
    · exact all K hK x (le xH) y yK
    · exact all H hH x xH y (le yK)
  have b (p : ℕ) : PassesToUnions (PSubgroup (G := G) p) := by
    intro 𝒞 _ all U hU x hx
    obtain ⟨H, hH, xH⟩ := (member hU).mp hx
    exact all H hH x xH
  have c (x : G) : PassesToUnions fun H : Subgroup G => x ∉ H := by
    intro 𝒞 _ all U hU hx
    obtain ⟨H, hH, xH⟩ := (member hU).mp hx
    exact all H hH xH
  have d (K : Subgroup G) : PassesToUnions fun H : Subgroup G => (H : Set G) ∩ K = {1} := by
    intro 𝒞 h𝒞 all U hU
    calc (U : Set G) ∩ K = ⋃ H ∈ 𝒞, ((H : Set G) ∩ K) := by rw [hU, Set.iUnion₂_inter]
      _ = ⋃ H ∈ 𝒞, {1} := Set.iUnion₂_congr all
      _ = {1} := Set.biUnion_const h𝒞.1 _
  exact ⟨fun Φ pass => exists_maximal pass, ⟨a, fun p _ => b p, c, d⟩,
    exists_maximal a, fun p _ => exists_maximal (b p), fun x => exists_maximal (c x),
    fun K => exists_maximal (d K)⟩

/-! ## Maps between quotients -/

/-- The cited theorem on maps on classes: `F` factors through `X/∼` if and only if it is constant on
the classes, and then in one way only. -/
lemma map_on_classes {X : Type u} {Z : Type v} (r : Setoid X) (F : X → Z) :
    ((∃ g : Quotient r → Z, ∀ x, g (Quotient.mk r x) = F x) ↔ ∀ x x', r x x' → F x = F x') ∧
    ∀ g g' : Quotient r → Z, (∀ x, g (Quotient.mk r x) = F x) →
      (∀ x, g' (Quotient.mk r x) = F x) → g = g' := by
  refine ⟨⟨fun ⟨g, hg⟩ x x' h => ?_, fun h => ⟨Quotient.lift F h, fun _ => rfl⟩⟩,
    fun g g' hg hg' => funext fun q => ?_⟩
  · rw [← hg x, ← hg x', show Quotient.mk r x = Quotient.mk r x' from Quotient.sound h]
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rw [hg, hg']

/-- The first theorem, by composing `f` with the projection of `Y` and factoring. -/
lemma compose_then_factor {X : Type u} {Y : Type v} (r : Setoid X) (s : Setoid Y) (f : X → Y) :
    ((∃ g : Quotient r → Quotient s, ∀ x, g (Quotient.mk r x) = Quotient.mk s (f x)) ↔
      ∀ x x', r x x' → s (f x) (f x')) ∧
    ∀ g g' : Quotient r → Quotient s, (∀ x, g (Quotient.mk r x) = Quotient.mk s (f x)) →
      (∀ x, g' (Quotient.mk r x) = Quotient.mk s (f x)) → g = g' := by
  obtain ⟨ex, uniq⟩ := map_on_classes r fun x => Quotient.mk s (f x)
  exact ⟨ex.trans (forall₃_congr fun _ _ _ => Quotient.eq), uniq⟩

/-- `grp.order.map-between-quotients.proof-compose-then-factor`: a map between the quotients is a
factor of the composite `X → Y → Y/≈`; for groups the condition on representatives `g`, `gn` becomes
`f n ∈ M`, and `g = 1` gives the converse. -/
theorem map_between_quotients :
    (∀ (X : Type u) (Y : Type v) (r : Setoid X) (s : Setoid Y) (f : X → Y),
      ((∃ g : Quotient r → Quotient s, ∀ x, g (Quotient.mk r x) = Quotient.mk s (f x)) ↔
        ∀ x x', r x x' → s (f x) (f x')) ∧
      ∀ g g' : Quotient r → Quotient s, (∀ x, g (Quotient.mk r x) = Quotient.mk s (f x)) →
        (∀ x, g' (Quotient.mk r x) = Quotient.mk s (f x)) → g = g') ∧
    (∀ (G : Type u) (K : Type v) [Group G] [Group K] (f : G →* K) (N : Subgroup G)
        (M : Subgroup K),
      ((∃ φ : G ⧸ N → K ⧸ M, ∀ g : G, φ g = (f g : K ⧸ M)) ↔
        f '' (N : Set G) ⊆ (M : Set K)) ∧
      (∀ [N.Normal] [M.Normal] (φ : G ⧸ N → K ⧸ M), (∀ g : G, φ g = (f g : K ⧸ M)) →
        ∀ a b : G ⧸ N, φ (a * b) = φ a * φ b)) := by
  refine ⟨fun X Y r s f => compose_then_factor r s f, fun G K _ _ f N M => ⟨?_, ?_⟩⟩
  · have key := (compose_then_factor (QuotientGroup.leftRel N) (QuotientGroup.leftRel M) f).1
    refine Iff.trans key ⟨?_, fun h x x' hx => ?_⟩
    · rintro h _ ⟨n, hn, rfl⟩
      have := QuotientGroup.leftRel_apply.mp
        (h 1 n (QuotientGroup.leftRel_apply.mpr (by simpa using hn)))
      simpa using this
    · -- `x' = x n` with `n ∈ N`, and `f (x n) = f x · f n`
      have hn : x⁻¹ * x' ∈ N := QuotientGroup.leftRel_apply.mp hx
      refine QuotientGroup.leftRel_apply.mpr ?_
      have e : f x' = f x * f (x⁻¹ * x') := by rw [← map_mul, mul_inv_cancel_left]
      rw [e, inv_mul_cancel_left]
      exact h ⟨_, hn, rfl⟩
  · intro _ _ φ hφ a b
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, hφ, hφ, hφ, map_mul, QuotientGroup.mk_mul]

end Arche.Lessons.GroupProofs.Order.JoinsAndMaximalSubgroups
