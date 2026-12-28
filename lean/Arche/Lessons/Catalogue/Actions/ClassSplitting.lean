import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic

/-! How a conjugacy class of a group breaks up into classes of a normal subgroup: the group acts on
the pieces. -/

namespace Arche.Lessons.Catalogue.Actions.ClassSplitting

open MulAction

variable {G : Type*} [Group G]

/-- The class of `x` in `G`. -/
def clG (x : G) : Set G := {z | ∃ g : G, g * x * g⁻¹ = z}

/-- The class of `y` under conjugation by the elements of `N`. -/
def clN (N : Subgroup G) (y : G) : Set G := {z | ∃ n ∈ N, n * y * n⁻¹ = z}

/-- The set `Π` of the classes of `N` contained in the class of `x` in `G`. -/
def Pieces (N : Subgroup G) (x : G) : Type _ :=
  {K : Set G // (∃ y ∈ N, K = clN N y) ∧ K ⊆ clG x}

/-- The set `gKg⁻¹`. -/
def conj (g : G) (K : Set G) : Set G := (fun z => g * z * g⁻¹) '' K

theorem self_mem (N : Subgroup G) (y : G) : y ∈ clN N y := ⟨1, N.one_mem, by group⟩

/-- Two classes of `N` that share an element are equal. -/
theorem clN_eq {N : Subgroup G} {y z : G} (h : z ∈ clN N y) : clN N z = clN N y := by
  obtain ⟨n, hn, rfl⟩ := h
  ext w
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m * n, N.mul_mem hm hn, by group⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m * n⁻¹, N.mul_mem hm (N.inv_mem hn), by group⟩

/-- The class under `N` of a conjugate of `x` stays inside the class of `x` in `G`. -/
theorem clN_subset (N : Subgroup G) {x y : G} (hy : y ∈ clG x) : clN N y ⊆ clG x := by
  obtain ⟨g, rfl⟩ := hy
  rintro _ ⟨n, -, rfl⟩
  exact ⟨n * g, by group⟩

/-- `g cl_N(y) g⁻¹ = cl_N(g y g⁻¹)`, because `gNg⁻¹ = N`. -/
theorem conj_clN {N : Subgroup G} (hN : N.Normal) (g y : G) :
    conj g (clN N y) = clN N (g * y * g⁻¹) := by
  ext z
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨g * n * g⁻¹, hN.conj_mem n hn g, by group⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨g⁻¹ * n * g * y * (g⁻¹ * n * g)⁻¹,
      ⟨_, by simpa using hN.conj_mem n hn g⁻¹, rfl⟩, by group⟩

/-- `G` acts on `Π` by `g · K = gKg⁻¹`. -/
instance act (N : Subgroup G) [hN : N.Normal] (x : G) : MulAction G (Pieces N x) where
  smul g K := ⟨conj g K.1, by
    obtain ⟨⟨y, hy, e⟩, hs⟩ := K.2
    refine ⟨⟨g * y * g⁻¹, hN.conj_mem y hy g, by rw [e, conj_clN hN]⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨k, rfl⟩ := hs hz
    exact ⟨g * k, by group⟩⟩
  one_smul K := Subtype.ext (by
    show conj 1 K.1 = K.1
    simp [conj])
  mul_smul g h K := Subtype.ext (by
    show conj (g * h) K.1 = conj g (conj h K.1)
    rw [conj, conj, conj, Set.image_image]
    refine Set.image_congr fun z _ => ?_
    group)

/-- The piece containing the conjugate `y` of `x`. -/
def piece (N : Subgroup G) [hN : N.Normal] {x : G} (hx : x ∈ N) (y : G) (hy : y ∈ clG x) :
    Pieces N x :=
  ⟨clN N y, ⟨y, by obtain ⟨g, rfl⟩ := hy; exact hN.conj_mem x hx g, rfl⟩, clN_subset N hy⟩

theorem self_memG (x : G) : x ∈ clG x := ⟨1, by group⟩

/-- Every piece is `g · cl_N(x)` for some `g`. -/
theorem exists_smul_base (N : Subgroup G) [hN : N.Normal] {x : G} (hx : x ∈ N) (K : Pieces N x) :
    ∃ g : G, g • piece N hx x (self_memG x) = K := by
  obtain ⟨⟨y, -, e⟩, hs⟩ := K.2
  obtain ⟨g, hg⟩ := hs (e ▸ self_mem N y)
  refine ⟨g, Subtype.ext ?_⟩
  show conj g (clN N x) = K.1
  rw [conj_clN hN, hg, e]

theorem smul_base_iff (N : Subgroup G) [N.Normal] {x : G} (hx : x ∈ N) (g : G) :
    g • piece N hx x (self_memG x) = piece N hx x (self_memG x) ↔
      conj g (clN N x) = clN N x :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- The stabiliser of `cl_N(x)` is `N C_G(x)`. -/
theorem stabiliser_base (N : Subgroup G) [hN : N.Normal] {x : G} (hx : x ∈ N) :
    stabilizer G (piece N hx x (self_memG x)) = N ⊔ Subgroup.centralizer {x} := by
  ext g
  have h1 : g ∈ stabilizer G (piece N hx x (self_memG x)) ↔ g * x * g⁻¹ ∈ clN N x := by
    rw [mem_stabilizer_iff, smul_base_iff, conj_clN hN]
    exact ⟨fun h => h ▸ self_mem N _, clN_eq⟩
  rw [h1, ← SetLike.mem_coe, Subgroup.normal_mul, Set.mem_mul]
  constructor
  · rintro ⟨n, hn, e⟩
    refine ⟨n, hn, n⁻¹ * g, ?_, by group⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
    calc n⁻¹ * g * x = n⁻¹ * (g * x * g⁻¹) * g := by group
      _ = n⁻¹ * (n * x * n⁻¹) * g := by rw [e]
      _ = x * (n⁻¹ * g) := by group
  · rintro ⟨n, hn, c, hc, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff] at hc
    refine ⟨n, hn, ?_⟩
    calc n * x * n⁻¹ = n * (x * c) * c⁻¹ * n⁻¹ := by group
      _ = n * (c * x) * c⁻¹ * n⁻¹ := by rw [hc]
      _ = n * c * x * (n * c)⁻¹ := by group

/-- Conjugation by `g` is a bijection from `K` onto `g · K`. -/
noncomputable def sameSize (g : G) (K : Set G) : K ≃ (conj g K : Set G) :=
  Equiv.Set.image _ K (fun _ _ e => mul_left_cancel (mul_right_cancel e))

/-- The class of `x` is the disjoint union of the pieces. -/
noncomputable def disjointUnion (N : Subgroup G) [N.Normal] {x : G} (hx : x ∈ N) :
    (Σ K : Pieces N x, (K.1 : Set G)) ≃ (clG x : Set G) :=
  Equiv.ofBijective (fun p => ⟨p.2.1, p.1.2.2 p.2.2⟩) (by
    constructor
    · rintro ⟨K, z, hz⟩ ⟨L, w, hw⟩ e
      have e : z = w := congrArg Subtype.val e
      subst e
      have : K = L := by
        obtain ⟨⟨y, -, e1⟩, -⟩ := K.2
        obtain ⟨⟨y', -, e2⟩, -⟩ := L.2
        apply Subtype.ext
        rw [e1] at hz
        rw [e2] at hw
        rw [e1, e2, ← clN_eq hz, clN_eq hw]
      subst this
      rfl
    · rintro ⟨y, hy⟩
      exact ⟨⟨piece N hx y hy, y, self_mem N y⟩, rfl⟩)

/-- How a class of `G` breaks up in a normal subgroup `N`.

Atom: `grp.actions.class-splitting-in-normal-subgroup.proof-act-on-the-pieces`. -/
theorem certificate (N : Subgroup G) [hN : N.Normal] (x : G) (hx : x ∈ N) :
    -- 1. the class lies in `N` and is a union of classes of `N`
    (clG x ⊆ N ∧ (∀ y ∈ clG x, clN N y ⊆ clG x) ∧ clG x = ⋃ K : Pieces N x, K.1) ∧
    -- 2. conjugation carries pieces to pieces, transitively and preserving the size
    ((∀ g : G, conj g (clN N x) = clN N (g * x * g⁻¹)) ∧
      (∀ (g : G) (K : Pieces N x), (g • K).1 = conj g K.1) ∧
      IsPretransitive G (Pieces N x) ∧
      ∀ K L : Pieces N x, Nonempty ((K.1 : Set G) ≃ (L.1 : Set G))) ∧
    -- 3. the stabiliser of `cl_N(x)` is the subgroup `N C_G(x)`, and its index counts the pieces
    (∃ S : Subgroup G,
      (S : Set G) = {g | ∃ n ∈ N, ∃ c ∈ Subgroup.centralizer {x}, n * c = g} ∧
      (∀ g : G, g ∈ S ↔ conj g (clN N x) = clN N x) ∧
      Nonempty (Pieces N x ≃ G ⧸ S) ∧ Nat.card (Pieces N x) = S.index ∧
      (N.FiniteIndex → Nat.card (Pieces N x) ∣ N.index) ∧
    -- 4. the size of `cl_N(x)` in a finite group
      (Finite G → Nat.card (clN N x) * S.index = Nat.card (clG x) ∧
        Nat.card (clN N x) = Nat.card (clG x) / S.index)) := by
  have trans : IsPretransitive G (Pieces N x) := ⟨fun K L => by
    obtain ⟨g, rfl⟩ := exists_smul_base N hx K
    obtain ⟨h, rfl⟩ := exists_smul_base N hx L
    exact ⟨h * g⁻¹, by rw [← mul_smul, inv_mul_cancel_right]⟩⟩
  have size : ∀ K L : Pieces N x, Nonempty ((K.1 : Set G) ≃ (L.1 : Set G)) := fun K L => by
    obtain ⟨g, rfl⟩ := trans.exists_smul_eq K L
    exact ⟨sameSize g K.1⟩
  let b := piece N hx x (self_memG x)
  have hS := stabiliser_base N hx
  have count : Nat.card (Pieces N x) = (N ⊔ Subgroup.centralizer {x}).index := by
    rw [← hS, index_stabilizer_of_transitive]
  refine ⟨⟨?_, fun y hy => clN_subset N hy, ?_⟩,
    ⟨fun g => conj_clN hN g x, fun g K => rfl, trans, size⟩,
    N ⊔ Subgroup.centralizer {x}, ?_, ?_, ?_, count, ?_, ?_⟩
  · rintro _ ⟨g, rfl⟩
    exact hN.conj_mem x hx g
  · ext y
    rw [Set.mem_iUnion]
    exact ⟨fun hy => ⟨piece N hx y hy, self_mem N y⟩, fun ⟨K, hK⟩ => K.2.2 hK⟩
  · rw [Subgroup.normal_mul]
    rfl
  · intro g
    rw [← hS, mem_stabilizer_iff, smul_base_iff]
  · rw [← hS]
    have e := orbitEquivQuotientStabilizer G b
    rw [orbit_eq_univ] at e
    exact ⟨(Equiv.Set.univ _).symm.trans e⟩
  · intro _
    rw [count]
    exact Subgroup.index_dvd_of_le le_sup_left
  · intro _
    have : Finite (Pieces N x) := Subtype.finite
    have := Fintype.ofFinite (Pieces N x)
    have h : Nat.card (clN N x) * (N ⊔ Subgroup.centralizer {x}).index = Nat.card (clG x) := by
      rw [← count, ← Nat.card_congr (disjointUnion N hx), Nat.card_sigma,
        Finset.sum_congr rfl fun K _ => Nat.card_congr (size K b).some, Finset.sum_const,
        Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]
      rfl
    refine ⟨h, ?_⟩
    rw [← h, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)]

end Arche.Lessons.Catalogue.Actions.ClassSplitting
