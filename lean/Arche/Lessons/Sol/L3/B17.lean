import Mathlib
import Arche.Lessons.Zoo.CubeRotations

/-!
Worked solutions of the exercises on transitive and regular actions
(x.grp.actions.transitive-and-regular). Transitive includes non-empty, free means that every
stabiliser is trivial, and regular means transitive and free, as in the library's definitions.
-/

namespace Arche.Lessons.Sol.L3.B17

open MulAction Equiv
open scoped Pointwise

universe u v

/-- Transitive action (non-empty, one orbit). -/
def Trans (G : Type u) (X : Type v) [Group G] [MulAction G X] : Prop :=
  Nonempty X ∧ IsPretransitive G X

/-- Free action. -/
def Free (G : Type u) (X : Type v) [Group G] [MulAction G X] : Prop :=
  ∀ x : X, stabilizer G x = ⊥

/-- Regular action. -/
def Regular (G : Type u) (X : Type v) [Group G] [MulAction G X] : Prop :=
  Trans G X ∧ Free G X

/-! ### Exercise 06 -/

theorem same_image_iff {G : Type u} {X : Type v} [Group G] [MulAction G X] (g h : G) (x : X) :
    g • x = h • x ↔ h⁻¹ * g ∈ stabilizer G x := by
  rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]

theorem free_iff {G : Type u} {X : Type v} [Group G] [MulAction G X] :
    Free G X ↔ ∀ g h : G, ∀ x : X, g ≠ h → g • x ≠ h • x := by
  constructor
  · intro hf g h x hne he
    rw [same_image_iff, hf x, Subgroup.mem_bot, inv_mul_eq_one] at he
    exact hne he.symm
  · intro H x
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    by_contra hne
    exact H g 1 x hne (by rw [one_smul]; exact hg)

/-- x.grp.actions.transitive-and-regular.06.solution -/
theorem sol06 {G : Type u} {X : Type v} [Group G] [MulAction G X] :
    (Free G X ↔ ∀ g h : G, ∀ x : X, g ≠ h → g • x ≠ h • x) ∧
    (Trans G X → (Regular G X ↔ ∀ g h : G, ∀ x : X, g ≠ h → g • x ≠ h • x)) ∧
    (∀ (g h : G) (x : X), g • x = h • x ↔ h⁻¹ * g ∈ stabilizer G x) ∧
    (Trans G X → ∀ (h : G) (x : X), ∃ k : G, k • x = h • x) := by
  refine ⟨free_iff, fun ht => ?_, same_image_iff, fun _ h x => ⟨h, rfl⟩⟩
  rw [← free_iff]
  exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩

/-! ### Exercise 07 -/

theorem free_card_orbit {G : Type u} {X : Type v} [Group G] [MulAction G X]
    (hf : Free G X) (x : X) : Nat.card (orbit G x) = Nat.card G := by
  refine (Nat.card_congr (Equiv.ofBijective (fun g : G => (⟨g • x, mem_orbit x g⟩ : orbit G x))
    ⟨?_, ?_⟩)).symm
  · intro g h e
    have e' : g • x = h • x := congrArg Subtype.val e
    by_contra hne
    exact free_iff.mp hf g h x hne e'
  · rintro ⟨y, g, rfl⟩
    exact ⟨g, rfl⟩

theorem free_card {G : Type u} {X : Type v} [Group G] [MulAction G X] [Finite G] [Finite X]
    (hf : Free G X) :
    Nat.card X = Nat.card G * Nat.card (orbitRel.Quotient G X) := by
  classical
  have : Fintype (orbitRel.Quotient G X) := Fintype.ofFinite _
  rw [Nat.card_congr (selfEquivSigmaOrbits G X), Nat.card_sigma]
  simp only [free_card_orbit hf, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Nat.card_eq_fintype_card (α := orbitRel.Quotient G X), mul_comm]

theorem trans_iff_one_orbit {G : Type u} {X : Type v} [Group G] [MulAction G X] :
    Trans G X ↔ Nat.card (orbitRel.Quotient G X) = 1 := by
  rw [Nat.card_eq_one_iff_unique, Trans, pretransitive_iff_subsingleton_quotient, and_comm]
  refine and_congr_right fun _ => ?_
  exact ⟨fun ⟨x⟩ => ⟨Quotient.mk'' x⟩, fun ⟨q⟩ => ⟨q.out⟩⟩

/-- The permutation `(1 2)(3 4)`, on the points `0, 1, 2, 3`. -/
def t07 : Perm (Fin 4) := swap 0 1 * swap 2 3

theorem witness07 :
    Nat.card (Subgroup.zpowers t07) = 2 ∧ Free (Subgroup.zpowers t07) (Fin 4) ∧
    Nat.card (Fin 4) = 4 := by
  have ho : orderOf t07 = 2 := orderOf_eq_prime (by decide) (by decide)
  refine ⟨by rw [Nat.card_zpowers, ho], fun x => ?_, by simp⟩
  rw [Subgroup.eq_bot_iff_forall]
  rintro ⟨g, hg⟩ hx
  have hx' : g x = x := hx
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  apply Subtype.ext
  change t07 ^ n = 1
  have h2 : t07 ^ (2 : ℤ) = 1 := by
    rw [zpow_ofNat]; decide
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [zpow_mul, h2, one_zpow]
  · rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one] at hx'
    exact absurd hx' ((by decide : ∀ y : Fin 4, t07 y ≠ y) x)

/-- x.grp.actions.transitive-and-regular.07.solution -/
theorem sol07 :
    (∃ H : Subgroup (Perm (Fin 4)), H = Subgroup.zpowers (swap 0 1 * swap 2 3) ∧
      Nat.card H = 2 ∧ Free H (Fin 4) ∧ Nat.card (Fin 4) ≠ Nat.card H) ∧
    (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] [Finite G] [Finite X], Free G X →
      (∀ x : X, stabilizer G x = ⊥ ∧ Nat.card (orbit G x) = Nat.card G ∧
        orbit G x ⊆ Set.univ ∧ Nat.card (orbit G x) ≤ Nat.card X) ∧
      Nat.card X = Nat.card G * Nat.card (orbitRel.Quotient G X) ∧
      Nat.card G ∣ Nat.card X ∧
      (Regular G X ↔ Nat.card (orbitRel.Quotient G X) = 1) ∧
      (Regular G X ↔ Nat.card X = Nat.card G)) := by
  constructor
  · obtain ⟨h1, h2, h3⟩ := witness07
    exact ⟨_, rfl, h1, h2, by rw [h3]; exact h1 ▸ by decide⟩
  · intro G X _ _ _ _ hf
    have hc := free_card (G := G) (X := X) hf
    have hr : Regular G X ↔ Nat.card (orbitRel.Quotient G X) = 1 := by
      rw [← trans_iff_one_orbit]
      exact ⟨fun h => h.1, fun h => ⟨h, hf⟩⟩
    refine ⟨fun x => ⟨hf x, free_card_orbit hf x, Set.subset_univ _, ?_⟩, hc, ⟨_, hc⟩, hr, ?_⟩
    · exact Nat.card_le_card_of_injective _ Subtype.val_injective
    · rw [hr, hc]
      constructor
      · intro h; rw [h, mul_one]
      · intro h
        exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := G)) (by rw [h, mul_one])

/-! ### The symmetries of the square, on the corners `0, 1, 2, 3` (corners 1 to 4) -/

def r : Perm (Fin 4) := finRotate 4
def s : Perm (Fin 4) := swap 1 3

def D : Finset (Perm (Fin 4)) := {1, r, r ^ 2, r ^ 3, s, r * s, r ^ 2 * s, r ^ 3 * s}

def D4 : Subgroup (Perm (Fin 4)) where
  carrier := D
  one_mem' := by decide
  mul_mem' := by
    intro a b ha hb
    have : ∀ a ∈ D, ∀ b ∈ D, a * b ∈ D := by decide
    exact this a ha b hb
  inv_mem' := by
    intro a ha
    have : ∀ a ∈ D, a⁻¹ ∈ D := by decide
    exact this a ha

theorem D4_eq : D4 = Subgroup.closure {r, s} := by
  have hr : r ∈ Subgroup.closure ({r, s} : Set (Perm (Fin 4))) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hs : s ∈ Subgroup.closure ({r, s} : Set (Perm (Fin 4))) :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  apply le_antisymm
  · intro g hg
    change g ∈ D at hg
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact hr
    · exact pow_mem hr _
    · exact pow_mem hr _
    · exact hs
    · exact mul_mem hr hs
    · exact mul_mem (pow_mem hr _) hs
    · exact mul_mem (pow_mem hr _) hs
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · change r ∈ D; decide
    · change s ∈ D; decide

theorem D_card : D.card = 8 := by decide

/-! ### Exercise 09 -/

def orb (B : Finset (Fin 4)) : Finset (Finset (Fin 4)) := D.image fun g => g • B
def stab (B : Finset (Fin 4)) : Finset (Perm (Fin 4)) := D.filter fun g => g • B = B

/-- x.grp.actions.transitive-and-regular.09.solution -/
theorem sol09 :
    D4 = Subgroup.closure {r, s} ∧ (∀ g, g ∈ D4 ↔ g ∈ D) ∧ D.card = 8 ∧
    Fintype.card (Finset (Fin 4)) = 16 ∧
    (∀ B : Finset (Fin 4), (∀ g ∈ D, g • B = B) ↔ B = ∅ ∨ B = Finset.univ) ∧
    (∀ g ∈ D, ∀ B : Finset (Fin 4), (g • B).card = B.card ∧ g • Bᶜ = (g • B)ᶜ) ∧
    -- representatives, stabilisers, orbits
    stab {0} = {1, s} ∧ orb {0} = Finset.univ.powersetCard 1 ∧ (orb {0}).card = 4 ∧
    stab {1, 2, 3} = {1, s} ∧ orb {1, 2, 3} = Finset.univ.powersetCard 3 ∧
      (orb {1, 2, 3}).card = 4 ∧
    stab {0, 1} = {1, r * s} ∧ orb {0, 1} = {{0, 1}, {1, 2}, {2, 3}, {3, 0}} ∧
      (orb {0, 1}).card = 4 ∧
    stab {0, 2} = {1, r ^ 2, s, r ^ 2 * s} ∧ orb {0, 2} = {{0, 2}, {1, 3}} ∧
      (orb {0, 2}).card = 2 ∧
    -- the orbits are distinct and, with the two fixed points, cover everything
    (∀ B : Finset (Fin 4), B = ∅ ∨ B = Finset.univ ∨ B ∈ orb {0} ∨ B ∈ orb {1, 2, 3} ∨
      B ∈ orb {0, 1} ∨ B ∈ orb {0, 2}) ∧
    Disjoint (orb {0}) (orb {1, 2, 3}) ∧ Disjoint (orb {0}) (orb {0, 1}) ∧
    Disjoint (orb {0}) (orb {0, 2}) ∧ Disjoint (orb {1, 2, 3}) (orb {0, 1}) ∧
    Disjoint (orb {1, 2, 3}) (orb {0, 2}) ∧ Disjoint (orb {0, 1}) (orb {0, 2}) ∧
    16 = 2 + (orb {0}).card + (orb {1, 2, 3}).card + (orb {0, 1}).card + (orb {0, 2}).card := by
  refine ⟨D4_eq, fun g => Iff.rfl, D_card, by decide, ?_⟩
  repeat' apply And.intro
  all_goals decide +kernel

/-! ### Exercise 11 -/

/-- `ℤ × ℤ` acting on `ℤ` through the first coordinate. -/
@[reducible] def actA : MulAction (Multiplicative (ℤ × ℤ)) ℤ where
  smul g n := n + g.toAdd.1
  one_smul n := by change n + 0 = n; simp
  mul_smul a b n := by
    change n + (a.toAdd.1 + b.toAdd.1) = n + b.toAdd.1 + a.toAdd.1
    ring

theorem partA : letI := actA
    (∀ (g : Multiplicative (ℤ × ℤ)) (n : ℤ), g • n = n + g.toAdd.1) ∧
    Trans (Multiplicative (ℤ × ℤ)) ℤ ∧ Nonempty (Multiplicative (ℤ × ℤ) ≃ ℤ) ∧
    (∀ g : Multiplicative (ℤ × ℤ), g ∈ stabilizer (Multiplicative (ℤ × ℤ)) (0 : ℤ) ↔
      g.toAdd.1 = 0) ∧
    Infinite (stabilizer (Multiplicative (ℤ × ℤ)) (0 : ℤ)) ∧
    Function.Surjective (fun g : Multiplicative (ℤ × ℤ) => g • (0 : ℤ)) ∧
    ¬ Function.Injective (fun g : Multiplicative (ℤ × ℤ) => g • (0 : ℤ)) ∧
    ¬ Regular (Multiplicative (ℤ × ℤ)) ℤ := by
  let := actA
  have hs : ∀ (g : Multiplicative (ℤ × ℤ)) (n : ℤ), g • n = n + g.toAdd.1 := fun _ _ => rfl
  have hst : ∀ g : Multiplicative (ℤ × ℤ), g ∈ stabilizer (Multiplicative (ℤ × ℤ)) (0 : ℤ) ↔
      g.toAdd.1 = 0 := fun g => by rw [mem_stabilizer_iff, hs, zero_add]
  have hinf : Infinite (stabilizer (Multiplicative (ℤ × ℤ)) (0 : ℤ)) :=
    Infinite.of_injective
      (fun b : ℤ => ⟨Multiplicative.ofAdd (0, b), (hst _).mpr rfl⟩)
      (fun a b h => by
        have := congrArg (fun z : stabilizer (Multiplicative (ℤ × ℤ)) (0 : ℤ) => z.1.toAdd.2) h
        simpa using this)
  refine ⟨hs, ⟨⟨0⟩, ⟨fun n m => ⟨Multiplicative.ofAdd (m - n, 0), ?_⟩⟩⟩, ?_, hst, hinf,
    ?_, ?_, ?_⟩
  · rw [hs]; simp
  · exact ⟨Multiplicative.toAdd.trans (Denumerable.equiv₂ (ℤ × ℤ) ℤ)⟩
  · intro n
    exact ⟨Multiplicative.ofAdd (n, 0), by simp [hs]⟩
  · intro hinj
    have h := @hinj (Multiplicative.ofAdd (0, 0)) (Multiplicative.ofAdd (0, 1)) (by simp [hs])
    have := congrArg (fun g : Multiplicative (ℤ × ℤ) => g.toAdd.2) h
    simp at this
  · rintro ⟨_, hf⟩
    have : Finite (stabilizer (Multiplicative (ℤ × ℤ)) (0 : ℤ)) := by
      rw [hf 0]; infer_instance
    exact not_finite (stabilizer (Multiplicative (ℤ × ℤ)) (0 : ℤ))

theorem partB : Nat.card (Subgroup.zpowers (swap 0 1 : Perm (Fin 3))) = 2 ∧
    FaithfulSMul (Subgroup.zpowers (swap 0 1 : Perm (Fin 3))) (Fin 3) ∧
    ¬ Free (Subgroup.zpowers (swap 0 1 : Perm (Fin 3))) (Fin 3) := by
  have ho : orderOf (swap 0 1 : Perm (Fin 3)) = 2 := orderOf_eq_prime (by decide) (by decide)
  refine ⟨by rw [Nat.card_zpowers, ho], inferInstance, fun hf => ?_⟩
  have hm : (⟨swap 0 1, Subgroup.mem_zpowers _⟩ : Subgroup.zpowers (swap 0 1 : Perm (Fin 3))) ∈
      stabilizer (Subgroup.zpowers (swap 0 1 : Perm (Fin 3))) (2 : Fin 3) := by
    change (swap 0 1 : Perm (Fin 3)) 2 = 2
    decide
  rw [hf 2, Subgroup.mem_bot] at hm
  have : (swap 0 1 : Perm (Fin 3)) = 1 := congrArg Subtype.val hm
  exact absurd this (by decide)

theorem partC {G : Type u} {X : Type v} [Group G] [MulAction G X] (p : ℕ) (hp : p.Prime)
    (hG : Nat.card G = p) (ht : Trans G X) [Nontrivial X] :
    Nat.card X = Nat.card G ∧ Regular G X := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact hp.ne_zero)
  obtain ⟨⟨x⟩, hpre⟩ := ht
  have : Finite X := Finite.of_surjective (fun g : G => g • x) (fun y => exists_smul_eq G x y)
  have hcount : Nat.card X * Nat.card (stabilizer G x) = Nat.card G := by
    have h1 := Subgroup.index_mul_card (stabilizer G x)
    rwa [index_stabilizer_of_transitive] at h1
  have hX : Nat.card X = p := by
    have hd : Nat.card X ∣ p := by rw [← hG]; exact ⟨_, hcount.symm⟩
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact absurd h (Finite.one_lt_card (α := X)).ne'
    · exact h
  refine ⟨hX.trans hG.symm, ⟨⟨x⟩, hpre⟩, fun y => ?_⟩
  have h1 := Subgroup.index_mul_card (stabilizer G y)
  rw [index_stabilizer_of_transitive, hX, hG] at h1
  exact Subgroup.eq_bot_of_card_eq _ (Nat.eq_of_mul_eq_mul_left hp.pos (by rw [h1, mul_one]))

/-- x.grp.actions.transitive-and-regular.11.solution -/
theorem sol11 :
    -- (a) is false
    (∃ (A : MulAction (Multiplicative (ℤ × ℤ)) ℤ), letI := A
      (∀ (g : Multiplicative (ℤ × ℤ)) (n : ℤ), g • n = n + g.toAdd.1) ∧
      Trans (Multiplicative (ℤ × ℤ)) ℤ ∧ Nonempty (Multiplicative (ℤ × ℤ) ≃ ℤ) ∧
      Infinite (stabilizer (Multiplicative (ℤ × ℤ)) (0 : ℤ)) ∧
      ¬ Regular (Multiplicative (ℤ × ℤ)) ℤ) ∧
    -- (b) is false
    (∃ H : Subgroup (Perm (Fin 3)), H = Subgroup.zpowers (swap 0 1) ∧ (Nat.card H).Prime ∧
      FaithfulSMul H (Fin 3) ∧ ¬ Free H (Fin 3)) ∧
    -- (c) is true
    (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] (p : ℕ), p.Prime → Nat.card G = p →
      Trans G X → Nontrivial X → Regular G X) := by
  refine ⟨⟨actA, ?_⟩, ⟨_, rfl, ?_, partB.2.1, partB.2.2⟩,
    fun G X _ _ p hp hG ht _ => (partC p hp hG ht).2⟩
  · obtain ⟨h1, h2, h3, _, h5, _, _, h8⟩ := partA
    exact ⟨h1, h2, h3, h5, h8⟩
  · rw [partB.1]; exact Nat.prime_two

/-! ### Exercise 12

The group is `Rot cube`, the subgroup of `SO(3)` over `ℝ` carrying the vertex set `{±1}³` to itself.
Its order 24 is the certificate of grp.zoo.s4-cube. -/

section Cube

open Matrix Arche.Lessons.Linear.RotationGroupsOfSolids
attribute [local instance] Arche.Lessons.Linear.RotationGroupsOfSolids.action

local notation "V" => (Fin 3 → ℝ)
local notation "S" => specialOrthogonalGroup (Fin 3) ℝ

/-- Ends of an edge of the cube: two vertices at distance 2. -/
def Adj (v w : V) : Prop := (v - w) ⬝ᵥ (v - w) = 4

/-- The other end of the edge at `v` in direction `i`. -/
def flipc (v : V) (i : Fin 3) : V := Function.update v i (-v i)

theorem flip_cube {v : V} (hv : v ∈ cube) (i : Fin 3) : flipc v i ∈ cube := by
  intro j
  by_cases h : j = i
  · subst h
    rcases hv j with a | a <;> simp [flipc, a]
  · simp only [flipc, Function.update_of_ne h]
    exact hv j

theorem sub_flip (v : V) (i : Fin 3) : v - flipc v i = (2 * v i) • e i := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipc, e]; ring
  · simp [flipc, e, h]

theorem adj_flip {v : V} (hv : v ∈ cube) (i : Fin 3) : Adj v (flipc v i) := by
  unfold Adj
  rw [sub_flip]
  rcases hv i with a | a <;> rw [a] <;> simp [e] <;> norm_num

theorem adj_iff {v w : V} (hv : v ∈ cube) (hw : w ∈ cube) : Adj v w ↔ ∃ i, w = flipc v i := by
  constructor
  · intro h
    have sq : ∀ j, (v - w) j * (v - w) j = if v j = w j then 0 else 4 := by
      intro j
      rcases hv j with a | a <;> rcases hw j with b | b <;> simp [a, b] <;> norm_num
    unfold Adj dotProduct at h
    simp only [sq, Fin.sum_univ_three] at h
    have opp : ∀ j, v j ≠ w j → w j = -v j := by
      intro j hj
      rcases hv j with a | a <;> rcases hw j with b | b <;> rw [a, b] at hj ⊢ <;>
        first | exact absurd rfl hj | norm_num
    have key : ∀ i, v i ≠ w i → (∀ j, j ≠ i → v j = w j) → w = flipc v i := by
      intro i hi hr
      funext j
      by_cases hj : j = i
      · subst hj; simp [flipc, opp j hi]
      · simp [flipc, hj, hr j hj]
    by_cases h0 : v 0 = w 0 <;> by_cases h1 : v 1 = w 1 <;> by_cases h2 : v 2 = w 2 <;>
      simp only [h0, h1, h2, ite_true, ite_false] at h <;> norm_num at h
    · refine ⟨2, key 2 h2 (fun j hj => ?_)⟩
      fin_cases j <;> first | exact h0 | exact h1 | exact absurd rfl hj
    · refine ⟨1, key 1 h1 (fun j hj => ?_)⟩
      fin_cases j <;> first | exact h0 | exact h2 | exact absurd rfl hj
    · refine ⟨0, key 0 h0 (fun j hj => ?_)⟩
      fin_cases j <;> first | exact h1 | exact h2 | exact absurd rfl hj
  · rintro ⟨i, rfl⟩
    exact adj_flip hv i

/-- A vertex together with an edge having it as one of its ends. -/
structure VE where
  v : V
  E : Sym2 V
  mem : v ∈ cube
  edge : ∃ w ∈ cube, Adj v w ∧ E = s(v, w)

theorem VE.ext' {p q : VE} (h1 : p.v = q.v) (h2 : p.E = q.E) : p = q := by
  cases p; cases q; cases h1; cases h2; rfl

theorem rot_mem (g : Rot cube) {v : V} (hv : v ∈ cube) : g.val.val *ᵥ v ∈ cube :=
  ((memRot _ _).mp g.property).le ⟨v, hv, rfl⟩

theorem rot_adj (g : S) {v w : V} (h : Adj v w) : Adj (g.val *ᵥ v) (g.val *ᵥ w) := by
  unfold Adj at *
  rw [← mulVec_sub, dot]
  exact h

instance : MulAction (Rot cube) VE where
  smul g p := ⟨g.val.val *ᵥ p.v, Sym2.map (fun x => g.val.val *ᵥ x) p.E, rot_mem g p.mem, by
    obtain ⟨w, hw, ha, hE⟩ := p.edge
    exact ⟨g.val.val *ᵥ w, rot_mem g hw, rot_adj g.val ha, by rw [hE, Sym2.map_mk]⟩⟩
  one_smul p := VE.ext' (one_mulVec p.v) (by
    change Sym2.map (fun x : V => (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) p.E = p.E
    simp)
  mul_smul g h p := VE.ext' (mulVec_mulVec p.v g.val.val h.val.val).symm (by
    change Sym2.map (fun x : V => (g.val.val * h.val.val) *ᵥ x) p.E =
      Sym2.map (fun x : V => g.val.val *ᵥ x) (Sym2.map (fun x : V => h.val.val *ᵥ x) p.E)
    rw [Sym2.map_map]
    congr 1
    funext x
    exact (mulVec_mulVec x _ _).symm)

noncomputable def cubeEquiv : (Fin 3 → Bool) ≃ ↥cube :=
  Equiv.ofBijective (fun b => ⟨fun i => if b i then 1 else -1, fun i => by
    by_cases h : b i <;> simp [h]⟩) (by
    constructor
    · intro a b h
      funext i
      have := congrFun (congrArg Subtype.val h) i
      cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at this ⊢ <;> norm_num at this
    · rintro ⟨x, hx⟩
      refine ⟨fun i => decide (x i = 1), Subtype.ext (funext fun i => ?_)⟩
      rcases hx i with h | h <;> norm_num [h])

noncomputable def veEquiv : ↥cube × Fin 3 ≃ VE :=
  Equiv.ofBijective (fun p => ⟨p.1.val, s(p.1.val, flipc p.1.val p.2), p.1.property,
    _, flip_cube p.1.property p.2, adj_flip p.1.property p.2, rfl⟩) (by
    constructor
    · rintro ⟨⟨v, hv⟩, i⟩ ⟨⟨w, hw⟩, j⟩ h
      have h1 : v = w := congrArg VE.v h
      subst h1
      have h2 : s(v, flipc v i) = s(v, flipc v j) := congrArg VE.E h
      have h3 := Sym2.congr_right.mp h2
      have : i = j := by
        by_contra hne
        have := congrFun h3 i
        simp [flipc, hne] at this
        rcases hv i with a | a <;> rw [a] at this <;> norm_num at this
      rw [this]
    · rintro ⟨v, E, hv, w, hw, ha, rfl⟩
      obtain ⟨i, rfl⟩ := (adj_iff hv hw).mp ha
      exact ⟨(⟨v, hv⟩, i), rfl⟩)

theorem two_by_two {a b x y : ℝ} (hx : x * x = 1) (hy : y * y = 1)
    (h1 : a * x + b * y = x) (h2 : -b * x + a * y = y) : a = 1 ∧ b = 0 := by
  have ha : a = 1 := by
    have : a * (x * x + y * y) = x * x + y * y := by linear_combination x * h1 + y * h2
    rw [hx, hy] at this
    linarith
  refine ⟨ha, ?_⟩
  have hb : b * y = 0 := by rw [ha] at h1; linarith
  have : b * (y * y) = 0 := by rw [← mul_assoc, hb, zero_mul]
  rwa [hy, mul_one] at this

theorem fix_eq_one (g : S) (v : V) (hv : v ∈ cube) (i : Fin 3)
    (h1 : g.val *ᵥ v = v) (h2 : g.val *ᵥ e i = e i) : g = 1 := by
  obtain ⟨ho, hd⟩ := mem_specialOrthogonalGroup_iff.mp g.property
  have l := (mem_orthogonalGroup_iff' _ _).mp ho
  have r := (mem_orthogonalGroup_iff _ _).mp ho
  have adj : g.val.adjugate = g.valᵀ := by
    have := congrArg (fun M => g.val.adjugate * M) r
    simp only [← Matrix.mul_assoc, adjugate_mul, hd, one_smul, Matrix.one_mul, mul_one] at this
    exact this.symm
  have col : ∀ j, g.val j i = e i j := fun j => by
    have := congrFun h2 j
    rwa [e, mulVec_single_one] at this
  have orth : ∀ j, g.val i j = e i j := by
    intro j
    have := congrFun (congrFun l i) j
    rw [Matrix.mul_apply] at this
    simp only [transpose_apply, col, e, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    rw [this, Matrix.one_apply, e, Pi.single_apply]
    simp only [eq_comm]
  have sq : ∀ j, v j * v j = 1 := fun j => by
    rcases hv j with a | a <;> rw [a] <;> norm_num
  have ad : ∀ a b, g.val.adjugate a b = g.val b a := fun a b => by rw [adj]; rfl
  have row : ∀ a, g.val a 0 * v 0 + g.val a 1 * v 1 + g.val a 2 * v 2 = v a := fun a => by
    have := congrFun h1 a
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using this
  apply Subtype.ext
  change g.val = 1
  have c0 := col 0
  have c1 := col 1
  have c2 := col 2
  have o0 := orth 0
  have o1 := orth 1
  have o2 := orth 2
  fin_cases i <;> simp [e] at c0 c1 c2 o0 o1 o2
  · have p := ad 1 1
    have q := ad 1 2
    rw [adjugate_fin_three] at p q
    simp [c0, c1, c2, o1, o2] at p q
    have r1 := row 1
    have r2 := row 2
    simp [c1, c2] at r1 r2
    rw [← q, p] at r2
    obtain ⟨x, y⟩ := two_by_two (sq 1) (sq 2) r1 r2
    have z : g.val 2 1 = 0 := by linarith
    have w : g.val 2 2 = 1 := by rw [p]; exact x
    ext a b
    fin_cases a <;> fin_cases b <;> simp [c0, c1, c2, o1, o2, x, y, z, w]
  · have p := ad 0 0
    have q := ad 0 2
    rw [adjugate_fin_three] at p q
    simp [c0, c1, c2, o0, o2] at p q
    have r0 := row 0
    have r2 := row 2
    simp [c0, c2] at r0 r2
    rw [← q, p] at r2
    obtain ⟨x, y⟩ := two_by_two (sq 0) (sq 2) r0 r2
    have z : g.val 2 0 = 0 := by linarith
    have w : g.val 2 2 = 1 := by rw [p]; exact x
    ext a b
    fin_cases a <;> fin_cases b <;> simp [c0, c1, c2, o0, o2, x, y, z, w]
  · have p := ad 0 0
    have q := ad 0 1
    rw [adjugate_fin_three] at p q
    simp [c0, c1, c2, o0, o1] at p q
    have r0 := row 0
    have r1 := row 1
    simp [c0, c1] at r0 r1
    rw [← q, p] at r1
    obtain ⟨x, y⟩ := two_by_two (sq 0) (sq 1) r0 r1
    have z : g.val 1 0 = 0 := by linarith
    have w : g.val 1 1 = 1 := by rw [p]; exact x
    ext a b
    fin_cases a <;> fin_cases b <;> simp [c0, c1, c2, o0, o1, x, y, z, w]

/-- x.grp.actions.transitive-and-regular.12.solution -/
theorem sol12 :
    Nat.card (Rot cube) = 24 ∧ Nat.card ↥cube = 8 ∧ Nat.card VE = 24 ∧
    (∀ (g : Rot cube) (p : VE), (g • p).v = g.val.val *ᵥ p.v ∧
      (g • p).E = Sym2.map (fun x => g.val.val *ᵥ x) p.E) ∧
    (∀ v ∈ cube, ∀ w ∈ cube, Adj v w ↔ ∃ i, w = Function.update v i (-v i)) ∧
    Trans (Rot cube) VE ∧ Free (Rot cube) VE ∧ Regular (Rot cube) VE ∧
    (∀ p q : VE, ∃! g : Rot cube, g • p = q) := by
  have hG : Nat.card (Rot cube) = 24 := Arche.Lessons.Zoo.CubeRotations.order
  have h8 : Nat.card ↥cube = 8 := by
    rw [← Nat.card_congr cubeEquiv]; simp
  have h24 : Nat.card VE = 24 := by
    rw [← Nat.card_congr veEquiv, Nat.card_prod, h8, Nat.card_fin]
  have free : Free (Rot cube) VE := by
    intro p
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    have hv : g.val.val *ᵥ p.v = p.v := congrArg VE.v (mem_stabilizer_iff.mp hg)
    have hE : Sym2.map (fun x => g.val.val *ᵥ x) p.E = p.E :=
      congrArg VE.E (mem_stabilizer_iff.mp hg)
    obtain ⟨w, hw, ha, e1⟩ := p.edge
    rw [e1, Sym2.map_mk, hv] at hE
    have hgw := Sym2.congr_right.mp hE
    obtain ⟨i, rfl⟩ := (adj_iff p.mem hw).mp ha
    have h3 : g.val.val *ᵥ (p.v - flipc p.v i) = p.v - flipc p.v i := by
      rw [mulVec_sub, hv, hgw]
    rw [sub_flip, mulVec_smul] at h3
    have ne : (2 * p.v i) ≠ 0 := by
      rcases p.mem i with a | a <;> rw [a] <;> norm_num
    have h4 := smul_right_injective V ne h3
    exact Subtype.ext (fix_eq_one g.val p.v p.mem i hv h4)
  have : Finite VE := Nat.finite_of_card_ne_zero (by rw [h24]; decide)
  have : Finite (Rot cube) := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  have trans : Trans (Rot cube) VE := by
    have ne : Nonempty VE := (Nat.card_pos_iff.mp (by rw [h24]; decide : 0 < Nat.card VE)).1
    refine ⟨ne, ⟨fun p q => ?_⟩⟩
    have horb : orbit (Rot cube) p = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rw [Set.ncard_univ, h24, ← Nat.card_coe_set_eq, free_card_orbit free, hG]
    have : q ∈ orbit (Rot cube) p := horb ▸ Set.mem_univ q
    exact this
  refine ⟨hG, h8, h24, fun _ _ => ⟨rfl, rfl⟩, fun v hv w hw => adj_iff hv hw, trans, free,
    ⟨trans, free⟩, fun p q => ?_⟩
  have := trans.2
  obtain ⟨g, hg⟩ := exists_smul_eq (Rot cube) p q
  refine ⟨g, hg, fun h hh => ?_⟩
  by_contra hne
  exact free_iff.mp free h g p hne (hh.trans hg.symm)

end Cube

/-! ### Exercise 13 -/

/-- x.grp.actions.transitive-and-regular.13.solution -/
theorem sol13 :
    -- primality of `|X|` cannot be dropped: `C_4` on itself, with its subgroup of order 2
    (∃ N : Subgroup (Multiplicative (ZMod 4)), N.Normal ∧
      Trans (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) ∧
      (∃ n ∈ N, ∃ x : Multiplicative (ZMod 4), n • x ≠ x) ∧
      ¬ Trans N (Multiplicative (ZMod 4))) ∧
    (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] [Finite X], (Nat.card X).Prime →
      Trans G X → ∀ (N : Subgroup G), N.Normal → (∃ n ∈ N, ∃ x : X, n • x ≠ x) →
      Trans N X ∧ (Finite N → Nat.card X ∣ Nat.card N)) ∧
    (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] [Finite X], (Nat.card X).Prime →
      Trans G X → FaithfulSMul G X → ∀ (N : Subgroup G), N.Normal → N ≠ ⊥ → Trans N X) := by
  have main : ∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] [Finite X],
      (Nat.card X).Prime → Trans G X → ∀ (N : Subgroup G), N.Normal →
      (∃ n ∈ N, ∃ x : X, n • x ≠ x) → Trans N X ∧ (Finite N → Nat.card X ∣ Nat.card N) := by
    intro G X _ _ _ hp ht N hN ⟨n, hn, x, hx⟩
    have := ht.2
    have : IsPreprimitive G X := IsPreprimitive.of_prime_card hp
    have hfix : fixedPoints N X ≠ Set.univ := by
      intro h
      have : x ∈ fixedPoints N X := h ▸ Set.mem_univ x
      exact hx (this ⟨n, hn⟩)
    have hpre : IsPretransitive N X := by
      have := hN
      exact IsQuasiPreprimitive.isPretransitive_of_normal hfix
    refine ⟨⟨ht.1, hpre⟩, fun _ => ?_⟩
    have h1 := Subgroup.index_mul_card (stabilizer N x)
    rw [index_stabilizer_of_transitive] at h1
    exact ⟨_, h1.symm⟩
  have w : ∃ N : Subgroup (Multiplicative (ZMod 4)), N.Normal ∧
      Trans (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) ∧
      (∃ n ∈ N, ∃ x : Multiplicative (ZMod 4), n • x ≠ x) ∧
      ¬ Trans N (Multiplicative (ZMod 4)) := by
    let t : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
    refine ⟨Subgroup.zpowers t, inferInstance, ⟨⟨1⟩, inferInstance⟩,
      ⟨t, Subgroup.mem_zpowers _, 1, by decide⟩, fun h => ?_⟩
    have := h.2
    obtain ⟨⟨n, hn⟩, e⟩ := exists_smul_eq (Subgroup.zpowers t) (1 : Multiplicative (ZMod 4))
      (Multiplicative.ofAdd 1)
    have e' : n * 1 = Multiplicative.ofAdd (1 : ZMod 4) := e
    rw [mul_one] at e'
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hn
    have h2 : n ^ 2 = 1 := by
      rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
      have : t ^ ((2 : ℕ) : ℤ) = 1 := by rw [zpow_natCast]; decide
      rw [this, one_zpow]
    rw [e'] at h2
    exact absurd h2 (by decide)
  refine ⟨w, main, ?_⟩
  intro G X _ _ _ hp ht hf N hN hne
  refine (main G X hp ht N hN ?_).1
  obtain ⟨n, hn, h1⟩ := (Subgroup.bot_or_exists_ne_one N).resolve_left hne
  refine ⟨n, hn, ?_⟩
  by_contra h
  push Not at h
  exact h1 (hf.eq_of_smul_eq_smul (fun x => by rw [one_smul]; exact h x))

/-! ### Exercise 14 -/

open QuaternionGroup in
/-- x.grp.actions.transitive-and-regular.14.solution -/
theorem sol14 :
    -- the group has the stated elements and relations, with `-1 = a 2`, `i = a 1`, `j = xa 0`
    (Nat.card (QuaternionGroup 2) = 8 ∧ (∀ g : QuaternionGroup 2, a 2 * g = g * a 2) ∧
      (a 2 : QuaternionGroup 2) ^ 2 = 1 ∧ (a 2 : QuaternionGroup 2) ≠ 1 ∧
      (a 1 : QuaternionGroup 2) ^ 2 = a 2 ∧ (xa 0 : QuaternionGroup 2) ^ 2 = a 2 ∧
      (a 1 * xa 0 : QuaternionGroup 2) ^ 2 = a 2 ∧
      (xa 0 * a 1 : QuaternionGroup 2) = a 2 * (a 1 * xa 0)) ∧
    -- (a)
    (∀ H : Subgroup (QuaternionGroup 2), H ≠ ⊥ → a 2 ∈ H) ∧
    -- (b)
    (¬ ∀ g h : QuaternionGroup 2, g * h = h * g) ∧
    (∀ (X : Type u) [MulAction (QuaternionGroup 2) X], FaithfulSMul (QuaternionGroup 2) X →
      Trans (QuaternionGroup 2) X → Regular (QuaternionGroup 2) X) ∧
    -- (c)
    (∀ (X : Type u) [MulAction (QuaternionGroup 2) X], FaithfulSMul (QuaternionGroup 2) X →
      ∃ f : QuaternionGroup 2 → X, Function.Injective f) ∧
    -- so it embeds in `S_8` and in no `S_n` with `n < 8`
    (∃ f : QuaternionGroup 2 →* Perm (Fin 8), Function.Injective f) ∧
    (∀ n < 8, ∀ f : QuaternionGroup 2 →* Perm (Fin n), ¬ Function.Injective f) := by
  have hcard : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have key : ∀ h : QuaternionGroup 2, h ≠ 1 → h = a 2 ∨ h * h = a 2 := by decide
  have ha : ∀ H : Subgroup (QuaternionGroup 2), H ≠ ⊥ → a 2 ∈ H := by
    intro H hH
    obtain ⟨h, hh, h1⟩ := (Subgroup.bot_or_exists_ne_one H).resolve_left hH
    rcases key h h1 with e | e
    · exact e ▸ hh
    · exact e ▸ mul_mem hh hh
  have central : ∀ g : QuaternionGroup 2, a 2 * g = g * a 2 := by decide
  have ne1 : (a 2 : QuaternionGroup 2) ≠ 1 := by decide
  have some_free : ∀ (X : Type u) [MulAction (QuaternionGroup 2) X],
      FaithfulSMul (QuaternionGroup 2) X → ∃ x : X, stabilizer (QuaternionGroup 2) x = ⊥ := by
    intro X _ hf
    by_contra h
    push Not at h
    refine ne1 (hf.eq_of_smul_eq_smul (fun x => ?_))
    rw [one_smul]
    exact ha _ (h x)
  have inj : ∀ (X : Type u) [MulAction (QuaternionGroup 2) X],
      FaithfulSMul (QuaternionGroup 2) X →
      ∃ f : QuaternionGroup 2 → X, Function.Injective f := by
    intro X _ hf
    obtain ⟨x, hx⟩ := some_free X hf
    refine ⟨fun g => g • x, fun g h e => ?_⟩
    have : h⁻¹ * g ∈ stabilizer (QuaternionGroup 2) x := (same_image_iff g h x).mp e
    rw [hx, Subgroup.mem_bot, inv_mul_eq_one] at this
    exact this.symm
  refine ⟨⟨hcard, central, by decide, ne1, by decide, by decide, by decide, by decide⟩, ha,
    by decide, ?_, inj, ?_, ?_⟩
  · intro X _ hf ht
    refine ⟨ht, fun x => ?_⟩
    by_contra hx
    have := ht.2
    refine ne1 (hf.eq_of_smul_eq_smul (fun y => ?_))
    obtain ⟨g, rfl⟩ := exists_smul_eq (QuaternionGroup 2) x y
    have h2 : (a 2 : QuaternionGroup 2) • x = x := ha _ hx
    rw [one_smul, ← mul_smul, central g, mul_smul, h2]
  · have e : QuaternionGroup 2 ≃ Fin 8 := Finite.equivFinOfCardEq hcard
    refine ⟨e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom (QuaternionGroup 2)
      (QuaternionGroup 2)), ?_⟩
    exact e.permCongrHom.injective.comp MulAction.toPerm_injective
  · intro n hn f hf
    let : MulAction (QuaternionGroup 2) (ULift.{u} (Fin n)) :=
      { smul := fun g x => ⟨f g x.down⟩
        one_smul := fun x => by
          change (⟨f 1 x.down⟩ : ULift.{u} (Fin n)) = x
          simp
        mul_smul := fun g h x => by
          change (⟨f (g * h) x.down⟩ : ULift.{u} (Fin n)) = ⟨f g (f h x.down)⟩
          simp [map_mul] }
    have hF : FaithfulSMul (QuaternionGroup 2) (ULift.{u} (Fin n)) := by
      refine ⟨fun {g h} e => hf (Equiv.ext fun i => ?_)⟩
      exact congrArg ULift.down (e ⟨i⟩)
    obtain ⟨k, hk⟩ := inj (ULift.{u} (Fin n)) hF
    have := Nat.card_le_card_of_injective k hk
    rw [hcard, Nat.card_congr Equiv.ulift, Nat.card_fin] at this
    omega

/-! ### Exercise 15 -/

/-- Ordered pairs of distinct points. -/
structure Pairs (X : Type v) where
  val : X × X
  property : val.1 ≠ val.2

theorem Pairs.ext' {X : Type v} {p q : Pairs X} (h : p.val = q.val) : p = q := by
  cases p; cases q; cases h; rfl

def pairsEquiv (X : Type v) : {q : X × X // q.1 ≠ q.2} ≃ Pairs X where
  toFun q := ⟨q.1, q.2⟩
  invFun q := ⟨q.val, q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {G : Type u} {X : Type v} [Group G] [MulAction G X] : MulAction G (Pairs X) where
  smul g q := ⟨(g • q.val.1, g • q.val.2), fun h => q.property (MulAction.injective g h)⟩
  one_smul q := Pairs.ext' (Prod.ext (one_smul G q.val.1) (one_smul G q.val.2))
  mul_smul g h q := Pairs.ext' (Prod.ext (mul_smul g h q.val.1) (mul_smul g h q.val.2))

/-- `G_x` is transitive on `X \ {x}`. -/
def StabTrans (G : Type u) {X : Type v} [Group G] [MulAction G X] (x : X) : Prop :=
  (∀ g ∈ stabilizer G x, ∀ y : X, y ≠ x → g • y ≠ x) ∧ (∃ y : X, y ≠ x) ∧
  ∀ y z : X, y ≠ x → z ≠ x → ∃ g ∈ stabilizer G x, g • y = z

theorem stab_keeps {G : Type u} {X : Type v} [Group G] [MulAction G X] (x : X) :
    ∀ g ∈ stabilizer G x, ∀ y : X, y ≠ x → g • y ≠ x := by
  intro g hg y hy h
  exact hy (MulAction.injective g (h.trans (mem_stabilizer_iff.mp hg).symm))

theorem partb {G : Type u} {X : Type v} [Group G] [MulAction G X] [Nontrivial X] :
    (Trans G (Pairs X) → Trans G X ∧ ∀ x : X, StabTrans G x) ∧
    (∀ x : X, Trans G X → StabTrans G x → Trans G (Pairs X)) := by
  constructor
  · intro ⟨_, hp⟩
    have move : ∀ (a b c d : X) (h : a ≠ b) (h' : c ≠ d), ∃ g : G, g • a = c ∧ g • b = d := by
      intro a b c d h h'
      obtain ⟨g, hg⟩ := exists_smul_eq G (⟨(a, b), h⟩ : Pairs X) ⟨(c, d), h'⟩
      have := congrArg Pairs.val hg
      exact ⟨g, congrArg Prod.fst this, congrArg Prod.snd this⟩
    refine ⟨⟨inferInstance, ⟨fun y z => ?_⟩⟩, fun x => ⟨stab_keeps x, exists_ne x, ?_⟩⟩
    · obtain ⟨y', hy⟩ := exists_ne y
      obtain ⟨z', hz⟩ := exists_ne z
      obtain ⟨g, hg, _⟩ := move y y' z z' hy.symm hz.symm
      exact ⟨g, hg⟩
    · intro y z hy hz
      obtain ⟨g, h1, h2⟩ := move x y x z hy.symm hz.symm
      exact ⟨g, h1, h2⟩
  · intro x ⟨_, hX⟩ ⟨_, _, hs⟩
    obtain ⟨y, hy⟩ := exists_ne x
    refine ⟨⟨⟨(y, x), hy⟩⟩, ⟨fun ⟨(y1, z1), h1⟩ ⟨(y2, z2), h2⟩ => ?_⟩⟩
    obtain ⟨a, ha⟩ := exists_smul_eq G y1 x
    obtain ⟨b, hb⟩ := exists_smul_eq G y2 x
    have ka : a • z1 ≠ x := fun h => h1 (MulAction.injective a (ha.trans h.symm))
    have kb : b • z2 ≠ x := fun h => h2 (MulAction.injective b (hb.trans h.symm))
    obtain ⟨c, hc, hcz⟩ := hs _ _ ka kb
    have hc' : c • x = x := hc
    have hb' : b⁻¹ • x = y2 := by rw [inv_smul_eq_iff, hb]
    refine ⟨b⁻¹ * c * a, Pairs.ext' (Prod.ext ?_ ?_)⟩
    · change (b⁻¹ * c * a) • y1 = y2
      rw [mul_smul, mul_smul, ha, hc', hb']
    · change (b⁻¹ * c * a) • z1 = z2
      rw [mul_smul, mul_smul, hcz, inv_smul_smul]

theorem card_pairs (X : Type v) [Finite X] :
    Nat.card (Pairs X) = Nat.card X * (Nat.card X - 1) := by
  classical
  have := Fintype.ofFinite X
  have e : Pairs X ≃ (Finset.univ : Finset X).offDiag :=
    (pairsEquiv X).symm.trans (Equiv.subtypeEquivRight (fun q => by simp [Finset.mem_offDiag]))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.offDiag_card,
    Finset.card_univ, Nat.card_eq_fintype_card, Nat.mul_sub_one]

theorem partc {G : Type u} {X : Type v} [Group G] [MulAction G X] [Finite G] [Nontrivial X]
    (h : Trans G (Pairs X)) : Nat.card X * (Nat.card X - 1) ∣ Nat.card G := by
  have hX := (partb.1 h).1
  obtain ⟨x⟩ := hX.1
  have := hX.2
  have : Finite X := Finite.of_surjective (fun g : G => g • x) (fun y => exists_smul_eq G x y)
  obtain ⟨q⟩ := h.1
  have := h.2
  have h1 := Subgroup.index_mul_card (stabilizer G q)
  rw [index_stabilizer_of_transitive, card_pairs] at h1
  exact ⟨_, h1.symm⟩

instance : DecidableEq (Pairs (Fin 4)) := fun p q =>
  decidable_of_iff (p.val = q.val) ⟨Pairs.ext', fun h => h ▸ rfl⟩
instance : Fintype (Pairs (Fin 4)) := Fintype.ofEquiv _ (pairsEquiv (Fin 4))

theorem S4_part : Trans (Perm (Fin 4)) (Pairs (Fin 4)) ∧ Nat.card (Pairs (Fin 4)) = 12 ∧
    (∀ g : Perm (Fin 4), g ∈ stabilizer (Perm (Fin 4)) (⟨(2, 3), by decide⟩ : Pairs (Fin 4)) ↔
      g = 1 ∨ g = swap 0 1) ∧ ¬ Regular (Perm (Fin 4)) (Pairs (Fin 4)) := by
  have hst : ∀ g : Perm (Fin 4),
      g • (⟨(2, 3), by decide⟩ : Pairs (Fin 4)) = ⟨(2, 3), by decide⟩ ↔
        g = 1 ∨ g = swap 0 1 := by decide +kernel
  have htr : ∀ p q : Pairs (Fin 4), ∃ g : Perm (Fin 4), g • p = q := by decide +kernel
  refine ⟨⟨⟨⟨(0, 1), by decide⟩⟩, ⟨htr⟩⟩, ?_, hst, fun h => ?_⟩
  · rw [card_pairs]; simp
  · have hm : swap (0 : Fin 4) 1 ∈
        stabilizer (Perm (Fin 4)) (⟨(2, 3), by decide⟩ : Pairs (Fin 4)) :=
      (hst _).mpr (Or.inr rfl)
    rw [h.2, Subgroup.mem_bot] at hm
    exact absurd hm (by decide)

theorem A4_part : Trans (alternatingGroup (Fin 4)) (Pairs (Fin 4)) ∧
    Regular (alternatingGroup (Fin 4)) (Pairs (Fin 4)) := by
  have htr : ∀ p q : Pairs (Fin 4), ∃ g : alternatingGroup (Fin 4), g • p = q := by
    decide +kernel
  have hfree : ∀ p : Pairs (Fin 4), ∀ g : alternatingGroup (Fin 4), g • p = p → g = 1 := by
    decide +kernel
  have t : Trans (alternatingGroup (Fin 4)) (Pairs (Fin 4)) :=
    ⟨⟨⟨(0, 1), by decide⟩⟩, ⟨htr⟩⟩
  refine ⟨t, t, fun p => ?_⟩
  rw [Subgroup.eq_bot_iff_forall]
  exact fun g hg => hfree p g hg

theorem D4_part : ¬ Trans D4 (Pairs (Fin 4)) ∧
    (∀ g : Perm (Fin 4), g ∈ D4 ∧ g 0 = 0 ↔ g = 1 ∨ g = s) ∧
    (∀ g : Perm (Fin 4), g ∈ D4 → g 0 = 0 → g 2 = 2 ∧ (g 1 = 1 ∨ g 1 = 3)) ∧ s 1 = 3 := by
  refine ⟨fun h => ?_, ?_, ?_, by decide⟩
  · have h8 : Nat.card D4 = 8 := by
      have : Nat.card D4 = Nat.card D :=
        Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
      rw [this, Nat.card_eq_fintype_card, Fintype.card_coe, D_card]
    have := partc (G := D4) (X := Fin 4) h
    rw [h8, Nat.card_fin] at this
    exact absurd this (by decide)
  · change ∀ g : Perm (Fin 4), g ∈ D ∧ g 0 = 0 ↔ g = 1 ∨ g = s
    decide
  · change ∀ g : Perm (Fin 4), g ∈ D → g 0 = 0 → g 2 = 2 ∧ (g 1 = 1 ∨ g 1 = 3)
    decide

/-- x.grp.actions.transitive-and-regular.15.solution -/
theorem sol15 :
    (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] [Nontrivial X],
      -- (a)
      (∃ A : MulAction G (Pairs X), letI := A
        ∀ (g : G) (q : Pairs X), (g • q).val = (g • q.val.1, g • q.val.2)) ∧
      -- (b)
      (Trans G (Pairs X) ↔ Trans G X ∧ ∃ x : X, StabTrans G x) ∧
      (Trans G (Pairs X) → ∀ x : X, StabTrans G x) ∧
      -- (c)
      (Finite G → Trans G (Pairs X) → Nat.card X * (Nat.card X - 1) ∣ Nat.card G)) ∧
    -- (d)
    (Trans (Perm (Fin 4)) (Pairs (Fin 4)) ∧ ¬ Regular (Perm (Fin 4)) (Pairs (Fin 4))) ∧
    (Trans (alternatingGroup (Fin 4)) (Pairs (Fin 4)) ∧
      Regular (alternatingGroup (Fin 4)) (Pairs (Fin 4))) ∧
    (D4 = Subgroup.closure {r, s} ∧ ¬ Trans D4 (Pairs (Fin 4))) := by
  refine ⟨fun G X _ _ _ => ⟨⟨inferInstance, fun _ _ => rfl⟩, ⟨fun h => ?_, fun h => ?_⟩,
    fun h => (partb.1 h).2, fun _ h => partc h⟩, ⟨S4_part.1, S4_part.2.2.2⟩, A4_part,
    D4_eq, D4_part.1⟩
  · obtain ⟨h1, h2⟩ := partb.1 h
    obtain ⟨x⟩ := h1.1
    exact ⟨h1, x, h2 x⟩
  · obtain ⟨h1, x, hx⟩ := h
    exact partb.2 x h1 hx

end Arche.Lessons.Sol.L3.B17
