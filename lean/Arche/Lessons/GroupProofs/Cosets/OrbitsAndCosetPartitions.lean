import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Setoid.Partition
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

/-!
# Conjugacy classes and cosets as partitions, and which subsets are cosets

Left cosets are written `g • (H : Set G)` and right cosets `op g • (H : Set G)`: the sets of all
`g * h` and of all `h * g` with `h ∈ H`. A partition is a set of non-empty blocks such that every
element lies in exactly one block (`Setoid.IsPartition`).
-/

namespace Arche.Lessons.GroupProofs.Cosets.OrbitsAndCosetPartitions

open MulOpposite
open scoped Pointwise

/-- The orbits of an action partition the set acted on. -/
theorem orbits_partition (M X : Type*) [Group M] [MulAction M X] :
    Setoid.IsPartition (Set.range fun x : X => MulAction.orbit M x) := by
  have h : (Set.range fun x : X => MulAction.orbit M x) = (MulAction.orbitRel M X).classes := by
    ext s
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
  rw [h]
  exact Setoid.isPartition_classes _

variable {G : Type*} [Group G]

/-! ## Conjugacy is an equivalence relation -/

/-- `y` is conjugate to `x`. -/
def Conjugate (x y : G) : Prop := ∃ g : G, y = g * x * g⁻¹

/-- Conjugacy is an equivalence relation, the class of `x` is the set of all `g x g⁻¹`, and these
classes partition the group. -/
def ConjugacyIsEquivalence (G : Type*) [Group G] : Prop :=
  Equivalence (Conjugate (G := G)) ∧
    (∀ x : G, {y | Conjugate x y} = Set.range fun g : G => g * x * g⁻¹) ∧
    Setoid.IsPartition (Set.range fun x : G => {y | Conjugate x y})

/-- `grp.cosets.conjugate.proof-three-axioms-from-e-inverse-product`. The identity gives
reflexivity, inverses give symmetry, products give transitivity. -/
theorem conjugacy_three_axioms : ConjugacyIsEquivalence G := by
  have equiv : Equivalence (Conjugate (G := G)) := by
    refine ⟨fun x => ⟨1, ?_⟩, ?_, ?_⟩
    · rw [inv_one, one_mul, mul_one]
    · rintro x y ⟨g, h⟩
      refine ⟨g⁻¹, ?_⟩
      have h' : g⁻¹ * y * g = x := by
        rw [h]
        calc g⁻¹ * (g * x * g⁻¹) * g = (g⁻¹ * g) * x * (g⁻¹ * g) := by simp only [mul_assoc]
          _ = x := by rw [inv_mul_cancel, one_mul, mul_one]
      rw [inv_inv, h']
    · rintro x y z ⟨g, rfl⟩ ⟨h, rfl⟩
      refine ⟨h * g, ?_⟩
      rw [mul_inv_rev]
      simp only [mul_assoc]
  refine ⟨equiv, fun x => ?_, ?_⟩
  · ext y
    exact exists_congr fun g => eq_comm
  · have h : (Set.range fun x : G => {y | Conjugate x y}) = Setoid.classes ⟨Conjugate, equiv⟩ := by
      ext s
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, Set.ext fun y => ⟨equiv.symm, equiv.symm⟩⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, Set.ext fun y => ⟨equiv.symm, equiv.symm⟩⟩
    rw [h]
    exact Setoid.isPartition_classes _

/-- The set `G` on which `G` acts by conjugation; a separate name keeps this action apart from
multiplication on the left. -/
def Points (G : Type*) : Type _ := G

/-- Conjugating by `h` and then by `g` is conjugating by `g h`, since `(g h)⁻¹ = h⁻¹ g⁻¹`. -/
theorem conjugate_twice (g h x : G) : g * h * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹ := by
  rw [mul_inv_rev]
  simp only [mul_assoc]

/-- The action of `G` on the set `G` by `g · x = g x g⁻¹`. -/
instance conjugationAction (G : Type*) [Group G] : MulAction G (Points G) where
  smul g x := (g * (show G from x) * g⁻¹ : G)
  one_smul x := by
    change (1 * (show G from x) * 1⁻¹ : G) = x
    rw [inv_one, one_mul, mul_one]
  mul_smul g h x := conjugate_twice g h x

/-- The orbit of `x` is the set of all `g x g⁻¹`. -/
theorem conjugation_orbit (x : G) :
    MulAction.orbit G (show Points G from x) = Set.range fun g : G => g * x * g⁻¹ := rfl

/-- Conjugate means in the same orbit. -/
theorem conjugate_iff_orbit (x y : G) :
    Conjugate x y ↔ MulAction.orbitRel G (Points G) y x :=
  exists_congr fun _ => ⟨fun h => h.symm, fun h => h.symm⟩

/-- `grp.cosets.conjugate.proof-orbits-of-conjugation`. Conjugate means in the same orbit of the
conjugation action, and the orbits of an action partition the set. -/
theorem conjugacy_orbits : ConjugacyIsEquivalence G := by
  have orbit_eq : ∀ x : G, {y | Conjugate x y} = Set.range fun g : G => g * x * g⁻¹ := by
    intro x
    rw [← conjugation_orbit]
    exact Set.ext fun y => conjugate_iff_orbit x y
  refine ⟨⟨fun x => ?_, fun h => ?_, fun h k => ?_⟩, orbit_eq, ?_⟩
  · exact (conjugate_iff_orbit _ _).mpr ((MulAction.orbitRel G (Points G)).refl x)
  · exact (conjugate_iff_orbit _ _).mpr
      ((MulAction.orbitRel G (Points G)).symm ((conjugate_iff_orbit _ _).mp h))
  · exact (conjugate_iff_orbit _ _).mpr ((MulAction.orbitRel G (Points G)).trans
      ((conjugate_iff_orbit _ _).mp k) ((conjugate_iff_orbit _ _).mp h))
  · simp only [orbit_eq]
    exact orbits_partition G (Points G)

/-! ## The cosets partition the group -/

/-- The distinct left cosets of `H` form a partition of `G`, and so do the distinct right cosets. -/
def CosetsPartition (H : Subgroup G) : Prop :=
  Setoid.IsPartition (Set.range fun g : G => g • (H : Set G)) ∧
    Setoid.IsPartition (Set.range fun g : G => op g • (H : Set G))

/-- `H` acts on the set `G` by `h · g = g h⁻¹`. -/
abbrev rightTranslation (H : Subgroup G) : MulAction H G where
  smul h g := g * (h : G)⁻¹
  one_smul g := by
    change g * ((1 : H) : G)⁻¹ = g
    rw [Subgroup.coe_one, inv_one, mul_one]
  mul_smul h k g := by
    change g * ((h * k : H) : G)⁻¹ = g * (k : G)⁻¹ * (h : G)⁻¹
    rw [Subgroup.coe_mul, mul_inv_rev, mul_assoc]

/-- `H` acts on the set `G` by `h · g = h g`. -/
abbrev leftTranslation (H : Subgroup G) : MulAction H G where
  smul h g := (h : G) * g
  one_smul g := one_mul g
  mul_smul h k g := mul_assoc (h : G) k g

/-- `grp.cosets.coset.proof-orbits-of-right-multiplication`. The left cosets are the orbits of
`h · g = g h⁻¹`, since `H⁻¹ = H`; the right cosets are the orbits of `h · g = h g`. -/
theorem cosets_partition_orbits (H : Subgroup G) : CosetsPartition H := by
  constructor
  · let _ := rightTranslation H
    have orbit_eq : ∀ g : G, MulAction.orbit H g = g • (H : Set G) := by
      intro g
      ext x
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨(h : G)⁻¹, H.inv_mem h.2, rfl⟩
      · rintro ⟨h, hh, rfl⟩
        exact ⟨⟨h⁻¹, H.inv_mem hh⟩, congrArg (g * ·) (inv_inv h)⟩
    have h := orbits_partition H G
    simpa only [orbit_eq] using h
  · let _ := leftTranslation H
    have orbit_eq : ∀ g : G, MulAction.orbit H g = op g • (H : Set G) := by
      intro g
      ext x
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨h, h.2, rfl⟩
      · rintro ⟨h, hh, rfl⟩
        exact ⟨⟨h, hh⟩, rfl⟩
    have h := orbits_partition H G
    simpa only [orbit_eq] using h

omit [Group G] in
/-- Blocks that cover, each containing its index, and that coincide as soon as they meet, form a
partition. -/
theorem partition_of_overlap (F : G → Set G) (cover : ∀ g, g ∈ F g)
    (meet : ∀ a b x, x ∈ F a → x ∈ F b → F a = F b) : Setoid.IsPartition (Set.range F) := by
  constructor
  · rintro ⟨g, hg⟩
    have := cover g
    rw [hg] at this
    exact this
  · intro x
    refine ⟨F x, ⟨⟨x, rfl⟩, cover x⟩, ?_⟩
    rintro _ ⟨⟨a, rfl⟩, ha⟩
    exact meet a x x ha (cover x)

/-- `H` absorbs its own elements on the left. -/
theorem absorb_left (H : Subgroup G) {m : G} (hm : m ∈ H) : m • (H : Set G) = H := by
  ext x
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact H.mul_mem hm hh
  · intro hx
    exact ⟨m⁻¹ * x, H.mul_mem (H.inv_mem hm) hx, mul_inv_cancel_left m x⟩

/-- `H` absorbs its own elements on the right. -/
theorem absorb_right (H : Subgroup G) {m : G} (hm : m ∈ H) : op m • (H : Set G) = H := by
  ext x
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact H.mul_mem hh hm
  · intro hx
    exact ⟨x * m⁻¹, H.mul_mem hx (H.inv_mem hm), inv_mul_cancel_right x m⟩

/-- Two left cosets with a common element are equal. -/
theorem left_overlap (H : Subgroup G) (a b x : G) (ha : x ∈ a • (H : Set G))
    (hb : x ∈ b • (H : Set G)) : a • (H : Set G) = b • (H : Set G) := by
  obtain ⟨h, hh, e⟩ := ha
  obtain ⟨k, hk, e'⟩ := hb
  have e : a * h = x := e
  have e' : b * k = x := e'
  have hab : a = b * (k * h⁻¹) := by
    rw [← mul_assoc, e', ← e, mul_inv_cancel_right]
  rw [hab, mul_smul, absorb_left H (H.mul_mem hk (H.inv_mem hh))]

/-- Two right cosets with a common element are equal. -/
theorem right_overlap (H : Subgroup G) (a b x : G) (ha : x ∈ op a • (H : Set G))
    (hb : x ∈ op b • (H : Set G)) : op a • (H : Set G) = op b • (H : Set G) := by
  obtain ⟨h, hh, e⟩ := ha
  obtain ⟨k, hk, e'⟩ := hb
  have e : h * a = x := e
  have e' : k * b = x := e'
  have hab : a = h⁻¹ * k * b := by
    rw [mul_assoc, e', ← e, inv_mul_cancel_left]
  rw [hab, op_mul, mul_smul, absorb_right H (H.mul_mem (H.inv_mem hh) hk)]

theorem self_mem_left (H : Subgroup G) (g : G) : g ∈ g • (H : Set G) :=
  ⟨1, H.one_mem, mul_one g⟩

theorem self_mem_right (H : Subgroup G) (g : G) : g ∈ op g • (H : Set G) :=
  ⟨1, H.one_mem, one_mul g⟩

/-- `grp.cosets.coset.proof-overlapping-cosets-coincide`. Each `g` lies in its own coset, and from
`a h = b k` one gets `a = b (k h⁻¹)`, whose second factor is absorbed by `H`. -/
theorem cosets_partition_overlap (H : Subgroup G) : CosetsPartition H :=
  ⟨partition_of_overlap _ (self_mem_left H) (left_overlap H),
    partition_of_overlap _ (self_mem_right H) (right_overlap H)⟩

/-! ## Which subsets are cosets -/

/-- `S` is a left coset of some subgroup. -/
def IsLeftCoset (S : Set G) : Prop := ∃ (K : Subgroup G) (g : G), S = g • (K : Set G)

/-- `S` is a right coset of some subgroup. -/
def IsRightCoset (S : Set G) : Prop := ∃ (K : Subgroup G) (g : G), S = op g • (K : Set G)

/-- `S` is closed under `(a, b, c) ↦ a b⁻¹ c`. -/
def Ternary (S : Set G) : Prop := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a * b⁻¹ * c ∈ S

theorem left_ternary {S : Set G} (h : IsLeftCoset S) : Ternary S := by
  obtain ⟨K, g, rfl⟩ := h
  rintro _ ⟨k₁, h₁, rfl⟩ _ ⟨k₂, h₂, rfl⟩ _ ⟨k₃, h₃, rfl⟩
  refine ⟨k₁ * k₂⁻¹ * k₃, K.mul_mem (K.mul_mem h₁ (K.inv_mem h₂)) h₃, ?_⟩
  change g * (k₁ * k₂⁻¹ * k₃) = g * k₁ * (g * k₂)⁻¹ * (g * k₃)
  rw [mul_inv_rev]
  simp only [mul_assoc, inv_mul_cancel_left]

theorem right_ternary {S : Set G} (h : IsRightCoset S) : Ternary S := by
  obtain ⟨K, g, rfl⟩ := h
  rintro _ ⟨k₁, h₁, rfl⟩ _ ⟨k₂, h₂, rfl⟩ _ ⟨k₃, h₃, rfl⟩
  refine ⟨k₁ * k₂⁻¹ * k₃, K.mul_mem (K.mul_mem h₁ (K.inv_mem h₂)) h₃, ?_⟩
  change k₁ * k₂⁻¹ * k₃ * g = k₁ * g * (k₂ * g)⁻¹ * (k₃ * g)
  rw [mul_inv_rev]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- `s⁻¹ S` is a subgroup, by the one-step test. -/
def leftGroup {S : Set G} (hS : Ternary S) {s : G} (hs : s ∈ S) : Subgroup G :=
  Subgroup.ofDiv (s⁻¹ • S) ⟨1, s, hs, inv_mul_cancel s⟩ (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ⟨a * b⁻¹ * s, hS a ha b hb s hs, ?_⟩
    change s⁻¹ * (a * b⁻¹ * s) = s⁻¹ * a * (s⁻¹ * b)⁻¹
    rw [mul_inv_rev, inv_inv]
    simp only [mul_assoc])

/-- `S s⁻¹` is a subgroup, by the one-step test. -/
def rightGroup {S : Set G} (hS : Ternary S) {s : G} (hs : s ∈ S) : Subgroup G :=
  Subgroup.ofDiv (op s⁻¹ • S) ⟨1, s, hs, mul_inv_cancel s⟩ (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ⟨a * b⁻¹ * s, hS a ha b hb s hs, ?_⟩
    change a * b⁻¹ * s * s⁻¹ = a * s⁻¹ * (b * s⁻¹)⁻¹
    rw [mul_inv_rev, inv_inv]
    simp only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left])

theorem left_back (S : Set G) (s : G) : s • (s⁻¹ • S) = S := by
  rw [← mul_smul, mul_inv_cancel, one_smul]

theorem right_back (S : Set G) (s : G) : op s • (op s⁻¹ • S) = S := by
  rw [← mul_smul, ← op_mul, inv_mul_cancel, op_one, one_smul]

/-- `grp.cosets.cosets-characterised.proof-translate-back-to-a-subgroup`. Cosets satisfy the ternary
condition by computation; conversely the condition makes the translates `s⁻¹ S` and `S s⁻¹` pass the
one-step subgroup test. Uniqueness: an element of a coset represents it. -/
theorem cosets_characterised :
    -- 1
    (∀ (H : Subgroup G) (g : G),
      ((∃ K : Subgroup G, g • (H : Set G) = K) ↔ g ∈ H) ∧ (g ∈ H → g • (H : Set G) = H)) ∧
    -- 2
    (∀ S : Set G, S.Nonempty →
      (IsLeftCoset S ↔ IsRightCoset S) ∧ (IsRightCoset S ↔ Ternary S) ∧
      (Ternary S → ∀ s ∈ S,
        ((∃ K : Subgroup G, (K : Set G) = s⁻¹ • S ∧ S = s • (K : Set G)) ∧
          ∀ (K : Subgroup G) (g : G), S = g • (K : Set G) → (K : Set G) = s⁻¹ • S) ∧
        ((∃ L : Subgroup G, (L : Set G) = op s⁻¹ • S ∧ S = op s • (L : Set G)) ∧
          ∀ (L : Subgroup G) (g : G), S = op g • (L : Set G) → (L : Set G) = op s⁻¹ • S) ∧
        op s⁻¹ • S = op s⁻¹ • (s • (s⁻¹ • S)))) ∧
    -- the cosets are exactly the non-empty ternary-closed subsets
    ((∀ S : Set G, IsLeftCoset S ↔ S.Nonempty ∧ Ternary S) ∧
      (∀ S : Set G, IsRightCoset S ↔ S.Nonempty ∧ Ternary S) ∧
      (∀ (H : Subgroup G) (g : G), IsRightCoset (g • (H : Set G))) ∧
      ∀ (H : Subgroup G) (g : G), IsLeftCoset (op g • (H : Set G))) := by
  have toLeft : ∀ S : Set G, S.Nonempty → Ternary S → IsLeftCoset S := by
    rintro S ⟨s, hs⟩ hS
    exact ⟨leftGroup hS hs, s, (left_back S s).symm⟩
  have toRight : ∀ S : Set G, S.Nonempty → Ternary S → IsRightCoset S := by
    rintro S ⟨s, hs⟩ hS
    exact ⟨rightGroup hS hs, s, (right_back S s).symm⟩
  have leftNe : ∀ S : Set G, IsLeftCoset S → S.Nonempty := by
    rintro _ ⟨K, g, rfl⟩
    exact ⟨g, self_mem_left K g⟩
  have rightNe : ∀ S : Set G, IsRightCoset S → S.Nonempty := by
    rintro _ ⟨K, g, rfl⟩
    exact ⟨g, self_mem_right K g⟩
  refine ⟨fun H g => ⟨⟨?_, fun hg => ⟨H, absorb_left H hg⟩⟩, absorb_left H⟩, fun S hne => ⟨⟨?_, ?_⟩,
    ⟨right_ternary, toRight S hne⟩, fun hS s hs => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩⟩,
    fun S => ⟨fun h => ⟨leftNe S h, left_ternary h⟩, fun h => toLeft S h.1 h.2⟩,
    fun S => ⟨fun h => ⟨rightNe S h, right_ternary h⟩, fun h => toRight S h.1 h.2⟩, ?_, ?_⟩
  · rintro ⟨K, hK⟩
    have one_mem : (1 : G) ∈ g • (H : Set G) := by
      rw [hK]
      exact K.one_mem
    have e : g • (H : Set G) = H := by
      rw [left_overlap H g 1 1 one_mem (self_mem_left H 1), one_smul]
    have hg := self_mem_left H g
    rwa [e] at hg
  · exact fun h => toRight S hne (left_ternary h)
  · exact fun h => toLeft S hne (right_ternary h)
  · exact ⟨leftGroup hS hs, rfl, (left_back S s).symm⟩
  · intro K g h
    have hs' : s ∈ g • (K : Set G) := h ▸ hs
    rw [h, left_overlap K g s s hs' (self_mem_left K s), ← mul_smul, inv_mul_cancel, one_smul]
  · exact ⟨rightGroup hS hs, rfl, (right_back S s).symm⟩
  · intro L g h
    have hs' : s ∈ op g • (L : Set G) := h ▸ hs
    rw [h, right_overlap L g s s hs' (self_mem_right L s), ← mul_smul, ← op_mul, mul_inv_cancel,
      op_one, one_smul]
  · rw [left_back]
  · exact fun H g => toRight _ ⟨g, self_mem_left H g⟩ (left_ternary ⟨H, g, rfl⟩)
  · exact fun H g => toLeft _ ⟨g, self_mem_right H g⟩ (right_ternary ⟨H, g, rfl⟩)

/-! ## Coprime orders -/

/-- `grp.cosets.coprime-orders-meet-trivially.proof-intersection-is-a-subgroup-of-both`. Lagrange's
theorem in `H` and in `K` bounds the order of the intersection. -/
theorem coprime_orders_meet_trivially (H K : Subgroup G) [Finite H] [Finite K] :
    Nat.card (H ⊓ K : Subgroup G) ∣ Nat.gcd (Nat.card H) (Nat.card K) ∧
      (Nat.Coprime (Nat.card H) (Nat.card K) → ((H : Set G) ∩ K = {1})) := by
  have divides : Nat.card (H ⊓ K : Subgroup G) ∣ Nat.gcd (Nat.card H) (Nat.card K) :=
    Nat.dvd_gcd (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right)
  refine ⟨divides, fun coprime => ?_⟩
  rw [coprime.gcd_eq_one, Nat.dvd_one] at divides
  have h := Subgroup.eq_bot_of_card_eq _ divides
  rw [← Subgroup.coe_inf, h, Subgroup.coe_bot]

/-- `grp.cosets.coprime-order-lifting.proof-take-a-power-in-the-same-coset`. With `d` the order of
`g ^ k` in `N`, take `s > 0` divisible by `d` and congruent to `1` modulo `k`; then `g ^ s` lies in
`g N`, its `k`-th power is `1`, and its image has order `k`. -/
theorem coprime_order_lifting (N : Subgroup G) [N.Normal] [Finite N] (g : G) (k : ℕ)
    (hk : 0 < k) (order : orderOf (g : G ⧸ N) = k) (coprime : Nat.Coprime k (Nat.card N)) :
    ∃ y ∈ g • (N : Set G), orderOf y = k := by
  have hgk : g ^ k ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← order, pow_orderOf_eq_one]
  obtain ⟨d, hd⟩ : ∃ d, d = orderOf (⟨g ^ k, hgk⟩ : N) := ⟨_, rfl⟩
  have d_dvd : d ∣ Nat.card N := hd ▸ orderOf_dvd_natCard _
  have d_pos : 0 < d := hd ▸ orderOf_pos _
  have gkd : (g ^ k) ^ d = 1 := by
    have h := pow_orderOf_eq_one (⟨g ^ k, hgk⟩ : N)
    rw [← hd] at h
    exact congrArg Subtype.val h
  have dk : Nat.Coprime d k := (coprime.coprime_dvd_right d_dvd).symm
  obtain ⟨s, s_pos, ⟨t, ht⟩, hs⟩ : ∃ s, 0 < s ∧ d ∣ s ∧ s ≡ 1 [MOD k] := by
    obtain ⟨z, hz, hz'⟩ := Nat.chineseRemainder dk 0 1
    refine ⟨z + d * k, Nat.add_pos_right z (Nat.mul_pos d_pos hk),
      dvd_add ((Nat.modEq_zero_iff_dvd).mp hz) (dvd_mul_right d k), ?_⟩
    exact (Nat.add_mul_mod_self_right z d k).trans hz'
  have image : ((g ^ s : G) : G ⧸ N) = (g : G ⧸ N) := by
    rw [QuotientGroup.mk_pow]
    nth_rewrite 2 [← pow_one (g : G ⧸ N)]
    rw [pow_eq_pow_iff_modEq, order]
    exact hs
  refine ⟨g ^ s, ?_, Nat.dvd_antisymm ?_ ?_⟩
  · exact ⟨g⁻¹ * g ^ s, QuotientGroup.eq.mp image.symm, mul_inv_cancel_left g _⟩
  · refine orderOf_dvd_of_pow_eq_one ?_
    calc (g ^ s) ^ k = ((g ^ k) ^ d) ^ t := by
          rw [ht, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 1
          ring
      _ = 1 := by rw [gkd, one_pow]
  · have h := orderOf_map_dvd (QuotientGroup.mk' N) (g ^ s)
    rwa [QuotientGroup.mk'_apply, image, order] at h

end Arche.Lessons.GroupProofs.Cosets.OrbitsAndCosetPartitions
