import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic

/-! Certificates for the fixed drills of
`library/drills/dev.grp.actions.coset-spaces.conjugate-subgroups.yaml`.

The points `1, 2, 3, 4` of a drill are `0, 1, 2, 3` here. Products of permutations are read from the
right, as in Mathlib. `G ⧸ H` is the set of left cosets, on which `G` acts from the left. -/

set_option autoImplicit false

namespace Arche.Drills.Items.ConjugateSubgroups

open MulAction Subgroup

/-- Two actions of `G` are isomorphic: some bijection of the points respects the action. -/
def Iso (G : Type*) [Group G] (X Y : Type*) [MulAction G X] [MulAction G Y] : Prop :=
  ∃ e : X ≃ Y, ∀ (g : G) (x : X), e (g • x) = g • e x

/-- The set of the conjugates `aHa⁻¹` of `H`, itself included. -/
def conjugates {G : Type*} [Group G] (H : Subgroup G) : Set (Subgroup G) :=
  {K | ∃ a : G, (K : Set G) = (fun h => a * h * a⁻¹) '' (H : Set G)}

/-- The subgroup whose elements are listed in `S`. -/
def listed {G : Type*} [Group G] (S : Finset G)
    (h : 1 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ ∀ x ∈ S, x⁻¹ ∈ S) : Subgroup G where
  carrier := S
  one_mem' := h.1
  mul_mem' hx hy := h.2.1 _ hx _ hy
  inv_mem' hx := h.2.2 _ hx

/-! ### At another point -/

/-- Drill `which-way`. For every action, if `a` leaves `x` in its place and `g • y = x`, then `g⁻¹ag`
leaves `y` in its place: `g` carries `y` to `x`, `a` leaves `x`, `g⁻¹` carries `x` back to `y`. None of
`gag⁻¹`, `ga`, `a` is sure to do so; each of them fails for `S₃` on three points. -/
theorem which_way :
    (∀ (G X : Type*) [Group G] [MulAction G X] (a g : G) (x y : X), a • x = x → g • y = x →
      (g⁻¹ * a * g) • y = y ∧ g⁻¹ • x = y) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X] (a g : G) (x y : X), a • x = x → g • y = x →
      (g * a * g⁻¹) • y = y) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X] (a g : G) (x y : X), a • x = x → g • y = x →
      (g * a) • y = y) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X] (a g : G) (x y : X), a • x = x → g • y = x →
      a • y = y) := by
  refine ⟨?_, fun H => ?_, fun H => ?_, fun H => ?_⟩
  · intro G X _ _ a g x y ha hg
    have h : g⁻¹ • x = y := by rw [← hg, inv_smul_smul]
    exact ⟨by rw [mul_smul, mul_smul, hg, ha, h], h⟩
  · exact absurd (H (Equiv.Perm (Fin 3)) (Fin 3) (Equiv.swap 0 1) c[0, 2, 1] 2 0
      (by decide) (by decide)) (by decide)
  · exact absurd (H (Equiv.Perm (Fin 3)) (Fin 3) (Equiv.swap 0 1) (Equiv.swap 0 2) 2 0
      (by decide) (by decide)) (by decide)
  · exact absurd (H (Equiv.Perm (Fin 3)) (Fin 3) (Equiv.swap 0 1) (Equiv.swap 0 2) 2 0
      (by decide) (by decide)) (by decide)

/-- Drill `one-point-is-enough`. If an abelian group acts and any point can be carried to any other, an
element that leaves one point in its place leaves all in their places. In every group `gag⁻¹` leaves
`g • x` in its place if `a` leaves `x`, and in an abelian group `gag⁻¹ = a`. For `S₃` on three points
it fails: `(1 2)` leaves `3` in its place and moves `1`. -/
theorem one_point_is_enough :
    (∀ (G X : Type*) [CommGroup G] [MulAction G X], (∀ x y : X, ∃ g : G, g • x = y) →
      ∀ (a : G) (x : X), a • x = x → ∀ y : X, a • y = y) ∧
    (∀ (G X : Type*) [Group G] [MulAction G X] (a g : G) (x : X), a • x = x →
      (g * a * g⁻¹) • (g • x) = g • x) ∧
    (∀ (G : Type*) [CommGroup G] (a g : G), g * a * g⁻¹ = a) ∧
    ((∀ x y : Fin 3, ∃ g : Equiv.Perm (Fin 3), g • x = y) ∧
      (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) • (2 : Fin 3) = 2 ∧
      (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) • (0 : Fin 3) ≠ 0) := by
  refine ⟨?_, ?_, fun G _ a g => by rw [mul_comm g, mul_inv_cancel_right],
    fun x y => ⟨Equiv.swap x y, Equiv.swap_apply_left x y⟩, by decide, by decide⟩
  · intro G X _ _ ht a x ha y
    obtain ⟨g, rfl⟩ := ht x y
    rw [← mul_smul, mul_comm, mul_smul, ha]
  · intro G X _ _ a g x ha
    rw [mul_smul, inv_smul_smul, mul_smul, ha]

/-! ### Two elements, one map -/

/-- `a⁻¹Ha = K`. -/
def Carries {G : Type*} [Group G] (H K : Subgroup G) (a : G) : Prop :=
  (fun h => a⁻¹ * h * a) '' (H : Set G) = K

/-- `f` is the map `gH ↦ gaK`. -/
def IsRule {G : Type*} [Group G] (H K : Subgroup G) (a : G) (f : G ⧸ H → G ⧸ K) : Prop :=
  ∀ g : G, f (g : G ⧸ H) = ((g * a : G) : G ⧸ K)

/-- If `a⁻¹Ha = K`, the rule `gH ↦ gaK` does not depend on the name `g`. -/
theorem exists_rule {G : Type*} [Group G] {H K : Subgroup G} {a : G} (h : Carries H K a) :
    ∃ f : G ⧸ H → G ⧸ K, IsRule H K a f := by
  refine ⟨Quotient.lift (fun g : G => ((g * a : G) : G ⧸ K)) ?_, fun g => rfl⟩
  intro g g' hg
  rw [QuotientGroup.eq]
  have : g⁻¹ * g' ∈ H := QuotientGroup.leftRel_apply.1 hg
  have k := h.subset ⟨_, this, rfl⟩
  simpa [mul_assoc] using k

/-- Two such maps agree exactly when `aK = bK`. -/
theorem rule_eq_iff {G : Type*} [Group G] {H K : Subgroup G} {a b : G} {f f' : G ⧸ H → G ⧸ K}
    (hf : IsRule H K a f) (hf' : IsRule H K b f') : f = f' ↔ (a : G ⧸ K) = (b : G ⧸ K) := by
  constructor
  · intro h
    have := hf 1
    rw [h, hf' 1, one_mul, one_mul] at this
    exact this.symm
  · intro h
    funext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [hf g, hf' g, QuotientGroup.eq]
    rw [QuotientGroup.eq] at h
    simpa [mul_assoc] using h

/-- If `a⁻¹Ha = K`, then `aK = Ha`. -/
theorem left_eq_right {G : Type*} [Group G] {H K : Subgroup G} {a : G} (h : Carries H K a) :
    (fun k => a * k) '' (K : Set G) = (fun x => x * a) '' (H : Set G) := by
  rw [← h, Set.image_image]
  exact Set.image_congr fun x _ => by group

/-- In the symmetry group of a square, the subgroup generated by the reflection `sr 0`. -/
def D0 : Subgroup (DihedralGroup 4) := listed {1, .sr 0} (by decide)

/-- In the symmetry group of a square, the subgroup generated by the reflection `sr 2`. -/
def D2 : Subgroup (DihedralGroup 4) := listed {1, .sr 2} (by decide)

theorem carries_D (a : DihedralGroup 4)
    (h : ∀ x, (∃ y ∈ ({1, .sr 0} : Finset (DihedralGroup 4)), a⁻¹ * y * a = x) ↔
      x ∈ ({1, .sr 2} : Finset (DihedralGroup 4))) : Carries D0 D2 a :=
  Set.ext h

/-- Drill `when-two-maps-agree`. Let `a⁻¹Ha = K = b⁻¹Hb`, in any group. The maps `gH ↦ gaK` and
`gH ↦ gbK` exist, and they are the same exactly when `aK = bK`, which here says the same as `Ha = Hb`,
since `aK = Ha` and `bK = Hb`. The condition `a = b` is sufficient and not necessary; `aH = bH` is
neither necessary nor sufficient; and the maps do not always agree. For `H = K = {e}` they agree only
if `a = b`, so that they differ for suitable `a` and `b` in every group with more than one element. -/
theorem when_two_maps_agree :
    (∀ (G : Type*) [Group G] (H K : Subgroup G) (a b : G), Carries H K a → Carries H K b →
      (∃ f, IsRule H K a f) ∧ (∃ f, IsRule H K b f) ∧
      (fun k => a * k) '' (K : Set G) = (fun x => x * a) '' (H : Set G) ∧
      ∀ f f', IsRule H K a f → IsRule H K b f' →
        (f = f' ↔ (fun k => a * k) '' (K : Set G) = (fun k => b * k) '' (K : Set G)) ∧
        (f = f' ↔ (fun x => x * a) '' (H : Set G) = (fun x => x * b) '' (H : Set G)) ∧
        (a = b → f = f')) ∧
    (¬ ∀ (G : Type) [Group G] (H K : Subgroup G) (a b : G), Carries H K a → Carries H K b →
      ∀ f f', IsRule H K a f → IsRule H K b f' → f = f' → a = b) ∧
    (¬ ∀ (G : Type) [Group G] (H K : Subgroup G) (a b : G), Carries H K a → Carries H K b →
      ∀ f f', IsRule H K a f → IsRule H K b f' → f = f' → (a : G ⧸ H) = (b : G ⧸ H)) ∧
    (¬ ∀ (G : Type) [Group G] (H K : Subgroup G) (a b : G), Carries H K a → Carries H K b →
      ∀ f f', IsRule H K a f → IsRule H K b f' → (a : G ⧸ H) = (b : G ⧸ H) → f = f') ∧
    (¬ ∀ (G : Type) [Group G] (H K : Subgroup G) (a b : G), Carries H K a → Carries H K b →
      ∀ f f', IsRule H K a f → IsRule H K b f' → f = f') ∧
    (∀ (G : Type*) [CommGroup G] (a b : G), Carries (⊥ : Subgroup G) ⊥ a ∧
      ∀ f f', IsRule (⊥ : Subgroup G) ⊥ a f → IsRule (⊥ : Subgroup G) ⊥ b f' →
        (f = f' ↔ a = b)) := by
  have coset : ∀ (G : Type _) [Group G] (K : Subgroup G) (a b : G), (a : G ⧸ K) = (b : G ⧸ K) ↔
      (fun k => a * k) '' (K : Set G) = (fun k => b * k) '' (K : Set G) := by
    intro G _ K a b
    rw [QuotientGroup.eq]
    constructor
    · intro h
      ext x
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨b⁻¹ * a * k, K.mul_mem (by simpa using K.inv_mem h) hk, by simp [mul_assoc]⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨a⁻¹ * b * k, K.mul_mem h hk, by simp [mul_assoc]⟩
    · intro h
      obtain ⟨k, hk, e⟩ := h.superset ⟨1, K.one_mem, rfl⟩
      have : a⁻¹ * b = k := by simp only [mul_one] at e; rw [← e, inv_mul_cancel_left]
      exact this ▸ hk
  have c1 : Carries D0 D2 (.r 1) := carries_D _ (by decide)
  have c2 : Carries D0 D2 (.r 1 * .sr 2) := carries_D _ (by decide)
  have c3 : Carries D0 D2 (.r 1 * .sr 0) := carries_D _ (by decide)
  obtain ⟨f1, h1⟩ := exists_rule c1
  obtain ⟨f2, h2⟩ := exists_rule c2
  obtain ⟨f3, h3⟩ := exists_rule c3
  have e12 : f1 = f2 := (rule_eq_iff h1 h2).2 (QuotientGroup.eq.2 (by
    change _ ∈ ({1, .sr 2} : Finset (DihedralGroup 4)); decide))
  have n13 : f1 ≠ f3 := fun h => by
    have := QuotientGroup.eq.1 ((rule_eq_iff h1 h3).1 h)
    revert this
    change ¬ _ ∈ ({1, .sr 2} : Finset (DihedralGroup 4)); decide
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · intro G _ H K a b ha hb
    refine ⟨exists_rule ha, exists_rule hb, left_eq_right ha, fun f f' hf hf' => ⟨?_, ?_, ?_⟩⟩
    · rw [rule_eq_iff hf hf', coset]
    · rw [rule_eq_iff hf hf', coset, left_eq_right ha, left_eq_right hb]
    · rintro rfl
      exact (rule_eq_iff hf hf').2 rfl
  · exact absurd (h _ D0 D2 _ _ c1 c2 f1 f2 h1 h2 e12) (by decide)
  · have := QuotientGroup.eq.1 (h _ D0 D2 _ _ c1 c2 f1 f2 h1 h2 e12)
    revert this
    change ¬ _ ∈ ({1, .sr 0} : Finset (DihedralGroup 4)); decide
  · refine n13 (h _ D0 D2 _ _ c1 c3 f1 f3 h1 h3 (QuotientGroup.eq.2 ?_))
    change _ ∈ ({1, .sr 0} : Finset (DihedralGroup 4)); decide
  · exact n13 (h _ D0 D2 _ _ c1 c3 f1 f3 h1 h3)
  · intro G _ a b
    refine ⟨by simp [Carries], fun f f' hf hf' => ?_⟩
    rw [rule_eq_iff hf hf', QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one]

/-! ### Make the list -/

/-- A transitive action of `G` on a non-empty set. -/
structure TransitiveAction (G : Type) [Group G] where
  /-- the set of points -/
  space : Type
  /-- the action -/
  act : MulAction G space
  inhabited : Nonempty space
  transitive : ∀ x y : space, ∃ g : G, g • x = y

attribute [instance] TransitiveAction.act

/-- Two transitive actions count once if they differ only in the names of the points. -/
local instance sameAction (G : Type) [Group G] : Setoid (TransitiveAction G) where
  r X Y := Iso G X.space Y.space
  iseqv :=
    { refl := fun _ => ⟨Equiv.refl _, fun _ _ => rfl⟩
      symm := fun ⟨e, he⟩ => ⟨e.symm, fun g y => e.injective (by simp [he])⟩
      trans := fun ⟨e, he⟩ ⟨e', he'⟩ => ⟨e.trans e', fun g x => by simp [he, he']⟩ }

/-- An isomorphism of actions keeps the stabiliser of every point. -/
theorem stabilizer_iso {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y] (e : X ≃ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = g • e x) (x : X) :
    stabilizer G (e x) = stabilizer G x := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← he, e.injective.eq_iff]

/-- A transitive action is the action on the left cosets of the stabiliser of any of its points. -/
theorem iso_cosets {G X : Type*} [Group G] [MulAction G X]
    (ht : ∀ x y : X, ∃ g : G, g • x = y) (x : X) : Iso G (G ⧸ stabilizer G x) X := by
  refine ⟨Equiv.ofBijective (ofQuotientStabilizer G x)
    ⟨injective_ofQuotientStabilizer G x, fun y => ?_⟩, fun g q => ofQuotientStabilizer_smul G x g q⟩
  obtain ⟨g, hg⟩ := ht x y
  exact ⟨(g : G ⧸ stabilizer G x), hg⟩

/-- In an abelian group different subgroups give different actions. -/
theorem eq_of_iso {G : Type*} [CommGroup G] {H K : Subgroup G} (h : Iso G (G ⧸ H) (G ⧸ K)) :
    H = K := by
  obtain ⟨e, he⟩ := h
  have st : ∀ (L : Subgroup G) (q : G ⧸ L), stabilizer G q = L := by
    intro L q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    ext a
    rw [mem_stabilizer_iff]
    change ((a * g : G) : G ⧸ L) = (g : G ⧸ L) ↔ a ∈ L
    rw [eq_comm, QuotientGroup.eq, mul_comm a, inv_mul_cancel_left]
  have := stabilizer_iso e he ((1 : G) : G ⧸ H)
  rwa [st, st, eq_comm] at this

/-- The action on the left cosets of `H`. -/
def onCosets {G : Type} [Group G] (H : Subgroup G) : TransitiveAction G where
  space := G ⧸ H
  act := inferInstance
  inhabited := inferInstance
  transitive x y := exists_smul_eq G x y

/-- For an abelian group the subgroups list the transitive actions, each once. -/
theorem list_bijective (G : Type) [CommGroup G] :
    Function.Bijective fun H : Subgroup G => (⟦onCosets H⟧ : Quotient (sameAction G)) := by
  refine ⟨fun H K h => eq_of_iso (Quotient.exact h), fun q => ?_⟩
  induction q using Quotient.inductionOn with
  | h X =>
    obtain ⟨x⟩ := X.inhabited
    exact ⟨stabilizer G x, Quotient.sound (iso_cosets X.transitive x)⟩

/-- A finite cyclic group has exactly one subgroup of each order that divides its own. -/
theorem cyclic_unique {G : Type*} [CommGroup G] [IsCyclic G] [Finite G] {d : ℕ}
    (hd : d ∣ Nat.card G) : ∃! H : Subgroup G, Nat.card H = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have pos : 0 < Nat.card G := Nat.card_pos
  refine ⟨zpowers (g ^ (Nat.card G / d)), ?_, fun K hK => ?_⟩
  · change Nat.card (zpowers (g ^ (Nat.card G / d))) = d
    rw [Nat.card_zpowers, orderOf_pow, orderOf_eq_card_of_forall_mem_zpowers hg,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd), Nat.div_div_self hd pos.ne']
  · rw [IsCyclic.subgroup_eq_iff_card_eq, hK, Nat.card_zpowers, orderOf_pow,
      orderOf_eq_card_of_forall_mem_zpowers hg, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
      Nat.div_div_self hd pos.ne']

/-- So it has as many subgroups as its order has divisors. -/
theorem cyclic_count (G : Type*) [CommGroup G] [IsCyclic G] [Finite G] :
    Nat.card (Subgroup G) = (Nat.card G).divisors.card := by
  rw [← Nat.card_eq_finsetCard]
  have pos : Nat.card G ≠ 0 := Nat.card_pos.ne'
  refine Nat.card_eq_of_bijective
    (fun H : Subgroup G => (⟨Nat.card H, Nat.mem_divisors.2 ⟨H.card_subgroup_dvd_card, pos⟩⟩ :
      (Nat.card G).divisors)) ⟨fun H K h => ?_, fun d => ?_⟩
  · exact IsCyclic.subgroup_eq_iff_card_eq.2 (congrArg Subtype.val h)
  · obtain ⟨H, hH, -⟩ := cyclic_unique (Nat.dvd_of_mem_divisors d.2)
    exact ⟨H, Subtype.ext hH⟩

/-- The subgroups of a finite group as the closed lists of elements. -/
noncomputable def subgroupEquiv (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Subgroup G ≃ {S : Finset G // 1 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ ∀ x ∈ S, x⁻¹ ∈ S} := by
  classical
  exact
  { toFun := fun H => ⟨Finset.univ.filter (· ∈ H), by simp,
      by simpa using fun x hx y hy => H.mul_mem hx hy, by simp⟩
    invFun := fun S => listed S.1 S.2
    left_inv := fun H => by ext x; change x ∈ Finset.univ.filter (· ∈ H) ↔ _; simp
    right_inv := fun S => by
      apply Subtype.ext
      ext x
      change x ∈ Finset.univ.filter (· ∈ listed S.1 S.2) ↔ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl }

/-- The residues modulo `n` under addition, written as a multiplicative group. -/
abbrev Z (n : ℕ) : Type := Multiplicative (ZMod n)

/-- The pairs of residues modulo `3` under addition, written as a multiplicative group. -/
abbrev Z33 : Type := Multiplicative (ZMod 3 × ZMod 3)

local instance : Fintype Z33 := inferInstanceAs (Fintype (ZMod 3 × ZMod 3))

local instance : DecidableEq Z33 := inferInstanceAs (DecidableEq (ZMod 3 × ZMod 3))

/-- The group of pairs of residues modulo `3` has six subgroups. -/
theorem card_Z33 : Nat.card (Subgroup Z33) = 6 := by
  rw [Nat.card_congr (subgroupEquiv Z33), Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

/-- Four of them have three elements. -/
theorem card_Z33_three : Nat.card {H : Subgroup Z33 // Nat.card H = 3} = 4 := by
  have e : {H : Subgroup Z33 // Nat.card H = 3} ≃
      {S : Finset Z33 // (1 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ ∀ x ∈ S, x⁻¹ ∈ S) ∧
        S.card = 3} :=
    ((subgroupEquiv Z33).subtypeEquiv (q := fun S => S.1.card = 3) fun H => by
      rw [show Nat.card H = (subgroupEquiv Z33 H).1.card by
        rw [← Nat.card_eq_finsetCard]
        exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [subgroupEquiv])]).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter _ fun S : Finset Z33 => S.card = 3)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

theorem Z33_cube : ∀ x : Z33, x ^ 3 = 1 := by decide

theorem card_Z33_ne : Nat.card {x : Z33 // x ≠ 1} = 8 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- Drill `count-transitive-actions`. Up to the names of the points, the residues modulo `7`, the
residues modulo `12` and the pairs of residues modulo `3` have `2`, `6` and `6` transitive actions on
non-empty sets. For every abelian group each transitive action, on a set of any size, is the action on
the left cosets of exactly one subgroup, and each subgroup gives such an action. The first group has
only the trivial subgroup and itself, the second has one subgroup of each order `1, 2, 3, 4, 6, 12`
and no others. In the third, of order `9`, eight elements have order `3`, a subgroup of order `3`
contains two of them, two different ones share only `e`, and there are four of these. -/
theorem count_transitive_actions :
    (Nat.card (Quotient (sameAction (Z 7))) = 2 ∧ Nat.card (Quotient (sameAction (Z 12))) = 6 ∧
      Nat.card (Quotient (sameAction Z33)) = 6) ∧
    (∀ (G X : Type*) [CommGroup G] [MulAction G X] [Nonempty X], (∀ x y : X, ∃ g : G, g • x = y) →
      ∃! H : Subgroup G, Iso G (G ⧸ H) X) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G), Nonempty (G ⧸ H) ∧
      ∀ x y : G ⧸ H, ∃ g : G, g • x = y) ∧
    ((∀ H : Subgroup (Z 7), H = ⊥ ∨ H = ⊤) ∧
      (∀ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), ∃! H : Subgroup (Z 12), Nat.card H = d) ∧
      (∀ H : Subgroup (Z 12), Nat.card H ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ))) ∧
    (Nat.card Z33 = 9 ∧ Nat.card {x : Z33 // orderOf x = 3} = 8 ∧
      (∀ H : Subgroup Z33, H = ⊥ ∨ H = ⊤ ∨ Nat.card H = 3) ∧
      (∀ H : Subgroup Z33, Nat.card H = 3 → Nat.card {x : Z33 // orderOf x = 3 ∧ x ∈ H} = 2) ∧
      (∀ H K : Subgroup Z33, Nat.card H = 3 → Nat.card K = 3 → H ≠ K → H ⊓ K = ⊥) ∧
      Nat.card {H : Subgroup Z33 // Nat.card H = 3} = 4) := by
  have c7 : Nat.card (Z 7) = 7 := by simp
  have c12 : Nat.card (Z 12) = 12 := by simp
  have c9 : Nat.card Z33 = 9 := by rw [Nat.card_eq_fintype_card]; decide
  have p3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have p7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have dv : ∀ (G : Type) [Group G] (n : ℕ) (H : Subgroup G), Nat.card G = n → Nat.card H ∣ n :=
    fun G _ n H h => h ▸ H.card_subgroup_dvd_card
  have ord : ∀ x : Z33, orderOf x = 3 ↔ x ≠ 1 := by
    intro x
    constructor
    · rintro h rfl
      simp at h
    · exact fun h => orderOf_eq_prime (Z33_cube x) h
  have list : ∀ G : Type, [CommGroup G] →
      Nat.card (Quotient (sameAction G)) = Nat.card (Subgroup G) :=
    fun G _ => (Nat.card_eq_of_bijective _ (list_bijective G)).symm
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun G _ H => ⟨inferInstance, fun x y => exists_smul_eq G x y⟩,
    ⟨?_, ?_, ?_⟩, c9, ?_, ?_, ?_, ?_, card_Z33_three⟩
  · rw [list, cyclic_count, c7]; decide
  · rw [list, cyclic_count, c12]; decide
  · rw [list, card_Z33]
  · intro G X _ _ hX ht
    obtain ⟨x⟩ := hX
    refine ⟨stabilizer G x, iso_cosets ht x, fun K hK => ?_⟩
    obtain ⟨e, he⟩ := hK
    obtain ⟨e', he'⟩ := iso_cosets ht x
    exact eq_of_iso ⟨e.trans e'.symm, fun g q => e'.injective (by simp [he, he'])⟩
  · intro H
    have := H.card_subgroup_dvd_card
    rw [c7] at this
    rcases (Nat.dvd_prime p7.out).1 this with h | h
    · exact Or.inl (Subgroup.card_eq_one.1 h)
    · exact Or.inr (Subgroup.card_eq_iff_eq_top H |>.1 (h.trans c7.symm))
  · intro d hd
    exact cyclic_unique (by rw [c12]; revert d; decide)
  · intro H
    have h : Nat.card H ∈ Nat.divisors 12 :=
      Nat.mem_divisors.2 ⟨dv _ 12 H c12, by norm_num⟩
    rwa [show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide] at h
  · rw [Nat.card_congr (Equiv.subtypeEquivRight ord), card_Z33_ne]
  · intro H
    have h : Nat.card H ∣ 3 ^ 2 := dv _ 9 H c9
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow p3.out).1 h
    interval_cases k
    · exact Or.inl (Subgroup.card_eq_one.1 e)
    · exact Or.inr (Or.inr e)
    · exact Or.inr (Or.inl (Subgroup.card_eq_iff_eq_top H |>.1 (e.trans c9.symm)))
  · intro H hH
    have s : {x : Z33 | orderOf x = 3 ∧ x ∈ H} = (H : Set Z33) \ {1} := by
      ext x
      simp [ord, and_comm]
    change Nat.card ({x : Z33 | orderOf x = 3 ∧ x ∈ H} : Set Z33) = 2
    rw [s, Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem H.one_mem, ← Nat.card_coe_set_eq]
    change Nat.card H - 1 = 2
    rw [hH]
  · intro H K hH hK hne
    have h : Nat.card (H ⊓ K : Subgroup Z33) ∣ 3 := by
      have := card_dvd_of_le (inf_le_left : H ⊓ K ≤ H)
      rwa [hH] at this
    rcases (Nat.dvd_prime p3.out).1 h with h | h
    · exact Subgroup.card_eq_one.1 h
    · exact absurd ((eq_of_le_of_card_ge inf_le_left (by rw [h, hH])).symm.trans
        (eq_of_le_of_card_ge inf_le_right (by rw [h, hK]))) hne

/-! ### Count the conjugates -/

/-- The conjugates of a listed subgroup are counted by going through all `a`. -/
theorem card_conjugates {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G)
    (h : 1 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ ∀ x ∈ S, x⁻¹ ∈ S) :
    Nat.card (conjugates (listed S h)) =
      (Finset.univ.image fun a : G => S.image fun h => a * h * a⁻¹).card := by
  rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ SetLike.coe_injective,
    ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Finset.coe_injective]
  congr 1
  ext T
  constructor
  · rintro ⟨K, ⟨a, ha⟩, rfl⟩
    exact ⟨S.image fun h => a * h * a⁻¹, by simp, by rw [ha, Finset.coe_image]; rfl⟩
  · rintro ⟨U, hU, rfl⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hU
    refine ⟨(listed S h).map (MulAut.conj a).toMonoidHom, ⟨a, rfl⟩, ?_⟩
    rw [Finset.coe_image]
    rfl

/-- For any subgroup of any group the conjugates are as many as the left cosets of the normaliser. -/
theorem conjugates_equiv {G : Type*} [Group G] (H : Subgroup G) :
    Nonempty (G ⧸ normalizer (H : Set G) ≃ conjugates H) := by
  have key : ∀ a b : G, a⁻¹ * b ∈ normalizer (H : Set G) ↔
      H.map (MulAut.conj a).toMonoidHom = H.map (MulAut.conj b).toMonoidHom := by
    intro a b
    rw [mem_normalizer_iff_conj_image_eq, ← SetLike.coe_set_eq (p := H.map _)]
    change _ ↔ (MulAut.conj a) '' (H : Set G) = (MulAut.conj b) '' (H : Set G)
    have e : (MulAut.conj a) '' ((MulAut.conj (a⁻¹ * b)) '' (H : Set G)) =
        (MulAut.conj b) '' (H : Set G) := by
      rw [Set.image_image]
      exact Set.image_congr fun x _ => by simp only [MulAut.conj_apply]; group
    rw [← (MulAut.conj a).injective.image_injective.eq_iff, e, eq_comm]
  refine ⟨Equiv.ofBijective (Quotient.lift
    (fun a : G => (⟨H.map (MulAut.conj a).toMonoidHom, a, rfl⟩ : conjugates H))
    fun a b h => Subtype.ext ((key a b).1 (QuotientGroup.leftRel_apply.1 h))) ⟨?_, ?_⟩⟩
  · intro p q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    exact fun h => QuotientGroup.eq.2 ((key a b).2 (congrArg Subtype.val h))
  · rintro ⟨K, a, ha⟩
    exact ⟨(a : G ⧸ normalizer (H : Set G)), Subtype.ext (SetLike.coe_injective ha.symm)⟩

/-- `S₄`, the group of all permutations of four points. -/
abbrev S4 : Type := Equiv.Perm (Fin 4)

/-- `{e, (1 2)}` -/
def P : Subgroup S4 := listed {1, c[0, 1]} (by decide)

/-- `{e, (1 2)(3 4), (1 3)(2 4), (1 4)(2 3)}` -/
def V : Subgroup S4 :=
  listed {1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} (by decide)

/-- `{e, (1 2), (3 4), (1 2)(3 4)}` -/
def W : Subgroup S4 := listed {1, c[0, 1], c[2, 3], c[0, 1] * c[2, 3]} (by decide)

/-- The subgroup generated by `c`, from a list that is closed and consists of powers of `c`. -/
theorem zpowers_eq_listed {G : Type*} [Group G] (c : G) (S : Finset G)
    (h : 1 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ ∀ x ∈ S, x⁻¹ ∈ S) (hc : c ∈ S)
    (hp : ∀ x ∈ S, ∃ n : Fin 4, c ^ (n : ℕ) = x) : zpowers c = listed S h := by
  apply le_antisymm
  · rw [zpowers_le]; exact hc
  · intro x hx
    obtain ⟨n, rfl⟩ := hp x hx
    exact npow_mem_zpowers c n

theorem three_eq : zpowers (c[0, 1, 2] : S4) =
    listed {1, c[0, 1, 2], c[0, 2, 1]} (by decide) :=
  zpowers_eq_listed _ _ _ (by decide) (by decide)

theorem four_eq : zpowers (c[0, 1, 2, 3] : S4) =
    listed {1, c[0, 1, 2, 3], c[0, 2] * c[1, 3], c[0, 3, 2, 1]} (by decide) :=
  zpowers_eq_listed _ _ _ (by decide) (by decide)

/-- Drill `conjugates-in-s4`. In `S₄` the subgroups `{e, (1 2)}`, `⟨(1 2 3)⟩`, `⟨(1 2 3 4)⟩` and
`{e, (1 2)(3 4), (1 3)(2 4), (1 4)(2 3)}` have `6`, `4`, `3` and `1` conjugates, themselves included.
Two permutations are conjugate exactly when their cycles have the same lengths. There are six
exchanges, eight cycles of length three and six of length four; the second subgroup contains two of
the eight and the third two of the six. The fourth contains `e` and all products of two disjoint
exchanges, and every `a` carries it to itself. -/
theorem conjugates_in_s4 :
    (Nat.card (conjugates P) = 6 ∧ Nat.card (conjugates (zpowers (c[0, 1, 2] : S4))) = 4 ∧
      Nat.card (conjugates (zpowers (c[0, 1, 2, 3] : S4))) = 3 ∧ Nat.card (conjugates V) = 1) ∧
    (∀ s t : S4, IsConj s t ↔ s.cycleType = t.cycleType) ∧
    (Nat.card {t : S4 // IsConj c[0, 1] t} = 6 ∧ Nat.card {t : S4 // IsConj c[0, 1, 2] t} = 8 ∧
      Nat.card {t : S4 // IsConj c[0, 1, 2, 3] t} = 6) ∧
    (Nat.card {t : S4 // IsConj c[0, 1, 2] t ∧ t ∈ zpowers (c[0, 1, 2] : S4)} = 2 ∧
      Nat.card {t : S4 // IsConj c[0, 1, 2, 3] t ∧ t ∈ zpowers (c[0, 1, 2, 3] : S4)} = 2) ∧
    (∀ t : S4, t ∈ V ↔ t = 1 ∨ IsConj (c[0, 1] * c[2, 3]) t) ∧
    (∀ a : S4, (fun h => a * h * a⁻¹) '' (V : Set S4) = V) := by
  have v : ∀ t : S4, t ∈ V ↔ t = 1 ∨ IsConj (c[0, 1] * c[2, 3]) t := by
    intro t
    change t ∈ ({1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} : Finset S4) ↔ _
    revert t
    decide +kernel
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun s t => Equiv.Perm.isConj_iff_cycleType_eq, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, v, ?_⟩
  · rw [P, card_conjugates]; decide +kernel
  · rw [three_eq, card_conjugates]; decide +kernel
  · rw [four_eq, card_conjugates]; decide +kernel
  · rw [V, card_conjugates]; decide +kernel
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  · rw [three_eq]
    change Nat.card {t : S4 // IsConj c[0, 1, 2] t ∧
      t ∈ ({1, c[0, 1, 2], c[0, 2, 1]} : Finset S4)} = 2
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  · rw [four_eq]
    change Nat.card {t : S4 // IsConj c[0, 1, 2, 3] t ∧
      t ∈ ({1, c[0, 1, 2, 3], c[0, 2] * c[1, 3], c[0, 3, 2, 1]} : Finset S4)} = 2
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  · intro a
    ext t
    change (∃ h, h ∈ V ∧ a * h * a⁻¹ = t) ↔ t ∈ V
    simp only [v]
    constructor
    · rintro ⟨h, rfl | hh, rfl⟩
      · simp
      · exact Or.inr (hh.trans (isConj_iff.2 ⟨a, rfl⟩))
    · intro h
      refine ⟨a⁻¹ * t * a, ?_, by group⟩
      rcases h with rfl | h
      · simp
      · exact Or.inr (h.trans (isConj_iff.2 ⟨a⁻¹, by simp⟩))

/-- The symmetries of a square move its corners `0, 1, 2, 3`, numbered around the square: `r i` turns,
and `sr i` reflects. -/
def corner : DihedralGroup 4 → ZMod 4 → ZMod 4
  | .r i, k => k + i
  | .sr i, k => -i - k

/-- Drill `exactly-two-conjugates`. In any group, finite or not, if `H` has exactly two conjugates, `H`
and one other, then the normaliser of `H`, the subgroup of all `a` with `aHa⁻¹ = H`, has index `2`. For
every subgroup the conjugates are as many as the left cosets of the normaliser. Example: the
symmetries of a square are the permutations of its four corners that keep neighbours neighbours. The
reflection `sr 0` leaves in their places the two corners on one diagonal, `sr 2` those on the other,
and the subgroup generated by `sr 0` has exactly two conjugates, generated by `sr 0` and by `sr 2`. -/
theorem exactly_two_conjugates :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), K ≠ H → conjugates H = {H, K} →
      (normalizer (H : Set G)).index = 2 ∧ ∃ N : Subgroup G, N.index = 2) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      (∀ a : G, a ∈ normalizer (H : Set G) ↔ (fun h => a * h * a⁻¹) '' (H : Set G) = H) ∧
      Nonempty (G ⧸ normalizer (H : Set G) ≃ conjugates H)) ∧
    ((∀ a b k, corner (a * b) k = corner a (corner b k)) ∧ Function.Injective corner ∧
      (∀ p : Equiv.Perm (ZMod 4), (∀ k, p (k + 1) = p k + 1 ∨ p (k + 1) = p k - 1) ↔
        ∃ a, ∀ k, corner a k = p k) ∧
      (∀ k, corner (.sr 0) k = k ↔ k = 0 ∨ k = 2) ∧
      (∀ k, corner (.sr 2) k = k ↔ k = 1 ∨ k = 3) ∧
      D0 = zpowers (.sr 0) ∧ D2 = zpowers (.sr 2) ∧ D2 ≠ D0 ∧ conjugates D0 = {D0, D2}) := by
  have ne : D2 ≠ D0 := fun h => by
    have : (.sr 2 : DihedralGroup 4) ∈ D0 := h ▸ (by
      change _ ∈ ({1, .sr 2} : Finset (DihedralGroup 4)); decide)
    revert this
    change ¬ _ ∈ ({1, .sr 0} : Finset (DihedralGroup 4)); decide
  refine ⟨?_, fun G _ H => ⟨fun a => mem_normalizer_iff_conj_image_eq, conjugates_equiv H⟩,
    by decide, by decide, by decide +kernel, by decide, by decide,
    (zpowers_eq_listed _ _ _ (by decide) (by decide)).symm,
    (zpowers_eq_listed _ _ _ (by decide) (by decide)).symm, ne, ?_⟩
  · intro G _ H K hne h
    obtain ⟨e⟩ := conjugates_equiv H
    have i : (normalizer (H : Set G)).index = 2 := by
      rw [index, Nat.card_congr e, h, Nat.card_coe_set_eq, Set.ncard_pair hne.symm]
    exact ⟨i, _, i⟩
  · have cases : ∀ a : DihedralGroup 4,
        ({1, .sr 0} : Finset (DihedralGroup 4)).image (fun h => a * h * a⁻¹) = {1, .sr 0} ∨
        ({1, .sr 0} : Finset (DihedralGroup 4)).image (fun h => a * h * a⁻¹) = {1, .sr 2} := by
      decide
    ext K
    constructor
    · rintro ⟨a, ha⟩
      have ha' : (K : Set (DihedralGroup 4)) =
          (({1, .sr 0} : Finset (DihedralGroup 4)).image fun h => a * h * a⁻¹ : Finset _) := by
        rw [ha, Finset.coe_image]; rfl
      rcases cases a with h | h <;> rw [h] at ha'
      · exact Or.inl (SetLike.coe_injective ha')
      · exact Or.inr (SetLike.coe_injective ha')
    · rintro (rfl | rfl)
      · exact ⟨1, by simp⟩
      · refine ⟨.r 1, ?_⟩
        have h : ({1, .sr 2} : Finset (DihedralGroup 4)) =
          ({1, .sr 0} : Finset (DihedralGroup 4)).image
            (fun h => .r 1 * h * (.r 1 : DihedralGroup 4)⁻¹) := by decide
        have h' := congrArg (fun S : Finset _ => (S : Set (DihedralGroup 4))) h
        simp only [Finset.coe_image] at h'
        exact h'

/-! ### Tell them apart -/

/-- `t` leaves the left coset `xH` in its place exactly when `x⁻¹tx` lies in `H`. -/
theorem smul_coset {G : Type*} [Group G] (H : Subgroup G) (t x : G) :
    t • (x : G ⧸ H) = (x : G ⧸ H) ↔ x⁻¹ * t * x ∈ H := by
  change ((t * x : G) : G ⧸ H) = (x : G ⧸ H) ↔ _
  rw [eq_comm, QuotientGroup.eq, mul_assoc]

/-- The elements `x` with `x⁻¹tx ∈ H` are `|H|` for each left coset that `t` leaves in its place. -/
theorem card_fixed {G : Type*} [Group G] (H : Subgroup G) (t : G) :
    Nat.card {x : G // x⁻¹ * t * x ∈ H} = Nat.card H * Nat.card (fixedBy (G ⧸ H) t) := by
  rw [← Nat.card_prod, ← Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet H _)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => (smul_coset H t x).symm)

/-- Isomorphic actions have, for each element, equally many points that it leaves in place. -/
theorem fixed_iso {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y] (h : Iso G X Y) (t : G) :
    Nat.card (fixedBy X t) = Nat.card (fixedBy Y t) := by
  obtain ⟨e, he⟩ := h
  refine Nat.card_congr (e.subtypeEquiv fun x => ?_)
  rw [mem_fixedBy, mem_fixedBy, ← he, e.injective.eq_iff]

/-- `C`, the subgroup generated by `(1 3 2 4)`. -/
def C : Subgroup S4 := zpowers c[0, 2, 1, 3]

theorem C_eq : C = listed {1, c[0, 2, 1, 3], c[0, 1] * c[2, 3], c[0, 3, 1, 2]} (by decide) :=
  zpowers_eq_listed _ _ _ (by decide) (by decide)

/-- For a listed subgroup of `S₄` with four elements: the elements `x` with `x⁻¹tx ∈ S`, and the cosets
that `t` leaves in their places. -/
theorem count (S : Finset S4) (h : 1 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ ∀ x ∈ S, x⁻¹ ∈ S)
    (hS : S.card = 4) (t : S4) (n : ℕ)
    (hn : (Finset.univ.filter fun x : S4 => x⁻¹ * t * x ∈ S).card = 4 * n) :
    Nat.card {x : S4 // x⁻¹ * t * x ∈ listed S h} = 4 * n ∧
      Nat.card (fixedBy (S4 ⧸ listed S h) t) = n := by
  have a : Nat.card {x : S4 // x⁻¹ * t * x ∈ listed S h} = 4 * n := by
    change Nat.card {x : S4 // x⁻¹ * t * x ∈ S} = 4 * n
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hn]
  have c : Nat.card (listed S h) = 4 := (Nat.card_eq_finsetCard S).trans hS
  have b := card_fixed (listed S h) t
  rw [a, c] at b
  exact ⟨a, (Nat.eq_of_mul_eq_mul_left (by norm_num) b).symm⟩

theorem card_listed {S : Finset S4}
    {h : 1 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ ∀ x ∈ S, x⁻¹ ∈ S} (hS : S.card = 4) :
    Nat.card (listed S h) = 4 ∧ Nat.card (S4 ⧸ listed S h) = 6 := by
  have c : Nat.card (listed S h) = 4 := (Nat.card_eq_finsetCard S).trans hS
  have e := (listed S h).card_mul_index
  rw [c, show Nat.card S4 = 24 by rw [Nat.card_eq_fintype_card]; decide] at e
  exact ⟨c, by change (listed S h).index = 6; omega⟩

/-- Drill `six-points-three-ways`. `W`, `V` and `C` have four elements and six left cosets. The numbers
of cosets left in their places are `2, 6, 2` for `t = (1 2)(3 4)` on the cosets of `W`, `V`, `C`, and
`0` and `2` for `u = (1 3 2 4)` on those of `W` and `C`. In every group `t` leaves `xH` in its place
exactly when `x⁻¹tx ∈ H`. Each of the three products of two disjoint exchanges is `x⁻¹tx` for `8` of
the `24` elements `x`; one of them lies in `W`, all three in `V`, and one, the square of `u`, in `C`; so
`8`, `24` and `8` elements `x` count. No conjugate of `u` lies in `W`; of its six conjugates two lie
in `C`, for `8` elements `x`. No two of the three actions are isomorphic. The last line says that `u` is
not the only element to tell `W` from `C`: `(1 2)` leaves two cosets of `W` and none of `C`. -/
theorem six_points_three_ways :
    let t : S4 := c[0, 1] * c[2, 3]
    let u : S4 := c[0, 2, 1, 3]
    (Nat.card (fixedBy (S4 ⧸ W) t) = 2 ∧ Nat.card (fixedBy (S4 ⧸ V) t) = 6 ∧
      Nat.card (fixedBy (S4 ⧸ C) t) = 2 ∧ Nat.card (fixedBy (S4 ⧸ W) u) = 0 ∧
      Nat.card (fixedBy (S4 ⧸ C) u) = 2) ∧
    ((Nat.card W = 4 ∧ Nat.card (S4 ⧸ W) = 6) ∧ (Nat.card V = 4 ∧ Nat.card (S4 ⧸ V) = 6) ∧
      (Nat.card C = 4 ∧ Nat.card (S4 ⧸ C) = 6)) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (s x : G),
      s • (x : G ⧸ H) = (x : G ⧸ H) ↔ x⁻¹ * s * x ∈ H) ∧
    ((∀ s ∈ ({c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} : Finset S4),
        Nat.card {x : S4 // x⁻¹ * t * x = s} = 8 ∧ s ∈ V ∧ (s ∈ W ↔ s = t) ∧ (s ∈ C ↔ s = t)) ∧
      u ^ 2 = t ∧
      Nat.card {x : S4 // x⁻¹ * t * x ∈ W} = 8 ∧ Nat.card {x : S4 // x⁻¹ * t * x ∈ V} = 24 ∧
      Nat.card {x : S4 // x⁻¹ * t * x ∈ C} = 8) ∧
    ((∀ x : S4, x⁻¹ * u * x ∉ W) ∧ Nat.card {s : S4 // IsConj u s} = 6 ∧
      Nat.card {s : S4 // IsConj u s ∧ s ∈ C} = 2 ∧ Nat.card {x : S4 // x⁻¹ * u * x ∈ C} = 8) ∧
    (¬ Iso S4 (S4 ⧸ W) (S4 ⧸ V) ∧ ¬ Iso S4 (S4 ⧸ V) (S4 ⧸ C) ∧ ¬ Iso S4 (S4 ⧸ W) (S4 ⧸ C)) ∧
    (Nat.card (fixedBy (S4 ⧸ W) (c[0, 1] : S4)) = 2 ∧
      Nat.card (fixedBy (S4 ⧸ C) (c[0, 1] : S4)) = 0) := by
  intro t u
  have wt := count {1, c[0, 1], c[2, 3], c[0, 1] * c[2, 3]} (by decide) (by decide) t 2
    (by decide +kernel)
  have vt := count {1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} (by decide)
    (by decide) t 6 (by decide +kernel)
  have ct := count {1, c[0, 2, 1, 3], c[0, 1] * c[2, 3], c[0, 3, 1, 2]} (by decide) (by decide) t 2
    (by decide +kernel)
  have wu := count {1, c[0, 1], c[2, 3], c[0, 1] * c[2, 3]} (by decide) (by decide) u 0
    (by decide +kernel)
  have cu := count {1, c[0, 2, 1, 3], c[0, 1] * c[2, 3], c[0, 3, 1, 2]} (by decide) (by decide) u 2
    (by decide +kernel)
  have wp := count {1, c[0, 1], c[2, 3], c[0, 1] * c[2, 3]} (by decide) (by decide) c[0, 1] 2
    (by decide +kernel)
  have cp := count {1, c[0, 2, 1, 3], c[0, 1] * c[2, 3], c[0, 3, 1, 2]} (by decide) (by decide)
    c[0, 1] 0 (by decide +kernel)
  rw [← C_eq] at ct cu cp
  have three : ∀ s ∈ ({c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} : Finset S4),
      (Finset.univ.filter fun x : S4 => x⁻¹ * t * x = s).card = 8 ∧
      s ∈ ({1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} : Finset S4) ∧
      (s ∈ ({1, c[0, 1], c[2, 3], c[0, 1] * c[2, 3]} : Finset S4) ↔ s = t) ∧
      (s ∈ ({1, c[0, 2, 1, 3], c[0, 1] * c[2, 3], c[0, 3, 1, 2]} : Finset S4) ↔ s = t) := by
    decide +kernel
  refine ⟨⟨wt.2, vt.2, ct.2, wu.2, cu.2⟩,
    ⟨card_listed (by decide), card_listed (by decide), ?_⟩,
    fun G _ H s x => smul_coset H s x, ⟨fun s hs => ?_, by decide, wt.1, vt.1, ct.1⟩,
    ⟨?_, ?_, ?_, cu.1⟩, ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, wp.2, cp.2⟩
  · rw [C_eq]; exact card_listed (by decide)
  · obtain ⟨h1, h2, h3, h4⟩ := three s hs
    refine ⟨?_, h2, h3, ?_⟩
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, h1]
    · rw [C_eq]; exact h4
  · intro x
    change ¬ _ ∈ ({1, c[0, 1], c[2, 3], c[0, 1] * c[2, 3]} : Finset S4)
    revert x
    decide +kernel
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  · rw [C_eq]
    change Nat.card {s : S4 // IsConj u s ∧
      s ∈ ({1, c[0, 2, 1, 3], c[0, 1] * c[2, 3], c[0, 3, 1, 2]} : Finset S4)} = 2
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  · exact absurd (wt.2.symm.trans ((fixed_iso h t).trans vt.2)) (by decide)
  · exact absurd (vt.2.symm.trans ((fixed_iso h t).trans ct.2)) (by decide)
  · exact absurd (wu.2.symm.trans ((fixed_iso h u).trans cu.2)) (by decide)

end Arche.Drills.Items.ConjugateSubgroups
