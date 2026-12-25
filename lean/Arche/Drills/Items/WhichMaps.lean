import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic
import Arche.Drills.Items.EveryTransitive

/-! Certificates for the fixed drills of
`library/drills/dev.grp.actions.maps-between-coset-spaces.which-maps.yaml`.

The points `1, 2, 3, 4` of a drill are `0, 1, 2, 3` here, and permutations are composed from right to
left. `G ⧸ H` is the set of left cosets of `H`, on which `G` acts by multiplication on the left. The
word `Equivariant` and the cube with its rotations are those of `EveryTransitive`. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.WhichMaps

open Arche.Drills.Items.EveryTransitive

/-! ### One value decides -/

/-- The points of `Y` that are left in their places by every element that leaves `x₀` in its place. -/
abbrev Allowed (G : Type*) {X : Type*} (Y : Type*) [Group G] [MulAction G X] [MulAction G Y]
    (x₀ : X) : Type _ := {y : Y // ∀ g : G, g • x₀ = x₀ → g • y = y}

/-- If `G` can carry any point of `X` to any other, the equivariant maps from `X` to `Y` correspond to
the allowed points, by `f ↦ f(x₀)`. -/
theorem one_value (G X Y : Type*) [Group G] [MulAction G X] [MulAction G Y]
    (ht : ∀ x y : X, ∃ g : G, g • x = y) (x₀ : X) :
    ∃ e : {f : X → Y // Equivariant G f} ≃ Allowed G Y x₀, ∀ f, (e f : Y) = f.1 x₀ := by
  refine ⟨Equiv.ofBijective (fun f => ⟨f.1 x₀, fun g hg => by rw [← f.2 g x₀, hg]⟩) ⟨?_, ?_⟩,
    fun _ => rfl⟩
  · intro f f' h
    have h : f.1 x₀ = f'.1 x₀ := congrArg Subtype.val h
    refine Subtype.ext (funext fun x => ?_)
    obtain ⟨g, rfl⟩ := ht x₀ x
    rw [f.2, f'.2, h]
  · rintro ⟨y, hy⟩
    choose c hc using ht x₀
    have key : ∀ g : G, c (g • x₀) • y = g • y := by
      intro g
      rw [← inv_smul_eq_iff, smul_smul]
      exact hy _ (by rw [mul_smul, hc, inv_smul_smul])
    refine ⟨⟨fun x => c x • y, fun g x => ?_⟩, Subtype.ext ?_⟩
    · obtain ⟨k, rfl⟩ := ht x₀ x
      change c (g • k • x₀) • y = g • c (k • x₀) • y
      rw [smul_smul g k x₀, key, key, mul_smul]
    · simpa using key 1

theorem cosets_transitive {G : Type*} [Group G] (H : Subgroup G) (x y : G ⧸ H) :
    ∃ g : G, g • x = y := MulAction.exists_smul_eq G x y

theorem smul_one_coset {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    g • ((1 : G) : G ⧸ H) = (g : G ⧸ H) := by
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]

theorem fixes_one_coset {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    g • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ g ∈ H := by
  rw [smul_one_coset, eq_comm, QuotientGroup.eq]; simp

/-! ### The corners of a polygon -/

/-- The symmetries of a regular polygon with `n` corners, numbered in order, as permutations of the
corners: they carry neighbours to neighbours, and only those. -/
def Sym (n : ℕ) : Subgroup (Equiv.Perm (ZMod n)) where
  carrier := {g | ∀ x y, (g y = g x + 1 ∨ g x = g y + 1) ↔ (y = x + 1 ∨ x = y + 1)}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun ha hb x y => (ha _ _).trans (hb x y)
  inv_mem' := by
    intro a ha x y
    simpa using (ha (a⁻¹ x) (a⁻¹ y)).symm

instance (n : ℕ) [NeZero n] : DecidablePred (· ∈ Sym n) := fun g =>
  inferInstanceAs (Decidable (∀ x y, (g y = g x + 1 ∨ g x = g y + 1) ↔ (y = x + 1 ∨ x = y + 1)))

/-- The rotations of a regular polygon with `n` corners: each corner goes `i` places on. -/
def Rotations (n : ℕ) : Subgroup (Equiv.Perm (ZMod n)) where
  carrier := {g | ∃ i, ∀ x, g x = x + i}
  one_mem' := ⟨0, fun x => by simp⟩
  mul_mem' := by
    rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨j + i, fun x => by rw [Equiv.Perm.mul_apply, hj, hi, add_assoc]⟩
  inv_mem' := by
    rintro a ⟨i, hi⟩
    exact ⟨-i, fun x => by rw [Equiv.Perm.inv_eq_iff_eq, hi, neg_add_cancel_right]⟩

/-- The permutations that commute with every element of `K`. -/
abbrev Commuting {X : Type*} (K : Subgroup (Equiv.Perm X)) : Type _ :=
  {f : Equiv.Perm X // ∀ g ∈ K, f * g = g * f}

theorem mem_rotations {n : ℕ} (g : Equiv.Perm (ZMod n)) :
    g ∈ Rotations n ↔ ∃ i, g = Equiv.addRight i :=
  exists_congr fun i => ⟨fun h => Equiv.ext h, fun h x => by rw [h]; rfl⟩

theorem commutes_rotations {n : ℕ} (f : Equiv.Perm (ZMod n)) :
    (∀ g ∈ Rotations n, f * g = g * f) ↔ f ∈ Rotations n := by
  constructor
  · intro h
    refine ⟨f 0, fun x => ?_⟩
    have := congrArg (fun k => k 0) (h (Equiv.addRight x) ⟨x, fun _ => rfl⟩)
    simpa [add_comm] using this
  · rintro ⟨i, hi⟩ g ⟨j, hj⟩
    ext1 x
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hi, hj, hj, hi, add_right_comm]

/-- The symmetries of the hexagon are the six rotations and the six reflections. -/
theorem sym_six : ∀ g : Equiv.Perm (ZMod 6),
    g ∈ Sym 6 ↔ ∃ i, (∀ x, g x = x + i) ∨ ∀ x, g x = i - x := by
  decide +kernel

theorem commutes_sym_six (f : Equiv.Perm (ZMod 6)) :
    (∀ g ∈ Sym 6, f * g = g * f) ↔ f = 1 ∨ f = Equiv.addRight 3 := by
  constructor
  · intro h
    have h1 : f ∈ Rotations 6 := (commutes_rotations f).1 fun g ⟨i, hi⟩ =>
      h g ((sym_six g).2 ⟨i, Or.inl hi⟩)
    obtain ⟨i, rfl⟩ := (mem_rotations f).1 h1
    have := congrArg (fun k => k 0) (h (Equiv.neg (ZMod 6)) ((sym_six _).2 ⟨0, Or.inr fun x => by simp⟩))
    simp only [Equiv.Perm.mul_apply, Equiv.neg_apply, Equiv.coe_addRight, neg_zero, zero_add] at this
    have : i = 0 ∨ i = 3 :=
      (by decide : ∀ i : ZMod 6, i = -i → i = 0 ∨ i = 3) i this
    rcases this with rfl | rfl
    · left; ext1 x; simp
    · right; rfl
  · intro h g hg
    obtain ⟨i, hi | hi⟩ := (sym_six g).1 hg <;> rcases h with rfl | rfl
    · simp
    · ext1 x; simp only [Equiv.Perm.mul_apply, Equiv.coe_addRight, hi]; ring
    · simp
    · ext1 x
      simp only [Equiv.Perm.mul_apply, Equiv.coe_addRight, hi]
      exact (by decide : ∀ i x : ZMod 6, i - x + 3 = i - (x + 3)) i x

/-- A property that holds for `a` and `b` only holds for two things. -/
theorem card_two {Y : Type} {p : Y → Prop} (a b : Y) (ne : a ≠ b) (h : ∀ y, p y ↔ y = a ∨ y = b) :
    Nat.card {y // p y} = 2 := by
  have : {y | p y} = {a, b} := Set.ext h
  change Nat.card ({y | p y} : Set Y) = 2
  rw [this, Nat.card_coe_set_eq, Set.ncard_pair ne]

/-- Drill `hexagon-corners`. The hexagon has twelve symmetries and six rotations, and either group can
carry any corner to any other. Exactly `2` permutations of the corners commute with all twelve
symmetries, the identity and the half turn, and exactly `6` commute with all rotations, namely the
rotations themselves. Two symmetries leave the corner `x` in its place, the identity and the reflection
in the line through `x` and the opposite corner `x + 3`, and these two leave no other corner in its
place; among the rotations only the identity leaves `x` in its place. -/
theorem hexagon_corners :
    (Nat.card (Commuting (Sym 6)) = 2 ∧ Nat.card (Commuting (Rotations 6)) = 6) ∧
    (Nat.card (Sym 6) = 12 ∧ Nat.card (Rotations 6) = 6 ∧ Rotations 6 ≤ Sym 6 ∧
      ∀ x y : ZMod 6, ∃ g ∈ Rotations 6, g x = y) ∧
    (∀ f : Equiv.Perm (ZMod 6), (∀ g ∈ Sym 6, f * g = g * f) ↔ f = 1 ∨ f = Equiv.addRight 3) ∧
    (∀ f : Equiv.Perm (ZMod 6), (∀ g ∈ Rotations 6, f * g = g * f) ↔ f ∈ Rotations 6) ∧
    (∀ x : ZMod 6, (∀ g ∈ Sym 6, g x = x ↔ g = 1 ∨ g = Equiv.subLeft (x + x)) ∧
      (∀ y, (∀ g ∈ Sym 6, g x = x → g y = y) ↔ y = x ∨ y = x + 3) ∧
      ∀ g ∈ Rotations 6, g x = x ↔ g = 1) := by
  have rot : Nat.card (Rotations 6) = 6 := by
    have e : ZMod 6 ≃ Rotations 6 := Equiv.ofBijective (fun i => ⟨Equiv.addRight i, i, fun _ => rfl⟩)
      ⟨fun i j h => by simpa using congrArg (fun k : Rotations 6 => k.1 0) h,
        fun g => by obtain ⟨i, hi⟩ := (mem_rotations g.1).1 g.2; exact ⟨i, Subtype.ext hi.symm⟩⟩
    rw [← Nat.card_congr e, Nat.card_zmod]
  have refl : ∀ x : ZMod 6, Equiv.subLeft (x + x) ∈ Sym 6 := fun x =>
    (sym_six _).2 ⟨x + x, Or.inr fun _ => rfl⟩
  have stab : ∀ x : ZMod 6, ∀ g ∈ Sym 6, g x = x ↔ g = 1 ∨ g = Equiv.subLeft (x + x) := by
    intro x g hg
    constructor
    · intro h
      obtain ⟨i, hi | hi⟩ := (sym_six g).1 hg
      · left
        have : i = 0 := by simpa [hi] using h
        ext1 y; simp [hi, this]
      · right
        have : i = x + x := by rw [hi, sub_eq_iff_eq_add] at h; exact h
        ext1 y; rw [hi, this]; rfl
    · rintro (rfl | rfl)
      · rfl
      · simp
  refine ⟨⟨?_, ?_⟩, ⟨?_, rot, fun g ⟨i, hi⟩ => (sym_six g).2 ⟨i, Or.inl hi⟩, fun x y =>
    ⟨Equiv.addRight (y - x), ⟨_, fun _ => rfl⟩, by simp⟩⟩, commutes_sym_six, commutes_rotations,
    fun x => ⟨stab x, fun y => ⟨fun h => ?_, fun h g hg hx => ?_⟩, fun g hg => ⟨?_, ?_⟩⟩⟩
  · refine card_two 1 (Equiv.addRight 3) (fun h => ?_) commutes_sym_six
    have h0 : (0 : ZMod 6) = 0 + 3 := congrArg (fun k : Equiv.Perm (ZMod 6) => k 0) h
    exact absurd h0 (by decide)
  · rw [Nat.card_congr (Equiv.subtypeEquivRight commutes_rotations)]
    exact rot
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  · have := h _ (refl x) (by simp)
    rw [Equiv.subLeft_apply] at this
    exact (by decide : ∀ x y : ZMod 6, x + x - y = y → y = x ∨ y = x + 3) x y this
  · rcases (stab x g hg).1 hx with rfl | rfl
    · rfl
    · rw [Equiv.subLeft_apply]; revert x y; decide
  · obtain ⟨i, hi⟩ := hg
    intro h
    have : i = 0 := by simpa [hi] using h
    ext1 y; simp [hi, this]
  · rintro rfl; rfl

/-! ### From coset to coset -/

/-- The permutations of four points. -/
abbrev S4 := Equiv.Perm (Fin 4)

/-- The subgroup `{e, (1 2), (3 4), (1 2)(3 4)}` of `S₄`. -/
def V : Subgroup S4 where
  carrier := {g | g ∈ ({1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3} : Finset S4)}
  one_mem' := by decide
  mul_mem' := by
    have : ∀ a ∈ ({1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3} : Finset S4),
      ∀ b ∈ ({1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3} : Finset S4),
      a * b ∈ ({1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3} : Finset S4) := by
      decide
    exact fun {a b} ha hb => this a ha b hb
  inv_mem' := by
    have : ∀ a ∈ ({1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3} : Finset S4),
      a⁻¹ ∈ ({1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3} : Finset S4) := by
      decide
    exact fun {a} ha => this a ha

/-- There is an equivariant map from the left cosets of `H` to `Y` with `f(H) = y` exactly when every
element of `H` leaves `y` in its place. -/
theorem map_iff {G Y : Type*} [Group G] [MulAction G Y] (H : Subgroup G) (y : Y) :
    (∃ f : G ⧸ H → Y, Equivariant G f ∧ f ((1 : G) : G ⧸ H) = y) ↔ ∀ h ∈ H, h • y = y := by
  obtain ⟨e, he⟩ := one_value G (G ⧸ H) Y (cosets_transitive H) ((1 : G) : G ⧸ H)
  constructor
  · rintro ⟨f, hf, rfl⟩ h hh
    rw [← hf, (fixes_one_coset H h).2 hh]
  · intro h
    let y' : Allowed G Y ((1 : G) : G ⧸ H) := ⟨y, fun g hg => h g ((fixes_one_coset H g).1 hg)⟩
    exact ⟨(e.symm y').1, (e.symm y').2, by rw [← he, e.apply_symm_apply]⟩

theorem zpowers_fix {G Y : Type*} [Group G] [MulAction G Y] (a : G) (y : Y) :
    (∀ h ∈ Subgroup.zpowers a, h • y = y) ↔ a • y = y := by
  refine ⟨fun h => h a (Subgroup.mem_zpowers a), fun h => ?_⟩
  have : Subgroup.zpowers a ≤ MulAction.stabilizer G y := (Subgroup.zpowers_le).2 h
  exact fun k hk => this hk

/-- There is an equivariant map from the left cosets of `H` to `1, 2, 3, 4`. -/
def HasMap (H : Subgroup S4) : Prop := ∃ f : S4 ⧸ H → Fin 4, Equivariant S4 f

/-- Drill `is-there-a-map`. There are equivariant maps from the left cosets of the subgroup generated by
`(3 4)` (option 0) and of the one generated by `(1 3 4)` (option 2) to `1, 2, 3, 4`, and none for the
other three. For every action on a set `Y`, the coset `H` can go to `y` exactly when every element of
`H` leaves `y` in its place. The subgroup generated by `(3 4)` leaves exactly `1` and `2` in their
places, the one generated by `(1 3 4)` exactly `2`. The elements `(1 2)(3 4)` and `(1 2 3 4)` move all
four numbers. In the last subgroup every element except `(1 2)(3 4)` leaves some number in its place,
`(1 2)` leaves `3` and `(3 4)` leaves `1`, but no number is left in its place by both. -/
theorem is_there_a_map :
    (HasMap (Subgroup.zpowers (Equiv.swap 2 3)) ∧
      ¬ HasMap (Subgroup.zpowers (Equiv.swap 0 1 * Equiv.swap 2 3)) ∧
      HasMap (Subgroup.zpowers c[0, 2, 3]) ∧
      ¬ HasMap (Subgroup.zpowers c[0, 1, 2, 3]) ∧
      ¬ HasMap V) ∧
    (∀ (G Y : Type*) [Group G] [MulAction G Y] (H : Subgroup G) (y : Y),
      (∃ f : G ⧸ H → Y, Equivariant G f ∧ f ((1 : G) : G ⧸ H) = y) ↔ ∀ h ∈ H, h • y = y) ∧
    ((∀ y : Fin 4, (∀ h ∈ Subgroup.zpowers (Equiv.swap 2 3 : S4), h • y = y) ↔ y = 0 ∨ y = 1) ∧
      (∀ y : Fin 4, (∀ h ∈ Subgroup.zpowers (c[0, 2, 3] : S4), h • y = y) ↔ y = 1) ∧
      (∀ y : Fin 4, (Equiv.swap 0 1 * Equiv.swap 2 3 : S4) y ≠ y) ∧
      (∀ y : Fin 4, (c[0, 1, 2, 3] : S4) y ≠ y)) ∧
    ((Equiv.swap 0 1 : S4) ∈ V ∧ (Equiv.swap 2 3 : S4) ∈ V ∧
      (Equiv.swap 0 1 : S4) 2 = 2 ∧ (Equiv.swap 2 3 : S4) 0 = 0 ∧
      ∀ y : Fin 4, ¬ ((Equiv.swap 0 1 : S4) y = y ∧ (Equiv.swap 2 3 : S4) y = y)) := by
  have has : ∀ H : Subgroup S4, HasMap H ↔ ∃ y : Fin 4, ∀ h ∈ H, h • y = y := fun H =>
    ⟨fun ⟨f, hf⟩ => ⟨_, (map_iff H _).1 ⟨f, hf, rfl⟩⟩, fun ⟨y, hy⟩ =>
      let ⟨f, hf, _⟩ := (map_iff H y).2 hy; ⟨f, hf⟩⟩
  have v1 : (Equiv.swap 0 1 : S4) ∈ V := by
    change (Equiv.swap 0 1 : S4) ∈ ({1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3} : Finset S4)
    decide
  have v2 : (Equiv.swap 2 3 : S4) ∈ V := by
    change (Equiv.swap 2 3 : S4) ∈ ({1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3} : Finset S4)
    decide
  have no : ∀ y : Fin 4, ¬ ((Equiv.swap 0 1 : S4) y = y ∧ (Equiv.swap 2 3 : S4) y = y) := by decide
  simp only [has, zpowers_fix]
  refine ⟨⟨by decide, by decide, by decide, by decide, fun ⟨y, hy⟩ => no y ⟨hy _ v1, hy _ v2⟩⟩,
    fun G Y _ _ H y => map_iff H y, ⟨by decide, by decide, by decide, by decide⟩,
    v1, v2, by decide, by decide, no⟩

/-- An equivariant map that sends `H` to `aK` sends `bH` to `baK`. -/
theorem value_at {G : Type*} [Group G] (H K : Subgroup G) (a : G) (f : G ⧸ H → G ⧸ K)
    (hf : Equivariant G f) (h : f ((1 : G) : G ⧸ H) = (a : G ⧸ K)) (b : G) :
    f (b : G ⧸ H) = ((b * a : G) : G ⧸ K) := by
  rw [← smul_one_coset H b, hf, h]; rfl

/-- The stabiliser of `bH` is `bHb⁻¹`. -/
theorem stabiliser {G : Type*} [Group G] (H : Subgroup G) (b g : G) :
    g • (b : G ⧸ H) = b ↔ ∃ h ∈ H, g = b * h * b⁻¹ := by
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq]
  exact ⟨fun h => ⟨_, h, by group⟩, by rintro ⟨h, hh, rfl⟩; simpa [mul_assoc] using hh⟩

/-- Drill `read-elsewhere`. In every group, an equivariant map from the left cosets of `H` to those of
`K` that sends `H` to `aK` sends `bH` to `baK` (option 1). So the value is decided (option 4 is wrong).
In `S₃` there is such a map for which `abK`, `aK` and `bK` are all wrong. The stabiliser of `bH` is
`bHb⁻¹` and that of `baK` is `baKa⁻¹b⁻¹`; the first lies in the second exactly when `H` lies in
`aKa⁻¹`, and this is so whenever there is such a map. -/
theorem read_elsewhere :
    (∀ (G : Type*) [Group G] (H K : Subgroup G) (a : G) (f : G ⧸ H → G ⧸ K), Equivariant G f →
      f ((1 : G) : G ⧸ H) = (a : G ⧸ K) → ∀ b : G, f (b : G ⧸ H) = ((b * a : G) : G ⧸ K)) ∧
    (∃ (H K : Subgroup S3) (a b : S3) (f : S3 ⧸ H → S3 ⧸ K), Equivariant S3 f ∧
      f ((1 : S3) : S3 ⧸ H) = (a : S3 ⧸ K) ∧ f (b : S3 ⧸ H) ≠ ((a * b : S3) : S3 ⧸ K) ∧
      f (b : S3 ⧸ H) ≠ (a : S3 ⧸ K) ∧ f (b : S3 ⧸ H) ≠ (b : S3 ⧸ K)) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G) (a b g : G),
      (g • (b : G ⧸ H) = b ↔ ∃ h ∈ H, g = b * h * b⁻¹) ∧
      (g • ((b * a : G) : G ⧸ K) = ((b * a : G) : G ⧸ K) ↔ ∃ k ∈ K, g = b * a * k * a⁻¹ * b⁻¹)) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G) (a b : G),
      ((∀ g : G, g • (b : G ⧸ H) = b → g • ((b * a : G) : G ⧸ K) = ((b * a : G) : G ⧸ K)) ↔
        ∀ h ∈ H, ∃ k ∈ K, h = a * k * a⁻¹) ∧
      ((∃ f : G ⧸ H → G ⧸ K, Equivariant G f ∧ f ((1 : G) : G ⧸ H) = (a : G ⧸ K)) →
        ∀ h ∈ H, ∃ k ∈ K, h = a * k * a⁻¹)) := by
  refine ⟨fun G _ => value_at, ?_, fun G _ H K a b g => ⟨stabiliser H b g, ?_⟩, fun G _ H K a b => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · obtain ⟨f, hf, h⟩ := (map_iff (Y := S3 ⧸ (⊥ : Subgroup S3)) (⊥ : Subgroup S3) (s12 : S3 ⧸ _)).2 (by
      rintro h hh; rw [Subgroup.mem_bot.1 hh, one_smul])
    refine ⟨⊥, ⊥, s12, s13, f, hf, h, ?_, ?_, ?_⟩ <;>
      rw [value_at _ _ _ f hf h, Ne, QuotientGroup.eq, Subgroup.mem_bot] <;> decide
  · rw [stabiliser]; simp only [mul_inv_rev, mul_assoc]
  · intro H' h hh
    obtain ⟨k, hk, e⟩ := (stabiliser K (b * a) _).1 (H' _ ((stabiliser H b _).2 ⟨h, hh, rfl⟩))
    refine ⟨k, hk, ?_⟩
    rw [mul_inv_rev] at e
    have : b * h * b⁻¹ = b * (a * k * a⁻¹) * b⁻¹ := by rw [e]; group
    exact mul_left_cancel (mul_right_cancel this)
  · intro H' g hg
    obtain ⟨h, hh, rfl⟩ := (stabiliser H b g).1 hg
    obtain ⟨k, hk, rfl⟩ := H' h hh
    exact (stabiliser K (b * a) _).2 ⟨k, hk, by group⟩
  · intro hf h hh
    exact (stabiliser K a h).1 ((map_iff H _).1 hf h hh)

/-! ### From an edge of the cube -/

section Cube

open Matrix

/-- The rotations move the corners. -/
def Corners : SubMulAction Rot Space where
  carrier := {v | IsCorner v}
  smul_mem' := fun g _ hv => corner_smul g hv

/-- The upper end of the edge `k`. -/
abbrev up : Space := ![1, 1, 1]

/-- The lower end of the edge `k`. -/
abbrev down : Space := ![1, 1, -1]

theorem ext3 {v w : Space} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  ext i; fin_cases i <;> assumption

theorem unique_iff (v w : Space) : (∃! i, v i ≠ w i) ↔
    (v 0 ≠ w 0 ∧ v 1 = w 1 ∧ v 2 = w 2) ∨ (v 0 = w 0 ∧ v 1 ≠ w 1 ∧ v 2 = w 2) ∨
      (v 0 = w 0 ∧ v 1 = w 1 ∧ v 2 ≠ w 2) := by
  simp only [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ, Fin.isValue,
    IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.exists_iff,
    or_false]
  simp
  tauto

theorem corner_up : IsCorner up := by intro i; fin_cases i <;> simp

theorem corner_down : IsCorner down := by intro i; fin_cases i <;> simp

/-- The edge `k` with the ends `(1, 1, 1)` and `(1, 1, -1)`. -/
def k : Edges := ⟨{up, down}, up, down, corner_up, corner_down,
  (unique_iff _ _).2 (Or.inr (Or.inr (by norm_num))), rfl⟩

theorem smul_pair (g : Rot) (v w : Space) : g • ({v, w} : Set Space) = {g • v, g • w} := by
  rw [← Set.image_smul, Set.image_pair]

/-- A rotation that leaves both ends of `k` in their places is the identity. -/
theorem eq_one_of_ends (g : Rot) (h1 : g • up = up) (h2 : g • down = down) : g = 1 := by
  have e3 : (Pi.single 2 1 : Space) = (2⁻¹ : ℝ) • (up - down) := by
    apply ext3
    · simp
    · simp
    · simp; norm_num
  have g3 : g • (Pi.single 2 1 : Space) = Pi.single 2 1 := by
    rw [e3, smul_comm g, smul_sub g, h1, h2]
  have g12 : g • (Pi.single 0 1 : Space) + g • (Pi.single 1 1 : Space) = ![1, 1, 0] := by
    have : (Pi.single 0 1 : Space) + Pi.single 1 1 = up - Pi.single 2 1 := by
      apply ext3 <;> simp
    rw [← smul_add g, this, smul_sub g, h1, g3]
    apply ext3 <;> simp
  set u := g • (Pi.single 0 1 : Space) with hu
  set w := g • (Pi.single 1 1 : Space) with hw
  have a0 : u 0 + w 0 = 1 := by simpa using congrFun g12 0
  have a1 : u 1 + w 1 = 1 := by simpa using congrFun g12 1
  have a2 : u 2 = 0 := by
    have := dot_smul g (Pi.single 0 1) (Pi.single 2 1)
    rw [g3, ← hu] at this
    simpa using this
  have b2 : w 2 = 0 := by
    have := dot_smul g (Pi.single 1 1) (Pi.single 2 1)
    rw [g3, ← hw] at this
    simpa using this
  have uu : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
    have := dot_smul g (Pi.single 0 1) (Pi.single 0 1)
    rw [← hu] at this
    simpa [dotProduct, Fin.sum_univ_three] using this
  have uw : u 0 * w 0 + u 1 * w 1 + u 2 * w 2 = 0 := by
    have := dot_smul g (Pi.single 0 1) (Pi.single 1 1)
    rw [← hu, ← hw] at this
    simpa [dotProduct, Fin.sum_univ_three] using this
  have d : u 0 * w 1 - w 0 * u 1 = 1 := by
    have h := g.2.2.1
    rw [← LinearMap.det_toMatrix', det_fin_three] at h
    have c : ∀ i j, LinearMap.toMatrix' (g.1 : Space →ₗ[ℝ] Space) i j =
        (g • (Pi.single j 1 : Space)) i := fun i j => by rw [LinearMap.toMatrix'_apply]; rfl
    simp only [c, ← hu, ← hw, g3, a2, b2] at h
    simpa using h
  have hw1 : w 1 = 1 - u 1 := by linarith
  have hw0 : w 0 = 1 - u 0 := by linarith
  rw [hw1, hw0] at d
  rw [a2] at uu
  have u1 : u 1 = 0 := by nlinarith
  have u0 : u 0 = 1 := by nlinarith
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
  change g • (Pi.single j 1 : Space) = Pi.single j 1
  fin_cases j
  · change u = _; apply ext3 <;> simp [u0, u1, a2]
  · change w = _; apply ext3 <;> simp [hw0, hw1, u0, u1, b2]
  · exact g3

/-- The half turn about the line through the midpoints of `k` and of the opposite edge. -/
theorem exists_turn : ∃ h : Rot, ∀ v : Space, h • v = ![v 1, v 0, -v 2] := by
  obtain ⟨h, hh⟩ := (turns (t := 1) (Or.inl rfl)).2.2
  exact ⟨h, fun v => by rw [hh]; simp⟩

/-- Only two rotations carry `k` to itself. -/
theorem stab_k {h : Rot} (hh : ∀ v : Space, h • v = ![v 1, v 0, -v 2]) (g : Rot) :
    g • k = k ↔ g = 1 ∨ g = h := by
  have hu : h • up = down := by rw [hh]; apply ext3 <;> simp
  have hd : h • down = up := by rw [hh]; apply ext3 <;> simp
  have h2 : h * h = 1 := eq_one_of_ends _ (by rw [mul_smul, hu, hd]) (by rw [mul_smul, hd, hu])
  have hk : h • k = k := Subtype.ext (by
    change h • ({up, down} : Set Space) = {up, down}
    rw [smul_pair, hu, hd, Set.pair_comm])
  constructor
  · intro e
    have e : g • ({up, down} : Set Space) = {up, down} := congrArg Subtype.val e
    rw [smul_pair, Set.pair_eq_pair_iff] at e
    rcases e with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl (eq_one_of_ends g a b)
    · right
      have := eq_one_of_ends (h * g) (by rw [mul_smul, a, hd]) (by rw [mul_smul, b, hu])
      rw [← h2] at this
      exact mul_left_cancel this
  · rintro (rfl | rfl)
    · exact one_smul _ _
    · exact hk

/-- The corner with the given signs, in whole numbers. -/
def signs (s : Fin 3 → Bool) : Fin 3 → ℤ := fun i => if s i then 1 else -1

theorem code_carry : ∀ (s : Fin 3 → Bool) (i : Fin 3), ∃ c : Code, Good c ∧
    codeMatrix c *ᵥ ![1, 1, 1] = signs s ∧
    codeMatrix c *ᵥ ![1, 1, -1] = fun j => if j = i then -signs s j else signs s j := by
  decide +kernel

theorem ofCode_smul (c : {c : Code // Good c}) (z : Fin 3 → ℤ) :
    ofCode c • (fun i => (z i : ℝ) : Space) = fun i => ((codeMatrix c.1 *ᵥ z) i : ℝ) := by
  ext i
  change ((codeMatrix c.1).map (Int.castRingHom ℝ) *ᵥ (fun i => (z i : ℝ))) i = _
  simp [mulVec, dotProduct]

/-- The rotations can carry `k` to every edge. -/
theorem carry_k (e : Edges) : ∃ g : Rot, g • k = e := by
  obtain ⟨_, v, w, hv, hw, ⟨i, hi, hj⟩, rfl⟩ := e
  obtain ⟨c, hc, h1, h2⟩ := code_carry (fun j => decide (v j = 1)) i
  have sv : ∀ j, ((signs (fun j => decide (v j = 1)) j : ℤ) : ℝ) = v j := by
    intro j
    rcases hv j with a | a <;> simp only [signs, a] <;> norm_num
  have cu : up = fun j => (((![1, 1, 1] : Fin 3 → ℤ) j : ℤ) : ℝ) := by apply ext3 <;> simp
  have cd : down = fun j => (((![1, 1, -1] : Fin 3 → ℤ) j : ℤ) : ℝ) := by apply ext3 <;> simp
  refine ⟨ofCode ⟨c, hc⟩, Subtype.ext ?_⟩
  change ofCode ⟨c, hc⟩ • ({up, down} : Set Space) = {v, w}
  rw [smul_pair, cu, cd, ofCode_smul, ofCode_smul, h1, h2]
  congr 1
  · exact funext sv
  · congr 1
    ext j
    by_cases hji : j = i
    · subst hji
      simp only [ite_true, Int.cast_neg, sv]
      rcases hv j with a | a <;> rcases hw j with b | b <;> rw [a, b] at hi ⊢ <;> simp at hi ⊢
    · simp only [ite_eq_right hji, sv]
      by_contra h; exact hji (hj j h)

theorem carry_edges (e e' : Edges) : ∃ g : Rot, g • e = e' := by
  obtain ⟨a, rfl⟩ := carry_k e
  obtain ⟨b, rfl⟩ := carry_k e'
  exact ⟨b * a⁻¹, by rw [mul_smul, inv_smul_smul]⟩

/-- There are as many equivariant maps from the edges to `Y` as points of `Y` that the half turn leaves
in their places. -/
theorem count_from_edges {h : Rot} (hh : ∀ v : Space, h • v = ![v 1, v 0, -v 2]) (Y : Type)
    [MulAction Rot Y] :
    Nat.card {f : Edges → Y // Equivariant Rot f} = Nat.card {y : Y // h • y = y} := by
  obtain ⟨e, -⟩ := one_value Rot Edges Y carry_edges k
  rw [Nat.card_congr e]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ⟨fun H => H h ((stab_k hh h).2 (Or.inr rfl)),
    fun H g hg => ?_⟩)
  rcases (stab_k hh g).1 hg with rfl | rfl
  · exact one_smul _ _
  · exact H

/-- The edge opposite to `k`. -/
theorem mem_edges_neg : ({-up, -down} : Set Space) ∈ Edges := by
  refine ⟨-up, -down, ?_, ?_, (unique_iff _ _).2 (Or.inr (Or.inr (by norm_num))), rfl⟩ <;>
    intro i <;> fin_cases i <;> simp

theorem corner_a : IsCorner ![1, -1, 1] := by intro i; fin_cases i <;> simp

theorem corner_b : IsCorner ![1, -1, -1] := by intro i; fin_cases i <;> simp

/-- Drill `rules-from-edges`. The cube has `24` rotations and `12` edges. There are `2` equivariant maps
from the edges to the edges, none to the faces, none to the corners, and `2` to the long diagonals.
Any edge can be carried to any other. Exactly two rotations carry the edge `k` to itself, the identity
and a half turn `h`, which undoes itself, leaves the midpoints of `k` and of the opposite edge in their
places, and carries only these two edges to themselves. It moves every face and every corner. It
exchanges the two long diagonals that end in `k`. The other two are perpendicular to its axis, are
turned end to end, and are the only ones that it carries to themselves. -/
theorem rules_from_edges :
    (Nat.card {f : Edges → Edges // Equivariant Rot f} = 2 ∧
      Nat.card {f : Edges → Faces // Equivariant Rot f} = 0 ∧
      Nat.card {f : Edges → Corners // Equivariant Rot f} = 0 ∧
      Nat.card {f : Edges → Diagonals // Equivariant Rot f} = 2) ∧
    (Nat.card Rot = 24 ∧ Nat.card Edges = 12 ∧ ∀ e e' : Edges, ∃ g : Rot, g • e = e') ∧
    ∃ h : Rot, h ≠ 1 ∧ h * h = 1 ∧ (∀ g : Rot, g • k = k ↔ g = 1 ∨ g = h) ∧
      (h • midpoint ℝ up down = midpoint ℝ up down ∧
        h • midpoint ℝ (-up) (-down) = midpoint ℝ (-up) (-down)) ∧
      (∀ e : Edges, h • e = e ↔ (e : Set Space) = {up, down} ∨ (e : Set Space) = {-up, -down}) ∧
      (∀ F : Faces, h • F ≠ F) ∧ (∀ c : Corners, h • c ≠ c) ∧
      (h • ({up, -up} : Set Space) = {down, -down} ∧
        h • ({down, -down} : Set Space) = {up, -up}) ∧
      (∀ v ∈ ({![1, -1, 1], ![1, -1, -1]} : Set Space), v ⬝ᵥ midpoint ℝ up down = 0 ∧ h • v = -v) ∧
      ∀ d : Diagonals, h • d = d ↔ (d : Set Space) = {![1, -1, 1], -![1, -1, 1]} ∨
        (d : Set Space) = {![1, -1, -1], -![1, -1, -1]} := by
  obtain ⟨h, hh⟩ := exists_turn
  have hu : h • up = down := by rw [hh]; apply ext3 <;> simp
  have hd : h • down = up := by rw [hh]; apply ext3 <;> simp
  have ud : up ≠ down := fun e => by have := congrFun e 2; norm_num at this
  have nz : ∀ {v : Space}, IsCorner v → ∀ i, v i ≠ -v i := fun {v} hv i => by
    rcases hv i with a | a <;> rw [a] <;> norm_num
  have ht := half_turn hu ud fun u => by rw [hh, hh]; apply ext3 <;> simp
  have fC : ∀ c : Corners, h • c ≠ c := by
    rintro ⟨v, hv⟩ e
    have e : h • v = v := congrArg Subtype.val e
    rw [hh] at e
    exact nz hv 2 (by simpa using (congrFun e 2).symm)
  have fF : ∀ F : Faces, h • F ≠ F := by
    rintro ⟨_, c, hc, rfl⟩ e
    have e : h • face c = face c := congrArg Subtype.val e
    rw [face_smul] at e
    have e := face_inj (centre_smul h hc) hc e
    rw [hh] at e
    have e0 : c 1 = c 0 := by simpa using congrFun e 0
    have e2 : -c 2 = c 2 := by simpa using congrFun e 2
    obtain ⟨i, rfl | rfl⟩ := hc <;> fin_cases i <;> simp at e0 e2 <;> norm_num at e2
  have fE : ∀ e : Edges, h • e = e ↔
      (e : Set Space) = {up, down} ∨ (e : Set Space) = {-up, -down} := by
    rintro ⟨_, v, w, hv, hw, hvw, rfl⟩
    rw [Subtype.ext_iff]
    change h • ({v, w} : Set Space) = {v, w} ↔ ({v, w} : Set Space) = _ ∨ ({v, w} : Set Space) = _
    constructor
    · intro e
      rw [smul_pair, Set.pair_eq_pair_iff] at e
      rcases e with ⟨e, -⟩ | ⟨e, -⟩
      · exact absurd (Subtype.ext e : h • (⟨v, hv⟩ : Corners) = ⟨v, hv⟩) (fC _)
      · rw [hh] at e
        have w0 : w 0 = v 1 := by rw [← e]; simp
        have w1 : w 1 = v 0 := by rw [← e]; simp
        have w2 : w 2 = -v 2 := by rw [← e]; simp
        have v01 : v 0 = v 1 := by
          rcases (unique_iff v w).1 hvw with ⟨_, b, _⟩ | ⟨b, _, _⟩ | ⟨b, _, _⟩
          · rw [b, w1]
          · rw [b, w0]
          · rw [b, w0]
        have wt : w = ![v 0, v 0, -v 2] := by apply ext3 <;> simp [w0, w1, w2, v01]
        have vt : v = ![v 0, v 0, v 2] := by apply ext3 <;> simp [v01]
        rw [wt, vt]
        rcases hv 0 with a | a <;> rcases hv 2 with b | b <;> rw [a, b] <;>
          simp [Set.pair_comm]
    · rintro (e | e) <;> rw [e, smul_pair]
      · rw [hu, hd, Set.pair_comm]
      · rw [smul_neg', smul_neg', hu, hd, Set.pair_comm]
  have pa : h • (![1, -1, 1] : Space) = -![1, -1, 1] := by rw [hh]; apply ext3 <;> simp
  have pb : h • (![1, -1, -1] : Space) = -![1, -1, -1] := by rw [hh]; apply ext3 <;> simp
  have fD : ∀ d : Diagonals, h • d = d ↔ (d : Set Space) = {![1, -1, 1], -![1, -1, 1]} ∨
        (d : Set Space) = {![1, -1, -1], -![1, -1, -1]} := by
    rintro ⟨_, v, hv, rfl⟩
    rw [Subtype.ext_iff]
    change h • ({v, -v} : Set Space) = {v, -v} ↔ ({v, -v} : Set Space) = _ ∨ ({v, -v} : Set Space) = _
    constructor
    · intro e
      rw [smul_pair, Set.pair_eq_pair_iff] at e
      rcases e with ⟨e, -⟩ | ⟨e, -⟩
      · exact absurd (Subtype.ext e : h • (⟨v, hv⟩ : Corners) = ⟨v, hv⟩) (fC _)
      · rw [hh] at e
        have v1 : v 1 = -v 0 := by simpa using congrFun e 0
        have vt : v = ![v 0, -v 0, v 2] := by apply ext3 <;> simp [v1]
        rw [vt]
        rcases hv 0 with a | a <;> rcases hv 2 with b | b <;> rw [a, b] <;>
          simp [Set.pair_comm]
    · rintro (e | e) <;> rw [e, smul_pair, smul_neg']
      · rw [pa, neg_neg, Set.pair_comm]
      · rw [pb, neg_neg, Set.pair_comm]
  have cE : Nat.card Edges = 12 := by
    have : MulAction.IsPretransitive Rot Edges := ⟨carry_edges⟩
    have s : Nat.card (MulAction.stabilizer Rot k) = 2 := card_two 1 h ht.1.symm (stab_k hh)
    have := (MulAction.stabilizer Rot k).card_mul_index
    rw [MulAction.index_stabilizer_of_transitive, s, card_rot] at this
    omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨card_rot, cE, carry_edges⟩, h, ht.1, ht.2.1, stab_k hh, ⟨ht.2.2.1, ?_⟩,
    fE, fF, fC, ⟨?_, ?_⟩, ?_, fD⟩
  · rw [count_from_edges hh]
    refine card_two k ⟨_, mem_edges_neg⟩ (fun e => ?_) fun e => by
      rw [fE, Subtype.ext_iff, Subtype.ext_iff]; rfl
    have e : ({up, down} : Set Space) = {-up, -down} := congrArg Subtype.val e
    rw [Set.pair_eq_pair_iff] at e
    rcases e with ⟨e, -⟩ | ⟨e, -⟩ <;> have := congrFun e 0 <;> norm_num at this
  · rw [count_from_edges hh]
    have : IsEmpty {y : Faces // h • y = y} := ⟨fun y => fF _ y.2⟩
    exact Nat.card_of_isEmpty
  · rw [count_from_edges hh]
    have : IsEmpty {y : Corners // h • y = y} := ⟨fun y => fC _ y.2⟩
    exact Nat.card_of_isEmpty
  · rw [count_from_edges hh]
    refine card_two ⟨_, _, corner_a, rfl⟩ ⟨_, _, corner_b, rfl⟩ (fun e => ?_) fun d => by
      rw [fD, Subtype.ext_iff, Subtype.ext_iff]
    have e : ({![1, -1, 1], -![1, -1, 1]} : Set Space) = {![1, -1, -1], -![1, -1, -1]} :=
      congrArg Subtype.val e
    rw [Set.pair_eq_pair_iff] at e
    rcases e with ⟨e, -⟩ | ⟨e, -⟩
    · have := congrFun e 2; norm_num at this
    · have := congrFun e 0; norm_num at this
  · have := (half_turn (g := h) (v := -up) (w := -down) (by rw [smul_neg', hu])
      (fun e => ud (neg_injective e)) fun u => by rw [hh, hh]; apply ext3 <;> simp).2.2.1
    exact this
  · rw [smul_pair, smul_neg', hu]
  · rw [smul_pair, smul_neg', hd]
  · rintro v (rfl | rfl)
    · exact ⟨by simp [midpoint_eq_smul_add, dotProduct, Fin.sum_univ_three], pa⟩
    · exact ⟨by simp [midpoint_eq_smul_add, dotProduct, Fin.sum_univ_three], pb⟩

end Cube

/-! ### Symmetries of an action -/

/-- The automorphisms of an action: the permutations of the points that respect it. -/
abbrev Aut (G X : Type*) [Group G] [MulAction G X] : Type _ :=
  {f : Equiv.Perm X // Equivariant G f}

/-- An automorphism that leaves one point of a transitive action in its place is the identity. -/
theorem fixed_point {G X : Type*} [Group G] [MulAction G X] (ht : ∀ x y : X, ∃ g : G, g • x = y)
    (f : Equiv.Perm X) (hf : Equivariant G f) (x : X) (hx : f x = x) (y : X) : f y = y := by
  obtain ⟨g, rfl⟩ := ht x y
  rw [hf, hx]

/-- For every `n` in the normaliser, `gH ↦ gn⁻¹H` is an automorphism. -/
theorem exists_aut {G : Type*} [Group G] (H : Subgroup G) (n : Subgroup.normalizer (H : Set G)) :
    ∃ f : Aut G (G ⧸ H), f.1 ((1 : G) : G ⧸ H) = ((n.1⁻¹ : G) : G ⧸ H) := by
  have fix : ∀ m : Subgroup.normalizer (H : Set G), ∀ h ∈ H,
      h • ((m.1⁻¹ : G) : G ⧸ H) = ((m.1⁻¹ : G) : G ⧸ H) := by
    intro m h hh
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq]
    have := (Subgroup.mem_normalizer_iff.1 m.2 h).1 hh
    simpa [mul_assoc] using this
  obtain ⟨f, hf, f1⟩ := (map_iff H _).2 (fix n)
  obtain ⟨f', hf', f1'⟩ := (map_iff H _).2 (fix n⁻¹)
  have val : ∀ (m : G) (e : G ⧸ H → G ⧸ H), Equivariant G e →
      e ((1 : G) : G ⧸ H) = (m : G ⧸ H) → ∀ g : G, e (g : G ⧸ H) = ((g * m : G) : G ⧸ H) := by
    intro m e he h g
    rw [← smul_one_coset H g, he, h]; rfl
  refine ⟨⟨⟨f, f', fun x => ?_, fun x => ?_⟩, hf⟩, f1⟩ <;>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  · rw [val _ f hf f1, val _ f' hf' f1']; simp
  · rw [val _ f' hf' f1', val _ f hf f1]; simp

/-- The number of automorphisms of the action on the left cosets of `H` is the index of `H` in its
normaliser. -/
theorem card_aut {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card (Aut G (G ⧸ H)) = H.relIndex (Subgroup.normalizer (H : Set G)) := by
  choose β hβ using fun n : Subgroup.normalizer (H : Set G) => exists_aut H n⁻¹
  have hβ : ∀ n, (β n).1 ((1 : G) : G ⧸ H) = ((n.1 : G) : G ⧸ H) := fun n => by simpa using hβ n
  have same : ∀ f f' : Aut G (G ⧸ H), f.1 ((1 : G) : G ⧸ H) = f'.1 ((1 : G) : G ⧸ H) → f = f' := by
    intro f f' h
    refine Subtype.ext (Equiv.ext fun x => ?_)
    obtain ⟨g, rfl⟩ := cosets_transitive H ((1 : G) : G ⧸ H) x
    rw [f.2, f'.2, h]
  have eqv : ∀ n m, β n = β m ↔ n⁻¹ * m ∈ H.subgroupOf (Subgroup.normalizer (H : Set G)) := by
    intro n m
    rw [Subgroup.mem_subgroupOf]
    change _ ↔ n.1⁻¹ * m.1 ∈ H
    rw [← QuotientGroup.eq, ← hβ, ← hβ]
    exact ⟨fun h => by rw [h], same _ _⟩
  rw [Subgroup.relIndex, Subgroup.index]
  symm
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift β fun n m h =>
    (eqv n m).2 (QuotientGroup.leftRel_apply.1 h)) ⟨?_, ?_⟩)
  · intro x y
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective y
    exact fun h => QuotientGroup.eq.2 ((eqv n m).1 h)
  · intro f
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (f.1 ((1 : G) : G ⧸ H))
    have hn : b⁻¹ ∈ Subgroup.normalizer (H : Set G) := by
      refine Subgroup.mem_normalizer_iff.2 fun h => ?_
      rw [← fixes_one_coset H h, ← f.1.injective.eq_iff, f.2, ← hb,
        MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq, inv_inv, mul_assoc]
    exact ⟨QuotientGroup.mk (⟨b, by simpa using inv_mem hn⟩ : Subgroup.normalizer (H : Set G)),
      same _ _ ((hβ _).trans hb)⟩

/-- All permutations that leave `4` in its place. -/
abbrev Keep4 : Subgroup S4 := MulAction.stabilizer S4 (3 : Fin 4)

/-- The subgroup generated by `(1 2 3)`. -/
abbrev C3 : Subgroup S4 := Subgroup.zpowers c[0, 1, 2]

theorem mem_C3 (g : S4) : g ∈ C3 ↔ g ∈ ({1, c[0, 1, 2], c[0, 2, 1]} : Finset S4) := by
  constructor
  · rintro ⟨n, rfl⟩
    have h3 : (c[0, 1, 2] : S4) ^ (3 : ℤ) = 1 := by decide
    have : (c[0, 1, 2] : S4) ^ n = c[0, 1, 2] ^ (n % 3) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv n 3, zpow_add, zpow_mul, h3, one_zpow, mul_one]
    change (c[0, 1, 2] : S4) ^ n ∈ _
    rw [this]
    have a := Int.emod_nonneg n (show (3 : ℤ) ≠ 0 by norm_num)
    have b := Int.emod_lt_of_pos n (show (0 : ℤ) < 3 by norm_num)
    generalize n % 3 = m at a b
    interval_cases m <;> decide
  · intro h
    have : g = c[0, 1, 2] ^ (0 : ℤ) ∨ g = c[0, 1, 2] ^ (1 : ℤ) ∨ g = c[0, 1, 2] ^ (2 : ℤ) := by
      revert g; decide
    rcases this with rfl | rfl | rfl <;> exact Subgroup.zpow_mem_zpowers _ _

theorem card_keep4 : Nat.card Keep4 = 6 := by
  have h := Keep4.card_mul_index
  have h4 : Nat.card (Fin 4) = 4 := by simp
  have h24 : Nat.card S4 = 24 := by rw [Nat.card_eq_fintype_card]; decide
  rw [MulAction.index_stabilizer_of_transitive, h4, h24] at h
  omega

/-- The conjugates `aHa⁻¹` of `H`, itself included. -/
def conjugates {G : Type*} [Group G] (H : Subgroup G) : Set (Subgroup G) :=
  {K | ∃ a : G, ∀ x, x ∈ K ↔ ∃ h ∈ H, x = a * h * a⁻¹}

/-- There are as many conjugates of `H` as its normaliser has left cosets. -/
theorem card_conjugates {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card (conjugates H) = (Subgroup.normalizer (H : Set G)).index := by
  have mem : ∀ a x : G, x ∈ H.map (MulAut.conj a).toMonoidHom ↔ a⁻¹ * x * a ∈ H := by
    intro a x
    rw [Subgroup.mem_map]
    exact ⟨by rintro ⟨h, hh, rfl⟩; simpa [mul_assoc] using hh,
      fun h => ⟨_, h, by simp [mul_assoc]⟩⟩
  have mem' : ∀ a x : G, (∃ h ∈ H, x = a * h * a⁻¹) ↔ a⁻¹ * x * a ∈ H := fun a x =>
    ⟨by rintro ⟨h, hh, rfl⟩; simpa [mul_assoc] using hh, fun h => ⟨_, h, by group⟩⟩
  have eqv : ∀ a b : G, H.map (MulAut.conj a).toMonoidHom = H.map (MulAut.conj b).toMonoidHom ↔
      a⁻¹ * b ∈ Subgroup.normalizer (H : Set G) := by
    intro a b
    rw [Subgroup.mem_normalizer_iff, Subgroup.ext_iff]
    simp only [mem]
    constructor
    · intro h x
      have := h (b * x * b⁻¹)
      simpa [mul_assoc] using this.symm
    · intro h x
      have := h (b⁻¹ * x * b)
      simpa [mul_assoc] using this.symm
  rw [Subgroup.index]
  symm
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift
    (fun a => (⟨H.map (MulAut.conj a).toMonoidHom, a, fun x => (mem a x).trans (mem' a x).symm⟩ :
      conjugates H)) fun a b h =>
        Subtype.ext ((eqv a b).2 (QuotientGroup.leftRel_apply.1 h))) ⟨?_, ?_⟩)
  · intro x y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    exact fun h => QuotientGroup.eq.2 ((eqv a b).1 (congrArg Subtype.val h))
  · rintro ⟨K, a, ha⟩
    exact ⟨QuotientGroup.mk a, Subtype.ext (Subgroup.ext fun x =>
      (mem a x).trans ((mem' a x).symm.trans (ha x).symm))⟩

theorem normalizer_keep4 : Subgroup.normalizer (Keep4 : Set S4) = Keep4 := by
  refine le_antisymm (fun g hg => ?_) Subgroup.le_normalizer
  have h := Subgroup.mem_normalizer_iff.1 hg
  simp only [MulAction.mem_stabilizer_iff] at h ⊢
  exact (by decide +kernel : ∀ g : S4, (∀ h : S4, h • (3 : Fin 4) = 3 ↔ (g * h * g⁻¹) • (3 : Fin 4) = 3) →
    g • (3 : Fin 4) = 3) g h

theorem normalizer_C3 : Subgroup.normalizer (C3 : Set S4) = Keep4 := by
  ext g
  rw [Subgroup.mem_normalizer_iff]
  simp only [mem_C3, MulAction.mem_stabilizer_iff]
  revert g; decide +kernel

theorem card_C3 : Nat.card C3 = 3 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight mem_C3)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

/-- The residues modulo `12` that are multiples of `4`. -/
abbrev Fours : AddSubgroup (ZMod 12) := AddSubgroup.zmultiples 4

/-- The automorphisms of the action of an additive group on the cosets of a subgroup. -/
abbrev AddAut (A : Type*) [AddGroup A] (B : AddSubgroup A) : Type _ :=
  {f : Equiv.Perm (A ⧸ B) // ∀ (g : A) (x : A ⧸ B), f (g +ᵥ x) = g +ᵥ f x}

/-- In an abelian group, written additively, there are as many automorphisms as cosets. -/
theorem card_addAut (A : Type*) [AddCommGroup A] (B : AddSubgroup A) :
    Nat.card (AddAut A B) = B.index := by
  have add : ∀ (g : A) (x : A ⧸ B), g +ᵥ x = (g : A ⧸ B) + x := fun g x => by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x; rfl
  refine Nat.card_congr (Equiv.ofBijective (fun f => f.1 0) ⟨fun f f' h => ?_, fun b => ?_⟩)
  · have h : f.1 0 = f'.1 0 := h
    refine Subtype.ext (Equiv.ext fun x => ?_)
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
    have : (QuotientAddGroup.mk g : A ⧸ B) = g +ᵥ (0 : A ⧸ B) := by rw [add, add_zero]
    rw [this, f.2, f'.2, h]
  · exact ⟨⟨Equiv.addRight b, fun g x => by simp [add, add_assoc]⟩, by simp⟩

/-- Drill `how-many-automorphisms`. The four numbers are `4`, `1`, `2` and `6`. In every group the number
is the index of `H` in its normaliser; in an abelian group it is the index of `H`, and the multiples of
`4` modulo `12` are `3` in number, with index `4`. The permutations that leave `4` in its place are their
own normaliser. The subgroup generated by `(1 2 3)` has `3` elements, its normaliser has `6`, and it
has `4` conjugates. The normaliser of `{e}` in `S₃` is all of `S₃`. -/
theorem how_many_automorphisms :
    (Nat.card (AddAut (ZMod 12) Fours) = 4 ∧
      Nat.card (Aut S4 (S4 ⧸ Keep4)) = 1 ∧
      Nat.card (Aut S4 (S4 ⧸ C3)) = 2 ∧
      Nat.card (Aut S3 (S3 ⧸ (⊥ : Subgroup S3))) = 6) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      Nat.card (Aut G (G ⧸ H)) = H.relIndex (Subgroup.normalizer (H : Set G))) ∧
    (∀ (A : Type*) [AddCommGroup A] (B : AddSubgroup A), Nat.card (AddAut A B) = B.index) ∧
    (Nat.card Fours = 3 ∧ Fours.index = 4) ∧
    Subgroup.normalizer (Keep4 : Set S4) = Keep4 ∧
    (Nat.card C3 = 3 ∧ Nat.card (Subgroup.normalizer (C3 : Set S4)) = 6 ∧
      Nat.card (conjugates C3) = 4) ∧
    Subgroup.normalizer ((⊥ : Subgroup S3) : Set S3) = ⊤ := by
  have c4 : Nat.card Fours = 3 := by
    rw [Nat.card_zmultiples]
    exact (addOrderOf_eq_prime (p := 3) (by decide) (by decide))
  have i4 : Fours.index = 4 := by
    have := Fours.card_mul_index
    rw [c4, Nat.card_zmod] at this
    omega
  have nb : Subgroup.normalizer ((⊥ : Subgroup S3) : Set S3) = ⊤ :=
    Subgroup.normalizer_eq_top_iff.2 inferInstance
  have n6 : Nat.card (Subgroup.normalizer (C3 : Set S4)) = 6 := by
    rw [normalizer_C3]; exact card_keep4
  refine ⟨⟨by rw [card_addAut, i4], ?_, ?_, ?_⟩, fun G _ H => card_aut H, card_addAut, ⟨c4, i4⟩,
    normalizer_keep4, ⟨card_C3, n6, ?_⟩, nb⟩
  · rw [card_aut, normalizer_keep4, Subgroup.relIndex_self]
  · rw [card_aut]
    have := Subgroup.relIndex_mul_card (H := C3) (K := Subgroup.normalizer (C3 : Set S4))
    rw [inf_eq_left.2 Subgroup.le_normalizer, n6, card_C3] at this
    omega
  · rw [card_aut, nb, Subgroup.relIndex_top_right, Subgroup.index_bot, Nat.card_eq_fintype_card]
    decide
  · rw [card_conjugates]
    have := (Subgroup.normalizer (C3 : Set S4)).card_mul_index
    have h24 : Nat.card S4 = 24 := by rw [Nat.card_eq_fintype_card]; decide
    rw [n6, h24] at this
    omega

/-- Drill `one-point-stays`. If any point can be carried to any other, a permutation that respects the
action and leaves one point in its place leaves every point in its place; so every other automorphism
moves every point. The elements of the group need not have this property: a reflection of the square
leaves two corners in their places and exchanges the other two. -/
theorem one_point_stays :
    (∀ (G X : Type*) [Group G] [MulAction G X], (∀ x y : X, ∃ g : G, g • x = y) →
      ∀ f : Equiv.Perm X, (∀ (g : G) (x : X), f (g • x) = g • f x) →
        ((∃ x, f x = x) → ∀ x, f x = x) ∧ (f ≠ 1 → ∀ x, f x ≠ x)) ∧
    (∀ x y : ZMod 4, ∃ g : Sym 4, g • x = y) ∧
    ∃ t ∈ Sym 4, t 0 = 0 ∧ t 2 = 2 ∧ t 1 = 3 ∧ t 3 = 1 := by
  refine ⟨fun G X _ _ ht f hf => ⟨fun ⟨x, hx⟩ => fixed_point ht f hf x hx, fun ne x hx => ?_⟩,
    by decide +kernel, Equiv.neg (ZMod 4), by decide +kernel, by decide, by decide, by decide, by decide⟩
  exact ne (Equiv.ext (fixed_point ht f hf x hx))

/-! ### Into, or onto? -/

/-- An equivariant map from a transitive action to itself reaches every point. -/
theorem onto {G X : Type*} [Group G] [MulAction G X] (ht : ∀ x y : X, ∃ g : G, g • x = y)
    (f : X → X) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) : Function.Surjective f := by
  intro y
  obtain ⟨g, hg⟩ := ht (f y) y
  exact ⟨g • y, by rw [hf, hg]⟩

/-- Drill `finitely-many-points`. If any point of the finite set `X` can be carried to any other, every
equivariant map from `X` to itself is a bijection, whether `G` is finite or not and also if `X` is empty.
That the map reaches every point needs no finiteness. An infinite group can act in this way on a finite
set with more than one point: the integers on the residues modulo `2`. -/
theorem finitely_many_points :
    (∀ (G X : Type*) [Group G] [MulAction G X] [Finite X], (∀ x y : X, ∃ g : G, g • x = y) →
      ∀ f : X → X, (∀ (g : G) (x : X), f (g • x) = g • f x) → Function.Bijective f) ∧
    (∀ (G X : Type*) [Group G] [MulAction G X], (∀ x y : X, ∃ g : G, g • x = y) →
      ∀ f : X → X, (∀ (g : G) (x : X), f (g • x) = g • f x) → Function.Surjective f) ∧
    ∃ (G X : Type) (_ : Group G) (_ : MulAction G X), Infinite G ∧ Finite X ∧ Nontrivial X ∧
      ∀ x y : X, ∃ g : G, g • x = y := by
  refine ⟨fun G X _ _ _ ht f hf => Finite.surjective_iff_bijective.1 (onto ht f hf), fun G X _ _ => onto, ?_⟩
  refine ⟨Multiplicative ℤ, ZMod 2, inferInstance,
    { smul := fun n x => ((Multiplicative.toAdd n : ℤ) : ZMod 2) + x
      one_smul := fun x => by change ((0 : ℤ) : ZMod 2) + x = x; simp
      mul_smul := fun a b x => by
        change ((Multiplicative.toAdd a + Multiplicative.toAdd b : ℤ) : ZMod 2) + x = _ + (_ + x)
        rw [Int.cast_add, add_assoc] },
    inferInstance, inferInstance, inferInstance, fun x y => ⟨Multiplicative.ofAdd ((y - x).val : ℤ), ?_⟩⟩
  change (((y - x).val : ℤ) : ZMod 2) + x = y
  simp

/-! ### Is it normal? -/

/-- The reflection of the square in the diagonal through the corners `0` and `2`. -/
def t : Sym 4 := ⟨Equiv.neg (ZMod 4), by decide +kernel⟩

/-- The subgroup `{e, t}` of the symmetries of the square. -/
abbrev Ht : Subgroup (Sym 4) := MulAction.stabilizer (Sym 4) (0 : ZMod 4)

/-- Drill `one-more-coset`. It is not true that `H` has to be normal if every element of `H` leaves some
coset other than `H` in its place. The eight symmetries of the square and `H = {e, t}`, with the
reflection `t` in one diagonal, are a counterexample: the left cosets of `H` correspond to the corners,
`t` leaves two of them in their places and exchanges the other two, and `H` is not normal. If `H` is
finite and leaves a coset `aH` other than `H` in its place, then `a` lies in the normaliser of `H`, which
is therefore larger than `H`. -/
theorem one_more_coset :
    (¬ ∀ (G : Type) [Group G] (H : Subgroup G),
      (∃ x : G ⧸ H, x ≠ ((1 : G) : G ⧸ H) ∧ ∀ h ∈ H, h • x = x) → H.Normal) ∧
    (Nat.card (Sym 4) = 8 ∧ (∀ g : Sym 4, g ∈ Ht ↔ g = 1 ∨ g = t) ∧ ¬ Ht.Normal ∧
      (∃ e : Sym 4 ⧸ Ht ≃ ZMod 4, Equivariant (Sym 4) e ∧ e ((1 : Sym 4) : Sym 4 ⧸ Ht) = 0) ∧
      t • (0 : ZMod 4) = 0 ∧ t • (2 : ZMod 4) = 2 ∧ t • (1 : ZMod 4) = 3 ∧ t • (3 : ZMod 4) = 1) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) [Finite H] (a : G),
      (a : G ⧸ H) ≠ ((1 : G) : G ⧸ H) → (∀ h ∈ H, h • (a : G ⧸ H) = a) →
      a ∈ Subgroup.normalizer (H : Set G) ∧ H < Subgroup.normalizer (H : Set G)) := by
  have mem : ∀ g : Sym 4, g ∈ Ht ↔ g = 1 ∨ g = t := by
    simp only [MulAction.mem_stabilizer_iff]
    decide +kernel
  have tr : ∀ x y : ZMod 4, ∃ g : Sym 4, g • x = y := by decide +kernel
  have : MulAction.IsPretransitive (Sym 4) (ZMod 4) := ⟨tr⟩
  let e : Sym 4 ⧸ Ht ≃ ZMod 4 := Equiv.ofBijective (MulAction.ofQuotientStabilizer (Sym 4) (0 : ZMod 4))
    ⟨MulAction.injective_ofQuotientStabilizer _ _, fun y =>
      let ⟨g, hg⟩ := tr 0 y
      ⟨g, hg⟩⟩
  have he : ∀ g : Sym 4, e (g : Sym 4 ⧸ Ht) = g • (0 : ZMod 4) := fun _ => rfl
  have eq : Equivariant (Sym 4) e := by
    intro g x
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
    rw [MulAction.Quotient.smul_coe, he, he, smul_eq_mul, mul_smul]
  have e1 : e ((1 : Sym 4) : Sym 4 ⧸ Ht) = 0 := by rw [he, one_smul]
  have nn : ¬ Ht.Normal := by
    intro h
    obtain ⟨g, hg⟩ := tr 0 1
    have := h.conj_mem t ((mem t).2 (Or.inr rfl)) g⁻¹
    rw [MulAction.mem_stabilizer_iff, inv_inv, mul_smul, mul_smul, hg, inv_smul_eq_iff, hg] at this
    revert this; decide
  refine ⟨fun H => nn (H _ Ht ⟨e.symm 2, fun h => ?_, fun h hh => ?_⟩), ⟨?_, mem, nn, ⟨e, eq, e1⟩,
    by decide, by decide, by decide, by decide⟩, fun G _ H _ a ha hf => ?_⟩
  · rw [Equiv.symm_apply_eq, e1] at h; revert h; decide
  · rw [Equiv.eq_symm_apply, eq, e.apply_symm_apply]
    rcases (mem h).1 hh with rfl | rfl
    · exact one_smul _ _
    · decide
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · have ha' : a ∈ Subgroup.normalizer (H : Set G) := by
      refine Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer.1 fun h => hf h.1 h.2
    refine ⟨ha', lt_of_le_of_ne Subgroup.le_normalizer fun h => ha ?_⟩
    rw [← h] at ha'
    exact (QuotientGroup.eq.2 (by simpa using ha')).symm

end Arche.Drills.Items.WhichMaps
