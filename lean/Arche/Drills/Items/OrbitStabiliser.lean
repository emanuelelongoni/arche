import Mathlib

/-! Certificates for the fixed drills of `grp.actions.orbit-stabiliser-bijection`. The points
`1, 2, 3, …` of a drill are `0, 1, 2, …` here. -/

set_option autoImplicit false

namespace Arche.Drills.Items.OrbitStabiliser

open MulAction

/-- The elements that carry `x` to `h • x` form the left coset `hG_x`. -/
theorem carry_left {G X : Type*} [Group G] [MulAction G X] {x y : X} {h : G} (hy : h • x = y) :
    {g : G | g • x = y} = (fun s => h * s) '' (stabilizer G x : Set G) := by
  ext g
  constructor
  · intro hg
    refine ⟨h⁻¹ * g, ?_, by simp⟩
    change (h⁻¹ * g) • x = x
    rw [mul_smul, show g • x = y from hg, ← hy, inv_smul_smul]
  · rintro ⟨s, hs, rfl⟩
    change (h * s) • x = y
    rw [mul_smul, show s • x = x from hs, hy]

/-- They also form the right coset `G_y h`. -/
theorem carry_right {G X : Type*} [Group G] [MulAction G X] {x y : X} {h : G} (hy : h • x = y) :
    {g : G | g • x = y} = (fun t => t * h) '' (stabilizer G y : Set G) := by
  ext g
  constructor
  · intro hg
    refine ⟨g * h⁻¹, ?_, by simp⟩
    change (g * h⁻¹) • y = y
    rw [← hy, mul_smul, inv_smul_smul, show g • x = y from hg, hy]
  · rintro ⟨t, ht, rfl⟩
    change (t * h) • x = y
    rw [mul_smul, hy]
    exact ht

/-- `G_y = hG_x h⁻¹` for `y = h • x`. -/
theorem conjugate {G X : Type*} [Group G] [MulAction G X] {x y : X} {h : G} (hy : h • x = y) :
    (stabilizer G y : Set G) = (fun s => h * s * h⁻¹) '' (stabilizer G x : Set G) := by
  have e := (carry_right hy).symm.trans (carry_left hy)
  ext t
  constructor
  · intro ht
    obtain ⟨s, hs, hst⟩ := e.subset ⟨t, ht, rfl⟩
    exact ⟨s, hs, by simp only at hst ⊢; rw [hst]; simp⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hst⟩ := e.superset ⟨s, hs, rfl⟩
    simp only at hst ⊢
    rw [← hst]
    simpa using ht

/-- The rule `gG_x ↦ g • x` is a bijection from the left cosets of `G_x` to the orbit of `x`. -/
theorem bijection {G X : Type*} [Group G] [MulAction G X] (x : X) :
    ∃ e : G ⧸ stabilizer G x ≃ orbit G x, ∀ g : G, (e (g : G ⧸ stabilizer G x) : X) = g • x :=
  ⟨(orbitEquivQuotientStabilizer G x).symm, fun g => orbitEquivQuotientStabilizer_symm_apply G x g⟩

/-- `grp.actions.orbit-stabiliser-bijection/left-or-right`: if `h • x = y`, the elements that carry
`x` to `y` are `hG_x` and `G_y h`, for every left action. `G_x h` and `hG_y` fail, both in `S₃` with
`x = 1`, `y = 2` and `h = (1 2)`. -/
theorem left_or_right :
    (∀ (G X : Type*) [Group G] [MulAction G X] (x y : X) (h : G), h • x = y →
      {g : G | g • x = y} = (fun s => h * s) '' (stabilizer G x : Set G) ∧
      {g : G | g • x = y} = (fun t => t * h) '' (stabilizer G y : Set G)) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X] (x y : X) (h : G), h • x = y →
      {g : G | g • x = y} = (fun s => s * h) '' (stabilizer G x : Set G)) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X] (x y : X) (h : G), h • x = y →
      {g : G | g • x = y} = (fun t => h * t) '' (stabilizer G y : Set G)) := by
  refine ⟨fun G X _ _ x y h hy => ⟨carry_left hy, carry_right hy⟩, fun H => ?_, fun H => ?_⟩
  · have := (H (Equiv.Perm (Fin 3)) (Fin 3) 0 1 (Equiv.swap 0 1) (by decide)).superset
      ⟨Equiv.swap 1 2, by change Equiv.swap (1 : Fin 3) 2 • (0 : Fin 3) = 0; decide, rfl⟩
    revert this
    change ¬ ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) • (0 : Fin 3) = 1)
    decide
  · have := (H (Equiv.Perm (Fin 3)) (Fin 3) 0 1 (Equiv.swap 0 1) (by decide)).superset
      ⟨Equiv.swap 0 2, by change Equiv.swap (0 : Fin 3) 2 • (1 : Fin 3) = 1; decide, rfl⟩
    revert this
    change ¬ ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2) • (0 : Fin 3) = 1)
    decide

/-- `grp.actions.orbit-stabiliser-bijection/commutative`: points of one orbit of a commutative group
have the same stabiliser. In every group `G_y = hG_x h⁻¹` for `y = h • x`. -/
theorem commutative :
    (∀ (G X : Type*) [CommGroup G] [MulAction G X] (x y : X), y ∈ orbit G x →
      stabilizer G x = stabilizer G y) ∧
    (∀ (G X : Type*) [Group G] [MulAction G X] (x y : X) (h : G), h • x = y →
      (stabilizer G y : Set G) = (fun s => h * s * h⁻¹) '' (stabilizer G x : Set G)) := by
  refine ⟨?_, fun G X _ _ x y h hy => conjugate hy⟩
  rintro G X _ _ x _ ⟨h, rfl⟩
  apply SetLike.coe_injective
  rw [conjugate (x := x) (h := h) rfl]
  simp

/-- `grp.actions.orbit-stabiliser-bijection/three-points`: under `S₃` the three points form one orbit
and do not have the same stabiliser: that of `1` is `{e, (2 3)}`, that of `2` is `{e, (1 3)}`. In
every group the stabilisers of two points of one orbit are conjugate and equally large. -/
theorem three_points :
    (∀ i j : Fin 3, j ∈ orbit (Equiv.Perm (Fin 3)) i) ∧
    (¬ ∀ i j : Fin 3, stabilizer (Equiv.Perm (Fin 3)) i = stabilizer (Equiv.Perm (Fin 3)) j) ∧
    (stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) : Set (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 1 2} ∧
    (stabilizer (Equiv.Perm (Fin 3)) (1 : Fin 3) : Set (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 2} ∧
    (∀ (G X : Type*) [Group G] [MulAction G X] (x y : X), y ∈ orbit G x →
      (∃ h : G, (stabilizer G y : Set G) = (fun s => h * s * h⁻¹) '' (stabilizer G x : Set G)) ∧
      Nonempty (stabilizer G x ≃ stabilizer G y)) := by
  have s0 : (stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) : Set (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 1 2} := by
    ext g
    change g • (0 : Fin 3) = 0 ↔ g = 1 ∨ g = Equiv.swap 1 2
    revert g; decide
  have s1 : (stabilizer (Equiv.Perm (Fin 3)) (1 : Fin 3) : Set (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 2} := by
    ext g
    change g • (1 : Fin 3) = 1 ↔ g = 1 ∨ g = Equiv.swap 0 2
    revert g; decide
  refine ⟨fun i j => ⟨Equiv.swap i j, Equiv.swap_apply_left i j⟩, fun H => ?_, s0, s1, ?_⟩
  · have h : Equiv.swap (1 : Fin 3) 2 ∈ stabilizer (Equiv.Perm (Fin 3)) (1 : Fin 3) := by
      rw [← H 0 1]
      change Equiv.swap (1 : Fin 3) 2 • (0 : Fin 3) = 0
      decide
    revert h
    change ¬ (Equiv.swap (1 : Fin 3) 2 • (1 : Fin 3) = 1)
    decide
  · rintro G X _ _ x _ ⟨h, rfl⟩
    have c := conjugate (x := x) (h := h) rfl
    have inj : Function.Injective fun s : G => h * s * h⁻¹ := fun a b hab => by simpa using hab
    have e : (stabilizer G x : Set G) ≃ (stabilizer G (h • x) : Set G) :=
      (Equiv.Set.image _ (stabilizer G x : Set G) inj).trans 
        (Equiv.cast (congrArg (fun S : Set G => (S : Type _)) c.symm))
    exact ⟨⟨h, c⟩, ⟨e⟩⟩

/-- An orbit of `G` is as large as the subgroup's index, for the action on the left cosets. -/
theorem orbit_of_coset {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card (orbit G ((1 : G) : G ⧸ H)) = H.index := by
  rw [orbit_eq_univ, Nat.card_congr (Equiv.Set.univ _)]
  rfl

/-- `grp.actions.orbit-stabiliser-bijection/impossible-orbits`: for a group with 24 elements the size
of an orbit is `[G : G_x]` and divides 24, so it is never 5 or 9. The sizes 3 and 8 occur, for the
cyclic group with 24 elements. -/
theorem impossible_orbits :
    (∀ (G X : Type*) [Group G] [MulAction G X], Nat.card G = 24 → ∀ x : X,
      Nat.card (orbit G x) = (stabilizer G x).index ∧ Nat.card (orbit G x) ∣ 24 ∧
      Nat.card (orbit G x) ≠ 5 ∧ Nat.card (orbit G x) ≠ 9) ∧
    (∃ (G X : Type) (_ : Group G) (_ : MulAction G X) (x : X),
      Nat.card G = 24 ∧ Nat.card (orbit G x) = 3) ∧
    (∃ (G X : Type) (_ : Group G) (_ : MulAction G X) (x : X),
      Nat.card G = 24 ∧ Nat.card (orbit G x) = 8) := by
  have card : Nat.card (Multiplicative (ZMod 24)) = 24 := by simp
  have ind : ∀ d m : ℕ, 24 / Nat.gcd 24 d = m → 0 < m → m * d = 24 →
      (Subgroup.zpowers (Multiplicative.ofAdd ((d : ℕ) : ZMod 24))).index = d := by
    intro d m hm pos hd
    have h := (Subgroup.zpowers (Multiplicative.ofAdd ((d : ℕ) : ZMod 24))).card_mul_index
    rw [card, Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ (by norm_num),
      hm] at h
    exact Nat.eq_of_mul_eq_mul_left pos (h.trans hd.symm)
  refine ⟨?_, ⟨_, _, _, _, _, card, (orbit_of_coset _).trans (ind 3 8 (by decide) (by decide) rfl)⟩,
    ⟨_, _, _, _, _, card, (orbit_of_coset _).trans (ind 8 3 (by decide) (by decide) rfl)⟩⟩
  intro G X _ _ hG x
  have e : Nat.card (orbit G x) = (stabilizer G x).index :=
    Nat.card_congr (orbitEquivQuotientStabilizer G x)
  have d : Nat.card (orbit G x) ∣ 24 := by
    rw [e, ← hG]; exact Subgroup.index_dvd_card _
  exact ⟨e, d, fun h => by rw [h] at d; revert d; decide, fun h => by rw [h] at d; revert d; decide⟩

/-- `grp.actions.orbit-stabiliser-bijection/two-conditions`: in `S₅` 6 elements leave both `1` and `2`
alone, and 24 send `1` to `2`. The latter form the left coset `(1 2)G₁`, and `G₁` has 24 elements. -/
theorem two_conditions :
    Nat.card {g : Equiv.Perm (Fin 5) | g 0 = 0 ∧ g 1 = 1} = 6 ∧
    Nat.card {g : Equiv.Perm (Fin 5) | g 0 = 1} = 24 ∧
    {g : Equiv.Perm (Fin 5) | g 0 = 1} = (fun s => Equiv.swap 0 1 * s) ''
      (stabilizer (Equiv.Perm (Fin 5)) (0 : Fin 5) : Set (Equiv.Perm (Fin 5))) ∧
    Nat.card (stabilizer (Equiv.Perm (Fin 5)) (0 : Fin 5)) = 24 := by
  refine ⟨?_, ?_, carry_left (x := (0 : Fin 5)) (Equiv.swap_apply_left 0 1), ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  · change Nat.card {g : Equiv.Perm (Fin 5) // g 0 = 0} = 24
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel

/-- `grp.actions.orbit-stabiliser-bijection/infinite-group`: if an infinite group acts and the orbit
of `x` has 5 points, `G_x` has 5 left cosets, by the bijection `gG_x ↦ g • x`. Such an action
exists: the integers on the residues modulo 5. -/
theorem infinite_group :
    (∀ (G X : Type*) [Group G] [Infinite G] [MulAction G X] (x : X), Nat.card (orbit G x) = 5 →
      Nat.card (G ⧸ stabilizer G x) = 5 ∧
      ∃ e : G ⧸ stabilizer G x ≃ orbit G x,
        ∀ g : G, (e (g : G ⧸ stabilizer G x) : X) = g • x) ∧
    (∃ (G X : Type) (_ : Group G) (_ : MulAction G X) (x : X),
      Infinite G ∧ Nat.card (orbit G x) = 5) := by
  refine ⟨fun G X _ _ _ x h => ⟨?_, bijection x⟩, ?_⟩
  · rw [← h]; exact (Nat.card_congr (orbitEquivQuotientStabilizer G x)).symm
  · refine ⟨Multiplicative ℤ, _, inferInstance, inferInstance,
      ((1 : Multiplicative ℤ) : Multiplicative ℤ ⧸ (AddSubgroup.zmultiples (5 : ℤ)).toSubgroup),
      inferInstance, ?_⟩
    rw [orbit_of_coset, AddSubgroup.index_toSubgroup, Int.index_zmultiples]
    rfl

end Arche.Drills.Items.OrbitStabiliser
