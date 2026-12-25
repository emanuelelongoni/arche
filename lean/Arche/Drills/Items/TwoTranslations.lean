import Arche.Drills.Items.EveryTransitive

/-! Certificates for the fixed drills of `dev.grp.actions.regular.two-translations`.
The points `1, 2, 3, …` are `0, 1, 2, …` here, and permutations are composed from right to left. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.TwoTranslations

open EveryTransitive (S3 s12 s13 s23)

/-- The row of `a` in the multiplication table: the permutation `x ↦ ax`. -/
abbrev left {G : Type*} [Group G] (a : G) : Equiv.Perm G := Equiv.mulLeft a

/-- The column of `b` in the multiplication table: the permutation `x ↦ xb`. -/
abbrev right {G : Type*} [Group G] (b : G) : Equiv.Perm G := Equiv.mulRight b

/-! ### Rows with rows -/

/-- The rows of `a` and of `b` commute exactly when `ab = ba`. -/
theorem left_comm_iff {G : Type*} [Group G] (a b : G) :
    left a * left b = left b * left a ↔ a * b = b * a := by
  constructor
  · intro h
    simpa using Equiv.congr_fun h 1
  · intro h
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.coe_mulLeft, ← mul_assoc, h]

/-- Drill `dev.grp.actions.regular.two-translations/two-rows`. In every group the row of `a` and the row
of `b` commute exactly when `ab = ba` (option 2). Some rows do not commute (option 0). That the group is
abelian (option 1) and that `a = b` (option 3) are each sufficient and not necessary; for `a = e` the two
rows commute whatever `b` is. One after the other the rows send `x` to `abx`, or to `bax`. -/
theorem two_rows :
    (∀ (G : Type*) [Group G] (a b : G), left a * left b = left b * left a ↔ a * b = b * a) ∧
    (¬ ∀ (G : Type) [Group G] (a b : G), left a * left b = left b * left a) ∧
    ((∀ (G : Type*) [Group G], (∀ x y : G, x * y = y * x) →
        ∀ a b : G, left a * left b = left b * left a) ∧
      ¬ ∀ (G : Type) [Group G] (a b : G), left a * left b = left b * left a →
        ∀ x y : G, x * y = y * x) ∧
    ((∀ (G : Type*) [Group G] (a b : G), a = b → left a * left b = left b * left a) ∧
      (∀ (G : Type*) [Group G] (b : G), left 1 * left b = left b * left 1) ∧
      ¬ ∀ (G : Type) [Group G] (a b : G), left a * left b = left b * left a → a = b) ∧
    (∀ (G : Type*) [Group G] (a b x : G),
      (left a * left b) x = a * b * x ∧ (left b * left a) x = b * a * x) := by
  refine ⟨fun G _ => left_comm_iff, fun h => ?_, ⟨fun G _ h a b => (left_comm_iff a b).2 (h a b),
    fun h => ?_⟩, ⟨?_, fun G _ b => (left_comm_iff 1 b).2 (by simp), fun h => ?_⟩, fun G _ a b x => ?_⟩
  · exact absurd ((left_comm_iff _ _).1 (h S3 s12 s13)) (by decide)
  · exact absurd (h S3 1 1 rfl s12 s13) (by decide)
  · rintro G _ a _ rfl; rfl
  · exact absurd (h S3 1 s12 ((left_comm_iff _ _).2 (by simp))) (by decide)
  · simp [mul_assoc]

/-! ### Two copies -/

/-- `x ↦ xgh` is `x ↦ xh` followed by `x ↦ xg` exactly when `g` and `h` commute. -/
theorem right_mul_iff {G : Type*} [Group G] (g h : G) :
    right (g * h) = right g * right h ↔ h * g = g * h := by
  constructor
  · intro e
    simpa using (Equiv.congr_fun e 1).symm
  · intro e
    ext x
    simp [mul_assoc, e]

/-- If `g² = e` for every `g`, then any two elements commute. -/
theorem comm_of_sq {G : Type*} [Group G] (h : ∀ g : G, g ^ 2 = 1) (a b : G) : a * b = b * a := by
  have inv : ∀ g : G, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_left (by rw [← sq, h])
  rw [← inv (a * b), mul_inv_rev, inv, inv]

/-- Drill `dev.grp.actions.regular.two-translations/without-the-inverse`. In every group
`σ(gh) = σ(g)σ(h)` holds for all `g` and `h` exactly when the group is abelian (option 1). It fails in
`S₃`, so a condition is needed (option 0) and finiteness is not sufficient; it is not necessary either
(option 3). That `g² = e` for every `g` is sufficient and not necessary (option 2). For single `g` and
`h`, the two sides agree at `e` exactly when `hg = gh`, and then they agree everywhere. -/
theorem without_the_inverse :
    (∀ (G : Type*) [Group G],
      (∀ g h : G, right (g * h) = right g * right h) ↔ ∀ g h : G, g * h = h * g) ∧
    (¬ ∀ (G : Type) [Group G] (g h : G), right (g * h) = right g * right h) ∧
    ((∀ (G : Type*) [Group G], (∀ g : G, g ^ 2 = 1) → ∀ g h : G, g * h = h * g) ∧
      (∀ (G : Type*) [Group G], (∀ g : G, g ^ 2 = 1) →
        ∀ g h : G, right (g * h) = right g * right h) ∧
      ¬ ∀ (G : Type) [Group G], (∀ g h : G, right (g * h) = right g * right h) →
        ∀ g : G, g ^ 2 = 1) ∧
    ((¬ ∀ g h : S3, right (g * h) = right g * right h) ∧
      ¬ ∀ (G : Type) [Group G], (∀ g h : G, right (g * h) = right g * right h) → Finite G) ∧
    (∀ (G : Type*) [Group G] (g h : G),
      (∀ x, (right g * right h) x = x * h * g ∧ right (g * h) x = x * (g * h)) ∧
      ((right g * right h) 1 = right (g * h) 1 ↔ h * g = g * h) ∧
      (right (g * h) = right g * right h ↔ h * g = g * h)) := by
  have bad : ¬ ∀ g h : S3, right (g * h) = right g * right h := fun h =>
    absurd ((right_mul_iff _ _).1 (h s12 s13)) (by decide)
  refine ⟨fun G _ => ⟨fun h a b => ((right_mul_iff a b).1 (h a b)).symm,
      fun h a b => (right_mul_iff a b).2 (h b a)⟩, fun h => bad (h S3),
    ⟨fun G _ => comm_of_sq, fun G _ h a b => (right_mul_iff a b).2 (comm_of_sq h b a), fun h => ?_⟩, ⟨bad, fun h => ?_⟩,
    fun G _ g h => ⟨fun x => ⟨rfl, rfl⟩, by simp, right_mul_iff g h⟩⟩
  · exact absurd (h (Multiplicative (ZMod 3)) (fun a b => (right_mul_iff a b).2 (mul_comm b a))
      (Multiplicative.ofAdd 1)) (by decide)
  · have := h (Multiplicative ℤ) fun a b => (right_mul_iff a b).2 (mul_comm b a)
    exact not_finite (Multiplicative ℤ)

/-- The permutations of `G` that are at the same time of the form `x ↦ gx` and of the form `x ↦ xh`. -/
abbrev Both (G : Type*) [Group G] :=
  {p : Equiv.Perm G // (∃ g, ∀ x, p x = g * x) ∧ ∃ h, ∀ x, p x = x * h}

/-- If `gx = xh` for all `x`, then `g = h`, and `g` commutes with everything; and conversely. -/
theorem both_iff {G : Type*} [Group G] (g h : G) :
    (∀ x, g * x = x * h) ↔ g = h ∧ ∀ x, g * x = x * g := by
  constructor
  · intro e
    have : g = h := by simpa using e 1
    subst this
    exact ⟨rfl, e⟩
  · rintro ⟨rfl, e⟩
    exact e

/-- Such permutations correspond to the elements that commute with every element. -/
theorem card_both (G : Type*) [Group G] : Nat.card (Both G) = Nat.card {g : G // ∀ x, g * x = x * g} := by
  refine (Nat.card_congr (Equiv.ofBijective (fun g => ⟨left g.1, ⟨g.1, fun _ => rfl⟩,
    ⟨g.1, fun x => g.2 x⟩⟩) ⟨fun a b h => ?_, ?_⟩)).symm
  · have := Equiv.congr_fun (congrArg Subtype.val h) 1
    exact Subtype.ext (by simpa using this)
  · rintro ⟨p, ⟨g, hg⟩, ⟨h, hh⟩⟩
    exact ⟨⟨g, ((both_iff g h).1 fun x => (hg x).symm.trans (hh x)).2⟩,
      Subtype.ext (Equiv.ext fun x => (hg x).symm)⟩

/-- Two corners of the regular polygon with the corners `0, …, n - 1`, numbered around it, are
neighbours. -/
def Next {n : ℕ} (i j : ZMod n) : Prop := j = i + 1 ∨ i = j + 1

instance {n : ℕ} (i j : ZMod n) : Decidable (Next i j) := by unfold Next; infer_instance

/-- The symmetries of a regular polygon, given by what they do to the corners: the permutations that
carry neighbours, and only neighbours, to neighbours. -/
def Symmetries (n : ℕ) : Subgroup (Equiv.Perm (ZMod n)) where
  carrier := {p | ∀ i j, Next (p i) (p j) ↔ Next i j}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun ha hb i j => (ha _ _).trans (hb i j)
  inv_mem' := fun {a} ha i j => by
    have e : ∀ i, a (a⁻¹ i) = i := a.apply_symm_apply
    rw [← ha (a⁻¹ i) (a⁻¹ j), e, e]

instance (n : ℕ) [NeZero n] (p : Equiv.Perm (ZMod n)) : Decidable (p ∈ Symmetries n) :=
  inferInstanceAs (Decidable (∀ i j, Next (p i) (p j) ↔ Next i j))

/-- Drill `dev.grp.actions.regular.two-translations/left-and-right-at-once`. The numbers are `1` for `S₃`,
`2` for the group of the eight symmetries of a square, and `10` for every abelian group with `10`
elements; there is such a group. In every group `gx = xh` for all `x` means that `g = h` and that `g`
commutes with every element, so the number is the number of these elements. In `S₃` only `e` is one; for
the square the identity and the half turn are; in an abelian group all are. -/
theorem left_and_right_at_once :
    (Nat.card (Both S3) = 1 ∧
      Nat.card (Symmetries 4) = 8 ∧ Nat.card (Both (Symmetries 4)) = 2 ∧
      (∀ (G : Type*) [Group G], (∀ x y : G, x * y = y * x) → Nat.card G = 10 → Nat.card (Both G) = 10) ∧
      ∃ (G : Type) (_ : Group G), (∀ x y : G, x * y = y * x) ∧ Nat.card G = 10) ∧
    (∀ (G : Type*) [Group G] (g h : G), (∀ x, g * x = x * h) ↔ g = h ∧ ∀ x, g * x = x * g) ∧
    (∀ (G : Type*) [Group G], Nat.card (Both G) = Nat.card {g : G // ∀ x, g * x = x * g}) ∧
    (∀ g : S3, (∀ x, g * x = x * g) ↔ g = 1) ∧
    (∀ g : Symmetries 4, (∀ x, g * x = x * g) ↔ g = 1 ∨ ∀ i, g.1 i = i + 2) := by
  have h3 : ∀ g : S3, (∀ x, g * x = x * g) ↔ g = 1 := by decide
  have h4 : ∀ g : Symmetries 4, (∀ x, g * x = x * g) ↔ g = 1 ∨ ∀ i, g.1 i = i + 2 := by
    decide +kernel
  refine ⟨⟨?_, ?_, ?_, fun G _ h c => ?_, ⟨Multiplicative (ZMod 10), inferInstance, mul_comm, by simp⟩⟩,
    fun G _ => both_iff, card_both, h3, h4⟩
  · rw [card_both, Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · rw [card_both, Nat.card_eq_fintype_card]; decide +kernel
  · rw [card_both, ← c]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun g x => h g x)

/-! ### Regular or not? -/

/-- An action is regular if any point can be carried to any other, and only `e` leaves any point in its
place. (These are the words of the drills. The sets in the drills are not empty.) -/
def Regular (G X : Type*) [Group G] [MulAction G X] : Prop :=
  (∀ x y : X, ∃ g : G, g • x = y) ∧ ∀ (g : G) (x : X), g • x = x → g = 1

/-- An action is regular exactly when for any two points exactly one element carries the first to the
second. -/
theorem regular_iff (G X : Type*) [Group G] [MulAction G X] :
    Regular G X ↔ ∀ x y : X, ∃! g : G, g • x = y := by
  constructor
  · rintro ⟨h1, h2⟩ x y
    obtain ⟨g, hg⟩ := h1 x y
    refine ⟨g, hg, fun k hk => ?_⟩
    have := h2 (g⁻¹ * k) x (by rw [mul_smul, hk, ← hg, inv_smul_smul])
    exact (inv_mul_eq_one.1 this).symm
  · intro h
    exact ⟨fun x y => (h x y).exists, fun g x hg => (h x x).unique hg (one_smul G x)⟩

/-- The rotations of a regular polygon: each adds the same number to all corners. -/
def Rotations (n : ℕ) : Subgroup (Equiv.Perm (ZMod n)) where
  carrier := {p | ∃ k, ∀ i, p i = i + k}
  one_mem' := ⟨0, fun i => (add_zero i).symm⟩
  mul_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨l + k, fun i => by rw [Equiv.Perm.mul_apply, hk, hl, add_assoc]⟩
  inv_mem' := by
    rintro a ⟨k, hk⟩
    exact ⟨-k, fun i => by rw [Equiv.Perm.inv_eq_iff_eq, hk, neg_add_cancel_right]⟩

/-- The sides of a regular polygon, each given by its two ends. The rotations move them. -/
def Sides (n : ℕ) : SubMulAction (Rotations n) (Set (ZMod n)) where
  carrier := {s | ∃ i, s = {i, i + 1}}
  smul_mem' := by
    rintro ⟨g, k, hk⟩ _ ⟨i, rfl⟩
    refine ⟨i + k, ?_⟩
    rw [← Set.image_smul, Set.image_pair]
    change ({g i, g (i + 1)} : Set (ZMod n)) = _
    rw [hk, hk, add_right_comm]

/-- The group `{e, (1 2)(3 4), (1 3)(2 4), (1 4)(2 3)}`. -/
def Four : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {p | p = 1 ∨ p = c[0, 1] * c[2, 3] ∨ p = c[0, 2] * c[1, 3] ∨ p = c[0, 3] * c[1, 2]}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_ofPred_eq] <;> decide
  inv_mem' := by
    rintro a (rfl | rfl | rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide

instance (p : Equiv.Perm (Fin 4)) : Decidable (p ∈ Four) :=
  inferInstanceAs (Decidable (p = 1 ∨ _))

/-- A side of the hexagon is known from its first corner. -/
theorem side_inj : ∀ i j : ZMod 6, ({i, i + 1} : Set (ZMod 6)) = {j, j + 1} → i = j := by
  intro i j h
  have h1 : i = j ∨ i = j + 1 := h.subset (Or.inl rfl)
  have h2 : i + 1 = j ∨ i + 1 = j + 1 := h.subset (Or.inr rfl)
  revert h1 h2; clear h; revert i j; decide

/-- Drill `dev.grp.actions.regular.two-translations/which-are-regular`. Regular are the six rotations of a
regular hexagon on its sides (option 0), the group `{e, (1 2)(3 4), (1 3)(2 4), (1 4)(2 3)}` on four
points (option 2) and the integers on the integers (option 3). The twelve symmetries of the hexagon on its
six corners (option 1) and the powers of `(1 2 3)` on `1, 2, 3, 4` (option 4) are not: the reflection in
the line through two opposite corners leaves both in their places, and `4` is carried only to itself. Exactly one
rotation carries a side to a given side, the third group carries `1` to every point, and `n - m` is the
only integer that carries `m` to `n`. -/
theorem which_are_regular :
    (Regular (Rotations 6) (Sides 6) ∧ ¬ Regular (Symmetries 6) (ZMod 6) ∧ Regular Four (Fin 4) ∧
      Regular (Multiplicative ℤ) ℤ ∧
      ¬ Regular (Subgroup.zpowers (c[0, 1, 2] : Equiv.Perm (Fin 4))) (Fin 4)) ∧
    (Nat.card (Rotations 6) = 6 ∧ Nat.card (Symmetries 6) = 12 ∧ Nat.card (ZMod 6) = 6 ∧
      Nat.card Four = 4) ∧
    (∀ s t : Sides 6, ∃! g : Rotations 6, g • s = t) ∧
    (∀ k : ZMod 6, ∃ g : Symmetries 6, g ≠ 1 ∧ (∀ i, g • (k + i) = k - i) ∧
      g • k = k ∧ g • (k + 3) = k + 3) ∧
    (∀ y : Fin 4, ∃ g : Four, g • (0 : Fin 4) = y) ∧
    (∀ m n k : ℤ, k + m = n ↔ k = n - m) ∧
    (∀ g : Subgroup.zpowers (c[0, 1, 2] : Equiv.Perm (Fin 4)), g • (3 : Fin 4) = 3) := by
  have rot : ∀ (g : Rotations 6) (k i : ZMod 6), (∀ i, g.1 i = i + k) →
      g • ({i, i + 1} : Set (ZMod 6)) = {i + k, i + k + 1} := by
    intro g k i h
    rw [← Set.image_smul, Set.image_pair]
    change ({g.1 i, g.1 (i + 1)} : Set (ZMod 6)) = _
    rw [h, h, add_right_comm]
  have r0 : Regular (Rotations 6) (Sides 6) := by
    constructor
    · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
      refine ⟨⟨Equiv.addRight (j - i), j - i, fun _ => rfl⟩, Subtype.ext ?_⟩
      refine (rot _ (j - i) i fun _ => rfl).trans ?_
      rw [add_sub_cancel]
    · rintro g ⟨_, i, rfl⟩ h
      obtain ⟨k, hk⟩ := g.2
      have := side_inj _ _ ((rot g k i hk).symm.trans (congrArg Subtype.val h))
      have : k = 0 := by simpa using this
      exact Subtype.ext (Equiv.ext fun i => by rw [hk, this, add_zero]; rfl)
  have r2 : ∀ x y : Fin 4, ∃ g : Four, g • x = y := by decide +kernel
  have refl : ∀ k : ZMod 6, ∃ g : Symmetries 6, g ≠ 1 ∧ (∀ i, g • (k + i) = k - i) ∧
      g • k = k ∧ g • (k + 3) = k + 3 := by
    intro k
    have m : ∀ k, Equiv.subLeft (k + k) ∈ Symmetries 6 := by decide
    refine ⟨⟨Equiv.subLeft (k + k), m k⟩, fun h => ?_, fun i => ?_, ?_, ?_⟩
    · have := Equiv.congr_fun (congrArg Subtype.val h) (k + 1)
      change k + k - (k + 1) = k + 1 at this
      have no : ∀ k : ZMod 6, k + k - (k + 1) ≠ k + 1 := by decide
      exact no k this
    · change k + k - (k + i) = k - i
      abel
    · change k + k - k = k
      abel
    · change k + k - (k + 3) = k + 3
      revert k; decide
  have fix : ∀ g : Subgroup.zpowers (c[0, 1, 2] : Equiv.Perm (Fin 4)), g • (3 : Fin 4) = 3 := by
    rintro ⟨_, n, rfl⟩
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (by decide) n
  refine ⟨⟨r0, fun h => ?_, ⟨r2, by decide +kernel⟩, ⟨fun m n => ?_, fun k m h => ?_⟩, fun h => ?_⟩,
    ⟨?_, ?_, by simp, ?_⟩, (regular_iff _ _).1 r0, refl, r2 0, fun m n k => eq_sub_iff_add_eq.symm, fix⟩
  · obtain ⟨g, ne, -, h0, -⟩ := refl 0
    exact ne (h.2 g 0 h0)
  · exact ⟨Multiplicative.ofAdd (n - m), sub_add_cancel n m⟩
  · have h : k.toAdd + m = m := h
    exact Multiplicative.toAdd.injective (by simpa using h)
  · obtain ⟨g, hg⟩ := h.1 3 0
    exact absurd ((fix g).symm.trans hg) (by decide)
  · have e : ZMod 6 ≃ Rotations 6 := Equiv.ofBijective
      (fun k => ⟨Equiv.addRight k, k, fun _ => rfl⟩)
      ⟨fun a b h => by simpa using Equiv.congr_fun (congrArg Subtype.val h) 0,
        fun ⟨p, k, hk⟩ => ⟨k, Subtype.ext (Equiv.ext fun i => (hk i).symm)⟩⟩
    rw [← Nat.card_congr e]; simp
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · rw [Nat.card_eq_fintype_card]; decide +kernel

/-! ### A corner with an edge -/

section Cube

open EveryTransitive

/-- The pairs that consist of a corner of the cube and an edge ending there. The rotations move them. -/
def Pairs : SubMulAction Rot (Space × Set Space) where
  carrier := {p | IsCorner p.1 ∧ IsEdge p.2 ∧ p.1 ∈ p.2}
  smul_mem' := fun g _ ⟨h1, h2, h3⟩ =>
    ⟨corner_smul g h1, Edges.smul_mem g h2, Set.smul_mem_smul_set h3⟩

/-- A code for a corner: a sign for each coordinate. The coordinates are whole numbers. -/
def corner (s : Fin 3 → Bool) : Fin 3 → ℤ := fun i => if s i then 1 else -1

/-- A point with whole coordinates, as a point of space. -/
def real (z : Fin 3 → ℤ) : Space := fun i => (z i : ℝ)

theorem real_inj {z w : Fin 3 → ℤ} (h : real z = real w) : z = w :=
  funext fun i => Int.cast_injective (congrFun h i)

theorem corner_real (s : Fin 3 → Bool) : IsCorner (real (corner s)) := by
  intro i
  cases h : s i <;> simp [real, corner, h]

theorem exists_code {v : Space} (h : IsCorner v) : ∃ s, v = real (corner s) := by
  classical
  refine ⟨fun i => decide (v i = 1), funext fun i => ?_⟩
  rcases h i with h | h
  · simp [real, corner, h]
  · have : ¬ (-1 : ℝ) = 1 := by norm_num
    simp [real, corner, h, this]

/-- The corner that differs from `s` in the coordinate `i` alone. -/
def flip (s : Fin 3 → Bool) (i : Fin 3) : Fin 3 → Bool := Function.update s i (!s i)

/-- The pair with the corner `s` and the edge from there in the direction `i`. -/
def pair (p : (Fin 3 → Bool) × Fin 3) : Pairs :=
  ⟨(real (corner p.1), {real (corner p.1), real (corner (flip p.1 p.2))}), corner_real _,
    ⟨_, _, corner_real _, corner_real _, by
      have h : ∀ (s : Fin 3 → Bool) (i : Fin 3), ∃! j, corner s j ≠ corner (flip s i) j := by
        unfold ExistsUnique; decide
      simpa only [real, ne_eq, Int.cast_inj] using h p.1 p.2, rfl⟩, Or.inl rfl⟩

theorem pair_bijective : Function.Bijective pair := by
  constructor
  · rintro ⟨s, i⟩ ⟨t, j⟩ h
    have h1 := congrArg (fun p : Pairs => p.1.1) h
    have h2 := congrArg (fun p : Pairs => p.1.2) h
    simp only [pair] at h1 h2
    have mem : real (corner (flip s i)) ∈ ({real (corner t), real (corner (flip t j))} : Set Space) :=
      h2 ▸ Or.inr rfl
    have key : ∀ (s t : Fin 3 → Bool) (i j : Fin 3), corner s = corner t →
        (corner (flip s i) = corner t ∨ corner (flip s i) = corner (flip t j)) → s = t ∧ i = j := by
      decide +kernel
    obtain ⟨rfl, rfl⟩ := key s t i j (real_inj h1) (mem.imp real_inj real_inj)
    rfl
  · have go : ∀ v w : Space, IsCorner v → IsCorner w → (∃! i, v i ≠ w i) →
        ∃ p, pair p = ((v, {v, w}) : Space × Set Space) := by
      intro v w hv hw h
      obtain ⟨s, rfl⟩ := exists_code hv
      obtain ⟨t, rfl⟩ := exists_code hw
      have key : ∀ s t : Fin 3 → Bool, (∃! i, corner s i ≠ corner t i) → ∃ i, t = flip s i := by
        unfold ExistsUnique; decide +kernel
      obtain ⟨i, rfl⟩ := key s t (by simpa only [real, ne_eq, Int.cast_inj] using h)
      exact ⟨(s, i), rfl⟩
    rintro ⟨⟨u, e⟩, hu, ⟨v, w, hv, hw, h, he⟩, m⟩
    obtain rfl : e = {v, w} := he
    rcases m with m | m
    · obtain rfl : u = v := m
      obtain ⟨p, hp⟩ := go u w hv hw h
      exact ⟨p, Subtype.ext hp⟩
    · obtain rfl : u = w := m
      obtain ⟨p, hp⟩ := go u v hw hv (by simpa only [ne_comm] using h)
      exact ⟨p, Subtype.ext (hp.trans (by rw [Set.pair_comm]))⟩

/-- There are `8 · 3 = 24` pairs. -/
theorem card_pairs : Nat.card Pairs = 24 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ pair_bijective)]; simp

theorem ofCode_real (c : {c : Code // Good c}) (z : Fin 3 → ℤ) :
    ofCode c • real z = real ((codeMatrix c.1).mulVec z) := by
  funext i
  exact (RingHom.map_mulVec (Int.castRingHom ℝ) (codeMatrix c.1) z i).symm

theorem ofCode_bijective : Function.Bijective ofCode := by
  have inj : Function.Injective ofCode := by
    intro c d h
    have hM : ∀ j i, codeMatrix c.1 i j = codeMatrix d.1 i j := by
      intro j i
      have := ofCode_single c j i
      rw [h, ofCode_single d j i] at this
      exact_mod_cast this.symm
    have col : ∀ p q : Fin 3 × Bool, (∀ i : Fin 3, (if i = p.1 then (if p.2 then 1 else -1) else 0 : ℤ) =
        if i = q.1 then (if q.2 then 1 else -1) else 0) → p = q := by decide
    exact Subtype.ext (funext fun j => col _ _ (hM j))
  have fin : Finite Rot := Nat.finite_of_card_ne_zero (by rw [card_rot]; decide)
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨inj, ?_⟩
  rw [card_rot, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

/-- A rotation that leaves both ends of an edge in their places is the identity. -/
theorem fixes_edge {g : Rot} {v w : Space} (hv : IsCorner v) (hw : IsCorner w)
    (h : ∃! i, v i ≠ w i) (h1 : g • v = v) (h2 : g • w = w) : g = 1 := by
  obtain ⟨s, rfl⟩ := exists_code hv
  obtain ⟨t, rfl⟩ := exists_code hw
  have h : ∃! i, corner s i ≠ corner t i := by simpa only [real, ne_eq, Int.cast_inj] using h
  have key : ∀ c : Code, Good c → ∀ s t : Fin 3 → Bool, (∃! i, corner s i ≠ corner t i) →
      (codeMatrix c).mulVec (corner s) = corner s → (codeMatrix c).mulVec (corner t) = corner t →
      c = fun i => (i, true) := by
    unfold ExistsUnique; decide +kernel
  have one : ∀ g : Rot, g • real (corner s) = real (corner s) →
      g • real (corner t) = real (corner t) → ∃ hc, g = ofCode ⟨fun i => (i, true), hc⟩ := by
    intro g h1 h2
    obtain ⟨c, rfl⟩ := ofCode_bijective.2 g
    rw [ofCode_real] at h1 h2
    have e := key c.1 c.2 s t h (real_inj h1) (real_inj h2)
    exact ⟨e ▸ c.2, congrArg ofCode (Subtype.ext e)⟩
  obtain ⟨_, a⟩ := one g h1 h2
  obtain ⟨_, b⟩ := one 1 (one_smul _ _) (one_smul _ _)
  exact a.trans b.symm

/-- Drill `dev.grp.actions.regular.two-translations/corner-with-an-edge`. The action of the `24` rotations
of the cube on the pairs of a corner and an edge ending there is regular. A rotation that leaves a corner
in its place leaves every point of the diagonal through it in its place; if it also carries an edge at
this corner to itself, it is the identity. There are `24` pairs, and for a given pair each of them is
reached by exactly one rotation. -/
theorem corner_with_an_edge :
    Regular Rot Pairs ∧
    (Nat.card Rot = 24 ∧ Nat.card {v : Space // IsCorner v} = 8 ∧ Nat.card Pairs = 24) ∧
    (∀ (g : Rot) (v : Space), IsCorner v → g • v = v → ∀ t : ℝ, g • (t • v) = t • v) ∧
    (∀ (g : Rot) (v : Space) (e : Set Space), IsCorner v → IsEdge e → v ∈ e → g • v = v → g • e = e →
      g = 1) ∧
    (∀ p : Pairs, Function.Bijective fun g : Rot => g • p) := by
  have free : ∀ (g : Rot) (v : Space) (e : Set Space), IsCorner v → IsEdge e → v ∈ e → g • v = v →
      g • e = e → g = 1 := by
    have go : ∀ (g : Rot) (v w : Space), IsCorner v → IsCorner w → (∃! i, v i ≠ w i) → g • v = v →
        g • ({v, w} : Set Space) = {v, w} → g = 1 := by
      intro g v w hv hw h h1 h2
      refine fixes_edge hv hw h h1 ?_
      have m : g • w ∈ ({v, w} : Set Space) := h2 ▸ Set.smul_mem_smul_set (Or.inr rfl)
      rcases m with m | m
      · obtain ⟨i, hi, -⟩ := h
        exact absurd (congrFun (MulAction.injective g (h1.trans m.symm)) i) hi
      · exact m
    rintro g u _ hu ⟨v, w, hv, hw, h, rfl⟩ m h1 h2
    rcases m with m | m
    · obtain rfl : u = v := m
      exact go g u w hv hw h h1 h2
    · obtain rfl : u = w := m
      exact go g u v hw hv (by simpa only [ne_comm] using h) h1 (by rwa [Set.pair_comm])
  have free' : ∀ (g : Rot) (p : Pairs), g • p = p → g = 1 := fun g p h =>
    free g p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 (congrArg (fun p : Pairs => p.1.1) h)
      (congrArg (fun p : Pairs => p.1.2) h)
  have bij : ∀ p : Pairs, Function.Bijective fun g : Rot => g • p := by
    intro p
    have fin : Finite Pairs := Nat.finite_of_card_ne_zero (by rw [card_pairs]; decide)
    refine (Nat.bijective_iff_injective_and_card _).2 ⟨fun a b h => ?_, by rw [card_rot, card_pairs]⟩
    have := free' (b⁻¹ * a) p (by rw [mul_smul, show a • p = b • p from h, inv_smul_smul])
    exact (inv_mul_eq_one.1 this).symm
  refine ⟨⟨fun p q => (bij p).2 q, free'⟩, ⟨card_rot, ?_, card_pairs⟩, fun g v _ h t => ?_, free, bij⟩
  · have e : (Fin 3 → Bool) ≃ {v : Space // IsCorner v} := Equiv.ofBijective
      (fun s => ⟨real (corner s), corner_real s⟩)
      ⟨fun s t h => by
        have key : ∀ s t : Fin 3 → Bool, corner s = corner t → s = t := by decide
        exact key s t (real_inj (congrArg Subtype.val h)),
        fun ⟨v, hv⟩ => (exists_code hv).imp fun s hs => Subtype.ext hs.symm⟩
    rw [← Nat.card_congr e]; simp
  · rw [smul_comm, h]

end Cube

/-! ### Another point, other names -/

/-- Drill `dev.grp.actions.regular.two-translations/new-names`. Suppose that for any two points exactly
one element carries the first to the second, and let `y = a • x`. The one element that carries `y` to the
point `g • x` is `ga⁻¹` (option 2). In one example, `S₄` acting on itself, each of `ga`, `ag` and `a⁻¹g`
carries `y` to another point. In both ways of giving names, `h` carries the point with the name `k` to the
point with the name `hk`. -/
theorem new_names :
    (∀ (G X : Type*) [Group G] [MulAction G X], (∀ p q : X, ∃! g : G, g • p = q) →
      ∀ (x y : X) (a g : G), y = a • x →
        x = a⁻¹ • y ∧ ∀ n : G, n • y = g • x ↔ n = g * a⁻¹) ∧
    (∃ (G X : Type) (_ : Group G) (_ : MulAction G X), (∀ p q : X, ∃! g : G, g • p = q) ∧
      ∃ (x y : X) (a g : G), y = a • x ∧
        (g * a) • y ≠ g • x ∧ (a * g) • y ≠ g • x ∧ (a⁻¹ * g) • y ≠ g • x) ∧
    (∀ (G X : Type*) [Group G] [MulAction G X] (z : X) (h k : G), h • (k • z) = (h * k) • z) := by
  refine ⟨fun G X _ _ H x y a g hy => ?_, ?_, fun G X _ _ z h k => (mul_smul h k z).symm⟩
  · subst hy
    refine ⟨(inv_smul_smul a x).symm, fun n => ⟨fun h => ?_, ?_⟩⟩
    · exact (H (a • x) (g • x)).unique h (by rw [mul_smul, inv_smul_smul])
    · rintro rfl
      rw [mul_smul, inv_smul_smul]
  · refine ⟨Equiv.Perm (Fin 4), Equiv.Perm (Fin 4), inferInstance, inferInstance, fun p q =>
      ⟨q * p⁻¹, by simp, fun g hg => by rw [← hg]; simp⟩, 1, c[0, 1, 2], c[0, 1, 2], c[2, 3], ?_⟩
    decide

/-! ### What commutes with it? -/

/-- The permutations of `X` that commute with every permutation in the group `H`. -/
abbrev Commuting {X : Type*} (H : Subgroup (Equiv.Perm X)) := {p : Equiv.Perm X // ∀ q ∈ H, p * q = q * p}

/-- The group of all `x ↦ gx`. -/
def lefts (G : Type*) [Group G] : Subgroup (Equiv.Perm G) where
  carrier := Set.range left
  one_mem' := ⟨1, by ext; simp⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, by ext; simp⟩
  inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, by ext; simp⟩

/-- What commutes with all `x ↦ gx` are the maps `x ↦ xh`. -/
theorem commutes_lefts_iff {G : Type*} [Group G] (p : Equiv.Perm G) :
    (∀ q ∈ lefts G, p * q = q * p) ↔ ∃ h, p = right h := by
  constructor
  · intro H
    refine ⟨p 1, Equiv.ext fun x => ?_⟩
    simpa using Equiv.congr_fun (H _ ⟨x, rfl⟩) 1
  · rintro ⟨h, rfl⟩ _ ⟨g, rfl⟩
    ext x; simp [mul_assoc]

/-- As many permutations commute with all `x ↦ gx` as the group has elements. -/
theorem card_commuting_lefts (G : Type*) [Group G] : Nat.card (Commuting (lefts G)) = Nat.card G := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun h => ⟨right h, (commutes_lefts_iff _).2 ⟨h, rfl⟩⟩) ⟨fun a b h => ?_, ?_⟩)).symm
  · simpa using Equiv.congr_fun (congrArg Subtype.val h) 1
  · rintro ⟨p, hp⟩
    obtain ⟨h, rfl⟩ := (commutes_lefts_iff p).1 hp
    exact ⟨h, rfl⟩

/-- What commutes with `c` commutes with every power of `c`. -/
theorem commutes_powers_iff {X : Type*} (c p : Equiv.Perm X) :
    (∀ q ∈ Subgroup.zpowers c, p * q = q * p) ↔ p * c = c * p := by
  constructor
  · exact fun h => h c (Subgroup.mem_zpowers c)
  · rintro h _ ⟨n, rfl⟩
    exact (Commute.zpow_right h n)

/-- The permutation `(1 2 3 4 5)`. -/
abbrev five : Equiv.Perm (Fin 5) := c[0, 1, 2, 3, 4]

/-- The permutation `(1 2 3)(4 5 6)`. -/
abbrev threes : Equiv.Perm (Fin 6) := c[0, 1, 2] * c[3, 4, 5]

/-- Drill `dev.grp.actions.regular.two-translations/count-what-commutes`. The numbers are `12`, for every
group with `12` elements, `5` and `18`. What commutes with all `x ↦ gx` are the maps `x ↦ xh`, as many as
the group has elements. The powers of `(1 2 3 4 5)` act regularly, and exactly they commute with all of
them. For `(1 2 3)(4 5 6)` the number `1` can go to any of the six numbers, this decides the images of `2`
and `3`, and then `4` can go to exactly the three numbers that are left, which decides everything. -/
theorem count_what_commutes :
    ((∀ (G : Type*) [Group G], Nat.card G = 12 → Nat.card (Commuting (lefts G)) = 12) ∧
      Nat.card (Commuting (Subgroup.zpowers five)) = 5 ∧
      Nat.card (Commuting (Subgroup.zpowers threes)) = 18) ∧
    (∃ (G : Type) (_ : Group G), Nat.card G = 12) ∧
    (∀ (G : Type*) [Group G] (p : Equiv.Perm G),
      (∀ q ∈ lefts G, p * q = q * p) ↔ ∃ h, ∀ x, p x = x * h) ∧
    (Regular (Subgroup.zpowers five) (Fin 5) ∧
      ∀ p, (∀ q ∈ Subgroup.zpowers five, p * q = q * p) ↔ p ∈ Subgroup.zpowers five) ∧
    ((∀ p : Commuting (Subgroup.zpowers threes),
        p.1 1 = threes (p.1 0) ∧ p.1 2 = threes (threes (p.1 0)) ∧
        p.1 4 = threes (p.1 3) ∧ p.1 5 = threes (threes (p.1 3))) ∧
      ∀ a b : Fin 6, (∃ p : Commuting (Subgroup.zpowers threes), p.1 0 = a ∧ p.1 3 = b) ↔
        b ≠ a ∧ b ≠ threes a ∧ b ≠ threes (threes a)) := by
  have card : ∀ {n : ℕ} (c : Equiv.Perm (Fin n)), Nat.card (Commuting (Subgroup.zpowers c)) =
      (Finset.univ.filter fun p : Equiv.Perm (Fin n) => p * c = c * p).card := by
    intro n c
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun p => commutes_powers_iff c p),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have pow5 : ∀ p : Equiv.Perm (Fin 5), p * five = five * p → ∃ n : Fin 5, five ^ n.1 = p := by
    decide +kernel
  have reg5 : ∀ x y : Fin 5, ∃ n : Fin 5, (five ^ n.1) x = y := by decide +kernel
  have val : ∀ p : Equiv.Perm (Fin 6), p * threes = threes * p → ∀ x, p (threes x) = threes (p x) :=
    fun p h x => Equiv.congr_fun h x
  refine ⟨⟨fun G _ h => (card_commuting_lefts G).trans h, ?_, ?_⟩,
    ⟨Multiplicative (ZMod 12), inferInstance, by simp⟩, fun G _ p => ?_, ⟨⟨fun x y => ?_, ?_⟩, fun p => ?_⟩,
    fun p => ?_, ?_⟩
  · rw [card]; decide +kernel
  · rw [card]; decide +kernel
  · rw [commutes_lefts_iff]
    exact exists_congr fun h => Equiv.ext_iff
  · obtain ⟨n, hn⟩ := reg5 x y
    exact ⟨⟨five ^ n.1, Subgroup.npow_mem_zpowers five n.1⟩, hn⟩
  · rintro ⟨g, hg⟩ x h
    obtain ⟨n, rfl⟩ := pow5 g ((commutes_powers_iff five g).1 fun q hq => by
      obtain ⟨a, rfl⟩ := hg
      obtain ⟨b, rfl⟩ := hq
      exact (Commute.refl five).zpow_zpow a b)
    have key : ∀ (n : Fin 5) (x : Fin 5), (five ^ n.1) x = x → five ^ n.1 = 1 := by decide +kernel
    exact Subtype.ext (key n x h)
  · rw [commutes_powers_iff]
    constructor
    · intro h
      obtain ⟨n, rfl⟩ := pow5 p h
      exact Subgroup.npow_mem_zpowers five n.1
    · rintro ⟨n, rfl⟩
      exact ((Commute.refl five).zpow_left n)
  · have h := val p.1 ((commutes_powers_iff _ _).1 p.2)
    have h0 := h 0; have h1 := h 1; have h3 := h 3; have h4 := h 4
    rw [show threes 0 = 1 by decide] at h0
    rw [show threes 1 = 2 by decide] at h1
    rw [show threes 3 = 4 by decide] at h3
    rw [show threes 4 = 5 by decide] at h4
    exact ⟨h0, by rw [h1, h0], h3, by rw [h4, h3]⟩
  · have key : ∀ a b : Fin 6, (∃ p : Equiv.Perm (Fin 6), p * threes = threes * p ∧ p 0 = a ∧ p 3 = b) ↔
        b ≠ a ∧ b ≠ threes a ∧ b ≠ threes (threes a) := by decide +kernel
    intro a b
    rw [← key]
    exact ⟨fun ⟨p, h⟩ => ⟨p.1, (commutes_powers_iff _ _).1 p.2, h⟩,
      fun ⟨p, hp, h⟩ => ⟨⟨p, (commutes_powers_iff _ _).2 hp⟩, h⟩⟩

/-- The permutations of the integers that leave every negative number in its place. -/
def KeepNegative : Subgroup (Equiv.Perm ℤ) where
  carrier := {p | ∀ n < 0, p n = n}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} ha hb n hn => by rw [Equiv.Perm.mul_apply, hb n hn, ha n hn]
  inv_mem' := fun {a} ha n hn => by rw [Equiv.Perm.inv_eq_iff_eq, ha n hn]

/-- Drill `dev.grp.actions.regular.two-translations/bijection-for-free`. In every group, finite or not, a
map `f` with `f(gx) = gf(x)` for all `g` and `x` is a bijection: it is `x ↦ xc` with `c = f(e)`, and
`x ↦ xc⁻¹` undoes it. On the left cosets of a subgroup of an infinite group a map that respects the action
can fail to be injective. -/
theorem bijection_for_free :
    (∀ (G : Type*) [Group G] (f : G → G), (∀ g x, f (g * x) = g * f x) →
      Function.Bijective f ∧ (∀ g, f g = g * f 1) ∧ ∀ g, f g * (f 1)⁻¹ = g ∧ f (g * (f 1)⁻¹) = g) ∧
    (∃ (G : Type) (_ : Group G) (H : Subgroup G) (f : G ⧸ H → G ⧸ H), Infinite G ∧
      (∀ (g : G) (x : G ⧸ H), f (g • x) = g • f x) ∧ ¬ Function.Injective f) := by
  constructor
  · intro G _ f h
    have h1 : ∀ g, f g = g * f 1 := fun g => by simpa using h g 1
    have h2 : ∀ g, f g * (f 1)⁻¹ = g ∧ f (g * (f 1)⁻¹) = g := fun g => by
      constructor
      · rw [h1 g, mul_inv_cancel_right]
      · rw [h1 (g * _), inv_mul_cancel_right]
    exact ⟨⟨fun a b e => by rw [← (h2 a).1, e, (h2 b).1], fun g => ⟨_, (h2 g).2⟩⟩, h1, h2⟩
  · let a : Equiv.Perm ℤ := Equiv.addRight (-1)
    have ha : ∀ n, a n = n + -1 := fun _ => rfl
    have hc : ∀ (p : Equiv.Perm ℤ), (∀ n < -1, p n = n) → a⁻¹ * p * a ∈ KeepNegative := by
      intro p hp n hn
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, ha, hp _ (by omega)]
    refine ⟨Equiv.Perm ℤ, inferInstance, KeepNegative,
      Quotient.lift (fun g => ((g * a : Equiv.Perm ℤ) : Equiv.Perm ℤ ⧸ KeepNegative)) ?_, ?_, ?_, ?_⟩
    · intro g k h
      have h : g⁻¹ * k ∈ KeepNegative := QuotientGroup.leftRel_apply.1 h
      refine QuotientGroup.eq.2 ?_
      have := hc _ fun n hn => h n (by omega)
      simpa [mul_assoc] using this
    · exact Infinite.of_injective (fun n : ℤ => (Equiv.addRight n : Equiv.Perm ℤ)) fun m n h => by
        simpa using Equiv.congr_fun h 0
    · intro g x
      induction x using QuotientGroup.induction_on with
      | H x => exact congrArg _ (mul_assoc g x a)
    · intro inj
      have e : ((Equiv.swap (-1) 0 : Equiv.Perm ℤ) : Equiv.Perm ℤ ⧸ KeepNegative) =
          ((1 : Equiv.Perm ℤ) : Equiv.Perm ℤ ⧸ KeepNegative) := by
        apply inj
        refine (QuotientGroup.eq.2 ?_).symm
        have := hc (Equiv.swap (-1) 0) fun n hn =>
          Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
        simpa [mul_assoc] using this
      have := QuotientGroup.eq.1 e.symm (-1) (by norm_num)
      simp at this

end Arche.Drills.Items.TwoTranslations
