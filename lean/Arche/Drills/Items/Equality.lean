import Mathlib

set_option autoImplicit false

open Pointwise MulOpposite

namespace Arche.Drills.Items.Equality

/-!
Certificates for the drills of `library/drills/grp.cosets.coset-equality.yaml`, except the ones with
purpose `what-a-coset-shares`, which are in `ReadingShare.lean`.

The left coset `aH` is `a • (H : Set G)`, and the right coset `Ha` is `op a • (H : Set G)`.
`S₃` is `Equiv.Perm (Fin 3)`; the points 1, 2, 3 are `0, 1, 2`, and the right factor of a product
acts first.
-/

/-- `S₃`, with `(1 2)`, `(1 3)` and `(1 2 3)`. -/
abbrev S3 := Equiv.Perm (Fin 3)
abbrev s12 : S3 := Equiv.swap 0 1
abbrev s13 : S3 := Equiv.swap 0 2
abbrev c123 : S3 := c[0, 1, 2]

/-- The subgroup `{e, (1 2)}` of `S₃`. -/
def H : Subgroup S3 where
  carrier := {x | x = 1 ∨ x = s12}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> decide
  inv_mem' := by
    rintro x (rfl | rfl) <;> decide

instance (x : S3) : Decidable (x ∈ H) := inferInstanceAs (Decidable (x = 1 ∨ x = s12))

theorem left_eq {G : Type*} [Group G] (L : Subgroup G) (a b : G) :
    a • (L : Set G) = b • (L : Set G) ↔ a⁻¹ * b ∈ L := leftCoset_eq_iff L

theorem right_eq {G : Type*} [Group G] (L : Subgroup G) (a b : G) :
    op a • (L : Set G) = op b • (L : Set G) ↔ b * a⁻¹ ∈ L := rightCoset_eq_iff L

/-- Drill `grp.cosets.coset-equality/fault-cancel`. When `aH = bH`, the first two lines hold in every
group, and the fourth follows from the third for each `h`. In `S₃` with `H = {e, (1 2)}`, `a = e`,
`b = (1 2)` the claim fails, and for no `h` in `H` can one take `h' = h`. -/
theorem fault_cancel :
    (∀ (G : Type*) [Group G] (L : Subgroup G) (a b : G), a • (L : Set G) = b • (L : Set G) →
      ∀ h ∈ L, a * h ∈ a • (L : Set G) ∧ a * h ∈ b • (L : Set G) ∧ (∃ h' ∈ L, a * h = b * h') ∧
        (a * h = b * h → a = b)) ∧
    ((1 : S3) • (H : Set S3) = s12 • (H : Set S3) ∧ (1 : S3) ≠ s12 ∧
      ∀ h ∈ H, 1 * h ≠ s12 * h) := by
  refine ⟨fun G _ L a b e h hh => ?_, ?_, by decide, by decide⟩
  · have h1 : a * h ∈ a • (L : Set G) := ⟨h, hh, rfl⟩
    have h2 : a * h ∈ b • (L : Set G) := e ▸ h1
    obtain ⟨h', hh', e'⟩ := h2
    exact ⟨h1, ⟨h', hh', e'⟩, ⟨h', hh', e'.symm⟩, mul_right_cancel⟩
  · rw [left_eq]; decide

/-- Drill `grp.cosets.coset-equality/fault-inverses`. When `aH = bH` the first two lines hold in every
group, the test for `a⁻¹H = b⁻¹H` is `ab⁻¹ ∈ H`, and what was shown is `Ha⁻¹ = Hb⁻¹`. In `S₃` with
`H = {e, (1 2)}`, `a = (1 3)`, `b = (1 2 3)`, `aH = bH` while `ab⁻¹ ∉ H` and `a⁻¹H ≠ b⁻¹H`. -/
theorem fault_inverses :
    (∀ (G : Type*) [Group G] (L : Subgroup G) (a b : G),
      (a • (L : Set G) = b • (L : Set G) → a⁻¹ * b ∈ L ∧ b⁻¹ * a ∈ L) ∧
      (a⁻¹)⁻¹ * b⁻¹ = a * b⁻¹ ∧
      (a⁻¹ • (L : Set G) = b⁻¹ • (L : Set G) ↔ a * b⁻¹ ∈ L) ∧
      (b⁻¹ * a ∈ L ↔ op a⁻¹ • (L : Set G) = op b⁻¹ • (L : Set G)) ∧
      (a • (L : Set G))⁻¹ = op a⁻¹ • (L : Set G)) ∧
    (s13 • (H : Set S3) = c123 • (H : Set S3) ∧ c123⁻¹ * s13 ∈ H ∧ s13 * c123⁻¹ ∉ H ∧
      s13⁻¹ • (H : Set S3) ≠ c123⁻¹ • (H : Set S3)) := by
  refine ⟨fun G _ L a b => ⟨fun e => ?_, by group, ?_, ?_, ?_⟩, ?_, by decide, by decide, ?_⟩
  · rw [left_eq] at e
    exact ⟨e, by simpa using L.inv_mem e⟩
  · rw [left_eq, inv_inv]
  · rw [right_eq, inv_inv]
  · ext x
    rw [Set.mem_inv, mem_leftCoset_iff, mem_rightCoset_iff, SetLike.mem_coe, SetLike.mem_coe,
      ← inv_mem_iff]
    simp
  · rw [left_eq]; decide
  · rw [Ne, left_eq]; decide

/-- Drill `grp.cosets.coset-equality/rules-on-cosets`. In every group `Hg⁻¹` and `gHg⁻¹` depend only on
`gH`. In `S₃` with `H = {e, (1 2)}` neither `Hg` nor `g²H` does: `(1 3)` and `(1 3)(1 2)` give the same
left coset. With `b = ah` the equations of the explanation hold. The example is the one named there:
`a = (1 3)`, `b = (1 2 3) = (1 3)(1 2)`, where `aH = bH`, `Ha ≠ Hb`, `a²H = H` and `b²H ≠ H`. Here
`gHg⁻¹` is the image of `H` under `x ↦ gxg⁻¹`. -/
theorem rules_on_cosets :
    (∀ (G : Type*) [Group G] (L : Subgroup G) (a b : G), a • (L : Set G) = b • (L : Set G) →
      op a⁻¹ • (L : Set G) = op b⁻¹ • (L : Set G) ∧
      (fun x => a * x * a⁻¹) '' (L : Set G) = (fun x => b * x * b⁻¹) '' (L : Set G)) ∧
    (∀ (G : Type*) [Group G] (L : Subgroup G) (a h : G), h ∈ L →
      (∀ k : G, k * (a * h)⁻¹ = k * h⁻¹ * a⁻¹) ∧
      op h⁻¹ • (L : Set G) = L ∧ (fun x => h * x * h⁻¹) '' (L : Set G) = L ∧
      (a * h) ^ 2 • (L : Set G) = (a * h * a) • (L : Set G)) ∧
    (s13 * s12 = c123 ∧ s13 • (H : Set S3) = c123 • (H : Set S3) ∧
      op s13 • (H : Set S3) ≠ op c123 • (H : Set S3) ∧
      s13 ^ 2 • (H : Set S3) = (H : Set S3) ∧ c123 ^ 2 • (H : Set S3) ≠ (H : Set S3) ∧
      s13 ^ 2 • (H : Set S3) ≠ c123 ^ 2 • (H : Set S3)) := by
  have sq : s13 ^ 2 • (H : Set S3) = (H : Set S3) := by
    rw [show s13 ^ 2 = 1 by decide, one_smul]
  have ne : s13 ^ 2 • (H : Set S3) ≠ c123 ^ 2 • (H : Set S3) := by
    rw [Ne, left_eq]; decide
  refine ⟨fun G _ L a b e => ⟨?_, ?_⟩, fun G _ L a h hh => ⟨fun k => by group, ?_, ?_, ?_⟩,
    by decide, ?_, ?_, sq, fun h => ne (sq.trans h.symm), ne⟩
  · rw [left_eq] at e
    rw [right_eq, inv_inv]
    simpa using L.inv_mem e
  · rw [left_eq] at e
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(a⁻¹ * b)⁻¹ * y * (a⁻¹ * b), L.mul_mem (L.mul_mem (L.inv_mem e) hy) e, ?_⟩
      group
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(a⁻¹ * b) * y * (a⁻¹ * b)⁻¹, L.mul_mem (L.mul_mem e hy) (L.inv_mem e), ?_⟩
      group
  · have := (right_eq L h⁻¹ 1).2 (by simpa using hh)
    simpa using this
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact L.mul_mem (L.mul_mem hh hy) (L.inv_mem hh)
    · intro hx
      exact ⟨h⁻¹ * x * h, L.mul_mem (L.mul_mem (L.inv_mem hh) hx) hh, by group⟩
  · rw [eq_comm, left_eq]
    have : (a * h * a)⁻¹ * (a * h) ^ 2 = h := by simp [pow_two, mul_assoc]
    rw [this]; exact hh
  · rw [left_eq]; decide
  · rw [Ne, right_eq]; decide

/-- `a + nℤ` as a set of integers. -/
abbrev res (n a : ℤ) : Set ℤ := a +ᵥ (AddSubgroup.zmultiples n : Set ℤ)

theorem res_iff (n a b : ℤ) : res n a = res n b ↔ n ∣ b - a := by
  rw [res, res, leftAddCoset_eq_iff, Int.mem_zmultiples_iff, neg_add_eq_sub]

/-- Drill `grp.cosets.coset-equality/rules-on-remainders`. `a + 6ℤ ↦ a + nℤ` makes sense exactly when
`6ℤ ⊆ nℤ`. It does for `n = 3`, and for `n = 4` and `n = 12` the two names 0 and 6 of one coset give
different values. -/
theorem rules_on_remainders :
    (∀ n : ℤ, (∀ a b : ℤ, res 6 a = res 6 b → res n a = res n b) ↔
      AddSubgroup.zmultiples (6 : ℤ) ≤ AddSubgroup.zmultiples n) ∧
    (∃ f : Set ℤ → Set ℤ, ∀ a : ℤ, f (res 6 a) = res 3 a) ∧
    (¬ ∃ f : Set ℤ → Set ℤ, ∀ a : ℤ, f (res 6 a) = res 4 a) ∧
    (¬ ∃ f : Set ℤ → Set ℤ, ∀ a : ℤ, f (res 6 a) = res 12 a) ∧
    AddSubgroup.zmultiples (6 : ℤ) ≤ AddSubgroup.zmultiples 3 ∧
    res 6 0 = res 6 6 ∧ (6 : ℤ) ∉ AddSubgroup.zmultiples (4 : ℤ) ∧
    (6 : ℤ) ∉ AddSubgroup.zmultiples (12 : ℤ) := by
  have e06 : res 6 0 = res 6 6 := by rw [res_iff]; decide
  have h3 : ∀ a b : ℤ, res 6 a = res 6 b → res 3 a = res 3 b := by
    intro a b h; rw [res_iff] at h ⊢; omega
  refine ⟨fun n => ?_, ?_, ?_, ?_, ?_, e06, ?_, ?_⟩
  · simp only [res_iff]
    constructor
    · intro h x hx
      rw [Int.mem_zmultiples_iff] at hx ⊢
      simpa using h 0 x (by simpa using hx)
    · intro h a b hab
      exact Int.mem_zmultiples_iff.1 (h (Int.mem_zmultiples_iff.2 hab))
  · classical
    refine ⟨fun C => if h : ∃ a, res 6 a = C then res 3 h.choose else ∅, fun a => ?_⟩
    have h : ∃ b, res 6 b = res 6 a := ⟨a, rfl⟩
    simp only [dite_eq_left h]
    exact h3 _ _ h.choose_spec
  · rintro ⟨f, hf⟩
    have : res 4 0 = res 4 6 := by rw [← hf, ← hf, e06]
    rw [res_iff] at this; revert this; decide
  · rintro ⟨f, hf⟩
    have : res 12 0 = res 12 6 := by rw [← hf, ← hf, e06]
    rw [res_iff] at this; revert this; decide
  · intro x hx
    rw [Int.mem_zmultiples_iff] at hx ⊢; omega
  · rw [Int.mem_zmultiples_iff]; decide
  · rw [Int.mem_zmultiples_iff]; decide

/-- Drill `grp.cosets.coset-equality/an-extra-factor`. For `h ∈ H`, `ahH = aH` and `ah⁻¹H = aH` in every
group. `haH = aH` holds exactly when `a⁻¹ha ∈ H`, and `a⁻¹H = aH` exactly when `a⁻² ∈ H`. In `S₃` with
`H = {e, (1 2)}` the first fails for `h = (1 2)`, `a = (1 3)` and the second for `a = (1 2 3)`; for
`a = h = (1 2)` both hold. -/
theorem an_extra_factor :
    (∀ (G : Type*) [Group G] (L : Subgroup G) (a h : G), h ∈ L →
      (a * h) • (L : Set G) = a • (L : Set G) ∧ (a * h⁻¹) • (L : Set G) = a • (L : Set G) ∧
      ((h * a) • (L : Set G) = a • (L : Set G) ↔ a⁻¹ * h * a ∈ L) ∧
      (a⁻¹ • (L : Set G) = a • (L : Set G) ↔ (a ^ 2)⁻¹ ∈ L) ∧
      a⁻¹ * (a * h) = h ∧ a⁻¹ * (a * h⁻¹) = h⁻¹ ∧ h⁻¹ ∈ L ∧ a⁻¹ * a⁻¹ = (a ^ 2)⁻¹) ∧
    (s12 ∈ H ∧ (s12 * s13) • (H : Set S3) ≠ s13 • (H : Set S3) ∧ s13⁻¹ * s12 * s13 ∉ H) ∧
    (c123⁻¹ • (H : Set S3) ≠ c123 • (H : Set S3) ∧ (c123 ^ 2)⁻¹ ∉ H) ∧
    ((s12 * s12) • (H : Set S3) = s12 • (H : Set S3) ∧
      s12⁻¹ • (H : Set S3) = s12 • (H : Set S3)) := by
  refine ⟨fun G _ L a h hh => ⟨?_, ?_, ?_, ?_, by group, by group, L.inv_mem hh, by group⟩,
    ⟨by decide, ?_, by decide⟩, ⟨?_, by decide⟩, ?_, ?_⟩
  · rw [eq_comm, left_eq]; simpa using hh
  · rw [eq_comm, left_eq]; simpa using hh
  · rw [eq_comm, left_eq, mul_assoc]
  · rw [eq_comm, left_eq, show a⁻¹ * a⁻¹ = (a ^ 2)⁻¹ by group]
  · rw [Ne, left_eq]; decide
  · rw [Ne, left_eq]; decide
  · rw [left_eq]; decide
  · rw [left_eq]; decide

/-- The pairs `(a, b)` of integers with `a = b`. -/
def Diag : AddSubgroup (ℤ × ℤ) where
  carrier := {p | p.1 = p.2}
  zero_mem' := rfl
  add_mem' := fun {p q} hp hq => by
    change p.1 + q.1 = p.2 + q.2
    rw [show p.1 = p.2 from hp, show q.1 = q.2 from hq]
  neg_mem' := fun {p} hp => congrArg Neg.neg (show p.1 = p.2 from hp)

theorem mem_diag (p : ℤ × ℤ) : p ∈ Diag ↔ p.1 = p.2 := Iff.rfl

theorem diag_eq (a b c d : ℤ) :
    (a, b) +ᵥ (Diag : Set (ℤ × ℤ)) = (c, d) +ᵥ (Diag : Set (ℤ × ℤ)) ↔ a - b = c - d := by
  rw [leftAddCoset_eq_iff, mem_diag]
  change -a + c = -b + d ↔ _
  omega

/-- Drill `grp.cosets.coset-equality/share-difference`. `(a, b) + H = (c, d) + H` exactly when
`a - b = c - d`, and `(a, b) + H` is the set of the pairs with difference `a - b`. Neither `a = c` nor
`a + b = c + d` is sufficient or necessary, with the pairs of the notes, and `a = b` and `c = d`
together are sufficient, since both cosets are then `H`, but not necessary. -/
theorem share_difference :
    (∀ a b c d : ℤ,
      ((a, b) +ᵥ (Diag : Set (ℤ × ℤ)) = (c, d) +ᵥ (Diag : Set (ℤ × ℤ)) ↔ a - b = c - d) ∧
      ((c - a, d - b) ∈ Diag ↔ c - a = d - b) ∧ (c - a = d - b ↔ a - b = c - d) ∧
      ((c, d) ∈ (a, b) +ᵥ (Diag : Set (ℤ × ℤ)) ↔ c - d = a - b)) ∧
    (((0, 0) : ℤ × ℤ) +ᵥ (Diag : Set (ℤ × ℤ)) ≠ ((0, 1) : ℤ × ℤ) +ᵥ (Diag : Set (ℤ × ℤ)) ∧
      ((0, 1) : ℤ × ℤ) ∉ Diag) ∧
    (((1, 0) : ℤ × ℤ) +ᵥ (Diag : Set (ℤ × ℤ)) ≠ ((0, 1) : ℤ × ℤ) +ᵥ (Diag : Set (ℤ × ℤ)) ∧
      (1 : ℤ) + 0 = 0 + 1 ∧ ((0, 1) : ℤ × ℤ) - (1, 0) = (-1, 1) ∧ ((-1, 1) : ℤ × ℤ) ∉ Diag) ∧
    (∀ a b c d : ℤ, a = b ∧ c = d →
      (a, b) +ᵥ (Diag : Set (ℤ × ℤ)) = Diag ∧ (c, d) +ᵥ (Diag : Set (ℤ × ℤ)) = Diag) ∧
    (((1, 0) : ℤ × ℤ) +ᵥ (Diag : Set (ℤ × ℤ)) = ((2, 1) : ℤ × ℤ) +ᵥ (Diag : Set (ℤ × ℤ)) ∧
      (1 : ℤ) ≠ 2 ∧ (1 : ℤ) + 0 ≠ 2 + 1 ∧ ¬ ((1 : ℤ) = 0 ∧ (2 : ℤ) = 1)) := by
  have self : ∀ a b : ℤ, a = b → (a, b) +ᵥ (Diag : Set (ℤ × ℤ)) = Diag := by
    intro a b h
    have := (diag_eq a b 0 0).2 (by omega)
    rw [this]; exact zero_vadd _ _
  refine ⟨fun a b c d => ⟨diag_eq a b c d, Iff.rfl, by omega, ?_⟩, ⟨?_, ?_⟩, ⟨?_, by decide, by decide, ?_⟩,
    fun a b c d h => ⟨self a b h.1, self c d h.2⟩, ?_, by decide, by decide, by decide⟩
  · rw [mem_leftAddCoset_iff, SetLike.mem_coe, mem_diag]
    change -a + c = -b + d ↔ _
    omega
  · rw [Ne, diag_eq]; decide
  · rw [mem_diag]; decide
  · rw [Ne, diag_eq]; decide
  · rw [mem_diag]; decide
  · rw [diag_eq]; decide

end Arche.Drills.Items.Equality
