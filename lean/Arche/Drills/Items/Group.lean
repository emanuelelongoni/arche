import Mathlib

/-!
Drills about the definition of a group.

Certificates for the drills of `library/drills/grp.foundations.group.yaml`.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.Group

/-! ## A group or not? -/

/-- The set `S` is a group under the rule `op`: the rule stays inside `S`, brackets do not matter,
some element of `S` does nothing from either side, and each element of `S` has a partner in `S` that
leads back to it from either side. -/
def IsGroupOn {M : Type*} (op : M → M → M) (S : Set M) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, op a b ∈ S) ∧
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, op (op a b) c = op a (op b c)) ∧
  ∃ e ∈ S, (∀ a ∈ S, op e a = a ∧ op a e = a) ∧ ∀ a ∈ S, ∃ b ∈ S, op a b = e ∧ op b a = e

/-- `IsGroupOn` agrees with Mathlib: it holds exactly when `S` carries a group structure whose
product is the given rule. -/
theorem isGroupOn_iff {M : Type*} (op : M → M → M) (S : Set M) :
    IsGroupOn op S ↔ ∃ g : Group S, ∀ a b : S, ((g.mul a b : S) : M) = op a b := by
  constructor
  · rintro ⟨hc, ha, e, he, h1, hi⟩
    choose! i hiS hi using hi
    let _ : Mul S := ⟨fun a b => ⟨op a b, hc a a.2 b b.2⟩⟩
    let _ : One S := ⟨⟨e, he⟩⟩
    let _ : Inv S := ⟨fun a => ⟨i a, hiS a a.2⟩⟩
    exact ⟨Group.ofLeftAxioms (fun a b c => Subtype.ext (ha a a.2 b b.2 c c.2))
      (fun a => Subtype.ext (h1 a a.2).1) (fun a => Subtype.ext (hi a a.2).2), fun _ _ => rfl⟩
  · rintro ⟨g, h⟩
    have h' : ∀ a b : S, ((a * b : S) : M) = op a b := h
    refine ⟨fun a ha b hb => ?_, fun a ha b hb c hc => ?_, ((1 : S) : M), (1 : S).2,
      fun a ha => ⟨?_, ?_⟩, fun a ha => ⟨((⟨a, ha⟩ : S)⁻¹ : S), Subtype.coe_prop _, ?_, ?_⟩⟩
    · rw [← h' ⟨a, ha⟩ ⟨b, hb⟩]; exact Subtype.coe_prop _
    · have := congrArg Subtype.val (mul_assoc (⟨a, ha⟩ : S) ⟨b, hb⟩ ⟨c, hc⟩)
      simpa only [h'] using this
    · rw [← h' 1 ⟨a, ha⟩, one_mul]
    · rw [← h' ⟨a, ha⟩ 1, mul_one]
    · rw [← h' ⟨a, ha⟩, mul_inv_cancel]
    · rw [← h' _ ⟨a, ha⟩, inv_mul_cancel]

/-- The odd whole numbers are not a group under addition, for the sum of two of them is always even.
The numbers `1` and `-1` are a group under multiplication, and each is its own inverse. The real
numbers are not a group under multiplication, for `0` has no inverse. The positive rational numbers
are one, and the inverse of `a / b` is `b / a`. -/
theorem four_candidates :
    (¬ IsGroupOn (fun a b : ℤ => a + b) {n | Odd n} ∧
      ∀ a b : ℤ, Odd a → Odd b → Even (a + b)) ∧
    (IsGroupOn (fun a b : ℤ => a * b) {1, -1} ∧
      ∀ a ∈ ({1, -1} : Set ℤ), a * a = 1) ∧
    (¬ IsGroupOn (fun a b : ℝ => a * b) Set.univ ∧ ¬ ∃ b : ℝ, 0 * b = 1) ∧
    (IsGroupOn (fun a b : ℚ => a * b) {q | 0 < q} ∧
      ∀ a b : ℚ, 0 < a → 0 < b → 0 < b / a ∧ a / b * (b / a) = 1) := by
  refine ⟨⟨fun h => ?_, fun a b ha hb => ha.add_odd hb⟩, ⟨⟨?_, ?_, 1, by simp, ?_, ?_⟩, ?_⟩,
    ⟨?_, by simp⟩, ⟨⟨fun a ha b hb => show 0 < a * b from mul_pos ha hb,
      fun a _ b _ c _ => mul_assoc a b c, 1,
      show (0 : ℚ) < 1 from one_pos, fun a _ => ⟨one_mul a, mul_one a⟩,
      fun a ha => ⟨a⁻¹, inv_pos.2 (show 0 < a from ha),
        mul_inv_cancel₀ (ne_of_gt ha), inv_mul_cancel₀ (ne_of_gt ha)⟩⟩, fun a b ha hb => ?_⟩⟩
  · exact absurd (h.1 1 odd_one 1 odd_one) (by decide)
  · simp
  · intro a _ b _ c _; exact mul_assoc a b c
  · simp
  · rintro a (rfl | rfl)
    · exact ⟨1, by simp, by simp, by simp⟩
    · exact ⟨-1, by simp, by simp, by simp⟩
  · simp
  · rintro ⟨-, -, e, -, h1, hi⟩
    obtain ⟨b, -, hb, -⟩ := hi 0 trivial
    have h2 : e * 1 = 1 := (h1 1 trivial).1
    have h3 : 0 * b = e := hb
    rw [mul_one] at h2
    rw [zero_mul, h2] at h3
    exact zero_ne_one h3
  · exact ⟨div_pos hb ha, by field_simp⟩

/-- The whole numbers are a group under `a * b = a + b + 1`. Both ways of setting brackets give
`a + b + c + 2`, the number `-1` does nothing, `-2 - a` is the inverse of `a`, and the order does not
matter. -/
theorem shifted_addition :
    let op : ℤ → ℤ → ℤ := fun a b => a + b + 1
    IsGroupOn op Set.univ ∧
    (∀ a b c, op (op a b) c = a + b + c + 2 ∧ op a (op b c) = a + b + c + 2) ∧
    (∀ a, op a (-1) = a) ∧ (∀ a, op a (-2 - a) = -1) ∧ ∀ a b, op a b = op b a := by
  intro op
  have h1 : ∀ a b c, op (op a b) c = a + b + c + 2 ∧ op a (op b c) = a + b + c + 2 :=
    fun a b c => ⟨by simp only [op]; ring, by simp only [op]; ring⟩
  have h2 : ∀ a, op a (-1) = a := fun a => by simp only [op]; ring
  have h3 : ∀ a, op a (-2 - a) = -1 := fun a => by simp only [op]; ring
  have h4 : ∀ a b, op a b = op b a := fun a b => by simp only [op]; ring
  exact ⟨⟨fun _ _ _ _ => trivial, fun a _ b _ c _ => (h1 a b c).1.trans (h1 a b c).2.symm, -1,
    trivial, fun a _ => ⟨(h4 _ _).trans (h2 a), h2 a⟩,
    fun a _ => ⟨-2 - a, trivial, h3 a, (h4 _ _).trans (h3 a)⟩⟩, h1, h2, h3, h4⟩

/-- There are `27` maps of a set of three elements to itself. Under doing one after the other, in
either order of reading, they are not a group. Brackets do not matter and the map that does nothing
is the identity, but a map that sends everything to one element cannot be undone. The maps with an
inverse are the bijective ones, and there are `6`. -/
theorem all_maps :
    Fintype.card (Fin 3 → Fin 3) = 27 ∧
    ¬ IsGroupOn (fun f g : Fin 3 → Fin 3 => g ∘ f) Set.univ ∧
    ¬ IsGroupOn (fun f g : Fin 3 → Fin 3 => f ∘ g) Set.univ ∧
    (∀ f g h : Fin 3 → Fin 3, (f ∘ g) ∘ h = f ∘ (g ∘ h)) ∧
    (∀ f : Fin 3 → Fin 3, f ∘ id = f ∧ id ∘ f = f) ∧
    (∀ c : Fin 3, ¬ ∃ g : Fin 3 → Fin 3, g ∘ (fun _ => c) = id) ∧
    (∀ f : Fin 3 → Fin 3, (∃ g : Fin 3 → Fin 3, f ∘ g = id ∧ g ∘ f = id) ↔ f.Bijective) ∧
    Fintype.card {f : Fin 3 → Fin 3 // f.Bijective} = 6 := by
  have hc : ∀ c : Fin 3, ¬ ∃ g : Fin 3 → Fin 3, g ∘ (fun _ => c) = id := by
    rintro c ⟨g, hg⟩
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Function.comp, id] at h0 h1
    exact absurd (h0.symm.trans h1) (by decide)
  refine ⟨by simp, ?_, ?_, fun _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩, hc, fun f => ?_, by decide⟩
  · rintro ⟨-, -, e, -, h1, hi⟩
    obtain rfl : e = id := (h1 id trivial).1
    obtain ⟨g, -, hg, -⟩ := hi (fun _ => 0) trivial
    exact hc 0 ⟨g, hg⟩
  · rintro ⟨-, -, e, -, h1, hi⟩
    obtain rfl : e = id := (h1 id trivial).2
    obtain ⟨g, -, -, hg⟩ := hi (fun _ => 0) trivial
    exact hc 0 ⟨g, hg⟩
  · rw [Function.bijective_iff_has_inverse]
    exact ⟨fun ⟨g, h1, h2⟩ => ⟨g, congrFun h2, congrFun h1⟩,
      fun ⟨g, h1, h2⟩ => ⟨g, funext h2, funext h1⟩⟩

/-- The things that lie in exactly one of the sets `A` and `B`. -/
def exactlyOne {X : Type*} (A B : Set X) : Set X := {x | (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A)}

/-- The subsets of any set, finite or not, are a group under "in exactly one of the two". The empty
set does nothing and each set is its own inverse. For three sets both ways of setting brackets give
the things that lie in exactly one of them or in all three. -/
theorem one_but_not_both {X : Type*} :
    IsGroupOn (exactlyOne (X := X)) Set.univ ∧
    (∀ A : Set X, exactlyOne ∅ A = A ∧ exactlyOne A ∅ = A) ∧
    (∀ A : Set X, exactlyOne A A = ∅) ∧
    ∀ A B C : Set X,
      let odd : Set X := {x | (x ∈ A ∧ x ∉ B ∧ x ∉ C) ∨ (x ∉ A ∧ x ∈ B ∧ x ∉ C) ∨
        (x ∉ A ∧ x ∉ B ∧ x ∈ C) ∨ (x ∈ A ∧ x ∈ B ∧ x ∈ C)}
      exactlyOne (exactlyOne A B) C = odd ∧ exactlyOne A (exactlyOne B C) = odd := by
  have h1 : ∀ A : Set X, exactlyOne ∅ A = A ∧ exactlyOne A ∅ = A := fun A => by
    constructor <;> ext x <;> simp [exactlyOne]
  have h2 : ∀ A : Set X, exactlyOne A A = ∅ := fun A => by ext x; simp [exactlyOne]
  have h3 : ∀ A B C : Set X,
      let odd : Set X := {x | (x ∈ A ∧ x ∉ B ∧ x ∉ C) ∨ (x ∉ A ∧ x ∈ B ∧ x ∉ C) ∨
        (x ∉ A ∧ x ∉ B ∧ x ∈ C) ∨ (x ∈ A ∧ x ∈ B ∧ x ∈ C)}
      exactlyOne (exactlyOne A B) C = odd ∧ exactlyOne A (exactlyOne B C) = odd := by
    intro A B C odd
    constructor <;> ext x <;> simp only [exactlyOne, odd, Set.mem_ofPred_eq] <;> tauto
  exact ⟨⟨fun _ _ _ _ => trivial, fun A _ B _ C _ => (h3 A B C).1.trans (h3 A B C).2.symm, ∅,
    trivial, fun A _ => h1 A, fun A _ => ⟨A, trivial, h2 A, h2 A⟩⟩, h1, h2, h3⟩

/-! ## Which steps are allowed? -/

/-- In every group `a x b = c` holds exactly for `x = a⁻¹ c b⁻¹`. The other three expressions are not
right in general: in the permutations of three things there are `a`, `b`, `c` and `x` with
`a x b = c` for which all three differ from `x`. -/
theorem between_two :
    (∀ {G : Type*} [Group G] (a b c x : G), a * x * b = c ↔ x = a⁻¹ * c * b⁻¹) ∧
    ∃ a b c x : Equiv.Perm (Fin 3), a * x * b = c ∧
      x ≠ a⁻¹ * b⁻¹ * c ∧ x ≠ c * a⁻¹ * b⁻¹ ∧ x ≠ b⁻¹ * c * a⁻¹ := by
  refine ⟨fun a b c x => ⟨?_, ?_⟩, Equiv.swap 0 1, Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 2, 1, by decide⟩
  · rintro rfl; group
  · rintro rfl; group

/-- Lines 1, 2 and 4 hold for all elements of every group, and line 5 follows from the four before
it. Line 3 holds exactly when `a` and `b` commute, and there are permutations of three things for
which it is false. The claim `(ab)² = a²b²` too holds exactly for elements that commute. -/
theorem square_of_a_product :
    (∀ {G : Type*} [Group G] (a b : G),
      (a * b) ^ 2 = (a * b) * (a * b) ∧
      (a * b) * (a * b) = a * (b * a) * b ∧
      (a * (b * a) * b = a * (a * b) * b ↔ b * a = a * b) ∧
      a * (a * b) * b = (a * a) * (b * b) ∧
      (a * (b * a) * b = a * (a * b) * b → (a * b) ^ 2 = a ^ 2 * b ^ 2) ∧
      ((a * b) ^ 2 = a ^ 2 * b ^ 2 ↔ b * a = a * b)) ∧
    ∃ a b : Equiv.Perm (Fin 3), a * (b * a) * b ≠ a * (a * b) * b ∧
      (a * b) ^ 2 ≠ a ^ 2 * b ^ 2 := by
  refine ⟨fun a b => ?_, Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩
  have h2 : (a * b) * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
  have h3 : a * (b * a) * b = a * (a * b) * b ↔ b * a = a * b := by
    rw [mul_left_inj, mul_right_inj]
  have h4 : a * (a * b) * b = (a * a) * (b * b) := by simp only [mul_assoc]
  have h5 : (a * b) ^ 2 = a ^ 2 * b ^ 2 ↔ a * (b * a) * b = a * (a * b) * b := by
    rw [pow_two, pow_two, pow_two, h2, h4]
  exact ⟨pow_two _, h2, h3, h4, h5.2, h5.trans h3⟩

/-- In every group `xx = x` holds only for the identity. -/
theorem own_square {G : Type*} [Group G] (x : G) (h : x * x = x) : x = 1 :=
  calc x = x⁻¹ * (x * x) := by group
    _ = x⁻¹ * x := by rw [h]
    _ = 1 := inv_mul_cancel x

/-- In every group `ab = e` gives `b = a⁻¹`, and so `ba = e`. -/
theorem one_side_is_enough {G : Type*} [Group G] (a b : G) (h : a * b = 1) :
    b = a⁻¹ ∧ b * a = 1 := by
  have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_right h
  exact ⟨hb, by rw [hb, inv_mul_cancel]⟩

/-! ## What do the laws force? -/

/-- The steps of the explanation about three elements, in every group. -/
theorem cancel_steps {G : Type*} [Group G] (a b : G) : (a * a = a → a = 1) ∧
    (a * a = 1 → a * b = 1 → b = a) ∧ (a * b = a → b = 1) ∧ (a * b = b → a = 1) :=
  ⟨own_square a, fun h h' => mul_left_cancel (h'.trans h.symm),
    fun h => by simpa using h, fun h => by simpa using h⟩

/-- In every group with exactly three elements `1`, `a`, `b` one has `aa = b`, and so neither `1` nor
`a`. The steps of the explanation hold in every group. Such groups exist. -/
theorem three_elements :
    (∀ {G : Type*} [Group G] (a b : G), a ≠ 1 → b ≠ 1 → a ≠ b → (∀ x : G, x = 1 ∨ x = a ∨ x = b) →
      a * a = b ∧ a * a ≠ 1 ∧ a * a ≠ a) ∧
    (∀ {G : Type*} [Group G] (a b : G), (a * a = a → a = 1) ∧
      (a * a = 1 → a * b = 1 → b = a) ∧ (a * b = a → b = 1) ∧ (a * b = b → a = 1)) ∧
    ∃ a b : Multiplicative (ZMod 3), a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b ∧ ∀ x, x = 1 ∨ x = a ∨ x = b := by
  refine ⟨fun a b ha hb hab hx => ?_, cancel_steps, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2,
    by decide⟩
  obtain ⟨s1, s2, s3, s4⟩ := cancel_steps a b
  have n1 : a * a ≠ 1 := fun h => by
    rcases hx (a * b) with h' | h' | h'
    · exact hab (s2 h h').symm
    · exact hb (s3 h')
    · exact ha (s4 h')
  have n2 : a * a ≠ a := fun h => ha (s1 h)
  exact ⟨((hx (a * a)).resolve_left n1).resolve_left n2, n1, n2⟩

/-- A mattress of length `2p`, width `2q` and thickness `2r`, with its middle at the origin. -/
def mattress (p q r : ℝ) : Set (Fin 3 → ℝ) := {v | |v 0| ≤ p ∧ |v 1| ≤ q ∧ |v 2| ≤ r}

/-- Changing signs twice changes nothing. -/
theorem signs_mul_self (a b c : ℤˣ) :
    Matrix.diagonal ![((a : ℤ) : ℝ), ((b : ℤ) : ℝ), ((c : ℤ) : ℝ)] *
      Matrix.diagonal ![((a : ℤ) : ℝ), ((b : ℤ) : ℝ), ((c : ℤ) : ℝ)] = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;> fin_cases i <;> simp

/-- The motion that multiplies the three coordinates by the signs `a`, `b`, `c`. -/
def signs (a b c : ℤˣ) : (Matrix (Fin 3) (Fin 3) ℝ)ˣ where
  val := Matrix.diagonal ![((a : ℤ) : ℝ), ((b : ℤ) : ℝ), ((c : ℤ) : ℝ)]
  inv := Matrix.diagonal ![((a : ℤ) : ℝ), ((b : ℤ) : ℝ), ((c : ℤ) : ℝ)]
  val_inv := by
    exact signs_mul_self a b c
  inv_val := by
    exact signs_mul_self a b c

/-- `A` is a rotation of space that puts the mattress back into the place where it lay. -/
def PutsBack (p q r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A.transpose * A = 1 ∧ A.det = 1 ∧ ∀ v ∈ mattress p q r, A.mulVec v ∈ mattress p q r

/-- If the three measures differ, a rotation that puts the mattress back only changes signs of the
coordinates, and an even number of them. -/
theorem eq_signs {p q r : ℝ} (hr : 0 < r) (hq : r < q) (hp : q < p)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (h : PutsBack p q r A) :
    ∃ a b : ℤˣ, A = (signs a b (a * b)).val := by
  obtain ⟨ho, hd, hb⟩ := h
  have o : ∀ i j, A 0 i * A 0 j + A 1 i * A 1 j + A 2 i * A 2 j = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun ho i) j
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using this
  have o00 := o 0 0
  have o01 := o 0 1
  have o02 := o 0 2
  have o11 := o 1 1
  have o12 := o 1 2
  have o22 := o 2 2
  simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false] at o00 o01 o02 o11 o12 o22
  -- a corner goes to a corner, since it is as far from the middle as the mattress reaches
  have corner : ∀ x y z : ℝ, x ^ 2 = p ^ 2 → y ^ 2 = q ^ 2 → z ^ 2 = r ^ 2 →
      (A 0 0 * x + A 0 1 * y + A 0 2 * z) ^ 2 = p ^ 2 ∧
      (A 1 0 * x + A 1 1 * y + A 1 2 * z) ^ 2 = q ^ 2 := by
    intro x y z hx hy hz
    have hm := hb ![x, y, z] ⟨by simpa using abs_le_of_sq_le_sq hx.le (by linarith),
      by simpa using abs_le_of_sq_le_sq hy.le (by linarith),
      by simpa using abs_le_of_sq_le_sq hz.le hr.le⟩
    obtain ⟨m0, m1, m2⟩ := hm
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at m0 m1 m2
    have s0 := sq_le_sq' (abs_le.1 m0).1 (abs_le.1 m0).2
    have s1 := sq_le_sq' (abs_le.1 m1).1 (abs_le.1 m1).2
    have s2 := sq_le_sq' (abs_le.1 m2).1 (abs_le.1 m2).2
    have hs : (A 0 0 * x + A 0 1 * y + A 0 2 * z) ^ 2 + (A 1 0 * x + A 1 1 * y + A 1 2 * z) ^ 2 +
        (A 2 0 * x + A 2 1 * y + A 2 2 * z) ^ 2 = p ^ 2 + q ^ 2 + r ^ 2 := by
      linear_combination x ^ 2 * o00 + y ^ 2 * o11 + z ^ 2 * o22 + 2 * x * y * o01 +
        2 * x * z * o02 + 2 * y * z * o12 + hx + hy + hz
    constructor <;> linarith
  -- two numbers with the same square `m²` differ by `0` or by `2m` up to sign
  have two : ∀ u w m s : ℝ, 0 < s → s < m → w ^ 2 ≤ 1 → (u + w * s) ^ 2 = m ^ 2 →
      (u - w * s) ^ 2 = m ^ 2 → w = 0 := by
    intro u w m s hs hm hw h1 h2
    have h3 : u * (w * s) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exfalso
      rw [h] at h1
      have : (w * s) ^ 2 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
      nlinarith
    · exact (mul_eq_zero.1 h).resolve_right hs.ne'
  have c1 := corner p q r rfl rfl rfl
  have c2 := corner p q (-r) rfl rfl (by ring)
  have c3 := corner p (-q) r rfl (by ring) rfl
  have a02 : A 0 2 = 0 := two (A 0 0 * p + A 0 1 * q) _ p r hr (hq.trans hp)
    (by nlinarith [sq_nonneg (A 1 2), sq_nonneg (A 2 2)]) c1.1 (by rw [← c2.1]; ring)
  have a12 : A 1 2 = 0 := two (A 1 0 * p + A 1 1 * q) _ q r hr hq
    (by nlinarith [sq_nonneg (A 0 2), sq_nonneg (A 2 2)]) c1.2 (by rw [← c2.2]; ring)
  have a01 : A 0 1 = 0 := two (A 0 0 * p + A 0 2 * r) _ p q (hr.trans hq) hp
    (by nlinarith [sq_nonneg (A 1 1), sq_nonneg (A 2 1)]) (by rw [← c1.1]; ring)
    (by rw [← c3.1]; ring)
  have e2 : A 2 2 * A 2 2 = 1 := by simpa [a02, a12] using o22
  have n2 : A 2 2 ≠ 0 := fun h => by simp [h] at e2
  have a21 : A 2 1 = 0 := by simpa [a02, a12, n2] using o12
  have a20 : A 2 0 = 0 := by simpa [a02, a12, n2] using o02
  have e1 : A 1 1 * A 1 1 = 1 := by simpa [a01, a21] using o11
  have n1 : A 1 1 ≠ 0 := fun h => by simp [h] at e1
  have a10 : A 1 0 = 0 := by simpa [a01, a21, n1] using o01
  have e0 : A 0 0 * A 0 0 = 1 := by simpa [a10, a20] using o00
  have hd' : A 0 0 * A 1 1 * A 2 2 = 1 := by
    rw [Matrix.det_fin_three] at hd
    simpa [a01, a02, a12, a10, a20, a21] using hd
  have key : ∀ a b : ℤˣ, A 0 0 = ((a : ℤ) : ℝ) → A 1 1 = ((b : ℤ) : ℝ) →
      A = (signs a b (a * b)).val := by
    intro a b ha hb
    have hc : A 2 2 = ((a : ℤ) : ℝ) * ((b : ℤ) : ℝ) := by
      rw [← ha, ← hb]
      linear_combination A 0 0 * A 1 1 * hd' - A 2 2 * A 1 1 * A 1 1 * e0 - A 2 2 * e1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [signs, Matrix.diagonal, a01, a02, a12, a10, a20, a21, ha, hb, hc]
  rcases mul_self_eq_one_iff.1 e0 with h0 | h0 <;> rcases mul_self_eq_one_iff.1 e1 with h1 | h1
  · exact ⟨1, 1, key 1 1 (by simp [h0]) (by simp [h1])⟩
  · exact ⟨1, -1, key 1 (-1) (by simp [h0]) (by simp [h1])⟩
  · exact ⟨-1, 1, key (-1) 1 (by simp [h0]) (by simp [h1])⟩
  · exact ⟨-1, -1, key (-1) (-1) (by simp [h0]) (by simp [h1])⟩

/-- An even number of changes of sign is a rotation that puts the mattress back. -/
theorem putsBack_signs (p q r : ℝ) (a b : ℤˣ) : PutsBack p q r (signs a b (a * b)).val := by
  refine ⟨?_, ?_, ?_⟩
  · have : (signs a b (a * b)).val.transpose = (signs a b (a * b)).inv :=
      Matrix.diagonal_transpose _
    rw [this]; exact (signs a b (a * b)).inv_val
  · rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp [signs, Fin.prod_univ_three]
  · intro v hv
    simp only [signs, mattress, Set.mem_ofPred_eq, Matrix.mulVec_diagonal] at hv ⊢
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simpa using hv

/-- The ways to put a mattress back on its bed: the rotations that bring it into the place where it
lay, combined by doing one after the other. -/
def moves (p q r : ℝ) (hr : 0 < r) (hq : r < q) (hp : q < p) :
    Subgroup (Matrix (Fin 3) (Fin 3) ℝ)ˣ where
  carrier := {A | PutsBack p q r A.val}
  one_mem' := ⟨by simp, by simp, fun v hv => by simpa using hv⟩
  mul_mem' := by
    rintro A B ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨?_, by simp [a2, b2], fun v hv => ?_⟩
    · rw [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ A.val, a1,
        Matrix.one_mul, b1]
    · rw [Units.val_mul, ← Matrix.mulVec_mulVec]; exact a3 _ (b3 v hv)
  inv_mem' := by
    intro A hA
    obtain ⟨a, b, h⟩ := eq_signs hr hq hp hA
    obtain rfl : A = signs a b (a * b) := Units.ext h
    exact putsBack_signs p q r a b

/-- A group with four elements need not contain an element whose powers are all four. The ways to put
back a mattress whose length, width and thickness differ are four. Each, done twice, leaves it as it
was, so the powers of a move `x` are only the identity and `x`, and never all four. Among the
remainders modulo `4` under addition there is an element whose multiples are all four. -/
theorem four_elements :
    (∀ (p q r : ℝ) (hr : 0 < r) (hq : r < q) (hp : q < p),
      Nat.card (moves p q r hr hq hp) = 4 ∧
      (∀ x : moves p q r hr hq hp, x * x = 1) ∧
      (∀ x y : moves p q r hr hq hp, (∃ n : ℤ, x ^ n = y) ↔ y = 1 ∨ y = x) ∧
      ¬ ∃ x : moves p q r hr hq hp, ∀ y, ∃ n : ℤ, x ^ n = y) ∧
    Nat.card (ZMod 4) = 4 ∧ (∃ x : ZMod 4, ∀ y : ZMod 4, ∃ n : ℕ, n • x = y) ∧
    ¬ ∀ (G : Type) [Group G], Nat.card G = 4 → ∃ x : G, ∀ y : G, ∃ n : ℤ, x ^ n = y := by
  have main : ∀ (p q r : ℝ) (hr : 0 < r) (hq : r < q) (hp : q < p),
      Nat.card (moves p q r hr hq hp) = 4 ∧
      (∀ x : moves p q r hr hq hp, x * x = 1) ∧
      (∀ x y : moves p q r hr hq hp, (∃ n : ℤ, x ^ n = y) ↔ y = 1 ∨ y = x) ∧
      ¬ ∃ x : moves p q r hr hq hp, ∀ y, ∃ n : ℤ, x ^ n = y := by
    intro p q r hr hq hp
    let f : ℤˣ × ℤˣ → moves p q r hr hq hp :=
      fun s => ⟨signs s.1 s.2 (s.1 * s.2), putsBack_signs p q r s.1 s.2⟩
    have hf : Function.Bijective f := by
      constructor
      · rintro ⟨a, b⟩ ⟨c, d⟩ h
        have h' := congrArg (fun x : moves p q r hr hq hp => x.1.val) h
        have h0 := congrFun (congrFun h' 0) 0
        have h1 := congrFun (congrFun h' 1) 1
        simp only [f, signs, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_inj, Units.val_inj] at h0 h1
        rw [h0, h1]
      · rintro ⟨A, hA⟩
        obtain ⟨a, b, h⟩ := eq_signs hr hq hp hA
        exact ⟨(a, b), Subtype.ext (Units.ext h.symm)⟩
    have h4 : Nat.card (moves p q r hr hq hp) = 4 := by
      rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card]; decide
    have hsq : ∀ x : moves p q r hr hq hp, x * x = 1 := by
      intro x
      obtain ⟨⟨a, b⟩, rfl⟩ := hf.2 x
      exact Subtype.ext (Units.ext (signs a b (a * b)).val_inv)
    have hpow : ∀ x y : moves p q r hr hq hp, (∃ n : ℤ, x ^ n = y) ↔ y = 1 ∨ y = x := by
      intro x y
      constructor
      · rintro ⟨n, rfl⟩
        obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
        · left; rw [zpow_mul, zpow_two, hsq, one_zpow]
        · right; rw [zpow_add_one, zpow_mul, zpow_two, hsq, one_zpow, one_mul]
      · rintro (rfl | rfl)
        · exact ⟨0, zpow_zero _⟩
        · exact ⟨1, zpow_one _⟩
    refine ⟨h4, hsq, hpow, ?_⟩
    rintro ⟨x, hx⟩
    have hu : (Set.univ : Set (moves p q r hr hq hp)) ⊆ {1, x} := fun y _ => (hpow x y).1 (hx y)
    have h5 := Set.ncard_le_ncard hu (Set.toFinite _)
    rw [Set.ncard_univ, h4] at h5
    have h6 := Set.ncard_insert_le (1 : moves p q r hr hq hp) {x}
    rw [Set.ncard_singleton] at h6
    omega
  refine ⟨main, by simp, ⟨1, fun y => ⟨y.val, by simp⟩⟩, fun h => ?_⟩
  obtain ⟨h4, -, -, hn⟩ := main 3 2 1 (by norm_num) (by norm_num) (by norm_num)
  exact hn (h _ h4)

/-- If `xx = e` for every element of a group, every element is its own inverse, and any two elements
commute, by the steps of the explanation. -/
theorem twice_is_nothing {G : Type*} [Group G] (h : ∀ x : G, x * x = 1) :
    (∀ x : G, x⁻¹ = x) ∧ ∀ a b : G,
      a * b = (a * b)⁻¹ ∧ (a * b)⁻¹ = b⁻¹ * a⁻¹ ∧ b⁻¹ * a⁻¹ = b * a ∧ a * b = b * a := by
  have hi : ∀ x : G, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_left (h x)
  exact ⟨hi, fun a b => ⟨(hi _).symm, mul_inv_rev a b, by rw [hi, hi],
    by rw [← hi (a * b), mul_inv_rev, hi, hi]⟩⟩

end Arche.Drills.Items.Group
