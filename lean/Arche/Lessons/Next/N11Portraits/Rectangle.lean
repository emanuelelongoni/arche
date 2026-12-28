import Arche.Lessons.Next.N11Portraits.Relabelling
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# A rectangle and a box with the same group
-/

namespace Arche.Lessons.Next.N11Portraits.Rectangle

open Equiv MulAction Relabelling Matrix

/-! ### The group on the four corners -/

/-- The four corners `(± a, ± b)`, named by the two signs (`true` is minus). -/
abbrev Corner := Bool × Bool

/-- The motion that changes the signs marked by `s`. -/
def reflect (s : Corner) : Perm Corner where
  toFun x := (xor s.1 x.1, xor s.2 x.2)
  invFun x := (xor s.1 x.1, xor s.2 x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- The group `V` of the rectangle on its corners. -/
def V : Subgroup (Perm Corner) where
  carrier := Set.range reflect
  one_mem' := ⟨(false, false), by decide⟩
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨(xor s.1 t.1, xor s.2 t.2), by revert s t; decide⟩
  inv_mem' := by
    rintro _ ⟨s, rfl⟩
    exact ⟨s, by revert s; decide⟩

/-- The motion as an element of `V`. -/
def el (s : Corner) : V := ⟨reflect s, s, rfl⟩

lemma el_bij : Function.Bijective el := by
  constructor
  · intro s t h
    have h' : reflect s = reflect t := congrArg Subtype.val h
    revert s t; decide
  · rintro ⟨_, s, rfl⟩
    exact ⟨s, rfl⟩

lemma el_mul (s t : Corner) : el s * el t = el (xor s.1 t.1, xor s.2 t.2) :=
  Subtype.ext (by change reflect s * reflect t = reflect _; revert s t; decide)

lemma el_one : el (false, false) = 1 := Subtype.ext (by change reflect _ = 1; decide)

/-- `V` has four elements. -/
theorem card_V : Nat.card V = 4 := by
  rw [← Nat.card_congr (Equiv.ofBijective el el_bij), Nat.card_eq_fintype_card]; decide

/-- Each element is its own inverse. -/
theorem sq (g : V) : g * g = 1 := by
  obtain ⟨s, rfl⟩ := el_bij.2 g
  rw [el_mul, ← el_one]; simp

/-- The product of two of the three elements different from `e` is the third. -/
theorem third (g k m : V) (hg : g ≠ 1) (hk : k ≠ 1) (hm : m ≠ 1) (h1 : g ≠ k) (h2 : m ≠ g)
    (h3 : m ≠ k) : g * k = m := by
  obtain ⟨s, rfl⟩ := el_bij.2 g
  obtain ⟨t, rfl⟩ := el_bij.2 k
  obtain ⟨u, rfl⟩ := el_bij.2 m
  rw [el_mul]
  rw [← el_one] at hg hk hm
  simp only [ne_eq, el_bij.1.eq_iff] at *
  revert s t u; decide

/-- Every permutation of the three elements different from `e` is an automorphism. -/
theorem extends_ (p : Perm {g : V // g ≠ 1}) : ∃! α : MulAut V, ∀ g : {g : V // g ≠ 1}, α (g : V) = p g := by
  classical
  let q : Perm V := Perm.ofSubtype p
  have q1 : q 1 = 1 := Perm.ofSubtype_apply_of_not_mem p (by simp)
  have qp : ∀ g : {g : V // g ≠ 1}, q g = p g := fun g => Perm.ofSubtype_apply_coe p g
  have q0 : ∀ g, g ≠ 1 → q g ≠ 1 := fun g hg h => hg (q.injective (h.trans q1.symm))
  have mul : ∀ g k, q (g * k) = q g * q k := by
    intro g k
    by_cases hg : g = 1
    · rw [hg, q1, one_mul, one_mul]
    by_cases hk : k = 1
    · rw [hk, q1, mul_one, mul_one]
    by_cases h : g = k
    · rw [h, sq, sq, q1]
    -- `gk` is the third element, and its image is the third element again
    have h0 : g * k ≠ 1 := fun e => h (mul_right_cancel (e.trans (sq k).symm))
    have hg' : g * k ≠ g := fun e => hk (mul_eq_left.1 e)
    have hk' : g * k ≠ k := fun e => hg (mul_eq_right.1 e)
    exact (third _ _ _ (q0 g hg) (q0 k hk) (q0 _ h0) (q.injective.ne h) (q.injective.ne hg')
      (q.injective.ne hk')).symm
  refine ⟨MulEquiv.mk' q mul, qp, ?_⟩
  intro β hβ
  ext1 g
  change β g = q g
  by_cases hg : g = 1
  · rw [hg, map_one, q1]
  · exact (hβ ⟨g, hg⟩).trans (qp ⟨g, hg⟩).symm

/-- There are six automorphisms. -/
theorem card_aut : Nat.card (MulAut V) = 6 := by
  classical
  let r : MulAut V → Perm {g : V // g ≠ 1} := fun α =>
    Perm.subtypePerm α.toEquiv fun g => map_ne_one_iff α α.injective
  have hr : Function.Bijective r := by
    constructor
    · intro α β h
      refine (extends_ (r α)).unique (fun _ => rfl) fun g => ?_
      rw [h]; rfl
    · intro p
      obtain ⟨α, hα, -⟩ := extends_ p
      exact ⟨α, Equiv.ext fun g => Subtype.ext (hα g)⟩
  have h3 : Nat.card {g : V // g ≠ 1} = 3 := by
    have e : {s : Corner // s ≠ (false, false)} ≃ {g : V // g ≠ 1} :=
      (Equiv.ofBijective el el_bij).subtypeEquiv fun s => by
        rw [Equiv.ofBijective_apply, ← el_one, el_bij.1.ne_iff]
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  have : Finite V := Nat.finite_of_card_ne_zero (by rw [card_V]; decide)
  rw [Nat.card_congr (Equiv.ofBijective r hr), Nat.card_perm, h3]; rfl

/-! ### On the corners -/

instance : IsPretransitive V Corner :=
  ⟨fun x y => ⟨el (xor x.1 y.1, xor x.2 y.2), by
    change reflect _ x = y
    revert x y; decide⟩⟩

/-- All stabilisers are trivial. -/
theorem stab_trivial (x : Corner) : stabilizer V x = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  obtain ⟨s, rfl⟩ := el_bij.2 g
  have h : reflect s x = x := hg
  rw [Subgroup.mem_bot, ← el_one, el_bij.1.eq_iff]
  revert s x; decide

/-- Every automorphism is visible on the corners. -/
theorem all_visible (α : MulAut V) : Visible α :=
  (visible_iff_stabilisers α).2 fun x => ⟨x, image_of_trivial stab_trivial α x x⟩

/-- For each `α` and each corner `y` one relabelling gives `α` and carries the first corner to
`y`. -/
theorem one_for_each_image (α : MulAut V) (x y : Corner) : ∃! π, Gives π α ∧ π x = y :=
  step2 (image_of_trivial stab_trivial α x y)

/-- So each automorphism comes from four relabellings. -/
theorem four_each (α : MulAut V) : Nat.card {π // Gives π α} = 4 := by
  have b := (visibleAutomorphisms α).2 (false, false)
  have u : {y | stabilizer V y = image α (false, false)} = Set.univ :=
    Set.eq_univ_of_forall fun y => (image_of_trivial stab_trivial α _ y).symm
  rw [u] at b
  refine (Nat.card_congr ((Equiv.ofBijective _ b.bijective).trans (Equiv.Set.univ _))).trans ?_
  rw [Nat.card_eq_fintype_card]
  decide

/-- Altogether there are `6 · 4 = 24` relabellings. -/
theorem card_relabellings : Nat.card {π // IsRelabelling V π} = 24 := by
  classical
  have : Finite (MulAut V) := Nat.finite_of_card_ne_zero (by rw [card_aut]; decide)
  let e : {π // IsRelabelling V π} ≃ Σ α : MulAut V, {π // Gives π α} :=
    { toFun := fun π => ⟨autOf π.1 π.2, π.1, π.2, rfl⟩
      invFun := fun p => ⟨p.2.1, p.2.2.choose⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨_, π, h, rfl⟩
        rfl }
  have := Fintype.ofFinite (MulAut V)
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [four_each, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, card_aut]

/-- These are all permutations of the four corners. -/
theorem all_relabellings (π : Perm Corner) : IsRelabelling V π := by
  have h : Function.Bijective (Subtype.val : {π // IsRelabelling V π} → Perm Corner) := by
    apply Subtype.val_injective.bijective_of_nat_card_le
    rw [card_relabellings, Nat.card_eq_fintype_card]; decide
  obtain ⟨τ, rfl⟩ := h.2 π
  exact τ.2

/-- Some relabelling carries a side of the rectangle to a diagonal. -/
theorem side_to_diagonal : ∃ π, IsRelabelling V π ∧
    π (false, false) = (false, false) ∧ π (true, false) = (true, true) :=
  ⟨swap (true, false) (true, true), all_relabellings _, by decide, by decide⟩

/-! ### The motions of the rectangle and of the box -/

/-- The first row: if an orthogonal map keeps `|xᵢ| ≤ aᵢ` for a corner, then the entries of the
row for a shortest edge vanish away from the diagonal. -/
lemma row_two {a b p q : ℝ} (ha : 0 < a) (hab : a < b) (h : p ^ 2 + q ^ 2 = 1)
    (hr : |p| * a + |q| * b ≤ a) : q = 0 := by
  have hp := abs_nonneg p
  have hq := abs_nonneg q
  have h' : |p| ^ 2 + |q| ^ 2 = 1 := by rw [sq_abs, sq_abs]; exact h
  have h1 : 1 ≤ |p| + |q| := by nlinarith [mul_nonneg hp hq]
  have h2 : |q| * (b - a) ≤ 0 := by nlinarith
  have h3 : |q| ≤ 0 := by
    by_contra hc
    nlinarith [mul_pos (not_le.1 hc) (sub_pos.2 hab)]
  exact abs_eq_zero.1 (le_antisymm h3 hq)

lemma row_three {a b c p q r : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (h : p ^ 2 + q ^ 2 + r ^ 2 = 1) (hr : |p| * a + |q| * b + |r| * c ≤ a) : q = 0 ∧ r = 0 := by
  have hp := abs_nonneg p
  have hq := abs_nonneg q
  have hr' := abs_nonneg r
  have h' : |p| ^ 2 + |q| ^ 2 + |r| ^ 2 = 1 := by rw [sq_abs, sq_abs, sq_abs]; exact h
  have h1 : 1 ≤ |p| + |q| + |r| := by
    nlinarith [mul_nonneg hp hq, mul_nonneg hp hr', mul_nonneg hq hr']
  have h2 : |q| * (b - a) + |r| * (c - a) ≤ 0 := by nlinarith
  have hqa := mul_nonneg hq (sub_pos.2 hab).le
  have hra := mul_nonneg hr' (sub_pos.2 (hab.trans hbc)).le
  constructor
  · by_contra hc
    have := mul_pos (abs_pos.2 hc) (sub_pos.2 hab)
    linarith
  · by_contra hc
    have := mul_pos (abs_pos.2 hc) (sub_pos.2 (hab.trans hbc))
    linarith

/-- `M` carries the box with half edges `a i` into itself. -/
def Keeps {n : ℕ} (a : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, |x i| ≤ a i) → ∀ i, |(M *ᵥ x) i| ≤ a i

/-- The size of a row, tried on the corner with the signs of the row. -/
lemma Keeps.row {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {M : Matrix (Fin n) (Fin n) ℝ}
    (h : Keeps a M) (i : Fin n) : ∑ j, |M i j| * a j ≤ a i := by
  have := h (fun j => if 0 ≤ M i j then a j else - a j) (fun j => by
    split_ifs
    · rw [abs_of_pos (ha j)]
    · rw [abs_neg, abs_of_pos (ha j)]) i
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans this)
  refine Finset.sum_congr rfl fun j _ => ?_
  change |M i j| * a j = M i j * (if 0 ≤ M i j then a j else - a j)
  split_ifs with hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_neg (not_le.1 hs)]; ring

lemma sign_of_sq {p : ℝ} (h : p ^ 2 = 1) : p = 1 ∨ p = -1 := sq_eq_sq_iff_eq_or_eq_neg.1 (by simpa using h)

/-- The symmetries of a rectangle with sides `2a < 2b`: the identity, two reflections and the
half turn. -/
theorem rectangle_motions {a b : ℝ} (ha : 0 < a) (hab : a < b) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (M * Mᵀ = 1 ∧ Keeps ![a, b] M) ↔
      M = !![1, 0; 0, 1] ∨ M = !![1, 0; 0, -1] ∨ M = !![-1, 0; 0, 1] ∨ M = !![-1, 0; 0, -1] := by
  constructor
  · rintro ⟨ho, hk⟩
    have r0 := hk.row (by intro i; fin_cases i <;> simp <;> linarith) 0
    have e : ∀ i j, (M * Mᵀ) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun i j => by rw [ho]
    have e00 := e 0 0
    have e01 := e 0 1
    have e11 := e 1 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e11 r0
    have h01 : M 0 1 = 0 := row_two ha hab (by linarith) r0
    rw [h01] at e00 e01
    have s0 := sign_of_sq (p := M 0 0) (by linarith)
    have h10 : M 1 0 = 0 := by rcases s0 with h | h <;> rw [h] at e01 <;> linarith
    rw [h10] at e11
    have s1 := sign_of_sq (p := M 1 1) (by linarith)
    rw [Matrix.eta_fin_two M, h01, h10]
    rcases s0 with h | h <;> rcases s1 with k | k <;> rw [h, k] <;> simp
  · have hb := ha.trans hab
    rintro (rfl | rfl | rfl | rfl) <;> refine ⟨?_, fun x hx i => ?_⟩
    all_goals first
      | (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      | (have h0 := hx 0; have h1 := hx 1
         fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using ‹_›)

/-- The sign that belongs to `s`. -/
def sg (s : Bool) : ℝ := if s then -1 else 1

/-- The corner of the rectangle with the name `x`. -/
def place (a b : ℝ) (x : Corner) : Fin 2 → ℝ := ![sg x.1 * a, sg x.2 * b]

/-- The motion `diag(± 1, ± 1)` moves the corners as `reflect` moves their names. -/
theorem motion_on_corners (a b : ℝ) (s x : Corner) :
    !![sg s.1, 0; 0, sg s.2] *ᵥ place a b x = place a b (reflect s x) := by
  rcases s with ⟨_ | _, _ | _⟩ <;> rcases x with ⟨_ | _, _ | _⟩ <;> ext i <;> fin_cases i <;>
    simp [place, reflect, sg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The half turn is a motion of another kind: it keeps the orientation, the reflections reverse
it. -/
theorem half_turn_differs : det !![(1 : ℝ), 0; 0, -1] = -1 ∧ det !![(-1 : ℝ), 0; 0, 1] = -1 ∧
    det !![(-1 : ℝ), 0; 0, -1] = 1 := by
  simp [Matrix.det_fin_two]

/-- The turns of space `diag(± 1, ± 1, ± 1)` with determinant one: the identity and the half turns
about the axes. The signs `s` are those of the first two axes. -/
def turn (s : Corner) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![sg s.1, 0, 0; 0, sg s.2, 0; 0, 0, sg (xor s.1 s.2)]

lemma turn_eq (s : Corner) : turn s = Matrix.diagonal ![sg s.1, sg s.2, sg (xor s.1 s.2)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [turn]

/-- The turns of a box with edges `2a < 2b < 2c` are these four. -/
theorem box_turns {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (M * Mᵀ = 1 ∧ M.det = 1 ∧ Keeps ![a, b, c] M) ↔ ∃ s, M = turn s := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  constructor
  · rintro ⟨ho, hd, hk⟩
    have pos : ∀ i, 0 < ![a, b, c] i := by intro i; fin_cases i <;> simp <;> assumption
    have r0 := hk.row pos 0
    have r1 := hk.row pos 1
    have e : ∀ i j, (M * Mᵀ) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by rw [ho]
    have e00 := e 0 0
    have e01 := e 0 1
    have e02 := e 0 2
    have e11 := e 1 1
    have e12 := e 1 2
    have e22 := e 2 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at e00 e01 e02 e11 e12 e22 r0 r1
    obtain ⟨h01, h02⟩ := row_three ha hab hbc (by linarith) r0
    rw [h01, h02] at e00 e01 e02
    have s0 := sign_of_sq (p := M 0 0) (by linarith)
    have h10 : M 1 0 = 0 := by rcases s0 with h | h <;> rw [h] at e01 <;> linarith
    have h20 : M 2 0 = 0 := by rcases s0 with h | h <;> rw [h] at e02 <;> linarith
    rw [h10] at e11 e12 r1
    have h12 : M 1 2 = 0 := row_two (p := M 1 1) hb hbc (by linarith) (by simpa using r1)
    rw [h12] at e11 e12
    have s1 := sign_of_sq (p := M 1 1) (by linarith)
    have h21 : M 2 1 = 0 := by rcases s1 with h | h <;> rw [h] at e12 <;> linarith
    rw [Matrix.det_fin_three, h01, h02, h10, h12, h20, h21] at hd
    have eta : M = !![M 0 0, 0, 0; 0, M 1 1, 0; 0, 0, M 2 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [*]
    rcases s0 with h | h <;> rcases s1 with k | k <;> rw [h, k] at hd eta
    · exact ⟨(false, false), by rw [eta, show M 2 2 = 1 by linarith]; simp [turn, sg]⟩
    · exact ⟨(false, true), by rw [eta, show M 2 2 = -1 by linarith]; simp [turn, sg]⟩
    · exact ⟨(true, false), by rw [eta, show M 2 2 = -1 by linarith]; simp [turn, sg]⟩
    · exact ⟨(true, true), by rw [eta, show M 2 2 = 1 by linarith]; simp [turn, sg]⟩
  · rintro ⟨s, rfl⟩
    refine ⟨?_, ?_, fun x hx i => ?_⟩
    · rcases s with ⟨_ | _, _ | _⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [turn, sg, Matrix.mul_apply, Fin.sum_univ_three]
    · rcases s with ⟨_ | _, _ | _⟩ <;> simp [turn, sg, Matrix.det_fin_three]
    · have := hx i
      rw [turn_eq, Matrix.mulVec_diagonal, abs_mul]
      have h1 : |![sg s.1, sg s.2, sg (xor s.1 s.2)] i| = 1 := by
        rcases s with ⟨_ | _, _ | _⟩ <;> fin_cases i <;> simp [sg]
      rwa [h1, one_mul]

/-- This is the same group: the turns multiply as the motions of the rectangle, and different names
give different turns. -/
theorem same_group : Function.Injective turn ∧
    ∀ s t u, turn s * turn t = turn u ↔ el s * el t = el u := by
  have inj : Function.Injective turn := by
    intro s t h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    rcases s with ⟨_ | _, _ | _⟩ <;> rcases t with ⟨_ | _, _ | _⟩ <;>
      simp [turn, sg] at h0 h1 ⊢ <;> linarith
  have mul : ∀ s t, turn s * turn t = turn (xor s.1 t.1, xor s.2 t.2) := by
    intro s t
    rw [turn_eq, turn_eq, Matrix.diagonal_mul_diagonal, turn_eq]
    congr 1
    rcases s with ⟨_ | _, _ | _⟩ <;> rcases t with ⟨_ | _, _ | _⟩ <;> ext i <;> fin_cases i <;>
      simp [sg]
  exact ⟨inj, fun s t u => by rw [mul, el_mul, inj.eq_iff, el_bij.1.eq_iff]⟩

/-- The third of a turn about the diagonal through `(1, 1, 1)`. -/
def P : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- It is a turn of order three about that diagonal, it carries a cube to itself, and conjugation
by it carries the half turns about the axes to one another in a circle. -/
theorem cube_turn (a : ℝ) :
    (P * Pᵀ = 1 ∧ P.det = 1 ∧ P ^ 3 = 1 ∧ P ≠ 1 ∧ P *ᵥ ![1, 1, 1] = ![1, 1, 1] ∧
      Keeps ![a, a, a] P) ∧
    P * turn (false, true) * Pᵀ = turn (true, false) ∧
    P * turn (true, false) * Pᵀ = turn (true, true) ∧
    P * turn (true, true) * Pᵀ = turn (false, true) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [P, Matrix.det_fin_three]
  · rw [pow_three]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [P] at this
  · ext i; fin_cases i <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro x hx i
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    fin_cases i <;> simpa [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using ‹_›
  all_goals
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, turn, sg, Matrix.mul_apply, Fin.sum_univ_three]

/-- On names, conjugation by `P` is `(p, q) ↦ (p + q, p)`. -/
def c : Perm Corner :=
  ⟨fun s => (xor s.1 s.2, s.1), fun s => (s.2, xor s.1 s.2), by decide, by decide⟩

lemma c_pow_inj : ∀ k l : Fin 3,
    (c ^ (k : ℕ)) (true, false) = (c ^ (l : ℕ)) (true, false) → k = l := by decide

/-- So the turns `1, P, P²` about one diagonal produce three different automorphisms of `V`. -/
theorem three_automorphisms : ∃ γ : Fin 3 → MulAut V, Function.Injective γ ∧
    ∀ (k : Fin 3) (s t : Corner), γ k (el s) = el t ↔
      P ^ (k : ℕ) * turn s * (P ^ (k : ℕ))ᵀ = turn t := by
  have hc : ∀ s, P * turn s * Pᵀ = turn (c s) := by
    intro s
    rcases s with ⟨_ | _, _ | _⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [c, P, turn, sg, Matrix.mul_apply, Fin.sum_univ_three]
  have hk : ∀ (k : ℕ) (s), P ^ k * turn s * (P ^ k)ᵀ = turn ((c ^ k) s) := by
    intro k
    induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      rw [pow_succ', pow_succ' c, Perm.mul_apply, ← hc, ← ih, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
  let E : Corner ≃ V := Equiv.ofBijective el el_bij
  have cm : ∀ (k : Fin 3) (s t : Corner), (c ^ (k : ℕ)) (xor s.1 t.1, xor s.2 t.2) =
      (xor ((c ^ (k : ℕ)) s).1 ((c ^ (k : ℕ)) t).1, xor ((c ^ (k : ℕ)) s).2 ((c ^ (k : ℕ)) t).2) := by
    decide
  let γ : Fin 3 → MulAut V := fun k => MulEquiv.mk' ((E.symm.trans (c ^ (k : ℕ))).trans E) (by
    intro g h
    obtain ⟨s, rfl⟩ := E.surjective g
    obtain ⟨t, rfl⟩ := E.surjective h
    have : E s * E t = E (xor s.1 t.1, xor s.2 t.2) := el_mul s t
    rw [this]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [cm]
    exact (el_mul _ _).symm)
  have hγ : ∀ k s, γ k (el s) = el ((c ^ (k : ℕ)) s) := by
    intro k s
    change E ((c ^ (k : ℕ)) (E.symm (E s))) = _
    rw [Equiv.symm_apply_apply]; rfl
  refine ⟨γ, ?_, fun k s t => ?_⟩
  · intro k l h
    exact c_pow_inj k l (el_bij.1 (by rw [← hγ, ← hγ, h]))
  · rw [hγ, hk, el_bij.1.eq_iff, same_group.1.eq_iff]

/-- **`grp.portrait.eg-rectangle-and-box`**, the group and the corners. -/
theorem group_and_corners :
    (Nat.card V = 4 ∧ (∀ g : V, g * g = 1) ∧
      ∀ g k m : V, g ≠ 1 → k ≠ 1 → m ≠ 1 → g ≠ k → m ≠ g → m ≠ k → g * k = m) ∧
    ((∀ p : Perm {g : V // g ≠ 1}, ∃! α : MulAut V, ∀ g : {g : V // g ≠ 1}, α (g : V) = p g) ∧
      Nat.card (MulAut V) = 6) ∧
    (IsPretransitive V Corner ∧ (∀ x : Corner, stabilizer V x = ⊥) ∧
      (∀ α : MulAut V, Visible α) ∧
      (∀ (α : MulAut V) (x y : Corner), ∃! π, Gives π α ∧ π x = y) ∧
      (∀ α : MulAut V, Nat.card {π // Gives π α} = 4) ∧
      Nat.card {π // IsRelabelling V π} = 24 ∧ (∀ π, IsRelabelling V π) ∧
      ∃ π, IsRelabelling V π ∧ π (false, false) = (false, false) ∧
        π (true, false) = (true, true)) :=
  ⟨⟨card_V, sq, third⟩, ⟨extends_, card_aut⟩, inferInstance, stab_trivial, all_visible,
    one_for_each_image, four_each, card_relabellings, all_relabellings, side_to_diagonal⟩

/-- **`grp.portrait.eg-rectangle-and-box`**, all four parts. -/
theorem rectangleAndBox {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    -- the rectangle
    ((∀ M : Matrix (Fin 2) (Fin 2) ℝ, (M * Mᵀ = 1 ∧ Keeps ![a, b] M) ↔
        M = !![1, 0; 0, 1] ∨ M = !![1, 0; 0, -1] ∨ M = !![-1, 0; 0, 1] ∨ M = !![-1, 0; 0, -1]) ∧
      (det !![(1 : ℝ), 0; 0, -1] = -1 ∧ det !![(-1 : ℝ), 0; 0, 1] = -1 ∧
        det !![(-1 : ℝ), 0; 0, -1] = 1) ∧
      ∀ s x : Corner, !![sg s.1, 0; 0, sg s.2] *ᵥ place a b x = place a b (reflect s x)) ∧
    -- the group
    ((∀ p : Perm {g : V // g ≠ 1}, ∃! α : MulAut V, ∀ g : {g : V // g ≠ 1}, α (g : V) = p g) ∧
      Nat.card (MulAut V) = 6) ∧
    -- on the corners
    ((∀ α : MulAut V, Visible α ∧ Nat.card {π // Gives π α} = 4) ∧
      Nat.card {π // IsRelabelling V π} = 24 ∧ ∀ π, IsRelabelling V π) ∧
    -- the box
    ((∀ M : Matrix (Fin 3) (Fin 3) ℝ,
        (M * Mᵀ = 1 ∧ M.det = 1 ∧ Keeps ![a, b, c] M) ↔ ∃ s, M = turn s) ∧
      (∀ s t u, turn s * turn t = turn u ↔ el s * el t = el u) ∧
      (P * Pᵀ = 1 ∧ P.det = 1 ∧ P ^ 3 = 1 ∧ P ≠ 1 ∧ P *ᵥ ![1, 1, 1] = ![1, 1, 1] ∧
        Keeps ![a, a, a] P) ∧
      ∃ γ : Fin 3 → MulAut V, Function.Injective γ ∧ ∀ (k : Fin 3) (s t : Corner),
        γ k (el s) = el t ↔ P ^ (k : ℕ) * turn s * (P ^ (k : ℕ))ᵀ = turn t) :=
  ⟨⟨rectangle_motions ha hab, half_turn_differs, motion_on_corners a b⟩, ⟨extends_, card_aut⟩,
    ⟨fun α => ⟨all_visible α, four_each α⟩, card_relabellings, all_relabellings⟩,
    box_turns ha hab hbc, same_group.2, (cube_turn a).1, three_automorphisms⟩

end Arche.Lessons.Next.N11Portraits.Rectangle
