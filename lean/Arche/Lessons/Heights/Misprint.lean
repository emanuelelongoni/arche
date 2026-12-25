import Arche.Lessons.Heights.Loops

/-!
# Which sign is wrong?

The example `comb.heights.eg-misprint`. The villages `A, B, C, D` are `0, 1, 2, 3` and the hut `M`
is `4`. The eight signs are numbered as in the text: `0, 1, 2, 3` for `A → B`, `B → C`, `C → D`,
`D → A`, and `4, 5, 6, 7` for `A → M`, `B → M`, `C → M`, `D → M`.
-/

namespace Arche.Lessons.Heights.Misprint

open Arche.Lessons.Heights.Basic SimpleGraph

/-- The beginning and the end of the way with the given number. -/
def ends : Fin 8 → Fin 5 × Fin 5 :=
  ![(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 4), (2, 4), (3, 4)]

/-- The graph: the round road and the four paths to the hut. -/
def hut : SimpleGraph (Fin 5) where
  Adj x y := ∃ i, ends i = (x, y) ∨ ends i = (y, x)
  symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  loopless := ⟨by decide⟩

instance : DecidableRel hut.Adj := fun x y =>
  inferInstanceAs (Decidable (∃ i, ends i = (x, y) ∨ ends i = (y, x)))

/-- It has `5` vertices and `8` edges, so `8 - 5 + 1 = 4` tests are enough. -/
theorem size : Fintype.card (Fin 5) = 5 ∧ hut.edgeFinset.card = 8 ∧ 8 - 5 + 1 = 4 := by decide

section General

variable {A : Type*} [AddCommGroup A]

/-- The differences given by eight signs. -/
def signs (w : Fin 8 → A) (x y : Fin 5) : A :=
  match x, y with
  | 0, 1 => w 0 | 1, 0 => -w 0
  | 1, 2 => w 1 | 2, 1 => -w 1
  | 2, 3 => w 2 | 3, 2 => -w 2
  | 3, 0 => w 3 | 0, 3 => -w 3
  | 0, 4 => w 4 | 4, 0 => -w 4
  | 1, 4 => w 5 | 4, 1 => -w 5
  | 2, 4 => w 6 | 4, 2 => -w 6
  | 3, 4 => w 7 | 4, 3 => -w 7
  | _, _ => 0

/-- The sign on the way `i` says `w i`. -/
theorem signs_ends (w : Fin 8 → A) (i : Fin 8) : signs w (ends i).1 (ends i).2 = w i := by
  fin_cases i <;> rfl

theorem signs_isDiff (w : Fin 8 → A) : IsDiff hut (signs w) := by
  rintro x y ⟨i, h | h⟩
  all_goals
    fin_cases i <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    all_goals first | rfl | exact (neg_neg _).symm

/-- All differences on the graph are given by eight signs. -/
theorem eq_signs {d : Fin 5 → Fin 5 → A} (hd : IsDiff hut d) (x y : Fin 5) (e : hut.Adj x y) :
    d x y = signs (fun i => d (ends i).1 (ends i).2) x y := by
  have e' := e
  obtain ⟨i, h | h⟩ := e
  all_goals
    fin_cases i <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    all_goals first | rfl | exact hd _ _ e'.symm

/-- The triangle through the way `i` of the round road and the hut: from a village to the next one,
to the hut, and back. -/
def triangle : (i : Fin 4) → hut.Walk ⟨i, by omega⟩ ⟨i, by omega⟩
  | 0 => .cons (v := 1) (by decide) (.cons (v := 4) (by decide) (.cons (by decide) .nil))
  | 1 => .cons (v := 2) (by decide) (.cons (v := 4) (by decide) (.cons (by decide) .nil))
  | 2 => .cons (v := 3) (by decide) (.cons (v := 4) (by decide) (.cons (by decide) .nil))
  | 3 => .cons (v := 0) (by decide) (.cons (v := 4) (by decide) (.cons (by decide) .nil))

/-- The results of the four tests. -/
def tests (w : Fin 8 → A) (i : Fin 4) : A := sum (signs w) (triangle i)

theorem tests_eq (w : Fin 8 → A) :
    tests w = ![w 0 + w 5 - w 4, w 1 + w 6 - w 5, w 2 + w 7 - w 6, w 3 + w 4 - w 7] := by
  funext i
  fin_cases i
  · change w 0 + (w 5 + (-w 4 + 0)) = w 0 + w 5 - w 4; abel
  · change w 1 + (w 6 + (-w 5 + 0)) = w 1 + w 6 - w 5; abel
  · change w 2 + (w 7 + (-w 6 + 0)) = w 2 + w 7 - w 6; abel
  · change w 3 + (w 4 + (-w 7 + 0)) = w 3 + w 4 - w 7; abel

/-- The four tests are enough: heights are then the signs of the paths, read from the hut. -/
theorem enough (w : Fin 8 → A) : FromHeights hut (signs w) ↔ ∀ i, tests w i = 0 := by
  constructor
  · intro H i
    exact Loops.closed H (triangle i)
  · intro H
    rw [tests_eq] at H
    have h0 : w 0 + w 5 - w 4 = 0 := H 0
    have h1 : w 1 + w 6 - w 5 = 0 := H 1
    have h2 : w 2 + w 7 - w 6 = 0 := H 2
    have h3 : w 3 + w 4 - w 7 = 0 := H 3
    have key : ∀ i, w i = (![-w 4, -w 5, -w 6, -w 7, 0] : Fin 5 → A) (ends i).2 -
        (![-w 4, -w 5, -w 6, -w 7, 0] : Fin 5 → A) (ends i).1 := by
      intro i
      fin_cases i
      · change w 0 = -w 5 - -w 4
        rw [← sub_eq_zero, ← h0]; abel
      · change w 1 = -w 6 - -w 5
        rw [← sub_eq_zero, ← h1]; abel
      · change w 2 = -w 7 - -w 6
        rw [← sub_eq_zero, ← h2]; abel
      · change w 3 = -w 4 - -w 7
        rw [← sub_eq_zero, ← h3]; abel
      · change w 4 = 0 - -w 4; abel
      · change w 5 = 0 - -w 5; abel
      · change w 6 = 0 - -w 6; abel
      · change w 7 = 0 - -w 7; abel
    refine ⟨![-w 4, -w 5, -w 6, -w 7, 0], fun x y e => ?_⟩
    obtain ⟨i, h | h⟩ := e
    · have := key i
      rw [← signs_ends w i, h] at this
      exact this
    · have := key i
      rw [← signs_ends w i, h] at this
      rw [signs_isDiff w y x ⟨i, .inl h⟩, this, neg_sub]

/-! ### Every single mistake -/

/-- The tests are additive. -/
theorem tests_add (w w' : Fin 8 → A) (i : Fin 4) : tests (w + w') i = tests w i + tests w' i := by
  rw [tests_eq, tests_eq, tests_eq]
  fin_cases i <;> simp <;> abel

/-- The results of the tests if only the sign `i` is wrong and says too much by `u`. -/
def result (i : Fin 8) (u : A) : Fin 4 → A :=
  (![![u, 0, 0, 0], ![0, u, 0, 0], ![0, 0, u, 0], ![0, 0, 0, u],
    ![-u, 0, 0, u], ![u, -u, 0, 0], ![0, u, -u, 0], ![0, 0, u, -u]] : Fin 8 → Fin 4 → A) i

theorem tests_single {w : Fin 8 → A} (hw : FromHeights hut (signs w)) (i : Fin 8) (u : A) :
    tests (w + Pi.single i u) = result i u := by
  funext j
  rw [tests_add, (enough w).1 hw j, zero_add, tests_eq]
  fin_cases i <;> fin_cases j <;> simp [result]

/-- A wrong sign on the round road: exactly one test, its triangle, is not `0`. -/
theorem road {w : Fin 8 → A} (hw : FromHeights hut (signs w)) {u : A} (hu : u ≠ 0) (i : Fin 4) :
    tests (w + Pi.single (Fin.castLE (by omega) i) u) i = u ∧
      ∀ j, tests (w + Pi.single (Fin.castLE (by omega) i) u) j ≠ 0 ↔ j = i := by
  rw [tests_single hw]
  unfold result
  fin_cases i <;> refine ⟨rfl, fun j => ?_⟩ <;> fin_cases j <;> simp [hu]

/-- A wrong sign on the path from the village `i` to the hut: exactly two tests are not `0`, those of
the triangles `i` and `i - 1` that meet there, and they are `-u` and `u`. -/
theorem path {w : Fin 8 → A} (hw : FromHeights hut (signs w)) {u : A} (hu : u ≠ 0) (i : Fin 4) :
    tests (w + Pi.single (Fin.natAdd 4 i) u) i = -u ∧
      tests (w + Pi.single (Fin.natAdd 4 i) u) (i - 1) = u ∧ i - 1 ≠ i ∧
      ∀ j, tests (w + Pi.single (Fin.natAdd 4 i) u) j ≠ 0 ↔ j = i ∨ j = i - 1 := by
  rw [tests_single hw]
  unfold result
  fin_cases i <;> refine ⟨rfl, rfl, by decide, fun j => ?_⟩ <;> fin_cases j <;> simp [hu] <;> decide

/-- These two triangles share only this one way. -/
theorem shared (i : Fin 4) (e : Sym2 (Fin 5)) :
    e ∈ (triangle i).edges ∧ e ∈ (triangle (i - 1)).edges ↔ e = s(⟨i, by omega⟩, 4) := by
  revert i e; decide

/-- So the four sums always tell which sign is wrong, and by how much. -/
theorem tell {w w' : Fin 8 → A} (hw : FromHeights hut (signs w)) (hw' : FromHeights hut (signs w'))
    {i j : Fin 8} {u v : A} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : tests (w + Pi.single i u) = tests (w' + Pi.single j v)) : i = j ∧ u = v := by
  rw [tests_single hw, tests_single hw'] at h
  -- the tests that are not `0` tell which sign is wrong
  let P : Fin 8 → Fin 4 → Bool :=
    ![![true, false, false, false], ![false, true, false, false], ![false, false, true, false],
      ![false, false, false, true], ![true, false, false, true], ![true, true, false, false],
      ![false, true, true, false], ![false, false, true, true]]
  have pat : ∀ (i : Fin 8) {u : A}, u ≠ 0 → ∀ k, result i u k ≠ 0 ↔ P i k = true := by
    intro i u hu k
    fin_cases i <;> fin_cases k <;> simp [result, P, hu]
  have inj : ∀ i j, (∀ k, P i k = P j k) → i = j := by decide
  have hij : i = j := inj i j fun k => by
    rw [Bool.eq_iff_iff, ← pat i hu k, ← pat j hv k, h]
  subst hij
  -- and one of these tests gives `u`
  have val : ∀ (i : Fin 8) (u : A), result i u ((![0, 1, 2, 3, 3, 0, 1, 2] : Fin 8 → Fin 4) i) = u := by
    intro i u
    fin_cases i <;> rfl
  exact ⟨rfl, by rw [← val i u, h, val]⟩

/-! ### The round road alone -/

/-- The four villages without the hut. -/
def road4 : SimpleGraph (Fin 4) where
  Adj x y := y = x + 1 ∨ x = y + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel road4.Adj := fun x y => inferInstanceAs (Decidable (y = x + 1 ∨ x = y + 1))

/-- The differences given by the four signs `x → x + 1`. -/
def roadSigns (w : Fin 4 → A) (x y : Fin 4) : A := if y = x + 1 then w x else -w y

theorem roadSigns_isDiff (w : Fin 4 → A) : IsDiff road4 (roadSigns w) := by
  rintro x y (rfl | rfl)
  · rw [roadSigns, roadSigns, ite_eq_right (by revert x; decide), ite_eq_left rfl]
  · rw [roadSigns, roadSigns, ite_eq_left rfl, ite_eq_right (by revert y; decide), neg_neg]

/-- The walk `A → B → C → D → A`. -/
def round : road4.Walk 0 0 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (v := 3) (by decide)
    (.cons (v := 0) (by decide) .nil)))

theorem round_sum (w : Fin 4 → A) : sum (roadSigns w) round = w 0 + w 1 + w 2 + w 3 := by
  change w 0 + (w 1 + (w 2 + (w 3 + 0))) = _; abel

/-- This is the only test: if its sum is `0`, the signs come from heights. -/
theorem round_enough (w : Fin 4 → A) :
    FromHeights road4 (roadSigns w) ↔ sum (roadSigns w) round = 0 := by
  constructor
  · intro H
    exact Loops.closed H round
  · intro H
    rw [round_sum] at H
    have key : ∀ x, w x = (![0, w 0, w 0 + w 1, w 0 + w 1 + w 2] : Fin 4 → A) (x + 1) -
        (![0, w 0, w 0 + w 1, w 0 + w 1 + w 2] : Fin 4 → A) x := by
      intro x
      fin_cases x
      · change w 0 = w 0 - 0; abel
      · change w 1 = w 0 + w 1 - w 0; abel
      · change w 2 = w 0 + w 1 + w 2 - (w 0 + w 1); abel
      · change w 3 = 0 - (w 0 + w 1 + w 2)
        rw [← H]; abel
    refine ⟨![0, w 0, w 0 + w 1, w 0 + w 1 + w 2], ?_⟩
    have fwd : ∀ x, roadSigns w x (x + 1) = w x := fun x => ite_eq_left rfl
    rintro x y (rfl | rfl)
    · rw [fwd]; exact key x
    · rw [roadSigns_isDiff w y (y + 1) (.inl rfl), fwd, ← neg_sub]
      exact congrArg _ (key y)

/-- If the sum is `u`, any one of the four signs may be the wrong one: subtract `u` from any of
them, and the sum is `0` and the signs come from heights. -/
theorem any_of_four (w : Fin 4 → A) (i : Fin 4) :
    sum (roadSigns (w - Pi.single i (sum (roadSigns w) round))) round = 0 ∧
      FromHeights road4 (roadSigns (w - Pi.single i (sum (roadSigns w) round))) := by
  have : sum (roadSigns (w - Pi.single i (sum (roadSigns w) round))) round = 0 := by
    rw [round_sum, round_sum]
    fin_cases i <;> simp <;> abel
  exact ⟨this, (round_enough _).2 this⟩

/-! ### Two mistakes -/

/-- `A → B` says too much by `u` and `B → C` too little by `u`: the tests give `u, -u, 0, 0`, as
they do if only `B → M` says too much by `u`. The two sets of signs differ by the differences of the
heights `u` at `B` and `0` elsewhere, and no closed walk sees this. -/
theorem two_mistakes {w : Fin 8 → A} (hw : FromHeights hut (signs w)) (u : A) :
    tests (w + Pi.single 0 u - Pi.single 1 u) = ![u, -u, 0, 0] ∧
    tests (w + Pi.single 5 u) = ![u, -u, 0, 0] ∧
    (∀ x y, hut.Adj x y → signs (w + Pi.single 0 u - Pi.single 1 u) x y -
      signs (w + Pi.single 5 u) x y =
        (Pi.single 1 u : Fin 5 → A) y - (Pi.single 1 u : Fin 5 → A) x) ∧
    ∀ (x : Fin 5) (p : hut.Walk x x), sum (signs (w + Pi.single 0 u - Pi.single 1 u)) p =
      sum (signs (w + Pi.single 5 u)) p := by
  have diff : ∀ x y, hut.Adj x y → signs (w + Pi.single 0 u - Pi.single 1 u) x y -
      signs (w + Pi.single 5 u) x y =
        (Pi.single 1 u : Fin 5 → A) y - (Pi.single 1 u : Fin 5 → A) x := by
    intro x y e
    fin_cases x <;> fin_cases y <;>
      first | exact absurd e (by decide) | simp [signs]
  refine ⟨?_, tests_single hw 5 u, diff, fun x p => ?_⟩
  · have : w + Pi.single 0 u - Pi.single 1 u = w + Pi.single 0 u + Pi.single 1 (-u) := by
      rw [Pi.single_neg, sub_eq_add_neg]
    funext j
    rw [this, tests_add, tests_single hw 0 u]
    rw [tests_eq (Pi.single 1 (-u))]
    fin_cases j <;> simp [result]
  · rw [← sub_eq_zero, ← sum_sub, sum_of_heights diff p, sub_self]

/-- If only one sign is wrong, it lies on every closed walk with a sum that is not `0`. -/
theorem on_walk {w w' : Fin 8 → A} {i : Fin 8} (hw : FromHeights hut (signs w))
    (hi : ∀ j, j ≠ i → w' j = w j) {x : Fin 5} (p : hut.Walk x x) (hp : sum (signs w') p ≠ 0) :
    s((ends i).1, (ends i).2) ∈ p.edges := by
  by_contra hn
  have same : ∀ {x y : Fin 5} (p : hut.Walk x y), s((ends i).1, (ends i).2) ∉ p.edges →
      sum (signs w') p = sum (signs w) p := by
    intro x y p
    induction p with
    | nil => intro _; rfl
    | @cons a b c e p ih =>
      intro h
      rw [Walk.edges_cons, List.mem_cons, not_or] at h
      rw [sum_cons, sum_cons, ih h.2]
      congr 1
      obtain ⟨j, hj⟩ := e
      have hji : j ≠ i := by
        rintro rfl
        rcases hj with hj | hj <;> rw [hj] at h
        · exact h.1 rfl
        · exact h.1 Sym2.eq_swap
      rcases hj with hj | hj
      · have h1 := signs_ends w j
        have h2 := signs_ends w' j
        rw [hj] at h1 h2
        rw [h1, h2, hi j hji]
      · have h1 := signs_ends w j
        have h2 := signs_ends w' j
        rw [hj] at h1 h2
        rw [signs_isDiff w b a ⟨j, .inl hj⟩, signs_isDiff w' b a ⟨j, .inl hj⟩, h1, h2, hi j hji]
  rw [same p hn] at hp
  exact hp (Loops.closed hw p)

end General

/-! ### The signs of the text -/

/-- What the eight signs say. -/
def said : Fin 8 → ℤ := ![3, 2, -3, -2, 4, 1, -1, 7]

/-- The four tests give `0, 0, 5, -5`. -/
theorem said_tests : tests said = ![0, 0, 5, -5] := by
  rw [tests_eq]; decide

/-- The only way on the third and on the fourth triangle is the one between `D` and `M`, and the
third triangle takes it from `D` to `M`. -/
theorem only_DM : (∀ e, e ∈ (triangle 2).edges ∧ e ∈ (triangle 3).edges ↔ e = s(3, 4)) ∧
    ((3 : Fin 5), (4 : Fin 5)) ∈ (triangle 2).darts.map (·.toProd) := by decide

/-- With `2` on the way from `D` to `M`, the heights are `0, 3, 5, 2` for `A, B, C, D` and `4` for
`M`. -/
theorem right_heights : ∀ x y, hut.Adj x y →
    signs (Function.update said 7 2) x y =
      (![0, 3, 5, 2, 4] : Fin 5 → ℤ) y - (![0, 3, 5, 2, 4] : Fin 5 → ℤ) x := by decide

/-- `comb.heights.eg-misprint`: if one single sign `i` is changed to `v`, the signs come from heights
if and only if `i` is the sign `D → M` and `v = 2`. -/
theorem repair (i : Fin 8) (v : ℤ) :
    FromHeights hut (signs (Function.update said i v)) ↔ i = 7 ∧ v = 2 := by
  constructor
  · intro H
    -- the changed sign lies on the third and on the fourth triangle
    have agree : ∀ j, j ≠ i → said j = Function.update said i v j := fun j hj =>
      (Function.update_of_ne hj _ _).symm
    have t2 : sum (signs said) (triangle 2) = 5 := congrFun said_tests 2
    have t3 : sum (signs said) (triangle 3) = -5 := congrFun said_tests 3
    have h2 := on_walk H agree (triangle 2) (by rw [t2]; decide)
    have h3 := on_walk H agree (triangle 3) (by rw [t3]; decide)
    have hi : i = 7 := by
      have := (only_DM.1 _).1 ⟨h2, h3⟩
      revert this; clear * -; revert i; decide
    subst hi
    -- the third triangle takes it from `D` to `M`
    have := (enough _).1 H 2
    rw [tests_eq] at this
    have : (-3 : ℤ) + v - (-1) = 0 := this
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, right_heights⟩

/-- `comb.heights.eg-misprint`, collected: the four tests of the given signs; the only repair of one
single sign; for every single mistake the four sums tell which sign is wrong and by how much; the
round road alone does not; and two mistakes that look like one. -/
theorem misprint {A : Type*} [AddCommGroup A] :
    tests said = ![0, 0, 5, -5] ∧
    (∀ (i : Fin 8) (v : ℤ),
      FromHeights hut (signs (Function.update said i v)) ↔ i = 7 ∧ v = 2) ∧
    (∀ (w w' : Fin 8 → A), FromHeights hut (signs w) → FromHeights hut (signs w') →
      ∀ (i j : Fin 8) (u v : A), u ≠ 0 → v ≠ 0 →
        tests (w + Pi.single i u) = tests (w' + Pi.single j v) → i = j ∧ u = v) ∧
    (∀ (w : Fin 4 → A) (i : Fin 4),
      FromHeights road4 (roadSigns (w - Pi.single i (sum (roadSigns w) round)))) ∧
    (∀ w : Fin 8 → A, FromHeights hut (signs w) → ∀ u : A,
      tests (w + Pi.single 0 u - Pi.single 1 u) = tests (w + Pi.single 5 u)) :=
  ⟨said_tests, repair, fun _ _ hw hw' _ _ _ _ hu hv h => tell hw hw' hu hv h,
    fun w i => (any_of_four w i).2,
    fun _ hw u => (two_mistakes hw u).1.trans (two_mistakes hw u).2.1.symm⟩

end Arche.Lessons.Heights.Misprint
