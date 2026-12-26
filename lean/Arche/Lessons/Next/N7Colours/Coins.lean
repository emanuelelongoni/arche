import Arche.Lessons.Next.N7Colours.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Coins on a table

Coins of the same size that do not overlap can be coloured with four colours, and nineteen coins show
that three are not always enough.
-/

namespace Arche.Lessons.Next.N7Colours.Coins

open Finset Real
open scoped Classical

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem dist_sq (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs]

/-! ### The coin on the far left -/

/-- A direction to the right or straight up is an angle `α` with `-90° < α ≤ 90°`. -/
theorem direction {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) (right : 0 < u ∨ u = 0 ∧ 0 < v) :
    ∃ α, -(π / 2) < α ∧ α ≤ π / 2 ∧ cos α = u ∧ sin α = v := by
  have hu : 0 ≤ u := by rcases right with h | ⟨h, -⟩ <;> linarith
  have h1 : -1 < v := by
    rcases right with h' | ⟨-, h'⟩
    · nlinarith
    · linarith
  have h2 : v ≤ 1 := by nlinarith
  refine ⟨arcsin v, neg_pi_div_two_lt_arcsin.mpr h1, arcsin_le_pi_div_two v, ?_,
    sin_arcsin h1.le h2⟩
  rw [cos_arcsin, show 1 - v ^ 2 = u ^ 2 by linarith, sqrt_sq hu]

/-- Two points of the unit circle with a distance of at least `1` are seen from the centre under an
angle of at least `60°`. -/
theorem angle {α β : ℝ} (h0 : α ≤ β)
    (far : 1 ≤ (cos α - cos β) ^ 2 + (sin α - sin β) ^ 2) : π / 3 ≤ β - α := by
  by_contra! small
  have := cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) small
  rw [cos_pi_div_three, cos_sub] at this
  nlinarith [sin_sq_add_cos_sq α, sin_sq_add_cos_sq β]

variable {ι : Type*} (P : ι → Plane)

/-- Step 1. In every nonempty finite set of coins some coin touches at most three others. -/
theorem three_neighbours (far : ∀ i j, i ≠ j → 1 ≤ dist (P i) (P j)) (U : Finset ι)
    (ne : U.Nonempty) : ∃ i ∈ U, #{j ∈ U | dist (P i) (P j) = 1} ≤ 3 := by
  -- the lowest one among the centres farthest to the left
  obtain ⟨i, hi, least⟩ := exists_min_image U (fun j => toLex (P j 0, P j 1)) ne
  refine ⟨i, hi, ?_⟩
  by_contra! four
  -- the directions to the neighbours
  have dir (j) (hj : j ∈ ({j ∈ U | dist (P i) (P j) = 1} : Finset ι)) : ∃ α, -(π / 2) < α ∧
      α ≤ π / 2 ∧ cos α = P j 0 - P i 0 ∧ sin α = P j 1 - P i 1 := by
    obtain ⟨hU, hd⟩ := mem_filter.mp hj
    have e := dist_sq (P i) (P j)
    rw [hd] at e
    refine direction (by linarith) ?_
    rcases (Prod.Lex.le_iff.mp (least j hU)) with h | ⟨h, h'⟩
    · exact Or.inl (sub_pos.mpr h)
    · simp only [ofLex_toLex] at h h'
      refine Or.inr ⟨by rw [h, sub_self], ?_⟩
      rcases h'.lt_or_eq with h' | h'
      · exact sub_pos.mpr h'
      · rw [h, h'] at e; norm_num at e
  choose! α lo hi' hc hs using dir
  have apart {j k} (hj : j ∈ ({j ∈ U | dist (P i) (P j) = 1} : Finset ι))
      (hk : k ∈ ({j ∈ U | dist (P i) (P j) = 1} : Finset ι)) (hjk : j ≠ k) (le : α j ≤ α k) :
      π / 3 ≤ α k - α j := by
    refine angle le ?_
    rw [hc j hj, hc k hk, hs j hj, hs k hk]
    have := dist_sq (P j) (P k)
    nlinarith [far j k hjk]
  -- four of them in increasing order
  have inj : Set.InjOn α ({j ∈ U | dist (P i) (P j) = 1} : Finset ι) := fun j hj k hk e => by
    by_contra hjk
    have := apart hj hk hjk e.le
    linarith [pi_pos]
  obtain ⟨A, hA, card⟩ := exists_subset_card_eq
    (show 4 ≤ #(({j ∈ U | dist (P i) (P j) = 1} : Finset ι).image α) by
      rw [card_image_of_injOn inj]; exact four)
  let a := A.orderEmbOfFin card
  have mem (r : Fin 4) := mem_image.mp (hA (A.orderEmbOfFin_mem card r))
  have step (r s : Fin 4) (h : r < s) : π / 3 ≤ a s - a r := by
    have l : a r < a s := a.strictMono h
    obtain ⟨j, hj, ej⟩ := mem r
    obtain ⟨k, hk, ek⟩ := mem s
    change α j = a r at ej
    change α k = a s at ek
    rw [← ej, ← ek] at l ⊢
    exact apart hj hk (fun e => l.ne (e ▸ rfl)) l.le
  obtain ⟨j, hj, ej⟩ := mem 0
  obtain ⟨k, hk, ek⟩ := mem 3
  change α j = a 0 at ej
  change α k = a 3 at ek
  linarith [step 0 1 (by decide), step 1 2 (by decide), step 2 3 (by decide), lo j hj, hi' k hk]

/-- Two coins are joined if they touch. -/
def touch : SimpleGraph ι where
  Adj i j := dist (P i) (P j) = 1
  symm := ⟨fun i j h => by rwa [dist_comm]⟩
  loopless := ⟨fun i h => by simp at h⟩

/-- Step 2, for a finite family of coins. -/
theorem touch_colorable [Fintype ι] (far : ∀ i j, i ≠ j → 1 ≤ dist (P i) (P j)) :
    (touch P).Colorable 4 := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨SimpleGraph.Coloring.mk (fun i => h.elim i) fun {i} => h.elim i⟩
  · refine (Order.order (touch P)).2.mono (Nat.succ_le_succ ?_)
    obtain ⟨U, ne, e⟩ := Order.best_attained (touch P)
    obtain ⟨i, hi, le⟩ := three_neighbours P far U ne
    exact e ▸ (Order.delta_le (touch P) hi).trans le

/-- comb.colours.coins.proof. Finitely many points in the plane, any two at a distance of at least
`1`, can be coloured with four colours such that points at the distance `1` have different colours. -/
theorem coins (S : Finset Plane) (far : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ dist p q) :
    ∃ k : S → Fin 4, ∀ p q : S, dist (p : Plane) q = 1 → k p ≠ k q := by
  obtain ⟨k⟩ := touch_colorable (fun p : S => (p : Plane)) fun p q h =>
    far p p.2 q q.2 fun e => h (Subtype.ext e)
  exact ⟨k, fun p q h => k.valid h⟩

/-! ### Nineteen coins -/

/-- The mirror image with the opposite first coordinate. -/
noncomputable def mirror (q : Plane) : Plane := !₂[-q 0, q 1]

/-- The centres `p_0, …, p_6`. -/
noncomputable def p : Fin 7 → Plane :=
  let p₀ : Plane := !₂[-(1 / 2), 0]
  let p₁ : Plane := !₂[-(3 / 2), √2]
  let p₂ : Plane := !₂[-(3 / 2), √2 + √3]
  let p₃ : Plane := !₂[0, √2 + 3 / 2 * √3]
  ![p₀, p₁, p₂, p₃, mirror p₂, mirror p₁, mirror p₀]

/-- The centres `a_1, …, a_6`, numbered from `0`: the upper signs. -/
noncomputable def a : Fin 6 → Plane :=
  let a₁ : Plane := !₂[-1 - √6 / 6, √2 / 2 - √3 / 6]
  let a₂ : Plane := !₂[-(3 / 2) - 1 / 2, √2 + √3 / 2]
  let a₃ : Plane := !₂[-(3 / 4) - 1 / 4, √2 + 5 / 4 * √3 + √3 / 4]
  ![a₁, a₂, a₃, mirror a₃, mirror a₂, mirror a₁]

/-- The centres `b_1, …, b_6`, numbered from `0`: the lower signs. -/
noncomputable def b : Fin 6 → Plane :=
  let b₁ : Plane := !₂[-1 + √6 / 6, √2 / 2 + √3 / 6]
  let b₂ : Plane := !₂[-(3 / 2) + 1 / 2, √2 + √3 / 2]
  let b₃ : Plane := !₂[-(3 / 4) + 1 / 4, √2 + 5 / 4 * √3 - √3 / 4]
  ![b₁, b₂, b₃, mirror b₃, mirror b₂, mirror b₁]

/-- The names of the nineteen coins. -/
abbrev Name := Fin 7 ⊕ Fin 6 ⊕ Fin 6

/-- All centres. -/
noncomputable def centre : Name → Plane := Sum.elim p (Sum.elim a b)

/-- The number `w + x √2 + y √3 + z √6` with integers `w, x, y, z`. -/
abbrev Num := ℤ × ℤ × ℤ × ℤ

noncomputable def val (n : Num) : ℝ := n.1 + n.2.1 * √2 + n.2.2.1 * √3 + n.2.2.2 * √6

/-- The square of the difference of two such numbers. -/
def sqDiff (m n : Num) : Num :=
  let w := m.1 - n.1
  let x := m.2.1 - n.2.1
  let y := m.2.2.1 - n.2.2.1
  let z := m.2.2.2 - n.2.2.2
  (w * w + 2 * x * x + 3 * y * y + 6 * z * z, 2 * w * x + 6 * y * z, 2 * w * y + 4 * x * z,
    2 * w * z + 2 * x * y)

theorem roots : √2 * √2 = 2 ∧ √3 * √3 = 3 ∧ √6 = √2 * √3 := by
  refine ⟨mul_self_sqrt (by norm_num), mul_self_sqrt (by norm_num), ?_⟩
  rw [← sqrt_mul (by norm_num)]; norm_num

theorem val_sqDiff (m n : Num) : val (sqDiff m n) = (val m - val n) ^ 2 := by
  obtain ⟨h2, h3, h6⟩ := roots
  simp only [val, sqDiff, h6]
  push_cast
  generalize √2 = s at *
  generalize √3 = t at *
  obtain ⟨w, x, y, z⟩ := m
  obtain ⟨w', x', y', z'⟩ := n
  simp only
  linear_combination (-1 : ℝ) * ((x - x' : ℝ) ^ 2 + 2 * (x - x') * (z - z') * t + (z - z') ^ 2 * t ^ 2) * h2
    - ((y - y' : ℝ) ^ 2 + 2 * (y - y') * (z - z') * s + 2 * (z - z') ^ 2) * h3

/-- Twelve times the coordinates of the centres. -/
def table : Name → Num × Num := Sum.elim
  ![((-6, 0, 0, 0), (0, 0, 0, 0)), ((-18, 0, 0, 0), (0, 12, 0, 0)),
    ((-18, 0, 0, 0), (0, 12, 12, 0)), ((0, 0, 0, 0), (0, 12, 18, 0)),
    ((18, 0, 0, 0), (0, 12, 12, 0)), ((18, 0, 0, 0), (0, 12, 0, 0)), ((6, 0, 0, 0), (0, 0, 0, 0))]
  (Sum.elim
    ![((-12, 0, 0, -2), (0, 6, -2, 0)), ((-24, 0, 0, 0), (0, 12, 6, 0)),
      ((-12, 0, 0, 0), (0, 12, 18, 0)), ((12, 0, 0, 0), (0, 12, 18, 0)),
      ((24, 0, 0, 0), (0, 12, 6, 0)), ((12, 0, 0, 2), (0, 6, -2, 0))]
    ![((-12, 0, 0, 2), (0, 6, 2, 0)), ((-12, 0, 0, 0), (0, 12, 6, 0)),
      ((-6, 0, 0, 0), (0, 12, 12, 0)), ((6, 0, 0, 0), (0, 12, 12, 0)),
      ((12, 0, 0, 0), (0, 12, 6, 0)), ((12, 0, 0, -2), (0, 6, 2, 0))])

theorem table_spec (u : Name) :
    12 * centre u 0 = val (table u).1 ∧ 12 * centre u 1 = val (table u).2 := by
  rcases u with u | u | u <;> fin_cases u <;>
    constructor <;> simp [centre, table, p, a, b, mirror, val] <;> ring

/-- The square of twelve times the distance of two centres. -/
def far2 (u v : Name) : Num :=
  sqDiff (table u).1 (table v).1 + sqDiff (table u).2 (table v).2

theorem far2_spec (u v : Name) : val (far2 u v) = 144 * dist (centre u) (centre v) ^ 2 := by
  have add (m n : Num) : val (m + n) = val m + val n := by simp [val]; ring
  rw [far2, add, val_sqDiff, val_sqDiff, dist_sq, ← (table_spec u).1, ← (table_spec u).2,
    ← (table_spec v).1, ← (table_spec v).2]
  ring

/-- A lower bound for `1000 * val n`, from `1.414 ≤ √2 ≤ 1.415` and the like. -/
def low (n : Num) : ℤ := 1000 * n.1 + min (1414 * n.2.1) (1415 * n.2.1) +
  min (1732 * n.2.2.1) (1733 * n.2.2.1) + min (2449 * n.2.2.2) (2450 * n.2.2.2)

theorem low_le (n : Num) : (low n : ℝ) ≤ 1000 * val n := by
  have key (z l : ℤ) (r : ℝ) (h1 : l ≤ 1000 * r) (h2 : 1000 * r ≤ l + 1) :
      ((min (l * z) ((l + 1) * z) : ℤ) : ℝ) ≤ 1000 * (z * r) := by
    push_cast
    rcases le_total (0 : ℝ) z with h | h
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have bound (l : ℕ) (r : ℝ) (hr : 0 ≤ r) (h1 : (l : ℝ) ^ 2 ≤ 1000000 * r)
      (h2 : 1000000 * r ≤ (l + 1 : ℝ) ^ 2) : (l : ℝ) ≤ 1000 * √r ∧ 1000 * √r ≤ l + 1 := by
    have e := sq_sqrt hr
    have := sqrt_nonneg r
    constructor
    · exact le_of_sq_le_sq (by nlinarith) (by positivity)
    · exact le_of_sq_le_sq (by nlinarith) (by positivity)
  have b2 := bound 1414 2 (by norm_num) (by norm_num) (by norm_num)
  have b3 := bound 1732 3 (by norm_num) (by norm_num) (by norm_num)
  have b6 := bound 2449 6 (by norm_num) (by norm_num) (by norm_num)
  have k2 := key n.2.1 1414 √2 (by exact_mod_cast b2.1) (by exact_mod_cast b2.2)
  have k3 := key n.2.2.1 1732 √3 (by exact_mod_cast b3.1) (by exact_mod_cast b3.2)
  have k6 := key n.2.2.2 2449 √6 (by exact_mod_cast b6.1) (by exact_mod_cast b6.2)
  norm_num [-min_le_iff] at k2 k3 k6
  simp only [low, val]
  push_cast
  linarith

/-- No two of the nineteen points have a distance less than `1`. -/
theorem apart (u v : Name) (h : u ≠ v) : 1 ≤ dist (centre u) (centre v) := by
  have all : ∀ u v : Name, u ≠ v → 144000 ≤ low (far2 u v) := by decide +kernel
  have h1 : (144000 : ℝ) ≤ low (far2 u v) := by exact_mod_cast all u v h
  have h2 := h1.trans (low_le _)
  rw [far2_spec] at h2
  exact le_of_sq_le_sq (by linarith) dist_nonneg

theorem dist_of_far2 {u v : Name} {n : ℤ} (h : far2 u v = (144 * n, 0, 0, 0)) :
    dist (centre u) (centre v) ^ 2 = n := by
  have := far2_spec u v
  rw [h] at this
  simp [val] at this
  linarith

theorem touches {u v : Name} (h : far2 u v = (144, 0, 0, 0)) : dist (centre u) (centre v) = 1 := by
  have := dist_of_far2 (n := 1) h
  exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by simpa using this)

/-- The contacts that the argument uses. -/
theorem contacts (i : Fin 6) :
    dist (p i.castSucc) (a i) = 1 ∧ dist (p i.castSucc) (b i) = 1 ∧ dist (a i) (b i) = 1 ∧
    dist (a i) (p i.succ) = 1 ∧ dist (b i) (p i.succ) = 1 := by
  have h : ∀ i : Fin 6, far2 (.inl i.castSucc) (.inr (.inl i)) = (144, 0, 0, 0) ∧
      far2 (.inl i.castSucc) (.inr (.inr i)) = (144, 0, 0, 0) ∧
      far2 (.inr (.inl i)) (.inr (.inr i)) = (144, 0, 0, 0) ∧
      far2 (.inr (.inl i)) (.inl i.succ) = (144, 0, 0, 0) ∧
      far2 (.inr (.inr i)) (.inl i.succ) = (144, 0, 0, 0) := by decide +kernel
  obtain ⟨h1, h2, h3, h4, h5⟩ := h i
  exact ⟨touches (u := .inl i.castSucc) (v := .inr (.inl i)) h1,
    touches (u := .inl i.castSucc) (v := .inr (.inr i)) h2,
    touches (u := .inr (.inl i)) (v := .inr (.inr i)) h3,
    touches (u := .inr (.inl i)) (v := .inl i.succ) h4,
    touches (u := .inr (.inr i)) (v := .inl i.succ) h5⟩

theorem ends : dist (p 0) (p 6) = 1 :=
  touches (u := .inl 0) (v := .inl 6) (by decide +kernel)

/-- Points that follow each other have the distance `√3`. -/
theorem steps (i : Fin 6) : dist (p i.castSucc) (p i.succ) = √3 := by
  have h : ∀ i : Fin 6, far2 (.inl i.castSucc) (.inl i.succ) = (144 * 3, 0, 0, 0) := by
    decide +kernel
  have := dist_of_far2 (h i)
  rw [← sqrt_sq (dist_nonneg (x := p i.castSucc) (y := p i.succ))]
  exact congrArg _ (by simpa [centre] using this)

/-- `a_i` and `b_i` are the only points at the distance `1` from `p_{i-1}` and from `p_i`. -/
theorem only_two (i : Fin 6) (q : Plane) (h1 : dist q (p i.castSucc) = 1)
    (h2 : dist q (p i.succ) = 1) : q = a i ∨ q = b i := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := contacts i
  have hp : p i.castSucc ≠ p i.succ := fun e => by
    have := steps i
    rw [e, dist_self] at this
    exact (sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne this
  have hab : a i ≠ b i := fun e => by rw [e, dist_self] at c3; exact zero_ne_one c3
  exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hp hab
    (by rwa [dist_comm]) (by rwa [dist_comm]) h1 c4 c5 h2

/-- With three colours some two coins that touch have the same colour. -/
theorem no_three (k : Name → Fin 3) :
    ∃ u v, dist (centre u) (centre v) = 1 ∧ k u = k v := by
  by_contra! good
  -- `p_{i-1}` and `p_i` both have the colour that `a_i` and `b_i` leave free
  have same (i : Fin 6) : k (.inl i.castSucc) = k (.inl i.succ) := by
    obtain ⟨c1, c2, c3, c4, c5⟩ := contacts i
    have h1 := good (.inl i.castSucc) (.inr (.inl i)) c1
    have h2 := good (.inl i.castSucc) (.inr (.inr i)) c2
    have h3 := good (.inr (.inl i)) (.inr (.inr i)) c3
    have h4 := good (.inr (.inl i)) (.inl i.succ) c4
    have h5 := good (.inr (.inr i)) (.inl i.succ) c5
    omega
  have all (i : Fin 7) : k (.inl i) = k (.inl 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [← same i, ih]
  exact good (.inl 0) (.inl 6) ends (all 6).symm

/-- comb.colours.eg-ring-of-coins. The nineteen points `p_0, …, p_6`, `a_1, …, a_6`, `b_1, …, b_6`
have the distances that the text gives, no two are nearer than `1`, and no colouring with three
colours gives different colours to coins that touch. Four colours are enough. -/
theorem ringOfCoins :
    Fintype.card Name = 19 ∧ (∀ u v, u ≠ v → 1 ≤ dist (centre u) (centre v)) ∧
    (∀ i : Fin 6, dist (p i.castSucc) (p i.succ) = √3) ∧ dist (p 0) (p 6) = 1 ∧
    (∀ (i : Fin 6) (q : Plane),
      dist q (p i.castSucc) = 1 ∧ dist q (p i.succ) = 1 ↔ q = a i ∨ q = b i) ∧
    (∀ i : Fin 6, dist (a i) (b i) = 1) ∧
    (¬ ∃ k : Name → Fin 3, ∀ u v, dist (centre u) (centre v) = 1 → k u ≠ k v) ∧
    ∃ k : Name → Fin 4, ∀ u v, dist (centre u) (centre v) = 1 → k u ≠ k v := by
  refine ⟨by simp, apart, steps, ends, fun i q => ⟨fun h => only_two i q h.1 h.2, ?_⟩,
    fun i => (contacts i).2.2.1, ?_, ?_⟩
  · obtain ⟨c1, c2, c3, c4, c5⟩ := contacts i
    rintro (rfl | rfl)
    · exact ⟨by rwa [dist_comm], c4⟩
    · exact ⟨by rwa [dist_comm], c5⟩
  · rintro ⟨k, hk⟩
    obtain ⟨u, v, h, e⟩ := no_three k
    exact hk u v h e
  · obtain ⟨k⟩ := touch_colorable centre apart
    exact ⟨k, fun u v h => k.valid h⟩

end Arche.Lessons.Next.N7Colours.Coins
