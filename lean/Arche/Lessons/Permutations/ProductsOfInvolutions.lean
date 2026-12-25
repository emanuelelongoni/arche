import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic

/-!
Two involutions drawn as edges of two colours: `x` gives the red edges and `y` the blue ones.
Products are read from right to left, so `x * y` goes along the blue edge and then along the red one.
-/

namespace Arche.Lessons.Permutations.ProductsOfInvolutions

open Equiv Equiv.Perm

variable {α : Type*}

/-! ### Step 1. Read the product from the drawing -/

/-- Points `w i`, numbered by the integers, along which blue edges (from odd to even places)
and red edges (from even to odd places) alternate. -/
structure Walk (x y : Perm α) (w : ℤ → α) : Prop where
  red : ∀ i, x (w (2 * i)) = w (2 * i + 1)
  blue : ∀ i, y (w (2 * i + 1)) = w (2 * i + 2)

/-- A closed cycle with `2 * m` points: the places `i` and `j` carry the same point exactly
if they differ by a multiple of `2 * m`. -/
structure Closed (x y : Perm α) (w : ℤ → α) (m : ℕ) : Prop extends Walk x y w where
  period : ∀ i j, w i = w j ↔ ((2 * m : ℕ) : ℤ) ∣ i - j

/-- A path with the `m` different points `v 0, …, v (m - 1)`, whose first edge is blue. The edge
that is missing at each end says that the point is fixed. For `m = 1` both permutations fix the
point. A path whose first edge is red is `Path y x v m`. -/
structure Path (x y : Perm α) (v : ℕ → α) (m : ℕ) : Prop where
  pos : 0 < m
  inj : ∀ r < m, ∀ s < m, v r = v s → r = s
  blue : ∀ r, r + 1 < m → r % 2 = 0 → y (v r) = v (r + 1)
  red : ∀ r, r + 1 < m → r % 2 = 1 → x (v r) = v (r + 1)
  first : x (v 0) = v 0
  last_blue : (m - 1) % 2 = 0 → y (v (m - 1)) = v (m - 1)
  last_red : (m - 1) % 2 = 1 → x (v (m - 1)) = v (m - 1)

/-- A family of points numbered modulo `m` has `m` points. -/
private lemma count {g : ℤ → α} {m : ℕ} (hm : 0 < m)
    (per : ∀ i j, g i = g j ↔ (m : ℤ) ∣ i - j) : (Set.range g).ncard = m := by
  have e : Set.range g = (fun r : ℕ => g r) '' (Finset.range m : Set ℕ) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      have h0 := Int.emod_nonneg i (by omega : (m : ℤ) ≠ 0)
      have h1 := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < m)
      refine ⟨(i % m).toNat, by simp; omega, ?_⟩
      change g _ = g i
      rw [Int.toNat_of_nonneg h0, per]
      exact (Int.mod_modEq i m).symm.dvd
    · rintro ⟨r, _, rfl⟩
      exact ⟨r, rfl⟩
  rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
  intro r hr s hs h
  have hr' : r < m := by simpa using hr
  have hs' : s < m := by simpa using hs
  have := Int.eq_zero_of_abs_lt_dvd ((per r s).mp h) (abs_lt.mpr ⟨by omega, by omega⟩)
  omega

/-- If `f` moves every numbered point one number on, the points form one cycle of `f`. -/
private lemma turns {f : Perm α} {g : ℤ → α} (h : ∀ i, f (g i) = g (i + 1)) :
    (∀ (j : ℤ) i, (f ^ j) (g i) = g (i + j)) ∧ f.IsCycleOn (Set.range g) := by
  have pw : ∀ (j : ℤ) i, (f ^ j) (g i) = g (i + j) := by
    intro j
    induction j using Int.induction_on with
    | zero => simp
    | succ j ih =>
      intro i
      rw [zpow_add_one, Perm.mul_apply, h, ih]
      congr 1; ring
    | pred j ih =>
      intro i
      have : f⁻¹ (g i) = g (i - 1) := by
        rw [Perm.inv_eq_iff_eq, h]; congr 1; ring
      rw [zpow_sub_one, Perm.mul_apply, this, ih]
      congr 1; ring
  refine ⟨pw, ⟨?_, f.injective.injOn, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i + 1, (h i).symm⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨g (i - 1), ⟨_, rfl⟩, by rw [h]; congr 1; ring⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨j - i, by rw [pw]; congr 1; ring⟩

/-- `x * y` moves the odd places two places on. -/
private lemma odd_places {x y : Perm α} {w : ℤ → α} (W : Walk x y w) (i : ℤ) :
    (x * y) (w (2 * i + 1)) = w (2 * (i + 1) + 1) := by
  rw [Perm.mul_apply, W.blue, show 2 * i + 2 = 2 * (i + 1) by ring, W.red]

/-- `x * y` moves the even places two places back, so its inverse moves them two places on. -/
private lemma even_places {x y : Perm α} {w : ℤ → α} (hx : x * x = 1) (hy : y * y = 1)
    (W : Walk x y w) (i : ℤ) : (x * y)⁻¹ (w (2 * i)) = w (2 * (i + 1)) := by
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_left hx, inv_eq_of_mul_eq_one_left hy, Perm.mul_apply,
    W.red, W.blue]
  congr 1; ring

/-- grp.permutations.products-of-two-conjugate-involutions.proof-draw-two-matchings, Step 1, the
closed cycle: its `2 * m` points fall into two cycles of `x * y` of length `m`, each with every
second point. -/
theorem closedCycle {x y : Perm α} {w : ℤ → α} {m : ℕ} (hx : x * x = 1) (hy : y * y = 1)
    (hm : 0 < m) (C : Closed x y w m) :
    (Set.range w).ncard = 2 * m ∧
    (x * y).IsCycleOn (Set.range fun i : ℤ => w (2 * i + 1)) ∧
    (Set.range fun i : ℤ => w (2 * i + 1)).ncard = m ∧
    (x * y).IsCycleOn (Set.range fun i : ℤ => w (2 * i)) ∧
    (Set.range fun i : ℤ => w (2 * i)).ncard = m ∧
    Disjoint (Set.range fun i : ℤ => w (2 * i + 1)) (Set.range fun i : ℤ => w (2 * i)) ∧
    ∀ i, ((x * y) ^ m) (w i) = w i := by
  have odd := turns (g := fun i : ℤ => w (2 * i + 1)) (odd_places C.toWalk)
  have even := turns (g := fun i : ℤ => w (2 * i)) (even_places hx hy C.toWalk)
  have two : ∀ i j : ℤ, ((2 * m : ℕ) : ℤ) ∣ 2 * i - 2 * j ↔ (m : ℤ) ∣ i - j := by
    intro i j
    rw [← mul_sub]; push_cast
    exact mul_dvd_mul_iff_left two_ne_zero
  refine ⟨count (by omega) C.period, odd.2, count hm fun i j => ?_, isCycleOn_inv.mp even.2,
    count hm fun i j => ?_, ?_, ?_⟩
  · rw [C.period, ← two]; congr! 1; ring
  · rw [C.period, two]
  · rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    have h := (C.period _ _).mp h
    push_cast at h
    have := (dvd_mul_right (2 : ℤ) m).trans h
    omega
  · intro i
    rcases Int.even_or_odd' i with ⟨j, rfl | rfl⟩
    · have := even.1 (-(m : ℤ)) j
      rw [zpow_neg, inv_zpow, inv_inv, zpow_natCast] at this
      exact this.trans ((C.period _ _).mpr ⟨-1, by push_cast; ring⟩)
    · have := odd.1 m j
      rw [zpow_natCast] at this
      exact this.trans ((C.period _ _).mpr ⟨1, by push_cast; ring⟩)

/-- The number of the point that stands on place `i` of the circle with `2 * m` places on which
the path is written first forwards (places `1` to `m`) and then backwards. -/
private def fold (m : ℕ) (i : ℤ) : ℕ :=
  if (i - 1) % (2 * m) < m then ((i - 1) % (2 * m)).toNat else (2 * m - 1 - (i - 1) % (2 * m)).toNat

private lemma place (m : ℕ) (hm : 0 < m) (i : ℤ) : ∃ q r : ℤ, i = m * q * 2 + r + 1 ∧
    0 ≤ r ∧ r < 2 * m ∧ fold m i = if r < m then r.toNat else (2 * m - 1 - r).toNat := by
  refine ⟨(i - 1) / (2 * m), (i - 1) % (2 * m), ?_, Int.emod_nonneg _ (by omega),
    Int.emod_lt_of_pos _ (by omega), rfl⟩
  linarith [Int.mul_ediv_add_emod (i - 1) (2 * m)]

private lemma fold_eq (m : ℕ) (q r : ℤ) (h0 : 0 ≤ r) (h1 : r < 2 * m) :
    fold m (m * q * 2 + r + 1) = if r < m then r.toNat else (2 * m - 1 - r).toNat := by
  have : (m * q * 2 + r + 1 - 1) % (2 * m) = r := by
    rw [show (m * q * 2 + r + 1 - 1 : ℤ) = r + 2 * m * q by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt h0 h1]
  simp only [fold, this]

/-- Written round the circle, a path is a walk: the colours alternate. -/
private lemma folded {x y : Perm α} {v : ℕ → α} {m : ℕ} (hx : x * x = 1) (hy : y * y = 1)
    (P : Path x y v m) : Walk x y fun i => v (fold m i) := by
  have hm := P.pos
  have ix : ∀ {a b}, x a = b → x b = a := fun {a b} h => by
    rw [← h, ← Perm.mul_apply, hx, Perm.one_apply]
  have iy : ∀ {a b}, y a = b → y b = a := fun {a b} h => by
    rw [← h, ← Perm.mul_apply, hy, Perm.one_apply]
  constructor
  · intro i
    obtain ⟨q, r, e, h0, h1, f⟩ := place m hm (2 * i)
    rw [f]
    have par : r % 2 = 1 := by omega
    rcases lt_or_eq_of_le (show r + 1 ≤ 2 * m by omega) with lt | eq
    · rw [show 2 * i + 1 = m * q * 2 + (r + 1) + 1 by omega, fold_eq m q _ (by omega) lt]
      split_ifs with a b b
      · rw [P.red _ (by omega) (by omega)]; congr 1; omega
      · have := P.last_red (by omega)
        rwa [show r.toNat = m - 1 by omega, show (2 * (m : ℤ) - 1 - (r + 1)).toNat = m - 1 by omega]
      · omega
      · apply ix
        rw [P.red _ (by omega) (by omega)]; congr 1; omega
    · rw [show 2 * i + 1 = m * (q + 1) * 2 + 0 + 1 by linarith,
        fold_eq m _ 0 le_rfl (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show (2 * (m : ℤ) - 1 - r).toNat = 0 by omega]
      exact P.first
  · intro i
    obtain ⟨q, r, e, h0, h1, f⟩ := place m hm (2 * i + 1)
    rw [f]
    have par : r % 2 = 0 := by omega
    rw [show 2 * i + 2 = m * q * 2 + (r + 1) + 1 by omega, fold_eq m q _ (by omega) (by omega)]
    split_ifs with a b b
    · rw [P.blue _ (by omega) (by omega)]; congr 1; omega
    · have := P.last_blue (by omega)
      rwa [show r.toNat = m - 1 by omega, show (2 * (m : ℤ) - 1 - (r + 1)).toNat = m - 1 by omega]
    · omega
    · apply iy
      rw [P.blue _ (by omega) (by omega)]; congr 1; omega

/-- grp.permutations.products-of-two-conjugate-involutions.proof-draw-two-matchings, Step 1, the
path: its `m` points form one cycle of `x * y`, also when the first edge is red. -/
theorem path {x y : Perm α} {v : ℕ → α} {m : ℕ} (hx : x * x = 1) (hy : y * y = 1)
    (P : Path x y v m ∨ Path y x v m) :
    (x * y).IsCycleOn (v '' Set.Iio m) ∧ (v '' Set.Iio m).ncard = m := by
  have card : (v '' Set.Iio m).ncard = m := by
    rw [Set.InjOn.ncard_image fun r hr s hs => (P.elim Path.inj Path.inj) r hr s hs,
      ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  refine ⟨?_, card⟩
  have main : ∀ {x y : Perm α}, x * x = 1 → y * y = 1 → Path x y v m →
      (x * y).IsCycleOn (v '' Set.Iio m) := by
    intro x y hx hy P
    have hm := P.pos
    have turn := (turns (g := fun i : ℤ => v (fold m (2 * i + 1)))
      (odd_places (folded hx hy P))).2
    -- each point of the path stands on an odd place
    convert turn using 1
    ext a
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr : r < m := hr
      rcases Nat.even_or_odd' r with ⟨s, h | h⟩
      · refine ⟨s, congrArg v ?_⟩
        rw [show 2 * (s : ℤ) + 1 = m * 0 * 2 + r + 1 by omega, fold_eq m _ _ (by omega) (by omega),
          ite_eq_left (by omega)]
        omega
      · refine ⟨m - 1 - s, congrArg v ?_⟩
        rw [show 2 * ((m : ℤ) - 1 - s) + 1 = m * 0 * 2 + (2 * m - 1 - r) + 1 by omega,
          fold_eq m _ _ (by omega) (by omega), ite_eq_right (by omega)]
        omega
    · rintro ⟨i, rfl⟩
      obtain ⟨q, r, -, h0, h1, f⟩ := place m hm (2 * i + 1)
      refine ⟨_, ?_, rfl⟩
      change fold m _ < m
      rw [f]; split_ifs <;> omega
  rcases P with P | P
  · exact main hx hy P
  · have := isCycleOn_inv.mpr (main hy hx P)
    rwa [mul_inv_rev, inv_eq_of_mul_eq_one_left hx, inv_eq_of_mul_eq_one_left hy] at this

/-- The drawing of two involutions consists of closed cycles and paths: each point lies on one or
on the other. -/
theorem drawing [Finite α] {x y : Perm α} (hx : x * x = 1) (hy : y * y = 1) (a : α) :
    (∃ w m, 0 < m ∧ Closed x y w m ∧ w 1 = a) ∨
    (∃ v m, (Path x y v m ∨ Path y x v m) ∧ a ∈ v '' Set.Iio m) := by
  have xx : ∀ b, x (x b) = b := fun b => by rw [← Perm.mul_apply, hx, Perm.one_apply]
  have yy : ∀ b, y (y b) = b := fun b => by rw [← Perm.mul_apply, hy, Perm.one_apply]
  -- walk along the edges, starting at `a` with the blue one
  let f := x * y
  let w : ℤ → α := fun i => if i % 2 = 0 then y ((f ^ (i / 2 - 1)) a) else (f ^ (i / 2)) a
  have w0 : ∀ i, w (2 * i) = y ((f ^ (i - 1)) a) := fun i => by
    simp only [w]; rw [ite_eq_left (by omega), show 2 * i / 2 = i by omega]
  have w1 : ∀ i, w (2 * i + 1) = (f ^ i) a := fun i => by
    simp only [w]; rw [ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]
  have W : Walk x y w := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [w0, w1]
      conv_rhs => rw [show i = 1 + (i - 1) by ring, zpow_add, zpow_one, Perm.mul_apply]
      rfl
    · rw [w1, show 2 * i + 2 = 2 * (i + 1) by ring, w0, add_sub_cancel_right]
  have start : w 1 = a := by simpa using w1 0
  let m := Function.minimalPeriod (f • ·) a
  have hm : 0 < m := Nat.pos_of_ne_zero (MulAction.minimalPeriod_pos f a).out
  have power : ∀ i j : ℤ, (f ^ i) a = (f ^ j) a ↔ (m : ℤ) ∣ i - j := by
    intro i j
    rw [← MulAction.zpow_smul_eq_iff_minimalPeriod_dvd, Perm.smul_def, sub_eq_add_neg,
      add_comm, zpow_add, Perm.mul_apply, zpow_neg, Perm.inv_eq_iff_eq]
  have two : ∀ i j : ℤ, ((2 * m : ℕ) : ℤ) ∣ 2 * i - 2 * j ↔ (m : ℤ) ∣ i - j := by
    intro i j
    rw [← mul_sub]; push_cast
    exact mul_dvd_mul_iff_left two_ne_zero
  have even_dvd : ∀ z : ℤ, ((2 * m : ℕ) : ℤ) ∣ z → z % 2 = 0 := by
    intro z h
    push_cast at h
    have := (dvd_mul_right (2 : ℤ) m).trans h
    omega
  -- places of the same parity
  have same : ∀ i j : ℤ, i % 2 = j % 2 → (w i = w j ↔ ((2 * m : ℕ) : ℤ) ∣ i - j) := by
    intro i j h
    rcases Int.even_or_odd' i with ⟨s, rfl | rfl⟩ <;> rcases Int.even_or_odd' j with ⟨t, rfl | rfl⟩
    · rw [w0, w0, y.injective.eq_iff, power, two]; congr! 1; ring
    · omega
    · omega
    · rw [w1, w1, power, ← two]; congr! 1; ring
  by_cases meet : ∃ p q : ℤ, p % 2 ≠ q % 2 ∧ w p = w q
  · -- a point on places of different parity: the walk turns round, and there is a path
    right
    obtain ⟨p, q, hpq, h⟩ := meet
    have next : ∀ i j : ℤ, i % 2 ≠ j % 2 → w i = w j → w (i + 1) = w (j - 1) := by
      intro i j hij h
      rcases Int.even_or_odd' i with ⟨s, rfl | rfl⟩
      · obtain ⟨t, rfl⟩ : ∃ t, j = 2 * t + 1 := ⟨j / 2, by omega⟩
        rw [← W.red, h, ← W.red, xx]; congr 1; ring
      · obtain ⟨t, rfl⟩ : ∃ t, j = 2 * t + 2 := ⟨j / 2 - 1, by omega⟩
        rw [show 2 * s + 1 + 1 = 2 * s + 2 by ring, ← W.blue, h, ← W.blue, yy]; congr 1; ring
    have mirror : ∀ t : ℤ, w (p + t) = w (q - t) := by
      intro t
      induction t using Int.induction_on with
      | zero => simpa using h
      | succ t ih =>
        have := next _ _ (by omega) ih
        convert this using 2 <;> ring
      | pred t ih =>
        have := (next _ _ (by omega) ih.symm).symm
        convert this using 2 <;> ring
    obtain ⟨s, hs⟩ : ∃ s, p + q = 2 * s + 1 := ⟨(p + q) / 2, by omega⟩
    have mirror : ∀ i, w i = w (2 * s + 1 - i) := fun i => by
      convert mirror (i - p) using 2 <;> omega
    let v : ℕ → α := fun r => w (s + 1 + r)
    have inj : ∀ r < m, ∀ t < m, v r = v t → r = t := by
      intro r hr t ht h
      by_cases par : (s + 1 + r) % 2 = (s + 1 + t) % 2
      · have := Int.eq_zero_of_abs_lt_dvd ((same _ _ par).mp h) (abs_lt.mpr ⟨by omega, by omega⟩)
        omega
      · have h : w (s + 1 + r) = w (2 * s + 1 - (s + 1 + t)) := h.trans (mirror _)
        have := Int.eq_zero_of_abs_lt_dvd ((same _ _ (by omega)).mp h)
          (abs_lt.mpr ⟨by omega, by omega⟩)
        omega
    have first : w (s + 1) = w s := by rw [mirror]; congr 1; ring
    have last : w (s + m + 1) = w (s + m) := by
      rw [mirror (s + m), same _ _ (by omega)]
      exact ⟨1, by push_cast; ring⟩
    -- an edge from an even place is red, an edge from an odd place is blue
    have red : ∀ i, i % 2 = 0 → x (w i) = w (i + 1) := fun i hi => by
      have := W.red (i / 2)
      rwa [show 2 * (i / 2) = i by omega] at this
    have blue : ∀ i, i % 2 = 1 → y (w i) = w (i + 1) := fun i hi => by
      have := W.blue (i / 2)
      rwa [show 2 * (i / 2) + 1 = i by omega, show 2 * (i / 2) + 2 = i + 1 by omega] at this
    have hlast : v (m - 1) = w (s + m) := congrArg w (by omega)
    have step : ∀ r : ℕ, v (r + 1) = w (s + 1 + r + 1) := fun r => congrArg w (by push_cast; ring)
    refine ⟨v, m, ?_, ?_⟩
    · rcases Int.emod_two_eq_zero_or_one s with hs0 | hs1
      · left
        refine ⟨hm, inj, fun r _ hr => ?_, fun r _ hr => ?_, ?_, fun h => ?_, fun h => ?_⟩
        · rw [step]; exact blue _ (by omega)
        · rw [step]; exact red _ (by omega)
        · have := red s hs0
          simp only [v, Nat.cast_zero, add_zero]
          rw [first, this, first]
        · rw [hlast, blue _ (by omega), last]
        · rw [hlast, red _ (by omega), last]
      · right
        refine ⟨hm, inj, fun r _ hr => ?_, fun r _ hr => ?_, ?_, fun h => ?_, fun h => ?_⟩
        · rw [step]; exact red _ (by omega)
        · rw [step]; exact blue _ (by omega)
        · have := blue s hs1
          simp only [v, Nat.cast_zero, add_zero]
          rw [first, this, first]
        · rw [hlast, red _ (by omega), last]
        · rw [hlast, blue _ (by omega), last]
    · have h0 := Int.emod_nonneg (-s) (by omega : (2 * m : ℤ) ≠ 0)
      have h1 := Int.emod_lt_of_pos (-s) (by omega : (0 : ℤ) < 2 * m)
      have e := Int.mul_ediv_add_emod (-s) (2 * m)
      set r := (-s) % (2 * m : ℤ)
      set q := (-s) / (2 * m : ℤ)
      have e' : (2 * m : ℤ) * q = 2 * (m * q) := by ring
      by_cases c : r < m
      · refine ⟨r.toNat, by change r.toNat < m; omega, ?_⟩
        rw [← start]
        change w _ = _
        rw [same _ _ (by omega), Int.toNat_of_nonneg h0]
        exact ⟨-q, by push_cast; linarith⟩
      · refine ⟨(2 * m - 1 - r).toNat, by change (2 * (m : ℤ) - 1 - r).toNat < m; omega, ?_⟩
        rw [← start]
        change w _ = _
        rw [mirror, same _ _ (by omega), Int.toNat_of_nonneg (by omega)]
        exact ⟨-q - 1, by push_cast; linarith⟩
  · -- otherwise the walk closes up without turning
    left
    refine ⟨w, m, hm, ⟨W, fun i j => ?_⟩, start⟩
    by_cases par : i % 2 = j % 2
    · exact same i j par
    · exact iff_of_false (fun h => meet ⟨i, j, par, h⟩) fun h => by have := even_dvd _ h; omega

/-- The order is read from the drawing: a cycle of length `m` of `f`, while the `m`-th power
fixes the remaining points. -/
private lemma order_of_piece {f : Perm α} {s : Set α} {m : ℕ} (hm : 0 < m) (h : f.IsCycleOn s)
    (card : s.ncard = m) (rest : ∀ a ∉ s, (f ^ m) a = a) : orderOf f = m := by
  lift s to Finset α using Set.finite_of_ncard_pos (by omega)
  rw [Set.ncard_coe_finset] at card
  subst card
  apply Nat.dvd_antisymm
  · refine orderOf_dvd_of_pow_eq_one (Perm.ext fun a => ?_)
    by_cases ha : a ∈ s
    · exact h.pow_card_apply ha
    · exact rest a (by simpa using ha)
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp hm
    exact (h.pow_apply_eq ha).mp (by rw [pow_orderOf_eq_one, Perm.one_apply])

/-! ### The classes `T n k` -/

/-- The set `T_k` of products of `k` disjoint transpositions in the symmetric group on `n`
points: the permutations whose nontrivial cycles are `k` cycles of length 2. -/
def T (n k : ℕ) : Set (Perm (Fin n)) := {g | g.cycleType = Multiset.replicate k 2}

lemma mem_T_one {n : ℕ} {g : Perm (Fin n)} : g ∈ T n 1 ↔ g.IsSwap := isSwap_iff_cycleType.symm

/-- The orders of the products of two elements of `T_k`. -/
def orders (n k : ℕ) : Set ℕ := {q | ∃ x ∈ T n k, ∃ y ∈ T n k, orderOf (x * y) = q}

private lemma sq_of_mem {n k : ℕ} {g : Perm (Fin n)} (h : g ∈ T n k) : g * g = 1 := by
  have : g ^ 2 = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [← lcm_cycleType, Multiset.lcm_dvd]
    intro b hb
    rw [show g.cycleType = _ from h] at hb
    rw [Multiset.eq_of_mem_replicate hb]
  rwa [sq] at this

private lemma mem_of_sq {n : ℕ} (k : ℕ) {g : Perm (Fin n)} (h : g * g = 1) (hk : 0 < k)
    (c : g.supportFinset.card = 2 * k) : g ∈ T n k := by
  have ne : g ≠ 1 := by rintro rfl; simp at c; omega
  have ord : orderOf g = 2 := orderOf_eq_prime (by rw [sq, h]) ne
  obtain ⟨j, hj⟩ := cycleType_prime_order (σ := g) (by rw [ord]; exact Nat.prime_two)
  have s := g.sum_cycleType
  rw [hj, ord, Multiset.sum_replicate, smul_eq_mul, c] at s
  rw [T, Set.mem_ofPred_eq, hj, ord, show j + 1 = k by omega]

/-- Give two involutions on `p` points the same `r` further pairs, on `2 * r` other points: on the
common pairs the product does nothing. -/
private lemma common_pairs {p j q : ℕ} (r n : ℕ) (h : q ∈ orders p j) (fit : p + 2 * r ≤ n) :
    q ∈ orders n (j + r) := by
  obtain ⟨x, hx, y, hy, hq⟩ := h
  obtain ⟨z, hz⟩ := (exists_with_cycleType_iff (Fin (n - p)) (m := Multiset.replicate r 2)).mpr
    ⟨by simp; omega, fun a ha => by rw [Multiset.eq_of_mem_replicate ha]⟩
  have c : Fintype.card {i : Fin n // (i : ℕ) < p} = p := Fintype.card_fin_lt_of_le (by omega)
  let f : Fin p ≃ {i : Fin n // (i : ℕ) < p} := Fintype.equivOfCardEq (by rw [c, Fintype.card_fin])
  let g : Fin (n - p) ≃ {i : Fin n // ¬ (i : ℕ) < p} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, c, Fintype.card_fin, Fintype.card_fin])
  have dis : ∀ u : Perm (Fin p), Disjoint (u.extendDomain f) (z.extendDomain g) := by
    intro u i
    by_cases hi : (i : ℕ) < p
    · exact Or.inr (extendDomain_apply_not_subtype _ _ (not_not.mpr hi))
    · exact Or.inl (extendDomain_apply_not_subtype _ _ hi)
  have mem : ∀ u ∈ T p j, u.extendDomain f * z.extendDomain g ∈ T n (j + r) := by
    intro u hu
    rw [T, Set.mem_ofPred_eq, (dis u).cycleType_mul, cycleType_extendDomain,
      cycleType_extendDomain, hz, show u.cycleType = _ from hu, Multiset.replicate_add]
  refine ⟨_, mem x hx, _, mem y hy, ?_⟩
  have zz : z.extendDomain g * z.extendDomain g = 1 := by
    rw [extendDomain_mul, sq_of_mem (show z ∈ T _ r from hz), extendDomain_one]
  rw [mul_assoc, ← mul_assoc (z.extendDomain g), ← (dis y).commute.eq, mul_assoc, zz, mul_one,
    extendDomain_mul, ← lcm_cycleType, cycleType_extendDomain, lcm_cycleType, hq]

/-! ### Step 2. Two transpositions -/

/-- Two transpositions with one common point: a path with the three points `c, a, b`. -/
lemma shared_point {n : ℕ} {a b c : Fin n} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    orderOf (swap a b * swap a c) = 3 := by
  let v : ℕ → Fin n := fun r => if r = 0 then c else if r = 1 then a else b
  have P : Path (swap a b) (swap a c) v 3 := by
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr s hs h
      interval_cases r <;> interval_cases s <;> simp_all [v, eq_comm]
    · intro r hr h
      obtain rfl : r = 0 := by omega
      simp [v]
    · intro r hr h
      obtain rfl : r = 1 := by omega
      simp [v]
    · simp [v, swap_apply_of_ne_of_ne ac.symm bc.symm]
    · intro _; simp [v, swap_apply_of_ne_of_ne ab.symm bc]
    · intro h; omega
  have piece := path (swap_mul_self a b) (swap_mul_self a c) (Or.inl P)
  refine order_of_piece (by omega) piece.1 piece.2 fun e he => ?_
  have hc : e ≠ c := fun h => he ⟨0, by simp, by simp [v, h]⟩
  have ha : e ≠ a := fun h => he ⟨1, by simp, by simp [v, h]⟩
  have hb : e ≠ b := fun h => he ⟨2, by simp, by simp [v, h]⟩
  have : (swap a b * swap a c) e = e := by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne ha hc, swap_apply_of_ne_of_ne ha hb]
  exact pow_apply_eq_self_of_apply_eq_self this 3

/-- Two transpositions without a common point: two paths with two points. -/
lemma no_shared_point {n : ℕ} {a b c d : Fin n} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) : orderOf (swap a b * swap c d) = 2 := by
  let v : ℕ → Fin n := fun r => if r = 0 then a else b
  have P : Path (swap c d) (swap a b) v 2 := by
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr s hs h
      interval_cases r <;> interval_cases s <;> simp_all [v, eq_comm]
    · intro r hr h
      obtain rfl : r = 0 := by omega
      simp [v]
    · intro r hr h; omega
    · simp [v, swap_apply_of_ne_of_ne ac ad]
    · intro h; omega
    · intro _; simp [v, swap_apply_of_ne_of_ne bc bd]
  have piece := path (swap_mul_self a b) (swap_mul_self c d) (Or.inr P)
  refine order_of_piece (by omega) piece.1 piece.2 fun e he => ?_
  have ha : e ≠ a := fun h => he ⟨0, by simp, by simp [v, h]⟩
  have hb : e ≠ b := fun h => he ⟨1, by simp, by simp [v, h]⟩
  have hy : swap a b (swap c d e) = swap c d e := by
    apply swap_apply_of_ne_of_ne <;> rw [swap_apply_def] <;> split_ifs <;>
      first | assumption | exact Ne.symm (by assumption)
  rw [sq]
  simp only [Perm.mul_apply]
  rw [hy, swap_apply_self, swap_apply_of_ne_of_ne ha hb]

/-- Part (a): equal, without a common point, or with one common point; the last case needs three
points. -/
lemma two_transpositions {n : ℕ} {x y : Perm (Fin n)} (hx : x.IsSwap) (hy : y.IsSwap) :
    orderOf (x * y) = 1 ∨ orderOf (x * y) = 2 ∨ orderOf (x * y) = 3 ∧ 3 ≤ n := by
  have three : ∀ {a b c : Fin n}, a ≠ b → a ≠ c → b ≠ c → 3 ≤ n := by
    intro a b c ab ac bc
    have := Finset.card_le_univ ({a, b, c} : Finset (Fin n))
    rwa [Finset.card_eq_three.mpr ⟨a, b, c, ab, ac, bc, rfl⟩, Fintype.card_fin] at this
  -- the common point written first in both
  have common : ∀ {a b c : Fin n}, a ≠ b → a ≠ c → orderOf (swap a b * swap a c) = 1 ∨
      orderOf (swap a b * swap a c) = 2 ∨ orderOf (swap a b * swap a c) = 3 ∧ 3 ≤ n := by
    intro a b c ab ac
    by_cases bc : b = c
    · subst bc; left; rw [swap_mul_self, orderOf_one]
    · exact Or.inr (Or.inr ⟨shared_point ab ac bc, three ab ac bc⟩)
  obtain ⟨a, b, ab, rfl⟩ := hx
  obtain ⟨c, d, cd, rfl⟩ := hy
  by_cases ac : a = c
  · subst ac; exact common ab cd
  by_cases ad : a = d
  · subst ad; rw [swap_comm c a]; exact common ab cd.symm
  by_cases bc : b = c
  · subst bc; rw [swap_comm a b]; exact common ab.symm cd
  by_cases bd : b = d
  · subst bd; rw [swap_comm a b, swap_comm c b]; exact common ab.symm cd.symm
  exact Or.inr (Or.inl (no_shared_point ab ac ad bc bd))

/-! ### Steps 3 and 4. A path with five points and closed cycles with four, six and eight -/

/-- The path with five points, `x = (0 1)(2 3)` and `y = (1 2)(3 4)`. Its first edge is red. -/
private lemma five : 5 ∈ orders 5 2 := by
  let x : Perm (Fin 5) := swap 0 1 * swap 2 3
  let y : Perm (Fin 5) := swap 1 2 * swap 3 4
  have hx : x * x = 1 := by decide
  have hy : y * y = 1 := by decide
  refine ⟨x, mem_of_sq 2 hx (by omega) (by decide), y, mem_of_sq 2 hy (by omega) (by decide), ?_⟩
  have P : Path y x (fun r => if h : r < 5 then ⟨r, h⟩ else 0) 5 := by
    refine ⟨by omega, ?_, ?_, ?_, by decide, by decide, by decide⟩
    · intro r hr s hs h
      simpa [hr, hs] using h
    · intro r hr h
      have : r < 4 := by omega
      interval_cases r <;> first | omega | decide
    · intro r hr h
      have : r < 4 := by omega
      interval_cases r <;> first | omega | decide
  have piece := path hx hy (Or.inr P)
  refine order_of_piece (by omega) piece.1 piece.2 fun a ha => (ha ⟨a, a.2, ?_⟩).elim
  simp

/-- The closed cycle with the `2 * m` points `0, 1, …, 2 * m - 1`, where `x` joins `2 * i` to
`2 * i + 1` and `y` joins `2 * i + 1` to `2 * i + 2`: the order of `x * y` is `m`. -/
private lemma polygon (m : ℕ) (hm : 0 < m) {x y : Perm (ZMod (2 * m))} (hx : x * x = 1)
    (hy : y * y = 1) (red : ∀ i, x (2 * i) = 2 * i + 1) (blue : ∀ i, y (2 * i + 1) = 2 * i + 2) :
    orderOf (x * y) = m := by
  have C : Closed x y (fun i : ℤ => (i : ZMod (2 * m))) m := by
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i j => ?_⟩
    · push_cast; exact red i
    · push_cast; exact blue i
    · rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
  obtain ⟨-, cyc, card, -, -, -, fix⟩ := closedCycle hx hy hm C
  refine order_of_piece hm cyc card fun a _ => ?_
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective a
  exact fix i

private lemma square : 2 ∈ orders 4 2 := by
  let x : Perm (Fin 4) := swap 0 1 * swap 2 3
  let y : Perm (Fin 4) := swap 1 2 * swap 3 0
  have hx : x * x = 1 := by decide
  have hy : y * y = 1 := by decide
  exact ⟨x, mem_of_sq 2 hx (by omega) (by decide), y, mem_of_sq 2 hy (by omega) (by decide),
    polygon 2 (by omega) hx hy (by decide) (by decide)⟩

private lemma hexagon : 3 ∈ orders 6 3 := by
  let x : Perm (Fin 6) := swap 0 1 * swap 2 3 * swap 4 5
  let y : Perm (Fin 6) := swap 1 2 * swap 3 4 * swap 5 0
  have hx : x * x = 1 := by decide
  have hy : y * y = 1 := by decide
  exact ⟨x, mem_of_sq 3 hx (by omega) (by decide), y, mem_of_sq 3 hy (by omega) (by decide),
    polygon 3 (by omega) hx hy (by decide) (by decide)⟩

private lemma octagon : 4 ∈ orders 8 4 := by
  let x : Perm (Fin 8) := swap 0 1 * swap 2 3 * swap 4 5 * swap 6 7
  let y : Perm (Fin 8) := swap 1 2 * swap 3 4 * swap 5 6 * swap 7 0
  have hx : x * x = 1 := by decide
  have hy : y * y = 1 := by decide
  exact ⟨x, mem_of_sq 4 hx (by omega) (by decide), y, mem_of_sq 4 hy (by omega) (by decide),
    polygon 4 (by omega) hx hy (by decide) (by decide)⟩

/-- Equal factors: every pair is drawn twice and the product is the identity. -/
private lemma one_mem {n k : ℕ} (h : 2 * k ≤ n) : 1 ∈ orders n k := by
  obtain ⟨x, hx⟩ := (exists_with_cycleType_iff (Fin n) (m := Multiset.replicate k 2)).mpr
    ⟨by simp; omega, fun a ha => by rw [Multiset.eq_of_mem_replicate ha]⟩
  exact ⟨x, hx, x, hx, by rw [sq_of_mem (show x ∈ T n k from hx), orderOf_one]⟩

/-! ### Step 5. Four points and six points -/

/-- If no point is free, every point lies on a closed cycle, whose `2 * m` points are among the
`n` points. -/
private lemma no_free_point {n k : ℕ} (hn : n = 2 * k) {x y : Perm (Fin n)} (hx : x ∈ T n k)
    (hy : y ∈ T n k) (a : Fin n) : ∃ w m, 0 < m ∧ Closed x y w m ∧ w 1 = a := by
  have moved : ∀ g ∈ T n k, ∀ b, g b ≠ b := by
    intro g hg b
    have s := g.sum_cycleType
    rw [show g.cycleType = _ from hg, Multiset.sum_replicate, smul_eq_mul] at s
    have u : g.supportFinset = Finset.univ :=
      (Finset.card_eq_iff_eq_univ _).mp (by rw [← s, Fintype.card_fin]; omega)
    exact mem_supportFinset_iff.mp (u ▸ Finset.mem_univ b)
  rcases drawing (sq_of_mem hx) (sq_of_mem hy) a with h | ⟨v, m, P | P, _⟩
  · exact h
  · exact (moved x hx _ P.first).elim
  · exact (moved y hy _ P.first).elim

/-- On four or six points without a free one: the product has order at most 2, or there is one
closed cycle with six points and the order is 3. -/
private lemma few_points {n k : ℕ} (hn : n = 2 * k) (hk : k ≤ 3) {x y : Perm (Fin n)}
    (hx : x ∈ T n k) (hy : y ∈ T n k) :
    orderOf (x * y) = 1 ∨ orderOf (x * y) = 2 ∨ orderOf (x * y) = 3 ∧ k = 3 := by
  have hx' := sq_of_mem hx
  have hy' := sq_of_mem hy
  have bound : ∀ {w m}, 0 < m → Closed x y w m → 2 * m ≤ n := by
    intro w m hm C
    rw [← (closedCycle hx' hy' hm C).1]
    simpa using Set.ncard_le_card (Set.range w)
  by_cases big : ∃ w m, 0 < m ∧ Closed x y w m ∧ m = 3
  · -- the hexagon takes all the points
    obtain ⟨w, m, hm, C, rfl⟩ := big
    have b := bound hm C
    obtain ⟨all, cyc, card, -, -, -, fix⟩ := closedCycle hx' hy' hm C
    have u : Set.range w = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
        rw [all, Set.ncard_univ, Nat.card_fin]; omega)
    refine Or.inr (Or.inr ⟨order_of_piece hm cyc card fun a _ => ?_, by omega⟩)
    obtain ⟨i, rfl⟩ : a ∈ Set.range w := u ▸ Set.mem_univ a
    exact fix i
  · -- closed cycles with two or four points only
    have two : (x * y) ^ 2 = 1 := by
      ext a : 1
      obtain ⟨w, m, hm, C, rfl⟩ := no_free_point hn hx hy a
      have b := bound hm C
      have ne : m ≠ 3 := fun h => big ⟨w, m, hm, C, h⟩
      have fix := (closedCycle hx' hy' hm C).2.2.2.2.2.2 1
      obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
      · rw [pow_one] at fix
        rw [sq, Perm.mul_apply, fix, fix, Perm.one_apply]
      · exact fix
    rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one two) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-! ### The theorem -/

/-- Part (b), Steps 3 and 4: five points if one is free, eight points otherwise. -/
theorem longDrawing {n k : ℕ} (hk : 2 ≤ k) (fit : 2 * k ≤ n) (h4 : ¬ (n = 4 ∧ k = 2))
    (h6 : ¬ (n = 6 ∧ k = 3)) : 4 ∈ orders n k ∨ 5 ∈ orders n k := by
  by_cases free : 2 * k + 1 ≤ n
  · right
    have := common_pairs (k - 2) n five (by omega)
    rwa [show 2 + (k - 2) = k by omega] at this
  · left
    have := common_pairs (k - 4) n octagon (by omega)
    rwa [show 4 + (k - 4) = k by omega] at this

/-- grp.permutations.products-of-two-conjugate-involutions and its proof
grp.permutations.products-of-two-conjugate-involutions.proof-draw-two-matchings.
Parts (a), (b), (c) and the closing sentence of the statement. `T n k` is the set of products of
`k` disjoint transpositions of `n` points, and `orders n k` is the set of the orders of the
products of two of its elements. -/
theorem productsOfTwoConjugateInvolutions (n : ℕ) (_hn : 2 ≤ n) :
    -- (a)
    ((∀ x ∈ T n 1, ∀ y ∈ T n 1, orderOf (x * y) = 1 ∨ orderOf (x * y) = 2 ∨ orderOf (x * y) = 3) ∧
      ((∃ x ∈ T n 1, ∃ y ∈ T n 1, orderOf (x * y) = 3) ↔ 3 ≤ n)) ∧
    -- (b)
    (∀ k, 2 ≤ k → 2 * k ≤ n → ¬ (n = 4 ∧ k = 2) → ¬ (n = 6 ∧ k = 3) →
      ∃ x ∈ T n k, ∃ y ∈ T n k, orderOf (x * y) = 4 ∨ orderOf (x * y) = 5) ∧
    -- (c)
    (n = 4 → orders n 2 = {1, 2}) ∧ (n = 6 → orders n 3 = {1, 2, 3}) ∧
    -- the orders tell the transpositions apart, except from the class of three pairs in degree 6
    (∀ k, 2 ≤ k → 2 * k ≤ n → (orders n k = orders n 1 ↔ n = 6 ∧ k = 3)) := by
  have a1 : ∀ x ∈ T n 1, ∀ y ∈ T n 1,
      orderOf (x * y) = 1 ∨ orderOf (x * y) = 2 ∨ orderOf (x * y) = 3 ∧ 3 ≤ n :=
    fun x hx y hy => two_transpositions (mem_T_one.mp hx) (mem_T_one.mp hy)
  have a2 : 3 ≤ n → 3 ∈ orders n 1 := by
    intro h
    have ne : ∀ i j : ℕ, ∀ (hi : i < n) (hj : j < n), i ≠ j → (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ :=
      fun i j hi hj h e => h (congrArg Fin.val e)
    have ab := ne 0 1 (by omega) (by omega) (by omega)
    have ac := ne 0 2 (by omega) (by omega) (by omega)
    exact ⟨_, mem_T_one.mpr ⟨_, _, ab, rfl⟩, _, mem_T_one.mpr ⟨_, _, ac, rfl⟩,
      shared_point ab ac (ne 1 2 (by omega) (by omega) (by omega))⟩
  have c4 : n = 4 → orders n 2 = {1, 2} := by
    rintro rfl
    apply Set.Subset.antisymm
    · rintro q ⟨x, hx, y, hy, rfl⟩
      rcases few_points (by omega) (by omega) hx hy with h | h | h
      · simp [h]
      · simp [h]
      · omega
    · rintro q (rfl | rfl)
      · exact one_mem (by omega)
      · exact square
  have c6 : n = 6 → orders n 3 = {1, 2, 3} := by
    rintro rfl
    apply Set.Subset.antisymm
    · rintro q ⟨x, hx, y, hy, rfl⟩
      rcases few_points (by omega) (by omega) hx hy with h | h | h
      · simp [h]
      · simp [h]
      · simp [h.1]
    · rintro q (rfl | rfl | rfl)
      · exact one_mem (by omega)
      · exact common_pairs 1 6 square (by omega)
      · exact hexagon
  refine ⟨⟨fun x hx y hy => (a1 x hx y hy).imp_right (Or.imp_right And.left), ?_, a2⟩, ?_, c4, c6,
    fun k hk fit => ⟨fun h => ?_, ?_⟩⟩
  · rintro ⟨x, hx, y, hy, h⟩
    rcases a1 x hx y hy with g | g | g <;> omega
  · intro k hk fit h4 h6
    rcases longDrawing hk fit h4 h6 with ⟨x, hx, y, hy, h⟩ | ⟨x, hx, y, hy, h⟩
    · exact ⟨x, hx, y, hy, Or.inl h⟩
    · exact ⟨x, hx, y, hy, Or.inr h⟩
  · by_contra h6
    have small : ∀ q ∈ orders n k, q ≤ 3 := by
      rw [h]
      rintro q ⟨x, hx, y, hy, rfl⟩
      rcases a1 x hx y hy with g | g | g <;> omega
    by_cases h4 : n = 4 ∧ k = 2
    · obtain ⟨rfl, rfl⟩ := h4
      have := a2 (by omega)
      rw [← h, c4 rfl] at this
      simp at this
    · rcases longDrawing hk fit h4 h6 with g | g <;> have := small _ g <;> omega
  · rintro ⟨rfl, rfl⟩
    rw [c6 rfl]
    apply Set.Subset.antisymm
    · rintro q (rfl | rfl | rfl)
      · exact one_mem (by omega)
      · exact ⟨_, mem_T_one.mpr ⟨0, 1, by decide, rfl⟩, _, mem_T_one.mpr ⟨2, 3, by decide, rfl⟩,
          no_shared_point (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      · exact a2 (by omega)
    · rintro q ⟨x, hx, y, hy, rfl⟩
      rcases a1 x hx y hy with g | g | g
      · simp [g]
      · simp [g]
      · simp [g.1]

end Arche.Lessons.Permutations.ProductsOfInvolutions
