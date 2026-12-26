import Arche.Lessons.Next.N5GoodFractions.HallTable
import Arche.Lessons.Next.N5GoodFractions.Quotients

/-! Hall's theorem: every real number is an integer plus two numbers with digits at most `4`. The
third and the fourth step of the proof are in `HallTable`. -/

namespace Arche.Lessons.Next.N5GoodFractions.Hall

open Set Filter Topology
open scoped Pointwise
open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions
open HallTable

noncomputable section

/-- The irrational numbers `[0; a_1, a_2, …]` with `a_k ≤ 4` for all `k`. -/
def F : Set ℝ := {x | Irrational x ∧ a x 0 = 0 ∧ ∀ k, 1 ≤ k → a x k ≤ 4}

/-! Step 1: the smallest and the largest element. -/

/-- A set of numbers of `(0,1)` that begin with a digit up to `4` and go on in the set lies in `F`. -/
lemma sub_F {S : Set ℝ} (h : ∀ x ∈ S, 0 < x ∧ x < 1 ∧
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 4 ∧ ∃ x' ∈ S, x = 1/(j + x')) : S ⊆ F := by
  intro x hx
  choose! J J1 J4 N NS e using fun x hx => (h x hx).2.2
  let Z : ℕ → ℝ := fun n => N^[n] x
  have ZS (n : ℕ) : Z n ∈ S := by
    induction n with
    | zero => exact hx
    | succ n ih => simp only [Z, Function.iterate_succ_apply']; exact NS _ ih
  have Zs (n : ℕ) : 1 / Z n = J (Z n) + Z (n+1) := by
    have : Z (n+1) = N (Z n) := by simp only [Z, Function.iterate_succ_apply']
    rw [this]
    nth_rw 1 [e _ (ZS n)]
    rw [one_div_one_div]
  let X : ℕ → ℝ := fun n => Nat.casesOn n x fun m => 1 / Z m
  let s : ℕ → ℤ := fun n => Nat.casesOn n 0 fun m => J (Z m)
  obtain ⟨I, d⟩ := Quotients.chain (X := X) (s := s) (fun n => by
    cases n with
    | zero => simp [X, s, Z]
    | succ n =>
      change 1 / Z n = ((J (Z n) : ℤ) : ℝ) + 1/(1 / Z (n+1))
      rw [Zs, one_div_one_div]; push_cast; rfl) (fun n => by
    change 1 < 1 / Z n
    exact (one_lt_div (h _ (ZS n)).1).mpr (h _ (ZS n)).2.1)
  refine ⟨I, (d 0).2, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show a x (m+1) = s (m+1) from (d (m+1)).2]
  change ((J (Z m) : ℕ) : ℤ) ≤ 4
  exact_mod_cast J4 _ (ZS m)

lemma s_pos : 0 < s := y_pos.trans y_lt_s

lemma y_form : y = 1/(((4:ℕ):ℝ) + s) := by
  rw [eq_div_iff (by have := s_pos; positivity)]; exact_mod_cast y_eq
lemma s_form : s = 1/(((1:ℕ):ℝ) + y) := by
  rw [eq_div_iff (by have := y_pos; positivity)]; exact_mod_cast s_eq

lemma ends_mem : y ∈ F ∧ s ∈ F := by
  have : ({y, s} : Set ℝ) ⊆ F := sub_F fun x hx => by
    rcases hx with rfl | rfl
    · exact ⟨y_pos, y_lt_s.trans s_lt, 4, by norm_num, le_rfl, s, by simp, y_form⟩
    · exact ⟨s_pos, s_lt, 1, le_rfl, by norm_num, y, by simp, s_form⟩
  exact ⟨this (by simp), this (by simp)⟩

/-- The digits of the two numbers: `4, 1, 4, 1, …` and `1, 4, 1, 4, …`. -/
lemma ends_digits (k : ℕ) : a y (2*k+1) = 4 ∧ a y (2*k+2) = 1 ∧
    a s (2*k+1) = 1 ∧ a s (2*k+2) = 4 := by
  have ty : t y 1 = 4 + s := by
    have f : ⌊y⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨y_pos.le, y_lt_s.trans s_lt⟩
    have := y_form
    rw [t, t, f, Int.cast_zero, sub_zero]; nth_rw 1 [this]
    rw [one_div_one_div]; norm_num
  have ts : t s 1 = 1 + y := by
    have f : ⌊s⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨s_pos.le, s_lt⟩
    have := s_form
    rw [t, t, f, Int.cast_zero, sub_zero]; nth_rw 1 [this]
    rw [one_div_one_div]; norm_num
  have fy : ⌊t y 1⌋ = 4 := by
    rw [ty, Int.floor_eq_iff]; push_cast; constructor <;> linarith [s_pos, s_lt]
  have fs : ⌊t s 1⌋ = 1 := by
    rw [ts, Int.floor_eq_iff]; push_cast; constructor <;> linarith [y_pos, y_lt_s, s_lt]
  have ty2 : t y 2 = t s 1 := by
    rw [t, fy, ty, show t s 1 = 1/(s - ⌊s⌋) from rfl,
      Int.floor_eq_zero_iff.mpr ⟨s_pos.le, s_lt⟩]
    push_cast; congr 1; ring
  have ts2 : t s 2 = t y 1 := by
    rw [t, fs, ts, show t y 1 = 1/(y - ⌊y⌋) from rfl,
      Int.floor_eq_zero_iff.mpr ⟨y_pos.le, y_lt_s.trans s_lt⟩]
    push_cast; congr 1; ring
  have key (k : ℕ) : t y (2*k+1) = t y 1 ∧ t y (2*k+2) = t s 1 ∧
      t s (2*k+1) = t s 1 ∧ t s (2*k+2) = t y 1 := by
    induction k with
    | zero => exact ⟨rfl, ty2, rfl, ts2⟩
    | succ k ih =>
      have h1 : t y (2*k+3) = t s 2 := by rw [t, ih.2.1]; rfl
      have h2 : t s (2*k+3) = t y 2 := by rw [t, ih.2.2.2]; rfl
      have h3 : t y (2*k+4) = t y 2 := by rw [t, h1, ts2]; rfl
      have h4 : t s (2*k+4) = t s 2 := by rw [t, h2, ty2]; rfl
      exact ⟨h1.trans ts2, h3.trans ty2, h2.trans ty2, h4.trans ts2⟩
  obtain ⟨h1, h2, h3, h4⟩ := key k
  unfold a
  rw [h1, h2, h3, h4]
  exact ⟨fy, fs, fs, fy⟩

/-- Every element is a digit up to `4` and a rest in `F`. -/
lemma F_rest {x : ℝ} (h : x ∈ F) : 0 < x ∧ x < 1 ∧
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 4 ∧ ∃ x' ∈ F, x = 1/(j + x') := by
  obtain ⟨I, h0, d⟩ := h
  have f := Int.floor_eq_zero_iff.mp h0
  have x0 : 0 < x := lt_of_le_of_ne f.1 (by simpa using (I.ne_int 0).symm)
  have t1 : t x 1 = 1/x := by rw [t, t, show ⌊x⌋ = 0 from h0]; simp
  have p := Error.digit_pos I 0
  have g := d 1 le_rfl
  have c : (((a x 1).toNat : ℕ) : ℝ) = a x 1 := by
    exact_mod_cast Int.toNat_of_nonneg (by simpa using p.trans' (by norm_num) : 0 ≤ a x 1)
  have z : ⌊t x 1 - a x 1⌋ = 0 := by
    rw [Int.floor_sub_intCast]; exact sub_self _
  refine ⟨x0, f.2, (a x 1).toNat, by simp only [zero_add] at p; omega, by omega,
    t x 1 - a x 1, ⟨(irr I 1).sub_intCast _, z, fun k hk => ?_⟩, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have : t (t x 1 - a x 1) 1 = t x 2 := by
      rw [t, t, z, Int.cast_zero, sub_zero]; rfl
    have e : a (t x 1 - a x 1) (m+1) = a x (m+2) := by
      unfold a
      rw [EverySequence.t_shift]
      change ⌊t (t (t x 1 - a x 1) 1) m⌋ = _
      rw [this]
      congr 1
      clear * -
      induction m with
      | zero => rfl
      | succ m ih => rw [t, ih]; rfl
    rw [e]
    exact d _ (by omega)
  · rw [c, add_sub_cancel, t1, one_div_one_div]

/-- Step 1: `y` is the smallest and `s` the largest element. The smallest one has the first digit
`4` and the largest rest, the largest one has the first digit `1` and the smallest rest. -/
theorem between {x : ℝ} (h : x ∈ F) : y ≤ x ∧ x ≤ s := by
  have lo : BddBelow F := ⟨0, fun x h => (F_rest h).1.le⟩
  have up : BddAbove F := ⟨1, fun x h => (F_rest h).2.1.le⟩
  have ne : F.Nonempty := ⟨y, ends_mem.1⟩
  set i := sInf F
  set S := sSup F
  have i0 : 0 ≤ i := le_csInf ne fun x h => (F_rest h).1.le
  have S0 : 0 ≤ S := i0.trans (csInf_le_csSup ne lo up)
  have hi : 1/(4 + S) ≤ i := le_csInf ne fun x h => by
    obtain ⟨x0, -, j, j1, j4, x', hx', e⟩ := F_rest h
    have : (j:ℝ) ≤ 4 := by exact_mod_cast j4
    have : (1:ℝ) ≤ j := by exact_mod_cast j1
    have := (F_rest hx').1
    rw [e]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [le_csSup up hx'])
  have hS : S ≤ 1/(1 + i) := csSup_le ne fun x h => by
    obtain ⟨x0, -, j, j1, j4, x', hx', e⟩ := F_rest h
    have : (1:ℝ) ≤ j := by exact_mod_cast j1
    rw [e]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [csInf_le lo hx'])
  rw [div_le_iff₀ (by linarith)] at hi
  rw [le_div_iff₀ (by linarith)] at hS
  have q : 1 ≤ 4*i^2 + 4*i := by nlinarith
  have q' : 4*y^2 + 4*y = 1 := by
    have h1 := y_eq
    have h2 := s_eq
    nlinarith
  have yi : y ≤ i := by nlinarith [y_pos]
  have Ss : S ≤ s := by
    have := s_eq
    have := y_pos
    by_contra c
    push Not at c
    nlinarith [mul_nonneg S0 (sub_nonneg.mpr yi)]
  exact ⟨yi.trans (csInf_le lo h), (le_csSup up h).trans Ss⟩

/-! Step 2: one gap does no harm. -/

lemma mem_sum {a a' b b' z : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    z ∈ Icc a a' + Icc b b' ↔ a + b ≤ z ∧ z ≤ a' + b' := by
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨add_le_add hu.1 hv.1, add_le_add hu.2 hv.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨max a (z - b'), ⟨le_max_left _ _, max_le ha (by linarith)⟩, z - max a (z - b'),
      ⟨?_, ?_⟩, by ring⟩
    · rcases max_cases a (z - b') with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
    · linarith [le_max_right a (z - b')]

/-- The gap from `f1` to `f2` is taken out of the interval from `f0` to `f3`. -/
theorem split {f0 f1 f2 f3 b b' z : ℝ}
    (o : (f0 ≤ f1 ∧ f1 ≤ f2 ∧ f2 ≤ f3) ∨ (f3 ≤ f2 ∧ f2 ≤ f1 ∧ f1 ≤ f0))
    (g : |f2 - f1| ≤ |b' - b|) (hz : z ∈ uIcc f0 f3 + uIcc b b') :
    z ∈ uIcc f0 f1 + uIcc b b' ∨ z ∈ uIcc f2 f3 + uIcc b b' := by
  wlog hb : b ≤ b' generalizing b b'
  · rw [uIcc_comm b b'] at hz ⊢
    exact this (by rwa [abs_sub_comm b b']) hz (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hb)] at g
  rcases o with ⟨o1, o2, o3⟩ | ⟨o1, o2, o3⟩
  · rw [uIcc_of_le (o1.trans (o2.trans o3)), uIcc_of_le hb,
      mem_sum (o1.trans (o2.trans o3)) hb] at hz
    rw [uIcc_of_le o1, uIcc_of_le o3, uIcc_of_le hb, mem_sum o1 hb, mem_sum o3 hb]
    exact Quotients.gap_sum ((le_abs_self _).trans g) hz.1 hz.2
  · rw [uIcc_of_ge (o1.trans (o2.trans o3)), uIcc_of_le hb,
      mem_sum (o1.trans (o2.trans o3)) hb] at hz
    rw [uIcc_of_ge o1, uIcc_of_ge o3, uIcc_of_le hb, mem_sum o1 hb, mem_sum o3 hb]
    rw [abs_sub_comm] at g
    exact (Quotients.gap_sum ((le_abs_self _).trans g) hz.1 hz.2).symm

/-! The intervals of the construction. The pair `(l, σ)` stands for the numbers with the first digits
`l` and a next digit from `σ+1` to `4`, for `σ = 0, 1, 2`. -/

abbrev St := List ℕ × ℕ

def Ok (A : St) : Prop := Valid A.1 ∧ A.2 ≤ 2

/-- The interval from `T(c_4)` to `T(d_{σ+1})`; note `c_4 = y`. -/
def I (A : St) : Set ℝ := uIcc (img A.1 y) (img A.1 (d (A.2+1)))

/-- Its length. -/
def len (A : St) : ℝ := L A.1 y (d (A.2+1))

/-- The length of its next gap. -/
def g (A : St) : ℝ := L A.1 (d (A.2+2)) (c (A.2+1))

/-- The piece of the digit `σ+1`. -/
def one (A : St) : St := (A.1 ++ [A.2+1], 0)

/-- The piece of the larger digits. -/
def rest (A : St) : St := if A.2 = 2 then (A.1 ++ [4], 0) else (A.1, A.2+1)

lemma one_ok {A : St} (h : Ok A) : Ok (one A) :=
  ⟨h.1.append (by omega) (by have := h.2; omega), by simp [one]⟩

lemma rest_ok {A : St} (h : Ok A) : Ok (rest A) := by
  unfold rest
  split_ifs with e
  · exact ⟨h.1.append (by omega) le_rfl, by simp⟩
  · exact ⟨h.1, by have := h.2; simp only; omega⟩

lemma d_next (l : List ℕ) (j : ℕ) : img (l ++ [j]) (d 1) = img l (c j) ∧
    img (l ++ [j]) y = img l (d j) := by
  rw [img_append, img_append, d1]; exact ⟨rfl, rfl⟩

lemma order {σ : ℕ} (h : σ ≤ 2) : y ≤ d (σ+2) ∧ d (σ+2) < c (σ+1) ∧ c (σ+1) ≤ d (σ+1) ∧
    d (σ+1) ≤ s := by
  have := c1_box; have := c2_box; have := c3_box; have := c4_box
  have := d1_box; have := d2_box; have := d3_box; have := d4_box
  rw [← c4, ← d1]
  interval_cases σ <;> simp only [Nat.reduceAdd, zero_add] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- `T` keeps the order or turns it round. -/
lemma turn {l : List ℕ} (h : Valid l) :
    (∀ u v : ℝ, 0 ≤ u → u ≤ v → img l u ≤ img l v) ∨
    (∀ u v : ℝ, 0 ≤ u → u ≤ v → img l v ≤ img l u) := by
  obtain ⟨q, β, δ, h1, -, b0, b1, hδ, e⟩ := difference h
  have p {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) : 0 ≤ (v - u)/(q^2 * (1 + β*u) * (1 + β*v)) := by
    have := hu.trans hv
    exact div_nonneg (by linarith) (by positivity)
  rcases hδ with rfl | rfl
  · exact Or.inl fun u v hu hv => by linarith [e u v hu (hu.trans hv), p hu hv]
  · exact Or.inr fun u v hu hv => by linarith [e u v hu (hu.trans hv), p hu hv]

/-- The four end points in their order. -/
lemma points {A : St} (h : Ok A) :
    (img A.1 y ≤ img A.1 (d (A.2+2)) ∧ img A.1 (d (A.2+2)) ≤ img A.1 (c (A.2+1)) ∧
      img A.1 (c (A.2+1)) ≤ img A.1 (d (A.2+1))) ∨
    (img A.1 (d (A.2+1)) ≤ img A.1 (c (A.2+1)) ∧ img A.1 (c (A.2+1)) ≤ img A.1 (d (A.2+2)) ∧
      img A.1 (d (A.2+2)) ≤ img A.1 y) := by
  obtain ⟨o1, o2, o3, -⟩ := order h.2
  have y0 := y_pos
  rcases turn h.1 with t | t
  · exact Or.inl ⟨t _ _ y0.le o1, t _ _ (by linarith) o2.le, t _ _ (by linarith) o3⟩
  · exact Or.inr ⟨t _ _ (by linarith) o3, t _ _ (by linarith) o2.le, t _ _ y0.le o1⟩

lemma I_one (A : St) : I (one A) = uIcc (img A.1 (c (A.2+1))) (img A.1 (d (A.2+1))) := by
  unfold I one
  simp only [zero_add]
  rw [(d_next _ _).1, (d_next _ _).2, uIcc_comm]

lemma I_rest (A : St) : I (rest A) = uIcc (img A.1 y) (img A.1 (d (A.2+2))) := by
  unfold I rest
  split_ifs with e
  · simp only [zero_add]
    rw [(d_next _ _).1, (d_next _ _).2, uIcc_comm, e, c4]
  · rfl

/-- One cut of an interval whose next gap is not longer than the other interval. -/
lemma cut {A B : St} {z : ℝ} (h : Ok A) (k : g A ≤ len B) (hz : z ∈ I A + I B) :
    z ∈ I (one A) + I B ∨ z ∈ I (rest A) + I B := by
  rw [I_one, I_rest]
  exact (split (points h) k hz).symm

lemma I_sub {A : St} (h : Ok A) : I (one A) ⊆ I A ∧ I (rest A) ⊆ I A := by
  rw [I_one, I_rest]
  unfold I
  constructor <;> apply uIcc_subset_uIcc <;> rw [mem_uIcc] <;>
    rcases points h with ⟨o1, o2, o3⟩ | ⟨o1, o2, o3⟩ <;>
    first
      | (left; constructor <;> linarith)
      | (right; constructor <;> linarith)

/-- Step 4: each gap is at most `0.77` times as long as each piece beside it, and the next gap in
such a piece is at most `0.65` times as long. -/
theorem small {A : St} (h : Ok A) :
    (g A ≤ 77/100 * len (one A) ∧ g (one A) ≤ 65/100 * g A) ∧
    (g A ≤ 77/100 * len (rest A) ∧ g (rest A) ≤ 65/100 * g A) := by
  obtain ⟨l, σ⟩ := A
  obtain ⟨hl, hσ⟩ := h
  simp only at hl hσ
  have nn (l : List ℕ) (u v : ℝ) : 0 ≤ L l u v := abs_nonneg _
  have lenOne : len (one (l, σ)) = L l (c (σ+1)) (d (σ+1)) := by
    unfold len one L
    simp only [zero_add]
    rw [(d_next _ _).1, (d_next _ _).2, abs_sub_comm]
  have gOne (j : ℕ) : g (l ++ [j], 0) = L l (1/((j:ℕ)+c 1)) (1/((j:ℕ)+d 2)) := by
    unfold g L
    simp only [zero_add]
    rw [img_append, img_append, abs_sub_comm]
  have lenRest : len (rest (l, σ)) = L l (c 4) (d (σ+2)) := by
    unfold len rest
    split_ifs with e
    · simp only at e
      subst e
      unfold L
      simp only [zero_add]
      rw [(d_next _ _).1, (d_next _ _).2, abs_sub_comm]
    · rw [c4]
  rw [lenOne, lenRest, show one (l, σ) = (l ++ [σ+1], 0) from rfl, gOne]
  interval_cases σ
  · obtain ⟨r1, r2, r3, r4⟩ := row1 hl
    have e : g (rest (l, 0)) = L l (d 3) (c 2) := rfl
    have e' : g (l, 0) = L l (d 2) (c 1) := rfl
    rw [e, e']
    have := nn l (d 2) (c 1); have := nn l (c 1) (d 1); have := nn l (c 4) (d 2)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [zero_add] at * <;> linarith
  · obtain ⟨r1, r2, r3, r4⟩ := row2 hl
    have e : g (rest (l, 1)) = L l (d 4) (c 3) := rfl
    have e' : g (l, 1) = L l (d 3) (c 2) := rfl
    rw [e, e']
    have := nn l (d 3) (c 2); have := nn l (c 2) (d 2); have := nn l (c 4) (d 3)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num at * <;> linarith
  · obtain ⟨r1, r2, r3, r4⟩ := row3 hl
    have e : g (rest (l, 2)) = L l (1/((4:ℕ)+c 1)) (1/((4:ℕ)+d 2)) := gOne 4
    have e' : g (l, 2) = L l (d 4) (c 3) := rfl
    rw [e, e']
    have := nn l (d 4) (c 3); have := nn l (c 3) (d 3); have := nn l (c 4) (d 4)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num at * <;> linarith

lemma g_pos {A : St} (h : Ok A) : 0 < g A := by
  obtain ⟨o1, o2, -, -⟩ := order h.2
  obtain ⟨q, β, h1, -, b0, b1, e⟩ := length_formula h.1
  have y0 := y_pos
  have p : 0 < d (A.2+2) := by linarith
  have p' : 0 < c (A.2+1) := by linarith
  rw [g, e _ _ p.le o2.le]
  exact div_pos (by linarith) (by positivity)

/-- The interval of `k` given digits is not longer than `1/q_k²`, and `q_k ≥ k`. -/
lemma len_le {A : St} (h : Ok A) {K : ℕ} (hK : 1 ≤ K) (hA : K ≤ A.1.length) : len A ≤ 1/K := by
  obtain ⟨o1, o2, o3, o4⟩ := order h.2
  obtain ⟨q, β, h1, hq, b0, b1, e⟩ := length_formula h.1
  have y0 := y_pos
  have s1 := s_lt
  have p : 0 < d (A.2+1) := by linarith
  have K1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have Kq : (K:ℝ) ≤ q := le_trans (by exact_mod_cast hA) hq
  have q2 : q ≤ q^2 := by nlinarith
  have m1 : 1 ≤ 1 + β*y := by nlinarith [mul_nonneg b0 y0.le]
  have m2 : 1 ≤ 1 + β*d (A.2+1) := by nlinarith [mul_nonneg b0 p.le]
  have m : (K:ℝ) ≤ q^2 * (1 + β*y) * (1 + β*d (A.2+1)) := by
    have := le_mul_of_one_le_right (by positivity : 0 ≤ q^2) m1
    have := le_mul_of_one_le_right (by positivity : 0 ≤ q^2 * (1 + β*y)) m2
    linarith
  rw [len, e _ _ y0.le (by linarith)]
  exact div_le_div₀ zero_le_one (by linarith) (by linarith) m

/-- At most three cuts fix a digit. -/
def depth (A : St) : ℕ := 3 * A.1.length + A.2

lemma depth_cut {A : St} (h : Ok A) : depth A < depth (one A) ∧ depth A < depth (rest A) := by
  have := h.2
  unfold depth one rest
  constructor
  · simp only [List.length_append, List.length_singleton]; omega
  · split_ifs with e
    · simp; omega
    · simp

/-! Step 5: the two sequences of intervals. -/

/-- `A'` arises from `A` by one cut. -/
def Cut (A A' : St) : Prop := A' = one A ∨ A' = rest A

lemma Cut.facts {A A' : St} (h : Ok A) (c : Cut A A') : Ok A' ∧ I A' ⊆ I A ∧
    g A ≤ len A' ∧ g A' ≤ 65/100 * g A ∧ depth A < depth A' := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := small h
  have p := g_pos h
  rcases c with rfl | rfl
  · exact ⟨one_ok h, (I_sub h).1, by linarith, h2, (depth_cut h).1⟩
  · exact ⟨rest_ok h, (I_sub h).2, by linarith, h4, (depth_cut h).2⟩

/-- The condition that is kept. -/
def Good (z : ℝ) (p : St × St) : Prop :=
  (Ok p.1 ∧ Ok p.2) ∧ z ∈ I p.1 + I p.2 ∧ g p.1 ≤ len p.2 ∧ g p.2 ≤ len p.1

/-- The interval with the longer next gap is cut. -/
def Step (p p' : St × St) : Prop :=
  (g p.2 ≤ g p.1 ∧ Cut p.1 p'.1 ∧ p'.2 = p.2) ∨ (g p.1 < g p.2 ∧ Cut p.2 p'.2 ∧ p'.1 = p.1)

lemma half {A B : St} {z : ℝ} (hA : Ok A) (hz : z ∈ I A + I B) (h1 : g A ≤ len B)
    (h : g B ≤ g A) : ∃ A', Cut A A' ∧ Ok A' ∧ z ∈ I A' + I B ∧ g A' ≤ len B ∧ g B ≤ len A' := by
  obtain ⟨A', c, m⟩ : ∃ A', Cut A A' ∧ z ∈ I A' + I B := by
    rcases cut hA h1 hz with m | m
    · exact ⟨_, Or.inl rfl, m⟩
    · exact ⟨_, Or.inr rfl, m⟩
  obtain ⟨o, -, f1, f2, -⟩ := c.facts hA
  have := g_pos hA
  exact ⟨A', c, o, m, by linarith, by linarith⟩

lemma go_on {z : ℝ} {p : St × St} (h : Good z p) : ∃ p', Good z p' ∧ Step p p' := by
  obtain ⟨A, B⟩ := p
  obtain ⟨⟨hA, hB⟩, hz, h1, h2⟩ := h
  rcases le_or_gt (g B) (g A) with l | l
  · obtain ⟨A', c, o, m, f1, f2⟩ := half hA hz h1 l
    exact ⟨(A', B), ⟨⟨o, hB⟩, m, f1, f2⟩, Or.inl ⟨l, c, rfl⟩⟩
  · rw [add_comm] at hz
    obtain ⟨B', c, o, m, f1, f2⟩ := half hB hz h2 l.le
    rw [add_comm] at m
    exact ⟨(A, B'), ⟨⟨hA, o⟩, m, f2, f1⟩, Or.inr ⟨l, c, rfl⟩⟩

lemma empty_ok : Ok ([], 0) := ⟨by simp [Valid], by simp⟩

lemma I_empty : I ([], 0) = Icc y s := by
  unfold I
  simp only [img_nil, zero_add, d1]
  exact uIcc_of_le y_lt_s.le

/-- The condition holds at the beginning. -/
lemma start {z : ℝ} (hz : 2*y ≤ z ∧ z ≤ 2*s) : Good z (([], 0), ([], 0)) := by
  have k : g ([], 0) ≤ len ([], 0) := by
    obtain ⟨o1, o2, o3, -⟩ := order (σ := 0) (by norm_num)
    simp only [g, len, L, img_nil]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  refine ⟨⟨empty_ok, empty_ok⟩, ?_, k, k⟩
  simp only [I_empty]
  rw [mem_sum y_lt_s.le y_lt_s.le]
  constructor <;> linarith

theorem sequences {z : ℝ} (hz : 2*y ≤ z ∧ z ≤ 2*s) :
    ∃ S : ℕ → St × St, ∀ n, Good z (S n) ∧ Step (S n) (S (n+1)) := by
  choose next good step using fun p : {p // Good z p} => go_on p.2
  let S : ℕ → {p // Good z p} := fun n => (fun p => ⟨next p, good p⟩)^[n] ⟨_, start hz⟩
  refine ⟨fun n => (S n).1, fun n => ⟨(S n).2, ?_⟩⟩
  have : S (n+1) = ⟨next (S n), good (S n)⟩ := by simp only [S, Function.iterate_succ_apply']
  change Step (S n).1 (S (n+1)).1
  rw [this]
  exact step (S n)

/-- If one interval stays and the other one is always cut, the next gap of the second becomes shorter
than that of the first. -/
lemma not_forever {u v : ℕ → ℝ} {N : ℕ} (h0 : 0 < u N) (hu : ∀ n ≥ N, u (n+1) = u n)
    (hv : ∀ n ≥ N, v (n+1) ≤ 65/100 * v n) (h : ∀ n ≥ N, u n ≤ v n) : False := by
  have U (m : ℕ) : u (N+m) = u N := by
    induction m with
    | zero => rfl
    | succ m ih => rw [← add_assoc, hu _ (by omega), ih]
  have V (m : ℕ) : v (N+m) ≤ (65/100)^m * v N := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, pow_succ]
      linarith [hv (N+m) (by omega)]
  have lim : Tendsto (fun m : ℕ => (65/100:ℝ)^m * v N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 65/100)
      (by norm_num)).mul_const (v N)
  have := ge_of_tendsto' lim fun m => by
    have := h (N+m) (by omega)
    rw [U] at this
    exact this.trans (V m)
  linarith

lemma unbounded {f : ℕ → ℕ} (m : ∀ n, f n ≤ f (n+1)) (i : ∀ N, ∃ n ≥ N, f n < f (n+1)) (K : ℕ) :
    ∃ N, ∀ n ≥ N, K ≤ f n := by
  have mono : Monotone f := monotone_nat_of_le_succ m
  induction K with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨n, hn, l⟩ := i N
    exact ⟨n+1, fun k hk => by have := hN n hn; have := mono hk; omega⟩

/-- Both intervals are cut infinitely often, so the number of fixed digits grows for both. -/
theorem deep {z : ℝ} {S : ℕ → St × St} (h : ∀ n, Good z (S n) ∧ Step (S n) (S (n+1))) (K : ℕ) :
    ∃ n, K ≤ (S n).1.1.length ∧ K ≤ (S n).2.1.length := by
  have m1 (n : ℕ) : depth (S n).1 ≤ depth (S (n+1)).1 := by
    rcases (h n).2 with ⟨-, c, -⟩ | ⟨-, -, e⟩
    · exact (c.facts (h n).1.1.1).2.2.2.2.le
    · rw [e]
  have m2 (n : ℕ) : depth (S n).2 ≤ depth (S (n+1)).2 := by
    rcases (h n).2 with ⟨-, -, e⟩ | ⟨-, c, -⟩
    · rw [e]
    · exact (c.facts (h n).1.1.2).2.2.2.2.le
  have i1 (N : ℕ) : ∃ n ≥ N, depth (S n).1 < depth (S (n+1)).1 := by
    by_contra! con
    have only (n : ℕ) (hn : n ≥ N) : g (S n).1 < g (S n).2 ∧ Cut (S n).2 (S (n+1)).2 ∧
        (S (n+1)).1 = (S n).1 := by
      rcases (h n).2 with ⟨-, c, -⟩ | r
      · exact absurd (c.facts (h n).1.1.1).2.2.2.2 (con n hn).not_gt
      · exact r
    exact not_forever (u := fun n => g (S n).1) (v := fun n => g (S n).2) (N := N)
      (g_pos (h N).1.1.1) (fun n hn => congrArg g (only n hn).2.2)
      (fun n hn => ((only n hn).2.1.facts (h n).1.1.2).2.2.2.1) (fun n hn => (only n hn).1.le)
  have i2 (N : ℕ) : ∃ n ≥ N, depth (S n).2 < depth (S (n+1)).2 := by
    by_contra! con
    have only (n : ℕ) (hn : n ≥ N) : g (S n).2 ≤ g (S n).1 ∧ Cut (S n).1 (S (n+1)).1 ∧
        (S (n+1)).2 = (S n).2 := by
      rcases (h n).2 with r | ⟨-, c, -⟩
      · exact r
      · exact absurd (c.facts (h n).1.1.2).2.2.2.2 (con n hn).not_gt
    exact not_forever (u := fun n => g (S n).2) (v := fun n => g (S n).1) (N := N)
      (g_pos (h N).1.1.2) (fun n hn => congrArg g (only n hn).2.2)
      (fun n hn => ((only n hn).2.1.facts (h n).1.1.1).2.2.2.1) (fun n hn => (only n hn).1)
  obtain ⟨N1, h1⟩ := unbounded m1 i1 (3*K+2)
  obtain ⟨N2, h2⟩ := unbounded m2 i2 (3*K+2)
  have a1 := h1 (max N1 N2) (le_max_left _ _)
  have a2 := h2 (max N1 N2) (le_max_right _ _)
  have b1 := (h (max N1 N2)).1.1.1.2
  have b2 := (h (max N1 N2)).1.1.2.2
  unfold depth at a1 a2
  exact ⟨max N1 N2, by omega, by omega⟩

/-! Step 6: the limit. -/

/-- `x` has, for every `K`, at least `K` digits up to `4` and then a rest between `y` and `s`. -/
def Deep (x : ℝ) : Prop := ∀ K : ℕ, ∃ l, Valid l ∧ K ≤ l.length ∧ ∃ t ∈ Icc y s, x = img l t

lemma img_mem {l : List ℕ} (h : Valid l) {t : ℝ} (ht : t ∈ Icc y s) : img l t ∈ Icc y s := by
  induction l with
  | nil => exact ht
  | cons j l ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    obtain ⟨j1, j4⟩ := h j (by simp)
    have j1' : (1:ℝ) ≤ j := by exact_mod_cast j1
    have j4' : (j:ℝ) ≤ 4 := by exact_mod_cast j4
    have := y_pos
    have fy := y_form
    have fs := s_form
    push_cast at fy fs
    rw [img_cons]
    constructor
    · nth_rw 1 [fy]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · nth_rw 1 [fs]; exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- Such a number lies in `F`. -/
lemma deep_F {x : ℝ} (h : Deep x) : x ∈ F := by
  refine sub_F (S := {x | Deep x}) (fun x hx => ?_) h
  have y0 := y_pos
  have s1 := s_lt
  have hx0 : x ∈ Icc y s := by
    obtain ⟨l, v, -, t, ht, rfl⟩ := hx 0
    exact img_mem v ht
  have head (K : ℕ) : ∃ (j : ℕ) (l : List ℕ), (1 ≤ j ∧ j ≤ 4) ∧ Valid l ∧ K ≤ l.length ∧
      ∃ t ∈ Icc y s, x = 1/(j + img l t) := by
    obtain ⟨l, v, len, t, ht, e⟩ := hx (K+1)
    cases l with
    | nil => simp at len
    | cons j l =>
      exact ⟨j, l, v j (by simp), fun i hi => v i (List.mem_cons_of_mem _ hi),
        by simpa using len, t, ht, e⟩
  obtain ⟨j, l, ⟨j1, j4⟩, v, -, t, ht, e⟩ := head 0
  refine ⟨by linarith [hx0.1], by linarith [hx0.2], j, j1, j4, img l t, fun K => ?_, e⟩
  obtain ⟨j', l', -, v', len', t', ht', e'⟩ := head K
  refine ⟨l', v', len', t', ht', ?_⟩
  -- the digit is the greatest integer below `1/x`, so it is the same one
  have m := img_mem v ht
  have m' := img_mem v' ht'
  have E : (j:ℝ) + img l t = j' + img l' t' := by
    have k := congrArg (fun w => 1/w) (e.symm.trans e')
    simpa only [one_div_one_div] using k
  have J : j = j' := by
    have h1 : (j:ℝ) < j' + 1 := by linarith [m.1, m'.2]
    have h2 : (j':ℝ) < j + 1 := by linarith [m.2, m'.1]
    have h1' : j < j' + 1 := by exact_mod_cast h1
    have h2' : j' < j + 1 := by exact_mod_cast h2
    omega
  subst J
  linarith

/-- A point of the interval of `A` has the digits of `A`. -/
lemma has_digits {A : St} (h : Ok A) {x : ℝ} (hx : x ∈ I A) : ∃ t ∈ Icc y s, x = img A.1 t := by
  obtain ⟨o1, o2, o3, o4⟩ := order h.2
  obtain ⟨p, p', q, q', δ, h1, h0, -, -, -, -, -, e⟩ := moebius h.1
  have y0 := y_pos
  have sub : uIcc y (d (A.2+1)) ⊆ Icc y s := by
    rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl o4
  have co : ContinuousOn (img A.1) (uIcc y (d (A.2+1))) := by
    have : ContinuousOn (fun t => (p + p' * t)/(q + q' * t)) (uIcc y (d (A.2+1))) := by
      refine ContinuousOn.div (f := fun t => p + p' * t) (g := fun t => q + q' * t)
        (by fun_prop) (by fun_prop) ?_
      intro t ht
      have := (sub ht).1
      have : 0 ≤ t := by linarith
      positivity
    exact this.congr fun t ht => e t (by linarith [(sub ht).1])
  obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc co hx
  exact ⟨t, sub ht, rfl⟩

/-- Nested intervals have a common point. -/
lemma common {A : ℕ → St} (h : ∀ n, I (A (n+1)) ⊆ I (A n)) : ∃ x, ∀ n, x ∈ I (A n) := by
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => I (A n)) h (fun n => nonempty_uIcc) isCompact_uIcc (fun n => isClosed_Icc)
  exact ⟨x, mem_iInter.mp hx⟩

/-- Every number from `2y` to `2s` is a sum of two elements of `F`. -/
theorem is_sum {z : ℝ} (hz : 2*y ≤ z ∧ z ≤ 2*s) : ∃ x ∈ F, ∃ x' ∈ F, z = x + x' := by
  obtain ⟨S, h⟩ := sequences hz
  obtain ⟨x, hx⟩ := common (A := fun n => (S n).1) fun n => by
    rcases (h n).2 with ⟨-, c, -⟩ | ⟨-, -, e⟩
    · exact (c.facts (h n).1.1.1).2.1
    · exact (congrArg I e).subset
  obtain ⟨x', hx'⟩ := common (A := fun n => (S n).2) fun n => by
    rcases (h n).2 with ⟨-, -, e⟩ | ⟨-, c, -⟩
    · exact (congrArg I e).subset
    · exact (c.facts (h n).1.1.2).2.1
  refine ⟨x, deep_F fun K => ?_, x', deep_F fun K => ?_, ?_⟩
  · obtain ⟨n, h1, -⟩ := deep h K
    exact ⟨_, (h n).1.1.1.1, h1, has_digits (h n).1.1.1 (hx n)⟩
  · obtain ⟨n, -, h2⟩ := deep h K
    exact ⟨_, (h n).1.1.2.1, h2, has_digits (h n).1.1.2 (hx' n)⟩
  · -- `z` and `x + x'` both lie in `A_n + B_n`
    have near (K : ℕ) : |z - (x + x')| ≤ 2 * (1/((K:ℝ)+1)) := by
      obtain ⟨n, h1, h2⟩ := deep h (K+1)
      obtain ⟨⟨oA, oB⟩, ⟨u, hu, v, hv, e⟩, -, -⟩ := (h n).1
      have l1 := len_le oA (by omega) h1
      have l2 := len_le oB (by omega) h2
      have d1 : |u - x| ≤ len (S n).1 := abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc (hx n) hu)
      have d2 : |v - x'| ≤ len (S n).2 :=
        abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc (hx' n) hv)
      push_cast at l1 l2
      simp only at e
      rw [← e, show u + v - (x + x') = (u - x) + (v - x') by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have lim : Tendsto (fun K : ℕ => 2 * (1/((K:ℝ)+1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' lim near))

/-- nt.good-fractions.hall.proof. The sums of two elements of `F` are the numbers from `√2-1` to
`4(√2-1)`. This interval is longer than `1`, and every real number is the sum of an integer and two
elements of `F`. -/
theorem hall :
    {z | ∃ x ∈ F, ∃ x' ∈ F, z = x + x'} = Icc (√2 - 1) (4*(√2 - 1)) ∧
    1 < 4*(√2 - 1) - (√2 - 1) ∧
    ∀ r : ℝ, ∃ n : ℤ, ∃ x ∈ F, ∃ x' ∈ F, r = n + (x + x') := by
  have e1 : √2 - 1 = 2*y := by unfold y; ring
  have e2 : 4*(√2 - 1) = 2*s := by unfold s; ring
  have w : 1 < 4*(√2 - 1) - (√2 - 1) := by have := root_box; linarith
  refine ⟨?_, w, fun r => ?_⟩
  · rw [e1] at *
    rw [show 4*(2*y) = 2*s by rw [← e1, e2]]
    ext z
    constructor
    · rintro ⟨x, hx, x', hx', rfl⟩
      have := between hx
      have := between hx'
      constructor <;> linarith
    · exact is_sum
  · have f1 := Int.floor_le (r - 2*y)
    have f2 := Int.lt_floor_add_one (r - 2*y)
    obtain ⟨x, hx, x', hx', e⟩ := is_sum (z := r - ⌊r - 2*y⌋) ⟨by linarith, by linarith⟩
    exact ⟨⌊r - 2*y⌋, x, hx, x', hx', by linarith⟩

/-- The first step: the smallest and the largest element, their digits, and `4y² + 4y = 1`. -/
theorem ends : IsLeast F ((√2 - 1)/2) ∧ IsGreatest F (2*(√2 - 1)) ∧
    (∀ k, a ((√2 - 1)/2) (2*k+1) = 4 ∧ a ((√2 - 1)/2) (2*k+2) = 1 ∧
      a (2*(√2 - 1)) (2*k+1) = 1 ∧ a (2*(√2 - 1)) (2*k+2) = 4) ∧
    4*((√2 - 1)/2)^2 + 4*((√2 - 1)/2) = 1 := by
  refine ⟨⟨ends_mem.1, fun x h => (between h).1⟩, ⟨ends_mem.2, fun x h => (between h).2⟩,
    ends_digits, ?_⟩
  linear_combination Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

end
end Arche.Lessons.Next.N5GoodFractions.Hall
