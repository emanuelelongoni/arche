import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

namespace Arche.Lessons.TropicalGeometry.Eigenvalue

open Finset

variable {n : ℕ}

/-- All steps of the sequence `p 0, p 1, …, p k` have finite entries. -/
def Steps (A : Fin n → Fin n → WithTop ℝ) (p : ℕ → Fin n) (k : ℕ) : Prop :=
  ∀ t < k, A (p t) (p (t + 1)) ≠ ⊤

/-- `p 0, …, p k` is a path of the length `k ≥ 1` from `i` to `j`. -/
def IsPath (A : Fin n → Fin n → WithTop ℝ) (p : ℕ → Fin n) (k : ℕ) (i j : Fin n) : Prop :=
  1 ≤ k ∧ p 0 = i ∧ p k = j ∧ Steps A p k

/-- The weight of a path. (All entries along a path are finite; `untopD` reads them as reals.) -/
noncomputable def weight (A : Fin n → Fin n → WithTop ℝ) (p : ℕ → Fin n) (k : ℕ) : ℝ :=
  ∑ t ∈ range k, (A (p t) (p (t + 1))).untopD 0

variable {A : Fin n → Fin n → WithTop ℝ}

theorem weight_add (p : ℕ → Fin n) (a b : ℕ) :
    weight A p (a + b) = weight A p a + weight A (fun t => p (a + t)) b := sum_range_add _ _ _

theorem steps_add (p : ℕ → Fin n) (a b : ℕ) :
    Steps A p (a + b) ↔ Steps A p a ∧ Steps A (fun t => p (a + t)) b := by
  refine ⟨fun h => ⟨fun t ht => h t (by omega), fun t ht => h (a + t) (by omega)⟩, fun h t ht => ?_⟩
  by_cases hta : t < a
  · exact h.1 t hta
  · have := h.2 (t - a) (by omega)
    simpa only [show a + (t - a) = t by omega, show a + (t - a + 1) = t + 1 by omega] using this

theorem weight_congr {p q : ℕ → Fin n} {k : ℕ} (h : ∀ t ≤ k, p t = q t) :
    weight A p k = weight A q k := sum_congr rfl fun t ht => by
  have := mem_range.1 ht
  rw [h t (by omega), h (t + 1) (by omega)]

theorem steps_congr {p q : ℕ → Fin n} {k : ℕ} (h : ∀ t ≤ k, p t = q t) (hp : Steps A p k) :
    Steps A q k := fun t ht => by rw [← h t (by omega), ← h (t + 1) (by omega)]; exact hp t ht

/-- First `p` up to the time `a`, then `q`. -/
def splice (p : ℕ → Fin n) (a : ℕ) (q : ℕ → Fin n) (t : ℕ) : Fin n :=
  if t ≤ a then p t else q (t - a)

theorem splice_add {p q : ℕ → Fin n} {a : ℕ} (h : p a = q 0) (t : ℕ) :
    splice p a q (a + t) = q t := by
  rcases t with _ | t
  · simp [splice, h]
  · simp [splice]

theorem splice_path {p q : ℕ → Fin n} {a b : ℕ} (h : p a = q 0) (hp : Steps A p a)
    (hq : Steps A q b) : Steps A (splice p a q) (a + b) ∧
      weight A (splice p a q) (a + b) = weight A p a + weight A q b := by
  have h1 : ∀ t ≤ a, p t = splice p a q t := fun t ht => by simp [splice, ht]
  have h2 : (fun t => splice p a q (a + t)) = q := funext (splice_add h)
  rw [steps_add, weight_add, h2]
  exact ⟨⟨steps_congr h1 hp, hq⟩, by rw [weight_congr h1]⟩

/-- Leaving out the part between two equal places `p g = p h`: this part is a cycle, a path with the
same ends remains, and the weights add up. -/
theorem cut {p : ℕ → Fin n} {k g h : ℕ} (hp : Steps A p k) (hg : 1 ≤ g) (hgh : g < h) (hk : h ≤ k)
    (e : p g = p h) : ∃ q r : ℕ → Fin n,
      IsPath A q (h - g) (p g) (p g) ∧ IsPath A r (k - (h - g)) (p 0) (p k) ∧
        weight A p k = weight A q (h - g) + weight A r (k - (h - g)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgh
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e1 : g + d + 1 - g = d + 1 := by omega
  have e2 : g + d + 1 + l - (d + 1) = g + l := by omega
  have e3 : g + d + 1 + l = g + (d + 1 + l) := by omega
  rw [e1, e2]
  rw [e3, steps_add, steps_add] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have e4 : p g = (fun t => p (g + (d + 1 + t))) 0 := by simpa [add_assoc] using e
  obtain ⟨s1, s2⟩ := splice_path e4 h1 h3
  refine ⟨fun t => p (g + t), splice p g (fun t => p (g + (d + 1 + t))),
    ⟨by omega, rfl, e.symm, h2⟩, ⟨by omega, by simp [splice], ?_, s1⟩, ?_⟩
  · rw [splice_add e4, e3]
  · rw [s2, e3, weight_add, weight_add]; ring

/-- Among more than `n` places two are equal. -/
theorem repeated (p : ℕ → Fin n) {k : ℕ} (hk : n < k) :
    ∃ g h, 1 ≤ g ∧ g < h ∧ h ≤ k ∧ p g = p h := by
  obtain ⟨g, hg, h, hh, hne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Icc 1 k) (t := (univ : Finset (Fin n))) (by simpa using hk) (f := p) fun _ _ => mem_univ _
  have hg := mem_Icc.1 hg
  have hh := mem_Icc.1 hh
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact ⟨g, h, hg.1, h', hh.2, e⟩
  · exact ⟨h, g, hh.1, h', hg.2, e.symm⟩

/-- There are finitely many pairs of a length `≤ n` and a weight. -/
theorem finite_short (A : Fin n → Fin n → WithTop ℝ) :
    {w : ℕ × ℝ | ∃ p : ℕ → Fin n, w.1 ≤ n ∧ w.2 = weight A p w.1}.Finite := by
  refine (Set.finite_range fun f : Fin (n + 1) × (Fin (n + 1) → Fin n) =>
    ((f.1 : ℕ), weight A (fun t => f.2 ⟨min t n, by omega⟩) f.1)).subset ?_
  rintro ⟨k, w⟩ ⟨p, hk, hw⟩
  simp only at hk hw
  refine ⟨(⟨k, by omega⟩, fun t => p t), Prod.ext rfl ?_⟩
  rw [hw]
  change weight A (fun t => p (min t n)) k = weight A p k
  exact weight_congr fun t ht => congrArg p (min_eq_left (ht.trans hk))

/-- The means of all cycles. -/
def means (A : Fin n → Fin n → WithTop ℝ) : Set ℝ :=
  {m | ∃ p k i, IsPath A p k i i ∧ m = weight A p k / k}

/-- Every pair `i, j` is joined by a path. -/
def Irreducible (A : Fin n → Fin n → WithTop ℝ) : Prop := ∀ i j, ∃ p k, IsPath A p k i j

/-- The places `p 1, …, p k` are different. -/
def Simple (p : ℕ → Fin n) (k : ℕ) : Prop := ∀ g h, 1 ≤ g → g < h → h ≤ k → p g ≠ p h

/-- Step 1. There is a smallest mean of a cycle. -/
theorem smallest_mean (hn : 0 < n) (hA : Irreducible A) : ∃ l, IsLeast (means A) l := by
  classical
  have simple_le : ∀ p k, Simple (n := n) p k → k ≤ n := fun p k hs => by
    by_contra hk
    obtain ⟨g, h, h1, h2, h3, e⟩ := repeated p (not_le.1 hk)
    exact hs g h h1 h2 h3 e
  -- the means of the simple cycles
  let S : Set ℝ := {m | ∃ p k i, IsPath A p k i i ∧ Simple p k ∧ m = weight A p k / k}
  have fin : S.Finite := by
    refine ((finite_short A).image fun w => w.2 / (w.1 : ℝ)).subset ?_
    rintro m ⟨p, k, i, -, hs, rfl⟩
    exact ⟨(k, weight A p k), ⟨p, simple_le p k hs, rfl⟩, rfl⟩
  have ne : S.Nonempty := by
    -- a cycle of the least length is simple
    have ex : ∃ k, ∃ p i, IsPath A p k i i := by
      obtain ⟨p, k, h⟩ := hA ⟨0, hn⟩ ⟨0, hn⟩
      exact ⟨k, p, _, h⟩
    obtain ⟨p, i, hp⟩ := Nat.find_spec ex
    refine ⟨_, p, _, i, hp, fun g h h1 h2 h3 e => ?_, rfl⟩
    obtain ⟨q, -, hq, -⟩ := cut hp.2.2.2 h1 h2 h3 e
    exact Nat.find_min ex (by omega) ⟨q, _, hq⟩
  obtain ⟨l, hl, hmin⟩ := Set.exists_min_image S id fin ne
  -- every cycle has at least the mean `l`, by induction on its length
  have all : ∀ k, ∀ p i, IsPath A p k i i → l * k ≤ weight A p k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro p i hp
      have hk : (0 : ℝ) < k := by exact_mod_cast hp.1
      by_cases hs : Simple p k
      · exact (le_div_iff₀ hk).1 (hmin _ ⟨p, k, i, hp, hs, rfl⟩)
      · unfold Simple at hs
        push Not at hs
        obtain ⟨g, h, h1, h2, h3, e⟩ := hs
        obtain ⟨q, r, hq, hr, hw⟩ := cut hp.2.2.2 h1 h2 h3 e
        rw [hp.2.1, hp.2.2.1] at hr
        have w1 := ih _ (by omega) q _ hq
        have w2 := ih _ (by omega) r _ hr
        have : ((h - g : ℕ) : ℝ) + ((k - (h - g) : ℕ) : ℝ) = k := by
          rw [← Nat.cast_add]; congr 1; omega
        rw [hw, ← this, mul_add]
        exact add_le_add w1 w2
  obtain ⟨p, k, i, hp, -, e⟩ := hl
  refine ⟨l, ⟨p, k, i, hp, e⟩, ?_⟩
  rintro m ⟨p, k, i, hp, rfl⟩
  exact (le_div_iff₀ (by exact_mod_cast hp.1)).2 (all k p i hp)

/-- Step 2. If no cycle has a negative weight, there is a smallest weight of a path from `i` to
`c`. -/
theorem shortest (hA : Irreducible A) (h0 : ∀ p k i, IsPath A p k i i → 0 ≤ weight A p k)
    (i c : Fin n) : ∃ x, IsLeast {w | ∃ p k, IsPath A p k i c ∧ w = weight A p k} x := by
  let S : Set ℝ := {w | ∃ p k, IsPath A p k i c ∧ k ≤ n ∧ w = weight A p k}
  have short : ∀ k, ∀ p, IsPath A p k i c → ∃ w ∈ S, w ≤ weight A p k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro p hp
      by_cases hk : k ≤ n
      · exact ⟨_, ⟨p, k, hp, hk, rfl⟩, le_rfl⟩
      · obtain ⟨g, h, h1, h2, h3, e⟩ := repeated p (not_le.1 hk)
        obtain ⟨q, r, hq, hr, hw⟩ := cut hp.2.2.2 h1 h2 h3 e
        rw [hp.2.1, hp.2.2.1] at hr
        obtain ⟨w, hw1, hw2⟩ := ih _ (by omega) r hr
        exact ⟨w, hw1, by linarith [h0 q _ _ hq]⟩
  have fin : S.Finite := by
    refine ((finite_short A).image Prod.snd).subset ?_
    rintro w ⟨p, k, -, hk, rfl⟩
    exact ⟨(k, weight A p k), ⟨p, hk, rfl⟩, rfl⟩
  obtain ⟨p, k, hp⟩ := hA i c
  obtain ⟨w, hw, -⟩ := short k p hp
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image S id fin ⟨w, hw⟩
  obtain ⟨q, m, hq, -, e⟩ := hx
  refine ⟨x, ⟨q, m, hq, e⟩, ?_⟩
  rintro _ ⟨p, k, hp, rfl⟩
  obtain ⟨w, hw, hle⟩ := short k p hp
  exact (hmin w hw).trans hle

theorem coe_entry {i j : Fin n} (h : A i j ≠ ⊤) :
    A i j = (((A i j).untopD 0 : ℝ) : WithTop ℝ) := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h
  rw [← hr]; rfl

/-- Step 3 for `λ = 0`. -/
theorem vector_zero (hA : Irreducible A) (h0 : ∀ p k i, IsPath A p k i i → 0 ≤ weight A p k)
    {c : Fin n} {z : ℕ → Fin n} {m : ℕ} (hz : IsPath A z m c c) (hz0 : weight A z m = 0) :
    ∃ x : Fin n → ℝ, ∀ i, univ.inf (fun j => A i j + (x j : WithTop ℝ)) = (x i : WithTop ℝ) := by
  choose x hx using fun i => shortest hA h0 i c
  refine ⟨x, fun i => le_antisymm ?_ (Finset.le_inf fun j _ => ?_)⟩
  · -- a path of a length of at least 2 with the weight `x i`
    obtain ⟨p, k, hk, hp, hw⟩ : ∃ p k, 2 ≤ k ∧ IsPath A p k i c ∧ x i = weight A p k := by
      obtain ⟨p, k, hp, hw⟩ := (hx i).1
      rcases hp.1.eq_or_lt with h1 | h1
      · obtain ⟨s1, s2⟩ := splice_path (hp.2.2.1.trans hz.2.1.symm) hp.2.2.2 hz.2.2.2
        have := hz.1
        refine ⟨splice p k z, k + m, by omega, ⟨by omega, ?_, ?_, s1⟩, by rw [s2, hz0, add_zero, hw]⟩
        · simp [splice, hp.2.1]
        · rw [splice_add (hp.2.2.1.trans hz.2.1.symm), hz.2.2.1]
      · exact ⟨p, k, h1, hp, hw⟩
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
    have hs := (steps_add p 1 l).1 hp.2.2.2
    have h1 : A i (p 1) ≠ ⊤ := by simpa [hp.2.1] using hs.1 0 one_pos
    have h2 : x (p 1) ≤ weight A (fun t => p (1 + t)) l :=
      (hx (p 1)).2 ⟨_, l, ⟨by omega, rfl, hp.2.2.1, hs.2⟩, rfl⟩
    have h3 : x i = (A i (p 1)).untopD 0 + weight A (fun t => p (1 + t)) l := by
      rw [hw, weight_add]; simp [weight, hp.2.1]
    refine (Finset.inf_le (mem_univ (p 1))).trans ?_
    rw [coe_entry h1, ← WithTop.coe_add, WithTop.coe_le_coe]
    linarith
  · by_cases h : A i j = ⊤
    · simp [h]
    · -- first the step from `i` to `j`, then a shortest path
      obtain ⟨p, k, hp, hw⟩ := (hx j).1
      let e : ℕ → Fin n := fun t => if t = 0 then i else j
      have he : Steps A e 1 := fun t ht => by
        obtain rfl : t = 0 := by omega
        simpa [e] using h
      have hj : e 1 = p 0 := by simp [e, hp.2.1]
      obtain ⟨s1, s2⟩ := splice_path hj he hp.2.2.2
      have h1 : x i ≤ weight A (splice e 1 p) (1 + k) :=
        (hx i).2 ⟨_, 1 + k, ⟨by omega, by simp [splice, e], by rw [splice_add hj, hp.2.2.1], s1⟩, rfl⟩
      have h2 : weight A e 1 = (A i j).untopD 0 := by simp [weight, e]
      rw [coe_entry h, ← WithTop.coe_add, WithTop.coe_le_coe]
      linarith

/-- Step 3. An eigenvector, after `l` is subtracted from all entries. -/
theorem vector (hA : Irreducible A) {l : ℝ} (hl : IsLeast (means A) l) :
    ∃ x : Fin n → ℝ, ∀ i, univ.inf (fun j => A i j + (x j : WithTop ℝ)) =
      ((l + x i : ℝ) : WithTop ℝ) := by
  let B : Fin n → Fin n → WithTop ℝ := fun i j => A i j + ((-l : ℝ) : WithTop ℝ)
  have hB : ∀ i j, B i j ≠ ⊤ ↔ A i j ≠ ⊤ := fun i j => by simp [B]
  have hs : ∀ p k, Steps B p k ↔ Steps A p k := fun p k => forall₂_congr fun t _ => hB _ _
  have hp : ∀ p k i j, IsPath B p k i j ↔ IsPath A p k i j := fun p k i j => by
    simp only [IsPath, hs]
  have hw : ∀ p k, Steps A p k → weight B p k = weight A p k - l * k := fun p k h => by
    have : ∀ t ∈ range k, (B (p t) (p (t + 1))).untopD 0 =
        (A (p t) (p (t + 1))).untopD 0 - l := fun t ht => by
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (h t (mem_range.1 ht))
      simp only [B, ← hr, ← WithTop.coe_add, WithTop.untopD_coe]
      ring
    rw [weight, sum_congr rfl this, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, weight]
    ring
  obtain ⟨z, m, c, hz, e⟩ := hl.1
  have hm : (0 : ℝ) < m := by exact_mod_cast hz.1
  obtain ⟨x, hx⟩ := vector_zero (A := B) (fun i j => by simpa only [hp] using hA i j)
    (fun p k i h => by
      have h := (hp _ _ _ _).1 h
      rw [hw p k h.2.2.2, sub_nonneg]
      exact (le_div_iff₀ (by exact_mod_cast h.1)).1 (hl.2 ⟨p, k, i, h, rfl⟩))
    ((hp _ _ _ _).2 hz) (by rw [hw _ _ hz.2.2.2, e]; field_simp; ring)
  refine ⟨x, fun i => le_antisymm ?_ (Finset.le_inf fun j _ => ?_)⟩
  · obtain ⟨j, -, hj⟩ := exists_mem_eq_inf univ ⟨i, mem_univ i⟩ (fun j => B i j + (x j : WithTop ℝ))
    rw [hx] at hj
    refine (Finset.inf_le (mem_univ j)).trans (le_of_eq ?_)
    have ha : A i j ≠ ⊤ := fun h => by simp [B, h] at hj
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 ha
    simp only [B, ← hr] at hj ⊢
    norm_cast at hj ⊢
    linarith
  · have h := (hx i).symm.le.trans (Finset.inf_le (mem_univ j))
    by_cases ha : A i j = ⊤
    · simp [ha]
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 ha
      simp only [B, ← hr] at h ⊢
      norm_cast at h ⊢
      linarith

/-- Step 4. There is only one eigenvalue, and the entries of an eigenvector are real. -/
theorem unique (hn : 0 < n) (hA : Irreducible A) {l : ℝ} (hl : IsLeast (means A) l) (μ : ℝ)
    (x : Fin n → WithTop ℝ) (hx : ∃ j, x j ≠ ⊤)
    (h : ∀ i, univ.inf (fun j => A i j + x j) = (μ : WithTop ℝ) + x i) :
    μ = l ∧ ∀ i, x i ≠ ⊤ := by
  have le : ∀ i j, (μ : WithTop ℝ) + x i ≤ A i j + x j := fun i j =>
    (h i).symm.le.trans (Finset.inf_le (mem_univ j))
  have back : ∀ i j, A i j ≠ ⊤ → x j ≠ ⊤ → x i ≠ ⊤ := fun i j h1 h2 h3 => by
    have := le i j
    rw [h3, WithTop.add_top, top_le_iff, WithTop.add_eq_top] at this
    exact this.elim h1 h2
  have real : ∀ i, x i ≠ ⊤ := by
    intro i
    obtain ⟨j, hj⟩ := hx
    obtain ⟨p, k, -, rfl, rfl, hs⟩ := hA i j
    have : ∀ t ≤ k, x (p (k - t)) ≠ ⊤ := by
      intro t
      induction t with
      | zero => exact fun _ => hj
      | succ t ih =>
        intro ht
        refine back _ _ (hs (k - (t + 1)) (by omega)) ?_
        rw [show k - (t + 1) + 1 = k - t by omega]
        exact ih (by omega)
    simpa using this k le_rfl
  refine ⟨?_, real⟩
  choose y hy using fun i => WithTop.ne_top_iff_exists.1 (real i)
  simp only [← hy] at h le
  -- adding the inequalities along a path, the `y` cancel
  have along : ∀ p k, Steps A p k → k * μ + y (p 0) ≤ weight A p k + y (p k) := by
    intro p k
    induction k with
    | zero => intro _; simp [weight]
    | succ k ih =>
      intro hs
      have h1 := ih fun t ht => hs t (by omega)
      have h2 := le (p k) (p (k + 1))
      rw [coe_entry (hs k (by omega)), ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at h2
      have h3 : weight A p (k + 1) = weight A p k + (A (p k) (p (k + 1))).untopD 0 :=
        sum_range_succ _ _
      rw [h3]; push_cast; linarith
  refine le_antisymm ?_ ?_
  · obtain ⟨p, k, i, hp, rfl⟩ := hl.1
    have := along p k hp.2.2.2
    rw [hp.2.1, hp.2.2.1] at this
    exact (le_div_iff₀ (by exact_mod_cast hp.1)).2 (by linarith)
  · -- follow the choices `φ` until an element comes back
    have ch : ∀ i, ∃ j, ((μ + y i : ℝ) : WithTop ℝ) = A i j + (y j : WithTop ℝ) := fun i => by
      obtain ⟨j, -, hj⟩ := exists_mem_eq_inf univ ⟨i, mem_univ i⟩
        (fun j => A i j + (y j : WithTop ℝ))
      exact ⟨j, by rw [WithTop.coe_add, ← h i, hj]⟩
    choose φ hφ using ch
    have fin : ∀ i, A i (φ i) ≠ ⊤ := fun i e => by simpa [e] using hφ i
    have eq : ∀ i, μ + y i = (A i (φ i)).untopD 0 + y (φ i) := fun i => by
      have := hφ i
      rwa [coe_entry (fin i), ← WithTop.coe_add, WithTop.coe_inj] at this
    let s : ℕ → Fin n := fun t => φ^[t] ⟨0, hn⟩
    have hs : ∀ t, s (t + 1) = φ (s t) := fun t => Function.iterate_succ_apply' _ _ _
    obtain ⟨g, k', -, hgh, -, e⟩ := repeated s (Nat.lt_succ_self n)
    have sum : ∀ k, k * μ + y (s g) = weight A (fun t => s (g + t)) k + y (s (g + k)) := by
      intro k
      induction k with
      | zero => simp [weight]
      | succ k ih =>
        have h1 := eq (s (g + k))
        have h3 : weight A (fun t => s (g + t)) (k + 1) = weight A (fun t => s (g + t)) k +
            (A (s (g + k)) (φ (s (g + k)))).untopD 0 := by
          rw [← hs]; exact sum_range_succ _ _
        rw [h3, show g + (k + 1) = g + k + 1 by omega, hs]; push_cast; linarith
    have h1 := sum (k' - g)
    rw [show g + (k' - g) = k' by omega, ← e] at h1
    have pos : (0 : ℝ) < (k' - g : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hgh
    refine hl.2 ⟨fun t => s (g + t), k' - g, s g, ⟨by omega, rfl, ?_, fun t _ => ?_⟩, ?_⟩
    · simp only; rw [show g + (k' - g) = k' by omega, ← e]
    · have := fin (s (g + t))
      rwa [← hs] at this
    · rw [eq_div_iff pos.ne']; linarith

/-- geo.tropical.eigenvalue.proof. For an irreducible matrix over `ℝ ∪ {∞}` with `n ≥ 1` rows:
(a) there is a smallest mean `λ` of a cycle; (b) `λ` has a real eigenvector; (c) it is the only
eigenvalue, and the eigenvectors are real. -/
theorem eigenvalue (hn : 1 ≤ n) (A : Fin n → Fin n → WithTop ℝ) (hA : Irreducible A) :
    ∃ l : ℝ, IsLeast (means A) l ∧
      (∃ x : Fin n → ℝ, ∀ i, univ.inf (fun j => A i j + (x j : WithTop ℝ)) =
        (l : WithTop ℝ) + x i) ∧
      ∀ (μ : ℝ) (x : Fin n → WithTop ℝ), (∃ j, x j ≠ ⊤) →
        (∀ i, univ.inf (fun j => A i j + x j) = (μ : WithTop ℝ) + x i) →
        μ = l ∧ ∀ i, x i ≠ ⊤ := by
  obtain ⟨l, hl⟩ := smallest_mean hn hA
  obtain ⟨x, hx⟩ := vector hA hl
  exact ⟨l, hl, ⟨x, fun i => by rw [hx, WithTop.coe_add]⟩, unique hn hA hl⟩

end Arche.Lessons.TropicalGeometry.Eigenvalue
