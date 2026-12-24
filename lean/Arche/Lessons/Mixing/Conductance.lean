import Arche.Lessons.Mixing.Eigenvalues
import Arche.Lessons.GraphSpectra.Cheeger

/-! Cheeger's inequality for reversible chains. The interval functions `strip` of the graph case
are reused for the integral over all levels. -/

open Matrix Finset MeasureTheory
open Arche.Lessons.Positive.Stationary Arche.Lessons.MarkovChains.Reversible
open Arche.Lessons.Mixing.Shared Arche.Lessons.Mixing.Eigenvalues
open Arche.Lessons.GraphSpectra.Cheeger (strip finiteStrip lengthStrip)
noncomputable section
namespace Arche.Lessons.Mixing.Conductance
variable {S : Type} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} {p : S → ℝ}

/-- `Q(A)`: the probability to be in `A` and to leave `A` in the next step. -/
def flow (P : Matrix S S ℝ) (p : S → ℝ) (A : Finset S) : ℝ := ∑ x ∈ A, ∑ y ∈ Aᶜ, p x * P x y

/-- The quotients whose minimum is the conductance. -/
def ratios (P : Matrix S S ℝ) (p : S → ℝ) : Set ℝ :=
  {r | ∃ A : Finset S, A.Nonempty ∧ event p A ≤ 1 / 2 ∧ r = flow P p A / event p A}

/-- The conductance; `isLeast` below says that it is a minimum. -/
def conductance (P : Matrix S S ℝ) (p : S → ℝ) : ℝ := sInf (ratios P p)

omit [DecidableEq S] in
lemma event_pos (h : Rev P p) {A : Finset S} (hA : A.Nonempty) : 0 < event p A :=
  sum_pos (fun x _ => h.pos x) hA

lemma isLeast (h : Rev P p) (n2 : 2 ≤ Fintype.card S) : IsLeast (ratios P p) (conductance P p) := by
  have fin : (ratios P p).Finite := by
    refine (Set.finite_range fun A : Finset S => flow P p A / event p A).subset ?_
    rintro _ ⟨A, _, _, rfl⟩
    exact ⟨A, rfl⟩
  have ne : (ratios P p).Nonempty := by
    have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp n2
    obtain ⟨x, y, hxy⟩ := exists_pair_ne S
    have two : p x + p y ≤ 1 := by
      rw [← h.one, ← sum_pair hxy]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => (h.pos z).le
    rcases le_total (p x) (p y) with c | c
    · exact ⟨_, {x}, singleton_nonempty x, by simp [event]; linarith, rfl⟩
    · exact ⟨_, {y}, singleton_nonempty y, by simp [event]; linarith, rfl⟩
  exact fin.isCompact.isLeast_sInf ne

lemma flow_nonneg (h : Rev P p) (A : Finset S) : 0 ≤ flow P p A :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (h.pos x).le (h.chain.1 x y)

lemma conductance_nonneg (h : Rev P p) (n2 : 2 ≤ Fintype.card S) : 0 ≤ conductance P p := by
  obtain ⟨A, hA, _, e⟩ := (isLeast h n2).1
  rw [e]
  exact div_nonneg (flow_nonneg h A) (event_pos h hA).le

/-- The energy of a function. -/
def energy (P : Matrix S S ℝ) (p : S → ℝ) (f : S → ℝ) : ℝ :=
  1 / 2 * ∑ x, ∑ y, p x * P x y * (f x - f y) ^ 2

omit [DecidableEq S] in
lemma sum_left {P : Matrix S S ℝ} (row : ∀ x, ∑ y, P x y = 1) (u : S → ℝ) :
    ∑ x, ∑ y, p x * P x y * u x = ∑ x, p x * u x := by
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul, ← mul_sum, row, mul_one]

omit [DecidableEq S] in
lemma sum_right (h : Rev P p) (u : S → ℝ) :
    ∑ x, ∑ y, p x * P x y * u y = ∑ x, p x * u x := by
  rw [sum_comm, ← sum_left h.chain.2 u]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [h.bal]

omit [DecidableEq S] in
/-- Step 1, the first claim. -/
lemma energy_eq (h : Rev P p) (f : S → ℝ) : energy P p f = innerW p f (f - P *ᵥ f) := by
  have cross : ∑ x, ∑ y, p x * P x y * (f x * f y) = innerW p f (P *ᵥ f) := by
    simp only [innerW, mulVec, dotProduct, mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have sq (x y) : p x * P x y * (f x - f y) ^ 2 =
      p x * P x y * f x ^ 2 + p x * P x y * f y ^ 2 - 2 * (p x * P x y * (f x * f y)) := by ring
  have a := sum_left (p := p) h.chain.2 (fun x => f x ^ 2)
  have b := sum_right h (fun x => f x ^ 2)
  have e : innerW p f (f - P *ᵥ f) = ∑ x, p x * f x ^ 2 - innerW p f (P *ᵥ f) := by
    simp only [innerW, Pi.sub_apply, mul_sub, sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun x _ => by ring
  simp only [energy, sq, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [a, b, cross, e]
  ring

/-- Step 1, the second claim: expansion in the eigenfunctions. -/
lemma gap (h : Rev P p) (B : Frame p P) (g : ℝ) (hg : ∀ j, j ≠ B.first → g ≤ 1 - B.l j)
    (f : S → ℝ) (z : innerW p f 1 = 0) : g * innerW p f f ≤ energy P p f := by
  let c := fun j => innerW p f (B.f j)
  have c0 : c B.first = 0 := by simp only [c, B.one, z]
  have ex : f = ∑ j, c j • B.f j := by
    funext x
    simpa [Finset.sum_apply] using B.expand f x
  -- `⟨f, u⟩ = ∑ c_j ⟨f_j, u⟩`
  have lin (u : S → ℝ) : innerW p f u = ∑ j, c j * innerW p (B.f j) u := by
    conv_lhs => rw [innerW]
    simp only [innerW, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    conv_lhs => rw [B.expand f x]
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun j _ => by simp only [c]; ring
  have norm : innerW p f f = ∑ j, c j ^ 2 := by
    rw [lin]
    exact sum_congr rfl fun j _ => by rw [swapW]; simp only [c]; ring
  have sym (u v : S → ℝ) : innerW p u (P *ᵥ v) = innerW p v (P *ᵥ u) := by
    simp only [innerW, mulVec, dotProduct, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
      linear_combination u x * v y * h.bal x y
  have act : innerW p f (P *ᵥ f) = ∑ j, B.l j * c j ^ 2 := by
    rw [lin]
    refine sum_congr rfl fun j _ => ?_
    rw [sym, B.eigen]
    have : innerW p f (B.l j • B.f j) = B.l j * c j := by
      simp only [innerW, c, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun x _ => by ring
    rw [this]; ring
  have sub : innerW p f (f - P *ᵥ f) = innerW p f f - innerW p f (P *ᵥ f) := by
    simp only [innerW, Pi.sub_apply, mul_sub, sum_sub_distrib]
  rw [energy_eq h, sub, act, norm, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases e : j = B.first
  · rw [e, c0]; simp
  · nlinarith [mul_le_mul_of_nonneg_right (hg j e) (sq_nonneg (c j))]

lemma flow_eq (P : Matrix S S ℝ) (p : S → ℝ) (A : Finset S) :
    flow P p A = ∑ x, ∑ y, p x * P x y * (if x ∈ A ∧ y ∉ A then 1 else 0) := by
  have e (A : Finset S) (F : S → ℝ) : ∑ x ∈ A, F x = ∑ x, if x ∈ A then F x else 0 := by simp
  rw [flow, e]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : x ∈ A
  · rw [ite_eq_left a, e]
    exact sum_congr rfl fun y _ => by by_cases b : y ∈ A <;> simp [a, b]
  · simp [a]

/-- Step 2: a set as a test function. -/
lemma set_test (h : Rev P p) (g : ℝ)
    (bound : ∀ f, innerW p f 1 = 0 → g * innerW p f f ≤ energy P p f)
    (A : Finset S) (hA : A.Nonempty) (half : event p A ≤ 1 / 2) (g0 : 0 ≤ g) :
    g ≤ 2 * (flow P p A / event p A) := by
  have ap := event_pos h hA
  let w := event p A
  let f : S → ℝ := fun x => if x ∈ A then 1 - w else -w
  have sA (a b : ℝ) : ∑ x, p x * (if x ∈ A then a else b) = w * a + (1 - w) * b := by
    have e (x) : p x * (if x ∈ A then a else b) = (if x ∈ A then p x else 0) * (a - b) + p x * b := by
      split_ifs <;> ring
    simp only [e, sum_add_distrib, ← sum_mul, h.one, sum_ite_mem, univ_inter]
    change w * (a - b) + 1 * b = _
    ring
  have z : innerW p f 1 = 0 := by
    have e : innerW p f 1 = ∑ x, p x * (if x ∈ A then 1 - w else -w) := by simp [innerW, f]
    rw [e, sA]; ring
  have n : innerW p f f = w * (1 - w) := by
    have e : innerW p f f = ∑ x, p x * (if x ∈ A then (1 - w) ^ 2 else w ^ 2) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [f]; split_ifs <;> ring
    rw [e, sA]; ring
  have en : energy P p f = flow P p A := by
    have e (x y) : p x * P x y * (f x - f y) ^ 2 =
        p x * P x y * (if x ∈ A ∧ y ∉ A then 1 else 0) +
          p y * P y x * (if y ∈ A ∧ x ∉ A then 1 else 0) := by
      rw [← h.bal x y]
      by_cases a : x ∈ A <;> by_cases b : y ∈ A <;> simp [f, a, b]
      ring
    simp only [energy, e, sum_add_distrib]
    rw [sum_comm (f := fun x y => p y * P y x * (if y ∈ A ∧ x ∉ A then (1 : ℝ) else 0)),
      ← flow_eq]
    ring
  have b := bound f z
  rw [n, en] at b
  rw [← mul_div_assoc, le_div_iff₀ ap]
  change g * w ≤ _
  have : g * (w / 2) ≤ g * (w * (1 - w)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [show w ≤ 1 / 2 from half, show 0 < w from ap]) g0
  linarith

/-- Step 3: the positive part of an eigenfunction. -/
lemma positive_part (h : Rev P p) (l : ℝ) (f : S → ℝ) (nf : f ≠ 0) (z : innerW p f 1 = 0)
    (ef : P *ᵥ f = l • f) :
    ∃ g : S → ℝ, (∀ x, 0 ≤ g x) ∧ 0 < innerW p g g ∧
      event p (univ.filter fun x => 0 < g x) ≤ 1 / 2 ∧
      energy P p g ≤ (1 - l) * innerW p g g := by
  obtain ⟨u, nu, zu, eu, small⟩ : ∃ u : S → ℝ, u ≠ 0 ∧ innerW p u 1 = 0 ∧ P *ᵥ u = l • u ∧
      event p (univ.filter fun x => 0 < u x) ≤ 1 / 2 := by
    by_cases c : event p (univ.filter fun x => 0 < f x) ≤ 1 / 2
    · exact ⟨f, nf, z, ef, c⟩
    refine ⟨-f, by simpa using nf, by simpa [innerW] using z, by simp [mulVec_neg, ef], ?_⟩
    have dis : Disjoint (univ.filter fun x => 0 < f x) (univ.filter fun x => 0 < (-f) x) := by
      simp only [Finset.disjoint_left, mem_filter, mem_univ, true_and, Pi.neg_apply]
      intros; linarith
    have s : event p (univ.filter fun x => 0 < f x) + event p (univ.filter fun x => 0 < (-f) x) ≤ 1 := by
      rw [event, event, ← sum_union dis, ← h.one]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => (h.pos x).le
    linarith
  have ex : ∃ x, 0 < u x := by
    by_contra! c
    refine nu (funext fun x => ?_)
    have t := (sum_eq_zero_iff_of_nonpos (s := univ) (f := fun x => p x * u x * (1 : S → ℝ) x)
      fun x _ => by simpa using mul_nonpos_of_nonneg_of_nonpos (h.pos x).le (c x)).mp zu x (mem_univ x)
    simpa [(h.pos x).ne'] using t
  obtain ⟨x, hx⟩ := ex
  let g : S → ℝ := fun x => max (u x) 0
  have g0 (x) : 0 ≤ g x := le_max_right _ _
  refine ⟨g, g0, ?_, by simpa [g] using small, ?_⟩
  · refine sum_pos' (fun y _ => mul_nonneg (mul_nonneg (h.pos y).le (g0 y)) (g0 y)) ⟨x, mem_univ x, ?_⟩
    have : 0 < g x := lt_max_of_lt_left hx
    exact mul_pos (mul_pos (h.pos x) this) this
  · rw [energy_eq h, innerW, innerW, mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases c : 0 < u x
    · have gx : g x = u x := max_eq_left c.le
      have up : (P *ᵥ u) x ≤ (P *ᵥ g) x :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (h.chain.1 x y)
      rw [eu, Pi.smul_apply, smul_eq_mul] at up
      rw [Pi.sub_apply]
      have : g x - (P *ᵥ g) x ≤ (1 - l) * g x := by rw [gx]; linarith
      calc p x * g x * (g x - (P *ᵥ g) x) ≤ p x * g x * ((1 - l) * g x) :=
            mul_le_mul_of_nonneg_left this (mul_nonneg (h.pos x).le (g0 x))
        _ = _ := by ring
    · have gx : g x = 0 := max_eq_right (not_lt.mp c)
      simp [gx]

lemma integral_strip (a b : ℝ) : ∫ t, strip a b t = max (b - a) 0 := by
  rcases le_total a b with h | h
  · rw [lengthStrip _ _ h, max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith)]
    simp [strip, Set.Ico_eq_empty (not_lt.mpr h)]

/-- Step 4: all levels. -/
lemma levels (h : Rev P p) (c : ℝ)
    (hc : ∀ A : Finset S, A.Nonempty → event p A ≤ 1 / 2 → c * event p A ≤ flow P p A)
    (g : S → ℝ) (small : event p (univ.filter fun x => 0 < g x) ≤ 1 / 2) (g0 : ∀ x, 0 ≤ g x) :
    c * innerW p g g ≤ 1 / 2 * ∑ x, ∑ y, p x * P x y * |g x ^ 2 - g y ^ 2| := by
  -- the inequality of the sets `A_s = {g² > s}`
  have cut (s : ℝ) : c * ∑ x, p x * strip 0 (g x ^ 2) s ≤
      ∑ x, ∑ y, p x * P x y * strip (g y ^ 2) (g x ^ 2) s := by
    by_cases hs : 0 ≤ s
    · let A := univ.filter fun x => s < g x ^ 2
      have l : ∑ x, p x * strip 0 (g x ^ 2) s = event p A := by
        simp [strip, Set.indicator, hs, event, A, sum_filter]
      have r : ∑ x, ∑ y, p x * P x y * strip (g y ^ 2) (g x ^ 2) s = flow P p A := by
        rw [flow_eq]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        simp [strip, Set.indicator, A, and_comm]
      rw [l, r]
      by_cases ne : A.Nonempty
      · refine hc A ne (le_trans ?_ small)
        refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => (h.pos x).le
        have : s < g x ^ 2 := (mem_filter.mp hx).2
        refine mem_filter.mpr ⟨mem_univ x, lt_of_le_of_ne (g0 x) fun e => ?_⟩
        rw [← e] at this; norm_num at this; linarith
      · rw [not_nonempty_iff_eq_empty.mp ne]; simp [event, flow]
    · have a (x) : strip 0 (g x ^ 2) s = 0 := by simp [strip, hs]
      simp only [a, mul_zero, sum_const_zero]
      exact sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg
        (mul_nonneg (h.pos x).le (h.chain.1 x y)) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have i1 : Integrable fun s => ∑ x, p x * strip 0 (g x ^ 2) s :=
    integrable_finsetSum _ fun x _ => (finiteStrip _ _).const_mul _
  have i2 (x) : Integrable fun s => ∑ y, p x * P x y * strip (g y ^ 2) (g x ^ 2) s :=
    integrable_finsetSum _ fun y _ => (finiteStrip _ _).const_mul _
  have m := integral_mono (i1.const_mul c) (integrable_finsetSum _ fun x _ => i2 x) cut
  rw [integral_const_mul, integral_finsetSum _ (fun x _ => (finiteStrip _ _).const_mul _),
    integral_finsetSum _ (fun x _ => i2 x)] at m
  simp_rw [integral_finsetSum _ (fun y _ => (finiteStrip _ _).const_mul _), integral_const_mul,
    integral_strip] at m
  have l : ∑ x, p x * max (g x ^ 2 - 0) 0 = innerW p g g :=
    sum_congr rfl fun x _ => by rw [sub_zero, max_eq_left (sq_nonneg _)]; ring
  rw [l] at m
  refine m.trans (le_of_eq ?_)
  -- both orders of a pair count
  have e (x y) : p x * P x y * |g x ^ 2 - g y ^ 2| = p x * P x y * max (g x ^ 2 - g y ^ 2) 0 +
      p y * P y x * max (g y ^ 2 - g x ^ 2) 0 := by
    rw [← h.bal x y, ← mul_add]
    congr 1
    rcases le_total (g x ^ 2) (g y ^ 2) with c | c
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  simp only [e, sum_add_distrib]
  rw [sum_comm (f := fun x y => p y * P y x * max (g y ^ 2 - g x ^ 2) 0)]
  ring

omit [DecidableEq S] in
/-- Step 5: Cauchy and Schwarz. -/
lemma cauchy (h : Rev P p) (c r : ℝ) (c0 : 0 ≤ c) (g : S → ℝ) (pos : 0 < innerW p g g)
    (en : energy P p g ≤ r * innerW p g g)
    (lev : c * innerW p g g ≤ 1 / 2 * ∑ x, ∑ y, p x * P x y * |g x ^ 2 - g y ^ 2|) :
    c ^ 2 ≤ 2 * r := by
  have q0 (x y) : 0 ≤ p x * P x y := mul_nonneg (h.pos x).le (h.chain.1 x y)
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (S × S))
    (r := fun e => p e.1 * P e.1 e.2 * |g e.1 ^ 2 - g e.2 ^ 2|)
    (f := fun e => p e.1 * P e.1 e.2 * (g e.1 - g e.2) ^ 2)
    (g := fun e => p e.1 * P e.1 e.2 * (g e.1 + g e.2) ^ 2)
    (fun e _ => mul_nonneg (q0 _ _) (sq_nonneg _)) (fun e _ => mul_nonneg (q0 _ _) (sq_nonneg _))
    (fun e _ => le_of_eq (by rw [mul_pow, sq_abs]; ring))
  simp only [Fintype.sum_prod_type] at cs
  have plus : ∑ x, ∑ y, p x * P x y * (g x + g y) ^ 2 ≤ 4 * innerW p g g := by
    have n : innerW p g g = ∑ x, p x * g x ^ 2 := sum_congr rfl fun x _ => by ring
    have a := sum_left (p := p) h.chain.2 (fun x => g x ^ 2)
    have b := sum_right h (fun x => g x ^ 2)
    calc _ ≤ ∑ x, ∑ y, (2 * (p x * P x y * g x ^ 2) + 2 * (p x * P x y * g y ^ 2)) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => by
            nlinarith [mul_nonneg (q0 x y) (sq_nonneg (g x - g y))]
      _ = _ := by
          simp only [sum_add_distrib, ← mul_sum]
          rw [a, b, n]; ring
  have two : ∑ x, ∑ y, p x * P x y * (g x - g y) ^ 2 ≤ 2 * (r * innerW p g g) := by
    unfold energy at en; linarith
  set N := innerW p g g
  have t0 : 0 ≤ ∑ x, ∑ y, p x * P x y * (g x - g y) ^ 2 :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (q0 _ _) (sq_nonneg _)
  have key : (2 * (c * N)) ^ 2 ≤ (2 * (r * N)) * (4 * N) :=
    ((pow_le_pow_left₀ (by positivity) (by linarith) 2).trans cs).trans
      (mul_le_mul two plus (sum_nonneg fun x _ => sum_nonneg fun y _ =>
        mul_nonneg (q0 _ _) (sq_nonneg _)) (t0.trans two))
  have : c ^ 2 * N ^ 2 ≤ 2 * r * N ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right this (by positivity)

/-- prob.mixing.conductance.proof. `lam2 P` is the second entry of the decreasing list of the
eigenvalues with multiplicity, and `conductance P p` is a minimum by `isLeast`. -/
theorem conductance_gap (h : Rev P p) (n2 : 2 ≤ Fintype.card S) :
    IsLeast (ratios P p) (conductance P p) ∧
    conductance P p ^ 2 / 2 ≤ 1 - lam2 P ∧ 1 - lam2 P ≤ 2 * conductance P p := by
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨B, b1, -, -⟩ := h.frame
  obtain ⟨⟨j, hj, ej⟩, top⟩ := lam2_spec B b1 n2
  have least := isLeast h n2
  refine ⟨least, ?_, ?_⟩
  · have z : innerW p (B.f j) 1 = 0 := by
      have := B.orth j B.first
      rwa [B.one, ite_eq_right hj] at this
    have nf : B.f j ≠ 0 := by
      intro e
      have := B.orth j j
      simp [e, innerW] at this
    obtain ⟨g, g0, pos, small, en⟩ := positive_part h _ _ nf z (B.eigen j)
    have lev := levels h (conductance P p) (fun A hA half =>
      (le_div_iff₀ (event_pos h hA)).mp (least.2 ⟨A, hA, half, rfl⟩)) g small g0
    have := cauchy h _ _ (conductance_nonneg h n2) g pos en lev
    rw [ej] at this
    linarith
  · obtain ⟨A, hA, half, e⟩ := least.1
    rw [e]
    refine set_test h _ (gap h B _ fun i hi => ?_) A hA half ?_
    · linarith [top i hi]
    · rw [← ej]; linarith [(abs_le.mp (b1 j)).2]

end Arche.Lessons.Mixing.Conductance
