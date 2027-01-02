import Arche.Lessons.Next.N10Circles.FourthCircle

/-! geo.circles.residues.proof: the remainders modulo 12 of the numbers that arise from
`(-1, 2, 2, 3)`, and the radii that never occur. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.Residues

open Complex
open CircleInversion.Shared CircleInversion.Touching CircleInversion.Descartes

/-! ### The numbers -/

/-- Replace `k i` by twice the sum of the three others minus `k i`. -/
def step {R : Type*} [CommRing R] (i : Fin 4) (k : Fin 4 → R) : Fin 4 → R :=
  Function.update k i (2 * (∑ j ∈ Finset.univ.erase i, k j) - k i)

/-- The quadruples that arise from `(-1, 2, 2, 3)` after finitely many steps. -/
inductive Arises : (Fin 4 → ℤ) → Prop
  | start : Arises ![-1, 2, 2, 3]
  | next (i : Fin 4) {k : Fin 4 → ℤ} : Arises k → Arises (step i k)

lemma step_cast {R : Type*} [CommRing R] (i : Fin 4) (k : Fin 4 → ℤ) (j : Fin 4) :
    ((step i k j : ℤ) : R) = step i (fun l => (k l : R)) j := by
  by_cases h : j = i
  · subst h; simp [step]
  · simp [step, Function.update_of_ne h]

/-- Step 1: modulo 4 the numbers are always `3, 2, 2, 3`, in this order. -/
lemma mod_four {k : Fin 4 → ℤ} (h : Arises k) :
    (fun j => (k j : ZMod 4)) = ![3, 2, 2, 3] := by
  induction h with
  | start => decide
  | @next i k _ ih =>
    have e := funext fun j => step_cast (R := ZMod 4) i k j
    rw [e, ih]
    -- the replaced number is `11` or `14`
    exact (by decide : ∀ i, step i (![3, 2, 2, 3] : Fin 4 → ZMod 4) = ![3, 2, 2, 3]) i

/-- The two patterns modulo 3: `2, 2, 2, 0` and `2, 2, 0, 0`, in some order. -/
def One (f : Fin 4 → ZMod 3) : Prop :=
  (∀ j, f j = 0 ∨ f j = 2) ∧ (Finset.univ.filter fun j => f j = 0).card = 1
def Two (f : Fin 4 → ZMod 3) : Prop :=
  (∀ j, f j = 0 ∨ f j = 2) ∧ (Finset.univ.filter fun j => f j = 0).card = 2

instance (f : Fin 4 → ZMod 3) : Decidable (One f) := by unfold One; infer_instance
instance (f : Fin 4 → ZMod 3) : Decidable (Two f) := by unfold Two; infer_instance

/-- How a step changes the pattern. -/
lemma patterns : ∀ (f : Fin 4 → ZMod 3) (i : Fin 4),
    (One f → (f i = 0 → One (step i f)) ∧ (f i = 2 → Two (step i f))) ∧
    (Two f → (f i = 0 → One (step i f)) ∧ (f i = 2 → Two (step i f))) := by
  decide

/-- Step 2: modulo 3. -/
lemma mod_three {k : Fin 4 → ℤ} (h : Arises k) :
    One (fun j => (k j : ZMod 3)) ∨ Two (fun j => (k j : ZMod 3)) := by
  induction h with
  | start => left; decide
  | @next i k _ ih =>
    rw [funext fun j => step_cast (R := ZMod 3) i k j]
    rcases ih with g | g
    · obtain ⟨a, b⟩ := (patterns _ i).1 g
      exact (g.1 i).imp a b
    · obtain ⟨a, b⟩ := (patterns _ i).2 g
      exact (g.1 i).imp a b

/-- Step 3: the four remainders modulo 12. -/
lemma mod_twelve {k : Fin 4 → ℤ} (h : Arises k) (j : Fin 4) :
    k j % 12 = 2 ∨ k j % 12 = 3 ∨ k j % 12 = 6 ∨ k j % 12 = 11 := by
  have a : k j % 4 = 2 ∨ k j % 4 = 3 := by
    have := congrFun (mod_four h) j
    have e : (k j : ZMod 4) = ((2 : ℤ) : ZMod 4) ∨ (k j : ZMod 4) = ((3 : ℤ) : ZMod 4) := by
      rw [this]
      exact (by decide : ∀ j, (![3, 2, 2, 3] : Fin 4 → ZMod 4) j = ((2 : ℤ) : ZMod 4) ∨
        (![3, 2, 2, 3] : Fin 4 → ZMod 4) j = ((3 : ℤ) : ZMod 4)) j
    exact e.imp (fun e => (ZMod.intCast_eq_intCast_iff' _ _ 4).mp e)
      fun e => (ZMod.intCast_eq_intCast_iff' _ _ 4).mp e
  have b : k j % 3 = 0 ∨ k j % 3 = 2 := by
    have e : (k j : ZMod 3) = ((0 : ℤ) : ZMod 3) ∨ (k j : ZMod 3) = ((2 : ℤ) : ZMod 3) := by
      rcases mod_three h with g | g <;> exact_mod_cast g.1 j
    exact e.imp (fun e => (ZMod.intCast_eq_intCast_iff' _ _ 3).mp e)
      fun e => (ZMod.intCast_eq_intCast_iff' _ _ 3).mp e
  omega

/-! ### No number is less than `-1`

The remainders alone do not exclude the curvatures `-9` and `-10`, that is, a circle of the radius
1/9 or 1/10 with the outside as interior. The prose does not mention this point. -/

lemma step_step (i : Fin 4) (k : Fin 4 → ℤ) : step i (step i k) = k := by
  funext j
  by_cases h : j = i
  · subst h
    have e : ∑ l ∈ Finset.univ.erase j, step j k l = ∑ l ∈ Finset.univ.erase j, k l :=
      Finset.sum_congr rfl fun l hl => by
        rw [step, Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [step, Function.update_self, e]; simp [step]
  · rw [step, Function.update_of_ne h, step, Function.update_of_ne h]

/-- The quadruples with the last place that was changed, without a step that undoes the one
before. -/
inductive Tree : Option (Fin 4) → (Fin 4 → ℤ) → Prop
  | start : Tree none ![-1, 2, 2, 3]
  | next {o : Option (Fin 4)} {k : Fin 4 → ℤ} (i : Fin 4) (hi : o ≠ some i) :
      Tree o k → Tree (some i) (step i k)

lemma arises_tree {k : Fin 4 → ℤ} (h : Arises k) : ∃ o, Tree o k := by
  induction h with
  | start => exact ⟨_, .start⟩
  | next i _ ih =>
    obtain ⟨o, ho⟩ := ih
    by_cases hi : o = some i
    · subst hi
      cases ho with
      | next _ hi' h' => rw [step_step]; exact ⟨_, h'⟩
    · exact ⟨_, .next i hi ho⟩

/-- The number that was changed last is the greatest, the sum of two numbers is positive, and no
number is less than `-1`. -/
lemma tree_bounds {o : Option (Fin 4)} {k : Fin 4 → ℤ} (h : Tree o k) :
    (∀ i, o = some i → ∀ j, k j ≤ k i) ∧ (∀ i j, i ≠ j → 0 < k i + k j) ∧ ∀ i, -1 ≤ k i := by
  induction h with
  | start => exact ⟨by simp, by decide, by decide⟩
  | @next o k i hi hk ih =>
    obtain ⟨mx, ps, lo⟩ := ih
    -- the new number is at least as great as all the others
    have big : ∀ j, j ≠ i → k j ≤ step i k i := by
      rw [step, Function.update_self]
      cases o with
      | none =>
        cases hk
        revert i; decide
      | some l =>
        have hl : l ≠ i := fun e => hi (by rw [e])
        have m := mx l rfl
        have others : ∀ i l : Fin 4, l ≠ i → ∃ a b : Fin 4, a ≠ b ∧
            Finset.univ.erase i = {l, a, b} ∧ l ≠ a ∧ l ≠ b := by decide
        obtain ⟨a, b, hab, e, la, lb⟩ := others i l hl
        rw [e, Finset.sum_insert (by simp [la, lb]), Finset.sum_pair hab]
        intro j _
        have := ps a b hab
        have := m i
        have := m j
        linarith
    have old : ∀ j, j ≠ i → step i k j = k j := fun j hj => by rw [step, Function.update_of_ne hj]
    have one : ∃ a b : Fin 4, a ≠ i ∧ b ≠ i ∧ a ≠ b :=
      (by decide : ∀ i : Fin 4, ∃ a b : Fin 4, a ≠ i ∧ b ≠ i ∧ a ≠ b) i
    have pos : 0 < step i k i := by
      obtain ⟨a, b, ha, hb, hab⟩ := one
      have := big a ha; have := big b hb; have := ps a b hab
      linarith
    have low : ∀ j, j ≠ i → 0 < step i k i + k j := by
      intro j hj
      have : ∀ i j : Fin 4, j ≠ i → ∃ a, a ≠ i ∧ a ≠ j := by decide
      obtain ⟨a, ha, haj⟩ := this i j hj
      have := big a ha; have := ps a j haj
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨⟩ j
      by_cases hj : j = i
      · rw [hj]
      · rw [old j hj]; exact big j hj
    · intro a b hab
      by_cases ha : a = i
      · subst ha; rw [old b (Ne.symm hab)]; exact low b (Ne.symm hab)
      · by_cases hb : b = i
        · subst hb; rw [old a ha, add_comm]; exact low a ha
        · rw [old a ha, old b hb]; exact ps a b hab
    · intro a
      by_cases ha : a = i
      · subst ha; linarith
      · rw [old a ha]; exact lo a

lemma lower {k : Fin 4 → ℤ} (h : Arises k) (j : Fin 4) : -1 ≤ k j := by
  obtain ⟨_, ho⟩ := arises_tree h
  exact (tree_bounds ho).2.2 j

/-! ### The circles -/

/-- The four circles at the beginning: the unit circle, two circles of radius `1/2` in it, and a
circle of radius `1/3`, each two of which touch. -/
def Start (C : Fin 4 → Set Plane) : Prop :=
  ∃ a b c : ℂ, C = ![circle 0 1, circle a (1 / 2), circle b (1 / 2), circle c (1 / 3)] ∧
    Metric.ball a (1 / 2) ⊆ Metric.ball 0 1 ∧ Metric.ball b (1 / 2) ⊆ Metric.ball 0 1 ∧
    ∀ i j, i ≠ j → Touch (C i) (C j)

/-- The quadruples that arise if one circle is replaced by another one that touches the three
others. -/
inductive Orbit (C : Fin 4 → Set Plane) : (Fin 4 → Set Plane) → Prop
  | start : Orbit C C
  | next (i : Fin 4) {A : Fin 4 → Set Plane} (X : Set Plane) : Orbit C A → GenCircle X →
      X ≠ A i → (∀ j, j ≠ i → Touch X (A j)) → Orbit C (Function.update A i X)

/-- Vectors with the products `-1` and curvatures with positive sums form a configuration. -/
lemma config_of_forms {v : Fin 4 → E} (o : ∀ i, Oriented (v i))
    (h : ∀ i j, i < j → form (v i) (v j) = -1 ∧ 0 < (v i).1 + (v j).1) : Config v := by
  have key : ∀ i j, i ≠ j → Touch (K (v i)) (K (v j)) ∧ Disjoint (D (v i)) (D (v j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with g | g
    · exact (touch_iff (o i) (o j) (h i j g).2).mpr (h i j g).1
    · obtain ⟨a, b⟩ := (touch_iff (o j) (o i) (h j i g).2).mpr (h j i g).1
      exact ⟨touch_symm a, b.symm⟩
  exact ⟨o, fun i j hij => (key i j hij).1, fun i j hij => (key i j hij).2⟩

/-- The vectors at the beginning. The interior of the first one is the outside of the unit
circle. -/
def first (a b c : ℂ) : Fin 4 → E := ![-vec 0 1, vec a (1 / 2), vec b (1 / 2), vec c (1 / 3)]

lemma first_K (a b c : ℂ) (i : Fin 4) : K (first a b c i) =
    ![circle 0 1, circle a (1 / 2), circle b (1 / 2), circle c (1 / 3)] i := by
  fin_cases i
  · change K (-vec 0 1) = circle 0 1
    rw [K_neg, K_vec 0 one_pos]
  · exact K_vec a (by norm_num)
  · exact K_vec b (by norm_num)
  · exact K_vec c (by norm_num)

lemma first_config {a b c : ℂ} (ha : ‖0 - a‖ ^ 2 = 1 / 4) (hb : ‖0 - b‖ ^ 2 = 1 / 4)
    (hc : ‖0 - c‖ ^ 2 = 4 / 9) (hab : ‖a - b‖ ^ 2 = 1) (hac : ‖a - c‖ ^ 2 = 25 / 36)
    (hbc : ‖b - c‖ ^ 2 = 25 / 36) : Config (first a b c) := by
  refine config_of_forms (fun i => ?_) fun i j hij => ?_
  · fin_cases i
    · exact oriented_neg (vec_oriented 0 one_ne_zero)
    all_goals exact vec_oriented _ (by norm_num)
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · change form (-vec 0 1) (vec a (1 / 2)) = -1 ∧ 0 < (-vec 0 1).1 + (vec a (1 / 2)).1
      rw [form_neg_left, form_vec _ _ (by norm_num) (by norm_num), ha]; norm_num [vec]
    · change form (-vec 0 1) (vec b (1 / 2)) = -1 ∧ 0 < (-vec 0 1).1 + (vec b (1 / 2)).1
      rw [form_neg_left, form_vec _ _ (by norm_num) (by norm_num), hb]; norm_num [vec]
    · change form (-vec 0 1) (vec c (1 / 3)) = -1 ∧ 0 < (-vec 0 1).1 + (vec c (1 / 3)).1
      rw [form_neg_left, form_vec _ _ (by norm_num) (by norm_num), hc]; norm_num [vec]
    · change form (vec a (1 / 2)) (vec b (1 / 2)) = -1 ∧ 0 < (vec a (1 / 2)).1 + (vec b (1 / 2)).1
      rw [form_vec _ _ (by norm_num) (by norm_num), hab]; norm_num [vec]
    · change form (vec a (1 / 2)) (vec c (1 / 3)) = -1 ∧ 0 < (vec a (1 / 2)).1 + (vec c (1 / 3)).1
      rw [form_vec _ _ (by norm_num) (by norm_num), hac]; norm_num [vec]
    · change form (vec b (1 / 2)) (vec c (1 / 3)) = -1 ∧ 0 < (vec b (1 / 2)).1 + (vec c (1 / 3)).1
      rw [form_vec _ _ (by norm_num) (by norm_num), hbc]; norm_num [vec]

/-- The distance of the centres of two touching circles is the sum or the difference of the
radii. -/
lemma distance {a b : ℂ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : Touch (circle a s) (circle b t)) :
    ‖a - b‖ ^ 2 = (s - t) ^ 2 ∨ ‖a - b‖ ^ 2 = (s + t) ^ 2 := by
  rw [← K_vec a hs, ← K_vec b ht] at h
  have f := (FourthCircle.touch_iff_form (vec_oriented a hs.ne') (vec_oriented b ht.ne') h.1).mp h
  rw [form_vec a b hs.ne' ht.ne', div_eq_iff (by positivity), div_eq_iff (by positivity)] at f
  rcases f with f | f
  · left; linarith
  · right; linarith

lemma nsq (z w : ℂ) : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im]; ring

/-- The circles at the beginning touch from outside, except that the unit circle contains the
others. So their vectors form a configuration with the curvatures `-1, 2, 2, 3`. -/
lemma start_config {C : Fin 4 → Set Plane} (h : Start C) :
    ∃ v, Config v ∧ (∀ i, C i = K (v i)) ∧ ∀ i, (v i).1 = ((![-1, 2, 2, 3] : Fin 4 → ℤ) i : ℝ) := by
  obtain ⟨a, b, c, rfl, ia, ib, t⟩ := h
  have t01 : Touch (circle 0 1) (circle a (1 / 2)) := t 0 1 (by decide)
  have t02 : Touch (circle 0 1) (circle b (1 / 2)) := t 0 2 (by decide)
  have t03 : Touch (circle 0 1) (circle c (1 / 3)) := t 0 3 (by decide)
  have t12 : Touch (circle a (1 / 2)) (circle b (1 / 2)) := t 1 2 (by decide)
  have t13 : Touch (circle a (1 / 2)) (circle c (1 / 3)) := t 1 3 (by decide)
  have t23 : Touch (circle b (1 / 2)) (circle c (1 / 3)) := t 2 3 (by decide)
  have inside {x : ℂ} (hx : Metric.ball x (1 / 2) ⊆ Metric.ball 0 1)
      (tx : Touch (circle 0 1) (circle x (1 / 2))) : ‖0 - x‖ ^ 2 = 1 / 4 := by
    have m : ‖0 - x‖ < 1 := by
      have := hx (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
      rwa [mem_ball_iff_norm, norm_sub_rev] at this
    rcases distance one_pos (by norm_num) tx with g | g
    · rw [g]; norm_num
    · nlinarith [norm_nonneg (0 - x)]
  have ha := inside ia t01
  have hb := inside ib t02
  have hab : ‖a - b‖ ^ 2 = 1 := by
    rcases distance (by norm_num) (by norm_num) t12 with g | g
    · have : a - b = 0 := by rw [← norm_eq_zero, ← sq_eq_zero_iff, g]; norm_num
      exact absurd (by rw [sub_eq_zero.mp this]) t12.1
    · rw [g]; norm_num
  -- so `b = -a`
  have e : a.re + b.re = 0 ∧ a.im + b.im = 0 := by
    have ha' := ha; have hb' := hb; have hab' := hab
    rw [nsq] at ha' hb' hab'
    simp only [zero_re, zero_im] at ha' hb'
    constructor <;> nlinarith [sq_nonneg (a.re + b.re), sq_nonneg (a.im + b.im)]
  have par : ‖a - c‖ ^ 2 + ‖b - c‖ ^ 2 = 2 * ‖0 - c‖ ^ 2 + 1 / 2 := by
    rw [nsq] at ha
    simp only [zero_re, zero_im] at ha
    rw [nsq, nsq, nsq, show b.re = -a.re by linarith [e.1], show b.im = -a.im by linarith [e.2]]
    simp only [zero_re, zero_im]
    linear_combination 2 * ha
  have all : ‖0 - c‖ ^ 2 = 4 / 9 ∧ ‖a - c‖ ^ 2 = 25 / 36 ∧ ‖b - c‖ ^ 2 = 25 / 36 := by
    rcases distance one_pos (by norm_num) t03 with g | g <;>
    rcases distance (by norm_num) (by norm_num) t13 with g' | g' <;>
    rcases distance (by norm_num) (by norm_num) t23 with g'' | g'' <;>
    rw [g, g', g''] at par <;> norm_num at par
    rw [g, g', g'']; norm_num
  refine ⟨first a b c, first_config ha hb all.1 hab all.2.1 all.2.2, fun i => (first_K a b c i).symm,
    fun i => ?_⟩
  fin_cases i <;> simp [first, vec]

/-- The circles at the beginning exist. -/
lemma start_exists : ∃ C, Start C := by
  have n (z w : ℂ) {r : ℝ} (h : (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 = r) : ‖z - w‖ ^ 2 = r := by
    rw [nsq, h]
  have cf : Config (first ⟨1 / 2, 0⟩ ⟨-1 / 2, 0⟩ ⟨0, 2 / 3⟩) := by
    apply first_config <;> apply n <;> norm_num
  have sub {x : ℂ} (hx : ‖0 - x‖ ^ 2 = 1 / 4) : Metric.ball x (1 / 2) ⊆ Metric.ball 0 1 := by
    refine Metric.ball_subset_ball' ?_
    rw [dist_eq_norm, norm_sub_rev]
    nlinarith [norm_nonneg (0 - x)]
  refine ⟨_, ⟨1 / 2, 0⟩, ⟨-1 / 2, 0⟩, ⟨0, 2 / 3⟩, rfl, sub (n _ _ (by norm_num)),
    sub (n _ _ (by norm_num)), fun i j hij => ?_⟩
  rw [← first_K, ← first_K]
  exact cf.2.1 i j hij

/-- The only other circle that touches three of the four is the one of the exchange. -/
lemma other_circle {v : Fin 4 → E} (h : Config v) (i : Fin 4) {X : Set Plane} (hX : GenCircle X)
    (hne : X ≠ K (v i)) (ht : ∀ j, j ≠ i → Touch X (K (v j))) : X = K (exchange i v i) := by
  have others : ∀ i : Fin 4, ∃ j l m : Fin 4,
      j ≠ i ∧ l ≠ i ∧ m ≠ i ∧ j ≠ l ∧ j ≠ m ∧ l ≠ m := by decide
  obtain ⟨j, l, m, hj, hl, hm, hjl, hjm, hlm⟩ := others i
  have h' := config_exchange h i
  have ex {a : Fin 4} (ha : a ≠ i) : exchange i v a = v a := by
    rw [exchange, Function.update_of_ne ha]
  obtain ⟨x, hx, -⟩ := (h.2.1 j l hjl).2
  obtain ⟨y, hy, -⟩ := (h.2.1 j m hjm).2
  obtain ⟨z, hz, -⟩ := (h.2.1 l m hlm).2
  have data : FourthCircle.Data (K (v j)) (K (v l)) (K (v m)) x y z :=
    ⟨K_genCircle (h.1 j), K_genCircle (h.1 l), K_genCircle (h.1 m), h.2.1 _ _ hjl, h.2.1 _ _ hjm,
      h.2.1 _ _ hlm, hx, hy, hz,
      by rintro rfl; exact no_triple_point h hjl hjm hlm hx.1 hx.2 hy.2,
      by rintro rfl; exact no_triple_point h hjl hjm hlm hx.1 hx.2 hz.2,
      by rintro rfl; exact no_triple_point h hjl hjm hlm hy.1 hz.1 hy.2⟩
  obtain ⟨⟨d, hd⟩, all⟩ := (FourthCircle.fourth_circle data).2 (v j) (v l) (v m)
    ⟨FourthCircle.form_symm_B, h.1 j, h.1 l, h.1 m, off_diagonal h hjl, off_diagonal h hjm,
      off_diagonal h hlm⟩ rfl rfl rfl
  have set := (all d hd).2.1.1
  have mem {Y : Set Plane} (gY : GenCircle Y) (tY : ∀ a, a ≠ i → Touch Y (K (v a))) :
      Y = K (FourthCircle.uPlus (v j) (v l) (v m) d) ∨
        Y = K (FourthCircle.uMinus (v j) (v l) (v m) d) := by
    have : Y ∈ {C | GenCircle C ∧ C ≠ K (v j) ∧ C ≠ K (v l) ∧ C ≠ K (v m) ∧ Touch C (K (v j)) ∧
        Touch C (K (v l)) ∧ Touch C (K (v m))} :=
      ⟨gY, (tY j hj).1, (tY l hl).1, (tY m hm).1, tY j hj, tY l hl, tY m hm⟩
    rw [set] at this
    exact this
  have old := mem (K_genCircle (h.1 i)) fun a ha => h.2.1 i a ha.symm
  have new := mem (K_genCircle (h'.1 i)) fun a ha => by
    have := h'.2.1 i a ha.symm
    rwa [ex ha] at this
  -- the old circle and the new one are different
  have diff : K (exchange i v i) ≠ K (v i) := by
    have f : form (exchange i v i) (v i) = -7 := by
      rw [← sigma_mirror h, sigma, form_sub_left, form_smul_left, form_comm (v i) (mirror i v),
        form_mirror h, show form (v i) (v i) = 1 from h.1 i, ite_eq_left rfl]; norm_num
    have o : form (v i) (v i) = 1 := h.1 i
    intro e
    rcases (K_eq_iff (h'.1 i) (h.1 i)).mp e with g | g
    · rw [← g, o] at f; norm_num at f
    · rw [show exchange i v i = -v i by rw [g, neg_neg], form_neg_left, o] at f; norm_num at f
  rcases mem hX ht with a | a <;> rcases old with b | b <;> rcases new with c | c <;>
    first
      | exact a.trans c.symm
      | exact absurd (a.trans b.symm) hne
      | exact absurd (c.trans b.symm) diff

/-- All quadruples of circles belong to configurations whose curvatures arise from
`(-1, 2, 2, 3)`. -/
lemma orbit_config {C A : Fin 4 → Set Plane} (h : Start C) (hA : Orbit C A) :
    ∃ v k, Config v ∧ (∀ i, A i = K (v i)) ∧ Arises k ∧ ∀ i, (v i).1 = (k i : ℝ) := by
  induction hA with
  | start =>
    obtain ⟨v, a, b, c⟩ := start_config h
    exact ⟨v, _, a, b, .start, c⟩
  | next i X _ gX nX tX ih =>
    obtain ⟨v, k, cf, e, ar, cu⟩ := ih
    rw [e i] at nX
    have eX := other_circle cf i gX nX fun j hj => by rw [← e j]; exact tX j hj
    refine ⟨exchange i v, step i k, config_exchange cf i, fun j => ?_, .next i ar, fun j => ?_⟩
    · by_cases hj : j = i
      · subst hj; rw [Function.update_self, eX]
      · rw [Function.update_of_ne hj, e j, exchange, Function.update_of_ne hj]
    · by_cases hj : j = i
      · subst hj
        rw [curvature_exchange, step, Function.update_self, Finset.sum_congr rfl fun l _ => cu l, cu]
        push_cast; rfl
      · rw [exchange, Function.update_of_ne hj, step, Function.update_of_ne hj, cu]

/-- geo.circles.residues.proof. First the numbers: all leave the remainder 2, 3, 6 or 11 modulo 12.
Then the circles: `A` is any quadruple that arises from the four circles of the beginning, which
exist; no circle in it has one of the six radii. -/
theorem residues :
    (∀ k, Arises k → ∀ j, k j % 12 = 2 ∨ k j % 12 = 3 ∨ k j % 12 = 6 ∨ k j % 12 = 11) ∧
    (∃ C, Start C) ∧
    ∀ C A, Start C → Orbit C A → ∀ i a s, 0 < s → A i = circle a s →
      s ≠ 1 / 4 ∧ s ≠ 1 / 5 ∧ s ≠ 1 / 7 ∧ s ≠ 1 / 8 ∧ s ≠ 1 / 9 ∧ s ≠ 1 / 10 := by
  refine ⟨fun k h j => mod_twelve h j, start_exists, fun C A hC hA i a s hs e => ?_⟩
  obtain ⟨v, k, cf, eK, ar, cu⟩ := orbit_config hC hA
  have r := mod_twelve ar i
  have lo := lower ar i
  have k0 : k i ≠ 0 := by omega
  have v0 : (v i).1 ≠ 0 := by rw [cu]; exact_mod_cast k0
  -- the radius is `1 / |k i|`
  rw [eK i, K_circle (cf.1 i) v0] at e
  have es := (circle_inj (by positivity) hs e).2
  rw [cu] at es
  have rad (n : ℤ) (hn : 0 < n) (g : s = 1 / (n : ℝ)) : k i = n ∨ k i = -n := by
    rw [g] at es
    have hk : |((k i : ℤ) : ℝ)| = n := by
      have := congrArg (fun x : ℝ => 1 / x) es
      simpa using this
    rw [← Int.cast_abs] at hk
    exact eq_or_eq_neg_of_abs_eq (by exact_mod_cast hk)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro g
  · have := rad 4 (by norm_num) (by rw [g]; norm_num); omega
  · have := rad 5 (by norm_num) (by rw [g]; norm_num); omega
  · have := rad 7 (by norm_num) (by rw [g]; norm_num); omega
  · have := rad 8 (by norm_num) (by rw [g]; norm_num); omega
  · have := rad 9 (by norm_num) (by rw [g]; norm_num); omega
  · have := rad 10 (by norm_num) (by rw [g]; norm_num); omega

end Arche.Lessons.Next.N10Circles.Residues
end
