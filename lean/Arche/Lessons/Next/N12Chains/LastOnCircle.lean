import Arche.Lessons.Next.N12Walks.Line
import Arche.Lessons.MarkovChains.HittingFinite
import Mathlib.Data.ZMod.Basic

/-!
# The last place on a circle

The walker on `ℤ/n` makes independent steps `1` and `-1`. Every place is visited almost surely. Before
a place `v ≠ 0` is visited, the walker stands beside it. From the first such moment on, `v` is the last
place exactly if the walker goes round to the other neighbour without a visit to `v`, and this is the
gambler's ruin on the circle cut at `v`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Chains.LastOnCircle
open MeasureTheory ProbabilityTheory Set Filter Topology
open Arche.Lessons.Next.N12Walks.Cut (seq later cut Early measurable_later)
open Arche.Lessons.Next.N12Walks.Line
open Arche.Lessons.FiniteChance.Ruin (Game)
open Arche.Lessons.MarkovChains.HittingFinite (Chain q geometric)

/-- `v` is visited, and all other places are visited before the first visit to `v`. -/
def LastPlace {n : ℕ} (X : ℕ → ZMod n) (v : ZMod n) : Prop :=
  ∃ t, X t = v ∧ (∀ i < t, X i ≠ v) ∧ ∀ u ≠ v, ∃ i < t, X i = u

/-- The law of the endless fair steps. -/
abbrev P : Measure (ℕ → ℤ) := seq (coin (1 / 2))

instance : IsProbabilityMeasure (coin (1 / 2)) := coin_prob (by norm_num) (by norm_num)

lemma almost_steps : ∀ᵐ w ∂P, ∀ i, w i = 1 ∨ w i = -1 := by
  have can := canonical (p := 1 / 2) (by norm_num) (by norm_num)
  refine ae_all_iff.2 fun i => ?_
  have m (z : ℤ) : MeasurableSet {w : ℕ → ℤ | w i = z} :=
    (measurable_pi_apply (X := fun _ : ℕ => ℤ) i) (measurableSet_singleton z)
  have one : P.real ({w | w i = 1} ∪ {w | w i = -1}) = 1 := by
    rw [measureReal_union (Set.disjoint_left.2 fun w (a : w i = 1) (b : w i = -1) => by omega) (m _)]
    linarith [can.up i, can.down i]
  rw [ae_iff]
  have := (prob_compl_eq_zero_iff (μ := P) ((m 1).union (m (-1)))).2
    (by simpa [measureReal_def, ENNReal.toReal_eq_one_iff] using one)
  refine measure_mono_null (fun w h => ?_) this
  exact fun k => h k

/-! ### Step 1: every place is visited -/

section circle
variable (n : ℕ) [NeZero n]

/-- The walk on the circle as a chain. -/
def circle : Chain (ZMod n) where
  p := Matrix.of fun x y => (if y = x + 1 then 1 / 2 else 0) + if y = x - 1 then 1 / 2 else 0
  pos x y := by simp only [Matrix.of_apply]; split_ifs <;> norm_num
  row x := by simp only [Matrix.of_apply, Finset.sum_add_distrib]; simp; norm_num

lemma circle_sum (x : ZMod n) (f : ZMod n → ℝ) :
    ∑ y, (circle n).p x y * f y = 1 / 2 * f (x + 1) + (1 - 1 / 2) * f (x - 1) := by
  simp only [circle, Matrix.of_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp; norm_num

/-- Every place can be reached from every place. -/
lemma reach (x y : ZMod n) : MarkovChains.HittingFinite.Reach (circle n) x y := by
  have go (k : ℕ) : MarkovChains.HittingFinite.Reach (circle n) x (x + k) := by
    induction k with
    | zero => rw [Nat.cast_zero, add_zero]; exact .refl
    | succ k ih =>
      refine ih.tail ?_
      simp only [circle, Matrix.of_apply, Nat.cast_succ, ← add_assoc, ite_true]
      split_ifs <;> norm_num
  have := go (y - x).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

/-- The walker who starts at `x` is not in `v` up to the time `t`. -/
def avoid (v : ZMod n) (t : ℕ) (x : ZMod n) : Set (ℕ → ℤ) := {w | ∀ i ≤ t, x + (S w i : ℤ) ≠ v}

variable {n}

omit [NeZero n] in
lemma measurable_place (x v : ZMod n) (i : ℕ) : MeasurableSet {w : ℕ → ℤ | x + (S w i : ℤ) = v} :=
  measurable_S i (MeasurableSet.of_discrete (s := {z : ℤ | x + (z : ZMod n) = v}))

omit [NeZero n] in
lemma measurable_avoid (v : ZMod n) (t : ℕ) (x : ZMod n) : MeasurableSet (avoid n v t x) := by
  have : avoid n v t x = ⋂ i, ⋂ _ : i ≤ t, {w : ℕ → ℤ | x + (S w i : ℤ) = v}ᶜ := by
    ext w; simp [avoid]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (measurable_place x v i).compl

/-- The chance to avoid `v` is the one of the chain. -/
lemma avoid_chance (v : ZMod n) (t : ℕ) (x : ZMod n) :
    P.real (avoid n v t x) = q (circle n) {v} t x := by
  induction t generalizing x with
  | zero =>
    by_cases e : x = v
    · have : avoid n v 0 x = ∅ := by ext w; simp [avoid, e]
      rw [this]; simp [q, e]
    · have : avoid n v 0 x = univ := by ext w; simp [avoid, e]
      simp [this, q, e]
  | succ t ih =>
    by_cases e : x = v
    · have : avoid n v (t + 1) x = ∅ :=
        eq_empty_of_forall_notMem fun w h => h 0 zero_le (by simp [e])
      rw [this]; simp [q, e]
    have key (w : ℕ → ℤ) : w ∈ avoid n v (t + 1) x ↔ later 1 w ∈ avoid n v t (x + (w 0 : ℤ)) := by
      constructor
      · intro h i hi
        have := h (i + 1) (by omega)
        rwa [S_succ, Int.cast_add, ← add_assoc] at this
      · rintro h (_ | i) hi
        · simpa using e
        · rw [S_succ, Int.cast_add, ← add_assoc]; exact h i (by omega)
    rw [first_step (by norm_num) (by norm_num) (measurable_avoid v (t + 1) x)
      (measurable_avoid v t (x + 1)) (measurable_avoid v t (x - 1))
      (fun w a => by rw [key, a, Int.cast_one])
      (fun w a => by rw [key, a, Int.cast_neg, Int.cast_one, sub_eq_add_neg]), ih, ih, q,
      ite_eq_right (by simpa using e), circle_sum]

/-- Step 1. -/
lemma every_place : ∀ᵐ w ∂P, ∀ v : ZMod n, ∃ t, ((S w t : ℤ) : ZMod n) = v := by
  refine ae_all_iff.2 fun v => ?_
  obtain ⟨-, -, -, -, -, -, summ⟩ :=
    (geometric (circle n) {v} fun x => ⟨v, by simp, reach n x v⟩).1
  have null : P.real {w | ∀ t, ((S w t : ℤ) : ZMod n) ≠ v} = 0 := by
    refine le_antisymm (ge_of_tendsto' (summ 0).tendsto_atTop_zero fun t => ?_) measureReal_nonneg
    rw [← avoid_chance]
    exact measureReal_mono (fun w h i _ => by simpa using h i) (measure_ne_top _ _)
  rw [ae_iff]
  rw [measureReal_eq_zero_iff] at null
  simpa using null

end circle

/-! ### Step 2: beside the place -/

section path
variable {f : ℕ → ℤ} (hs : ∀ i, f (i + 1) = f i + 1 ∨ f (i + 1) = f i - 1)
include hs

/-- The walk does not jump over a height. -/
lemma cross {z : ℤ} {j : ℕ} (hj : z ≤ f j) (m : ℕ) (hm : f (j + m) ≤ z) :
    ∃ i ≤ m, f (j + i) = z := by
  induction m with
  | zero => exact ⟨0, le_rfl, le_antisymm hm hj⟩
  | succ m ih =>
    by_cases e : f (j + m) ≤ z
    · obtain ⟨i, hi, h⟩ := ih e
      exact ⟨i, by omega, h⟩
    · have := hs (j + m)
      exact ⟨m + 1, le_rfl, by rw [← add_assoc] at hm ⊢; omega⟩

/-- Until the walker stands beside a lift of the place, or at one, he is between the two lifts `a - n`
and `a`. -/
lemma between {L R : ℤ} (h0 : L ≤ f 0 ∧ f 0 ≤ R) {j : ℕ} (hj : ∀ i < j, f i ≠ R ∧ f i ≠ L) :
    ∀ i ≤ j, L ≤ f i ∧ f i ≤ R := by
  intro i
  induction i with
  | zero => exact fun _ => h0
  | succ i ih =>
    intro hi
    have := ih (by omega)
    have := hj i (by omega)
    have := hs i
    omega

omit hs in
/-- Heights less than `n` apart with the same place are equal. -/
lemma same {n : ℕ} {y z : ℤ} (e : (y : ZMod n) = z) (h : |z - y| < n) : y = z := by
  have := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub y z n).1 e) h
  omega

variable {n : ℕ} (hn : 3 ≤ n) {a : ℤ} (a0 : 0 < a) (an : a < n)
include hn a0 an

omit hs in
/-- Between the two lifts there is exactly the rest of the circle. -/
lemma lift (u : ZMod n) (hu : u ≠ (a : ZMod n)) :
    ∃ z : ℤ, a - n + 1 ≤ z ∧ z ≤ a - 1 ∧ (z : ZMod n) = u := by
  have : NeZero n := ⟨by omega⟩
  have e : (((u.val : ℕ) : ℤ) : ZMod n) = u := by simp
  have lt := u.val_lt
  have ne : (u.val : ℤ) ≠ a := fun h => hu (by rw [← h, e])
  by_cases l : (u.val : ℤ) < a
  · exact ⟨u.val, by omega, by omega, e⟩
  · exact ⟨u.val - n, by omega, by omega, by simp⟩

omit hs hn a0 an in
lemma not_place {z : ℤ} (h : a - n + 1 ≤ z ∧ z ≤ a - 1) : (z : ZMod n) ≠ a := by
  intro e
  have := same e (by rw [abs_lt]; omega)
  omega

/-- Step 2, if the walker first stands beside `v` at the lift `a - 1`: `v` is the last place exactly
if he comes to the other neighbour before he is at `a`. -/
lemma right (h0 : f 0 = 0) {j : ℕ} (hj : f j = a - 1) (first : ∀ i < j, f i ≠ a - 1 ∧ f i ≠ a - n + 1)
    (visit : ∃ t, (f t : ZMod n) = a) :
    LastPlace (fun i => (f i : ZMod n)) a ↔
      ∃ m, f (j + m) = a - n + 1 ∧ ∀ i ≤ m, f (j + i) ≠ a := by
  have start := between hs (L := a - n + 1) (R := a - 1) (by omega) first
  constructor
  · rintro ⟨t, -, before, all⟩
    have na : ((a - n : ℤ) : ZMod n) = a := by simp
    have inside : ∀ i < t, a - n + 1 ≤ f i ∧ f i ≤ a - 1 := by
      intro i
      induction i with
      | zero => omega
      | succ i ih =>
        intro hi
        have := ih (by omega)
        have := hs i
        have b := before (i + 1) hi
        have b1 : f (i + 1) ≠ a := fun h => b (by simp only [h])
        have b2 : f (i + 1) ≠ a - n := fun h => b (by simp only [h, na])
        omega
    obtain ⟨i, hi, e⟩ := all ((a - n + 1 : ℤ) : ZMod n) (not_place (by omega))
    have := inside i hi
    have e := same e (by rw [abs_lt]; omega)
    have : j ≤ i := by
      by_contra c
      exact (first i (by omega)).2 e
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le this
    refine ⟨m, e, fun k hk => ?_⟩
    have := inside (j + k) (by omega)
    omega
  · intro ex
    classical
    obtain ⟨hm, clear⟩ := Nat.find_spec ex
    have least := fun k (hk : k < Nat.find ex) => Nat.find_min ex hk
    set m := Nat.find ex
    -- up to the first visit to the other neighbour he is between the lifts
    have inside : ∀ k ≤ m, a - n + 1 ≤ f (j + k) ∧ f (j + k) ≤ a - 1 := by
      intro k
      induction k with
      | zero => simp only [add_zero, hj]; omega
      | succ k ih =>
        intro hk
        have := ih (by omega)
        have c := clear (k + 1) hk
        have : f (j + k) ≠ a - n + 1 := fun h =>
          least k (by omega) ⟨h, fun i hi => clear i (by omega)⟩
        have := hs (j + k)
        rw [← add_assoc] at c ⊢
        omega
    have none : ∀ i ≤ j + m, (f i : ZMod n) ≠ a := by
      intro i hi
      refine not_place ?_
      by_cases l : i ≤ j
      · exact start i l
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_le.1 l).le
        exact inside k (by omega)
    refine ⟨Nat.find visit, Nat.find_spec visit, fun i hi => Nat.find_min visit hi, fun u hu => ?_⟩
    have late : j + m < Nat.find visit := by
      by_contra c
      exact none _ (not_lt.1 c) (Nat.find_spec visit)
    -- on the way round he visits all other places
    obtain ⟨z, z1, z2, rfl⟩ := lift hn a0 an u hu
    obtain ⟨i, hi, e⟩ := cross hs (z := z) (j := j) (by omega) m (by omega)
    exact ⟨j + i, by omega, by simp only [e]⟩

omit hs hn a0 an in
lemma last_neg (v : ZMod n) :
    LastPlace (fun i => ((-f i : ℤ) : ZMod n)) (-v) ↔ LastPlace (fun i => (f i : ZMod n)) v := by
  simp only [LastPlace, Int.cast_neg, neg_inj, ne_eq]
  refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h u hu
    obtain ⟨i, hi, e⟩ := h (-u) (by simpa using hu)
    exact ⟨i, hi, neg_injective e⟩
  · intro h u hu
    obtain ⟨i, hi, e⟩ := h (-u) (fun k => hu (by rw [← k, neg_neg]))
    exact ⟨i, hi, by rw [e, neg_neg]⟩

/-- Step 2, if the walker first stands beside `v` at the lift `a - n + 1`: the mirror image. -/
lemma left (h0 : f 0 = 0) {j : ℕ} (hj : f j = a - n + 1)
    (first : ∀ i < j, f i ≠ a - 1 ∧ f i ≠ a - n + 1) (visit : ∃ t, (f t : ZMod n) = a) :
    LastPlace (fun i => (f i : ZMod n)) a ↔
      ∃ m, f (j + m) = a - 1 ∧ ∀ i ≤ m, f (j + i) ≠ a - n := by
  have e : ((n - a : ℤ) : ZMod n) = -(a : ZMod n) := by simp
  have h := right (f := fun i => -f i) (a := n - a) (fun i => by have := hs i; omega) hn
    (by omega) (by omega) (by simp [h0]) (j := j) (by simp only [hj]; ring)
    (fun i hi => by have := first i hi; omega)
    (by obtain ⟨t, ht⟩ := visit; exact ⟨t, by rw [e, Int.cast_neg, ht]⟩)
  rw [e, last_neg] at h
  rw [h]
  refine exists_congr fun m => and_congr (by omega) (forall₂_congr fun i _ => ?_)
  omega

end path

/-! ### Step 3: cut the circle -/

/-- The fair game with `n - 1` coins. -/
def game (n : ℕ) (hn : 3 ≤ n) : Game := ⟨n - 1, 1 / 2, by omega, by norm_num, by norm_num⟩

lemma reach_shift (b c x k : ℤ) : Reach b {c} x = Reach (b + k) {c + k} (x + k) := by
  ext w
  simp only [Reach, mem_ofPred_eq, mem_singleton_iff]
  refine exists_congr fun m => and_congr (by omega) (forall₂_congr fun i _ => by omega)

/-- The chance to reach the other neighbour without a visit to `v`, from the right and from the left
end of the cut circle. -/
lemma way_round {n : ℕ} (hn : 3 ≤ n) (a : ℤ) :
    P.real (Reach (a - n + 1) {a} (a - 1)) = 1 / (n - 1) ∧
      P.real (Reach (a - 1) {a - n} (a - n + 1)) = 1 / (n - 1) := by
  have N : ((game n hn).N : ℤ) = n - 1 := by simp only [game]; omega
  have N' : ((game n hn).N : ℝ) = n - 1 := by exact_mod_cast congrArg (Int.cast (R := ℝ)) N
  have pos : (0 : ℝ) < n - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have ruin (x : ℕ) (hx : x ≤ (game n hn).N) : (game n hn).h x = x / (n - 1) := by
    rw [← N']; exact (((game n hn).byEquations x hx).2.2.2.1 rfl).1
  constructor
  · have g := G_lose (game n hn) (n - 2) (by simp only [game]; omega)
    rw [ruin _ (by simp only [game]; omega)] at g
    rw [reach_shift _ _ _ (n - 1 - a)]
    have e1 : a - n + 1 + (n - 1 - a) = 0 := by ring
    have e2 : a + (n - 1 - a) = ((game n hn).N : ℤ) := by rw [N]; ring
    have e3 : a - 1 + (n - 1 - a) = ((n - 2 : ℕ) : ℤ) := by omega
    rw [e1, e2, e3]
    refine Eq.trans g ?_
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    field_simp
    ring
  · have g := G_win (game n hn) 1 (by simp only [game]; omega)
    rw [ruin _ (by simp only [game]; omega)] at g
    rw [reach_shift _ _ _ (n - a)]
    have e1 : a - 1 + (n - a) = ((game n hn).N : ℤ) := by rw [N]; ring
    have e2 : a - n + (n - a) = 0 := by ring
    have e3 : a - n + 1 + (n - a) = ((1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, e3]
    refine Eq.trans g ?_
    norm_num

section chance
variable (n : ℕ) (a : ℤ)

/-- The two lifts of the neighbours of `v`. -/
def side (b : Bool) : ℤ := if b then a - 1 else a - n + 1

/-- The walker first stands beside `v` at the time `j`, on the side `b`. -/
def Beside (p : ℕ × Bool) : Set (ℕ → ℤ) :=
  {w | S w p.1 = side n a p.2 ∧ ∀ i < p.1, S w i ≠ a - 1 ∧ S w i ≠ a - n + 1}

/-- From there he gets to the other neighbour without a visit to `v`. -/
def Round (b : Bool) : Set (ℕ → ℤ) :=
  if b then Reach (a - n + 1) {a} (a - 1) else Reach (a - 1) {a - n} (a - n + 1)

lemma early (p : ℕ × Bool) : Early p.1 (Beside n a p) := by
  constructor
  · have : Beside n a p = {w | S w p.1 = side n a p.2} ∩
        ⋂ i, ⋂ _ : i < p.1, {w | S w i ≠ a - 1 ∧ S w i ≠ a - n + 1} := by
      ext w; simp [Beside]
    rw [this]
    refine (measurable_S _ (MeasurableSet.of_discrete (s := {z | z = side n a p.2}))).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        measurable_S i (MeasurableSet.of_discrete (s := {z | z ≠ a - 1 ∧ z ≠ a - n + 1})))
  · intro w w' e h
    have same (i : ℕ) (hi : i ≤ p.1) : S w' i = S w i :=
      Finset.sum_congr rfl fun k hk => (e k (by have := Finset.mem_range.1 hk; omega)).symm
    exact ⟨by rw [same _ le_rfl]; exact h.1, fun i hi => by rw [same i hi.le]; exact h.2 i hi⟩

lemma round_measurable (b : Bool) : MeasurableSet (Round n a b) := by
  cases b
  · exact measurable_reach (a - 1) {a - n} (a - n + 1)
  · exact measurable_reach (a - n + 1) {a} (a - 1)

variable {n} (hn : 3 ≤ n)
include hn

lemma disjoint : Pairwise (Function.onFun Disjoint (Beside n a)) := by
  rintro ⟨j, b⟩ ⟨k, c⟩ ne
  refine Set.disjoint_left.2 fun w h h' => ?_
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  simp only at h1 h2 h3 h4
  have at_side (b : Bool) : side n a b = a - 1 ∨ side n a b = a - n + 1 := by cases b <;> simp [side]
  rcases lt_trichotomy j k with l | l | l
  · have := h4 j l; have := at_side b; omega
  · subst l
    have : side n a b = side n a c := h1.symm.trans h3
    apply ne
    cases b <;> cases c <;> simp [side] at this ⊢ <;> omega
  · have := h2 k l; have := at_side c; omega

/-- Step 3: for `0 < a < n` the place of `a` is the last one with the chance `1 / (n - 1)`. -/
lemma chance (a0 : 0 < a) (an : a < n) :
    P {w | LastPlace (fun i => ((S w i : ℤ) : ZMod n)) (a : ZMod n)} =
      ENNReal.ofReal (1 / (n - 1)) := by
  have : NeZero n := ⟨by omega⟩
  have good : ∀ᵐ w ∂P, (∀ i, S w (i + 1) = S w i + 1 ∨ S w (i + 1) = S w i - 1) ∧
      ∃ t, ((S w t : ℤ) : ZMod n) = a := by
    filter_upwards [almost_steps, every_place (n := n)] with w h1 h2
    refine ⟨fun i => ?_, h2 a⟩
    have e : S w (i + 1) = S w i + w i := Finset.sum_range_succ _ _
    have := h1 i
    omega
  -- almost surely the walker stands beside `v` at some time
  have cover : P (⋃ p, Beside n a p) = 1 := by
    rw [← mem_ae_iff_prob_eq_one (MeasurableSet.iUnion fun p => (early n a p).1)]
    filter_upwards [good] with w h
    obtain ⟨hs, t, ht⟩ := h
    have ex : ∃ j, S w j = a - 1 ∨ S w j = a - n + 1 := by
      by_contra! c
      have := between (f := S w) hs (L := a - n + 1) (R := a - 1) (by simp; omega) (j := t)
        (fun i _ => c i) t le_rfl
      exact not_place this ht
    classical
    have least := fun i (hi : i < Nat.find ex) => not_or.1 (Nat.find_min ex hi)
    rcases Nat.find_spec ex with e | e
    · exact mem_iUnion.2 ⟨(Nat.find ex, true), by simpa [side] using e, least⟩
    · exact mem_iUnion.2 ⟨(Nat.find ex, false), by simpa [side] using e, least⟩
  have equal (b : Bool) : P (Round n a b) = ENNReal.ofReal (1 / (n - 1)) := by
    cases b
    · rw [← (way_round hn a).2, ofReal_measureReal]; rfl
    · rw [← (way_round hn a).1, ofReal_measureReal]; rfl
  -- from the first such time on the walk starts afresh
  have split : P {w | LastPlace (fun i => ((S w i : ℤ) : ZMod n)) (a : ZMod n)} =
      P (⋃ p, Beside n a p ∩ later p.1 ⁻¹' Round n a p.2) := by
    refine measure_congr ?_
    have full : ∀ᵐ w ∂P, w ∈ ⋃ p, Beside n a p :=
      (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion fun p => (early n a p).1)).2 cover
    filter_upwards [good, full] with w h hw
    obtain ⟨hs, visit⟩ := h
    have here (p : ℕ × Bool) (hp : w ∈ Beside n a p) :
        LastPlace (fun i => ((S w i : ℤ) : ZMod n)) (a : ZMod n) ↔ later p.1 w ∈ Round n a p.2 := by
      obtain ⟨j, b⟩ := p
      obtain ⟨h1, h2⟩ := hp
      cases b
      · have h1 : S w j = a - n + 1 := h1
        rw [left hs hn a0 an rfl h1 h2 visit]
        simp only [Round, Reach, S_add, h1, mem_ofPred_eq, mem_singleton_iff, Bool.false_eq_true,
          ite_false]
      · have h1 : S w j = a - 1 := h1
        rw [right hs hn a0 an rfl h1 h2 visit]
        simp only [Round, Reach, S_add, h1, mem_ofPred_eq, mem_singleton_iff, ite_true]
    obtain ⟨p, hp⟩ := mem_iUnion.1 hw
    constructor
    · exact fun l => mem_iUnion.2 ⟨p, hp, (here p hp).1 l⟩
    · intro l
      obtain ⟨p', hp', r⟩ := mem_iUnion.1 l
      exact (here p' hp').2 r
  rw [split, measure_iUnion
    (fun p p' ne => (disjoint a hn ne).mono inter_subset_left inter_subset_left)
    fun p => (early n a p).1.inter (measurable_later p.1 (round_measurable n a p.2))]
  simp_rw [cut (coin (1 / 2)) (early n a _) (round_measurable n a _), equal]
  rw [ENNReal.tsum_mul_right, ← measure_iUnion (disjoint a hn) fun p => (early n a p).1, cover,
    one_mul]

end chance

/-- prob.chains.last-on-circle.proof. For independent steps `1` and `-1` with the chances `1/2` on any
probability space, the walker is at the time `t` at the place of the sum of the first `t` steps. Almost
surely every place is visited, and each `v ≠ 0` is the last one with the chance `1 / (n - 1)`. -/
theorem last_on_circle {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : ℕ → Ω → ℤ} (h : Steps μ s (1 / 2)) {n : ℕ} (hn : 3 ≤ n) :
    let X : ℕ → Ω → ZMod n := fun t ω => ((∑ i ∈ Finset.range t, s i ω : ℤ) : ZMod n)
    (∀ᵐ ω ∂μ, ∀ v, ∃ t, X t ω = v) ∧
      ∀ v ≠ 0, μ.real {ω | LastPlace (fun t => X t ω) v} = 1 / (n - 1) := by
  intro X
  have : NeZero n := ⟨by omega⟩
  constructor
  · have all := every_place (n := n)
    rw [P, ← N12Walks.Cut.law (coin (1 / 2)) h.meas h.indep h.step_law] at all
    exact ae_of_ae_map (Measurable.of_eval h.meas).aemeasurable all
  · intro v hv
    have val : 0 < v.val := Nat.pos_of_ne_zero fun e => hv ((ZMod.val_eq_zero v).1 e)
    have c := chance (v.val : ℤ) hn (by exact_mod_cast val) (by exact_mod_cast v.val_lt)
    have e : (((v.val : ℕ) : ℤ) : ZMod n) = v := by simp
    rw [e] at c
    have m : MeasurableSet {w : ℕ → ℤ | LastPlace (fun i => ((S w i : ℤ) : ZMod n)) v} := by
      have at_place (i : ℕ) (u : ZMod n) : MeasurableSet {w : ℕ → ℤ | ((S w i : ℤ) : ZMod n) = u} := by
        simpa using measurable_place 0 u i
      have : {w : ℕ → ℤ | LastPlace (fun i => ((S w i : ℤ) : ZMod n)) v} =
          ⋃ t, {w | ((S w t : ℤ) : ZMod n) = v} ∩
            ((⋂ i, ⋂ _ : i < t, {w | ((S w i : ℤ) : ZMod n) = v}ᶜ) ∩
              ⋂ u, ⋂ _ : u ≠ v, ⋃ i, ⋃ _ : i < t, {w | ((S w i : ℤ) : ZMod n) = u}) := by
        ext w; simp [LastPlace]
      rw [this]
      exact MeasurableSet.iUnion fun t => (at_place t v).inter
        ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (at_place i v).compl).inter
          (MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun i =>
            MeasurableSet.iUnion fun _ => at_place i u))
    have := h.chance m
    rw [c] at this
    have pos : (0 : ℝ) ≤ 1 / (n - 1) := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_nonneg zero_le_one (by linarith)
    rw [measureReal_def]
    exact (congrArg ENNReal.toReal this).trans (ENNReal.toReal_ofReal pos)

/-- Such steps exist. -/
theorem exists_steps : Steps P (fun i (w : ℕ → ℤ) => w i) (1 / 2) :=
  canonical (by norm_num) (by norm_num)

end Arche.Lessons.Next.N12Chains.LastOnCircle
