import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic

/-!
# The walk on a graph

`IsWalk G a P X` says that the random vertices `X 0, X 1, …` on a probability space start at `a`, and
that after every course of the first `n` steps each neighbour of the present vertex is the next one
with the same conditional chance. `exists_walk` constructs such a walk. The chance to reach a set `A`
without having met a set `B` is the limit of finite averages (`W`), and this limit is governed by the
first step.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.GraphWalk
open MeasureTheory Set Filter Topology

variable {V : Type*}

/-- Every vertex has only finitely many neighbours. -/
class LF (G : SimpleGraph V) : Prop where
  fin : ∀ x, (G.neighborSet x).Finite

/-- The finite set of the neighbours of `x`. -/
def nb (G : SimpleGraph V) [LF G] (x : V) : Finset V := (LF.fin (G := G) x).toFinset

/-- The number of the neighbours of `x`. -/
def deg (G : SimpleGraph V) [LF G] (x : V) : ℕ := (nb G x).card

instance (G : SimpleGraph V) [Finite V] : LF G := ⟨fun _ => Set.toFinite _⟩

@[simp] lemma mem_nb {G : SimpleGraph V} [LF G] {x y : V} : y ∈ nb G x ↔ G.Adj x y := by
  simp [nb]

/-- A walk that starts at `a` and goes in each step to one of the neighbours, each with the same
chance, independently of the past: for every course `x 0, …, x n` of the first steps and every
neighbour `y` of `x n`, the chance of this course followed by `y` is the chance of the course divided
by the number of the neighbours of `x n`. -/
structure IsWalk (G : SimpleGraph V) [LF G] (a : V) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → V) : Prop where
  prob : IsProbabilityMeasure P
  meas : ∀ n v, MeasurableSet {ω | X n ω = v}
  start : ∀ᵐ ω ∂P, X 0 ω = a
  step : ∀ (n : ℕ) (x : ℕ → V) (y : V), G.Adj (x n) y →
    P.real {ω | (∀ i ≤ n, X i ω = x i) ∧ X (n + 1) ω = y} =
      P.real {ω | ∀ i ≤ n, X i ω = x i} / deg G (x n)

/-- The event that the walker returns to `a`. -/
def returns {Ω : Type*} (X : ℕ → Ω → V) (a : V) : Set Ω := {ω | ∃ n, 1 ≤ n ∧ X n ω = a}

/-! ## Averages over the first steps -/

section averages
variable (G : SimpleGraph V) [LF G] (A B : Set V)

open Classical in
/-- The chance to reach `A` in at most `n` steps without having met `B`, by the first step. -/
def w : ℕ → V → ℝ
  | 0, x => if x ∈ B then 0 else if x ∈ A then 1 else 0
  | n + 1, x => if x ∈ B then 0 else if x ∈ A then 1 else (∑ y ∈ nb G x, w n y) / deg G x

/-- The limit of `w`. -/
def W (x : V) : ℝ := ⨆ n, w G A B n x

variable {G A B}

lemma avg_le {x : V} {f : V → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ y, f y ≤ c) :
    (∑ y ∈ nb G x, f y) / deg G x ≤ c := by
  refine div_le_of_le_mul₀ (by positivity) hc ?_
  calc ∑ y ∈ nb G x, f y ≤ ∑ _y ∈ nb G x, c := Finset.sum_le_sum fun y _ => h y
    _ = c * deg G x := by simp [deg, mul_comm]

lemma w_mem (n : ℕ) (x : V) : 0 ≤ w G A B n x ∧ w G A B n x ≤ 1 := by
  induction n generalizing x with
  | zero => rw [w]; split_ifs <;> simp
  | succ n ih =>
    rw [w]
    split_ifs
    · simp
    · simp
    · exact ⟨div_nonneg (Finset.sum_nonneg fun y _ => (ih y).1) (by positivity),
        avg_le zero_le_one fun y => (ih y).2⟩

lemma w_mono (x : V) : Monotone fun n => w G A B n x := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n generalizing x with
  | zero =>
    have := (w_mem (G := G) (A := A) (B := B) 1 x).1
    by_cases hB : x ∈ B
    · simp [w, hB]
    by_cases hA : x ∈ A
    · simp [w, hA, hB]
    · simpa [w, hA, hB] using this
  | succ n ih =>
    rw [w, w]
    split_ifs
    · rfl
    · rfl
    · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ih y) (by positivity)

lemma w_lim (x : V) : Tendsto (fun n => w G A B n x) atTop (𝓝 (W G A B x)) :=
  tendsto_atTop_ciSup (w_mono x) ⟨1, by rintro _ ⟨n, rfl⟩; exact (w_mem n x).2⟩

lemma W_mem (x : V) : 0 ≤ W G A B x ∧ W G A B x ≤ 1 :=
  ⟨ge_of_tendsto' (w_lim x) fun n => (w_mem n x).1, le_of_tendsto' (w_lim x) fun n => (w_mem n x).2⟩

lemma W_B {x : V} (h : x ∈ B) : W G A B x = 0 :=
  tendsto_nhds_unique (w_lim x) (tendsto_const_nhds.congr fun n => by cases n <;> simp [w, h])

lemma W_A {x : V} (h : x ∈ A) (h' : x ∉ B) : W G A B x = 1 :=
  tendsto_nhds_unique (w_lim x) (tendsto_const_nhds.congr fun n => by cases n <;> simp [w, h, h'])

/-- Outside `A` and `B` the limit is the mean of its values at the neighbours. -/
lemma W_avg {x : V} (h : x ∉ A) (h' : x ∉ B) :
    W G A B x = (∑ y ∈ nb G x, W G A B y) / deg G x := by
  refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (w_lim x)) ?_
  simp only [w, h, h', ite_false]
  exact (tendsto_finsetSum _ fun y _ => w_lim y).div_const _

/-- A function that is `0` outside a finite set `S` of vertices, and in `S` the mean of its values at
the neighbours, is nowhere positive, if some vertex lies outside `S`. -/
lemma nonpos_of_avg (conn : G.Connected) {S : Set V} (fin : S.Finite) {z : V} (hz : z ∉ S)
    {u : V → ℝ} (zero : ∀ x ∉ S, u x = 0) (avg : ∀ x ∈ S, u x = (∑ y ∈ nb G x, u y) / deg G x)
    (x : V) : u x ≤ 0 := by
  by_contra! pos
  have hx : x ∈ S := by by_contra h; exact pos.ne' (zero x h)
  obtain ⟨t, _, ht⟩ := Set.exists_max_image S u fin ⟨x, hx⟩
  have tpos : 0 < u t := pos.trans_le (ht x hx)
  have top (y : V) : u y ≤ u t := by
    by_cases h : y ∈ S
    · exact ht y h
    · rw [zero y h]; exact tpos.le
  have all : u z = u t := by
    have path := (G.reachable_iff_reflTransGen t z).1 (conn t z)
    clear hz
    induction path with
    | refl => rfl
    | @tail p q _ edge ih =>
      have hp : p ∈ S := by by_contra h; rw [zero p h] at ih; exact tpos.ne ih
      have hq : q ∈ nb G p := mem_nb.2 edge
      have dpos : (0 : ℝ) < deg G p := by exact_mod_cast Finset.card_pos.2 ⟨q, hq⟩
      have e := avg p hp
      rw [ih, eq_div_iff dpos.ne'] at e
      have s : ∑ y ∈ nb G p, (u t - u y) = 0 := by
        rw [Finset.sum_sub_distrib, ← e]; simp [deg, mul_comm]
      have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sub_nonneg.2 (top y)).1 s q hq
      linarith
  rw [zero z hz] at all
  exact tpos.ne all

lemma deg_pos (conn : G.Connected) [Nontrivial V] (x : V) : 0 < deg G x := by
  obtain ⟨y, hy⟩ := conn.preconnected.exists_adj_of_nontrivial x
  exact Finset.card_pos.2 ⟨y, mem_nb.2 hy⟩

/-- If `A ∪ B` is not empty and only finitely many vertices lie outside, one of the sets is reached
before the other with the chance `1`. -/
lemma W_add (conn : G.Connected) (disj : Disjoint A B) (fin : (A ∪ B)ᶜ.Finite)
    (ne : (A ∪ B).Nonempty) (x : V) : W G A B x + W G B A x = 1 := by
  obtain ⟨z, hz⟩ := ne
  by_cases nt : Nontrivial V
  swap
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.1 nt
    obtain rfl := Subsingleton.elim x z
    rcases hz with h | h
    · have h' := disjoint_left.1 disj h
      rw [W_A h h', W_B h, add_zero]
    · have h' := disjoint_right.1 disj h
      rw [W_A h h', W_B h, zero_add]
  have zero : ∀ x ∉ (A ∪ B)ᶜ, 1 - (W G A B x + W G B A x) = 0 := by
    intro x hx
    rcases notMem_compl_iff.1 hx with h | h
    · have h' := disjoint_left.1 disj h
      rw [W_A h h', W_B h]; norm_num
    · have h' := disjoint_right.1 disj h
      rw [W_A h h', W_B h]; norm_num
  have avg : ∀ x ∈ (A ∪ B)ᶜ, 1 - (W G A B x + W G B A x) =
      (∑ y ∈ nb G x, (1 - (W G A B y + W G B A y))) / deg G x := by
    intro x hx
    simp only [mem_compl_iff, mem_union, not_or] at hx
    have d : (deg G x : ℝ) ≠ 0 := by exact_mod_cast (deg_pos conn x).ne'
    have c : ∑ _y ∈ nb G x, (1 : ℝ) = deg G x := by simp [deg]
    rw [W_avg hx.1 hx.2, W_avg hx.2 hx.1, Finset.sum_sub_distrib, Finset.sum_add_distrib, c]
    field_simp
  have hz' : z ∉ (A ∪ B)ᶜ := notMem_compl_iff.2 hz
  have le := nonpos_of_avg conn fin hz' zero avg x
  have ge := nonpos_of_avg conn fin hz' (u := fun x => -(1 - (W G A B x + W G B A x)))
    (fun x hx => by simp only [zero x hx, neg_zero])
    (fun x hx => by simp only [Finset.sum_neg_distrib, neg_div, ← avg x hx]) x
  linarith

end averages

/-! ## The averages are the chances of the walk -/

section chances
variable {G : SimpleGraph V} [LF G] {a : V} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → V}

/-- The course of the first `k` steps is `x`. -/
def Pre (X : ℕ → Ω → V) (x : ℕ → V) (k : ℕ) : Set Ω := {ω | ∀ i ≤ k, X i ω = x i}

/-- From the time `k` on, `A` is reached in at most `n` steps without `B` being met. -/
def Ev (X : ℕ → Ω → V) (A B : Set V) (k n : ℕ) : Set Ω :=
  {ω | ∃ j ≤ n, X (k + j) ω ∈ A ∧ ∀ i ≤ j, X (k + i) ω ∉ B}

/-- From the time `k` on, `A` is reached without `B` being met. -/
def Reach (X : ℕ → Ω → V) (A B : Set V) (k : ℕ) : Set Ω :=
  {ω | ∃ j, X (k + j) ω ∈ A ∧ ∀ i ≤ j, X (k + i) ω ∉ B}

omit [MeasurableSpace Ω] in
lemma ev_zero {A B : Set V} {k : ℕ} {ω : Ω} :
    ω ∈ Ev X A B k 0 ↔ X k ω ∉ B ∧ X k ω ∈ A := by
  simp [Ev, and_comm]

omit [MeasurableSpace Ω] in
lemma ev_succ {A B : Set V} {k n : ℕ} {ω : Ω} :
    ω ∈ Ev X A B k (n + 1) ↔ X k ω ∉ B ∧ (X k ω ∈ A ∨ ω ∈ Ev X A B (k + 1) n) := by
  constructor
  · rintro ⟨j, hj, hA, hB⟩
    refine ⟨hB 0 (Nat.zero_le _), ?_⟩
    rcases j with _ | j
    · exact Or.inl hA
    · refine Or.inr ⟨j, by omega, by rwa [Nat.add_right_comm], fun i hi => ?_⟩
      rw [Nat.add_right_comm]; exact hB (i + 1) (by omega)
  · rintro ⟨h0, hA | ⟨j, hj, hA, hB⟩⟩
    · exact ⟨0, by omega, hA, fun i hi => by obtain rfl : i = 0 := by omega
                                             exact h0⟩
    · refine ⟨j + 1, by omega, by rwa [Nat.add_right_comm] at hA, fun i hi => ?_⟩
      rcases i with _ | i
      · exact h0
      · have := hB i (by omega)
        rwa [Nat.add_right_comm] at this

variable [Countable V]

lemma IsWalk.meas_in (h : IsWalk G a P X) (n : ℕ) (A : Set V) : MeasurableSet {ω | X n ω ∈ A} := by
  have : {ω | X n ω ∈ A} = ⋃ v ∈ A, {ω | X n ω = v} := by ext; simp
  rw [this]
  exact .biUnion A.to_countable fun v _ => h.meas n v

omit [Countable V] in
lemma IsWalk.meas_pre (h : IsWalk G a P X) (x : ℕ → V) (k : ℕ) : MeasurableSet (Pre X x k) := by
  have : Pre X x k = ⋂ i, ⋂ _ : i ≤ k, {ω | X i ω = x i} := by ext; simp [Pre]
  rw [this]
  exact .iInter fun i => .iInter fun _ => h.meas i _

lemma IsWalk.meas_ev (h : IsWalk G a P X) (A B : Set V) (k n : ℕ) :
    MeasurableSet (Ev X A B k n) := by
  have : Ev X A B k n = ⋃ j, ⋃ _ : j ≤ n, ({ω | X (k + j) ω ∈ A} ∩
      ⋂ i, ⋂ _ : i ≤ j, {ω | X (k + i) ω ∈ Bᶜ}) := by
    ext; simp only [Ev, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, exists_prop]
  rw [this]
  exact .iUnion fun j => .iUnion fun _ => (h.meas_in _ A).inter
    (.iInter fun i => .iInter fun _ => h.meas_in _ Bᶜ)

omit [MeasurableSpace Ω] [Countable V] in
lemma reach_eq (A B : Set V) (k : ℕ) : Reach X A B k = ⋃ n, Ev X A B k n := by
  ext ω
  simp only [Reach, Ev, mem_ofPred_eq, mem_iUnion]
  exact ⟨fun ⟨j, h⟩ => ⟨j, j, le_rfl, h⟩, fun ⟨_, j, _, h⟩ => ⟨j, h⟩⟩

lemma IsWalk.meas_reach (h : IsWalk G a P X) (A B : Set V) (k : ℕ) :
    MeasurableSet (Reach X A B k) := by
  rw [reach_eq]; exact .iUnion fun n => h.meas_ev A B k n

omit [MeasurableSpace Ω] [Countable V] in
open Classical in
lemma pre_update (x : ℕ → V) (k : ℕ) (y : V) :
    Pre X (Function.update x (k + 1) y) (k + 1) = Pre X x k ∩ {ω | X (k + 1) ω = y} := by
  ext ω
  simp only [Pre, mem_ofPred_eq, mem_inter_iff]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, by simpa using h (k + 1) le_rfl⟩
    rw [h i (by omega), Function.update_of_ne (by omega)]
  · rintro ⟨h, h'⟩ i hi
    rcases eq_or_ne i (k + 1) with rfl | ne
    · simpa using h'
    · rw [Function.update_of_ne ne]; exact h i (by omega)

lemma IsWalk.next_null (h : IsWalk G a P X) (pos : ∀ x, 0 < deg G x) (x : ℕ → V) (k : ℕ) :
    P.real (Pre X x k ∩ {ω | X (k + 1) ω ∉ nb G (x k)}) = 0 := by
  have := h.prob
  have m := h.meas_in (k + 1) (nb G (x k) : Set V)
  have e : P.real (Pre X x k ∩ {ω | X (k + 1) ω ∈ (nb G (x k) : Set V)}) = P.real (Pre X x k) := by
    have u : Pre X x k ∩ {ω | X (k + 1) ω ∈ (nb G (x k) : Set V)} =
        ⋃ y ∈ nb G (x k), (Pre X x k ∩ {ω | X (k + 1) ω = y}) := by ext; simp
    rw [u, measureReal_biUnion_finset]
    · rw [Finset.sum_congr rfl fun y hy => show P.real (Pre X x k ∩ {ω | X (k + 1) ω = y}) = _ from
        h.step k x y (mem_nb.1 hy)]
      have : (deg G (x k) : ℝ) ≠ 0 := by exact_mod_cast (pos _).ne'
      simp only [Finset.sum_const, nsmul_eq_mul]
      change (deg G (x k) : ℝ) * _ = _
      rw [mul_div_cancel₀ _ this]; rfl
    · intro y _ z _ ne
      exact disjoint_left.2 fun ω h1 h2 => ne (h1.2.symm.trans h2.2)
    · exact fun y _ => (h.meas_pre x k).inter (h.meas _ y)
  have s := measureReal_inter_add_sdiff (μ := P) (s := Pre X x k) m
  rw [e] at s
  have : Pre X x k ∩ {ω | X (k + 1) ω ∉ nb G (x k)} =
      Pre X x k \ {ω | X (k + 1) ω ∈ (nb G (x k) : Set V)} := by ext; simp
  rw [this]; linarith

open Classical in
/-- After a course that ends in `x k`, the next vertex is one of the neighbours. -/
lemma IsWalk.split (h : IsWalk G a P X) (pos : ∀ x, 0 < deg G x) (x : ℕ → V) (k : ℕ) {T : Set Ω}
    (mT : MeasurableSet T) : P.real (Pre X x k ∩ T) =
      ∑ y ∈ nb G (x k), P.real (Pre X (Function.update x (k + 1) y) (k + 1) ∩ T) := by
  have := h.prob
  have m := h.meas_in (k + 1) (nb G (x k) : Set V)
  have s := measureReal_inter_add_sdiff (μ := P) (s := Pre X x k ∩ T) m
  have z : P.real ((Pre X x k ∩ T) \ {ω | X (k + 1) ω ∈ (nb G (x k) : Set V)}) = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    rw [← h.next_null pos x k]
    exact measureReal_mono fun ω hω => ⟨hω.1.1, by simpa using hω.2⟩
  have u : Pre X x k ∩ T ∩ {ω | X (k + 1) ω ∈ (nb G (x k) : Set V)} =
      ⋃ y ∈ nb G (x k), (Pre X (Function.update x (k + 1) y) (k + 1) ∩ T) := by
    simp only [pre_update]
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_coe]
    constructor
    · rintro ⟨⟨p, t⟩, y⟩; exact ⟨_, y, ⟨p, rfl⟩, t⟩
    · rintro ⟨y, hy, ⟨p, e⟩, t⟩; exact ⟨⟨p, t⟩, e ▸ hy⟩
  rw [← s, z, add_zero, u, measureReal_biUnion_finset]
  · intro y _ y' _ ne
    simp only [pre_update]
    exact disjoint_left.2 fun ω h1 h2 => ne (h1.1.2.symm.trans h2.1.2)
  · exact fun y _ => (h.meas_pre _ _).inter mT

open Classical in
lemma IsWalk.pre_ev (h : IsWalk G a P X) (pos : ∀ x, 0 < deg G x) (A B : Set V) (n k : ℕ)
    (x : ℕ → V) : P.real (Pre X x k ∩ Ev X A B k n) = P.real (Pre X x k) * w G A B n (x k) := by
  have := h.prob
  have all {T : Set Ω} (e : ∀ ω, X k ω = x k → ω ∈ T) : Pre X x k ∩ T = Pre X x k :=
    inter_eq_left.2 fun ω hω => e ω (hω k le_rfl)
  have none {T : Set Ω} (e : ∀ ω, X k ω = x k → ω ∉ T) : Pre X x k ∩ T = ∅ :=
    disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun ω hω => e ω (hω k le_rfl))
  induction n generalizing k x with
  | zero =>
    rw [w]
    split_ifs with hB hA
    · rw [none fun ω e => by rw [ev_zero, e]; tauto]; simp
    · rw [all fun ω e => by rw [ev_zero, e]; tauto, mul_one]
    · rw [none fun ω e => by rw [ev_zero, e]; tauto]; simp
  | succ n ih =>
    rw [w]
    split_ifs with hB hA
    · rw [none fun ω e => by rw [ev_succ, e]; tauto]; simp
    · rw [all fun ω e => by rw [ev_succ, e]; tauto, mul_one]
    · have e : Pre X x k ∩ Ev X A B k (n + 1) = Pre X x k ∩ Ev X A B (k + 1) n := by
        ext ω
        simp only [mem_inter_iff, and_congr_right_iff]
        intro hω
        rw [ev_succ, hω k le_rfl]; tauto
      rw [e, h.split pos x k (h.meas_ev A B _ _), Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [ih (k + 1) _ (fun e => inter_eq_left.2 fun ω hω => e ω (hω _ le_rfl))
        (fun e => disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun ω hω => e ω (hω _ le_rfl))),
        pre_update]
      have := h.step k x y (mem_nb.1 hy)
      change P.real (Pre X x k ∩ {ω | X (k + 1) ω = y}) = P.real (Pre X x k) / _ at this
      rw [this, Function.update_self]; ring

/-- After a course that ends in `x k`, the chance to reach `A` without meeting `B` is `W (x k)`. -/
lemma IsWalk.pre_reach (h : IsWalk G a P X) (pos : ∀ x, 0 < deg G x) (A B : Set V) (k : ℕ)
    (x : ℕ → V) : P.real (Pre X x k ∩ Reach X A B k) = P.real (Pre X x k) * W G A B (x k) := by
  have := h.prob
  have mono : Monotone fun n => Pre X x k ∩ Ev X A B k n := fun m n hmn ω hω =>
    ⟨hω.1, let ⟨j, hj, r⟩ := hω.2; ⟨j, hj.trans hmn, r⟩⟩
  have l := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp (tendsto_measure_iUnion_atTop mono)
  rw [← inter_iUnion, ← reach_eq] at l
  refine tendsto_nhds_unique l (((w_lim (x k)).const_mul _).congr fun n => ?_)
  exact (h.pre_ev pos A B n k x).symm

omit [Countable V] in
lemma IsWalk.pre_zero (h : IsWalk G a P X) (T : Set Ω) :
    P.real (Pre X (fun _ => a) 0 ∩ T) = P.real T := by
  refine measureReal_congr ?_
  filter_upwards [h.start] with ω hω
  refine ⟨fun h => h.2, fun h => ⟨fun i hi => ?_, h⟩⟩
  obtain rfl : i = 0 := by omega
  exact hω

/-- The chance to reach `A` without meeting `B`, the start included. -/
theorem IsWalk.reach (h : IsWalk G a P X) (pos : ∀ x, 0 < deg G x) (A B : Set V) :
    P.real {ω | ∃ n, X n ω ∈ A ∧ ∀ i ≤ n, X i ω ∉ B} = W G A B a := by
  have := h.prob
  have e : {ω | ∃ n, X n ω ∈ A ∧ ∀ i ≤ n, X i ω ∉ B} = Reach X A B 0 := by simp [Reach]
  have one : P.real (Pre X (fun _ => a) 0) = 1 := by
    have := h.pre_zero univ; rwa [inter_univ, probReal_univ] at this
  rw [e, ← h.pre_zero, h.pre_reach pos, one, one_mul]

omit [MeasurableSpace Ω] [Countable V] in
lemma after_eq (A B : Set V) :
    {ω | ∃ n, 1 ≤ n ∧ X n ω ∈ A ∧ ∀ i, 1 ≤ i → i ≤ n → X i ω ∉ B} = Reach X A B 1 := by
  ext ω
  constructor
  · rintro ⟨n, hn, hA, hB⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ⟨j, hA, fun i hi => hB _ (by omega) (by omega)⟩
  · rintro ⟨j, hA, hB⟩
    refine ⟨1 + j, by omega, hA, fun i h1 hi => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact hB i (by omega)

/-- The chance to reach `A` at a time `n ≥ 1` without meeting `B` after the start: the mean over the
first step. -/
theorem IsWalk.after (h : IsWalk G a P X) (pos : ∀ x, 0 < deg G x) (A B : Set V) :
    P.real {ω | ∃ n, 1 ≤ n ∧ X n ω ∈ A ∧ ∀ i, 1 ≤ i → i ≤ n → X i ω ∉ B} =
      (∑ y ∈ nb G a, W G A B y) / deg G a := by
  classical
  have := h.prob
  have one : P.real (Pre X (fun _ => a) 0) = 1 := by
    have := h.pre_zero univ; rwa [inter_univ, probReal_univ] at this
  rw [after_eq, ← h.pre_zero, h.split pos _ 0 (h.meas_reach A B 1), Finset.sum_div]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [h.pre_reach pos, pre_update]
  have := h.step 0 (fun _ => a) y (mem_nb.1 hy)
  change P.real (Pre X (fun _ => a) 0 ∩ {ω | X (0 + 1) ω = y}) = P.real (Pre X (fun _ => a) 0) / _
    at this
  rw [this, one, Function.update_self]; ring

theorem IsWalk.returns_eq (h : IsWalk G a P X) (pos : ∀ x, 0 < deg G x) :
    P.real (returns X a) = (∑ y ∈ nb G a, W G {a} ∅ y) / deg G a := by
  rw [← h.after pos]; simp [returns]

/-- Almost surely every step goes along an edge. -/
theorem IsWalk.adj (h : IsWalk G a P X) (pos : ∀ x, 0 < deg G x) :
    ∀ᵐ ω ∂P, ∀ n, G.Adj (X n ω) (X (n + 1) ω) := by
  have := h.prob
  refine ae_all_iff.2 fun n => ?_
  have null (x : Fin (n + 1) → V) : P (Pre X (fun i => x (Fin.ofNat (n + 1) i)) n ∩
      {ω | X (n + 1) ω ∉ nb G (x (Fin.ofNat (n + 1) n))}) = 0 := by
    have := h.next_null pos (fun i => x (Fin.ofNat (n + 1) i)) n
    exact (measureReal_eq_zero_iff).1 this
  refine measure_mono_null ?_ (measure_iUnion_null null)
  intro ω hω
  have e : ∀ i ≤ n, ((Fin.ofNat (n + 1) i : Fin (n + 1)) : ℕ) = i := fun i hi => by
    simp [Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)]
  refine mem_iUnion.2 ⟨fun i => X i ω, fun i hi => ?_, ?_⟩
  · simp only [e i hi]
  · simp only [mem_ofPred_eq, e n le_rfl, mem_nb]; exact hω

end chances

/-! ## There is such a walk -/

section existence
open ProbabilityTheory

/-- On every graph on a countable set in which each vertex has a neighbour, and finitely many, there
is a walk from each vertex. The chances of the next vertex, given the course so far, are glued
together by the theorem of Ionescu-Tulcea. -/
theorem exists_walk [Countable V] (G : SimpleGraph V) [LF G] (pos : ∀ x, 0 < deg G x) (a : V) :
    ∃ (_ : MeasurableSpace (ℕ → V)) (P : Measure (ℕ → V)), IsWalk G a P (fun n ω => ω n) := by
  classical
  let _ : MeasurableSpace V := ⊤
  have : DiscreteMeasurableSpace V := ⟨fun _ => trivial⟩
  let κ (n : ℕ) : Kernel (Π _ : Finset.Iic n, V) V :=
    Kernel.ofFunOfCountable fun x =>
      Measure.uniformOfFinset (nb G (x ⟨n, by simp⟩))
  have (n : ℕ) : IsMarkovKernel (κ n) :=
    ⟨fun x => ⟨by
      change Measure.uniformOfFinset (nb G _) univ = 1
      rw [Measure.uniformOfFinset_apply]
      simp only [mem_univ, Finset.filter_true]
      exact ENNReal.div_self (by exact_mod_cast (pos _).ne') (ENNReal.natCast_ne_top _)⟩⟩
  let P : Measure (ℕ → V) := Kernel.trajMeasure (X := fun _ => V) (Measure.dirac a) κ
  have pP : IsProbabilityMeasure P := by unfold P; infer_instance
  refine ⟨inferInstance, P, pP, fun n v => ?_, ?_, fun n x y hy => ?_⟩
  · exact measurableSet_eq_fun (measurable_pi_apply n) measurable_const
  · have m : P.map (Preorder.frestrictLe 0) =
        (Measure.dirac a).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => V)).symm := by
      unfold P Kernel.trajMeasure
      rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
        Measure.id_comp]
    have m' : ∀ᵐ z ∂(P.map (Preorder.frestrictLe (π := fun _ => V) 0)), z ⟨0, by simp⟩ = a := by
      rw [m, Measure.map_dirac' (MeasurableEquiv.measurable _),
        ae_dirac_iff (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)]
      rfl
    exact ae_of_ae_map (by fun_prop) m'
  · let r : Π _ : Finset.Iic n, V := fun i => x i
    have key := congrArg (fun μ => μ ({r} ×ˢ {y}))
      (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ => V) (μ₀ := Measure.dirac a) (κ := κ) (a := n))
    rw [Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
      Measure.map_apply (by fun_prop) ((measurableSet_singleton _).prod (measurableSet_singleton _)),
      lintegral_singleton, Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at key
    have e1 : (Preorder.frestrictLe (π := fun _ => V) n) ⁻¹' {r} = {ω | ∀ i ≤ n, ω i = x i} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, funext_iff, mem_ofPred_eq]
      exact ⟨fun h i hi => h ⟨i, Finset.mem_Iic.2 hi⟩, fun h i => h i (Finset.mem_Iic.1 i.2)⟩
    have e2 : (fun ω : ℕ → V => (Preorder.frestrictLe (π := fun _ => V) n ω, ω (n + 1))) ⁻¹'
        ({r} ×ˢ {y}) = {ω | (∀ i ≤ n, ω i = x i) ∧ ω (n + 1) = y} := by
      ext ω
      have := Set.ext_iff.1 e1 ω
      simp only [mem_preimage, mem_prod, mem_singleton_iff, mem_ofPred_eq] at this ⊢
      rw [this]
    rw [e1, e2] at key
    have k : κ n r {y} = (deg G (x n) : ENNReal)⁻¹ := by
      exact Measure.uniformOfFinset_apply_singleton_of_mem (mem_nb.2 hy)
    rw [k] at key
    rw [Measure.real, Measure.real]
    change ENNReal.toReal (P _) = _
    rw [← key, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_comm]
    rfl

end existence

end Arche.Lessons.Next.N12Walks.GraphWalk
