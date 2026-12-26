import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-!
# Walkers on a row of dice

The places are integers. At every place `n` of a set `A` lies a fair die, and these dice are
independent (`FairOn`). A row that begins at `1` has `A = {n | 1 ≤ n}`; a row without a beginning
has `A = univ`. Dice at places outside `A` are never read, and nothing is assumed of them.
The core of the file is written for six walkers who begin at `a, …, a + 5`, for any integer `a`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Chains.DiceRow
open MeasureTheory ProbabilityTheory

/-- A row of dice: the face `v : Fin 6` at a place stands for the number `v + 1`. -/
abbrev Row := ℤ → Fin 6

/-- The number that the die at the place `n` shows, one of `1, …, 6`. -/
def die (z : Row) (n : ℤ) : ℤ := (z n : ℤ) + 1

/-- A walker who stands at `n` goes to `n + Z_n`. -/
def next (z : Row) (n : ℤ) : ℤ := n + die z n

/-- The set of all places visited by the walker who begins at `i`, with `i` included. -/
def visits (z : Row) (i : ℤ) : Set ℤ := {p | ∃ k : ℕ, (next z)^[k] i = p}

/-- One move of a pair: if the walkers are apart, the one who is behind moves. -/
def move (z : Row) (s : ℤ × ℤ) : ℤ × ℤ :=
  if s.1 = s.2 then s else if s.1 < s.2 then (next z s.1, s.2) else (s.1, next z s.2)

/-- The places of two walkers after `j` moves. -/
def pair (z : Row) (s : ℤ × ℤ) (j : ℕ) : ℤ × ℤ := (move z)^[j] s

/-! ### The paths, for a fixed row -/

lemma die_bounds (z : Row) (n : ℤ) : 1 ≤ die z n ∧ die z n ≤ 6 := by
  have := (z n).isLt; unfold die; omega

lemma pair_succ (z : Row) (s : ℤ × ℤ) (j : ℕ) : pair z s (j + 1) = move z (pair z s j) :=
  Function.iterate_succ_apply' _ _ _

lemma self_mem (z : Row) (i : ℤ) : i ∈ visits z i := ⟨0, rfl⟩

lemma next_mem {z : Row} {i p : ℤ} (h : p ∈ visits z i) : next z p ∈ visits z i := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k + 1, Function.iterate_succ_apply' _ _ _⟩

/-- Who comes to `p` visits all that is visited from `p`. -/
lemma mem_trans {z : Row} {i p q : ℤ} (h : p ∈ visits z i) (hq : q ∈ visits z p) :
    q ∈ visits z i := by
  obtain ⟨k, rfl⟩ := hq
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact next_mem ih

lemma le_iterate (z : Row) (i : ℤ) (k : ℕ) : i ≤ (next z)^[k] i := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', next]
    have := die_bounds z ((next z)^[k] i); omega

lemma le_of_mem {z : Row} {i p : ℤ} (h : p ∈ visits z i) : i ≤ p := by
  obtain ⟨k, rfl⟩ := h; exact le_iterate z i k

/-- The place alone decides how one goes on: from a visited place `p` on, the walker visits
just what is visited from `p`. -/
lemma mem_iff {z : Row} {i p q : ℤ} (h : p ∈ visits z i) (pq : p ≤ q) :
    q ∈ visits z i ↔ q ∈ visits z p := by
  refine ⟨?_, mem_trans h⟩
  rintro ⟨l, rfl⟩
  obtain ⟨k, rfl⟩ := h
  rcases le_total k l with c | c
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le c
    exact ⟨m, by rw [add_comm, Function.iterate_add_apply]⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le c
    have e : (next z)^[l + m] i = (next z)^[m] ((next z)^[l] i) := by
      rw [add_comm, Function.iterate_add_apply]
    have : (next z)^[l] i = (next z)^[l + m] i := le_antisymm (e ▸ le_iterate z _ m) pq
    rw [← this]; exact self_mem z _

/-- The two walkers of a pair stand at places that they visit. -/
lemma pair_mem (z : Row) (s : ℤ × ℤ) (j : ℕ) :
    (pair z s j).1 ∈ visits z s.1 ∧ (pair z s j).2 ∈ visits z s.2 := by
  induction j with
  | zero => exact ⟨self_mem z _, self_mem z _⟩
  | succ j ih =>
    rw [pair_succ, move]
    split_ifs
    exacts [ih, ⟨next_mem ih.1, ih.2⟩, ⟨ih.1, next_mem ih.2⟩]

/-- Step 1: while the walkers are apart, their distance is at most `5`. -/
lemma gap (z : Row) {s : ℤ × ℤ} (h : |s.1 - s.2| ≤ 5) (j : ℕ) :
    |(pair z s j).1 - (pair z s j).2| ≤ 5 := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [pair_succ, move]
    generalize pair z s j = t at ih ⊢
    have b1 := die_bounds z t.1
    have b2 := die_bounds z t.2
    rw [abs_le] at ih
    split_ifs
    · exact abs_le.2 ih
    all_goals simp only [next, abs_le]; omega

/-- Step 1: the place from which a move is made lies behind both places after the move. -/
lemma behind_lt (z : Row) {t : ℤ × ℤ} (h : t.1 ≠ t.2) :
    min t.1 t.2 < min (move z t).1 (move z t).2 := by
  have b1 := die_bounds z t.1
  have b2 := die_bounds z t.2
  rw [move, if_neg h]
  split_ifs <;> simp only [next] <;> omega

/-- Step 1: from a distance `g` between `1` and `5` the walkers come together exactly if the die
under the one who is behind shows `g`. -/
lemma meet_iff (z : Row) {t : ℤ × ℤ} (h : t.1 ≠ t.2) :
    (move z t).1 = (move z t).2 ↔ die z (min t.1 t.2) = |t.1 - t.2| := by
  rw [move, if_neg h]
  split_ifs with c
  · rw [min_eq_left c.le, abs_of_neg (by omega)]; simp only [next]; omega
  · rw [min_eq_right (by omega), abs_of_pos (by omega)]; simp only [next]; omega

lemma apart_before (z : Row) {t : ℤ × ℤ} (h : (move z t).1 ≠ (move z t).2) : t.1 ≠ t.2 := by
  intro e; rw [move, if_pos e] at h; exact h e

lemma behind_le (z : Row) (s : ℤ × ℤ) (j : ℕ) :
    min s.1 s.2 ≤ min (pair z s j).1 (pair z s j).2 := by
  have h := pair_mem z s j
  exact min_le_min (le_of_mem h.1) (le_of_mem h.2)

/-- Step 2: each move adds at most `6` to the sum of the two places. -/
lemma sum_le (z : Row) (s : ℤ × ℤ) (j : ℕ) :
    (pair z s j).1 + (pair z s j).2 ≤ s.1 + s.2 + 6 * j := by
  induction j with
  | zero => simp [pair]
  | succ j ih =>
    rw [pair_succ, move]
    generalize pair z s j = t at ih ⊢
    have b1 := die_bounds z t.1
    have b2 := die_bounds z t.2
    push_cast
    split_ifs <;> simp only [next] <;> omega

/-! ### Events that are settled by the dice before a place -/

/-- The set `E` of rows is settled by the dice at the places `a ≤ i < m`. -/
def Settled (a m : ℤ) (E : Set Row) : Prop :=
  ∀ x y : Row, (∀ i, a ≤ i → i < m → x i = y i) → (x ∈ E ↔ y ∈ E)

/-- Step 1: that the walkers stand at the different places `t` after `j` moves is settled by the
dice before the one who is behind. So the die under him has not been read before. -/
lemma unread {a : ℤ} {s t : ℤ × ℤ} (ha : a ≤ min s.1 s.2) (ht : t.1 ≠ t.2) (j : ℕ) :
    Settled a (min t.1 t.2) {z | pair z s j = t} := by
  suffices H : ∀ (x y : Row), (∀ i, a ≤ i → i < min t.1 t.2 → x i = y i) →
      pair x s j = t → pair y s j = t from
    fun x y h => ⟨H x y h, H y x fun i h1 h2 => (h i h1 h2).symm⟩
  induction j generalizing t with
  | zero => exact fun _ _ _ h => h
  | succ j ih =>
    intro x y h e
    rw [pair_succ] at e ⊢
    have d : (pair x s j).1 ≠ (pair x s j).2 := apart_before x (by rw [e]; exact ht)
    have lt := behind_lt x d
    have le := ha.trans (behind_le x s j)
    rw [e] at lt
    rw [ih d x y (fun i h1 h2 => h i h1 (h2.trans lt)) rfl, ← e]
    generalize pair x s j = u at d lt le ⊢
    have hx := h _ le lt
    rw [move, move, if_neg d, if_neg d]
    split_ifs with c
    · rw [min_eq_left c.le] at hx; simp only [next, die, hx]
    · rw [min_eq_right (by omega)] at hx; simp only [next, die, hx]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : ℤ → Ω → Fin 6} {A : Set ℤ}

/-- The dice at the places of `A` are independent and fair. -/
structure FairOn (μ : Measure Ω) (A : Set ℤ) (D : ℤ → Ω → Fin 6) : Prop where
  meas : ∀ n ∈ A, Measurable (D n)
  indep : iIndepFun (fun n : A => D n) μ
  fair : ∀ n ∈ A, ∀ v, μ.real {ω | D n ω = v} = 1 / 6

lemma FairOn.mono {B : Set ℤ} (h : FairOn μ A D) (BA : B ⊆ A) : FairOn μ B D where
  meas n hn := h.meas n (BA hn)
  indep := h.indep.precomp (g := Set.inclusion BA) (Set.inclusion_injective BA)
  fair n hn := h.fair n (BA hn)

/-- The row of dice in the outcome `ω`. -/
def row (D : ℤ → Ω → Fin 6) (ω : Ω) : Row := fun n => D n ω

/-- An event settled by finitely many dice, as an event about their joint result. -/
lemma settled_eq {a m : ℤ} {E : Set Row} (hE : Settled a m E) (T : Finset A)
    (hT : ∀ n : A, a ≤ n → n < m → n ∈ T) (aA : ∀ n, a ≤ n → n ∈ A) :
    ∃ F : Set (T → Fin 6), {ω | row D ω ∈ E} = (fun ω (n : T) => D n ω) ⁻¹' F := by
  classical
  refine ⟨{w | (fun n => if h : ∃ q : n ∈ A, (⟨n, q⟩ : A) ∈ T then w ⟨⟨n, h.1⟩, h.2⟩ else 0) ∈ E},
    ?_⟩
  ext ω
  refine hE _ _ fun i h1 h2 => ?_
  have q : ∃ q : i ∈ A, (⟨i, q⟩ : A) ∈ T := ⟨aA i h1, hT _ h1 h2⟩
  simp [row, q]

/-- The places `a ≤ n < m`, as places of the row. -/
def before (a m : ℤ) (aA : ∀ n, a ≤ n → n ∈ A) : Finset A :=
  (Finset.Ico a m).attach.map
    ⟨fun n => ⟨n, aA n (Finset.mem_Ico.1 n.2).1⟩, fun x y h => Subtype.ext (by simpa using h)⟩

lemma mem_before {a m : ℤ} (aA : ∀ n, a ≤ n → n ∈ A) (n : A) :
    n ∈ before a m aA ↔ a ≤ n ∧ (n : ℤ) < m := by
  simp only [before, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Function.Embedding.coeFn_mk, Finset.mem_Ico]
  exact ⟨by rintro ⟨x, h, rfl⟩; exact h, fun h => ⟨n, h, rfl⟩⟩

lemma settled_meas {a m : ℤ} {E : Set Row} (h : FairOn μ (Set.Ici a) D) (hE : Settled a m E) :
    MeasurableSet {ω | row D ω ∈ E} := by
  obtain ⟨F, hF⟩ := settled_eq (A := Set.Ici a) (D := D) hE (before a m fun _ h => h)
    (fun n h1 h2 => (mem_before _ n).2 ⟨h1, h2⟩) fun _ h => h
  rw [hF]
  exact (Measurable.of_eval fun n : before a m fun _ h => h => h.meas _ n.1.2) .of_discrete

/-- A die that has not been read is independent of all that has happened before. -/
theorem fresh {a m : ℤ} {E : Set Row} (h : FairOn μ (Set.Ici a) D) (hE : Settled a m E)
    (am : a ≤ m) (B : Set (Fin 6)) :
    μ ({ω | row D ω ∈ E} ∩ {ω | D m ω ∈ B}) = μ {ω | row D ω ∈ E} * μ {ω | D m ω ∈ B} := by
  classical
  let T := before (A := Set.Ici a) a m fun _ h => h
  obtain ⟨F, hF⟩ := settled_eq (A := Set.Ici a) (D := D) hE T
    (fun n h1 h2 => (mem_before _ n).2 ⟨h1, h2⟩) fun _ h => h
  let m' : Set.Ici a := ⟨m, am⟩
  have dis : Disjoint T {m'} := by
    rw [Finset.disjoint_singleton_right]
    exact fun q => lt_irrefl m ((mem_before _ m').1 q).2
  have ind := h.indep.indepFun_finset T {m'} dis fun n => h.meas n n.2
  have := ind.measure_inter_preimage_eq_mul F {w | w ⟨m', Finset.mem_singleton_self _⟩ ∈ B}
    .of_discrete .of_discrete
  rw [hF]
  exact this

/-- The chance that a die shows one of the numbers in `B`. -/
lemma die_chance (h : FairOn μ A D) {n : ℤ} (hn : n ∈ A) (B : Finset (Fin 6)) :
    μ.real {ω | D n ω ∈ B} = B.card / 6 := by
  have := h.indep.isProbabilityMeasure
  have e : {ω | D n ω ∈ B} = ⋃ v ∈ B, {ω | D n ω = v} := by ext ω; simp
  rw [e, measureReal_biUnion_finset]
  · rw [Finset.sum_congr rfl fun v _ => h.fair n hn v]; simp; ring
  · intro v _ w _ ne
    exact Set.disjoint_left.mpr fun ω h1 h2 => ne (h1.symm.trans h2)
  · exact fun v _ => h.meas n hn (measurableSet_singleton v)

/-! ### The chances -/

/-- The event that the two walkers are apart after `j` moves. -/
def Apart (D : ℤ → Ω → Fin 6) (s : ℤ × ℤ) (j : ℕ) : Set Ω :=
  {ω | (pair (row D ω) s j).1 ≠ (pair (row D ω) s j).2}

/-- Two different places at a distance of at most `5`. -/
abbrev Near := {t : ℤ × ℤ // t.1 ≠ t.2 ∧ |t.1 - t.2| ≤ 5}

omit [MeasurableSpace Ω] in
lemma apart_eq {s : ℤ × ℤ} (hs : |s.1 - s.2| ≤ 5) (j : ℕ) :
    Apart D s j = ⋃ t : Near, {ω | pair (row D ω) s j = t} := by
  ext ω
  simp only [Apart, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun h => ⟨⟨_, h, gap _ hs j⟩, rfl⟩, fun ⟨t, e⟩ => by rw [e]; exact t.2.1⟩

lemma apart_meas {a : ℤ} {s : ℤ × ℤ} (h : FairOn μ (Set.Ici a) D) (ha : a ≤ min s.1 s.2)
    (hs : |s.1 - s.2| ≤ 5) (j : ℕ) : MeasurableSet (Apart D s j) := by
  rw [apart_eq hs]
  exact .iUnion fun t => settled_meas h (unread ha t.2.1 j)

/-- Step 1: whatever happened before, a move fails to bring the walkers together with the
chance `5/6`: five of the six numbers of an unread die do so. -/
lemma one_move {a : ℤ} {s : ℤ × ℤ} (h : FairOn μ (Set.Ici a) D) (ha : a ≤ min s.1 s.2)
    (j : ℕ) (t : Near) :
    μ ({ω | pair (row D ω) s j = t} ∩ Apart D s (j + 1)) =
      μ {ω | pair (row D ω) s j = t} * ENNReal.ofReal (5 / 6) := by
  have := h.indep.isProbabilityMeasure
  obtain ⟨t, ne, le⟩ := t
  by_cases am : a ≤ min t.1 t.2
  swap
  · have : {ω | pair (row D ω) s j = t} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro rfl
      exact am (ha.trans (behind_le _ s j))
    simp [this]
  have pos : 1 ≤ |t.1 - t.2| := Int.one_le_abs (sub_ne_zero.2 ne)
  let g : Fin 6 := ⟨(|t.1 - t.2| - 1).toNat, by omega⟩
  let B : Finset (Fin 6) := {g}ᶜ
  have e : {ω | pair (row D ω) s j = t} ∩ Apart D s (j + 1) =
      {ω | pair (row D ω) s j = t} ∩ {ω | D (min t.1 t.2) ω ∈ (B : Set (Fin 6))} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Apart, pair_succ]
    refine and_congr_right fun e => ?_
    rw [e, ne_eq, meet_iff _ ne]
    simp only [B, Finset.coe_compl, Finset.coe_singleton, Set.mem_compl_iff,
      Set.mem_singleton_iff, not_iff_not, die, row, Fin.ext_iff, g]
    omega
  rw [e]
  refine (fresh h (unread ha ne j) am _).trans ?_
  congr 1
  have c := die_chance h (n := min t.1 t.2) am B
  rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin] at c
  rw [← ofReal_measureReal]
  exact congrArg _ (c.trans (by norm_num))

/-- Part (a), for a row that begins anywhere. -/
theorem apart_chance {a : ℤ} {s : ℤ × ℤ} (h : FairOn μ (Set.Ici a) D) (ha : a ≤ min s.1 s.2)
    (ne : s.1 ≠ s.2) (hs : |s.1 - s.2| ≤ 5) (j : ℕ) :
    μ.real (Apart D s j) = (5 / 6) ^ j := by
  have := h.indep.isProbabilityMeasure
  have key (j : ℕ) : μ (Apart D s (j + 1)) = μ (Apart D s j) * ENNReal.ofReal (5 / 6) := by
    have dis : Pairwise (Function.onFun Disjoint
        fun t : Near => {ω | pair (row D ω) s j = t}) := fun t u tu =>
      Set.disjoint_left.mpr fun ω h1 h2 => tu (Subtype.ext (h1.symm.trans h2))
    have ms (t : Near) := settled_meas h (unread ha t.2.1 j)
    have e : Apart D s (j + 1) =
        ⋃ t : Near, {ω | pair (row D ω) s j = t} ∩ Apart D s (j + 1) := by
      rw [← Set.iUnion_inter, ← apart_eq hs, Set.right_eq_inter]
      intro ω hω
      simp only [Apart, Set.mem_ofPred_eq, pair_succ] at hω ⊢
      exact apart_before _ hω
    rw [e, measure_iUnion (fun t u tu => (dis tu).mono Set.inter_subset_left Set.inter_subset_left)
      fun t => (ms t).inter (apart_meas h ha hs _)]
    simp_rw [one_move h ha j]
    rw [ENNReal.tsum_mul_right, apart_eq hs, measure_iUnion dis ms]
  induction j with
  | zero => simp [Apart, pair, ne]
  | succ j ih =>
    rw [measureReal_def, key, ENNReal.toReal_mul, ← measureReal_def, ih,
      ENNReal.toReal_ofReal (by norm_num), pow_succ]

/-- Step 2: walkers who have met after `j` moves have a common place that is not far. -/
lemma common_of_met {z : Row} {s : ℤ × ℤ} {j : ℕ} (h : (pair z s j).1 = (pair z s j).2) :
    ∃ m, 2 * m ≤ s.1 + s.2 + 6 * j ∧ m ∈ visits z s.1 ∧ m ∈ visits z s.2 := by
  have := sum_le z s j
  have m := pair_mem z s j
  rw [← h] at this m
  exact ⟨_, by omega, m⟩

/-- Step 3: the largest of the common places with the first walker belongs to all six sets. -/
lemma largest {z : Row} {a c : ℤ} (H : ∀ i ∈ Finset.Icc (a + 1) (a + 5), ∃ m ≤ c,
      m ∈ visits z a ∧ m ∈ visits z i) :
    ∃ m, a ≤ m ∧ m ≤ c ∧ ∀ i, a ≤ i → i ≤ a + 5 → m ∈ visits z i := by
  choose! f hf using H
  obtain ⟨k, hk, mx⟩ := Finset.exists_max_image (Finset.Icc (a + 1) (a + 5)) f
    ⟨a + 1, by simp⟩
  refine ⟨f k, le_of_mem (hf k hk).2.1, (hf k hk).1, fun i h1 h2 => ?_⟩
  rcases h1.eq_or_lt with rfl | h1
  · exact (hf k hk).2.1
  have hi : i ∈ Finset.Icc (a + 1) (a + 5) := Finset.mem_Icc.2 ⟨h1, h2⟩
  have q := hf i hi
  exact (mem_iff q.2.2 (mx i hi)).2 ((mem_iff q.2.1 (mx i hi)).1 (hf k hk).2.1)

/-- Steps 2 and 3 for a row that begins anywhere: the chance that the six walkers from
`a, …, a + 5` have no common place up to `a + 3 j + 4` is at most `5 (5/6)^j`. -/
theorem no_common {a : ℤ} (h : FairOn μ (Set.Ici a) D) (j : ℕ) :
    μ.real {ω | ¬ ∃ m, a ≤ m ∧ m ≤ a + 3 * j + 4 ∧
      ∀ i, a ≤ i → i ≤ a + 5 → m ∈ visits (row D ω) i} ≤ 5 * (5 / 6) ^ j := by
  have := h.indep.isProbabilityMeasure
  calc _ ≤ μ.real (⋃ i ∈ Finset.Icc (a + 1) (a + 5), Apart D (a, i) j) := by
        refine measureReal_mono fun ω hω => ?_
        by_contra q
        simp only [Set.mem_iUnion, not_exists, Apart, Set.mem_ofPred_eq, not_not] at q
        refine hω (largest fun i hi => ?_)
        obtain ⟨m, hm, m1, m2⟩ := common_of_met (q i hi)
        have := Finset.mem_Icc.1 hi
        exact ⟨m, by simp only at hm; omega, m1, m2⟩
    _ ≤ ∑ i ∈ Finset.Icc (a + 1) (a + 5), μ.real (Apart D (a, i) j) :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ i ∈ Finset.Icc (a + 1) (a + 5), (5 / 6 : ℝ) ^ j := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_Icc.1 hi
        exact apart_chance h (by simp only; omega) (by simp only; omega)
          (by simp only [abs_le]; omega) j
    _ = _ := by
        rw [Finset.sum_const, Int.card_Icc, show a + 5 + 1 - (a + 1) = 5 by ring]; simp

lemma small : 5 * (5 / 6 : ℝ) ^ 31 < 0.0180 ∧ (5 / 6 : ℝ) ^ 31 < 0.0036 := by norm_num

/-- prob.mixing.dice-row.proof. The dice at the places `1, 2, …` are independent and fair;
`visits (row D ω) i` is the set `R_i`. -/
theorem dice_row (h : FairOn μ {n | 1 ≤ n} D) :
    -- (a)
    (∀ i i' : ℤ, i ∈ Set.Icc 1 6 → i' ∈ Set.Icc 1 6 → i ≠ i' → ∀ j : ℕ,
      μ.real {ω | (pair (row D ω) (i, i') j).1 ≠ (pair (row D ω) (i, i') j).2} = (5 / 6) ^ j) ∧
    -- (b)
    ((∀ i i' : ℤ, 1 ≤ i → i < i' → i' ≤ 6 →
      1 - (5 / 6) ^ 31 ≤ μ.real {ω | ∃ m ∈ Set.Icc (1 : ℤ) 98,
        m ∈ visits (row D ω) i ∧ m ∈ visits (row D ω) i'}) ∧
      (0.996 : ℝ) < 1 - (5 / 6) ^ 31) ∧
    -- (c)
    0.98 < μ.real {ω | ∃ m ∈ Set.Icc (1 : ℤ) 98,
      (∀ i ∈ Set.Icc (1 : ℤ) 6, m ∈ visits (row D ω) i) ∧
      ∀ i ∈ Set.Icc (1 : ℤ) 6, ∀ i' ∈ Set.Icc (1 : ℤ) 6, ∀ q ≥ m,
        q ∈ visits (row D ω) i ↔ q ∈ visits (row D ω) i'} := by
  have := h.indep.isProbabilityMeasure
  have h' : FairOn μ (Set.Ici 1) D := h
  -- an event is at least as likely as one minus a bound for its complement
  have co (E : Set Ω) : 1 - μ.real Eᶜ ≤ μ.real E := by
    have := measureReal_union_le (μ := μ) E Eᶜ
    rw [Set.union_compl_self, probReal_univ] at this
    linarith
  have A (i i' : ℤ) (hi : i ∈ Set.Icc 1 6) (hi' : i' ∈ Set.Icc 1 6) (ne : i ≠ i') (j : ℕ) :
      μ.real (Apart D (i, i') j) = (5 / 6) ^ j := by
    obtain ⟨h1, h2⟩ := hi
    obtain ⟨h3, h4⟩ := hi'
    exact apart_chance h' (by simp only; omega) ne (by simp only [abs_le]; omega) j
  refine ⟨A, ⟨fun i i' h1 h2 h3 => ?_, by linarith [small.2]⟩, ?_⟩
  · refine le_trans ?_ (co _)
    rw [← A i i' ⟨h1, by omega⟩ ⟨by omega, h3⟩ h2.ne 31]
    refine sub_le_sub_left (measureReal_mono fun ω hω => ?_) 1
    intro met
    obtain ⟨m, hm, m1, m2⟩ := common_of_met met
    have := le_of_mem m1
    push_cast at hm
    simp only at hm this
    exact hω ⟨m, ⟨by omega, by omega⟩, m1, m2⟩
  · refine lt_of_lt_of_le ?_ (co _)
    have b : μ.real {ω | ¬ ∃ m, 1 ≤ m ∧ m ≤ 1 + 3 * ((31 : ℕ) : ℤ) + 4 ∧
        ∀ i, 1 ≤ i → i ≤ 1 + 5 → m ∈ visits (row D ω) i} ≤ _ := no_common h' 31
    have mono := measureReal_mono (μ := μ) (s := {ω | ∃ m ∈ Set.Icc (1 : ℤ) 98,
      (∀ i ∈ Set.Icc (1 : ℤ) 6, m ∈ visits (row D ω) i) ∧
      ∀ i ∈ Set.Icc (1 : ℤ) 6, ∀ i' ∈ Set.Icc (1 : ℤ) 6, ∀ q ≥ m,
        q ∈ visits (row D ω) i ↔ q ∈ visits (row D ω) i'}ᶜ) (t := {ω | ¬ ∃ m, 1 ≤ m ∧
        m ≤ 1 + 3 * ((31 : ℕ) : ℤ) + 4 ∧ ∀ i, 1 ≤ i → i ≤ 1 + 5 → m ∈ visits (row D ω) i})
      (fun ω hω hm => by
        obtain ⟨m, m1, m2, hm⟩ := hm
        push_cast at m2
        refine hω ⟨m, ⟨m1, by omega⟩, fun i hi => hm i hi.1 (by linarith [hi.2]), ?_⟩
        intro i hi i' hi' q hq
        rw [mem_iff (hm i hi.1 (by linarith [hi.2])) hq,
          mem_iff (hm i' hi'.1 (by linarith [hi'.2])) hq])
    linarith [small.1]

end Arche.Lessons.Next.N12Chains.DiceRow
#print axioms Arche.Lessons.Next.N12Chains.DiceRow.dice_row
