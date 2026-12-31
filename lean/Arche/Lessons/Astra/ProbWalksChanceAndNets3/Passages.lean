import Arche.Lessons.Astra.ProbWalksChanceAndNets3.Shared
import Arche.Lessons.Astra.ProbWalksChanceAndNets1.Paths
import Arche.Lessons.FiniteChance.NoReturn

/-! prob.walks.gate.proof. The law of observed paths and the waits between crossings. -/

noncomputable section
namespace Arche.Lessons.Astra.ProbWalksChanceAndNets3.Passages
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal
open Arche.Lessons.Next.N12Walks.GraphWalk
open Arche.Lessons.Astra.ProbWalksChanceAndNets1.Shared
open Arche.Lessons.Astra.ProbWalksChanceAndNets1 Arche.Lessons.Astra.ProbWalksChanceAndNets1.Gate
open Arche.Lessons.FiniteChance.NoReturn Arche.Lessons.Next.N12Averages
open Arche.Lessons.Astra.ProbWalksChanceAndNets3.Shared

section Couple

/-- The fair choice at each of the two ends of the edge, including the
crossing indicator. Away from the edge the two orientations just swap terms. -/
lemma fold_step (z : ℤ) (f : ℕ → ℕ → ℝ) :
    (f (fold (z+1)) (through z (z+1)) + f (fold (z-1)) (through z (z-1))) / 2 =
    if fold z = 0 then (f 1 0 + f 0 1)/2 else (f (fold z+1) 0 + f (fold z-1) 0)/2 := by
  by_cases e : z = 0 ∨ z = 1
  · rcases e with rfl | rfl <;> norm_num [fold,through,add_comm]
  rw [show through z (z+1) = 0 by unfold through; split <;> omega,
    show through z (z-1) = 0 by unfold through; split <;> omega,
    ite_eq_right (show fold z ≠ 0 by unfold fold; split <;> omega)]
  by_cases s : z ≤ 0
  · rw [show fold (z+1) = fold z-1 by unfold fold; split_ifs <;> omega,
      show fold (z-1) = fold z+1 by unfold fold; split_ifs <;> omega, add_comm]
  · rw [show fold (z+1) = fold z+1 by unfold fold; split_ifs <;> omega,
      show fold (z-1) = fold z-1 by unfold fold; split_ifs <;> omega]

/-- Common rule on histories. A crossing takes a new fair horizontal step. -/
def common : ℕ → Test → ℤ → ℕ → ℝ
  | 0, f, x, h => f (fun _ => (x,h))
  | n+1, f, x, h =>
    let g := fun u => f (front (x,h) u)
    if h = 0 then
      (common n g x 1 + (common n g (x+1) 0 + common n g (x-1) 0)/2)/2
    else (common n g x (h+1) + common n g x (h-1))/2

lemma comb_tree (n : ℕ) (f : Test) (x y : ℤ) :
    tree C n (fun u => f (view u)) (x,y) = common n f x y.natAbs := by
  induction n generalizing f x y with
  | zero => rfl
  | succ n ih =>
    let g := fun u => f (front (x,y.natAbs) u)
    have v (p : ℕ → V) : f (view (front (x,y) p)) = g (view p) := by
      unfold g
      congr 1
      funext i
      cases i <;> rfl
    rw [tree,funext v,Cstep 0,common]
    simp only [Rule.zero, ih]
    by_cases h : y = 0
    · subst y
      simp only [ite_true,Int.natAbs_zero,zero_add,Int.natAbs_one,zero_sub,Int.natAbs_neg]
      dsimp only [g]
      linarith
    rw [ite_eq_right h,ite_eq_right (show y.natAbs ≠ 0 by omega)]
    rcases lt_or_gt_of_ne h with t|t
    · rw [show (y+1).natAbs = y.natAbs-1 by omega,show (y-1).natAbs = y.natAbs+1 by omega,
        add_comm]
    · rw [show (y+1).natAbs = y.natAbs+1 by omega,show (y-1).natAbs = y.natAbs-1 by omega]

/-- Use one sign when crossing, and leave the entire independent sign stream
available otherwise. The induction permits any surplus of unused signs. -/
lemma line_tree (n m : ℕ) (hm : n ≤ m) (f : Test) (z x : ℤ) :
    tree S n (fun s => tree S m (fun t => f (seen s t)) x) z = common n f x (fold z) := by
  induction n generalizing m f z x with
  | zero =>
    rw [tree,common]
    have e (t : ℕ → ℤ) : seen (fun _ => z) t = fun _ => (t 0,fold z) := by
      funext i
      have u : through z z = 0 := by unfold through; split <;> omega
      simp [seen,passes,u]
    simp_rw [e]
    exact tree_head S m (fun a => f (fun _ => (a,fold z))) x
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      let g := fun u => f (front (x,fold z) u)
      let after (h l : ℕ) := if l = 0 then common n g x h else
        (common n g (x+1) h + common n g (x-1) h)/2
      have step (w : ℤ) :
          tree S n (fun s => tree S (m+1) (fun t => f (seen (front z s) t)) x) w =
          after (fold w) (through z w) := by
        by_cases e : through z w = 0
        · rw [show after (fold w) (through z w) = common n g x (fold w) by simp [after,e],
            ← ih (m+1) (by omega) g w x]
          refine head_congr S n w fun s hs => ?_
          refine head_congr S (m+1) x fun t ht => ?_
          rw [seen_miss t (show through z (s 0) = 0 by rw [hs,e]),ht]
        · have u : through z w = 1 := by unfold through at *; split_ifs at * <;> omega
          simp only [after,ite_eq_right e]
          rw [← ih m (by omega) g w (x+1), ← ih m (by omega) g w (x-1), ← split_tree]
          refine head_congr S n w fun s hs => ?_
          rw [fair_tree]
          have hit := fun t => seen_hit (s := s) t x (show through z (s 0) = 1 by rw [hs,u])
          simp only [hit,g]
      rw [fair_tree,step,step,fold_step z after,common]
      simp only [after,ite_true,one_ne_zero,ite_false,g]

end Couple

section Law

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {μ : Measure Ω} {ν : Measure Ξ}
variable {X : ℕ → Ω → V} {Z Y ε : ℕ → Ξ → ℤ}

lemma coord {α : Type} [Countable α] [MeasurableSpace α] {G : SimpleGraph α}
    [LF G] {a : α} {U : ℕ → Ω → α} (H : IsWalk G a μ U) (n : ℕ) :
    Measurable (U n) := fun A _ => H.meas_in n A

lemma measurable_passes (J : IsWalk line 0 ν Z) (n : ℕ) :
    Measurable fun ω => passes (fun i => Z i ω) n := by
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact (measurable_of_countable (fun p : ℤ × ℤ => through p.1 p.2)).comp
    ((coord J i).prodMk (coord J (i+1)))

lemma measurable_seen (J : IsWalk line 0 ν Z) (K : IsWalk line 0 ν Y) :
    Measurable fun ω => seen (fun i => Z i ω) (fun i => Y i ω) := by
  refine .of_eval fun i => ?_
  have m : Measurable (fun p : Ξ × ℕ => Y p.2 p.1) :=
    measurable_from_prod_countable_left fun k => coord K k
  exact (m.comp (measurable_id.prodMk (measurable_passes J i))).prodMk
    ((measurable_of_countable fold).comp (coord J i))

lemma measurable_view (H : IsWalk comb (0,0) μ X) :
    Measurable fun ω => view (fun i => X i ω) :=
  .of_eval fun i => (measurable_of_countable (fun v : V => (v.1,ht v))).comp (coord H i)

/-- Equality of the measures on infinite sequences, allowing different
probability spaces for the comb and for the construction on the line. -/
lemma whole_law (H : IsWalk comb (0,0) μ X) (J : IsWalk line 0 ν Z)
    (K : IsWalk line 0 ν Y) (I : IndepFun (fun ω i => Z i ω) (fun ω i => Y i ω) ν) :
    μ.map (fun ω => view (fun i => X i ω)) =
    ν.map (fun ω => seen (fun i => Z i ω) (fun i => Y i ω)) := by
  have := H.prob
  have := J.prob
  let A (ω : Ω) := view (fun i => X i ω)
  let B (ω : Ξ) := seen (fun i => Z i ω) (fun i => Y i ω)
  have mA : Measurable A := measurable_view H
  have mB : Measurable B := measurable_seen J K
  have eq (s : Finset ℕ) : μ.map (fun ω => s.restrict (A ω)) =
      ν.map (fun ω => s.restrict (B ω)) := by
    let n := s.sup id
    have le (i : s) : (i : ℕ) ≤ n := Finset.le_sup (f := id) i.property
    ext D hD
    have u : Measurable (fun ω => s.restrict (A ω)) := (Finset.measurable_restrict s).comp mA
    have v : Measurable (fun ω => s.restrict (B ω)) := (Finset.measurable_restrict s).comp mB
    rw [Measure.map_apply u hD, Measure.map_apply v hD, ← measureReal_eq_measureReal_iff]
    let f : Test := fun p => if s.restrict p ∈ D then 1 else 0
    rw [single H dpos (u hD) n (fun p => f (view p)),
      double J K I positive (v hD) n (fun p q => f (seen p q)), line_rule, comb_tree,
      line_tree n n le_rfl]
    · rfl
    · intro p q ω hp hq
      have e : s.restrict (B ω) = s.restrict (seen (stop n p) (stop n q)) := by
        funext i
        have d : ∀ j ≤ (i : ℕ), Z j ω = stop n p j := by
          intro j hj
          have h := hj.trans (le i)
          rw [hp j h,stop,min_eq_left h]
        have l := (passes_le (stop n p) i).trans (le i)
        change (Y (passes (fun j => Z j ω) i) ω, fold (Z i ω)) = _
        rw [passes_congr (s := fun j => Z j ω) (t := stop n p) d,
          hq _ l, d _ le_rfl]
        simp only [Finset.restrict_def, seen, stop, min_eq_left l]
      change (if s.restrict (B ω) ∈ D then (1:ℝ) else 0) = _
      rw [e]
    · intro p ω hp
      have e : s.restrict (A ω) = s.restrict (view (stop n p)) := by
        funext i
        simp only [Finset.restrict_def,A,view,stop,min_eq_left (le i),hp _ (le i)]
      change (if s.restrict (A ω) ∈ D then (1:ℝ) else 0) = _
      rw [e]
  have hA := isProjectiveLimit_map (X := fun i ω => A ω i) (P := μ) mA.aemeasurable
  have hB := isProjectiveLimit_map (X := fun i ω => B ω i) (P := ν) mB.aemeasurable
  simp_rw [eq] at hA
  exact hA.unique hB

/-- The parity estimate for the folded line walk applies from every comb vertex. -/
lemma all_heights {v : V} (H : IsWalk comb v μ X) (n h : ℕ) :
    μ.real {ω | ht (X n ω) = h} ≤ cap n := by
  rcases v with ⟨x,y⟩
  apply (Paths.at_time H dpos {v | ht v = h} n).trans_le
  refine le_trans (b := C.P n (fun v => δ h (ht v)) (x,y)) (le_of_eq ?_) ?_
  · apply congrArg (fun f => C.P n f (x,y))
    funext v
    by_cases q : ht v = h <;> simp [δ,q]
  rw [project n (fun _ j => δ h j)]
  have e : horizontal (fun _ j => δ h j) x = fun z => δ h z.1 := by
    funext z
    exact S.cn z.2 _ _
  rw [e]
  exact height _ _ _ _

end Law

section Waiting

/-- Count all possible positive even endpoints of a surviving walk. The
parity and range hypotheses ensure none are omitted. -/
lemma surviving (n t d : ℕ) (bound : d+t ≤ 2*n) (par : (d+t)%2 = 0) :
    (↑(∑ j ∈ Finset.range n, safe t d (2*(j+1 : ℤ))) : ℝ) = 2^t * barrier t d := by
  induction t generalizing d with
  | zero =>
    cases d with
    | zero => simp [safe,barrier]
    | succ d =>
      have mem : d/2 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single_of_mem _ mem]
      · simp [safe,barrier,show (↑(d+1 : ℕ) : ℤ) = 2*(↑(d/2 : ℕ)+1 : ℤ) by omega]
        omega
      · intro j _ hj
        rw [safe,ite_eq_right (by omega)]
  | succ t ih =>
    cases d with
    | zero => simp [safe,barrier]
    | succ d =>
      have r (j : ℕ) : safe (t+1) ↑(d+1 : ℕ) (2*(j+1 : ℤ)) =
          safe t ↑(d+2 : ℕ) (2*(j+1 : ℤ)) + safe t d (2*(j+1 : ℤ)) := by
        rw [safe,ite_eq_right (by omega),show (↑(d+1 : ℕ) : ℤ)+1 = ↑(d+2 : ℕ) by omega,
          show (↑(d+1 : ℕ) : ℤ)-1 = ↑d by omega]
      simp_rw [r]
      rw [Finset.sum_add_distrib,Int.cast_add,ih (d+2) (by omega) (by omega),
        ih d (by omega) (by omega),barrier,pow_succ]
      ring

/-- After the first step, surviving on either side has the same chance
as waiting for the first passage through the gate. -/
lemma via_return (n : ℕ) (hn : 0 < n) :
    barrier (2*n-1) 1 = ((2*n).choose n : ℝ) / 4^n := by
  have pos : (side n 1 : ℝ) = 2^(2*n-1) * barrier (2*n-1) 1 := by
    simpa [side] using surviving n (2*n-1) 1 (by omega) (by omega)
  have neg : side n (-1) = side n 1 := by
    unfold side
    apply Finset.sum_congr rfl
    intro i _
    rw [neg_mul, mirror]
  rw [← (probabilities n).2,noReturn,ite_eq_right hn.ne',neg,Int.cast_add,pos]
  have r : (4:ℝ)^n = 2^(2*n-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), pow_mul]
    norm_num
  rw [r]
  field_simp
  ring

/-- If the last time has the wrong parity for hitting zero, it costs
nothing to wait that one extra step. -/
lemma wrong_parity (t d : ℕ) (par : (d+t+1)%2 = 1) :
    barrier (t+1) d = barrier t d := by
  induction t generalizing d with
  | zero =>
    match d with
    | 0 => simp [barrier]
    | 1 => omega
    | d+2 => norm_num [barrier]
  | succ t ih =>
    cases d with
    | zero => simp [barrier]
    | succ d =>
      conv_rhs => rw [barrier]
      rw [barrier,ih (d+2) (by omega),ih d (by omega)]

lemma wait_bound (t : ℕ) : barrier t 1 ≤ cap t := by
  have main (n : ℕ) (hn : 0 < n) : barrier (2*n-1) 1 ≤ cap (2*n) := by
    rw [via_return n hn]
    have h := Lead.b_le (2*n)
    rw [Lead.b,show 2*n/2 = n by omega,pow_mul] at h
    norm_num at h
    simpa [cap] using h
  by_cases z : t = 0
  · subst t
    norm_num [barrier,cap]
  by_cases he : t%2 = 0
  · let n := t/2
    have e : t = 2*n := by dsimp [n]; omega
    rw [show barrier t 1 = barrier (t-1) 1 by
      convert wrong_parity (t-1) 1 (by omega) using 2; omega, e]
    exact main n (by omega)
  · let n := t/2+1
    have e : t = 2*n-1 := by dsimp [n]; omega
    rw [e]
    exact (main n (by omega)).trans (cap_mono (by omega))

end Waiting

section Delay

/-- Waiting for the first passage, read from the actual edges of the path. -/
def late (t : ℕ) (s : ℕ → ℤ) : ℝ := if passes s t = 0 then 1 else 0

lemma no_pass (t : ℕ) (z : ℤ) :
    tree S t (late t) z = barrier t (fold z+1) := by
  induction t generalizing z with
  | zero => simp [tree,late,passes,barrier]
  | succ t ih =>
    let f (h l : ℕ) := if l = 0 then barrier t (h+1) else 0
    have e (w : ℤ) : tree S t (fun s => late (t+1) (front z s)) w =
        f (fold w) (through z w) := by
      by_cases h : through z w = 0
      · rw [show f (fold w) (through z w) = barrier t (fold w+1) by simp [f,h],← ih]
        exact head_congr S t w fun s hs => by simp [late,passes_front,hs,h]
      · rw [show f (fold w) (through z w) = 0 by simp [f,h],
          ← tree_head S t (fun _ => 0) w]
        exact head_congr S t w fun s hs => by simp [late,passes_front,hs,h]
    rw [fair_tree,e,e,fold_step z f,barrier]
    cases h : fold z with
    | zero => simp [f,barrier]
    | succ j => simp [f]

lemma passes_add (s : ℕ → ℤ) (m t : ℕ) :
    passes s (m+t) = passes s m + passes (fun i => s (m+i)) t := by
  unfold passes
  rw [Finset.sum_range_add]
  simp [Nat.add_assoc]

lemma passes_mono (s : ℕ → ℤ) : Monotone (passes s) :=
  monotone_nat_of_le_succ fun i => by rw [passes_succ]; omega

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : ℕ → Ω → ℤ}

def delay (Z : ℕ → Ω → ℤ) (m t : ℕ) :=
  {ω | passes (fun i => Z (m+i) ω) t = 0}

lemma delay_meas (J : IsWalk line 0 μ Z) (m t : ℕ) : MeasurableSet (delay Z m t) := by
  have e : delay Z m t =
      {ω | passes (fun i => Z i ω) (m+t) = passes (fun i => Z i ω) m} := by
    ext ω
    simp [delay, passes_add]
  rw [e]
  exact measurableSet_eq_fun (measurable_passes J _) (measurable_passes J _)

/-- The wait starts afresh after any fixed prefix. No division by the mass of
the prefix is needed, so this also applies to null histories. -/
lemma fresh (J : IsWalk line 0 μ Z) (m t : ℕ) (x : ℕ → ℤ) :
    μ.real (Pre Z x m ∩ delay Z m t) = μ.real (Pre Z x m) * barrier t (fold (x m)+1) := by
  rw [expand J positive (delay_meas J m t) t m x (late t), line_rule, no_pass]
  intro y _
  refine on_leaf fun ω hω => ?_
  have eq : passes (fun i => Z (m+i) ω) t = passes (stop t (fun i => y (m+i))) t := by
    refine passes_congr fun i hi => ?_
    rw [stop,min_eq_left hi,hω _ (by omega)]
  simp [delay,eq,late]

lemma first_wait (J : IsWalk line 0 μ Z) (t : ℕ) :
    μ.real (delay Z 0 t) = barrier t 1 := by
  have := J.prob
  have mass : μ.real (Pre Z (fun _ => 0) 0) = 1 := by simpa using J.pre_zero univ
  rw [← J.pre_zero, fresh J, mass, one_mul]
  rfl

/-- On a nearest-neighbour path from zero the first crossing is exactly
the first visit to one. -/
lemma no_visit (s : ℕ → ℤ) (start : s 0 = 0) (adj : ∀ i, line.Adj (s i) (s (i+1))) (t : ℕ) :
    passes s t = 0 ↔ ∀ i ≤ t, s i ≠ 1 := by
  have step (i : ℕ) : s (i+1) = s i + 1 ∨ s (i+1) = s i - 1 := adj i
  have left (i : ℕ) (e : passes s i = 0) : s i ≤ 0 := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [passes_succ,Nat.add_eq_zero_iff] at e
      have u := ih e.1
      have w := step i
      have v := e.2
      unfold through at v
      split at v <;> omega
  constructor
  · intro h i hi
    have := left i (by have := passes_mono s hi; omega)
    omega
  · intro h
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    simp [through,h j (by omega),h (j+1) (by omega)]

lemma first_tail (J : IsWalk line 0 μ Z) (t : ℕ) :
    μ.real {ω | ∀ i ≤ t, Z i ω ≠ 1} ≤ cap t := by
  have e : μ.real {ω | ∀ i ≤ t, Z i ω ≠ 1} = μ.real (delay Z 0 t) := by
    apply measureReal_congr
    filter_upwards [J.start,J.adj positive] with ω hs ha
    simpa [delay] using (no_visit (fun i => Z i ω) hs ha t).symm
  rw [e,first_wait J]
  exact wait_bound t

end Delay

section Passage

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : ℕ → Ω → ℤ}

/-- The (k+1)-st crossing occurs on step m+1. -/
def arrives (k m : ℕ) (s : ℕ → ℤ) := passes s m = k ∧ passes s (m+1) = k+1

def arrival (Z : ℕ → Ω → ℤ) (k m : ℕ) := {ω | arrives k m (fun i => Z i ω)}
def few (Z : ℕ → Ω → ℤ) (k n : ℕ) := {ω | passes (fun i => Z i ω) n < k}

lemma arrived_at_gate {k m : ℕ} {s : ℕ → ℤ} (h : arrives k m s) : fold (s (m+1)) = 0 := by
  obtain ⟨e,q⟩ := h
  rw [passes_succ,e] at q
  unfold through at q
  unfold fold
  split_ifs at * <;> omega

lemma has_arrival (s : ℕ → ℤ) (k n : ℕ) (e : k+1 ≤ passes s n) :
    ∃ m < n, arrives k m s := by
  induction n with
  | zero => simp [passes] at e
  | succ n ih =>
    by_cases q : k+1 ≤ passes s n
    · obtain ⟨m,hm,h⟩ := ih q
      exact ⟨m,by omega,h⟩
    refine ⟨n,by omega,?_⟩
    unfold arrives
    rw [passes_succ] at e ⊢
    unfold through at *
    split_ifs at * <;> omega

lemma unique_arrival (s : ℕ → ℤ) {k m j : ℕ} (a : arrives k m s) (b : arrives k j s) :
    m = j := by
  have contra (i j : ℕ) (e : i < j) (p : arrives k i s) (q : arrives k j s) : False := by
    have := passes_mono s (show i+1 ≤ j from e)
    rw [p.2,q.1] at this
    omega
  exact le_antisymm (le_of_not_gt fun h => contra _ _ h b a)
    (le_of_not_gt fun h => contra _ _ h a b)

lemma arrival_meas (J : IsWalk line 0 μ Z) (k m : ℕ) : MeasurableSet (arrival Z k m) :=
  (measurableSet_eq_fun (measurable_passes J m) (measurable_const (a := k))).inter
    (measurableSet_eq_fun (measurable_passes J (m+1)) (measurable_const (a := k+1)))

/-- Factor the probability of the waiting event at a random crossing time
by conditioning on each history ending there. -/
lemma next_wait (J : IsWalk line 0 μ Z) (k m t : ℕ) :
    μ.real (arrival Z k m ∩ delay Z (m+1) t) = μ.real (arrival Z k m) * barrier t 1 := by
  let f (s : ℕ → ℤ) : ℝ := if arrives k m s then 1 else 0
  have eq (x : ℕ → ℤ) (ω : Ω) (h : ω ∈ Pre Z x (m+1)) :
      ω ∈ arrival Z k m ↔ arrives k m (stop (m+1) x) := by
    have u (i : ℕ) (hi : i ≤ m+1) :
        passes (fun j => Z j ω) i = passes (stop (m+1) x) i :=
      passes_congr fun j hj => by rw [h _ (hj.trans hi),stop,min_eq_left (hj.trans hi)]
    simp only [arrival,mem_ofPred_eq,arrives,u m (by omega),u _ le_rfl]
  have e : μ.real (arrival Z k m) = tree (graph line positive) (m+1) f 0 := by
    refine single J positive (arrival_meas J _ _) _ _ fun x ω h => ?_
    unfold f
    rw [eq x ω h]
  rw [e,mul_comm,← tree_mul]
  refine tree_prob J positive ((arrival_meas J k m).inter (delay_meas J _ t)) _ _ fun x => ?_
  by_cases a : arrives k m (stop (m+1) x)
  · have hs : Pre Z x (m+1) ⊆ arrival Z k m := fun ω h => (eq x ω h).mpr a
    have h0 : fold (x (m+1)) = 0 := by simpa [stop] using arrived_at_gate a
    rw [← inter_assoc,inter_eq_left.mpr hs,fresh J,h0]
    simp [f,a]
  · have hd : Disjoint (Pre Z x (m+1)) (arrival Z k m) :=
      disjoint_left.mpr fun ω h h' => a ((eq x ω h).mp h')
    rw [← inter_assoc,disjoint_iff_inter_eq_empty.mp hd]
    simp [f,a]

lemma late_arrival (J : IsWalk line 0 μ Z) (k n t : ℕ) :
    μ.real (⋃ m ∈ Finset.range n, arrival Z k m ∩ delay Z (m+1) t) ≤ cap t := by
  have := J.prob
  have hd : PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (arrival Z k) := by
    intro m _ j _ h
    exact disjoint_left.mpr fun ω a b => h (unique_arrival (fun i => Z i ω) a b)
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  simp_rw [next_wait J]
  rw [← Finset.sum_mul,← measureReal_biUnion_finset hd (fun m _ => arrival_meas J k m)]
  have p : μ.real (⋃ m ∈ Finset.range n, arrival Z k m) ≤ 1 := by
    simp
  exact (mul_le_mul_of_nonneg_left (wait_bound t) measureReal_nonneg).trans
    (mul_le_of_le_one_left (cap_pos t).le p)

/-- If by n we have at least k+1 crossings but by n+t fewer than k+2,
the wait immediately after crossing k+1 must exceed t. -/
lemma union_step (J : IsWalk line 0 μ Z) (k n t : ℕ) :
    μ.real (few Z (k+2) (n+t)) ≤ μ.real (few Z (k+1) n) + cap t := by
  have := J.prob
  have e : few Z (k+2) (n+t) ⊆ few Z (k+1) n ∪
      ⋃ m ∈ Finset.range n, arrival Z k m ∩ delay Z (m+1) t := by
    intro ω h
    let s (i : ℕ) := Z i ω
    change passes s (n+t) < k+2 at h
    by_cases a : passes s n < k+1
    · exact Or.inl a
    obtain ⟨m,hm,u⟩ := has_arrival s k n (by omega)
    refine Or.inr (mem_biUnion (Finset.mem_range.mpr hm) ⟨u,?_⟩)
    have p := passes_mono s (show m+1+t ≤ n+t by omega)
    rw [passes_add s (m+1),u.2] at p
    change passes (fun i => s (m+1+i)) t = 0
    omega
  exact (measureReal_mono e).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (late_arrival J k n t)))

end Passage

section Result

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : ℕ → Ω → ℤ}

lemma intervals (J : IsWalk line 0 μ Z) (k t : ℕ) :
    μ.real (few Z k (k*t)) ≤ (k:ℝ) * cap t := by
  induction k with
  | zero => simp [few]
  | succ k ih =>
    cases k with
    | zero =>
      have e : few Z 1 t = delay Z 0 t := by ext; simp [few,delay]
      simpa [e,first_wait J] using wait_bound t
    | succ k =>
      rw [Nat.succ_mul,Nat.cast_succ,add_mul (↑(k+1 : ℕ) : ℝ),one_mul]
      exact (union_step J k _ t).trans (add_le_add ih le_rfl)

/-- In particular, every one of the successive passage times is finite
almost surely. This uses the same union bound at arbitrarily large horizons. -/
lemma passages_finite (J : IsWalk line 0 μ Z) :
    ∀ᵐ ω ∂μ, ∀ k, ∃ n, k ≤ passes (fun i => Z i ω) n := by
  have := J.prob
  have tends : Tendsto cap atTop (𝓝 0) := by
    have e : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp e)
  refine ae_all_iff.mpr fun k => ?_
  rw [ae_iff,← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  have lim : Tendsto (fun t => (k:ℝ) * cap t) atTop (𝓝 0) := by
    simpa using tends.const_mul (k:ℝ)
  refine ge_of_tendsto' lim fun t => le_trans (measureReal_mono ?_) (intervals J k t)
  exact fun ω h => lt_of_not_ge fun p => h ⟨k*t,p⟩

lemma scale (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    cap (n/k) ≤ √((k:ℝ) / n) := by
  have r : n ≤ k * (n/k + 1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_add_div n k
    have := Nat.mod_lt n hk
    omega
  calc
    cap (n/k) = √(1 / ((↑(n/k : ℕ) : ℝ)+1)) := by
      rw [Real.sqrt_div (by norm_num),Real.sqrt_one]; rfl
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast r

lemma count_bound (J : IsWalk line 0 μ Z) (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    μ.real (few Z k n) ≤ (k:ℝ) * √((k:ℝ) / n) := by
  have := J.prob
  have incl : few Z k n ⊆ few Z k (k*(n/k)) :=
    fun ω h => lt_of_le_of_lt (passes_mono (fun i => Z i ω) (Nat.mul_div_le n k)) h
  exact (measureReal_mono incl).trans ((intervals J k (n/k)).trans
    (mul_le_mul_of_nonneg_left (scale n k hn hk) (by positivity)))

/-- The gate representation, the uniform height bound, and the bound on
the actual crossing count. In the sum below index 0 labels the first sign. -/
theorem certificate :
    (∀ z : ℤ, (fold z : ℝ) = |(z:ℝ) - 1/2| - 1/2) ∧
    (∀ {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
      {μ : Measure Ω} {ν : Measure Ξ} {X : ℕ → Ω → V} {Z ε : ℕ → Ξ → ℤ},
      IsWalk comb (0,0) μ X → IsWalk line 0 ν Z → FairSigns ν ε →
      IndepFun (fun ω i => Z i ω) (fun ω i => ε i ω) ν →
      μ.map (fun ω n => ((X n ω).1, (X n ω).2.natAbs)) =
      ν.map (fun ω n => (∑ j ∈ Finset.range (passes (fun i => Z i ω) n), ε j ω, fold (Z n ω)))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → V}
      {v : V}, IsWalk comb v μ X → ∀ n h : ℕ,
      μ.real {ω | (X n ω).2.natAbs = h} ≤ 1 / √((n:ℝ) + 1)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : ℕ → Ω → ℤ},
      IsWalk line 0 μ Z →
      (∀ t : ℕ, μ.real {ω | ∀ i ≤ t, Z i ω ≠ 1} ≤ 1 / √((t:ℝ)+1)) ∧
      (∀ᵐ ω ∂μ, ∀ k, ∃ n, k ≤ passes (fun i => Z i ω) n) ∧
      ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
        μ.real {ω | passes (fun i => Z i ω) n < k} ≤ (k:ℝ) * √((k:ℝ) / n)) := by
  refine ⟨distance, ?_, ?_, ?_⟩
  · intro Ω Ξ _ _ μ ν X Z ε H J h I
    have := J.prob
    exact whole_law H J (sign_walk h) (sums_indep I)
  · intro Ω _ μ X v H
    exact all_heights H
  · intro Ω _ μ Z J
    exact ⟨first_tail J, passages_finite J, count_bound J⟩

end Result

end Arche.Lessons.Astra.ProbWalksChanceAndNets3.Passages
