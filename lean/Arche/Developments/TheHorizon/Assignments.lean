import Arche.Lessons.First.W5Near.SameLimits
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Sets.VietorisTopology

set_option autoImplicit false

namespace Arche.Developments.TheHorizon.Assignments

/-!
Certificates for what the assignments of the inquiry `nearness` (`library/inquiries/nearness.yaml`)
assert or let the reader find: the distances of `words`, the shapes of `sets`, and the new points of
`ends`. The laws of a distance, limits and settling are those of `SameLimits`, written out for a
function `d` of two points.
-/

open Set Filter Topology
open Arche.Lessons.First.W5Near.SameLimits

/-- `i : X → Y` is a completion of `X` with the distance `d`: `D` is a distance on `Y` for which each
sequence that settles has a limit, `i` keeps the distances, and each point of `Y` is a limit of points
of `X`. The points that are added are those of `(range i)ᶜ`. -/
structure Completes {X Y : Type*} (d : X → X → ℝ) (D : Y → Y → ℝ) (i : X → Y) : Prop where
  distance : IsDistance D
  complete : Complete D
  keeps : ∀ x y, D (i x) (i y) = d x y
  dense : ∀ y, ∃ x : ℕ → X, Lim D (fun n => i (x n)) y

/-! ## `words`: counting changes -/

/-- One step: exchange one letter, put one in, or take one out. -/
def Change {α : Type*} (x y : List α) : Prop :=
  ∃ u v a b, (x = u ++ a :: v ∧ y = u ++ b :: v) ∨ (x = u ++ v ∧ y = u ++ a :: v) ∨
    (x = u ++ a :: v ∧ y = u ++ v)

/-- The words, joined by steps. -/
def steps (α : Type*) : SimpleGraph (List α) where
  Adj x y := x ≠ y ∧ Change x y
  symm := ⟨by
    rintro x y ⟨ne, u, v, a, b, h | h | h⟩
    · exact ⟨ne.symm, u, v, b, a, Or.inl ⟨h.2, h.1⟩⟩
    · exact ⟨ne.symm, u, v, a, b, Or.inr (Or.inr ⟨h.2, h.1⟩)⟩
    · exact ⟨ne.symm, u, v, a, b, Or.inr (Or.inl ⟨h.2, h.1⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem steps_connected (α : Type*) : (steps α).Connected := by
  have h : ∀ x : List α, (steps α).Reachable [] x := by
    intro x
    induction x with
    | nil => exact .refl _
    | cons a x ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ⟨?_, [], x, a, a, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
      exact (List.cons_ne_self a x).symm
  exact ⟨fun x y => (h x).symm.trans (h y)⟩

/-- The first distance: the smallest number of steps from one word to the other. -/
noncomputable def edit {α : Type*} (x y : List α) : ℕ := (steps α).dist x y

/-- The number is taken by some chain of steps, no chain is shorter, and all laws hold. -/
theorem edit_distance (α : Type*) :
    (∀ x y : List α, (∃ p : (steps α).Walk x y, p.length = edit x y) ∧
      ∀ p : (steps α).Walk x y, edit x y ≤ p.length) ∧
    IsDistance fun x y : List α => (edit x y : ℝ) := by
  have c := steps_connected α
  refine ⟨fun x y => ⟨c.exists_walk_length_eq_dist x y, SimpleGraph.dist_le⟩,
    fun _ _ => Nat.cast_nonneg _, fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · exact Nat.cast_eq_zero.trans c.dist_eq_zero_iff
  · exact_mod_cast SimpleGraph.dist_comm
  · exact_mod_cast c.dist_triangle

/-- If all distances are whole numbers, a sequence settles only by becoming constant. So it has a
limit, and a completion adds nothing. -/
theorem whole_numbers {X : Type*} (d : X → X → ℕ) (hd : IsDistance fun x y => (d x y : ℝ)) :
    (∀ x : ℕ → X, IsCauchy (fun x y => (d x y : ℝ)) x ↔ ∃ N, ∀ n ≥ N, x n = x N) ∧
    Complete (fun x y => (d x y : ℝ)) ∧
    ∀ (Y : Type*) (D : Y → Y → ℝ) (i : X → Y), Completes (fun x y => (d x y : ℝ)) D i →
      (range i)ᶜ = ∅ := by
  have key : ∀ x : ℕ → X, IsCauchy (fun x y => (d x y : ℝ)) x → ∃ N, ∀ n ≥ N, x n = x N := by
    intro x h
    obtain ⟨N, hN⟩ := h 1 one_pos
    refine ⟨N, fun n hn => (hd.zero_iff _ _).1 ?_⟩
    have : (d (x n) (x N) : ℝ) < 1 := hN n hn N le_rfl
    have : d (x n) (x N) < 1 := by exact_mod_cast this
    exact_mod_cast Nat.lt_one_iff.1 this
  have self : ∀ p, (d p p : ℝ) = 0 := fun p => (hd.zero_iff p p).2 rfl
  refine ⟨fun x => ⟨key x, fun ⟨N, hN⟩ ε he => ⟨N, fun m hm n hn => ?_⟩⟩, fun x hx => ?_,
    fun Y D i h => ?_⟩
  · simpa only [hN m hm, hN n hn, self] using he
  · obtain ⟨N, hN⟩ := key x hx
    exact ⟨x N, tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => by
      simp only [hN n hn, self])⟩
  · refine compl_empty_iff.2 (range_eq_univ.2 fun y => ?_)
    obtain ⟨x, hx⟩ := h.dense y
    have c : IsCauchy (fun x y => (d x y : ℝ)) x := by
      intro ε he
      obtain ⟨N, hN⟩ := (lim_iff h.distance).1 hx (ε / 2) (half_pos he)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 : D (i (x m)) y < ε / 2 := hN m hm
      have h2 : D (i (x n)) y < ε / 2 := hN n hn
      have h3 := h.distance.triangle (i (x m)) y (i (x n))
      rw [h.distance.symm y, h.keeps] at h3
      change (d (x m) (x n) : ℝ) < ε
      linarith
    obtain ⟨N, hN⟩ := key x c
    refine ⟨x N, (h.distance.zero_iff _ _).1 (tendsto_nhds_unique ?_ hx)⟩
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => by
      simp only [hN n hn])

/-! ## `words`: the common beginning -/

/-- A word, finite or going on for ever. At each place stands a letter, or `none` if the word is
over; after its end nothing comes any more. -/
def Word (α : Type*) : Type _ := {x : ℕ → Option α // ∀ n, x n = none → x (n + 1) = none}

namespace Word

variable {α : Type*}

/-- A finite word. -/
def fin (l : List α) : Word α := ⟨fun n => l[n]?, fun n h => by
  rw [List.getElem?_eq_none_iff] at h ⊢; omega⟩

/-- A word that never ends. -/
def inf (u : ℕ → α) : Word α := ⟨fun n => some (u n), fun _ h => by simp at h⟩

theorem fin_injective : Function.Injective (fin : List α → Word α) := fun _ _ h =>
  List.ext_getElem? fun n => congrFun (congrArg Subtype.val h) n

/-- In how many first letters two different words agree. -/
noncomputable def agree (x y : Word α) : ℕ := PiNat.firstDiff x.1 y.1

/-- The second distance, with any numbers `w 0, w 1, w 2, …`: if two words agree in exactly their
first `n` letters and are different, it is `w n`. -/
noncomputable def near (w : ℕ → ℝ) (x y : Word α) : ℝ :=
  open Classical in if x = y then 0 else w (agree x y)

theorem near_self (w : ℕ → ℝ) (x : Word α) : near w x x = 0 := ite_eq_left rfl

theorem near_ne (w : ℕ → ℝ) {x y : Word α} (h : x ≠ y) : near w x y = w (agree x y) := ite_eq_right h

/-- `agree` is what it is called. One word may be the beginning of the other. -/
theorem agree_iff {x y : Word α} (h : x ≠ y) (n : ℕ) :
    agree x y = n ↔ (∀ m < n, x.1 m = y.1 m) ∧ x.1 n ≠ y.1 n := by
  have h' : x.1 ≠ y.1 := fun e => h (Subtype.ext e)
  have a : ∀ m < agree x y, x.1 m = y.1 m := fun m hm => PiNat.apply_eq_of_lt_firstDiff hm
  have b : x.1 (agree x y) ≠ y.1 (agree x y) := PiNat.apply_firstDiff_ne h'
  constructor
  · rintro rfl
    exact ⟨a, b⟩
  · rintro ⟨c, e⟩
    rcases lt_trichotomy (agree x y) n with l | l | l
    · exact absurd (c _ l) b
    · exact l
    · exact absurd (a _ l) e

theorem le_agree {x y : Word α} (h : x ≠ y) {n : ℕ} (hn : ∀ m < n, x.1 m = y.1 m) :
    n ≤ agree x y := by
  by_contra! l
  exact ((agree_iff h _).1 rfl).2 (hn _ l)

/-- The numbers `w n` are positive, do not grow, and go to 0. -/
structure Weights (w : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < w n
  anti : Antitone w
  zero : Tendsto w atTop (𝓝 0)

/-- All laws hold, and the triangle inequality in the stronger form: the third side is at most the
larger one of the two others. -/
theorem near_distance {w : ℕ → ℝ} (hw : Weights w) : IsDistance (near w : Word α → Word α → ℝ) ∧
    ∀ x y z : Word α, near w x z ≤ max (near w x y) (near w y z) := by
  have nn : ∀ x y : Word α, 0 ≤ near w x y := fun x y => by
    unfold near; split_ifs; exacts [le_rfl, (hw.pos _).le]
  have ultra : ∀ x y z : Word α, near w x z ≤ max (near w x y) (near w y z) := by
    intro x y z
    by_cases xz : x = z
    · rw [xz, near_self]; exact le_max_of_le_right (nn _ _)
    by_cases xy : x = y
    · rw [xy]; exact le_max_right _ _
    by_cases yz : y = z
    · rw [yz]; exact le_max_left _ _
    rw [near_ne w xz, near_ne w xy, near_ne w yz]
    have : min (agree x y) (agree y z) ≤ agree x z :=
      PiNat.min_firstDiff_le x.1 y.1 z.1 fun e => xz (Subtype.ext e)
    rcases min_le_iff.1 this with h | h
    · exact le_max_of_le_left (hw.anti h)
    · exact le_max_of_le_right (hw.anti h)
  refine ⟨⟨nn, fun x y => ⟨fun h => ?_, fun h => h ▸ near_self w x⟩, fun x y => ?_, fun x y z => ?_⟩,
    ultra⟩
  · by_contra ne
    rw [near_ne w ne] at h
    exact (hw.pos _).ne' h
  · by_cases h : x = y
    · rw [h]
    · rw [near_ne w h, near_ne w (Ne.symm h), agree, agree, PiNat.firstDiff_comm]
  · exact (ultra x y z).trans (max_le_add_of_nonneg (nn _ _) (nn _ _))

theorem lt_of_near {w : ℕ → ℝ} (hw : Weights w) {x y : Word α} {k : ℕ} (h : near w x y < w k) :
    ∀ m ≤ k, x.1 m = y.1 m := by
  intro m hm
  by_cases e : x = y
  · rw [e]
  rw [near_ne w e] at h
  refine ((agree_iff e _).1 rfl).1 m (lt_of_le_of_lt hm ?_)
  by_contra! l
  exact absurd (hw.anti l) (not_le.2 h)

theorem near_le {w : ℕ → ℝ} (hw : Weights w) {x y : Word α} {k : ℕ} (h : ∀ m < k, x.1 m = y.1 m) :
    near w x y ≤ w k := by
  by_cases e : x = y
  · rw [e, near_self]; exact (hw.pos k).le
  · rw [near_ne w e]; exact hw.anti (le_agree e h)

/-- Which sequences settle: those in which each beginning becomes constant. The numbers `w n` do not
occur in this. -/
theorem settles_iff {w : ℕ → ℝ} (hw : Weights w) (u : ℕ → Word α) :
    IsCauchy (near w) u ↔ ∀ k, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ i < k, (u m).1 i = (u n).1 i := by
  refine ⟨fun h k => ?_, fun h ε he => ?_⟩
  · obtain ⟨N, hN⟩ := h (w k) (hw.pos k)
    exact ⟨N, fun m hm n hn i hi => lt_of_near hw (hN m hm n hn) i hi.le⟩
  · obtain ⟨k, hk⟩ := (hw.zero.eventually_lt_const he).exists
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun m hm n hn => (near_le hw (hN m hm n hn)).trans_lt hk⟩

/-- Which sequences converge to `p`: those that have each beginning of `p` from some term on. -/
theorem limit_iff {w : ℕ → ℝ} (hw : Weights w) (u : ℕ → Word α) (p : Word α) :
    Lim (near w) u p ↔ ∀ k, ∃ N, ∀ n ≥ N, ∀ i < k, (u n).1 i = p.1 i := by
  rw [lim_iff (near_distance hw).1]
  refine ⟨fun h k => ?_, fun h ε he => ?_⟩
  · obtain ⟨N, hN⟩ := h (w k) (hw.pos k)
    exact ⟨N, fun n hn i hi => lt_of_near hw (hN n hn) i hi.le⟩
  · obtain ⟨k, hk⟩ := (hw.zero.eventually_lt_const he).exists
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn => (near_le hw (hN n hn)).trans_lt hk⟩

/-- Two sequences that converge give the same point exactly if the distance of their terms goes to 0,
that is, if each beginning is the same in both from some term on. -/
theorem same_point {w : ℕ → ℝ} (hw : Weights w) {u v : ℕ → Word α} {p q : Word α}
    (hu : Lim (near w) u p) (hv : Lim (near w) v q) :
    p = q ↔ ∀ k, ∃ N, ∀ n ≥ N, ∀ i < k, (u n).1 i = (v n).1 i := by
  rw [limit_iff hw] at hu hv
  constructor
  · rintro rfl k
    obtain ⟨M, hM⟩ := hu k
    obtain ⟨N, hN⟩ := hv k
    exact ⟨max M N, fun n hn i hi => (hM n (le_of_max_le_left hn) i hi).trans
      (hN n (le_of_max_le_right hn) i hi).symm⟩
  · intro h
    refine Subtype.ext (funext fun i => ?_)
    obtain ⟨L, hL⟩ := hu (i + 1)
    obtain ⟨M, hM⟩ := hv (i + 1)
    obtain ⟨N, hN⟩ := h (i + 1)
    have l1 : L ≤ max L (max M N) := le_max_left _ _
    have l2 : M ≤ max L (max M N) := (le_max_left _ _).trans (le_max_right _ _)
    have l3 : N ≤ max L (max M N) := (le_max_right _ _).trans (le_max_right _ _)
    rw [← hL _ l1 i i.lt_succ_self, ← hM _ l2 i i.lt_succ_self, hN _ l3 i i.lt_succ_self]

/-- Every word is a limit of finite words. -/
theorem beginning (p : Word α) (n : ℕ) : ∃ l : List α, ∀ i < n, (fin l).1 i = p.1 i := by
  induction n generalizing p with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    cases h : p.1 0 with
    | none =>
      have all : ∀ i, p.1 i = none := fun i => by
        induction i with
        | zero => exact h
        | succ i ih => exact p.2 i ih
      exact ⟨[], fun i _ => by simp [fin, all]⟩
    | some a =>
      obtain ⟨l, hl⟩ := ih ⟨fun i => p.1 (i + 1), fun i => p.2 (i + 1)⟩
      refine ⟨a :: l, fun i hi => ?_⟩
      cases i with
      | zero => simp [fin, h]
      | succ i => simpa [fin] using hl i (by omega)

/-- The completion of the finite words consists of the finite and the infinite words. The new points
are the infinite ones, each once. If there are two letters, they do not fit into a list. -/
theorem completion {w : ℕ → ℝ} (hw : Weights w) :
    Completes (fun x y : List α => near w (fin x) (fin y)) (near w) fin ∧
    (range (fin : List α → Word α))ᶜ = range inf ∧ Function.Injective (inf : (ℕ → α) → Word α) ∧
    (Nontrivial α → ¬ (range (fin : List α → Word α))ᶜ.Countable) := by
  have new : (range (fin : List α → Word α))ᶜ = range inf := by
    ext x
    constructor
    · intro hx
      have all : ∀ n, x.1 n ≠ none := by
        intro n h
        obtain ⟨l, hl⟩ := beginning x n
        refine hx ⟨l.take n, Subtype.ext (funext fun i => ?_)⟩
        change (l.take n)[i]? = x.1 i
        rcases lt_or_ge i n with c | c
        · rw [List.getElem?_take_of_lt c]; exact hl i c
        · rw [List.getElem?_eq_none ((List.length_take_le _ _).trans c)]
          induction c with
          | refl => exact h.symm
          | step _ ih => exact (x.2 _ ih.symm).symm
      choose u hu using fun n => Option.ne_none_iff_exists'.1 (all n)
      exact ⟨u, Subtype.ext (funext fun n => (hu n).symm)⟩
    · rintro ⟨u, rfl⟩ ⟨l, hl⟩
      have := congrFun (congrArg Subtype.val hl) l.length
      simp [fin, inf] at this
  have inj : Function.Injective (inf : (ℕ → α) → Word α) := fun u v h => funext fun n =>
    Option.some_injective _ (congrFun (congrArg Subtype.val h) n)
  refine ⟨⟨(near_distance hw).1, fun u hu => ?_, fun _ _ => rfl, fun p => ?_⟩, new, inj, ?_⟩
  · choose N hN using (settles_iff hw u).1 hu
    have e : ∀ k, ∀ n ≥ N (k + 1), (u n).1 k = (u (N (k + 1))).1 k := fun k n hn =>
      hN (k + 1) n hn _ le_rfl k k.lt_succ_self
    let p : Word α := ⟨fun k => (u (N (k + 1))).1 k, fun k h =>
      (e (k + 1) (max (N (k + 1)) (N (k + 1 + 1))) (le_max_right _ _)).symm.trans
        ((u _).2 k ((e k _ (le_max_left _ _)).trans h))⟩
    refine ⟨p, (limit_iff hw u p).2 fun k => ⟨N k, fun n hn i hi => ?_⟩⟩
    change _ = (u (N (i + 1))).1 i
    rw [← e i (max n (N (i + 1))) (le_max_right _ _)]
    exact hN k n hn _ (hn.trans (le_max_left _ _)) i hi
  · choose l hl using beginning p
    exact ⟨l, (limit_iff hw _ p).2 fun k => ⟨k, fun n hn i hi => hl n i (hi.trans_le hn)⟩⟩
  · intro _ c
    rw [new, ← image_univ] at c
    have c' : (univ : Set (ℕ → α)).Countable := (countable_of_injective_of_countable_image inj.injOn c)
    have := countable_univ_iff.1 c'
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → α)
    choose g hg using fun a : α => exists_ne a
    obtain ⟨n, hn⟩ := hf fun n => g (f n n)
    exact hg _ (congrFun hn n).symm

/-! ### The numbers `1/2ⁿ` and `1/(n + 1)` -/

/-- The numbers of the assignment. -/
noncomputable def half (n : ℕ) : ℝ := 1 / 2 ^ n

/-- The other numbers. -/
noncomputable def slow (n : ℕ) : ℝ := 1 / (n + 1)

theorem half_weights : Weights half where
  pos n := by unfold half; positivity
  anti := fun m n h => one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h)
  zero := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).congr fun n => by simp [half]

theorem slow_weights : Weights slow where
  pos n := by unfold slow; positivity
  anti := fun m n h => one_div_le_one_div_of_le (by positivity) (by gcongr)
  zero := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The same sequences settle, and with the same limits. So the new points are the same. -/
theorem same_sequences (u : ℕ → Word α) : (IsCauchy (near half) u ↔ IsCauchy (near slow) u) ∧
    ∀ p, Lim (near half) u p ↔ Lim (near slow) u p :=
  ⟨by rw [settles_iff half_weights, settles_iff slow_weights], fun p => by
    rw [limit_iff half_weights, limit_iff slow_weights]⟩

/-! ### Machines -/

/-- `F` continues the machine `f` to all words, and is continuous. -/
def Continues (w : ℕ → ℝ) (f : List α → List α) (F : Word α → Word α) : Prop :=
  (∀ l, F (fin l) = fin (f l)) ∧
    ∀ (u : ℕ → Word α) (p : Word α), Lim (near w) u p → Lim (near w) (fun n => F (u n)) (F p)

/-- At most one `F` does this. -/
theorem continues_unique {w : ℕ → ℝ} (hw : Weights w) {f : List α → List α} {F G : Word α → Word α}
    (hF : Continues w f F) (hG : Continues w f G) : F = G := by
  funext p
  obtain ⟨l, hl⟩ := (completion hw).1.dense p
  refine (same_point hw (hF.2 _ _ hl) (hG.2 _ _ hl)).2 fun k => ⟨0, fun n _ i _ => ?_⟩
  rw [hF.1, hG.1]

/-- Put the letter `c` in front. -/
def front (c : α) (x : Word α) : Word α := ⟨fun n => Nat.casesOn n (some c) x.1, fun n h => by
  cases n with
  | zero => simp at h
  | succ n => exact x.2 n h⟩

/-- Double every letter. -/
def double (x : Word α) : Word α := ⟨fun n => x.1 (n / 2), fun n h => by
  have h : x.1 (n / 2) = none := h
  rcases (by omega : (n + 1) / 2 = n / 2 ∨ (n + 1) / 2 = n / 2 + 1) with e | e <;>
    simp only [e, h, x.2 _ h]⟩

/-- Take away the first letter. (The empty word stays empty.) -/
def tail (x : Word α) : Word α := ⟨fun n => x.1 (n + 1), fun n => x.2 (n + 1)⟩

/-- What the three machines do to words that never end. -/
theorem on_infinite (c : α) (u : ℕ → α) :
    front c (inf u) = inf (fun n => Nat.casesOn n c u) ∧ double (inf u) = inf (fun n => u (n / 2)) ∧
    tail (inf u) = inf fun n => u (n + 1) :=
  ⟨Subtype.ext (funext fun n => by cases n <;> rfl), rfl, rfl⟩

/-- These machines can be continued, whichever numbers are used. -/
theorem continued {w : ℕ → ℝ} (hw : Weights w) (c : α) :
    Continues w (fun l => c :: l) (front c) ∧
    Continues w (fun l : List α => l.flatMap fun a => [a, a]) double ∧
    Continues w (fun l : List α => l.tail) tail := by
  refine ⟨⟨fun l => Subtype.ext (funext fun n => ?_), fun u p h => ?_⟩,
    ⟨fun l => Subtype.ext (funext fun n => ?_), fun u p h => ?_⟩,
    ⟨fun l => Subtype.ext (funext fun n => ?_), fun u p h => ?_⟩⟩
  · cases n <;> simp [front, fin]
  · rw [limit_iff hw] at h ⊢
    refine fun k => (h k).imp fun N hN n hn i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact hN n hn i (by omega)
  · change l[n / 2]? = (l.flatMap fun a => [a, a])[n]?
    induction l generalizing n with
    | nil => simp
    | cons a l ih =>
      match n with
      | 0 => rfl
      | 1 => rfl
      | n + 2 => simpa using ih n
  · rw [limit_iff hw] at h ⊢
    exact fun k => (h k).imp fun N hN n hn i hi => hN n hn (i / 2) (by omega)
  · simp [tail, fin]
  · rw [limit_iff hw] at h ⊢
    exact fun k => (h (k + 1)).imp fun N hN n hn i hi => hN n hn (i + 1) (by omega)

/-- What they do to the numbers of common letters. -/
theorem agree_machines (c : α) {x y : Word α} (h : x ≠ y) :
    (front c x ≠ front c y ∧ agree (front c x) (front c y) = agree x y + 1) ∧
    (double x ≠ double y ∧ agree (double x) (double y) = 2 * agree x y) ∧
    ∀ n, agree x y = n + 1 → tail x ≠ tail y ∧ agree (tail x) (tail y) = n := by
  obtain ⟨a, b⟩ := (agree_iff h _).1 rfl
  have key : ∀ {x' y' : Word α} {n : ℕ}, (∀ m < n, x'.1 m = y'.1 m) → x'.1 n ≠ y'.1 n →
      x' ≠ y' ∧ agree x' y' = n := fun h1 h2 =>
    have ne := fun e => h2 (congrFun (congrArg Subtype.val e) _)
    ⟨ne, (agree_iff ne _).2 ⟨h1, h2⟩⟩
  refine ⟨key (fun m hm => ?_) b, key (fun m hm => a _ (by omega)) ?_, fun n hn =>
    key (fun m hm => a _ (by omega)) ?_⟩
  · cases m with
    | zero => rfl
    | succ m => exact a m (by omega)
  · change x.1 (2 * agree x y / 2) ≠ y.1 (2 * agree x y / 2)
    rwa [Nat.mul_div_cancel_left _ two_pos]
  · change x.1 (n + 1) ≠ y.1 (n + 1)
    rwa [← hn]

/-- With `1/2ⁿ`: a letter in front halves all distances, doubling squares them, and taking away the
first letter at most doubles them. With `1/(n + 1)` the first two do not enlarge a distance, and the
third at most doubles it. -/
theorem machine_distances (c : α) (x y : Word α) :
    (near half (front c x) (front c y) = near half x y / 2 ∧
      near half (double x) (double y) = near half x y ^ 2 ∧
      near half (tail x) (tail y) ≤ 2 * near half x y) ∧
    (near slow (front c x) (front c y) ≤ near slow x y ∧
      near slow (double x) (double y) ≤ near slow x y ∧
      near slow (tail x) (tail y) ≤ 2 * near slow x y) := by
  by_cases h : x = y
  · subst h
    simp [near_self]
  obtain ⟨⟨f1, f2⟩, ⟨d1, d2⟩, t⟩ := agree_machines c h
  rw [near_ne _ f1, near_ne _ f1, near_ne _ d1, near_ne _ d1, near_ne _ h, near_ne _ h, f2, d2]
  have one : ∀ {w : ℕ → ℝ}, Weights w → near w (tail x) (tail y) ≤ w 0 := fun hw =>
    near_le hw (by simp)
  refine ⟨⟨?_, ?_, ?_⟩, slow_weights.anti (Nat.le_succ _), slow_weights.anti (by omega), ?_⟩
  · simp only [half, pow_succ]; field_simp
  · simp only [half, pow_mul']; field_simp
  · cases e : agree x y with
    | zero => exact (one half_weights).trans (by norm_num [half])
    | succ n =>
      rw [near_ne _ (t n e).1, (t n e).2]
      exact le_of_eq (by simp only [half, pow_succ]; field_simp)
  · cases e : agree x y with
    | zero => exact (one slow_weights).trans (by norm_num [slow])
    | succ n =>
      rw [near_ne _ (t n e).1, (t n e).2]
      simp only [slow]
      push_cast
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The words of the note, `aa…a` and `aa…ab` with `n` letters `a`: before the machine turns them round
their distance is `1/2ⁿ`, and afterwards it is 1 (for `n ≥ 1`). -/
theorem turned {a b : α} (ab : a ≠ b) (n : ℕ) :
    near half (fin (List.replicate n a)) (fin (List.replicate n a ++ [b])) = half n ∧
    (1 ≤ n → near half (fin (List.replicate n a).reverse) (fin (List.replicate n a ++ [b]).reverse) = 1) := by
  have key : ∀ {x y : Word α} {n : ℕ}, (∀ m < n, x.1 m = y.1 m) → x.1 n ≠ y.1 n →
      near half x y = half n := fun h1 h2 => by
    have ne := fun e => h2 (congrFun (congrArg Subtype.val e) _)
    rw [near_ne _ ne, (agree_iff ne _).2 ⟨h1, h2⟩]
  refine ⟨key (fun m hm => ?_) ?_, fun hn => (key (n := 0) (by simp) ?_).trans (by simp [half])⟩
  · simp [fin, List.getElem?_append, hm]
  · simp [fin]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [fin, ab]

/-- The machine that turns words round cannot be continued to the word `aaa…`. Both `a, aa, aaa, …`
and `b, ab, aab, …` converge to it, but turned round they converge to `aaa…` and to `baaa…`. -/
theorem reversal {w : ℕ → ℝ} (hw : Weights w) {a b : α} (ab : a ≠ b) :
    Lim (near w) (fun n => fin (List.replicate n a)) (inf fun _ => a) ∧
    Lim (near w) (fun n => fin (List.replicate n a ++ [b])) (inf fun _ => a) ∧
    ¬ ∃ F, Continues w (List.reverse : List α → List α) F := by
  have h1 : Lim (near w) (fun n => fin (List.replicate n a)) (inf fun _ => a) :=
    (limit_iff hw _ _).2 fun k => ⟨k, fun n hn i hi => by
      simp [fin, inf, List.getElem?_replicate, hi.trans_le hn]⟩
  have h2 : Lim (near w) (fun n => fin (List.replicate n a ++ [b])) (inf fun _ => a) :=
    (limit_iff hw _ _).2 fun k => ⟨k, fun n hn i hi => by
      simp [fin, inf, List.getElem?_append, hi.trans_le hn]⟩
  refine ⟨h1, h2, fun ⟨F, eF, cF⟩ => ?_⟩
  obtain ⟨N, hN⟩ := (same_point hw (cF _ _ h1) (cF _ _ h2)).1 rfl 1
  have := hN (N + 1) (by omega) 0 one_pos
  simp only [eF] at this
  simp [fin, ab] at this

end Word

/-! ## `sets` -/

namespace Shape

open TopologicalSpace Bornology

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- `A` covers `B` up to `r`: every point of `B` has a point of `A` at a distance of at most `r`. -/
def Covers {X : Type*} [MetricSpace X] (A B : Set X) (r : ℝ) : Prop := ∀ b ∈ B, ∃ a ∈ A, dist b a ≤ r

/-- `r` is good for `A` and `B` if each covers the other up to `r`. -/
def Good {X : Type*} [MetricSpace X] (A B : Set X) (r : ℝ) : Prop :=
  0 ≤ r ∧ Covers A B r ∧ Covers B A r

/-- The sets of the third part: closed, bounded, and not empty. In the plane these are the sets that
Mathlib calls `NonemptyCompacts`, and nothing else. -/
theorem shapes (A : Set Plane) :
    (A.Nonempty ∧ IsClosed A ∧ IsBounded A) ↔ ∃ K : NonemptyCompacts Plane, (K : Set Plane) = A := by
  constructor
  · rintro ⟨n, c, b⟩
    exact ⟨⟨⟨A, Metric.isCompact_of_isClosed_isBounded c b⟩, n⟩, rfl⟩
  · rintro ⟨K, rfl⟩
    exact ⟨K.nonempty, K.isCompact.isClosed, K.isCompact.isBounded⟩

/-- The distance of two such sets is the smallest `r` that is good for them. (That there is a
smallest one, and not only a greatest lower bound, needs that the sets are closed and bounded.) -/
theorem smallest {X : Type*} [MetricSpace X] (K L : NonemptyCompacts X) :
    IsLeast {r | Good (K : Set X) L r} (dist K L) := by
  have fin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty L.nonempty
    K.isCompact.isBounded L.isCompact.isBounded
  refine ⟨⟨dist_nonneg, fun b hb => ?_, fun a ha => ?_⟩, fun r ⟨h, h1, h2⟩ =>
    Metric.hausdorffDist_le_of_mem_dist h h2 h1⟩
  · obtain ⟨a, ha, e⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty b
    refine ⟨a, ha, e ▸ ?_⟩
    rw [dist_comm K L]
    exact Metric.infDist_le_hausdorffDist_of_mem hb (Metric.hausdorffEDist_comm.trans_ne fin)
  · obtain ⟨b, hb, e⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty a
    exact ⟨b, hb, e ▸ Metric.infDist_le_hausdorffDist_of_mem ha fin⟩

/-- On these sets all laws hold, every sequence that settles has a limit, and the finite sets come as
close as one likes to each of them. So their completion consists of all these sets. -/
theorem completion :
    Completes (fun K L : {K : NonemptyCompacts Plane // (K : Set Plane).Finite} => dist K.1 L.1)
      (fun K L : NonemptyCompacts Plane => dist K L) Subtype.val := by
  refine ⟨⟨fun _ _ => dist_nonneg, fun _ _ => dist_eq_zero, dist_comm, dist_triangle⟩,
    fun x hx => ?_, fun _ _ => rfl, fun K => ?_⟩
  · obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 hx)
    exact ⟨p, tendsto_iff_dist_tendsto_zero.1 hp⟩
  · obtain ⟨x, hx, h⟩ := mem_closure_iff_seq_limit.1
      (NonemptyCompacts.dense_setOfPred_finite (α := Plane) K)
    exact ⟨fun n => ⟨x n, hx n⟩, tendsto_iff_dist_tendsto_zero.1 h⟩

/-- Which points belong to the limit `L` of `K 0, K 1, …`. They are the limits of sequences `x n` with
`x n` in `K n` for every `n`. They are also the points `p` such that, however small `ε` is, there
are sets `K n` as late as one likes with a point closer to `p` than `ε`. -/
theorem limit_points {X : Type*} [MetricSpace X] {K : ℕ → NonemptyCompacts X} {L : NonemptyCompacts X}
    (h : Tendsto K atTop (𝓝 L)) (p : X) :
    (p ∈ L ↔ ∃ x : ℕ → X, (∀ n, x n ∈ K n) ∧ Tendsto x atTop (𝓝 p)) ∧
    (p ∈ L ↔ ∀ ε > 0, ∀ N, ∃ n ≥ N, ∃ x ∈ K n, dist x p < ε) := by
  have h' := tendsto_iff_dist_tendsto_zero.1 h
  have one : p ∈ L → ∃ x : ℕ → X, (∀ n, x n ∈ K n) ∧ Tendsto x atTop (𝓝 p) := fun hp => by
    choose x hx hd using fun n => (smallest (K n) L).1.2.1 p hp
    exact ⟨x, hx, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => dist_comm (x n) p ▸ hd n) h')⟩
  have two : (∃ x : ℕ → X, (∀ n, x n ∈ K n) ∧ Tendsto x atTop (𝓝 p)) →
      ∀ ε > 0, ∀ N, ∃ n ≥ N, ∃ x ∈ K n, dist x p < ε := fun ⟨x, hx, l⟩ ε he N =>
    let ⟨M, hM⟩ := Metric.tendsto_atTop.1 l ε he
    ⟨max M N, le_max_right _ _, x _, hx _, hM _ (le_max_left _ _)⟩
  have three : (∀ ε > 0, ∀ N, ∃ n ≥ N, ∃ x ∈ K n, dist x p < ε) → p ∈ L := fun a => by
    refine L.isCompact.isClosed.closure_subset (Metric.mem_closure_iff.2 fun ε he => ?_)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h (ε / 2) (half_pos he)
    obtain ⟨n, hn, x, hx, d⟩ := a (ε / 2) (half_pos he) N
    obtain ⟨y, hy, d'⟩ := (smallest (K n) L).1.2.2 x hx
    refine ⟨y, hy, ?_⟩
    linarith [dist_triangle_left p y x, hN n hn]
  exact ⟨⟨one, fun a => three (two a)⟩, ⟨fun a => two (one a), three⟩⟩

/-! ### Each condition is needed -/

/-- The tests. Two points have as sets the same distance as before. The disc covers its rim up to 0,
but the rim covers the disc only up to 1, because of the centre: the distance is 1. -/
theorem tests (p q : Plane) : dist ({p} : NonemptyCompacts Plane) {q} = dist p q ∧
    Covers (Metric.closedBall (0 : Plane) 1) (Metric.sphere 0 1) 0 ∧
    IsLeast {r | Good (Metric.closedBall (0 : Plane) 1) (Metric.sphere 0 1) r} 1 := by
  obtain ⟨v, hv⟩ := exists_norm_eq Plane zero_le_one
  have c : Covers (Metric.closedBall (0 : Plane) 1) (Metric.sphere 0 1) 0 := fun b hb =>
    ⟨b, Metric.sphere_subset_closedBall hb, (dist_self b).le⟩
  refine ⟨NonemptyCompacts.isometry_singleton.dist_eq p q, c, ⟨zero_le_one,
    fun b hb => (c b hb).imp fun a h => ⟨h.1, h.2.trans zero_le_one⟩, fun a ha => ?_⟩,
    fun r ⟨_, _, h⟩ => ?_⟩
  · rw [mem_closedBall_zero_iff] at ha
    by_cases a0 : a = 0
    · exact ⟨v, by simpa using hv, by simp [a0, hv]⟩
    · have p : 0 < ‖a‖ := norm_pos_iff.2 a0
      refine ⟨‖a‖⁻¹ • a, by simp [norm_smul, p.ne'], ?_⟩
      have : a - ‖a‖⁻¹ • a = (1 - ‖a‖⁻¹) • a := by module
      rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_of_nonpos
        (sub_nonpos.2 ((one_le_inv₀ p).2 ha))]
      field_simp
      linarith
  · obtain ⟨b, hb, h⟩ := h 0 (by simp)
    simpa [mem_sphere_zero_iff_norm.1 hb] using h

/-- Without the conditions. No `r` is good for the empty set and another set. No `r` is good for a
point and the plane, which is closed. And for the closed disc and the same set without its centre
every `r > 0` is good, though they are two sets: their distance would be 0. -/
theorem conditions :
    (∀ (A : Set Plane) (r : ℝ), A.Nonempty → ¬ Good ∅ A r) ∧
    (IsClosed (univ : Set Plane) ∧ ∀ (p : Plane) (r : ℝ), ¬ Good {p} univ r) ∧
    (Metric.closedBall (0 : Plane) 1 ≠ Metric.closedBall 0 1 \ {0} ∧
      ∀ r > 0, Good (Metric.closedBall (0 : Plane) 1) (Metric.closedBall 0 1 \ {0}) r) := by
  refine ⟨fun A r ⟨a, ha⟩ h => ?_, ⟨isClosed_univ, fun p r ⟨hr, h, _⟩ => ?_⟩, fun h => ?_,
    fun r hr => ⟨hr.le, fun b hb => ⟨b, hb.1, by simpa using hr.le⟩, fun a ha => ?_⟩⟩
  · obtain ⟨b, hb, -⟩ := h.2.1 a ha
    exact hb
  · obtain ⟨v, hv⟩ := exists_norm_eq Plane (add_nonneg hr zero_le_one)
    obtain ⟨b, hb, h⟩ := h (p + v) (mem_univ _)
    rw [mem_singleton_iff.1 hb, dist_self_add_left, hv] at h
    linarith
  · have : (0 : Plane) ∈ Metric.closedBall (0 : Plane) 1 \ {0} := h ▸ by simp
    exact this.2 rfl
  · by_cases a0 : a = 0
    · obtain ⟨v, hv⟩ := exists_norm_eq Plane (lt_min hr one_pos).le
      have vp : v ≠ 0 := norm_ne_zero_iff.1 (hv ▸ (lt_min hr one_pos).ne')
      exact ⟨v, ⟨by simp [hv], vp⟩, by simp [a0, hv]⟩
    · exact ⟨a, ⟨ha, a0⟩, by simpa using hr.le⟩

/-! ### Three copies of half the size -/

/-- The map that halves everything and moves the point 0 to `c / 2`; it leaves `c` where it is. -/
noncomputable def halve (c x : Plane) : Plane := (2⁻¹ : ℝ) • (x + c)

theorem halve_dist (c x y : Plane) : dist (halve c x) (halve c y) = dist x y / 2 := by
  rw [halve, halve, dist_smul₀, dist_add_right, norm_inv, Real.norm_ofNat]
  ring

theorem halve_continuous (c : Plane) : Continuous (halve c) := by unfold halve; fun_prop

/-- The machine: the three copies together. -/
noncomputable def machine (a b c : Plane) (K : NonemptyCompacts Plane) : NonemptyCompacts Plane :=
  K.map _ (halve_continuous a) ⊔ K.map _ (halve_continuous b) ⊔ K.map _ (halve_continuous c)

theorem machine_mem (a b c : Plane) (K : NonemptyCompacts Plane) :
    (machine a b c K : Set Plane) = halve a '' K ∪ halve b '' K ∪ halve c '' K := rfl

/-- The machine makes each distance at most half as large. So exactly one closed, bounded, non-empty set is left as it
is, and from each such set, for instance from one point, one comes to it by repeating the step; after
`n` steps the distance is at most `1/2ⁿ` times the one at the beginning. -/
theorem machine_contracts (a b c : Plane) :
    (∀ K L, dist (machine a b c K) (machine a b c L) ≤ dist K L / 2) ∧
    ∃ S, machine a b c S = S ∧ (∀ K, machine a b c K = K → K = S) ∧
      ∀ K, Tendsto (fun n => (machine a b c)^[n] K) atTop (𝓝 S) ∧
        ∀ n, dist ((machine a b c)^[n] K) S ≤ dist K S / 2 ^ n := by
  have half : ∀ K L, dist (machine a b c K) (machine a b c L) ≤ dist K L / 2 := by
    intro K L
    have key : ∀ A B : NonemptyCompacts Plane, ∀ r, Covers (A : Set Plane) B r →
        Covers (machine a b c A : Set Plane) (machine a b c B) (r / 2) := by
      intro A B r h y hy
      rw [machine_mem] at hy ⊢
      rcases hy with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩ <;>
        obtain ⟨z, hz, d⟩ := h x hx
      · exact ⟨_, Or.inl (Or.inl ⟨z, hz, rfl⟩), by rw [halve_dist]; linarith⟩
      · exact ⟨_, Or.inl (Or.inr ⟨z, hz, rfl⟩), by rw [halve_dist]; linarith⟩
      · exact ⟨_, Or.inr ⟨z, hz, rfl⟩, by rw [halve_dist]; linarith⟩
    obtain ⟨h0, h1, h2⟩ := (smallest K L).1
    exact (smallest _ _).2 ⟨by linarith, key _ _ _ h1, key _ _ _ h2⟩
  have con : ContractingWith (1 / 2) (machine a b c) := ⟨by
    rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun K L => by
      have := half K L
      push_cast
      linarith⟩
  have fix : machine a b c con.fixedPoint = con.fixedPoint := con.fixedPoint_isFixedPt
  refine ⟨half, con.fixedPoint, fix, fun K hK => con.fixedPoint_unique hK, fun K =>
    ⟨con.tendsto_iterate_fixedPoint K, fun n => ?_⟩⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc _ = dist (machine a b c ((machine a b c)^[n] K)) (machine a b c con.fixedPoint) := by rw [fix]
      _ ≤ _ := half _ _
      _ ≤ dist K con.fixedPoint / 2 ^ n / 2 := by linarith
      _ = _ := by rw [pow_succ]; field_simp

/-- "Exactly one" is said of closed, bounded, non-empty sets. The empty set and the whole plane are
also left as they are. -/
theorem other_fixed (a b c : Plane) :
    halve a '' ∅ ∪ halve b '' ∅ ∪ halve c '' ∅ = (∅ : Set Plane) ∧
    halve a '' univ ∪ halve b '' univ ∪ halve c '' univ = (univ : Set Plane) := by
  refine ⟨by simp, univ_subset_iff.1 fun x _ => Or.inl (Or.inl ⟨(2 : ℝ) • x - a, mem_univ _, ?_⟩)⟩
  simp [halve]

/-! ### Area and length -/

open MeasureTheory in
/-- The area is not continuous. Every closed bounded set that is not empty is a limit of finite sets,
which have the area 0; and there are such sets with a positive area, the disc for instance. -/
theorem area : (∀ K : NonemptyCompacts Plane, ∃ F : ℕ → NonemptyCompacts Plane,
      (∀ n, (F n : Set Plane).Finite ∧ volume (F n : Set Plane) = 0) ∧ Tendsto F atTop (𝓝 K)) ∧
    (∃ K : NonemptyCompacts Plane, (K : Set Plane) = Metric.closedBall 0 1 ∧
      0 < volume (K : Set Plane)) ∧
    ¬ Continuous fun K : NonemptyCompacts Plane => volume (K : Set Plane) := by
  have one : ∀ K : NonemptyCompacts Plane, ∃ F : ℕ → NonemptyCompacts Plane,
      (∀ n, (F n : Set Plane).Finite ∧ volume (F n : Set Plane) = 0) ∧ Tendsto F atTop (𝓝 K) := by
    intro K
    obtain ⟨x, hx, h⟩ := mem_closure_iff_seq_limit.1
      (NonemptyCompacts.dense_setOfPred_finite (α := Plane) K)
    exact ⟨x, fun n => ⟨hx n, (hx n).measure_zero _⟩, h⟩
  have two : ∃ K : NonemptyCompacts Plane, (K : Set Plane) = Metric.closedBall 0 1 ∧
      0 < volume (K : Set Plane) :=
    ⟨⟨⟨_, isCompact_closedBall 0 1⟩, 0, by simp⟩, rfl, Metric.measure_closedBall_pos _ _ one_pos⟩
  refine ⟨one, two, fun c => ?_⟩
  obtain ⟨K, -, p⟩ := two
  obtain ⟨F, h, l⟩ := one K
  refine p.ne (tendsto_nhds_unique ?_ ((c.tendsto K).comp l))
  exact tendsto_const_nhds.congr fun n => (h n).2.symm

/-- The square of all `(x, y)` with `0 ≤ x ≤ 1` and `0 ≤ y ≤ 1`. -/
def square : Set Plane := {p | ∀ j, p j ∈ Icc (0 : ℝ) 1}

/-- The grid of the points `(i/n, j/n)` of the square. -/
def grid (n : ℕ) : Set Plane := {p | ∀ j, ∃ i : ℕ, i ≤ n ∧ p j = i / n}

theorem dist_le_two {p q : Plane} {r : ℝ} (h : ∀ j, |p j - q j| ≤ r) : dist p q ≤ 2 * r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans (h 0)
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  rw [Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) (h 0) 2, pow_le_pow_left₀ (abs_nonneg _) (h 1) 2]

open MeasureTheory in
/-- The square and the grid of the note: the area of the square is 1, the grid is finite and has the
area 0, and `2/n` is good for the two. -/
theorem square_and_grid : volume square = 1 ∧
    ∀ n : ℕ, 1 ≤ n → (grid n).Finite ∧ volume (grid n) = 0 ∧ Good square (grid n) (2 * (1 / n)) := by
  constructor
  · have e : square = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (Set.pi univ fun _ => Icc 0 1) := by
      ext p
      exact ⟨fun h j _ => h j, fun h j => h j (mem_univ j)⟩
    rw [e, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
    simp
  · intro n hn
    have p : (0 : ℝ) < n := by exact_mod_cast hn
    have f : (grid n).Finite := by
      refine (Set.finite_range fun f : Fin 2 → Fin (n + 1) =>
        (WithLp.toLp 2 fun j => ((f j : ℕ) : ℝ) / n : Plane)).subset fun q hq => ?_
      choose i hi e using hq
      exact ⟨fun j => ⟨i j, Nat.lt_succ_of_le (hi j)⟩, by ext j; simp [e]⟩
    refine ⟨f, f.measure_zero _, by positivity, fun q hq => ⟨q, fun j => ?_, by simp⟩, fun q hq => ?_⟩
    · obtain ⟨i, hi, e⟩ := hq j
      rw [e]
      exact ⟨by positivity, (div_le_one p).2 (by exact_mod_cast hi)⟩
    · refine ⟨WithLp.toLp 2 fun j => (⌊q j * n⌋₊ : ℝ) / n, fun j => ⟨⌊q j * n⌋₊, ?_, rfl⟩,
        dist_le_two fun j => ?_⟩
      · exact Nat.floor_le_of_le (by nlinarith [(hq j).2])
      · have h1 := Nat.floor_le (mul_nonneg (hq j).1 p.le)
        have h2 := Nat.lt_floor_add_one (q j * n)
        have e : q j - (⌊q j * n⌋₊ : ℝ) / n = (q j * n - ⌊q j * n⌋₊) / n := by field_simp
        change |q j - (⌊q j * n⌋₊ : ℝ) / n| ≤ 1 / n
        rw [e, abs_of_nonneg (div_nonneg (by linarith) p.le)]
        gcongr
        linarith

/-- The corners of the staircase with `n` steps from `(0, 0)` to `(1, 1)`: to the right, up, to the
right, up, and so on. -/
noncomputable def corner (n i : ℕ) : Plane := !₂[(((i + 1) / 2 : ℕ) : ℝ) / n, ((i / 2 : ℕ) : ℝ) / n]

/-- The staircase, as a set: `2n` segments. -/
noncomputable def staircase (n : ℕ) : Set Plane := ⋃ i ∈ Finset.range (2 * n), segment ℝ (corner n i) (corner n (i + 1))

/-- The staircase with `n` steps goes from one corner of the square to the opposite one, its `2n` segments
have together the length 2, and `2/n` is good for it and the diagonal. The diagonal has the
length `√2`. So the length is not continuous. -/
theorem length (n : ℕ) (hn : 1 ≤ n) :
    corner n 0 = !₂[0, 0] ∧ corner n (2 * n) = !₂[1, 1] ∧
    ∑ i ∈ Finset.range (2 * n), dist (corner n i) (corner n (i + 1)) = 2 ∧
    Good (segment ℝ !₂[0, 0] !₂[1, 1]) (staircase n) (2 * (1 / n)) ∧
    dist (!₂[0, 0] : Plane) !₂[1, 1] = √2 := by
  have p : (0 : ℝ) < n := by exact_mod_cast hn
  have diag : ∀ t ∈ Icc (0 : ℝ) 1, (!₂[t, t] : Plane) ∈ segment ℝ (!₂[0, 0] : Plane) !₂[1, 1] := by
    intro t ht
    rw [segment_eq_image']
    exact ⟨t, ht, by ext j; fin_cases j <;> simp⟩
  -- the points of the `i`th segment
  have pts : ∀ i, ∀ q ∈ segment ℝ (corner n i) (corner n (i + 1)), ∀ j,
      ((i / 2 : ℕ) : ℝ) / n ≤ q j ∧ q j ≤ ((i / 2 : ℕ) : ℝ) / n + 1 / n := by
    intro i q hq j
    have box : ∀ k, k = i ∨ k = i + 1 → ((i / 2 : ℕ) : ℝ) / n ≤ corner n k j ∧
        corner n k j ≤ ((i / 2 : ℕ) : ℝ) / n + 1 / n := by
      intro k hk
      have : ∃ m : ℕ, corner n k j = (m : ℝ) / n ∧ i / 2 ≤ m ∧ m ≤ i / 2 + 1 := by
        fin_cases j
        · exact ⟨(k + 1) / 2, by simp [corner], by omega, by omega⟩
        · exact ⟨k / 2, by simp [corner], by omega, by omega⟩
      obtain ⟨m, e, h1, h2⟩ := this
      rw [e, ← add_div]
      have h1 : ((i / 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast h1
      have h2 : (m : ℝ) ≤ ((i / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
      constructor <;> gcongr
    obtain ⟨a, b, ha, hb, ab, rfl⟩ := hq
    obtain ⟨l1, u1⟩ := box i (Or.inl rfl)
    obtain ⟨l2, u2⟩ := box (i + 1) (Or.inr rfl)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    constructor <;> nlinarith
  refine ⟨by ext j; fin_cases j <;> simp [corner], ?_, ?_, ⟨by positivity, fun q hq => ?_,
    fun q hq => ?_⟩, ?_⟩
  · have h1 : (2 * n + 1) / 2 = n := by omega
    have h2 : 2 * n / 2 = n := by omega
    simp [corner, h1, h2, p.ne']
  · have step : ∀ i, dist (corner n i) (corner n (i + 1)) = 1 / n := by
      intro i
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      have : (0 : ℝ) ≤ 1 / n := by positivity
      rw [← Real.sqrt_sq this]
      congr 1
      simp only [corner, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega,
          show (2 * k + 1 + 1) / 2 = k + 1 by omega]
        push_cast; ring
      · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega,
          show (2 * k + 1 + 1 + 1) / 2 = k + 1 by omega]
        push_cast; ring
    simp only [step, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  · obtain ⟨i, hi, hq⟩ := mem_iUnion₂.1 hq
    have hi : i / 2 + 1 ≤ n := by have := Finset.mem_range.1 hi; omega
    have b := pts i q hq
    refine ⟨!₂[((i / 2 : ℕ) : ℝ) / n, ((i / 2 : ℕ) : ℝ) / n], diag _ ⟨by positivity,
      (div_le_one p).2 (by exact_mod_cast (by omega : i / 2 ≤ n))⟩, dist_le_two fun j => ?_⟩
    have e : (!₂[((i / 2 : ℕ) : ℝ) / n, ((i / 2 : ℕ) : ℝ) / n] : Plane) j = ((i / 2 : ℕ) : ℝ) / n := by
      fin_cases j <;> rfl
    rw [e, abs_of_nonneg (by linarith [(b j).1])]
    linarith [(b j).2]
  · obtain ⟨a, t, ha, ht, ab, rfl⟩ := hq
    -- the corner below the point `(t, t)`
    let k := min ⌊t * n⌋₊ (n - 1)
    have k1 : (k : ℝ) ≤ t * n := (Nat.cast_le.2 (min_le_left _ _)).trans
      (Nat.floor_le (by positivity))
    have k2 : t * n ≤ k + 1 := by
      rcases min_choice ⌊t * n⌋₊ (n - 1) with h | h
      · change _ ≤ ((min _ _ : ℕ) : ℝ) + 1
        rw [h]; exact (Nat.lt_floor_add_one _).le
      · change _ ≤ ((min _ _ : ℕ) : ℝ) + 1
        rw [h, Nat.cast_sub hn]
        push_cast
        nlinarith
    have k3 : k < n := lt_of_le_of_lt (min_le_right _ _) (by omega)
    refine ⟨corner n (2 * k), mem_iUnion₂.2 ⟨2 * k, Finset.mem_range.2 (by omega),
      left_mem_segment _ _ _⟩, dist_le_two fun j => ?_⟩
    have e : corner n (2 * k) j = (k : ℝ) / n := by
      fin_cases j
      · simp [corner, show (2 * k + 1) / 2 = k by omega]
      · simp [corner]
    have e' : (a • !₂[0, 0] + t • !₂[1, 1] : Plane) j = t := by fin_cases j <;> simp
    rw [e, e', show t - k / n = (t * n - k) / n by field_simp,
      abs_of_nonneg (div_nonneg (by linarith) p.le)]
    gcongr
    linarith
  · rw [EuclideanSpace.dist_eq]
    simp [Real.dist_eq]
    norm_num

end Shape

/-! ## `ends`: the plane -/

namespace Ends

open Shape (Plane)

/-- A picture `i` of `X` in a complete space `Y`, in which exactly the usual sequences converge, and
which comes close to every point of `Y`, gives `X` a new distance with the usual convergent
sequences and limits, and `Y` is the completion for it. -/
theorem picture {X Y : Type*} [TopologicalSpace X] [T1Space X] [MetricSpace Y] [CompleteSpace Y]
    {i : X → Y} (h : ∀ (x : ℕ → X) (p : X),
      Tendsto (fun n => i (x n)) atTop (𝓝 (i p)) ↔ Tendsto x atTop (𝓝 p)) (hd : DenseRange i) :
    IsDistance (fun x y => dist (i x) (i y)) ∧
    (∀ x p, Lim (fun x y => dist (i x) (i y)) x p ↔ Tendsto x atTop (𝓝 p)) ∧
    Completes (fun x y => dist (i x) (i y)) (fun a b : Y => dist a b) i := by
  refine ⟨⟨fun _ _ => dist_nonneg, fun x y => dist_eq_zero.trans ⟨fun e => ?_, congrArg i⟩,
    fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩,
    fun x p => tendsto_iff_dist_tendsto_zero.symm.trans (h x p),
    ⟨fun _ _ => dist_nonneg, fun _ _ => dist_eq_zero, dist_comm, dist_triangle⟩, fun x hx => ?_,
    fun _ _ => rfl, fun y => ?_⟩
  · have : Tendsto (fun _ : ℕ => x) atTop (𝓝 y) := (h _ y).1 (e ▸ tendsto_const_nhds)
    exact tendsto_const_nhds_iff.1 this
  · obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 hx)
    exact ⟨p, tendsto_iff_dist_tendsto_zero.1 hp⟩
  · obtain ⟨u, hu, hy⟩ := mem_closure_iff_seq_limit.1 (hd y)
    choose x hx using hu
    exact ⟨x, by simpa only [Lim, hx] using tendsto_iff_dist_tendsto_zero.1 hy⟩

/-- The plane on a sphere: a distance with the usual convergent sequences whose completion, the
sphere, has exactly one more point `N`; and every sequence that leaves each disc goes to `N`. -/
theorem one_point : ∃ (i : Plane → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (N : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
    IsDistance (fun x y => dist (i x) (i y)) ∧
    (∀ x p, Lim (fun x y => dist (i x) (i y)) x p ↔ Tendsto x atTop (𝓝 p)) ∧
    Completes (fun x y => dist (i x) (i y)) (fun a b => dist a b) i ∧ (range i)ᶜ = {N} ∧
    ∀ x : ℕ → Plane, Tendsto (fun n => ‖x n‖) atTop atTop → Tendsto (fun n => i (x n)) atTop (𝓝 N) := by
  let h : OnePoint Plane ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  have emb : IsEmbedding fun x : Plane => h (x : OnePoint Plane) :=
    h.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding
  have := picture (i := fun x : Plane => h (x : OnePoint Plane))
    (fun x p => (emb.tendsto_nhds_iff (f := x)).symm)
    (h.surjective.denseRange.comp OnePoint.denseRange_coe h.continuous)
  refine ⟨_, h OnePoint.infty, this.1, this.2.1, this.2.2, ?_, fun x hx => ?_⟩
  · rw [show (fun x : Plane => h (x : OnePoint Plane)) = h ∘ (↑) from rfl, range_comp,
      ← image_compl_eq h.bijective, OnePoint.compl_range_coe, image_singleton]
  · refine (h.continuous.tendsto _).comp (OnePoint.tendsto_coe_infty.comp ?_)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.1 hx

/-- The picture of the plane in the disc, `x / (1 + |x|)`. -/
noncomputable def round (x : Plane) : Metric.closedBall (0 : Plane) 1 :=
  ⟨(1 + ‖x‖)⁻¹ • x, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_one₀ (by positivity)]
    linarith⟩

theorem one_sub_round (x : Plane) : 1 - ‖(round x : Plane)‖ = (1 + ‖x‖)⁻¹ := by
  have : 0 < 1 + ‖x‖ := by positivity
  rw [round, norm_smul, norm_inv, Real.norm_of_nonneg this.le]
  field_simp
  ring

/-- The plane in a disc: a distance with the usual convergent sequences whose completion, the closed
disc, has the points of the rim more, one for each direction `v`; and whoever goes straight ahead
in the direction `v`, from any point `p`, goes to `v`. -/
theorem directions : IsDistance (fun x y => dist (round x) (round y)) ∧
    (∀ x p, Lim (fun x y => dist (round x) (round y)) x p ↔ Tendsto x atTop (𝓝 p)) ∧
    Completes (fun x y => dist (round x) (round y)) (fun a b => dist a b) round ∧
    (range round)ᶜ = {u : Metric.closedBall (0 : Plane) 1 | ‖(u : Plane)‖ = 1} ∧
    ∀ p v : Plane, ‖v‖ = 1 →
      Tendsto (fun t : ℝ => (round (p + t • v) : Plane)) atTop (𝓝 v) := by
  have cont : Continuous fun x => (round x : Plane) :=
    ((continuous_const.add continuous_norm).inv₀ fun x =>
      (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne').smul continuous_id
  have back : ∀ x, (1 - ‖(round x : Plane)‖)⁻¹ • (round x : Plane) = x := fun x => by
    have : 0 < 1 + ‖x‖ := by positivity
    rw [one_sub_round, inv_inv, round, smul_smul, mul_inv_cancel₀ this.ne', one_smul]
  have go : ∀ p v : Plane, ‖v‖ = 1 →
      Tendsto (fun t : ℝ => (round (p + t • v) : Plane)) atTop (𝓝 v) := by
    intro p v hv
    have a : Tendsto (fun t : ℝ => t⁻¹ • p + v) atTop (𝓝 v) := by
      have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const p).add_const v
      rwa [zero_smul, zero_add] at this
    have b := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).add a.norm).inv₀ (by simp [hv])
    have c := b.smul a
    simp only [hv, zero_add, inv_one, one_smul] at c
    refine c.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
    have e : p + t • v = t • (t⁻¹ • p + v) := by rw [smul_add, smul_inv_smul₀ ht.ne']
    change _ = (1 + ‖p + t • v‖)⁻¹ • (p + t • v)
    rw [e, norm_smul, Real.norm_of_nonneg ht.le, smul_smul]
    congr 1
    have : 0 < 1 + t * ‖t⁻¹ • p + v‖ := by positivity
    have : 0 < t⁻¹ + ‖t⁻¹ • p + v‖ := by positivity
    field_simp
  have new : (range round)ᶜ = {u : Metric.closedBall (0 : Plane) 1 | ‖(u : Plane)‖ = 1} := by
    ext u
    refine ⟨fun hu => ?_, ?_⟩
    · by_contra ne
      have l : 0 < 1 - ‖(u : Plane)‖ :=
        sub_pos.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 u.2) ne)
      refine hu ⟨(1 - ‖(u : Plane)‖)⁻¹ • (u : Plane), Subtype.ext ?_⟩
      change (1 + ‖(1 - ‖(u : Plane)‖)⁻¹ • (u : Plane)‖)⁻¹ • (1 - ‖(u : Plane)‖)⁻¹ • (u : Plane) = u
      rw [norm_smul, norm_inv, Real.norm_of_nonneg l.le, smul_smul]
      convert one_smul ℝ (u : Plane) using 2
      field_simp
      ring
    · rintro hu ⟨x, rfl⟩
      have := one_sub_round x
      rw [show ‖(round x : Plane)‖ = 1 from hu, sub_self] at this
      have p : 0 < (1 + ‖x‖)⁻¹ := by positivity
      exact p.ne this
  have := picture (i := round) (fun x p => ?_) (fun u => ?_)
  · exact ⟨this.1, this.2.1, this.2.2, new, go⟩
  · rw [tendsto_subtype_rng]
    refine ⟨fun h => ?_, fun h => (cont.tendsto p).comp h⟩
    have ne : 1 - ‖(round p : Plane)‖ ≠ 0 := by rw [one_sub_round]; positivity
    have := ((h.norm.const_sub 1).inv₀ ne).smul h
    simpa only [back] using this
  · by_cases hu : u ∈ range round
    · exact subset_closure hu
    · have hu : ‖(u : Plane)‖ = 1 := by
        have : u ∈ (range round)ᶜ := hu
        rwa [new] at this
      exact mem_closure_of_tendsto (tendsto_subtype_rng.2 (go 0 u hu))
        (Eventually.of_forall fun t => ⟨_, rfl⟩)

/-! ## `ends`: three points more for the line -/

/-- How far the point `x` of the line is from the horizon: `1/(1 + |x|)` and the distance of `sin x` from
the set `F`. -/
noncomputable def height (F : Set ℝ) (x : ℝ) : ℝ := 1 / (1 + |x|) + Metric.infDist (Real.sin x) F

/-- The new distance on the line. -/
noncomputable def wave (F : Set ℝ) (x y : ℝ) : ℝ :=
  |Real.sin x - Real.sin y| + |height F x - height F y| +
    min (height F x) (height F y) * min 1 |x - y|

/-- The line with a point more for each element `s` of `F`. The distance of `x` and `s` is
`|sin x - s| + height x`, that of `s` and `t` is `|s - t|`. -/
noncomputable def waves (F : Set ℝ) : ℝ ⊕ F → ℝ ⊕ F → ℝ
  | .inl x, .inl y => wave F x y
  | .inl x, .inr s => |Real.sin x - s| + height F x
  | .inr s, .inl x => |Real.sin x - s| + height F x
  | .inr s, .inr t => |(s : ℝ) - t|

theorem height_pos (F : Set ℝ) (x : ℝ) : 0 < height F x :=
  add_pos_of_pos_of_nonneg (by positivity) Metric.infDist_nonneg

theorem height_continuous (F : Set ℝ) : Continuous (height F) :=
  (continuous_const.div (continuous_const.add continuous_abs) fun x =>
    (add_pos_of_pos_of_nonneg one_pos (abs_nonneg x)).ne').add
    ((Metric.continuous_infDist_pt F).comp Real.continuous_sin)

/-- The inequality behind the triangle inequality: heights `a, b, c`, and steps `p, q, r` across. -/
theorem cone {a b c p q r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : r ≤ 1) (h : r ≤ p + q) :
    |a - c| + min a c * r ≤ (|a - b| + min a b * p) + (|b - c| + min b c * q) := by
  rcases le_total (min a c) b with l | l
  · have h1 : min a c * p ≤ min a b * p := mul_le_mul_of_nonneg_right (le_min (min_le_left _ _) l) hp
    have h2 : min a c * q ≤ min b c * q := mul_le_mul_of_nonneg_right (le_min l (min_le_right _ _)) hq
    have h3 : min a c * r ≤ min a c * (p + q) := mul_le_mul_of_nonneg_left h (le_min ha hc)
    linarith [abs_sub_le a b c]
  · obtain ⟨l1, l2⟩ := le_min_iff.1 l
    rw [min_eq_right l1, min_eq_left l2, abs_of_nonneg (sub_nonneg.2 l1), abs_sub_comm b c,
      abs_of_nonneg (sub_nonneg.2 l2)]
    have h3 : b * r ≤ b * (p + q) := mul_le_mul_of_nonneg_left h hb
    rcases le_total a c with ac | ac
    · rw [min_eq_left ac, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ac)]
      nlinarith
    · rw [min_eq_right ac, abs_of_nonneg (sub_nonneg.2 ac)]
      nlinarith

/-- For every closed set `F` of numbers from -1 to 1 that is not empty, the line has a distance with
the usual convergent sequences and limits whose completion adds one point for each element of `F` and
no other. -/
theorem line_adds {F : Set ℝ} (hc : IsClosed F) (ne : F.Nonempty) (hF : F ⊆ Icc (-1) 1) :
    IsDistance (wave F) ∧ AgreeOnLimits line (wave F) ∧
    Completes (wave F) (waves F) Sum.inl ∧
    (range (Sum.inl : ℝ → ℝ ⊕ F))ᶜ = range Sum.inr := by
  -- one formula for all points
  let col : ℝ ⊕ F → ℝ := Sum.elim Real.sin (↑)
  let ht : ℝ ⊕ F → ℝ := Sum.elim (height F) fun _ => 0
  let pl : ℝ ⊕ F → ℝ := Sum.elim id fun _ => 0
  have hp := height_pos F
  have h0 : ∀ a, 0 ≤ ht a := by rintro (x | s); exacts [(hp x).le, le_rfl]
  have e : ∀ a b, waves F a b = |col a - col b| + (|ht a - ht b| + min (ht a) (ht b) * min 1 |pl a - pl b|) := by
    rintro (x | s) (y | t)
    · exact add_assoc _ _ _
    · simp [waves, col, ht, (hp x).le, abs_of_pos (hp x)]
    · simp [waves, col, ht, (hp y).le, abs_of_pos (hp y), abs_sub_comm]
    · simp [waves, col, ht]
  have m0 : ∀ a b, 0 ≤ min (ht a) (ht b) * min 1 |pl a - pl b| := fun a b =>
    mul_nonneg (le_min (h0 a) (h0 b)) (le_min zero_le_one (abs_nonneg _))
  have dis : IsDistance (waves F) := by
    refine ⟨fun a b => ?_, fun a b => ⟨fun h => ?_, ?_⟩, fun a b => ?_, fun a b c => ?_⟩
    · rw [e]; have := m0 a b; positivity
    · rw [e] at h
      have h1 := abs_nonneg (col a - col b)
      have h2 := abs_nonneg (ht a - ht b)
      have h3 := m0 a b
      have c0 : col a = col b := sub_eq_zero.1 (abs_eq_zero.1 (by linarith))
      have t0 : ht a = ht b := sub_eq_zero.1 (abs_eq_zero.1 (by linarith))
      have p0 : min (ht a) (ht b) * min 1 |pl a - pl b| = 0 := by linarith
      rcases a with x | s <;> rcases b with y | t
      · rw [t0, min_self] at p0
        rcases mul_eq_zero.1 p0 with h | h
        · exact absurd h (hp y).ne'
        · rcases min_choice 1 |x - y| with g | g
          · exact absurd (g.symm.trans h) one_ne_zero
          · rw [sub_eq_zero.1 (abs_eq_zero.1 (g.symm.trans h))]
      · exact absurd t0 (hp x).ne'
      · exact absurd t0.symm (hp y).ne'
      · exact congrArg _ (Subtype.ext c0)
    · rintro rfl; simp [e]
    · rw [e, e, abs_sub_comm, abs_sub_comm (ht a), min_comm (ht a), abs_sub_comm (pl a)]
    · rw [e, e, e]
      have h1 := abs_sub_le (col a) (col b) (col c)
      have h2 := cone (h0 a) (h0 b) (h0 c) (p := min 1 |pl a - pl b|) (q := min 1 |pl b - pl c|)
        (r := min 1 |pl a - pl c|) (le_min zero_le_one (abs_nonneg _))
        (le_min zero_le_one (abs_nonneg _)) (min_le_left _ _) (by
          have := abs_sub_le (pl a) (pl b) (pl c)
          have := abs_nonneg (pl a - pl b)
          have := abs_nonneg (pl b - pl c)
          rcases min_cases 1 |pl a - pl b| with g | g <;>
            rcases min_cases 1 |pl b - pl c| with g' | g' <;>
            rcases min_cases 1 |pl a - pl c| with g'' | g'' <;> linarith)
      linarith
  -- limits at an old point
  have old : ∀ (a : ℕ → ℝ ⊕ F) (p : ℝ), Tendsto (fun n => ht (a n)) atTop (𝓝 (height F p)) →
      (∀ ε > 0, ∃ N, ∀ n ≥ N, min (ht (a n)) (height F p) * min 1 |pl (a n) - p| < ε) →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∃ x, a n = Sum.inl x ∧ |x - p| < ε := by
    intro a p h1 h2 ε he
    have q := half_pos (hp p)
    obtain ⟨M, hM⟩ := eventually_atTop.1 (h1.eventually_const_lt (half_lt_self (hp p)))
    obtain ⟨N, hN⟩ := h2 (height F p / 2 * min 1 ε) (mul_pos q (lt_min one_pos he))
    refine ⟨max M N, fun n hn => ?_⟩
    have l1 := hM n (le_of_max_le_left hn)
    have l2 := hN n (le_of_max_le_right hn)
    have l3 : height F p / 2 ≤ min (ht (a n)) (height F p) := le_min l1.le (by linarith)
    have l4 : min 1 |pl (a n) - p| < min 1 ε := by
      by_contra! g
      exact absurd (mul_le_mul l3 g (lt_min one_pos he).le (q.le.trans l3)) (not_le.2 l2)
    cases g : a n with
    | inl x =>
      refine ⟨x, rfl, ?_⟩
      rw [g] at l4
      by_contra! c
      exact absurd (min_le_min_left 1 c) (not_le.2 l4)
    | inr s =>
      rw [g] at l1
      exact absurd l1 (not_lt.2 q.le)
  have lim_old : ∀ (x : ℕ → ℝ) (p : ℝ), Tendsto x atTop (𝓝 p) → Lim (wave F) x p := by
    intro x p h
    have c : Continuous fun x => wave F x p := by
      have := height_continuous F
      have := Real.continuous_sin
      unfold wave
      fun_prop
    have := (c.tendsto p).comp h
    rw [show wave F p p = 0 by simp [wave]] at this
    exact this
  have same : AgreeOnLimits line (wave F) := by
    intro x p
    rw [lim_line]
    refine ⟨lim_old x p, fun h => ?_⟩
    have h : Lim (waves F) (fun n => Sum.inl (x n)) (Sum.inl p) := h
    have k1 : Tendsto (fun n => ht (Sum.inl (x n))) atTop (𝓝 (height F p)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h
      rw [e, Real.dist_eq]
      have := m0 (Sum.inl (x n)) (Sum.inl p)
      have := abs_nonneg (col (Sum.inl (x n)) - col (Sum.inl p))
      change |ht (Sum.inl (x n)) - ht (Sum.inl p)| ≤ _
      linarith
    refine Metric.tendsto_atTop.2 fun ε he => ?_
    obtain ⟨N, hN⟩ := old _ p k1 (fun ε he => (Metric.tendsto_atTop.1 h ε he).imp fun N hN n hn => by
      refine lt_of_le_of_lt ?_ (lt_of_abs_lt (by simpa using hN n hn))
      rw [e]
      have := abs_nonneg (col (Sum.inl (x n)) - col (Sum.inl p))
      have := abs_nonneg (ht (Sum.inl (x n)) - ht (Sum.inl p))
      change min (ht (Sum.inl (x n))) (ht (Sum.inl p)) * min 1 |pl (Sum.inl (x n)) - pl (Sum.inl p)| ≤ _
      linarith) ε he
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨y, hy, l⟩ := hN n hn
    rwa [Real.dist_eq, Sum.inl_injective hy]
  refine ⟨⟨fun x y => dis.nonneg (.inl x) (.inl y), fun x y => (dis.zero_iff (.inl x) (.inl y)).trans
      Sum.inl_injective.eq_iff, fun x y => dis.symm (.inl x) (.inl y),
      fun x y z => dis.triangle (.inl x) (.inl y) (.inl z)⟩, same,
    ⟨dis, fun a ha => ?_, fun _ _ => rfl, ?_⟩, isCompl_range_inl_range_inr.compl_eq⟩
  · -- the parts of the distance settle
    have part : ∀ f : ℝ ⊕ F → ℝ, (∀ a b, |f a - f b| ≤ waves F a b) →
        ∃ l, Tendsto (fun n => f (a n)) atTop (𝓝 l) := fun f hf =>
      cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε he =>
        (ha ε he).imp fun N hN m hm n hn => (hf _ _).trans_lt (hN m hm n hn))
    obtain ⟨s, hs⟩ := part col fun a b => by
      rw [e]; have := m0 a b; have := abs_nonneg (ht a - ht b); linarith
    obtain ⟨t, htt⟩ := part ht fun a b => by
      rw [e]; have := m0 a b; have := abs_nonneg (col a - col b); linarith
    rcases (ge_of_tendsto' htt fun n => h0 (a n)).eq_or_lt with t0 | t0
    · -- the height goes to 0: the limit is a new point
      subst t0
      have near : ∀ a, Metric.infDist (col a) F ≤ ht a := by
        rintro (x | s)
        · exact le_add_of_nonneg_left (by positivity)
        · exact (Metric.infDist_zero_of_mem s.2).le
      have sF : s ∈ F := (hc.mem_iff_infDist_zero ne).2 (le_antisymm
        (le_of_tendsto_of_tendsto' (((Metric.continuous_infDist_pt F).tendsto s).comp hs) htt
          fun n => near _) Metric.infDist_nonneg)
      refine ⟨Sum.inr ⟨s, sF⟩, ?_⟩
      have := ((hs.sub_const s).abs).add htt
      rw [sub_self, abs_zero, add_zero] at this
      refine this.congr fun n => ?_
      rw [e]
      simp [col, ht, abs_of_nonneg (h0 (a n)), h0 (a n)]
    · -- the height stays away from 0: the places settle
      obtain ⟨M, hM⟩ := eventually_atTop.1 (htt.eventually_const_lt (half_lt_self t0))
      have old' : ∀ n ≥ M, ∃ x, a n = Sum.inl x := fun n hn => by
        cases g : a n with
        | inl x => exact ⟨x, rfl⟩
        | inr s =>
          have := hM n hn
          rw [g] at this
          exact absurd this (not_lt.2 (half_pos t0).le)
      have c : CauchySeq fun n => pl (a n) := Metric.cauchySeq_iff.2 fun ε he => by
        obtain ⟨N, hN⟩ := ha (t / 2 * min 1 ε) (mul_pos (half_pos t0) (lt_min one_pos he))
        refine ⟨max M N, fun m hm n hn => ?_⟩
        have l := hN m (le_of_max_le_right hm) n (le_of_max_le_right hn)
        rw [e] at l
        have l1 := abs_nonneg (col (a m) - col (a n))
        have l2 := abs_nonneg (ht (a m) - ht (a n))
        have l3 : t / 2 ≤ min (ht (a m)) (ht (a n)) :=
          le_min (hM m (le_of_max_le_left hm)).le (hM n (le_of_max_le_left hn)).le
        rw [Real.dist_eq]
        by_contra! g
        have := mul_le_mul l3 (min_le_min_left 1 g) (lt_min one_pos he).le ((half_pos t0).le.trans l3)
        linarith
      obtain ⟨p, hp'⟩ := cauchySeq_tendsto_of_complete c
      refine ⟨Sum.inl p, (lim_old _ p hp').congr' ((eventually_ge_atTop M).mono fun n hn => ?_)⟩
      obtain ⟨x, hx⟩ := old' n hn
      simp only [hx]
      rfl
  · rintro (p | s)
    · exact ⟨fun _ => p, by simp only [Lim, (dis.zero_iff _ _).2 rfl]; exact tendsto_const_nhds⟩
    · -- the places where the sine is `s`, farther and farther to the right
      let x : ℕ → ℝ := fun n => Real.arcsin s + n * (2 * Real.pi)
      have sx : ∀ n, Real.sin (x n) = s := fun n => by
        rw [Real.sin_add_nat_mul_two_pi, Real.sin_arcsin (hF s.2).1 (hF s.2).2]
      refine ⟨x, ?_⟩
      have far : Tendsto (fun n => 1 + |x n|) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_abs_atTop_atTop.comp
          (tendsto_atTop_add_const_left _ _
            (tendsto_natCast_atTop_atTop.atTop_mul_const Real.two_pi_pos)))
      refine (far.const_div_atTop 1).congr fun n => ?_
      change _ = |Real.sin (x n) - s| + height F (x n)
      rw [height, sx, Metric.infDist_zero_of_mem s.2]
      simp

/-- Yes: exactly three points. And so for every number of points from 1 on. (With no point more it is
the usual distance.) -/
theorem three : (range (Sum.inl : ℝ → ℝ ⊕ ({-1, 0, 1} : Set ℝ)))ᶜ.ncard = 3 ∧
    IsDistance (wave {-1, 0, 1}) ∧ AgreeOnLimits line (wave {-1, 0, 1}) ∧
    Completes (wave {-1, 0, 1}) (waves {-1, 0, 1}) Sum.inl ∧
    ∀ n ≥ 1, ∃ F : Set ℝ, IsDistance (wave F) ∧ AgreeOnLimits line (wave F) ∧
      Completes (wave F) (waves F) Sum.inl ∧ (range (Sum.inl : ℝ → ℝ ⊕ F))ᶜ.ncard = n := by
  have count : ∀ F : Set ℝ, (range (Sum.inr : F → ℝ ⊕ F)).ncard = F.ncard := fun F => by
    rw [← image_univ, ncard_image_of_injective _ Sum.inr_injective, ncard_univ, Nat.card_coe_set_eq]
  have h := line_adds (F := {-1, 0, 1}) (Set.toFinite _).isClosed ⟨0, by simp⟩ (by
    rintro x (rfl | rfl | rfl) <;> norm_num)
  refine ⟨?_, h.1, h.2.1, h.2.2.1, fun n hn => ?_⟩
  · rw [h.2.2.2, count, ncard_eq_three]
    exact ⟨-1, 0, 1, by norm_num, by norm_num, by norm_num, rfl⟩
  · let f : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have inj : Function.Injective f := fun a b e => by
      have : (a : ℝ) + 1 = b + 1 := by simpa [f] using e
      exact_mod_cast add_right_cancel this
    have h := line_adds (F := f '' Iio n) ((finite_Iio n).image f).isClosed ⟨f 0, 0, hn, rfl⟩ (by
      rintro _ ⟨k, _, rfl⟩
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      exact ⟨by linarith [show 0 ≤ f k by positivity], (div_le_one (by positivity)).2 (by linarith)⟩)
    refine ⟨_, h.1, h.2.1, h.2.2.1, ?_⟩
    rw [h.2.2.2, count, ncard_image_of_injective _ inj, ncard_eq_toFinset_card']
    simp

/-- Where the first idea of the note is right. If every sequence of the larger space has a subsequence
that converges there, and only finitely many points are added to the line, then these are at most
two. -/
theorem at_most_two {Y : Type*} [MetricSpace Y] [CompactSpace Y] {i : ℝ → Y} (hi : IsEmbedding i)
    (hd : DenseRange i) (fin : (range i)ᶜ.Finite) : (range i)ᶜ.ncard ≤ 2 := by
  -- what the line comes near to again and again along the sets `T R`
  let near (T : ℝ → Set ℝ) : Set Y := {p | p ∉ range i ∧ ∀ R, p ∈ closure (i '' T R)}
  have one : ∀ T : ℝ → Set ℝ, (∀ R, IsPreconnected (T R)) → (∀ R, ∀ x ∈ T R, R < |x|) →
      (near T).Subsingleton := by
    intro T con far p hp q hq
    by_contra pq
    obtain ⟨U, hU, pU, hq'⟩ : ∃ U, IsOpen U ∧ p ∈ U ∧ closure U ∩ ((range i)ᶜ \ {p}) = ∅ := by
      have op : IsOpen ((range i)ᶜ \ {p})ᶜ := (fin.subset sdiff_subset).isClosed.isOpen_compl
      obtain ⟨V, hV, cV, sub⟩ := exists_mem_nhds_isClosed_subset (op.mem_nhds (x := p) (by simp))
      refine ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.2 hV, ?_⟩
      refine disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun y hy => sub ?_)
      exact closure_minimal interior_subset cV hy
    have fr : frontier U ⊆ range i := by
      intro y hy
      by_contra no
      by_cases yp : y = p
      · rw [hU.frontier_eq, yp] at hy
        exact hy.2 pU
      · exact (hq' ▸ (⟨hy.1, no, yp⟩ : y ∈ closure U ∩ ((range i)ᶜ \ {p})) : y ∈ (∅ : Set Y))
    have com : IsCompact (i ⁻¹' frontier U) := by
      rw [hi.isCompact_iff, image_preimage_eq_of_subset fr]
      exact isClosed_frontier.isCompact
    obtain ⟨R, hR⟩ := com.isBounded.exists_norm_le
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 (hp.2 R) U hU pU
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 (hq.2 R) (closure U)ᶜ isClosed_closure.isOpen_compl
      fun c => (hq' ▸ (⟨c, hq.1, Ne.symm pq⟩ : q ∈ closure U ∩ ((range i)ᶜ \ {p})) : q ∈ (∅ : Set Y))
    obtain ⟨w, -, w1, w2⟩ := (con R).image i hi.continuous.continuousOn U (closure U)ᶜ hU
      isClosed_closure.isOpen_compl (by
        rintro _ ⟨x, hx, rfl⟩
        by_contra c
        simp only [mem_union, mem_compl_iff, not_or, not_not] at c
        exact absurd (hR x (hU.frontier_eq ▸ ⟨c.2, c.1⟩ : i x ∈ frontier U)) (not_le.2 (far R x hx)))
      ⟨y, hy2, hy1⟩ ⟨z, hz2, hz1⟩
    exact w2 (subset_closure w1)
  have right := one (fun R => Ioi |R|) (fun _ => isPreconnected_Ioi) fun R x hx =>
    (le_abs_self R).trans_lt (lt_of_lt_of_le hx (le_abs_self x))
  have left := one (fun R => Iio (-|R|)) (fun _ => isPreconnected_Iio) fun R x hx => by
    have hx : x < -|R| := hx
    linarith [le_abs_self R, neg_le_abs x]
  have r1 := right.finite.to_subtype
  have l1 := left.finite.to_subtype
  refine (ncard_le_ncard (t := near (fun R => Ioi |R|) ∪ near (fun R => Iio (-|R|))) ?_
    (right.finite.union left.finite)).trans ((ncard_union_le _ _).trans
      (add_le_add (ncard_le_one_iff_subsingleton.2 right) (ncard_le_one_iff_subsingleton.2 left)))
  intro p hp
  by_contra no
  simp only [near, mem_union, mem_ofPred_eq, not_or, not_and, not_forall] at no
  obtain ⟨R, hR⟩ := no.1 hp
  obtain ⟨S, hS⟩ := no.2 hp
  have cover : range i ⊆ i '' Iio (-|S|) ∪ i '' Icc (-|S|) |R| ∪ i '' Ioi |R| := by
    rintro _ ⟨x, rfl⟩
    rcases lt_or_ge x (-|S|) with h | h
    · exact Or.inl (Or.inl ⟨x, h, rfl⟩)
    rcases le_or_gt x |R| with h' | h'
    · exact Or.inl (Or.inr ⟨x, ⟨h, h'⟩, rfl⟩)
    · exact Or.inr ⟨x, h', rfl⟩
  have := closure_mono cover (hd p)
  rw [closure_union, closure_union, (isCompact_Icc.image hi.continuous).isClosed.closure_eq] at this
  rcases this with (h | ⟨x, _, h⟩) | h
  · exact hS h
  · exact hp ⟨x, h⟩
  · exact hR h

/-! ## `ends`: the tree -/

/-- The tree. A node is the finite word of the turns that lead to it from the root. If the ways to two
different nodes run together for exactly `n` branches, their distance is `1/2ⁿ`. The points that are
added are the ways that never end, and they do not fit into a list. -/
theorem tree : Completes (fun x y : List Bool => Word.near Word.half (Word.fin x) (Word.fin y))
      (Word.near Word.half) Word.fin ∧
    (range (Word.fin : List Bool → Word Bool))ᶜ = range Word.inf ∧
    Function.Injective (Word.inf : (ℕ → Bool) → Word Bool) ∧
    ¬ (range (Word.fin : List Bool → Word Bool))ᶜ.Countable :=
  have h := Word.completion (α := Bool) Word.half_weights
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 inferInstance⟩

/-! ## `ends`: groups -/

section Group

variable {G : Type*} [Group G]

/-- One step with a generator or the opposite of one. -/
def Step (S : Set G) (g h : G) : Prop := ∃ s ∈ S, h = g * s ∨ g = h * s

/-- One can go from `g` to `h` by steps without entering the closed set `F`. -/
def Joined (S F : Set G) (g h : G) : Prop :=
  g ∉ F ∧ Relation.ReflTransGen (fun x y => Step S x y ∧ y ∉ F) g h

/-- A sequence of places goes off to infinity if it leaves each finite set for ever. -/
def Away (u : ℕ → G) : Prop := ∀ F : Set G, F.Finite → ∃ N, ∀ n ≥ N, u n ∉ F

/-- The definition of the note, with finite sets in place of balls: whatever finite set is closed, late
places on the two can still be joined outside it. Only the group and its generators occur. -/
def SameEnd (S : Set G) (u v : ℕ → G) : Prop :=
  ∀ F : Set G, F.Finite → ∃ N, ∀ m ≥ N, ∀ n ≥ N, Joined S F (u m) (v n)

/-- The ball: the places that are reached from the beginning with at most `n` steps. -/
def ball (S : Set G) : ℕ → Set G
  | 0 => {1}
  | n + 1 => ball S n ∪ {h | ∃ g ∈ ball S n, Step S g h}

theorem Joined.not_mem {S F : Set G} {g h : G} (j : Joined S F g h) : h ∉ F := by
  rcases Relation.ReflTransGen.cases_tail j.2 with e | ⟨_, _, h⟩
  exacts [e ▸ j.1, h.2]

theorem Joined.trans {S F : Set G} {g h k : G} (j : Joined S F g h) (j' : Joined S F h k) :
    Joined S F g k := ⟨j.1, j.2.trans j'.2⟩

theorem Step.symm {S : Set G} {g h : G} : Step S g h → Step S h g := fun ⟨s, hs, h⟩ => ⟨s, hs, h.symm⟩

theorem Joined.step {S F : Set G} {g h : G} (hg : g ∉ F) (hh : h ∉ F) (s : Step S g h) :
    Joined S F g h := ⟨hg, .single ⟨s, hh⟩⟩

theorem Joined.symm {S F : Set G} {g h : G} (j : Joined S F g h) : Joined S F h g := by
  obtain ⟨hg, j⟩ := j
  induction j with
  | refl => exact ⟨hg, .refl⟩
  | tail j s ih => exact (Joined.step s.2 ih.1 s.1.symm).trans ih

theorem Joined.mono {S F F' : Set G} (h : F ⊆ F') {g k : G} (j : Joined S F' g k) : Joined S F g k :=
  ⟨fun c => j.1 (h c), Relation.ReflTransGen.mono (fun _ _ s => ⟨s.1, fun c => s.2 (h c)⟩) _ _ j.2⟩

/-- For ways, that is, for sequences that go by steps and go off to infinity, "the same end" is an
equivalence. So one can speak of the ends, and count them. -/
theorem equivalence (S : Set G) :
    (∀ u : ℕ → G, (∀ n, Step S (u n) (u (n + 1))) → Away u → SameEnd S u u) ∧
    (∀ u v : ℕ → G, SameEnd S u v → SameEnd S v u) ∧
    ∀ u v w : ℕ → G, SameEnd S u v → SameEnd S v w → SameEnd S u w := by
  refine ⟨fun u st aw F hF => ?_, fun u v h F hF => ?_, fun u v w h h' F hF => ?_⟩
  · obtain ⟨N, hN⟩ := aw F hF
    have from_N : ∀ n ≥ N, Joined S F (u N) (u n) := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => exact ⟨hN N le_rfl, .refl⟩
      | succ n hn ih => exact ih.trans (.step (hN n hn) (hN _ (Nat.le_succ_of_le hn)) (st n))
    exact ⟨N, fun m hm n hn => (from_N m hm).symm.trans (from_N n hn)⟩
  · exact (h F hF).imp fun N hN m hm n hn => (hN n hn m hm).symm
  · obtain ⟨M, hM⟩ := h F hF
    obtain ⟨N, hN⟩ := h' F hF
    exact ⟨max M N, fun m hm n hn => (hM m (le_of_max_le_left hm) (max M N) (le_max_left _ _)).trans
      (hN _ (le_max_right _ _) n (le_of_max_le_right hn))⟩

/-- For finitely many generators the definition says the same with balls. -/
theorem with_balls {S : Set G} (hS : S.Finite) (gen : Subgroup.closure S = ⊤) (u v : ℕ → G) :
    SameEnd S u v ↔ ∀ r, ∃ N, ∀ m ≥ N, ∀ n ≥ N, Joined S (ball S r) (u m) (v n) := by
  have fin : ∀ r, (ball S r).Finite := by
    intro r
    induction r with
    | zero => exact finite_singleton 1
    | succ r ih =>
      refine ih.union (((ih.prod hS).image fun p => p.1 * p.2).union
        ((ih.prod hS).image fun p => p.1 * p.2⁻¹) |>.subset ?_)
      rintro h ⟨g, hg, s, hs, rfl | rfl⟩
      · exact Or.inl ⟨(g, s), ⟨hg, hs⟩, rfl⟩
      · exact Or.inr ⟨(h * s, s), ⟨hg, hs⟩, by simp⟩
  have mono : Monotone (ball S) := monotone_nat_of_le_succ fun _ => subset_union_left
  have all : ∀ g : G, ∃ r, g ∈ ball S r := by
    intro g
    have : g ∈ Subgroup.closure S := gen ▸ Subgroup.mem_top g
    induction this using Subgroup.closure_induction_right with
    | one => exact ⟨0, rfl⟩
    | mul_right x _ s hs ih =>
      obtain ⟨r, hr⟩ := ih
      exact ⟨r + 1, Or.inr ⟨x, hr, s, hs, Or.inl rfl⟩⟩
    | mul_inv_cancel x _ s hs ih =>
      obtain ⟨r, hr⟩ := ih
      exact ⟨r + 1, Or.inr ⟨x, hr, s, hs, Or.inr (by simp)⟩⟩
  refine ⟨fun h r => h _ (fin r), fun h F hF => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, F ⊆ ball S r := by
    choose f hf using all
    obtain ⟨r, hr⟩ := (hF.image f).bddAbove
    exact ⟨r, fun g hg => mono (hr ⟨g, hg, rfl⟩) (hf g)⟩
  exact (h r).imp fun N hN m hm n hn => (hN m hm n hn).mono hr

/-- The last question. For two finite sets of generators of the same group, the same sequences have the
same end. -/
theorem other_generators {S T : Set G} (hS : S.Finite) (hT : T.Finite)
    (gS : Subgroup.closure S = ⊤) (gT : Subgroup.closure T = ⊤) (u v : ℕ → G) :
    SameEnd S u v ↔ SameEnd T u v := by
  have key : ∀ {S T : Set G}, S.Finite → Subgroup.closure T = ⊤ → SameEnd S u v → SameEnd T u v := by
    intro S T hS gT h F hF
    -- a detour with steps of `T` that passes only through the places `g * p`
    have detour : ∀ x : G, ∃ P : Set G, P.Finite ∧ ∀ g, (∀ p ∈ P, g * p ∉ F) → Joined T F g (g * x) := by
      intro x
      have : x ∈ Subgroup.closure T := gT ▸ Subgroup.mem_top x
      induction this using Subgroup.closure_induction_right with
      | one => exact ⟨{1}, finite_singleton 1, fun g hg => by
          have := hg 1 rfl
          rw [mul_one] at this ⊢
          exact ⟨this, .refl⟩⟩
      | mul_right x _ t ht ih =>
        obtain ⟨P, hP, h⟩ := ih
        refine ⟨insert (x * t) P, hP.insert _, fun g hg => ?_⟩
        have j := h g fun p hp => hg p (mem_insert_of_mem _ hp)
        exact j.trans (.step j.not_mem (hg _ (mem_insert _ _)) ⟨t, ht, Or.inl (mul_assoc _ _ _).symm⟩)
      | mul_inv_cancel x _ t ht ih =>
        obtain ⟨P, hP, h⟩ := ih
        refine ⟨insert (x * t⁻¹) P, hP.insert _, fun g hg => ?_⟩
        have j := h g fun p hp => hg p (mem_insert_of_mem _ hp)
        exact j.trans (.step j.not_mem (hg _ (mem_insert _ _)) ⟨t, ht, Or.inr (by group)⟩)
    choose P hP hj using detour
    let F' : Set G := F ∪ ⋃ s ∈ S, (fun q : G × G => q.1 * q.2⁻¹) '' F ×ˢ P s
    have fin : F'.Finite := hF.union (hS.biUnion fun s _ => (hF.prod (hP s)).image _)
    have out : ∀ g ∉ F', ∀ s ∈ S, Joined T F g (g * s) := fun g hg s hs => hj s g fun p hp c =>
      hg (Or.inr (mem_biUnion hs ⟨(g * p, p), ⟨c, hp⟩, by simp⟩))
    refine (h F' fin).imp fun N hN m hm n hn => ?_
    obtain ⟨h1, j⟩ := hN m hm n hn
    generalize v n = w at j
    induction j with
    | refl => exact ⟨fun c => h1 (Or.inl c), .refl⟩
    | @tail b c j s ih =>
      have hb : b ∉ F' := Joined.not_mem ⟨h1, j⟩
      obtain ⟨⟨s, hs, rfl | rfl⟩, hc⟩ := s
      · exact ih.trans (out b hb s hs)
      · exact ih.trans (out c hc s hs).symm
  exact ⟨key hS gT, key hT gS⟩

end Group

/-! ### The grid has one end -/

/-- The first town: the pairs of whole numbers. -/
abbrev Town : Type := Multiplicative (ℤ × ℤ)

/-- The place `x` steps to the east and `y` to the north. -/
def place (x y : ℤ) : Town := Multiplicative.ofAdd (x, y)

/-- One step to the east, and one to the north. -/
def compass : Set Town := {place 1 0, place 0 1}

/-- Outside of a square around the beginning any two places of the grid can be joined. -/
theorem grid_joined (F : Set Town) (r : ℤ) (hF : ∀ x y, place x y ∈ F → |x| ≤ r ∧ |y| ≤ r) (x y x' y' : ℤ)
    (h : r < |x| ∨ r < |y|) (h' : r < |x'| ∨ r < |y'|) :
    Joined compass F (place x y) (place x' y') := by
  have out : ∀ x y, r < |x| ∨ r < |y| → place x y ∉ F := fun x y h c => by
    have := hF x y c
    omega
  have east : ∀ y, r < |y| → ∀ x x', Joined compass F (place x y) (place x' y) := by
    intro y hy
    have one : ∀ x (n : ℕ), Joined compass F (place x y) (place (x + n) y) := by
      intro x n
      induction n with
      | zero => simpa using ⟨out x y (Or.inr hy), Relation.ReflTransGen.refl⟩
      | succ n ih =>
        refine ih.trans (.step (out _ _ (Or.inr hy)) (out _ _ (Or.inr hy))
          ⟨place 1 0, Or.inl rfl, Or.inl ?_⟩)
        simp only [place, ← ofAdd_add, Prod.mk_add_mk, add_zero, Nat.cast_succ, add_assoc]
    intro x x'
    rcases le_total x x' with l | l
    · simpa [Int.toNat_of_nonneg (sub_nonneg.2 l)] using one x (x' - x).toNat
    · simpa [Int.toNat_of_nonneg (sub_nonneg.2 l)] using (one x' (x - x').toNat).symm
  have north : ∀ x, r < |x| → ∀ y y', Joined compass F (place x y) (place x y') := by
    intro x hx
    have one : ∀ y (n : ℕ), Joined compass F (place x y) (place x (y + n)) := by
      intro y n
      induction n with
      | zero => simpa using ⟨out x y (Or.inl hx), Relation.ReflTransGen.refl⟩
      | succ n ih =>
        refine ih.trans (.step (out _ _ (Or.inl hx)) (out _ _ (Or.inl hx))
          ⟨place 0 1, Or.inr rfl, Or.inl ?_⟩)
        simp only [place, ← ofAdd_add, Prod.mk_add_mk, add_zero, Nat.cast_succ, add_assoc]
    intro y y'
    rcases le_total y y' with l | l
    · simpa [Int.toNat_of_nonneg (sub_nonneg.2 l)] using one y (y' - y).toNat
    · simpa [Int.toNat_of_nonneg (sub_nonneg.2 l)] using (one y' (y - y').toNat).symm
  have big : r < |(|r| + 1)| := by rw [abs_of_pos (by positivity)]; linarith [le_abs_self r]
  have hub : ∀ x y, r < |x| ∨ r < |y| → Joined compass F (place x y) (place (|r| + 1) (|r| + 1)) := by
    rintro x y (h | h)
    · exact (north x h y _).trans (east _ big x _)
    · exact (east y h x _).trans (north _ big y _)
  exact (hub x y h).trans (hub x' y' h').symm

/-- The grid is generated by the two steps; any two sequences that go off to infinity lead to the same
end; and there is a way that goes off, straight to the east. So this town has exactly one end. -/
theorem grid_one_end : Subgroup.closure compass = ⊤ ∧
    (∀ u v : ℕ → Town, Away u → Away v → SameEnd compass u v) ∧
    ∃ u : ℕ → Town, (∀ n, Step compass (u n) (u (n + 1))) ∧ Away u := by
  refine ⟨eq_top_iff.2 fun g _ => ?_, fun u v hu hv F hF => ?_, fun n => place n 0, fun n =>
    ⟨place 1 0, Or.inl rfl, Or.inl ?_⟩, fun F hF => ?_⟩
  · have e : g = place 1 0 ^ g.toAdd.1 * place 0 1 ^ g.toAdd.2 := by
      apply Multiplicative.toAdd.injective
      simp [place]
    rw [e]
    exact mul_mem (zpow_mem (Subgroup.subset_closure (Or.inl rfl)) _)
      (zpow_mem (Subgroup.subset_closure (Or.inr rfl)) _)
  · obtain ⟨r, hr⟩ := (hF.image fun g : Town => max |g.toAdd.1| |g.toAdd.2|).bddAbove
    have hF' : ∀ x y, place x y ∈ F → |x| ≤ r ∧ |y| ≤ r := fun x y h => max_le_iff.1 (hr ⟨_, h, rfl⟩)
    have box : {g : Town | |g.toAdd.1| ≤ r ∧ |g.toAdd.2| ≤ r}.Finite := by
      refine ((finite_Icc (-r) r).prod (finite_Icc (-r) r)).subset fun g hg => ?_
      exact ⟨abs_le.1 hg.1, abs_le.1 hg.2⟩
    obtain ⟨M, hM⟩ := hu _ box
    obtain ⟨N, hN⟩ := hv _ box
    refine ⟨max M N, fun m hm n hn => grid_joined F r hF' _ _ _ _ ?_ ?_⟩
    · by_contra! c; exact hM m (le_of_max_le_left hm) c
    · by_contra! c; exact hN n (le_of_max_le_right hn) c
  · simp only [place, ← ofAdd_add, Prod.mk_add_mk, add_zero, Nat.cast_succ]
  · have inj : Function.Injective fun n : ℕ => place n 0 := fun a b h => by
      simpa [place] using h
    obtain ⟨N, hN⟩ := (hF.preimage inj.injOn).bddAbove
    exact ⟨N + 1, fun n hn c => absurd (hN c) (by omega)⟩

/-! ### The other town has more ends than a list can hold -/

/-- The second town, the free group with two generators. -/
abbrev FreeTown : Type := FreeGroup Bool

/-- Its two generators. -/
def two : Set FreeTown := range FreeGroup.of

/-- The way that follows the infinite word `u`. -/
def follow (u : ℕ → Bool) : ℕ → FreeTown
  | 0 => 1
  | n + 1 => follow u n * FreeGroup.of (u n)

theorem follow_word (u : ℕ → Bool) (n : ℕ) :
    (follow u n).toWord = (List.range n).map fun i => (u i, true) := by
  induction n with
  | zero => simp [follow]
  | succ n ih =>
    rw [follow, FreeGroup.of, FreeGroup.toWord_mul_mk_eq, ih, ite_eq_right, List.range_succ]
    · simp
    · intro h
      obtain ⟨i, -, h⟩ := List.mem_map.1 (List.mem_of_getLast? h)
      simp at h

/-- A step between two words of more than `n` letters does not change the first `n + 1` letters. So two
places can be joined outside the words with at most `n` letters only if they begin alike. -/
theorem joined_alike {n : ℕ} {g h : FreeTown}
    (j : Joined two {g : FreeTown | g.toWord.length ≤ n} g h) :
    g.toWord.take (n + 1) = h.toWord.take (n + 1) := by
  have step : ∀ (g : FreeTown) (a : Bool), n < g.toWord.length →
      n < (g * FreeGroup.of a).toWord.length →
      g.toWord.take (n + 1) = (g * FreeGroup.of a).toWord.take (n + 1) := by
    intro g a h1 h2
    rw [FreeGroup.of, FreeGroup.toWord_mul_mk_eq] at h2 ⊢
    split_ifs at h2 ⊢
    · rw [List.length_dropLast] at h2
      rw [List.dropLast_eq_take, List.take_take, min_eq_left (by omega)]
    · rw [List.concat_eq_append, List.take_append_of_le_length h1]
  obtain ⟨hg, j⟩ := j
  induction j with
  | refl => rfl
  | @tail b c j s ih =>
    have hb : n < b.toWord.length := not_le.1 (Joined.not_mem ⟨hg, j⟩)
    obtain ⟨⟨_, ⟨a, rfl⟩, rfl | rfl⟩, hc⟩ := s
    · exact ih.trans (step b a hb (not_le.1 hc))
    · exact ih.trans (step c a (not_le.1 hc) hb).symm

/-- In the second town each infinite word in the two generators is a way that goes off to infinity, and
different words lead to different ends. So the ends do not fit into a list: for every list of
sequences there is a way that has the same end as none of them. -/
theorem free_many_ends : Subgroup.closure two = ⊤ ∧
    (∀ u, (∀ n, Step two (follow u n) (follow u (n + 1))) ∧ Away (follow u)) ∧
    (∀ u v, u ≠ v → ¬ SameEnd two (follow u) (follow v)) ∧
    ∀ e : ℕ → ℕ → FreeTown, ∃ u, ∀ k, ¬ SameEnd two (follow u) (e k) := by
  have len : ∀ u n, (follow u n).toWord.length = n := fun u n => by simp [follow_word]
  have diff : ∀ u v, u ≠ v → ¬ SameEnd two (follow u) (follow v) := by
    intro u v ne h
    obtain ⟨k, hk⟩ := Function.ne_iff.1 ne
    have fin : {g : FreeTown | g.toWord.length ≤ k}.Finite :=
      (List.finite_length_le (Bool × Bool) k).preimage FreeGroup.toWord_injective.injOn
    obtain ⟨N, hN⟩ := h _ fin
    have j := joined_alike (hN (max N (k + 1)) (le_max_left _ _) (max N (k + 1)) (le_max_left _ _))
    have l : k < max N (k + 1) := lt_of_lt_of_le k.lt_succ_self (le_max_right _ _)
    have := congrArg (fun l => l[k]?) j
    simp [follow_word] at this
    exact hk this
  refine ⟨FreeGroup.closure_range_of _, fun u => ⟨fun n => ⟨_, ⟨u n, rfl⟩, Or.inl rfl⟩, fun F hF => ?_⟩,
    diff, fun e => ?_⟩
  · have inj : Function.Injective (follow u) := fun a b h => by rw [← len u a, h, len]
    obtain ⟨N, hN⟩ := (hF.preimage inj.injOn).bddAbove
    exact ⟨N + 1, fun n hn c => absurd (hN c) (by omega)⟩
  · by_contra! all
    choose k hk using fun u => all u
    obtain ⟨-, sy, tr⟩ := equivalence two
    have inj : Function.Injective k := fun u v h => by
      by_contra ne
      exact diff u v ne (tr _ _ _ (hk u) (sy _ _ (h ▸ hk v)))
    have := inj.countable
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := hf fun n => !f n n
    simpa using congrFun hn n

end Ends

end Arche.Developments.TheHorizon.Assignments
