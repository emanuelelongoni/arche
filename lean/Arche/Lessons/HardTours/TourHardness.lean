import Arche.Lessons.HardTours.HamiltonUndirected
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# No factor can be guaranteed for the travelling salesman without the triangle inequality

Tours and their lengths as in `comb.approx.tour`, tables of distances as words with the numbers in
binary form, and the proof of `comb.approx.tour-hardness`. Polynomial time means time on a finite
stack machine, as in the lessons on complexity.
-/

namespace Arche.Lessons.HardTours.TourHardness

open Function Polynomial TauCeti.Computability
open Arche.Lessons.Complexity Shared
open Arche.Lessons.Complexity.Loops (Word)
open Computability (encodeNat)
open GraphsCode HamiltonUndirected

/-! ### Distances -/

/-- The distances between `n` cities: symmetric, and positive integers for two different cities.
In the table the distance of a city from itself is written as `0`. -/
structure IsDistance {n : ℕ} (d : Fin n → Fin n → ℕ) : Prop where
  symm : ∀ i j, d i j = d j i
  pos : ∀ i j, i ≠ j → 0 < d i j
  self : ∀ i, d i i = 0

/-- The length of a tour: the sum of the distances of consecutive cities. -/
def tourLength {n : ℕ} (d : Fin n → Fin n → ℕ) (l : List (Fin n)) : ℕ :=
  ((steps l).map fun p => d p.1 p.2).sum

/-- The smallest length of a tour. -/
noncomputable def opt {n : ℕ} (d : Fin n → Fin n → ℕ) : ℕ :=
  sInf {L | ∃ l, IsTour l ∧ tourLength d l = L}

section
variable {n : ℕ} {d : Fin n → Fin n → ℕ}

lemma opt_le {l : List (Fin n)} (hl : IsTour l) : opt d ≤ tourLength d l :=
  Nat.sInf_le ⟨l, hl, rfl⟩

lemma isTour_finRange (n : ℕ) : IsTour (List.finRange n) :=
  ⟨List.nodup_finRange n, List.mem_finRange⟩

/-- There is a shortest tour. -/
lemma exists_opt (d : Fin n → Fin n → ℕ) : ∃ l, IsTour l ∧ tourLength d l = opt d :=
  Nat.sInf_mem (s := {L | ∃ l, IsTour l ∧ tourLength d l = L}) ⟨_, _, isTour_finRange n, rfl⟩

lemma length_tour {l : List (Fin n)} (hl : IsTour l) : l.length = n := by
  rw [← List.toFinset_card_of_nodup hl.1, Finset.eq_univ_of_forall fun v =>
    List.mem_toFinset.mpr (hl.2 v)]
  simp

/-- Consecutive cities are different. -/
lemma steps_ne (hn : 2 ≤ n) {l : List (Fin n)} (hl : IsTour l) {p : Fin n × Fin n}
    (hp : p ∈ steps l) : p.1 ≠ p.2 := by
  obtain ⟨i, hi, rfl⟩ := mem_steps.mp hp
  have hlen := length_tour hl
  intro e
  have e := hl.1.getElem_inj_iff.mp e
  rcases Nat.lt_or_ge (i + 1) l.length with h | h
  · rw [Nat.mod_eq_of_lt h] at e; omega
  · rw [show i + 1 = l.length by omega, Nat.mod_self] at e; omega

/-- A tour consists of `n` distances that are at least `1`. -/
lemma le_tourLength (hn : 2 ≤ n) (hd : ∀ i j, i ≠ j → 0 < d i j) {l : List (Fin n)}
    (hl : IsTour l) : n ≤ tourLength d l := by
  have := List.length_nsmul_le_sum ((steps l).map fun p => d p.1 p.2) 1 (by
    simp only [List.mem_map]
    rintro _ ⟨p, hp, rfl⟩
    exact hd _ _ (steps_ne hn hl hp))
  simpa [tourLength, length_steps, length_tour hl] using this

lemma le_opt (hn : 2 ≤ n) (hd : ∀ i j, i ≠ j → 0 < d i j) : n ≤ opt d := by
  obtain ⟨l, hl, e⟩ := exists_opt d
  exact e ▸ le_tourLength hn hd hl

/-- A tour with the distances `1` has the length `n`. -/
lemma tourLength_eq {l : List (Fin n)} (hl : IsTour l) (h : ∀ p ∈ steps l, d p.1 p.2 = 1) :
    tourLength d l = n := by
  rw [tourLength, List.map_congr_left h]
  simp [length_steps, length_tour hl]
end

/-! ### Step 1: the gap -/

section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (big : ℕ)

open Classical in
/-- The distance is `1` for an edge and `big` for the other pairs. -/
noncomputable def gap (i j : Fin n) : ℕ := if i = j then 0 else if G.Adj i j then 1 else big

variable {G big}

lemma gap_isDistance (hb : 0 < big) : IsDistance (gap G big) where
  symm i j := by
    by_cases h : i = j
    · rw [h]
    · by_cases e : G.Adj i j
      · simp [gap, h, Ne.symm h, e, e.symm]
      · have e' : ¬ G.Adj j i := fun h => e h.symm
        simp [gap, h, Ne.symm h, e, e']
  pos i j h := by simp only [gap, h, ite_false]; split <;> omega
  self i := by simp [gap]

/-- A Hamilton cycle is a tour of length `n`, and no tour is shorter. -/
theorem opt_gap (hn : 3 ≤ n) (hb : 0 < big) (h : HamCycle G.Adj) : opt (gap G big) = n := by
  obtain ⟨l, hl, h⟩ := h
  refine le_antisymm ?_ (le_opt (by omega) (gap_isDistance hb).pos)
  refine (opt_le hl).trans (tourLength_eq hl fun p hp => ?_).le
  simp [gap, h p hp, (h p hp).ne]

/-- A tour that is not a Hamilton cycle contains two consecutive cities that are not joined. -/
theorem long_tour (hn : 3 ≤ n) {l : List (Fin n)} (hl : IsTour l)
    (h : ¬ ∀ p ∈ steps l, G.Adj p.1 p.2) : big ≤ tourLength (gap G big) l := by
  push Not at h
  obtain ⟨p, hp, h⟩ := h
  have := List.single_le_sum (l := (steps l).map fun p => gap G big p.1 p.2)
    (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hp)
  rwa [gap, ite_eq_right (steps_ne (by omega) hl hp), ite_eq_right h] at this
end

/-! ### Tables and tours as words -/

/-- The table of the numbers `r x y`, one word for each row. -/
def numRows {β : Type} (V : List β) (r : β → β → ℕ) : List Word :=
  V.map fun x => listWord (V.map fun y => encodeNat (r x y))

/-- The table of the distances as a word, with the numbers in binary form. -/
def distWord {n : ℕ} (d : Fin n → Fin n → ℕ) : Word := listWord (numRows (List.finRange n) d)

/-- A tour as a word: the numbers of the cities in binary form. -/
def tourWord {n : ℕ} (l : List (Fin n)) : Word := listWord (l.map fun i => encodeNat i.val)

lemma numRows_map {β γ : Type} (f : β → γ) (V : List β) (r : γ → γ → ℕ) :
    numRows (V.map f) r = numRows V fun x y => r (f x) (f y) := by
  simp [numRows, Function.comp_def]

lemma range_graph {N : ℕ} (G : SimpleGraph (Fin N)) :
    range (GraphsCode.matrix G) = (List.finRange N).map fun i : Fin N => ones i := by
  rw [GraphsCode.range_matrix, List.ofFn_eq_map]

/-- The distances of Step 1, read from the matrix of the graph. -/
def gapAt (big : ℕ) (M : List Word) (u v : Word) : ℕ :=
  if decide (u = v) then 0 else if joined M u v then 1 else big

lemma numRows_gap {N : ℕ} (G : SimpleGraph (Fin N)) (big : ℕ) :
    listWord (numRows (range (GraphsCode.matrix G)) (gapAt big (GraphsCode.matrix G))) =
      distWord (gap G big) := by
  rw [range_graph, numRows_map, distWord]
  congr 2; funext i j
  have := joined_matrix G i j
  by_cases h : i = j
  · simp [gapAt, gap, h]
  · by_cases e : G.Adj i j
    · simp [gapAt, gap, h, e, this.mpr e, Fin.val_inj]
    · simp [gapAt, gap, h, e, mt this.mp e, Fin.val_inj]

/-- Two numbers of cities in binary form belong to joined vertices. -/
def joinedNum (M : List Word) (p : Word × Word) : Bool :=
  (range M).any fun u => (range M).any fun v =>
    (decide (encodeNat u.length = p.1) && decide (encodeNat v.length = p.2)) && joined M u v

lemma encodeNat_inj {a b : ℕ} : encodeNat a = encodeNat b ↔ a = b :=
  ⟨fun h => by rw [← value_encodeNat a, h, value_encodeNat], fun h => by rw [h]⟩

lemma joinedNum_matrix {N : ℕ} (G : SimpleGraph (Fin N)) (i j : Fin N) :
    joinedNum (GraphsCode.matrix G) (encodeNat i.val, encodeNat j.val) = true ↔ G.Adj i j := by
  simp only [joinedNum, range_graph, List.any_eq_true, List.mem_map, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq, encodeNat_inj]
  constructor
  · rintro ⟨_, ⟨i', rfl⟩, _, ⟨j', rfl⟩, ⟨hi, hj⟩, h⟩
    rw [length_ones] at hi hj
    rw [← Fin.ext hi, ← Fin.ext hj]
    exact (joined_matrix G _ _).mp h
  · exact fun h => ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, by simp, (joined_matrix G i j).mpr h⟩

section
variable {α β : Type} [Coded α] [Coded β]

/-- The length of a word as a number. -/
lemma Poly.wordLength {w : α → Word} (hw : Poly w) : Poly fun a => (w a).length := by
  refine Poly.comp (g := fun w : Word => w.length) ?_ hw
  have run (w : Word) : w.foldl (fun (s : ℕ) _ => s + 1) 0 = w.length := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w b ih => simp [ih]
  have h := Poly.foldWord (α := Word) (x := fun w => w) .id (init := fun _ => (0 : ℕ)) (.const _)
    (step := fun _ s _ => s + 1) (Poly.add (by fun_prop) (.const 1)) ⟨X, fun w pre hp => by
      rw [run, sz_nat, sz_word, eval_X]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hp.length_le⟩
  simpa only [run] using h

lemma Poly.numRows {V : α → List β} (hV : Poly V) {r : α → β → β → ℕ}
    (hr : Poly fun p : α × β × β => r p.1 p.2.1 p.2.2) : Poly fun a => numRows (V a) (r a) := by
  refine Poly.map hV (f := fun a x => listWord ((V a).map fun y => encodeNat (r a x y))) ?_
  exact Poly.listWord (Poly.map (α := α × β) (l := fun p => V p.1) (hV.comp (by fun_prop))
    (f := fun p y => encodeNat (r p.1 p.2 y))
    (Poly.digits (hr.comp (f := fun p : (α × β) × β => (p.1.1, p.1.2, p.2)) (by fun_prop))))

lemma Poly.gapAt {big : α → ℕ} (hb : Poly big) {M : α → List Word} (hM : Poly M) {u v : α → Word}
    (hu : Poly u) (hv : Poly v) : Poly fun a => gapAt (big a) (M a) (u a) (v a) :=
  (Poly.eq hu hv).ite (.const _) ((Poly.joined hM hu hv).ite (.const _) hb)

lemma poly_joinedNum : Poly fun q : List Word × Word × Word => joinedNum q.1 q.2 := by
  have hr : Poly fun q : List Word × Word × Word => range q.1 := Poly.range (by fun_prop)
  refine Poly.any hr (f := fun q u => (range q.1).any fun v =>
    (decide (encodeNat u.length = q.2.1) && decide (encodeNat v.length = q.2.2)) &&
      joined q.1 u v) ?_
  refine Poly.any (α := (List Word × Word × Word) × Word) (l := fun p => range p.1.1)
    (hr.comp (by fun_prop)) (f := fun p v => (decide (encodeNat p.2.length = p.1.2.1) &&
      decide (encodeNat v.length = p.1.2.2)) && joined p.1.1 p.2 v) ?_
  exact ((Poly.eq (Poly.digits (Poly.wordLength (by fun_prop))) (by fun_prop)).and
    (Poly.eq (Poly.digits (Poly.wordLength (by fun_prop))) (by fun_prop))).and
      (Poly.joined (by fun_prop) (by fun_prop) (by fun_prop))
end

/-! ### Step 2: the decision -/

/-- An algorithm that computes the function `A` on words finds for all distances between `n ≥ 3`
cities a tour whose length is at most `a n` times the smallest one. -/
def Guarantee (A : Word → Word) (a : ℕ → ℝ) : Prop :=
  ∀ n, 3 ≤ n → ∀ d : Fin n → Fin n → ℕ, IsDistance d →
    ∃ l, IsTour l ∧ A (distWord d) = tourWord l ∧ (tourLength d l : ℝ) ≤ a n * opt d

/-- Steps 1 and 2 with a factor that may depend on the number `n` of cities; it is a natural
number, and `a n * n + 1` is computed in polynomial time. -/
theorem of_guarantee {A : Word → Word} (hA : IsPolyTime A) {a : ℕ → ℕ}
    (ha : Poly fun M : List Word => a M.length * M.length + 1) (h : Guarantee A fun n => a n) :
    {L : Language Bool | InP L} = {L | InNP L} := by
  refine NpFacts.p_eq_np hamUndirected_complete (inP_iff_poly.mpr ?_)
  -- the distances for the graph, the tour that is found, and the answer
  let D (x : Word) : Word := listWord (numRows (range (readList x))
    (gapAt (a (readList x).length * (readList x).length + 1) (readList x)))
  let ans (x : Word) : Bool := isGraph x &&
    (steps (readList (A (D x)))).all fun p => joinedNum (readList x) p
  have hD : Poly D := by
    have hb := ha.comp (f := readList) (by fun_prop)
    exact Poly.listWord (Poly.numRows (Poly.range (by fun_prop))
      (r := fun x => gapAt (a (readList x).length * (readList x).length + 1) (readList x))
      (Poly.gapAt (hb.comp (f := fun p : Word × Word × Word => p.1) (by fun_prop)) (by fun_prop)
        (by fun_prop) (by fun_prop)))
  refine ⟨ans, poly_isGraph.and (Poly.all (Poly.steps (Poly.readList ((Poly.ofPolyTime hA).comp hD)))
    (f := fun x p => joinedNum (readList x) p)
    (poly_joinedNum.comp (f := fun q : Word × Word × Word => (readList q.1, q.2))
      (by fun_prop))), fun x => ?_⟩
  simp only [ans, Bool.and_eq_true]
  by_cases hx : isGraph x = true
  swap
  · exact iff_of_false (fun h => hx (mem_hamUndirected.mp h).1) fun h => hx h.1
  rw [and_iff_right hx]
  obtain ⟨N, G, hN, rfl⟩ : ∃ (N : ℕ) (G : SimpleGraph (Fin N)), 3 ≤ N ∧ x = graphWord G := by
    simp only [isGraph, Bool.and_eq_true, decide_eq_true_eq] at hx
    exact ⟨_, readGraph (readList x), by simpa [range_eq] using hx.1,
      by rw [graphWord_readGraph, hx.2]⟩
  have hlen : (GraphsCode.matrix G).length = N := by simp [GraphsCode.matrix]
  obtain ⟨l, hl, hAl, hle⟩ := h N hN _ (gap_isDistance (G := G) (Nat.succ_pos (a N * N)))
  have e : A (D (graphWord G)) = tourWord l := by
    rw [← hAl]
    simp only [D, readList_graphWord, hlen]
    rw [numRows_gap]
  have answer : ((steps (readList (A (D (graphWord G))))).all fun p =>
      joinedNum (readList (graphWord G)) p) = true ↔ ∀ p ∈ steps l, G.Adj p.1 p.2 := by
    rw [e, tourWord, readList_listWord, readList_graphWord, steps_map]
    simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun p _ => joinedNum_matrix G p.1 p.2
  rw [mem_graphWord hN, answer]
  -- the answer yes is right, and a graph with a Hamilton cycle gets this answer
  refine ⟨fun hG => ?_, fun h => ⟨l, hl, h⟩⟩
  by_contra hne
  have h₁ := long_tour (big := a N * N + 1) hN hl hne
  rw [opt_gap hN (Nat.succ_pos _) hG] at hle
  have h₂ : tourLength (gap G (a N * N + 1)) l ≤ a N * N := by
    dsimp only at hle; exact_mod_cast hle
  omega

/-- comb.approx.tour-hardness.proof. If for some `α ≥ 1` a machine finds in polynomial time, for
all distances between `n ≥ 3` cities, a tour whose length is at most `α` times the smallest length,
then P is equal to NP. -/
theorem tour_hardness {α : ℝ} (_ : 1 ≤ α) {A : Word → Word} (hA : IsPolyTime A)
    (h : Guarantee A fun _ => α) : {L : Language Bool | InP L} = {L | InNP L} := by
  -- replace `α` by a larger integer
  refine of_guarantee hA (a := fun _ => ⌈α⌉₊) ?_ fun n hn d hd => ?_
  · have := Poly.sum (Poly.map (α := List Word) .id (f := fun _ _ => ⌈α⌉₊) (.const _))
    have h' := Poly.add this (.const 1)
    convert h' using 2 with M
    simp [mul_comm]
  · obtain ⟨l, hl, e, hle⟩ := h n hn d hd
    exact ⟨l, hl, e, hle.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil α) (Nat.cast_nonneg _))⟩

/-- The first remark: the same holds with the factor `2 ^ n`. -/
theorem remark_power {A : Word → Word} (hA : IsPolyTime A) (h : Guarantee A fun n => 2 ^ n) :
    {L : Language Bool | InP L} = {L | InNP L} := by
  refine of_guarantee hA (a := fun n => 2 ^ n) ?_ (by simpa using h)
  -- the digits of `2 ^ n`: zeros, and a one at the end
  have hpow : Poly fun M : List Word => 2 ^ M.length := by
    have hz : Poly fun M : List Word => M.flatMap fun _ => [false] :=
      Poly.joinWords .id (f := fun _ _ => [false]) (.const _)
    have hd : Poly fun M : List Word => trim ((M.flatMap fun _ => [false]) ++ [true]) :=
      Poly.trim (hz.append (.const _))
    intro u
    obtain ⟨g, hg, e⟩ := hd ()
    refine ⟨g, hg, fun M => (e M).trans ?_⟩
    change trim _ = encodeNat _
    have : (M.flatMap fun _ => [false]) = List.replicate M.length false := by
      induction M with
      | nil => rfl
      | cons w M ih => simp [List.replicate_succ, ih]
    rw [trim_eq, this, num_append, num_zeros]; simp
  have := Poly.sum (Poly.map (α := List Word) .id (f := fun M _ => 2 ^ M.length)
    (hpow.comp (by fun_prop)))
  have h' := Poly.add this (.const 1)
  convert h' using 2 with M
  simp [mul_comm]

/-- The second remark: if two vertices that are not joined have a common neighbour, the triangle
inequality fails. -/
theorem remark_triangle {n : ℕ} {G : SimpleGraph (Fin n)} {a : ℕ} (ha : 1 ≤ a) (hn : 3 ≤ n)
    {x y z : Fin n} (hxz : x ≠ z) (h : ¬ G.Adj x z) (h₁ : G.Adj x y) (h₂ : G.Adj y z) :
    gap G (a * n + 1) x y + gap G (a * n + 1) y z < gap G (a * n + 1) x z := by
  simp only [gap, hxz, h, h₁, h₂, h₁.ne, h₂.ne, ite_true, ite_false]
  nlinarith

end Arche.Lessons.HardTours.TourHardness
