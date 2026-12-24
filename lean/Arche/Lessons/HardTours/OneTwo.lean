import Arche.Lessons.HardTours.TourHardness

/-!
# Distances one and two

The three parts of `x.comb.approx.one-two.solution`: every tour is at most twice as long as a
shortest one, it is NP-complete to decide whether there is a tour of length at most `L`, and the
gap in the reduction is too small to exclude a factor.
-/

namespace Arche.Lessons.HardTours.OneTwo

open Function TauCeti.Computability TauCeti.BitString
open Arche.Lessons.Complexity Shared
open Arche.Lessons.Complexity.Loops (Word)
open Computability (encodeNat)
open GraphsCode HamiltonUndirected TourHardness

/-- All distances between different cities are `1` or `2`. -/
structure IsOneTwo {n : ℕ} (d : Fin n → Fin n → ℕ) : Prop extends IsDistance d where
  values : ∀ i j, i ≠ j → d i j = 1 ∨ d i j = 2

/-! ### Step 1 -/

section
variable {n : ℕ} {d : Fin n → Fin n → ℕ}

/-- The triangle inequality. -/
theorem triangle (hd : IsOneTwo d) {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    d x z ≤ d x y + d y z := by
  have := hd.values x z hxz
  have := hd.pos x y hxy
  have := hd.pos y z hyz
  omega

/-- The length of a tour is at least `n` and at most `2 n`. -/
theorem tour_bounds (hn : 3 ≤ n) (hd : IsOneTwo d) {l : List (Fin n)} (hl : IsTour l) :
    n ≤ tourLength d l ∧ tourLength d l ≤ 2 * n := by
  refine ⟨le_tourLength (by omega) hd.pos hl, ?_⟩
  have := List.sum_le_length_nsmul ((steps l).map fun p => d p.1 p.2) 2 (by
    simp only [List.mem_map]
    rintro _ ⟨p, hp, rfl⟩
    have := hd.values _ _ (steps_ne (by omega) hl hp)
    omega)
  simpa [tourLength, length_steps, length_tour hl, mul_comm] using this

theorem at_most_twice (hn : 3 ≤ n) (hd : IsOneTwo d) {l : List (Fin n)} (hl : IsTour l) :
    tourLength d l ≤ 2 * opt d := by
  have := (tour_bounds hn hd hl).2
  have := le_opt (d := d) (by omega) hd.pos
  omega
end

/-! ### Step 2: the reduction for finite sets -/

section
variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- The distance is `1` for an edge and `2` for the other pairs. -/
noncomputable abbrev oneTwo : Fin n → Fin n → ℕ := gap G 2

lemma oneTwo_isOneTwo : IsOneTwo (oneTwo G) where
  toIsDistance := gap_isDistance (by omega)
  values i j h := by simp only [gap, h, ite_false]; split <;> simp

lemma sum_le_length {l : List ℕ} (h : ∀ a ∈ l, 0 < a) : l.sum ≤ l.length ↔ ∀ a ∈ l, a = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₁ := h a (by simp)
    have ih := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h₂ : l.length ≤ l.sum := by
      simpa using List.length_nsmul_le_sum l 1 fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.sum_cons, List.length_cons, List.forall_mem_cons, ← ih]
    omega

/-- A tour has a length of at most `n` exactly if all its distances are `1`, that is, if it is a
Hamilton cycle. -/
theorem short_iff (hn : 3 ≤ n) {l : List (Fin n)} (hl : IsTour l) :
    tourLength (oneTwo G) l ≤ n ↔ ∀ p ∈ steps l, G.Adj p.1 p.2 := by
  have h := sum_le_length (l := (steps l).map fun p => oneTwo G p.1 p.2) (by
    simp only [List.mem_map]
    rintro _ ⟨p, hp, rfl⟩
    exact (oneTwo_isOneTwo G).pos _ _ (steps_ne (by omega) hl hp))
  rw [List.length_map, length_steps, length_tour hl] at h
  refine h.trans ?_
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun p hp => ?_
  have := steps_ne (by omega) hl hp
  by_cases e : G.Adj p.1 p.2 <;> simp [gap, this, e]

theorem ham_iff (hn : 3 ≤ n) :
    HamCycle G.Adj ↔ ∃ l, IsTour l ∧ tourLength (oneTwo G) l ≤ n :=
  exists_congr fun _ => and_congr_right fun hl => (short_iff G hn hl).symm
end

/-! ### The problem and its certificates -/

/-- The words that consist of a number `L` in binary form and a table of distances `1` and `2`
between `n ≥ 3` cities, for which there is a tour of length at most `L`. -/
def shortTour : Language Bool :=
  {x | ∃ (n : ℕ) (d : Fin n → Fin n → ℕ) (L : ℕ), 3 ≤ n ∧ IsOneTwo d ∧
    x = pair (encodeNat L) (distWord d) ∧ ∃ l, IsTour l ∧ tourLength d l ≤ L}

/-- The number in a table; the places are given in ones. -/
def dist (T : List Word) (u v : Word) : ℕ :=
  value ((readList (T[u.length]?.getD []))[v.length]?.getD [])

/-- The table and the number `L` of an input. -/
def rows (x : Word) : List Word := readList (cut x).2
def limit (x : Word) : ℕ := value (cut x).1

/-- The conditions for the distance of two cities. -/
def fine (T : List Word) (u v : Word) : Bool := decide (dist T u v = dist T v u) &&
  if decide (u = v) then decide (dist T u v = 0)
  else decide (dist T u v = 1) || decide (dist T u v = 2)

/-- A word is a number with a table of distances `1` and `2` between at least three cities. -/
def isInput (x : Word) : Bool :=
  decide (([true, true, true] : Word).length ≤ (List.replicate (rows x).length true).length) &&
  (decide (pair (encodeNat (limit x)) (listWord (numRows (range (rows x)) (dist (rows x)))) = x) &&
    (range (rows x)).all fun u => (range (rows x)).all fun v => fine (rows x) u v)

/-- As many entries as the length of a tour. -/
def track (T : List Word) (l : List Word) : List Word :=
  (steps l).flatMap fun p => if decide (dist T p.1 p.2 = 2) then [[], []] else [[]]

/-- The length of the tour is not greater than `L`: no number below it is equal to `L`. -/
def short (x : Word) (l : List Word) : Bool :=
  !((range (track (rows x) l)).any fun u => decide (u.length = limit x))

section
variable {n : ℕ} {d : Fin n → Fin n → ℕ}

lemma length_numRows (d : Fin n → Fin n → ℕ) : (numRows (List.finRange n) d).length = n := by
  simp [numRows]

lemma range_numRows (d : Fin n → Fin n → ℕ) :
    range (numRows (List.finRange n) d) = (List.finRange n).map fun i : Fin n => ones i :=
  List.ext_getElem (by simp [range_eq, numRows]) fun i h₁ h₂ => by simp [range_eq]

lemma dist_numRows (d : Fin n → Fin n → ℕ) (i j : Fin n) :
    dist (numRows (List.finRange n) d) (ones i) (ones j) = d i j := by
  simp [dist, numRows, value_encodeNat]

lemma rows_input (L : ℕ) : rows (pair (encodeNat L) (distWord d)) = numRows (List.finRange n) d := by
  rw [rows, cut_pair, distWord, readList_listWord]

lemma limit_input (L : ℕ) : limit (pair (encodeNat L) (distWord d)) = L := by
  rw [limit, cut_pair, value_encodeNat]

lemma fine_iff {T : List Word} {u v : Word} : fine T u v = true ↔ dist T u v = dist T v u ∧
    (u = v → dist T u v = 0) ∧ (u ≠ v → dist T u v = 1 ∨ dist T u v = 2) := by
  by_cases h : u = v <;> simp [fine, h]

lemma isInput_input (hn : 3 ≤ n) (hd : IsOneTwo d) (L : ℕ) :
    isInput (pair (encodeNat L) (distWord d)) = true := by
  simp only [isInput, rows_input, limit_input, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simpa [length_numRows] using hn, ?_, ?_⟩
  · rw [range_numRows, numRows_map, distWord]
    simp only [dist_numRows]
  · simp only [range_numRows, List.all_eq_true, List.mem_map, List.mem_finRange, true_and]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [fine_iff, dist_numRows, dist_numRows]
    refine ⟨hd.symm i j, fun e => ?_, fun e => hd.values i j fun h => e (by rw [h])⟩
    rw [Fin.ext (ones_inj e)]; exact hd.self j

/-- The test `short` compares the length of the tour with `L`. -/
lemma short_code (hn : 3 ≤ n) (hd : IsOneTwo d) {x : Word} {code : Fin n → Word}
    (hc : ∀ i j, dist (rows x) (code i) (code j) = d i j) {l : List (Fin n)} (hl : IsTour l) :
    short x (l.map code) = true ↔ tourLength d l ≤ limit x := by
  have key : (track (rows x) (l.map code)).length = tourLength d l := by
    rw [track, steps_map, List.flatMap_map, List.length_flatMap, tourLength]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    simp only [Prod.map, hc]
    rcases hd.values _ _ (steps_ne (by omega) hl hp) with e | e <;> simp [e]
  simp only [short, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq, mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, length_ones]
  constructor
  · intro h
    by_contra hlt
    exact h ⟨limit x, by omega⟩ rfl
  · intro h i e
    have := i.2
    omega
end

/-- A tour is a certificate. -/
theorem mem_shortTour {x : Word} : x ∈ shortTour ↔ isInput x = true ∧
    ∃ l, tourCheck (range (rows x)) l = true ∧ short x l = true := by
  constructor
  · rintro ⟨n, d, L, hn, hd, rfl, l, hl, h⟩
    refine ⟨isInput_input hn hd L, ?_⟩
    refine (tours_code (range_nodup _) (code := fun i : Fin n => ones i)
      (fun i j h => Fin.ext (ones_inj h)) (fun b => ?_) fun l => short _ l = true).mp ⟨l, hl, ?_⟩
    · rw [rows_input, range_numRows]; simp
    · rw [short_code hn hd (fun i j => by rw [rows_input, dist_numRows]) hl, limit_input]
      exact h
  · rintro ⟨h, h'⟩
    simp only [isInput, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, fine_iff] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    let V := range (rows x)
    have hV : V.Nodup := range_nodup _
    have inj (i j : Fin V.length) (e : V[i] = V[j]) : i = j := Fin.ext (hV.getElem_inj_iff.mp e)
    have h₃ (i j : Fin V.length) := h₃ V[i] (List.getElem_mem i.2) V[j] (List.getElem_mem j.2)
    let d (i j : Fin V.length) : ℕ := dist (rows x) V[i] V[j]
    have hn : 3 ≤ V.length := by simpa [V, range_eq] using h₁
    have hd : IsOneTwo d :=
      { symm := fun i j => (h₃ i j).1
        self := fun i => (h₃ i i).2.1 rfl
        values := fun i j hne => (h₃ i j).2.2 fun e => hne (inj i j e)
        pos := fun i j hne => by
          have := (h₃ i j).2.2 fun e => hne (inj i j e)
          change 0 < dist _ _ _; omega }
    refine ⟨V.length, d, limit x, hn, hd, ?_, ?_⟩
    · have e : V = (List.finRange V.length).map fun i => V[i] :=
        List.ext_getElem (by simp) (by simp)
      conv_lhs => rw [← h₂]
      change pair _ (listWord (numRows V _)) = _
      conv_lhs => rw [e]
      rw [numRows_map]; rfl
    · obtain ⟨l, hl, h⟩ := (tours_code hV (code := fun i : Fin V.length => V[i])
        (fun i j => inj i j) (fun b => by
          rw [List.mem_iff_getElem]
          exact ⟨fun ⟨i, h, e⟩ => ⟨⟨i, h⟩, e⟩, fun ⟨i, e⟩ => ⟨i, i.2, e⟩⟩)
        fun l => short x l = true).mpr h'
      exact ⟨l, hl, (short_code hn hd (fun _ _ => rfl) hl).mp h⟩

section
variable {α : Type} [Coded α]

lemma Poly.dist {T : α → List Word} {u v : α → Word} (hT : Poly T) (hu : Poly u) (hv : Poly v) :
    Poly fun a => dist (T a) (u a) (v a) := by
  have get {m : α → List Word} {i : α → Word} (hm : Poly m) (hi : Poly i) :
      Poly fun a => (m a)[(i a).length]?.getD [] := by
    have := (Poly.get hm hi).optElim (.const []) (s := fun _ (w : Word) => w) (by fun_prop)
    convert this using 2 with a
    cases (m a)[(i a).length]? <;> rfl
  exact Poly.value (get (Poly.readList (get hT hu)) hv)

lemma poly_rows : Poly rows := Poly.readList (Poly.cut .id).snd'
lemma poly_limit : Poly limit := Poly.value (Poly.cut .id).fst'

lemma poly_isInput : Poly isInput := by
  have hd (u v : Word × Word × Word → Word) (hu : Poly u) (hv : Poly v) :
      Poly fun p : Word × Word × Word => dist (rows p.1) (u p) (v p) :=
    Poly.dist (poly_rows.comp (by fun_prop)) hu hv
  have h₁ := hd (fun p => p.2.1) (fun p => p.2.2) (by fun_prop) (by fun_prop)
  have h₂ := hd (fun p => p.2.2) (fun p => p.2.1) (by fun_prop) (by fun_prop)
  refine (Poly.lengthLE (Poly.ones poly_rows) (.const _)).and ((Poly.eq (Poly.pair poly_limit.digits
    (Poly.listWord (Poly.numRows (Poly.range poly_rows) (r := fun x => dist (rows x)) h₁))) .id).and
    (Poly.allPairs (Poly.range poly_rows) (f := fun x => fine (rows x)) ?_))
  exact (Poly.eq h₁ h₂).and ((Poly.eq (by fun_prop) (by fun_prop)).ite (Poly.eq h₁ (.const _))
    ((Poly.eq h₁ (.const _)).or (Poly.eq h₁ (.const _))))

lemma poly_short : Poly fun p : Word × List Word => short p.1 p.2 := by
  have ht : Poly fun p : Word × List Word => track (rows p.1) p.2 := by
    refine Poly.flatMap (l := fun p : Word × List Word => steps p.2) (Poly.steps (by fun_prop))
      (f := fun p q => if decide (dist (rows p.1) q.1 q.2 = 2) then [([] : Word), []] else [[]]) ?_
    exact (Poly.eq (Poly.dist (poly_rows.comp (by fun_prop)) (by fun_prop) (by fun_prop))
      (.const 2)).ite (.const _) (.const _)
  exact (Poly.any (Poly.range ht) (f := fun p u => decide (u.length = limit p.1))
    (Poly.eq (Poly.wordLength (by fun_prop)) (poly_limit.comp (by fun_prop)))).not
end

theorem shortTour_inNP : InNP shortTour :=
  inNP_of_tour poly_isInput (V := fun x => range (rows x)) (Poly.range poly_rows)
    (fun _ => range_nodup _) (good := short) poly_short fun _ => mem_shortTour

/-! ### The reduction on the machine -/

/-- The input for a graph: `L = n` and the distances `1` and `2`. Words that are no graph with at
least three vertices go to a fixed input with the answer no. -/
noncomputable def reduction (x : Word) : Word :=
  if isGraph x then pair (encodeNat (readList x).length)
    (listWord (numRows (range (readList x)) (gapAt 2 (readList x))))
  else pair (encodeNat 0) (distWord (oneTwo (⊥ : SimpleGraph (Fin 3))))

lemma mem_input {n : ℕ} {d : Fin n → Fin n → ℕ} (hn : 3 ≤ n) (hd : IsOneTwo d) (L : ℕ) :
    pair (encodeNat L) (distWord d) ∈ shortTour ↔ ∃ l, IsTour l ∧ tourLength d l ≤ L := by
  refine ⟨fun h => ?_, fun h => ⟨n, d, L, hn, hd, rfl, h⟩⟩
  obtain ⟨l, hl, h⟩ := (tours_code (range_nodup _) (code := fun i : Fin n => ones i)
    (fun i j h => Fin.ext (ones_inj h)) (fun b => by rw [rows_input, range_numRows]; simp)
    fun l => short _ l = true).mpr (mem_shortTour.mp h).2
  rw [short_code hn hd (fun i j => by rw [rows_input, dist_numRows]) hl, limit_input] at h
  exact ⟨l, hl, h⟩

theorem reduction_iff (x : Word) : x ∈ hamUndirected ↔ reduction x ∈ shortTour := by
  rw [reduction]
  split
  · next hx =>
    obtain ⟨N, G, hN, rfl⟩ : ∃ (N : ℕ) (G : SimpleGraph (Fin N)), 3 ≤ N ∧ x = graphWord G := by
      simp only [isGraph, Bool.and_eq_true, decide_eq_true_eq] at hx
      exact ⟨_, readGraph (readList x), by simpa [range_eq] using hx.1,
        by rw [graphWord_readGraph, hx.2]⟩
    have hlen : (GraphsCode.matrix G).length = N := by simp [GraphsCode.matrix]
    rw [mem_graphWord hN, readList_graphWord, hlen, numRows_gap,
      mem_input hN (oneTwo_isOneTwo G), ham_iff G hN]
  · next hx =>
    refine iff_of_false (fun h => hx (mem_hamUndirected.mp h).1) ?_
    rw [mem_input le_rfl (oneTwo_isOneTwo _)]
    rintro ⟨l, hl, h⟩
    have := (tour_bounds le_rfl (oneTwo_isOneTwo (⊥ : SimpleGraph (Fin 3))) hl).1
    omega

lemma poly_reduction : Poly reduction := by
  refine poly_isGraph.ite (Poly.pair (Poly.digits (Poly.length (by fun_prop))) ?_) (.const _)
  exact Poly.listWord (Poly.numRows (Poly.range (by fun_prop)) (r := fun x => gapAt 2 (readList x))
    (Poly.gapAt (.const 2) (by fun_prop) (by fun_prop) (by fun_prop)))

/-- Part (b). -/
theorem shortTour_complete : NPComplete shortTour :=
  NpFacts.complete_of_reducible hamUndirected_complete shortTour_inNP
    (reducible_iff_poly.mpr ⟨reduction, poly_reduction, reduction_iff⟩)

/-! ### Step 3: the gap is small -/

section
variable {n : ℕ}

/-- The path through the cities in their order. -/
def path (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

/-- All edges except the one between the first and the last city. -/
def almost (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ¬ (i.val + n = j.val + 1) ∧ ¬ (j.val + n = i.val + 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The tour `0, 1, …, n - 1` has the length `n + 1` if only its last step is no edge. -/
lemma length_order {G : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (h : ∀ i j : Fin n, i.val + 1 = j.val → G.Adj i j)
    (h' : ∀ i j : Fin n, i.val + 1 = n → j.val = 0 → ¬ G.Adj i j) :
    tourLength (oneTwo G) (List.finRange n) = n + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e : (steps (List.finRange (k + 1))).map (fun p => oneTwo G p.1 p.2) =
      List.ofFn fun i : Fin (k + 1) => oneTwo G i ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ :=
    List.ext_getElem (by simp [length_steps]) fun i h₁ h₂ => by
      simp only [List.getElem_map, getElem_steps, List.getElem_ofFn, List.getElem_finRange,
        List.length_finRange]
      rfl
  rw [tourLength, e, List.sum_ofFn, Fin.sum_univ_castSucc]
  have h₁ (i : Fin k) : oneTwo G i.castSucc
      ⟨(i.castSucc.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ = 1 := by
    have := h i.castSucc ⟨(i.castSucc.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ (by
      have := i.2
      simp only [Fin.val_castSucc]; rw [Nat.mod_eq_of_lt (by omega)])
    simp only [gap, this.ne, this, ite_true, ite_false]
  have h₂ : oneTwo G (Fin.last k)
      ⟨((Fin.last k).val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ = 2 := by
    have h₃ : ((Fin.last k).val + 1) % (k + 1) = 0 := by simp
    have := h' (Fin.last k) ⟨((Fin.last k).val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ rfl h₃
    have hne : Fin.last k ≠ ⟨((Fin.last k).val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ := by
      intro e
      have := (congrArg Fin.val e).trans h₃
      rw [Fin.val_last] at this
      omega
    simp only [gap, hne, this, ite_false]
  simp only [h₁, h₂]; simp

/-- A path has no Hamilton cycle. -/
lemma path_not_ham (hn : 3 ≤ n) : ¬ HamCycle (path n).Adj := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [hamCycle_iff]
  rintro ⟨g, hg, h⟩
  -- the first vertex has only one neighbour, so the cycle returns at once
  have next (y : Fin n) (hy : (path n).Adj ⟨0, by omega⟩ y) : y = ⟨1, by omega⟩ := by
    apply Fin.ext
    rcases hy with e | e
    · exact e.symm
    · simp at e
  have h₁ := next _ (h _)
  obtain ⟨z, hz⟩ := hg.surjective ⟨0, by omega⟩
  have hz' := h z
  rw [hz] at hz'
  obtain rfl := next z hz'.symm
  rcases hg.back (x := ⟨0, by omega⟩) (by rw [h₁, hz]) ⟨2, by omega⟩ with e | e
  · simp at e
  · rw [h₁] at e; simp at e

/-- For `n ≥ 4` the graph with one missing edge has a Hamilton cycle: exchange `0` and `1`. -/
lemma almost_ham (hn : 4 ≤ n) : HamCycle (almost n).Adj := by
  have hinj := (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩).injective
  refine ⟨(List.finRange n).map (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩),
    ⟨(List.nodup_finRange n).map hinj, fun v => List.mem_map.mpr
      ⟨_, List.mem_finRange _, Equiv.swap_apply_self _ _ v⟩⟩, ?_⟩
  have hval (i : Fin n) : (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ i).val =
      if i.val = 0 then 1 else if i.val = 1 then 0 else i.val := by
    simp only [Equiv.swap_apply_def, Fin.ext_iff]
    split
    · rfl
    · split <;> rfl
  rw [steps_map]
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  obtain ⟨i, hi, rfl⟩ := mem_steps.mp hp
  simp only [List.length_finRange] at hi
  simp only [Prod.map, almost, ne_eq, Fin.ext_iff, hval, List.getElem_finRange, Fin.val_cast,
    List.length_finRange]
  rcases Nat.lt_or_ge (i + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | contradiction
  · have h₀ : i ≠ 0 := by omega
    have h₁ : i ≠ 1 := by omega
    simp only [show i + 1 = n by omega, Nat.mod_self, h₀, h₁, ite_true, ite_false]
    refine ⟨by simp, ?_, ?_⟩ <;> omega

/-- Part (c). Let `α > 1` and `n ≥ 1 / (α - 1)`. A graph without a Hamilton cycle, the path, has a
tour of length `n + 1 ≤ α n`. If a graph has a Hamilton cycle, then `n` is the smallest length,
and a tour of length `n + 1` is within the factor `α`; for `n ≥ 4` there is a graph where such a
tour exists beside the Hamilton cycles. -/
theorem small_gap {α : ℝ} (hα : 1 < α) (hn : 3 ≤ n) (h : 1 / (α - 1) ≤ n) :
    (n + 1 : ℝ) ≤ α * n ∧
    (¬ HamCycle (path n).Adj ∧ ∃ l, IsTour l ∧ tourLength (oneTwo (path n)) l = n + 1) ∧
    (∀ G : SimpleGraph (Fin n), HamCycle G.Adj → opt (oneTwo G) = n) ∧
    (4 ≤ n → ∃ G : SimpleGraph (Fin n), HamCycle G.Adj ∧ ∃ l, IsTour l ∧
      (¬ ∀ p ∈ steps l, G.Adj p.1 p.2) ∧ tourLength (oneTwo G) l = n + 1 ∧
        (tourLength (oneTwo G) l : ℝ) ≤ α * opt (oneTwo G)) := by
  have hle : (n + 1 : ℝ) ≤ α * n := by
    rw [div_le_iff₀ (by linarith)] at h; linarith
  refine ⟨hle, ⟨path_not_ham hn, _, isTour_finRange n, length_order hn (fun i j h => .inl h) ?_⟩,
    fun G hG => opt_gap hn (by omega) hG, fun h₄ => ⟨almost n, almost_ham h₄, _, isTour_finRange n,
      ?_⟩⟩
  · rintro i j h₁ h₂ (h | h) <;> omega
  · have e : tourLength (oneTwo (almost n)) (List.finRange n) = n + 1 :=
      length_order hn (fun i j h => ⟨fun e => by rw [e] at h; omega, by omega, by omega⟩)
        fun i j h₁ h₂ h => h.2.2 (by omega)
    refine ⟨fun h => ?_, e, ?_⟩
    · have := (short_iff _ hn (isTour_finRange n)).mpr h
      omega
    · rw [e, opt_gap hn (by omega) (almost_ham h₄)]
      push_cast; exact hle
end

/-- x.comb.approx.one-two.solution. (a) For distances `1` and `2` the triangle inequality holds and
every tour is at most twice as long as a shortest one. (b) It is NP-complete to decide whether
there is a tour of length at most `L`. (c) The gap between `n` and `n + 1` does not exclude any
factor `α > 1`. -/
theorem one_two :
    (∀ (n : ℕ) (d : Fin n → Fin n → ℕ), 3 ≤ n → IsOneTwo d →
      (∀ x y z, x ≠ y → y ≠ z → x ≠ z → d x z ≤ d x y + d y z) ∧
        ∀ l, IsTour l → tourLength d l ≤ 2 * opt d) ∧
    NPComplete shortTour ∧
    ∀ (α : ℝ) (n : ℕ), 1 < α → 3 ≤ n → 1 / (α - 1) ≤ n →
      (n + 1 : ℝ) ≤ α * n ∧
      (¬ HamCycle (path n).Adj ∧ ∃ l, IsTour l ∧ tourLength (oneTwo (path n)) l = n + 1) ∧
      (∀ G : SimpleGraph (Fin n), HamCycle G.Adj → opt (oneTwo G) = n) ∧
      (4 ≤ n → ∃ G : SimpleGraph (Fin n), HamCycle G.Adj ∧ ∃ l, IsTour l ∧
        (¬ ∀ p ∈ steps l, G.Adj p.1 p.2) ∧ tourLength (oneTwo G) l = n + 1 ∧
          (tourLength (oneTwo G) l : ℝ) ≤ α * opt (oneTwo G)) :=
  ⟨fun _ _ hn hd => ⟨fun _ _ _ h₁ h₂ h₃ => triangle hd h₁ h₂ h₃, fun _ => at_most_twice hn hd⟩,
    shortTour_complete, fun _ _ => small_gap⟩

end Arche.Lessons.HardTours.OneTwo
