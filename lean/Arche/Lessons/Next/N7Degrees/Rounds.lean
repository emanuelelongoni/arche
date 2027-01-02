import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Cycles through all vertices: Ore's theorem by turning arcs of a circle, and the examples which
show that its bound cannot be lowered. -/
open SimpleGraph Finset
namespace Arche.Lessons.Next.N7Degrees.Rounds

section Circles
variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `1` for a bad place between `a` and `b`, and `0` if they are neighbours. -/
def miss (a b : V) : ℕ := if G.Adj a b then 0 else 1

/-- The number of bad places in a row. -/
def row : List V → ℕ
  | a :: b :: l => miss G a b + row (b :: l)
  | _ => 0

/-- The number of bad places in a circle: the row closes with its first vertex. -/
def circle : List V → ℕ
  | [] => 0
  | a :: l => row G (a :: l ++ [a])

/-- One turn: number the circle in a suitable way as `x, A, B`; the arc `A` is reversed and put
behind `B`. -/
def Turn (L M : List V) : Prop :=
  ∃ (x : V) (A B : List V), L ~r (x :: (A ++ B)) ∧ M = x :: (B ++ A.reverse)

/-- `Turns k L M`: the circle `L` becomes `M` after `k` turns, each with fewer bad places. -/
inductive Turns : ℕ → List V → List V → Prop
  | none (L) : Turns 0 L L
  | next {k L M N} : Turn L M → circle G M < circle G L → Turns k M N → Turns (k + 1) L N

variable {G}

lemma miss_comm (a b : V) : miss G a b = miss G b a := by simp [miss, G.adj_comm]

lemma row_split (s : List V) (a : V) (t : List V) :
    row G (s ++ a :: t) = row G (s ++ [a]) + row G (a :: t) := by
  induction s with
  | nil => simp [row]
  | cons b s ih => cases s with
    | nil => simp [row]
    | cons c s => simp only [List.cons_append, row] at ih ⊢; omega

lemma row_reverse (l : List V) : row G l.reverse = row G l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases l with
    | nil => rfl
    | cons b l =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        row_split, ← List.reverse_cons, ih]
      simp [row, miss_comm, add_comm]

lemma row_le (l : List V) : row G l ≤ l.length - 1 := by
  induction l with
  | nil => simp [row]
  | cons a l ih => cases l with
    | nil => simp [row]
    | cons b l =>
      have : miss G a b ≤ 1 := by unfold miss; split <;> omega
      simp only [row, List.length_cons] at ih ⊢; omega

/-- There are at most as many bad places as vertices. -/
lemma circle_le (l : List V) : circle G l ≤ l.length := by
  cases l with
  | nil => rfl
  | cons a l => simpa [circle] using row_le (G := G) (a :: l ++ [a])

lemma circle_append (p q : List V) : circle G (p ++ q) = circle G (q ++ p) := by
  cases p with
  | nil => simp
  | cons a p => cases q with
    | nil => simp
    | cons b q =>
      have h1 := row_split (G := G) (a :: p) b (q ++ [a])
      have h2 := row_split (G := G) (b :: q) a (p ++ [b])
      simp only [circle, List.cons_append, List.append_assoc] at h1 h2 ⊢
      omega

lemma row_bad (l : List V) (h : row G l ≠ 0) :
    ∃ s u w t, l = s ++ u :: w :: t ∧ ¬ G.Adj u w := by
  induction l with
  | nil => simp [row] at h
  | cons a l ih => cases l with
    | nil => simp [row] at h
    | cons b l =>
      by_cases e : G.Adj a b
      · obtain ⟨s, u, w, t, h1, h2⟩ := ih (by simpa [row, miss, e] using h)
        exact ⟨a :: s, u, w, t, by simp [h1], h2⟩
      · exact ⟨[], a, b, l, rfl, e⟩

/-- If there is a bad place, the circle can be numbered so that it lies between the last vertex
and the first one. -/
lemma number (L : List V) (two : 2 ≤ L.length) (h : circle G L ≠ 0) :
    ∃ x m y, L ~r (x :: m ++ [y]) ∧ ¬ G.Adj y x ∧ circle G (x :: m ++ [y]) = circle G L := by
  cases L with
  | nil => simp [circle] at h
  | cons a l =>
    obtain ⟨s, u, w, t, e, bad⟩ := row_bad _ h
    rcases List.eq_nil_or_concat t with rfl | ⟨t, c, rfl⟩
    · have e' : (a :: l) ++ [a] = (s ++ [u]) ++ [w] := by simpa using e
      obtain ⟨h1, h2⟩ := List.append_inj' e' rfl
      obtain rfl : a = w := by simpa using h2
      cases s with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h1
        simp [h1.2] at two
      | cons b s =>
        simp only [List.cons_append, List.cons.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨a, s, u, .refl _, bad, rfl⟩
    · have e' : (a :: l) ++ [a] = ((s ++ [u]) ++ (w :: t)) ++ [c] := by simpa using e
      obtain ⟨h1, -⟩ := List.append_inj' e' rfl
      refine ⟨w, t ++ s, u, ?_, bad, ?_⟩
      · rw [h1]
        have := List.isRotated_append (l := s ++ [u]) (l' := w :: t)
        simpa using this
      · rw [h1, circle_append (s ++ [u])]; simp

variable [Fintype V] [DecidableEq V]

/-- Step 1. The vertices are `v 0, …, v (n-1)`, and `v 0`, `v (n-1)` are not neighbours. -/
lemma reconnect (n : ℕ) (v : ℕ → V) (all : ∀ w, ∃ i < n, v i = w)
    (bad : ¬ G.Adj (v (n - 1)) (v 0)) (deg : n ≤ G.degree (v 0) + G.degree (v (n - 1)))
    (hn : 0 < n) :
    ∃ j, 1 ≤ j ∧ j + 2 < n ∧ G.Adj (v 0) (v (j + 1)) ∧ G.Adj (v j) (v (n - 1)) := by
  let S := (range (n - 1)).filter fun j => G.Adj (v 0) (v (j + 1))
  let T := (range (n - 1)).filter fun j => G.Adj (v j) (v (n - 1))
  have hS : G.degree (v 0) ≤ #S := by
    refine le_trans (card_le_card (t := S.image fun j => v (j + 1)) ?_) card_image_le
    intro w hw
    obtain ⟨i, hi, rfl⟩ := all w
    rw [mem_neighborFinset] at hw
    have : i ≠ 0 := by rintro rfl; exact hw.ne rfl
    exact mem_image.mpr ⟨i - 1, by
      simp only [S, mem_filter, mem_range]
      exact ⟨by omega, by rwa [show i - 1 + 1 = i by omega]⟩, by
      simp only [show i - 1 + 1 = i by omega]⟩
  have hT : G.degree (v (n - 1)) ≤ #T := by
    refine le_trans (card_le_card (t := T.image v) ?_) card_image_le
    intro w hw
    obtain ⟨i, hi, rfl⟩ := all w
    rw [mem_neighborFinset] at hw
    have : i ≠ n - 1 := by rintro rfl; exact hw.ne rfl
    exact mem_image.mpr ⟨i, by
      simp only [T, mem_filter, mem_range]; exact ⟨by omega, hw.symm⟩, rfl⟩
  have both : (S ∩ T).Nonempty := by
    have h1 := card_union_add_card_inter S T
    have h2 : #(S ∪ T) ≤ n - 1 := by
      simpa using card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
        S ∪ T ⊆ range (n - 1))
    exact card_pos.mp (by omega)
  obtain ⟨j, hj⟩ := both
  simp only [S, T, mem_inter, mem_filter, mem_range] at hj
  obtain ⟨⟨h1, h2⟩, -, h3⟩ := hj
  refine ⟨j, ?_, ?_, h2, h3⟩
  · by_contra h
    obtain rfl : j = 0 := by omega
    exact bad h3.symm
  · by_contra h
    exact bad (by rw [show n - 1 = j + 1 by omega]; exact h2.symm)

omit [Fintype V] [DecidableEq V] in
/-- Step 2. The turned circle has lost the two old places and has two new ones, which are not
bad. -/
lemma turned (x p q y : V) (A B : List V) (bad : ¬ G.Adj y x) (h1 : G.Adj x q)
    (h2 : G.Adj p y) :
    circle G (x :: ((q :: B ++ [y]) ++ (A ++ [p]).reverse)) + miss G p q + 1 =
      circle G (x :: ((A ++ [p]) ++ (q :: B ++ [y]))) := by
  have e1 := row_split (G := G) (x :: A) p (q :: B ++ [y] ++ [x])
  have e2 := row_split (G := G) (q :: B) y [x]
  have e3 := row_split (G := G) (x :: q :: B) y (p :: A.reverse ++ [x])
  have e4 := row_reverse (G := G) (x :: A ++ [p])
  have b : miss G y x = 1 := by simp [miss, bad]
  have c : miss G x q = 0 := by simp [miss, h1]
  have d : miss G y p = 0 := by simp [miss, h2.symm]
  simp only [circle, List.cons_append, List.append_assoc, List.nil_append, List.reverse_append,
    List.reverse_cons, List.reverse_nil, row] at e1 e2 e3 e4 ⊢
  omega

/-- Steps 1 and 2: as long as there is a bad place, a turn makes their number smaller. -/
lemma improve (d : ∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V ≤ G.degree x + G.degree y)
    (hn : 3 ≤ Fintype.card V) (L : List V) (nd : L.Nodup) (all : ∀ v, v ∈ L)
    (h : circle G L ≠ 0) :
    ∃ M, Turn L M ∧ circle G M < circle G L ∧ M.Nodup ∧ ∀ v, v ∈ M := by
  obtain ⟨x, m, y, rot, bad, same⟩ := number L (by
    rw [← List.toFinset_card_of_nodup nd, show L.toFinset = univ by ext v; simp [all], card_univ]
    omega) h
  set N := x :: m ++ [y] with hN
  have ndN : N.Nodup := rot.perm.nodup_iff.mp nd
  have allN : ∀ v, v ∈ N := fun v => rot.perm.mem_iff.mp (all v)
  have len : N.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup ndN, ← Finset.card_univ]
    congr 1; ext v; simp [allN]
  let v : ℕ → V := fun i => N.getD i x
  have v0 : v 0 = x := by simp [v, hN]
  have vl : v (Fintype.card V - 1) = y := by
    rw [← len]; simp [v, hN]
  have ne : x ≠ y := by rintro rfl; simp [hN] at ndN
  obtain ⟨j, j1, j2, a1, a2⟩ := reconnect (Fintype.card V) v
    (fun w => by
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem (allN w)
      exact ⟨i, len ▸ hi, by simp [v, hi, e]⟩)
    (by rwa [v0, vl]) (by rw [v0, vl]; exact d x y ne fun e => bad e.symm) (by omega)
  rw [v0] at a1
  rw [vl] at a2
  -- the circle is `x, A, p, q, B, y`
  obtain ⟨A, B, e⟩ : ∃ A B, N = x :: ((A ++ [v j]) ++ (v (j + 1) :: B ++ [y])) := by
    have hj : j < N.length := by omega
    have hj' : j + 1 < N.length := by omega
    have e : N = N.take j ++ v j :: v (j + 1) :: N.drop (j + 2) := by
      have : v j = N[j] := by simp [v, hj]
      rw [this]
      have : v (j + 1) = N[j + 1] := by simp [v, hj']
      rw [this, ← List.drop_eq_getElem_cons hj', ← List.drop_eq_getElem_cons hj,
        List.take_append_drop]
    have e1 : N.take j = x :: (N.take j).tail := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp [hN]
    have e2 : N.drop (j + 2) = (N.drop (j + 2)).dropLast ++ [y] := by
      have ne : N.drop (j + 2) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      conv_lhs => rw [← List.dropLast_append_getLast ne]
      rw [List.getLast_drop]; simp [hN]
    refine ⟨(N.take j).tail, (N.drop (j + 2)).dropLast, ?_⟩
    conv_lhs => rw [e, e1, e2]
    simp
  have key := turned x (v j) (v (j + 1)) y A B bad a1 a2
  rw [← e, same] at key
  have perm : (x :: ((v (j + 1) :: B ++ [y]) ++ (A ++ [v j]).reverse)).Perm N := by
    rw [e]
    exact ((List.perm_append_comm).trans ((List.reverse_perm _).append_right _)).cons x
  exact ⟨_, ⟨x, A ++ [v j], v (j + 1) :: B ++ [y], e ▸ rot, rfl⟩, by omega,
    perm.nodup_iff.mpr ndN, fun w => perm.mem_iff.mpr (allN w)⟩

/-- Step 3, the repetition. -/
lemma repair (d : ∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V ≤ G.degree x + G.degree y)
    (hn : 3 ≤ Fintype.card V) (b : ℕ) (L : List V) (hb : circle G L ≤ b)
    (nd : L.Nodup) (all : ∀ v, v ∈ L) :
    ∃ k ≤ b, ∃ M, Turns G k L M ∧ circle G M = 0 ∧ M.Nodup ∧ ∀ v, v ∈ M := by
  induction b generalizing L with
  | zero => exact ⟨0, le_rfl, L, .none L, by omega, nd, all⟩
  | succ b ih =>
    by_cases h : circle G L = 0
    · exact ⟨0, by omega, L, .none L, h, nd, all⟩
    obtain ⟨M, t, lt, nd', all'⟩ := improve d hn L nd all h
    obtain ⟨k, hk, N, ts, fin⟩ := ih M (by omega) nd' all'
    exact ⟨k + 1, by omega, N, .next t lt ts, fin⟩

omit [Fintype V] [DecidableEq V] in
lemma row_zero (l : List V) (h : row G l = 0) : l.IsChain G.Adj := by
  induction l with
  | nil => simp
  | cons a l ih => cases l with
    | nil => simp
    | cons b l =>
      simp only [row, Nat.add_eq_zero_iff] at h
      refine List.isChain_cons_cons.mpr ⟨?_, ih h.2⟩
      by_contra e
      simp [miss, e] at h

/-- A circle without a bad place is a cycle through all vertices. -/
lemma round (hn : 3 ≤ Fintype.card V) (L : List V) (nd : L.Nodup) (all : ∀ v, v ∈ L)
    (h : circle G L = 0) : G.IsHamiltonian := by
  cases L with
  | nil => obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
           simpa using all v
  | cons a l =>
    have ch := row_zero _ h
    have ch' : (a :: l).IsChain G.Adj := ch.left_of_append
    let p := Walk.ofSupport (a :: l) (by simp) ch'
    have hp : p.IsHamiltonian := by
      intro v
      rw [Walk.support_ofSupport]
      exact List.count_eq_one_of_mem nd (all v)
    have last := (List.isChain_append.mp ch).2.2
    refine hp.isHamiltonian_of_adj ?_ (by have := hp.length_add_one_eq; omega)
    refine (last _ (List.getLast?_eq_getLast_of_ne_nil (by simp)) a (by simp)).symm

end Circles

/-- comb.graphs.ore.proof-by-reversing. Both parts of the theorem, and the method: from any
arrangement in a circle at most `n` turns, each with fewer bad places, lead to a circle without a
bad place. -/
theorem reversing {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) :
    ((∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V ≤ G.degree x + G.degree y) →
      G.IsHamiltonian ∧ ∀ L : List V, L.Nodup → (∀ v, v ∈ L) →
        ∃ k ≤ Fintype.card V, ∃ M, Turns G k L M ∧ circle G M = 0 ∧ M.Nodup ∧ ∀ v, v ∈ M) ∧
    ((∀ x, Fintype.card V ≤ 2 * G.degree x) → G.IsHamiltonian) := by
  have a (d : ∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V ≤ G.degree x + G.degree y) :
      G.IsHamiltonian ∧ ∀ L : List V, L.Nodup → (∀ v, v ∈ L) →
        ∃ k ≤ Fintype.card V, ∃ M, Turns G k L M ∧ circle G M = 0 ∧ M.Nodup ∧ ∀ v, v ∈ M := by
    have m (L : List V) (nd : L.Nodup) (all : ∀ v, v ∈ L) := repair d hn (Fintype.card V) L
      ((circle_le L).trans (nd.length_le_card)) nd all
    refine ⟨?_, m⟩
    obtain ⟨k, -, M, -, h, nd, all⟩ := m univ.toList (nodup_toList _) (by simp)
    exact round hn M nd all h
  refine ⟨a, fun d => (a fun x y _ _ => ?_).1⟩
  have := d x
  have := d y
  omega

/-! ### One guest who knows only one other -/

/-- `k+1` vertices joined to each other, and one more, `none`, joined to the vertex `0` only. -/
def lonely (k : ℕ) : SimpleGraph (Option (Fin (k + 1))) where
  Adj
    | some i, some j => i ≠ j
    | none, some j => j = 0
    | some i, none => i = 0
    | none, none => False
  symm := ⟨by rintro (_ | i) (_ | j) h <;> simp_all [eq_comm]⟩
  loopless := ⟨by rintro (_ | i) h <;> simp_all⟩

instance (k : ℕ) : DecidableRel (lonely k).Adj := by
  rintro (_ | i) (_ | j) <;> unfold lonely <;> dsimp only <;> infer_instance

lemma lonely_edges (k : ℕ) : 2 * #(lonely k).edgeFinset = (k + 1) * k + 2 := by
  rw [← sum_degrees_eq_twice_card_edges]
  have h (v) : (lonely k).degree v = ∑ w, if (lonely k).Adj v w then 1 else 0 := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
  simp only [h, Fintype.sum_option]
  have s (i : Fin (k + 1)) : ∑ j, (if (lonely k).Adj (some i) (some j) then 1 else 0) = k := by
    have : ∀ j, (lonely k).Adj (some i) (some j) ↔ ¬ i = j := fun j => Iff.rfl
    simp only [this, ← card_filter, filter_not, filter_eq, mem_univ, ite_true]
    simp [← compl_eq_univ_sdiff, card_compl]
  have t : ∀ j, (lonely k).Adj none (some j) ↔ j = 0 := fun j => Iff.rfl
  have u : ∀ j, (lonely k).Adj (some j) none ↔ j = 0 := fun j => Iff.rfl
  have w : ¬ (lonely k).Adj none none := fun h => h
  simp only [s, t, u, w, sum_add_distrib]
  simp
  ring

/-- In a cycle through all vertices every vertex has two different neighbours. -/
lemma two_neighbours {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h : G.IsHamiltonian) (hn : 2 ≤ Fintype.card V) (v : V) :
    ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨p, hp⟩ := h.exists_isHamiltonianCycle v
  exact ⟨p.snd, p.penultimate, hp.isCycle.snd_ne_penultimate, p.adj_snd hp.not_nil,
    (p.adj_penultimate hp.not_nil).symm⟩

lemma lonely_not (k : ℕ) : ¬ (lonely k).IsHamiltonian := by
  intro h
  obtain ⟨a, b, ne, ha, hb⟩ := two_neighbours h (by simp) none
  rcases a with _ | a
  · exact ha
  rcases b with _ | b
  · exact hb
  exact ne (congrArg some ((show a = 0 from ha).trans (show b = 0 from hb).symm))

/-- The claim with the share `c` in place of nine tenths. -/
def ManyLines (c : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ Fintype.card V → c * (Fintype.card V).choose 2 ≤ #G.edgeFinset → G.IsHamiltonian

lemma pairs (k : ℕ) : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
  have := Nat.triangle_succ (k + 1)
  have h := Nat.choose_two_right (k + 2)
  have e : 2 ∣ (k + 2) * (k + 1) := by
    rw [mul_comm]; exact (Nat.even_mul_succ_self (k + 1)).two_dvd
  rw [h]; exact Nat.mul_div_cancel' e

/-- comb.degrees.false-many-lines.witness. The twenty guests, the same graph with any number
`n = k+2 ≥ 3` of vertices, and the claim for every share below one. -/
theorem manyLines :
    (Fintype.card (Option (Fin (18 + 1))) = 20 ∧ #(lonely 18).edgeFinset = 172 ∧
      Nat.choose 20 2 = 190 ∧ (9 / 10 : ℚ) * 190 = 171 ∧ ¬ (lonely 18).IsHamiltonian) ∧
    ¬ ManyLines (9 / 10) ∧
    (∀ k, 1 ≤ k → Fintype.card (Option (Fin (k + 1))) = k + 2 ∧
      #(lonely k).edgeFinset = (k + 2 - 1) * (k + 2 - 2) / 2 + 1 ∧
      #(lonely k).edgeFinset + (k + 2 - 2) = (k + 2).choose 2 ∧
      ((k + 2).choose 2 - #(lonely k).edgeFinset : ℝ) / (k + 2).choose 2 =
        2 * k / ((k + 2) * (k + 1)) ∧
      ¬ (lonely k).IsHamiltonian) ∧
    Filter.Tendsto (fun k : ℕ => (2 * k / ((k + 2) * (k + 1)) : ℝ)) Filter.atTop (nhds 0) ∧
    ∀ c < 1, ¬ ManyLines c := by
  have miss (k : ℕ) : #(lonely k).edgeFinset + k = (k + 2).choose 2 := by
    have h1 := lonely_edges k
    have h2 := pairs k
    nlinarith
  have share (k : ℕ) : ((k + 2).choose 2 - #(lonely k).edgeFinset : ℝ) / (k + 2).choose 2 =
      2 * k / ((k + 2) * (k + 1)) := by
    have h1 : (#(lonely k).edgeFinset : ℝ) + k = (k + 2).choose 2 := by exact_mod_cast miss k
    have h2 : (2 : ℝ) * (k + 2).choose 2 = (k + 2) * (k + 1) := by exact_mod_cast pairs k
    have h3 : ((k + 2).choose 2 : ℝ) = (k + 2) * (k + 1) / 2 := by linarith
    rw [← h1, add_sub_cancel_left, h1, h3]
    field_simp
  have lim : Filter.Tendsto (fun k : ℕ => (2 * k / ((k + 2) * (k + 1)) : ℝ))
      Filter.atTop (nhds 0) := by
    have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at t
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) t
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    nlinarith
  have every (c : ℝ) (hc : c < 1) : ¬ ManyLines c := by
    intro claim
    obtain ⟨k, h1, h2⟩ := ((lim.eventually (gt_mem_nhds (sub_pos.mpr hc))).and
      (Filter.eventually_ge_atTop 1)).exists
    refine lonely_not k (claim _ (lonely k) (by simp; omega) ?_)
    have pos : (0 : ℝ) < (k + 2).choose 2 := by exact_mod_cast Nat.choose_pos (by omega)
    rw [← share, div_lt_iff₀ pos] at h1
    have : Fintype.card (Option (Fin (k + 1))) = k + 2 := by simp
    rw [this]
    linarith
  have e18 : #(lonely 18).edgeFinset = 172 := by have := lonely_edges 18; omega
  refine ⟨⟨by simp, e18, by decide, by norm_num, lonely_not 18⟩, ?_, ?_, lim, every⟩
  · intro claim
    refine lonely_not 18 (claim _ (lonely 18) (by simp) ?_)
    rw [e18, show (Fintype.card (Option (Fin (18 + 1)))).choose 2 = 190 by simp; decide]
    norm_num
  · intro k _
    refine ⟨by simp, ?_, by simpa using miss k, share k, lonely_not k⟩
    have := lonely_edges k
    simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    omega

/-! ### Two families -/

section Cut
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] in
lemma pieces_walk {β : Type*} [DecidableEq β] (S : Finset V) (f : V → β)
    (hf : ∀ u v, u ∉ S → v ∉ S → G.Adj u v → f u = f v) {a b : V} (p : G.Walk a b) :
    #((p.support.toFinset \ S).image f) ≤
      p.support.countP (· ∈ S) + if a ∈ S then 0 else 1 := by
  induction p with
  | @nil a => by_cases h : a ∈ S <;> simp [h]
              · simp [Finset.sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr h)]
              · exact card_image_le.trans (card_le_card sdiff_subset)
  | @cons a v b e p ih =>
    rw [Walk.support_cons, List.toFinset_cons, List.countP_cons]
    by_cases h : a ∈ S
    · rw [insert_sdiff_of_mem _ h]
      simp only [h, decide_true, ite_true]
      split at ih <;> omega
    · rw [insert_sdiff_of_notMem _ h, image_insert]
      by_cases hv : v ∈ S
      · have := card_insert_le (f a) ((p.support.toFinset \ S).image f)
        simp only [h, hv, ite_true, ite_false, decide_false] at ih ⊢
        simp; omega
      · rw [insert_eq_of_mem (mem_image.mpr ⟨v, by simp [hv], (hf a v h hv e).symm⟩)]
        simpa [h, hv] using ih

/-- A cycle through all vertices falls into at most `|S|` pieces when the vertices of `S` are
removed: a function that is constant along each remaining edge has at most `|S|` values. -/
lemma pieces {β : Type*} [DecidableEq β] (h : G.IsHamiltonian) (hn : 2 ≤ Fintype.card V)
    (S : Finset V) (hS : S.Nonempty) (f : V → β)
    (hf : ∀ u v, u ∉ S → v ∉ S → G.Adj u v → f u = f v) : #((univ \ S).image f) ≤ #S := by
  obtain ⟨s, hs⟩ := hS
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨p, hp⟩ := h.exists_isHamiltonianCycle s
  have q := hp.isHamiltonian_dropLast
  have b := pieces_walk S f hf p.dropLast
  rw [q.toFinset_support, ite_eq_left hs, add_zero, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (q.isPath.support_nodup.filter _), List.toFinset_filter,
    q.toFinset_support] at b
  simpa using b

end Cut

section Families
variable {V : Type*} [DecidableEq V]

/-- Any two vertices in the same one of the sets `A`, `B` are joined. -/
def families (A B : Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (x ∈ A ∧ y ∈ A ∨ x ∈ B ∧ y ∈ B)
  symm := ⟨fun x y h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

instance (A B : Finset V) : DecidableRel (families A B).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (x ∈ A ∧ y ∈ A ∨ x ∈ B ∧ y ∈ B)))

variable [Fintype V]

lemma families_degree (A B : Finset V) (x : V) (hA : x ∈ A) (hB : x ∉ B) :
    (families A B).degree x = #A - 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_erase_of_mem hA]
  congr 1; ext y
  rw [mem_neighborFinset, mem_erase]
  change (x ≠ y ∧ (x ∈ A ∧ y ∈ A ∨ x ∈ B ∧ y ∈ B)) ↔ _
  simp [hA, hB, eq_comm]

lemma families_degree' (A B : Finset V) (x : V) (hB : x ∈ B) (hA : x ∉ A) :
    (families A B).degree x = #B - 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_erase_of_mem hB]
  congr 1; ext y
  rw [mem_neighborFinset, mem_erase]
  change (x ≠ y ∧ (x ∈ A ∧ y ∈ A ∨ x ∈ B ∧ y ∈ B)) ↔ _
  simp [hA, hB, eq_comm]

omit [Fintype V] [DecidableEq V] in
lemma stays {G : SimpleGraph V} (P : V → Prop) (hP : ∀ x y, G.Adj x y → P x → P y) {x y : V}
    (r : G.Reachable x y) (h : P x) : P y := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact h
  | cons e p ih => exact ih (hP _ _ e h)

/-- The first graph: `2m` vertices, all degrees `m-1`, not connected. -/
lemma disjoint_families (m : ℕ) (hm : 2 ≤ m) (A B : Finset V) (hA : #A = m) (hB : #B = m)
    (all : A ∪ B = univ) (no : A ∩ B = ∅) :
    Fintype.card V = 2 * m ∧ (∀ x, (families A B).degree x = m - 1) ∧
      ¬ (families A B).Connected ∧ ¬ (families A B).IsHamiltonian := by
  have mem (x) : x ∈ A ∨ x ∈ B := by rw [← mem_union, all]; exact mem_univ x
  have not (x) (h : x ∈ A) (h' : x ∈ B) : False := by
    have := mem_inter.mpr ⟨h, h'⟩; simp [no] at this
  have nc : ¬ (families A B).Connected := by
    intro c
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < #A by omega)
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < #B by omega)
    refine not b (stays (· ∈ A) ?_ (c.preconnected a b) ha) hb
    rintro x y ⟨-, h | h⟩ hx
    · exact h.2
    · exact (not x hx h.1).elim
  refine ⟨?_, fun x => ?_, nc, fun h => nc h.connected⟩
  · have := card_union_add_card_inter A B
    rw [all, no, card_univ, card_empty] at this; omega
  · rcases mem x with h | h
    · rw [families_degree A B x h fun h' => not x h h', hA]
    · rw [families_degree' A B x h fun h' => not x h' h, hB]

/-- The second graph: `2m-1` vertices, one common element. -/
lemma common_friend (m : ℕ) (hm : 2 ≤ m) (A B : Finset V) (z : V) (hA : #A = m) (hB : #B = m)
    (all : A ∪ B = univ) (one : A ∩ B = {z}) :
    Fintype.card V = 2 * m - 1 ∧
      (∃ x y, x ≠ y ∧ ¬ (families A B).Adj x y) ∧
      (∀ x y, x ≠ y → ¬ (families A B).Adj x y → x ≠ z ∧ y ≠ z ∧
        (x ∈ A ∧ y ∈ B ∨ x ∈ B ∧ y ∈ A) ∧
        (families A B).degree x = m - 1 ∧ (families A B).degree y = m - 1 ∧
        (families A B).degree x + (families A B).degree y = Fintype.card V - 1) ∧
      ¬ ((families A B).induce {x | x ≠ z}).Connected ∧ ¬ (families A B).IsHamiltonian := by
  have mem (x) : x ∈ A ∨ x ∈ B := by rw [← mem_union, all]; exact mem_univ x
  have not (x) : x ∈ A ∧ x ∈ B ↔ x = z := by rw [← mem_inter, one, mem_singleton]
  have hz := (not z).mpr rfl
  have hV : Fintype.card V = 2 * m - 1 := by
    have := card_union_add_card_inter A B
    rw [all, one, card_univ, card_singleton] at this; omega
  have dA (x) (h : x ∈ A) (h' : x ∉ B) : (families A B).degree x = m - 1 := by
    rw [families_degree A B x h h', hA]
  have dB (x) (h : x ∈ B) (h' : x ∉ A) : (families A B).degree x = m - 1 := by
    rw [families_degree' A B x h h', hB]
  obtain ⟨a, ha, az⟩ := exists_mem_ne (show 1 < #A by omega) z
  obtain ⟨b, hb, bz⟩ := exists_mem_ne (show 1 < #B by omega) z
  have aB : a ∉ B := fun h => az ((not a).mp ⟨ha, h⟩)
  have bA : b ∉ A := fun h => bz ((not b).mp ⟨h, hb⟩)
  have ab : a ≠ b := by rintro rfl; exact aB hb
  -- without `z` no edge leads from one family to the other
  have keep (x y) (hx : x ≠ z) (h : (families A B).Adj x y) (h' : x ∈ A) : y ∈ A := by
    rcases h.2 with h | h
    · exact h.2
    · exact (hx ((not x).mp ⟨h', h.1⟩)).elim
  refine ⟨hV, ⟨a, b, ab, fun h => bA (keep a b az h ha)⟩, ?_, ?_, ?_⟩
  · intro x y ne na
    have xz : x ≠ z := by
      rintro rfl
      exact na ⟨ne, (mem y).imp (fun h => ⟨hz.1, h⟩) fun h => ⟨hz.2, h⟩⟩
    have yz : y ≠ z := by
      rintro rfl
      exact na ⟨ne, (mem x).imp (fun h => ⟨h, hz.1⟩) fun h => ⟨h, hz.2⟩⟩
    rcases mem x with h | h
    · have y1 : y ∉ A := fun h' => na ⟨ne, .inl ⟨h, h'⟩⟩
      have y2 := (mem y).resolve_left y1
      have x2 : x ∉ B := fun h' => na ⟨ne, .inr ⟨h', y2⟩⟩
      have e1 := dA x h x2
      have e2 := dB y y2 y1
      exact ⟨xz, yz, .inl ⟨h, y2⟩, e1, e2, by omega⟩
    · have y1 : y ∉ B := fun h' => na ⟨ne, .inr ⟨h, h'⟩⟩
      have y2 := (mem y).resolve_right y1
      have x2 : x ∉ A := fun h' => na ⟨ne, .inl ⟨h', y2⟩⟩
      have e1 := dB x h x2
      have e2 := dA y y2 y1
      exact ⟨xz, yz, .inr ⟨h, y2⟩, e1, e2, by omega⟩
  · intro c
    exact bA (stays (fun x : {x | x ≠ z} => x.1 ∈ A) (fun x y e h => keep x y x.2 e h)
      (c.preconnected ⟨a, az⟩ ⟨b, bz⟩) ha)
  · intro h
    have := pieces h (by omega) {z} ⟨z, by simp⟩ (fun x => decide (x ∈ A)) (by
      intro u v hu hv e
      simp only [mem_singleton] at hu hv
      exact decide_eq_decide.mpr ⟨keep u v hu e, keep v u hv e.symm⟩)
    rw [card_singleton] at this
    have := card_le_one.mp this _ (mem_image_of_mem _ (show a ∈ univ \ {z} by simp [az]))
      _ (mem_image_of_mem _ (show b ∈ univ \ {z} by simp [bz]))
    simp [ha, bA] at this

end Families

/-- The first `m` of `n` numbers, and the numbers from `k` on. -/
def low (n m : ℕ) : Finset (Fin n) := univ.filter fun x => x.1 < m
def high (n k : ℕ) : Finset (Fin n) := univ.filter fun x => k ≤ x.1

lemma card_low (n m : ℕ) (h : m ≤ n) : #(low n m) = m := by
  rw [low, Fin.card_filter_val_lt]; omega

lemma card_high (n k : ℕ) : #(high n k) = n - k := by
  have h : high n k = (low n k)ᶜ := by ext x; simp [high, low]
  rw [h, card_compl, low, Fin.card_filter_val_lt, Fintype.card_fin]; omega

lemma apart (m : ℕ) : #(low (2 * m) m) = m ∧ #(high (2 * m) m) = m ∧
    low (2 * m) m ∪ high (2 * m) m = univ ∧ low (2 * m) m ∩ high (2 * m) m = ∅ := by
  refine ⟨card_low _ _ (by omega), by rw [card_high]; omega, ?_, ?_⟩
  · ext x; simp [low, high]; omega
  · ext x; simp [low, high]

/-- comb.degrees.eg-two-families. Both graphs, for any two sets as described; such sets exist for
every `m ≥ 2`; the case of twenty guests; and Ore's theorem fails with `n-1` in place of `n`. -/
theorem twoFamilies :
    (∀ m, 2 ≤ m → ∀ (V : Type) [Fintype V] [DecidableEq V] (A B : Finset V), #A = m → #B = m →
      A ∪ B = univ → A ∩ B = ∅ →
      Fintype.card V = 2 * m ∧ (∀ x, (families A B).degree x = m - 1) ∧
        ((m - 1 : ℕ) : ℚ) = (Fintype.card V : ℚ) / 2 - 1 ∧
        ¬ (families A B).Connected ∧ ¬ (families A B).IsHamiltonian) ∧
    (∀ m, ∃ A B : Finset (Fin (2 * m)), #A = m ∧ #B = m ∧ A ∪ B = univ ∧ A ∩ B = ∅) ∧
    (∃ A B : Finset (Fin 20), #A = 10 ∧ #B = 10 ∧ A ∪ B = univ ∧ A ∩ B = ∅ ∧
      ∀ x, (families A B).degree x = 9) ∧
    (∀ m, 2 ≤ m → ∀ (V : Type) [Fintype V] [DecidableEq V] (A B : Finset V) (z : V), #A = m →
      #B = m → A ∪ B = univ → A ∩ B = {z} →
      Fintype.card V = 2 * m - 1 ∧
      (∃ x y, x ≠ y ∧ ¬ (families A B).Adj x y) ∧
      (∀ x y, x ≠ y → ¬ (families A B).Adj x y → x ≠ z ∧ y ≠ z ∧
        (x ∈ A ∧ y ∈ B ∨ x ∈ B ∧ y ∈ A) ∧
        (families A B).degree x = m - 1 ∧ (families A B).degree y = m - 1 ∧
        (families A B).degree x + (families A B).degree y = Fintype.card V - 1) ∧
      ¬ ((families A B).induce {x | x ≠ z}).Connected ∧ ¬ (families A B).IsHamiltonian) ∧
    (∀ m, 2 ≤ m → ∃ (A B : Finset (Fin (2 * m - 1))) (z : Fin (2 * m - 1)), #A = m ∧ #B = m ∧
      A ∪ B = univ ∧ A ∩ B = {z}) ∧
    ∀ m, 2 ≤ m → ¬ ∀ (G : SimpleGraph (Fin (2 * m - 1))) [DecidableRel G.Adj],
      (∀ x y, x ≠ y → ¬ G.Adj x y → (2 * m - 1) - 1 ≤ G.degree x + G.degree y) →
      G.IsHamiltonian := by
  have ex (m : ℕ) (hm : 2 ≤ m) : ∃ (A B : Finset (Fin (2 * m - 1))) (z : Fin (2 * m - 1)),
      #A = m ∧ #B = m ∧ A ∪ B = univ ∧ A ∩ B = {z} := by
    refine ⟨low _ m, high _ (m - 1), ⟨m - 1, by omega⟩, card_low _ _ (by omega),
      by rw [card_high]; omega, ?_, ?_⟩ <;> ext x <;> simp [low, high, Fin.ext_iff] <;> omega
  refine ⟨?_, fun m => ⟨_, _, apart m⟩, ?_, ?_, ex, ?_⟩
  · intro m hm V _ _ A B hA hB all no
    obtain ⟨h1, h2, h3⟩ := disjoint_families m hm A B hA hB all no
    refine ⟨h1, h2, ?_, h3⟩
    rw [h1, Nat.cast_sub (by omega)]; push_cast; ring
  · obtain ⟨h1, h2, h3, h4⟩ := apart 10
    exact ⟨low 20 10, high 20 10, h1, h2, h3, h4,
      (disjoint_families 10 (by omega) _ _ h1 h2 h3 h4).2.1⟩
  · intro m hm V _ _ A B z hA hB all one
    exact common_friend m hm A B z hA hB all one
  · intro m hm claim
    obtain ⟨A, B, z, hA, hB, all, one⟩ := ex m hm
    obtain ⟨h1, -, h2, -, h3⟩ := common_friend m hm A B z hA hB all one
    refine h3 (claim _ fun x y ne na => ?_)
    have := (h2 x y ne na).2.2.2.2.2
    rw [Fintype.card_fin] at this
    exact this.ge

/-! ### In a row -/

section Row
variable {V : Type*}

/-- The graph with one more vertex `none`, which is joined to all others. -/
def invite (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | none, none => False
    | _, _ => True
  symm := ⟨by rintro (_ | x) (_ | y) h <;> simp_all [G.adj_comm]⟩
  loopless := ⟨by rintro (_ | x) h <;> simp_all⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (invite G).Adj := by
  rintro (_ | i) (_ | j) <;> unfold invite <;> dsimp only <;> infer_instance

/-- A walk that does not meet the new vertex is a walk in the old graph. -/
lemma leave {G : SimpleGraph V} {u v : Option V} (p : (invite G).Walk u v)
    (h : none ∉ p.support) :
    ∃ (a b : V) (q : G.Walk a b), u = some a ∧ v = some b ∧ q.support.map some = p.support := by
  induction p with
  | @nil u => cases u with
    | none => simp at h
    | some a => exact ⟨a, a, .nil, rfl, rfl, rfl⟩
  | @cons u w v e p ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at h
    obtain ⟨a, b, q, rfl, rfl, hq⟩ := ih h.2
    cases u with
    | none => simp at h
    | some u => exact ⟨u, b, .cons (show G.Adj u a from e) q, rfl, rfl, by simp [hq]⟩

lemma invite_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (invite G).degree (some x) = G.degree x + 1 := by
  have h {W : Type _} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) :
      H.degree v = ∑ w, if H.Adj v w then 1 else 0 := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
  rw [h, h, Fintype.sum_option, add_comm]
  rfl

variable [Fintype V] [DecidableEq V]

/-- Step 1. -/
lemma path (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (d : ∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V - 1 ≤ G.degree x + G.degree y) :
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  obtain h1 | h2 : Fintype.card V = 1 ∨ 2 ≤ Fintype.card V := by omega
  · obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp h1
    have : Subsingleton V := ⟨fun x y => (ha x).trans (ha y).symm⟩
    exact ⟨a, a, .nil, .of_subsingleton⟩
  have ham : (invite G).IsHamiltonian := by
    refine (reversing (invite G) (by rw [Fintype.card_option]; omega)).1 ?_ |>.1
    rintro (_ | x) (_ | y) ne na
    · exact (ne rfl).elim
    · exact (na trivial).elim
    · exact (na trivial).elim
    · rw [invite_degree, invite_degree, Fintype.card_option]
      have := d x y (fun h => ne (congrArg some h)) na
      omega
  -- the cycle begins at the new vertex; remove it
  have : Nontrivial (Option V) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_option]; omega)
  obtain ⟨c, hc⟩ := ham.exists_isHamiltonianCycle none
  obtain ⟨t, r, hr⟩ : ∃ t, ∃ r : (invite G).Walk none t, r.IsHamiltonian :=
    ⟨_, _, hc.isHamiltonian_dropLast⟩
  cases r with
  | nil =>
    have := hr.length_add_one_eq
    rw [Fintype.card_option] at this; simp at this; omega
  | cons e r =>
    have simple := (Walk.cons_isPath_iff _ _).mp hr.isPath
    obtain ⟨a, b, q, rfl, -, hq⟩ := leave r simple.2
    refine ⟨a, b, q, (Walk.IsPath.mk' ?_).isHamiltonian_of_mem fun x => ?_⟩
    · exact List.Nodup.of_map some (hq ▸ simple.1.support_nodup)
    · have := hr.mem_support (some x)
      rw [Walk.support_cons, List.mem_cons, ← hq] at this
      simpa using this

end Row

/-- x.comb.degrees.in-a-row.solution. The path under the bound `n-1`; for every even `n ≥ 4` a graph
in which any two degrees have the sum `n-2` and which has no path through all vertices; so `n-2`
is not enough. -/
theorem inARow :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      1 ≤ Fintype.card V →
      (∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V - 1 ≤ G.degree x + G.degree y) →
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian) ∧
    (∀ m, 2 ≤ m → ∃ A B : Finset (Fin (2 * m)),
      #A = m ∧ #B = m ∧ A ∪ B = univ ∧ A ∩ B = ∅ ∧
      (∀ x y, (families A B).degree x + (families A B).degree y = 2 * m - 2) ∧
      ¬ (families A B).Connected ∧
      ¬ ∃ (a b : Fin (2 * m)) (p : (families A B).Walk a b), p.IsHamiltonian) ∧
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      1 ≤ Fintype.card V →
      (∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V - 2 ≤ G.degree x + G.degree y) →
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  have two (m : ℕ) (hm : 2 ≤ m) : ∃ A B : Finset (Fin (2 * m)),
      #A = m ∧ #B = m ∧ A ∪ B = univ ∧ A ∩ B = ∅ ∧
      (∀ x y, (families A B).degree x + (families A B).degree y = 2 * m - 2) ∧
      ¬ (families A B).Connected ∧
      ¬ ∃ (a b : Fin (2 * m)) (p : (families A B).Walk a b), p.IsHamiltonian := by
    obtain ⟨h1, h2, h3, h4⟩ := apart m
    obtain ⟨-, deg, nc, -⟩ := disjoint_families m hm _ _ h1 h2 h3 h4
    exact ⟨_, _, h1, h2, h3, h4, fun x y => by rw [deg, deg]; omega, nc,
      fun ⟨_, _, _, hp⟩ => nc hp.connected⟩
  refine ⟨fun V _ _ G _ => path G, two, fun claim => ?_⟩
  obtain ⟨A, B, -, -, -, -, deg, -, no⟩ := two 2 le_rfl
  exact no (claim _ (families A B) (by simp) fun x y _ _ => by rw [deg]; simp)

end Arche.Lessons.Next.N7Degrees.Rounds
