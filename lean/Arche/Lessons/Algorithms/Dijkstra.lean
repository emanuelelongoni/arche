import Mathlib.Data.Fintype.List
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Tactic

namespace Arche.Lessons.Algorithms.Dijkstra

open Finset

/-! ### Directed graphs with lengths, walks and distances -/

/-- A directed graph with a real length for every arc (`len x y` has a meaning only when
`(x, y)` is an arc). -/
structure Net (V : Type) where
  arc : V → V → Prop
  irrefl : ∀ x, ¬ arc x x
  len : V → V → ℝ

variable {V : Type} (N : Net V)

/-- `IsWalk x L y`: the vertices `x` and then those of `L` form a walk from `x` to `y`. -/
def IsWalk : V → List V → V → Prop
  | x, [], y => x = y
  | x, z :: L, y => N.arc x z ∧ IsWalk z L y

/-- The length of the walk that starts at `x` and goes on through `L`. -/
def wlen : V → List V → ℝ
  | _, [] => 0
  | x, z :: L => N.len x z + wlen z L

/-- `L` is a walk from `x` to `y` of smallest length. -/
def Shortest (x : V) (L : List V) (y : V) : Prop :=
  IsWalk N x L y ∧ ∀ L', IsWalk N x L' y → wlen N x L ≤ wlen N x L'

open scoped Classical in
/-- The distance: the smallest length of a walk, and `∞` if there is none. That a smallest
length exists is proved in `exists_shortest`. -/
noncomputable def dist (x y : V) : WithTop ℝ :=
  if h : ∃ L, Shortest N x L y then (wlen N x h.choose : ℝ) else ⊤

variable {N}

lemma walk_append {x y z : V} {L M : List V} (h : IsWalk N x L y) (h' : IsWalk N y M z) :
    IsWalk N x (L ++ M) z ∧ wlen N x (L ++ M) = wlen N x L + wlen N y M := by
  induction L generalizing x with
  | nil => obtain rfl : x = y := h; exact ⟨h', by simp [wlen]⟩
  | cons w L ih =>
    obtain ⟨p, q⟩ := ih h.2
    exact ⟨⟨h.1, p⟩, by simp only [List.cons_append, wlen, q]; ring⟩

/-- A walk through `w` contains a walk from `w` to the same end. -/
lemma walk_cut {x y w : V} {A B : List V} (h : IsWalk N x (A ++ w :: B) y) :
    IsWalk N w B y := by
  induction A generalizing x with
  | nil => exact h.2
  | cons a A ih => exact ih h.2

lemma wlen_nonneg (hN : ∀ x y, N.arc x y → 0 ≤ N.len x y) {x y : V} {L : List V}
    (h : IsWalk N x L y) : 0 ≤ wlen N x L := by
  induction L generalizing x with
  | nil => exact le_rfl
  | cons z L ih => exact add_nonneg (hN _ _ h.1) (ih h.2)

lemma wlen_cut (hN : ∀ x y, N.arc x y → 0 ≤ N.len x y) {x y w : V} {A B : List V}
    (h : IsWalk N x (A ++ w :: B) y) : wlen N w B ≤ wlen N x (A ++ w :: B) := by
  induction A generalizing x with
  | nil => simp only [List.nil_append, wlen]; linarith [hN _ _ h.1]
  | cons a A ih =>
    simp only [List.cons_append, wlen]
    linarith [hN _ _ h.1, ih h.2]

/-- Leaving out the part between two visits: some walk without repeated vertices is not
longer. -/
lemma without_repeats (hN : ∀ x y, N.arc x y → 0 ≤ N.len x y) {y : V} (L : List V) :
    ∀ x, IsWalk N x L y → ∃ M, (x :: M).Nodup ∧ IsWalk N x M y ∧ wlen N x M ≤ wlen N x L := by
  induction L with
  | nil => exact fun x h => ⟨[], by simp, h, le_rfl⟩
  | cons z L ih =>
    intro x h
    obtain ⟨M, hn, hw, hl⟩ := ih z h.2
    by_cases hx : x ∈ z :: M
    · obtain ⟨A, B, hAB⟩ := List.append_of_mem hx
      have hz : IsWalk N x (A ++ x :: B) y := hAB ▸ ⟨h.1, hw⟩
      have hzn : (A ++ x :: B).Nodup := hAB ▸ hn
      refine ⟨B, (List.nodup_append.1 hzn).2.1, walk_cut hz, (wlen_cut hN hz).trans ?_⟩
      rw [← hAB]
      simp only [wlen]; linarith
    · exact ⟨z :: M, List.nodup_cons.2 ⟨hx, hn⟩, ⟨h.1, hw⟩, by simp only [wlen]; linarith⟩

/-- A smallest length exists, since there are finitely many walks without repeated
vertices. -/
lemma exists_shortest [Fintype V] [DecidableEq V] (hN : ∀ x y, N.arc x y → 0 ≤ N.len x y)
    {x y : V} (h : ∃ L, IsWalk N x L y) : ∃ L, Shortest N x L y := by
  have fin : {M : List V | M.Nodup ∧ IsWalk N x M y}.Finite :=
    (Set.toFinite (Set.range (Subtype.val : {l : List V // l.Nodup} → List V))).subset
      fun M hM => ⟨⟨M, hM.1⟩, rfl⟩
  obtain ⟨L, hL⟩ := h
  obtain ⟨M, hn, hw, -⟩ := without_repeats hN L x hL
  obtain ⟨B, hB, hmin⟩ := Set.exists_min_image _ (wlen N x) fin
    ⟨M, (List.nodup_cons.1 hn).2, hw⟩
  refine ⟨B, hB.2, fun L' hL' => ?_⟩
  obtain ⟨M', hn', hw', hl'⟩ := without_repeats hN L' x hL'
  exact (hmin M' ⟨(List.nodup_cons.1 hn').2, hw'⟩).trans hl'

lemma dist_eq {x y : V} {L : List V} (h : Shortest N x L y) : dist N x y = wlen N x L := by
  have ex : ∃ L, Shortest N x L y := ⟨L, h⟩
  rw [dist, dite_eq_left ex]
  exact_mod_cast le_antisymm (ex.choose_spec.2 L h.1) (h.2 _ ex.choose_spec.1)

lemma dist_top {x y : V} (h : ¬ ∃ L, IsWalk N x L y) : dist N x y = ⊤ := by
  rw [dist, dite_eq_right]
  exact fun ⟨L, hL⟩ => h ⟨L, hL.1⟩

/-! ### The algorithm -/

/-- The set `S` of settled vertices and the values `D`. -/
@[ext] structure State (V : Type) where
  S : Finset V
  D : V → WithTop ℝ

section Program
open scoped Classical

/-- Find a vertex with the smallest value, beginning with `u` and looking through a list.
The second entry counts the comparisons of two values. -/
noncomputable def scan (D : V → WithTop ℝ) : V → List V → V × ℕ
  | u, [] => (u, 0)
  | u, v :: L =>
    let r := scan D (if D v < D u then v else u) L
    (r.1, r.2 + 1)

/-- Rule (ii) for the arcs from `u` to the vertices `v ≠ u` of a list: form `D u + ℓ(u,v)`
(one addition), compare it with `D v` (one comparison), and keep the smaller one. The
result is the new values, the number of additions and the number of comparisons. -/
noncomputable def relax (N : Net V) (u : V) :
    List V → (V → WithTop ℝ) → (V → WithTop ℝ) × ℕ × ℕ
  | [], D => (D, 0, 0)
  | v :: L, D =>
    if v ≠ u ∧ N.arc u v then
      let w := D u + (N.len u v : WithTop ℝ)
      let r := relax N u L (if w < D v then Function.update D v w else D)
      (r.1, r.2.1 + 1, r.2.2 + 1)
    else relax N u L D

/-- One round, for a list `l` of the vertices outside `S`: the new state, or `none` if the
algorithm stops, with the numbers of additions and of comparisons in this round. -/
noncomputable def round (N : Net V) (l : List V) (t : State V) : Option (State V) × ℕ × ℕ :=
  match l with
  | [] => (none, 0, 0)
  | v :: L =>
    let m := scan t.D v L
    if t.D m.1 = ⊤ then (none, 0, m.2)
    else
      let r := relax N m.1 (v :: L) t.D
      (some ⟨insert m.1 t.S, r.1⟩, r.2.1, m.2 + r.2.2)

/-- The state in the beginning. -/
noncomputable def start (s : V) : State V := ⟨∅, fun v => if v = s then 0 else ⊤⟩

end Program

/-- `l` lists the vertices outside `S`, in any order. The order decides between equal
values, see `every_choice`. -/
def Lists (l : List V) (S : Finset V) : Prop := l.Nodup ∧ ∀ v, v ∈ l ↔ v ∉ S

/-- `Run N s t r a c`: the algorithm can be in the state `t` after `r` rounds with `a`
additions and `c` comparisons. In every round the order of the list is free. -/
inductive Run (N : Net V) (s : V) : State V → ℕ → ℕ → ℕ → Prop
  | start : Run N s (start s) 0 0 0
  | next {t t' r a c a' c' l} : Run N s t r a c → Lists l t.S →
      round N l t = (some t', a', c') → Run N s t' (r + 1) (a + a') (c + c')

/-- The algorithm can stop in the state `t` after `r` full rounds, with `a` additions and
`c` comparisons, where the search that finds no finite value is counted too. -/
def Ends (N : Net V) (s : V) (t : State V) (r a c : ℕ) : Prop :=
  ∃ a₀ c₀ l a' c', Run N s t r a₀ c₀ ∧ Lists l t.S ∧ round N l t = (none, a', c') ∧
    a = a₀ + a' ∧ c = c₀ + c'

/-! ### What the program does in one round -/

lemma scan_spec (D : V → WithTop ℝ) (L : List V) (u : V) :
    (scan D u L).2 = L.length ∧ (scan D u L).1 ∈ u :: L ∧
      ∀ v ∈ u :: L, D (scan D u L).1 ≤ D v := by
  induction L generalizing u with
  | nil => simp [scan]
  | cons w L ih =>
    simp only [scan]
    obtain ⟨h1, h2, h3⟩ := ih (if D w < D u then w else u)
    refine ⟨by simp [h1], ?_, ?_⟩
    · rcases List.mem_cons.1 h2 with h | h
      · rw [h]; split_ifs <;> simp
      · simp [h]
    · have h0 := h3 _ List.mem_cons_self
      have hb : D (if D w < D u then w else u) ≤ D w ∧
          D (if D w < D u then w else u) ≤ D u := by
        split_ifs with h
        · exact ⟨le_rfl, h.le⟩
        · exact ⟨not_lt.1 h, le_rfl⟩
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact h0.trans hb.2
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact h0.trans hb.1
        · exact h3 v (List.mem_cons_of_mem _ hv)

lemma scan_first (D : V → WithTop ℝ) (L : List V) (u : V) (h : ∀ v ∈ L, D u ≤ D v) :
    (scan D u L).1 = u := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    simp only [scan]
    rw [ite_eq_right (not_lt.2 (h w List.mem_cons_self))]
    exact ih fun v hv => h v (List.mem_cons_of_mem _ hv)

open scoped Classical in
lemma relax_spec (N : Net V) (u : V) (L : List V) (hL : L.Nodup) (D : V → WithTop ℝ) :
    (∀ v, (relax N u L D).1 v =
      if v ∈ L ∧ v ≠ u ∧ N.arc u v then min (D v) (D u + (N.len u v : WithTop ℝ)) else D v) ∧
    (relax N u L D).2.1 = (L.filter fun v => v ≠ u ∧ N.arc u v).length ∧
    (relax N u L D).2.2 = (L.filter fun v => v ≠ u ∧ N.arc u v).length := by
  induction L generalizing D with
  | nil => simp [relax]
  | cons w L ih =>
    obtain ⟨hw, hL⟩ := List.nodup_cons.1 hL
    by_cases h : w ≠ u ∧ N.arc u w
    · rw [relax, ite_eq_left h, List.filter_cons_of_pos (by simpa using h)]
      set D' := if D u + (N.len u w : WithTop ℝ) < D w then
        Function.update D w (D u + (N.len u w : WithTop ℝ)) else D with hD'
      have e1 : D' w = min (D w) (D u + (N.len u w : WithTop ℝ)) := by
        rw [hD']
        split_ifs with hlt
        · rw [Function.update_self, min_eq_right hlt.le]
        · rw [min_eq_left (not_lt.1 hlt)]
      have e2 : ∀ v, v ≠ w → D' v = D v := by
        intro v hv
        rw [hD']
        split_ifs
        · exact Function.update_of_ne hv _ _
        · rfl
      obtain ⟨h1, h2, h3⟩ := ih hL D'
      refine ⟨fun v => ?_, congrArg Nat.succ h2, congrArg Nat.succ h3⟩
      change (relax N u L D').1 v = _
      rw [h1 v, e2 u (Ne.symm h.1)]
      by_cases hv : v = w
      · subst hv
        rw [ite_eq_right (fun hh => hw hh.1), e1, ite_eq_left ⟨List.mem_cons_self, h⟩]
      · rw [e2 v hv]
        simp [hv]
    · rw [relax, ite_eq_right h, List.filter_cons_of_neg (by simpa using h)]
      obtain ⟨h1, h2, h3⟩ := ih hL D
      refine ⟨fun v => ?_, h2, h3⟩
      rw [h1 v]
      by_cases hv : v = w
      · subst hv
        rw [ite_eq_right (fun hh => hw hh.1), ite_eq_right (fun hh => h hh.2)]
      · simp [hv]

variable [Fintype V] [DecidableEq V]

lemma lists_length {l : List V} {S : Finset V} (h : Lists l S) :
    l.length + S.card = Fintype.card V := by
  have : l.toFinset = Sᶜ := by ext v; simp [h.2 v]
  rw [← List.toFinset_card_of_nodup h.1, this, card_compl]
  have := card_le_univ S
  omega

open scoped Classical in
/-- A round that does not stop follows the rules (i) and (ii): `u` is a vertex outside `S`
with the smallest value, this value is finite, `u` is put into `S`, and the values of the
vertices `v ∉ S` with an arc `(u, v)` are improved. The counts are exact: one addition and
one comparison for each such arc, and one comparison less than there are vertices outside
`S` for the search. -/
lemma round_some {l : List V} {t t' : State V} {a c : ℕ} (hl : Lists l t.S)
    (h : round N l t = (some t', a, c)) :
    ∃ u, u ∉ t.S ∧ (∀ v ∉ t.S, t.D u ≤ t.D v) ∧ t.D u ≠ ⊤ ∧ t'.S = insert u t.S ∧
      (∀ v, t'.D v = if v ∉ t.S ∧ v ≠ u ∧ N.arc u v then
        min (t.D v) (t.D u + (N.len u v : WithTop ℝ)) else t.D v) ∧
      a = (univ.filter fun v => v ∉ t.S ∧ v ≠ u ∧ N.arc u v).card ∧
      c = l.length - 1 + a ∧ a ≤ l.length - 1 := by
  cases l with
  | nil => simp [round] at h
  | cons v L =>
    obtain ⟨s1, s2, s3⟩ := scan_spec t.D L v
    simp only [round] at h
    generalize scan t.D v L = m at *
    split_ifs at h with htop
    · simp at h
    · obtain ⟨r1, r2, r3⟩ := relax_spec N m.1 (v :: L) hl.1 t.D
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, ha, hc⟩ := h
      have hm : m.1 ∉ t.S := (hl.2 _).1 s2
      have ea : a = (univ.filter fun w => w ∉ t.S ∧ w ≠ m.1 ∧ N.arc m.1 w).card := by
        rw [← ha, r2, ← List.toFinset_card_of_nodup (hl.1.filter _)]
        congr 1
        ext w
        have := hl.2 w
        simp only [List.mem_toFinset, List.mem_filter, this, mem_filter, mem_univ, true_and,
          decide_eq_true_eq]
      refine ⟨m.1, hm, fun w hw => s3 w ((hl.2 w).2 hw), htop, ?_, fun w => ?_, ea, ?_, ?_⟩
      · ext w; simp
      · change (relax N m.1 (v :: L) t.D).1 w = _
        rw [r1 w]; simp only [hl.2 w]
      · simp only [List.length_cons, Nat.add_sub_cancel]; omega
      · -- the arcs from `u` lead to the other vertices of the list
        have hsub : (univ.filter fun w => w ∉ t.S ∧ w ≠ m.1 ∧ N.arc m.1 w) ⊆
            (v :: L).toFinset.erase m.1 := by
          intro w hw
          obtain ⟨h1, h2, -⟩ := (mem_filter.1 hw).2
          exact mem_erase.2 ⟨h2, List.mem_toFinset.2 ((hl.2 w).2 h1)⟩
        have := card_le_card hsub
        rwa [card_erase_of_mem (List.mem_toFinset.2 s2), List.toFinset_card_of_nodup hl.1,
          ← ea] at this

omit [Fintype V] [DecidableEq V] in
/-- The algorithm stops only if all vertices outside `S` have the value `∞`. -/
lemma round_none {l : List V} {t : State V} {a c : ℕ} (hl : Lists l t.S)
    (h : round N l t = (none, a, c)) :
    (∀ v ∉ t.S, t.D v = ⊤) ∧ a = 0 ∧ c = l.length - 1 := by
  cases l with
  | nil =>
    simp only [round, Prod.mk.injEq, true_and] at h
    exact ⟨fun v hv => absurd ((hl.2 v).2 hv) (by simp), h.1.symm, h.2.symm⟩
  | cons v L =>
    obtain ⟨s1, s2, s3⟩ := scan_spec t.D L v
    simp only [round] at h
    split_ifs at h with htop
    · simp only [Prod.mk.injEq, true_and] at h
      refine ⟨fun w hw => ?_, h.1.symm, by rw [← h.2, s1]; simp⟩
      have := s3 w ((hl.2 w).2 hw)
      rwa [htop, top_le_iff] at this
    · simp at h

/-- Every way to break ties occurs: each vertex `u` with the smallest value is chosen for
some order of the list. -/
lemma every_choice (N : Net V) {t : State V} {u : V} (hu : u ∉ t.S)
    (hmin : ∀ v ∉ t.S, t.D u ≤ t.D v) (hfin : t.D u ≠ ⊤) :
    ∃ l t' a c, Lists l t.S ∧ round N l t = (some t', a, c) ∧ t'.S = insert u t.S := by
  have hl : Lists (u :: ((t.S)ᶜ.erase u).toList) t.S := by
    refine ⟨List.nodup_cons.2 ⟨by simp, nodup_toList _⟩, fun v => ?_⟩
    by_cases h : v = u
    · simp [h, hu]
    · simp [h]
  have hs : (scan t.D u ((t.S)ᶜ.erase u).toList).1 = u :=
    scan_first _ _ _ fun v hv => hmin v (by simp at hv; exact hv.2)
  refine ⟨_, _, _, _, hl, by simp only [round, hs, ite_eq_right hfin]; rfl, ?_⟩
  ext w; simp

/-! ### The proof -/

/-- Step 1: every finite value is the length of a walk, and the arcs that leave `S` give
no improvement. Also the start is settled in the first round. -/
structure Inv (N : Net V) (s : V) (t : State V) : Prop where
  walk : ∀ v, t.D v ≠ ⊤ → ∃ L, IsWalk N s L v ∧ t.D v = (wlen N s L : ℝ)
  arcs : ∀ x ∈ t.S, ∀ y ∉ t.S, N.arc x y → t.D y ≤ t.D x + (N.len x y : WithTop ℝ)
  first : s ∈ t.S ∨ t = start s

omit [Fintype V] in
lemma inv_start (N : Net V) (s : V) : Inv N s (start s) where
  walk v hv := by
    by_cases h : v = s
    · subst h; exact ⟨[], rfl, by simp [start, wlen]⟩
    · simp [start, h] at hv
  arcs x hx := by simp [start] at hx
  first := Or.inr rfl

lemma inv_next {s : V} {l : List V} {t t' : State V} {a c : ℕ} (hI : Inv N s t)
    (hl : Lists l t.S) (h : round N l t = (some t', a, c)) : Inv N s t' := by
  classical
  obtain ⟨u, hu, hmin, hfin, hS, hD, -⟩ := round_some hl h
  have hDu : t'.D u = t.D u := by rw [hD, ite_eq_right (fun h => h.2.1 rfl)]
  have hDS : ∀ x ∈ t.S, t'.D x = t.D x := fun x hx => by
    rw [hD, ite_eq_right (fun h => h.1 hx)]
  have hle : ∀ y, t'.D y ≤ t.D y := fun y => by
    rw [hD]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  refine ⟨fun v hv => ?_, fun x hx y hy hxy => ?_, ?_⟩
  · by_cases hc : v ∉ t.S ∧ v ≠ u ∧ N.arc u v
    · have e := hD v
      rw [ite_eq_left hc] at e
      rcases min_choice (t.D v) (t.D u + (N.len u v : WithTop ℝ)) with h | h
      · rw [h] at e; rw [e] at hv ⊢; exact hI.walk v hv
      · -- take the walk to `u` and add the arc `(u, v)`
        obtain ⟨L, hL, hLe⟩ := hI.walk u hfin
        obtain ⟨p, q⟩ := walk_append hL (M := [v]) (z := v) ⟨hc.2.2, rfl⟩
        refine ⟨L ++ [v], p, ?_⟩
        rw [e, h, hLe, q]; simp [wlen]
    · have e := hD v
      rw [ite_eq_right hc] at e
      rw [e] at hv ⊢; exact hI.walk v hv
  · rw [hS, mem_insert] at hx hy
    push Not at hy
    rcases hx with rfl | hx
    · rw [hDu, hD y, ite_eq_left ⟨hy.2, hy.1, hxy⟩]; exact min_le_right _ _
    · rw [hDS x hx]; exact (hle y).trans (hI.arcs x hx y hy.2 hxy)
  · left
    rw [hS, mem_insert]
    rcases hI.first with h | rfl
    · exact Or.inr h
    · left
      by_contra hne
      exact hfin (by simp [start, Ne.symm hne])

omit [Fintype V] in
/-- The first arc by which a walk leaves `S` cuts the walk into three parts. -/
lemma first_arc {S : Finset V} (L : List V) {x y : V} (h : IsWalk N x L y) (hx : x ∈ S)
    (hy : y ∉ S) : ∃ A p q B, p ∈ S ∧ q ∉ S ∧ N.arc p q ∧ IsWalk N x A p ∧ IsWalk N q B y ∧
      wlen N x L = wlen N x A + (N.len p q + wlen N q B) := by
  induction L generalizing x with
  | nil => obtain rfl : x = y := h; exact absurd hx hy
  | cons z L ih =>
    by_cases hz : z ∈ S
    · obtain ⟨A, p, q, B, h1, h2, h3, h4, h5, h6⟩ := ih h.2 hz
      exact ⟨z :: A, p, q, B, h1, h2, h3, ⟨h.1, h4⟩, h5, by simp only [wlen, h6]; ring⟩
    · exact ⟨[], x, z, L, hx, hz, h.1, rfl, h.2, by simp [wlen]⟩

omit [Fintype V] in
/-- Step 2: when `u` is chosen, `D u` is the length of a shortest walk. -/
lemma chosen (hN : ∀ x y, N.arc x y → 0 ≤ N.len x y) {s : V} {t : State V} (hI : Inv N s t)
    (hd : ∀ x ∈ t.S, ∃ L, Shortest N s L x ∧ t.D x = (wlen N s L : ℝ)) {u : V}
    (hu : u ∉ t.S) (hmin : ∀ v ∉ t.S, t.D u ≤ t.D v) (hfin : t.D u ≠ ⊤) :
    ∃ L, Shortest N s L u ∧ t.D u = (wlen N s L : ℝ) := by
  obtain ⟨L, hL, hLe⟩ := hI.walk u hfin
  refine ⟨L, ⟨hL, fun W hW => ?_⟩, hLe⟩
  have key : t.D u ≤ ((wlen N s W : ℝ) : WithTop ℝ) := by
    rcases hI.first with hs | rfl
    · -- a later round: the walk `W` leaves `S` by an arc `(p, q)`
      obtain ⟨A, p, q, B, hp, hq, hpq, hA, hB, hlen⟩ := first_arc W hW hs hu
      obtain ⟨M, hM, hMe⟩ := hd p hp
      calc t.D u ≤ t.D q := hmin q hq
        _ ≤ t.D p + (N.len p q : WithTop ℝ) := hI.arcs p hp q hq hpq
        _ = ((wlen N s M + N.len p q : ℝ) : WithTop ℝ) := by rw [hMe]; rfl
        _ ≤ ((wlen N s W : ℝ) : WithTop ℝ) := by
          rw [WithTop.coe_le_coe, hlen]
          linarith [hM.2 A hA, wlen_nonneg hN hB]
    · -- the first round: the value `0` of `s` is the smallest one
      calc (start s).D u ≤ (start s).D s := hmin s (by simp [start])
        _ = ((0 : ℝ) : WithTop ℝ) := by simp [start]
        _ ≤ _ := WithTop.coe_le_coe.2 (wlen_nonneg hN hW)
  rw [hLe] at key
  exact_mod_cast key

/-- Steps 1 and 2 along a run. -/
lemma run_inv (hN : ∀ x y, N.arc x y → 0 ≤ N.len x y) {s : V} {t : State V} {r a c : ℕ}
    (h : Run N s t r a c) :
    Inv N s t ∧ ∀ x ∈ t.S, ∃ L, Shortest N s L x ∧ t.D x = (wlen N s L : ℝ) := by
  classical
  induction h with
  | start => exact ⟨inv_start N s, fun x hx => by simp [start] at hx⟩
  | next _ hl hr ih =>
    refine ⟨inv_next ih.1 hl hr, fun x hx => ?_⟩
    obtain ⟨u, hu, hmin, hfin, hS, hD, -⟩ := round_some hl hr
    rw [hS, mem_insert] at hx
    rcases hx with rfl | hx
    · rw [hD, ite_eq_right (fun h => h.2.1 rfl)]
      exact chosen hN ih.1 ih.2 hu hmin hfin
    · rw [hD, ite_eq_right (fun h => h.1 hx)]
      exact ih.2 x hx

/-- Step 3: when the algorithm stops, all values are distances. -/
lemma final (hN : ∀ x y, N.arc x y → 0 ≤ N.len x y) {s : V} {t : State V} {r a c : ℕ}
    (h : Ends N s t r a c) (v : V) : t.D v = dist N s v := by
  obtain ⟨a₀, c₀, l, a', c', hrun, hl, hr, -⟩ := h
  obtain ⟨hI, hd⟩ := run_inv hN hrun
  have htop := (round_none hl hr).1
  by_cases hv : v ∈ t.S
  · obtain ⟨L, hL, hLe⟩ := hd v hv
    rw [hLe, dist_eq hL]
  · rw [htop v hv, dist_top]
    rintro ⟨L, hL⟩
    have hs : s ∈ t.S := by
      rcases hI.first with h | rfl
      · exact h
      · have := htop s (by simp [start]); simp [start] at this
    obtain ⟨A, p, q, B, hp, hq, hpq, -⟩ := first_arc L hL hs hv
    obtain ⟨M, -, hMe⟩ := hd p hp
    have := hI.arcs p hp q hq hpq
    rw [htop q hq, hMe, top_le_iff] at this
    exact absurd this (WithTop.coe_ne_top (a := wlen N s M + N.len p q))

/-- Step 4 along a run: with `m` vertices outside `S`, what is left of the sum
`∑ (i - 1)` is `m(m-1)/2`. -/
lemma run_count {s : V} {t : State V} {r a c : ℕ} (h : Run N s t r a c) :
    r = t.S.card ∧ ∃ m, m + r = Fintype.card V ∧
      2 * a + m * (m - 1) ≤ Fintype.card V * (Fintype.card V - 1) ∧
      c + m * (m - 1) ≤ Fintype.card V * (Fintype.card V - 1) := by
  classical
  induction h with
  | start => exact ⟨by simp [start], Fintype.card V, by simp, by simp, by simp⟩
  | next _ hl hr ih =>
    obtain ⟨hr0, m, hm, h1, h2⟩ := ih
    obtain ⟨u, hu, -, -, hS, -, -, hc, ha⟩ := round_some hl hr
    have hlen := lists_length hl
    have hpos : 0 < _ := List.length_pos_of_mem ((hl.2 u).2 hu)
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hk : (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k := by
      cases k with
      | zero => rfl
      | succ k => simp only [Nat.add_sub_cancel]; ring
    rw [hk] at h1 h2
    refine ⟨by rw [hS, card_insert_of_notMem hu, hr0], k, by omega, by omega, by omega⟩

/-- Some run comes to an end, because every round settles a vertex. -/
lemma exists_end (N : Net V) (s : V) : ∃ t r a c, Ends N s t r a c := by
  have key : ∀ k t r a c, Run N s t r a c → Fintype.card V - r = k →
      ∃ t r a c, Ends N s t r a c := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t r a c h hk
      have hl : Lists (t.S)ᶜ.toList t.S := ⟨nodup_toList _, by simp⟩
      rcases hr : round N (t.S)ᶜ.toList t with ⟨_ | t', a', c'⟩
      · exact ⟨t, r, _, _, a, c, _, a', c', h, hl, hr, rfl, rfl⟩
      · have h' := h.next hl hr
        obtain ⟨-, m, hm, -⟩ := run_count h'
        exact ih _ (by omega) _ _ _ _ h' rfl
  exact key _ _ _ _ _ Run.start rfl

/-- comb.algorithms.dijkstra.proof. Let all lengths be at least `0`. First, the distance is
what it should be: a smallest length exists if there is a walk, and the distance is `∞` if
there is none. The algorithm makes at most `n` rounds, whatever choices are made, and it
comes to an end; every vertex with the smallest value can be the chosen one. (a) Whenever it
stops, `D v = d(s, v)` for all `v`. (b) It has then made at most `n(n-1)/2` additions and at
most `n(n-1)` comparisons. -/
theorem dijkstra (N : Net V) (hN : ∀ x y, N.arc x y → 0 ≤ N.len x y) (s : V) :
    ((∀ x y, (∃ L, IsWalk N x L y) →
        ∃ L, Shortest N x L y ∧ dist N x y = (wlen N x L : ℝ)) ∧
      (∀ x y, (¬ ∃ L, IsWalk N x L y) → dist N x y = ⊤)) ∧
    ((∀ t r a c, Run N s t r a c → r ≤ Fintype.card V) ∧ (∃ t r a c, Ends N s t r a c) ∧
      (∀ (t : State V) (u : V), u ∉ t.S → (∀ v ∉ t.S, t.D u ≤ t.D v) → t.D u ≠ ⊤ →
        ∃ l t' a c, Lists l t.S ∧ round N l t = (some t', a, c) ∧ t'.S = insert u t.S)) ∧
    (∀ t r a c, Ends N s t r a c →
      (∀ v, t.D v = dist N s v) ∧
      a ≤ Fintype.card V * (Fintype.card V - 1) / 2 ∧
      c ≤ Fintype.card V * (Fintype.card V - 1)) := by
  refine ⟨⟨fun x y h => ?_, fun x y h => dist_top h⟩,
    ⟨fun t r a c h => ?_, exists_end N s, fun t u => every_choice N⟩,
    fun t r a c h => ⟨final hN h, ?_⟩⟩
  · obtain ⟨L, hL⟩ := exists_shortest hN h
    exact ⟨L, hL, dist_eq hL⟩
  · obtain ⟨-, m, hm, -⟩ := run_count h; omega
  · obtain ⟨a₀, c₀, l, a', c', hrun, hl, hr, rfl, rfl⟩ := h
    obtain ⟨hr0, m, hm, h1, h2⟩ := run_count hrun
    obtain ⟨-, rfl, rfl⟩ := round_none hl hr
    have hlen := lists_length hl
    have : l.length - 1 ≤ m * (m - 1) := by
      rw [show l.length = m by omega]
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp
      · exact Nat.le_mul_of_pos_left _ h
    constructor <;> omega

end Arche.Lessons.Algorithms.Dijkstra
