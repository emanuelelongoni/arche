import Arche.Lessons.Termination.Kruskal
import Arche.Lessons.Ramsey.Konig

namespace Arche.Lessons.Termination.FiniteKruskal

open WellQuasiOrder Kruskal Relation

/-- A finite tree with a root and an order of the branches at every vertex, without labels. -/
abbrev Plain := Kruskal.Tree Unit

/-- The relation of Kruskal's theorem for a single label. -/
abbrev Under : Plain → Plain → Prop := Embeds fun _ _ => True

/-- One label has a well-quasi-order. -/
lemma label_wqo : IsWQO fun _ _ : Unit => True :=
  ⟨⟨fun _ => trivial, fun _ _ _ _ _ => trivial⟩, fun _ => ⟨0, 1, Nat.zero_lt_one, trivial⟩⟩

/-- There are only finitely many trees with at most `m` vertices. The root of such a tree has
fewer than `m` branches, and each of them has fewer than `m` vertices. -/
lemma finite_size_le (m : ℕ) : {T : Plain | T.size ≤ m}.Finite := by
  induction m with
  | zero => exact Set.finite_empty.subset fun T hT => (T.size_pos.not_ge hT).elim
  | succ m ih =>
    have := ih.to_subtype
    refine ((List.finite_length_le {T : Plain | T.size ≤ m} m).image
      fun l => Kruskal.Tree.node () (l.map Subtype.val)).subset ?_
    rintro ⟨⟨⟩, ts⟩ hT
    have hsum : (ts.map Kruskal.Tree.size).sum ≤ m := by
      have : (Kruskal.Tree.node () ts).size ≤ m + 1 := hT
      rw [Kruskal.Tree.size_node] at this
      omega
    have small : ∀ R ∈ ts, R ∈ {T : Plain | T.size ≤ m} := fun R hR =>
      (List.le_sum_of_mem (List.mem_map_of_mem (f := Kruskal.Tree.size) hR)).trans hsum
    have length : ts.length ≤ m := by
      refine le_trans ?_ hsum
      have := List.length_le_sum_of_one_le (ts.map Kruskal.Tree.size) (by
        intro i hi
        obtain ⟨R, -, rfl⟩ := List.mem_map.mp hi
        exact R.size_pos)
      simpa using this
    refine ⟨ts.attach.map fun R => ⟨R.val, small _ R.property⟩, by simpa using length, ?_⟩
    simp

/-- A finite bad sequence whose member at place `i + 1` has at most `k + (i + 1)` vertices. -/
def Admissible (k : ℕ) (l : List Plain) : Prop :=
  (∀ i (h : i < l.length), l[i].size ≤ k + (i + 1)) ∧
    ∀ i j (_ : i < j) (hj : j < l.length), ¬ Under l[i] l[j]

/-- The beginning of an admissible sequence is admissible. -/
lemma Admissible.init {k : ℕ} {l : List Plain} {T : Plain} (h : Admissible k (l ++ [T])) :
    Admissible k l := by
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
  · have := h.1 i (by simp; omega)
    rwa [List.getElem_append_left hi] at this
  · have := h.2 i j hij (by simp; omega)
    rwa [List.getElem_append_left hj, List.getElem_append_left (hij.trans hj)] at this

/-- The vertices of the tree of counterexamples. -/
abbrev Vertex (k : ℕ) := {l : List Plain // Admissible k l}

/-- The children of a sequence are the sequences with one more member. -/
def Child {k : ℕ} (v w : Vertex k) : Prop := ∃ T, w.val = v.val ++ [T]

def root (k : ℕ) : Vertex k :=
  ⟨[], fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩

/-- Every sequence is connected with the root. -/
lemma reach {k : ℕ} (v : Vertex k) : ReflTransGen Child (root k) v := by
  obtain ⟨l, hl⟩ := v
  induction l using List.reverseRecOn with
  | nil => exact .refl
  | append_singleton l T ih => exact (ih hl.init).tail ⟨T, rfl⟩

/-- Every sequence has only finitely many children. -/
lemma finite_children {k : ℕ} (v : Vertex k) : {w | Child v w}.Finite := by
  refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
  refine ((finite_size_le (k + (v.val.length + 1))).image fun T => v.val ++ [T]).subset ?_
  rintro _ ⟨w, ⟨T, hT⟩, rfl⟩
  refine ⟨T, ?_, hT.symm⟩
  have := w.property.1 v.val.length (by simp [hT])
  simpa [hT] using this

/-- Step 1. Without a bound the tree of counterexamples has infinitely many vertices. -/
lemma infinite_vertices {k : ℕ} (h : ∀ n, ∃ T : Fin n → Plain,
    (∀ i, (T i).size ≤ k + (i.val + 1)) ∧ ∀ i j, i < j → ¬ Under (T i) (T j)) :
    Infinite (Vertex k) := by
  have long (n : ℕ) : ∃ v : Vertex k, v.val.length = n := by
    obtain ⟨T, small, bad⟩ := h n
    refine ⟨⟨List.ofFn T, fun i hi => ?_, fun i j hij hj => ?_⟩, List.length_ofFn⟩
    · rw [List.getElem_ofFn]
      exact small _
    · rw [List.getElem_ofFn, List.getElem_ofFn]
      exact bad _ _ hij
  exact Infinite.of_surjective (fun v : Vertex k => v.val.length) long

/-- Step 2. An infinite path gives an infinite bad sequence. -/
lemma no_path {k : ℕ} (p : ℕ → Vertex k) (start : p 0 = root k)
    (step : ∀ i, Child (p i) (p (i + 1))) : False := by
  choose T hT using step
  have length (n : ℕ) : (p n).val.length = n := by
    induction n with
    | zero => rw [start]; rfl
    | succ n ih => rw [hT, List.length_append, ih]; rfl
  -- The vertices of the path are the beginnings of the sequence `T`.
  have beginning {i n : ℕ} (hi : i < n) : (p n).val[i]? = some (T i) := by
    induction n, hi using Nat.le_induction with
    | base => rw [hT, List.getElem?_append_right (length i).le, length]; simp
    | succ n hi ih => rw [hT, List.getElem?_append_left (by rw [length]; exact hi), ih]
  obtain ⟨i, j, hij, h⟩ := (kruskal Unit _ label_wqo).2.1 T
  refine (p (j + 1)).property.2 i j hij (by rw [length]; omega) ?_
  rwa [List.getElem_of_getElem? (beginning (Nat.lt_succ_of_lt hij)) |>.2,
    List.getElem_of_getElem? (beginning (Nat.lt_succ_self j)) |>.2]

/-- x.logic.termination.finite-kruskal.solution. The places are numbered from `0`, so the member
at place `i` is the tree with the number `i + 1` of the text. -/
theorem finiteKruskal (k : ℕ) (_ : 1 ≤ k) : ∃ n : ℕ, ∀ T : Fin n → Plain,
    (∀ i, (T i).size ≤ k + (i.val + 1)) → ∃ i j, i < j ∧ Under (T i) (T j) := by
  by_contra! h
  have := infinite_vertices h
  obtain ⟨p, start, step⟩ := Ramsey.Konig.path Child (root k) reach finite_children
  exact no_path p start step

end Arche.Lessons.Termination.FiniteKruskal
