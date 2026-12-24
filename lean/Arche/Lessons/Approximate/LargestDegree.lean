import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
Always taking a vertex of the largest degree does not give a vertex cover with at most twice as
many elements as a smallest one. The rule is a relation: a run is any list of choices that
obeys the rule, the latest choice first.
-/

namespace Arche.Lessons.Approximate.LargestDegree
open Finset

section Rule
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The neighbours of `v` that are left after the vertices in `l` have been deleted. -/
def rest (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V) (v : V) : Finset V :=
  {w | w ∉ l ∧ G.Adj v w}

lemma mem_rest {G : SimpleGraph V} [DecidableRel G.Adj] {l : List V} {v w : V} :
    w ∈ rest G l v ↔ w ∉ l ∧ G.Adj v w := by simp [rest]

/-- The degree of `v` after the vertices in `l` have been deleted. -/
def deg (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V) (v : V) : ℕ := #(rest G l v)

/-- An edge is left after the vertices in `l` have been deleted. -/
def EdgeLeft (G : SimpleGraph V) (l : List V) : Prop := ∃ x y, x ∉ l ∧ y ∉ l ∧ G.Adj x y

/-- As long as there are edges, a vertex with the largest degree is chosen and deleted. -/
inductive Run (G : SimpleGraph V) [DecidableRel G.Adj] : List V → Prop
  | nil : Run G []
  | cons {l : List V} {v : V} : Run G l → EdgeLeft G l → v ∉ l →
      (∀ w ∉ l, deg G l w ≤ deg G l v) → Run G (v :: l)

/-- The run is finished when no edge is left. -/
def Finished (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V) : Prop :=
  Run G l ∧ ¬ EdgeLeft G l

variable {G : SimpleGraph V} [DecidableRel G.Adj]

lemma Run.nodup {l : List V} (h : Run G l) : l.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons _ _ hv _ ih => exact List.nodup_cons.mpr ⟨hv, ih⟩

/-- The rule can be carried out until no edge is left. -/
lemma exists_finished (G : SimpleGraph V) [DecidableRel G.Adj] : ∃ l, Finished G l := by
  by_contra none
  have long : ∀ n, ∃ l, Run G l ∧ l.length = n := by
    intro n
    induction n with
    | zero => exact ⟨[], .nil, rfl⟩
    | succ n ih =>
      obtain ⟨l, hl, e⟩ := ih
      have he : EdgeLeft G l := by by_contra h; exact none ⟨l, hl, h⟩
      have ⟨x, _, hx, _⟩ := he
      obtain ⟨v, hv, best⟩ := exists_max_image {w | w ∉ l} (deg G l) ⟨x, by simpa using hx⟩
      exact ⟨v :: l, .cons hl he (by simpa using hv) <| fun w hw => best w (by simpa using hw),
        by simp [e]⟩
  obtain ⟨l, hl, e⟩ := long (Fintype.card V + 1)
  have := hl.nodup.length_le_card
  omega

end Rule

/-- The vertices: `A` has `r` elements, and `B_i` has `⌊r/i⌋`, where `i = 2, …, r`. -/
abbrev Vertex (r : ℕ) := Fin r ⊕ Σ i : Icc 2 r, Fin (r / i)

variable {r : ℕ}

/-- The graphs of the atom: each vertex of `B_i` is joined to `i` vertices of `A`, no two vertices
of `B_i` have a common neighbour, and there are no other edges. -/
structure Good (G : SimpleGraph (Vertex r)) [DecidableRel G.Adj] : Prop where
  left : ∀ a a', ¬ G.Adj (.inl a) (.inl a')
  right : ∀ b b', ¬ G.Adj (.inr b) (.inr b')
  many : ∀ i j, #{a | G.Adj (.inr ⟨i, j⟩) (.inl a)} = i
  apart : ∀ i j j' a, G.Adj (.inr ⟨i, j⟩) (.inl a) → G.Adj (.inr ⟨i, j'⟩) (.inl a) → j = j'

/-- Such a graph exists: join the `j`-th vertex of `B_i` to the `j`-th block of `i` vertices. -/
def graph (r : ℕ) : SimpleGraph (Vertex r) where
  Adj
    | .inl a, .inr b => (a : ℕ) / b.1 = b.2
    | .inr b, .inl a => (a : ℕ) / b.1 = b.2
    | _, _ => False
  symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> exact h⟩

instance : DecidableRel (graph r).Adj := by
  rintro (a | b) (a' | b') <;> unfold graph <;> dsimp only <;> infer_instance

lemma graph_good (r : ℕ) : Good (graph r) where
  left _ _ h := h
  right _ _ h := h
  many i j := by
    have i2 : 2 ≤ (i : ℕ) := (mem_Icc.mp i.2).1
    have top : ((j : ℕ) + 1) * i ≤ r :=
      (Nat.mul_le_mul_right _ j.2).trans (Nat.div_mul_le_self r i)
    calc #{a | (graph r).Adj (.inr ⟨i, j⟩) (.inl a)} = #(Ico ((j : ℕ) * i) ((j + 1) * i)) := by
          refine card_bij (fun a _ => (a : ℕ)) ?_ (fun a _ b _ h => Fin.ext h) ?_
          · intro a ha
            have ha : (a : ℕ) / i = j := by
              have h : (graph r).Adj (.inr ⟨i, j⟩) (.inl a) := by simpa using ha
              exact h
            rw [Nat.div_eq_iff (by omega)] at ha
            rw [mem_Ico, Nat.succ_mul]; omega
          · intro a ha
            rw [mem_Ico] at ha
            refine ⟨⟨a, ha.2.trans_le top⟩, ?_, rfl⟩
            have : a / i = j := by
              rw [Nat.div_eq_iff (by omega)]; rw [Nat.succ_mul] at ha; omega
            exact mem_filter_univ _ |>.mpr this
      _ = i := by rw [Nat.card_Ico, Nat.succ_mul]; omega
  apart i j j' a h h' := by
    have h : (a : ℕ) / i = j := h
    have h' : (a : ℕ) / i = j' := h'
    exact Fin.ext (h.symm.trans h')

variable {G : SimpleGraph (Vertex r)} [DecidableRel G.Adj]

/-- As long as no vertex of `A` has been deleted, a vertex of `B_i` has the degree `i`. -/
lemma deg_right (hG : Good G) {l : List (Vertex r)} (hl : ∀ a, .inl a ∉ l) (i j) :
    deg G l (.inr ⟨i, j⟩) = i := by
  rw [← hG.many i j, deg]
  symm
  refine card_bij (fun a _ => .inl a) ?_ (fun a _ b _ h => Sum.inl_injective h) ?_
  · intro a ha; exact mem_rest.mpr ⟨hl a, by simpa using ha⟩
  · rintro (a | b) hb
    · exact ⟨a, by simpa using (mem_rest.mp hb).2, rfl⟩
    · exact absurd (mem_rest.mp hb).2 (hG.right _ _)

/-- If only vertices of `B_2, …, B_i` are left, a vertex of `A` has the degree at most `i - 1`. -/
lemma deg_left (hG : Good G) {l : List (Vertex r)} {i : ℕ}
    (hl : ∀ (k : Icc 2 r) j, .inr ⟨k, j⟩ ∉ l → (k : ℕ) ≤ i) (a) :
    deg G l (.inl a) ≤ i - 1 := by
  have : #(Icc 2 i) = i - 1 := by simp
  rw [← this, deg]
  let f : Vertex r → ℕ := fun v => v.elim (fun _ => 0) fun b => b.1
  refine card_le_card_of_injOn f ?_ ?_
  · rintro (a' | ⟨k, j⟩) h
    · exact absurd (mem_rest.mp (mem_coe.mp h)).2 (hG.left _ _)
    · have h := mem_rest.mp (mem_coe.mp h)
      simpa [f] using ⟨(mem_Icc.mp k.2).1, hl k j h.1⟩
  · rintro (a' | ⟨k, j⟩) h (a'' | ⟨k', j'⟩) h' e
    · exact absurd (mem_rest.mp (mem_coe.mp h)).2 (hG.left _ _)
    · exact absurd (mem_rest.mp (mem_coe.mp h)).2 (hG.left _ _)
    · exact absurd (mem_rest.mp (mem_coe.mp h')).2 (hG.left _ _)
    · have h := mem_rest.mp (mem_coe.mp h)
      have h' := mem_rest.mp (mem_coe.mp h')
      obtain rfl : k = k' := Subtype.ext e
      rw [hG.apart k j j' a h.2.symm h'.2.symm]

/-- What the rule does: it never takes a vertex of `A`, and it takes a vertex of `B_i` only if all
of `B_k` with `k > i` has been taken. -/
lemma order (hG : Good G) {l : List (Vertex r)} (h : Run G l) :
    (∀ a, .inl a ∉ l) ∧ ∀ (i : Icc 2 r) j, .inr ⟨i, j⟩ ∈ l → ∀ (k : Icc 2 r) j', (i : ℕ) < k → .inr ⟨k, j'⟩ ∈ l := by
  induction h with
  | nil => simp
  | @cons l v _ he hv best ih =>
    obtain ⟨noA, down⟩ := ih
    -- an edge is left, so a vertex of some `B_i` is left; take the largest such `i`
    have left : ∃ b : Σ i : Icc 2 r, Fin (r / i), .inr b ∉ l := by
      obtain ⟨x | b, y | b', hx, hy, h⟩ := he
      · exact absurd h (hG.left _ _)
      · exact ⟨b', hy⟩
      · exact ⟨b, hx⟩
      · exact ⟨b, hx⟩
    obtain ⟨⟨i, j⟩, hb, top⟩ := exists_max_image
      ({b | .inr b ∉ l} : Finset (Σ i : Icc 2 r, Fin (r / i))) (fun b => (b.1 : ℕ))
      (by obtain ⟨b, hb⟩ := left; exact ⟨b, by simpa using hb⟩)
    have hb : .inr ⟨i, j⟩ ∉ l := by simpa using hb
    have top : ∀ (k : Icc 2 r) j', .inr ⟨k, j'⟩ ∉ l → (k : ℕ) ≤ i := fun k j' h =>
      top ⟨k, j'⟩ (by simpa using h)
    have i2 : 2 ≤ (i : ℕ) := (mem_Icc.mp i.2).1
    have large := best _ hb
    rw [deg_right hG noA] at large
    rcases v with a | ⟨k, j'⟩
    · have := deg_left hG top a; omega
    rw [deg_right hG noA] at large
    refine ⟨by simpa using noA, fun i' j₁ h k' j₂ hk => ?_⟩
    rw [List.mem_cons] at h ⊢
    right
    rcases h with h | h
    · obtain ⟨rfl, -⟩ := by simpa using h
      by_contra h'
      have := top k' j₂ h'; omega
    · exact down i' j₁ h k' j₂ hk

/-- At the end the rule has taken exactly the vertices of all `B_i`. -/
lemma takes (hG : Good G) {l : List (Vertex r)} (h : Finished G l) :
    (∀ v, v ∈ l ↔ ∃ b, v = .inr b) ∧ l.length = ∑ i ∈ Icc 2 r, r / i := by
  have noA := (order hG h.1).1
  have all : ∀ v, v ∈ l ↔ ∃ b, v = .inr b := by
    rintro (a | ⟨i, j⟩)
    · simpa using noA a
    · simp only [Sum.inr.injEq, exists_eq', iff_true]
      by_contra hb
      have i2 : 2 ≤ (i : ℕ) := (mem_Icc.mp i.2).1
      have : 0 < #{a | G.Adj (.inr ⟨i, j⟩) (.inl a)} := by rw [hG.many]; omega
      obtain ⟨a, ha⟩ := card_pos.mp this
      exact h.2 ⟨_, _, hb, noA a, by simpa using ha⟩
  refine ⟨all, ?_⟩
  rw [← List.toFinset_card_of_nodup h.1.nodup]
  have e : l.toFinset = (univ : Finset (Σ i : Icc 2 r, Fin (r / i))).map .inr := by
    ext v; simp [all, eq_comm]
  rw [e, card_map, card_univ, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_coe_sort (Icc 2 r) fun i => r / i

/-- `A` is a vertex cover with `r` elements. -/
lemma cover (hG : Good G) : G.IsVertexCover (Set.range .inl) := by
  rintro (a | b) (a' | b') h
  · exact .inl ⟨a, rfl⟩
  · exact .inl ⟨a, rfl⟩
  · exact .inr ⟨a', rfl⟩
  · exact absurd h (hG.right _ _)

/-- With `r` vertices the rule takes more than `r (ln r - 2)` vertices. -/
lemma growth (hr : 1 ≤ r) : r * (Real.log r - 2) < ((∑ i ∈ Icc 2 r, r / i : ℕ) : ℝ) := by
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : ∑ i ∈ Icc 2 r, ((r : ℝ) / i - 1) ≤ ((∑ i ∈ Icc 2 r, r / i : ℕ) : ℝ) := by
    push_cast
    refine sum_le_sum fun i hi => ?_
    have i0 : 0 < i := by have := (mem_Icc.mp hi).1; omega
    have : (r : ℝ) / i < (r / i : ℕ) + 1 := by
      rw [div_lt_iff₀ (by exact_mod_cast i0)]
      exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) i0
    linarith
  have h2 : Real.log r ≤ ∑ i ∈ Icc 1 r, 1 / (i : ℝ) := by
    have a := log_add_one_le_harmonic r
    have b : Real.log r ≤ Real.log (r + 1) := Real.log_le_log (by linarith) (by linarith)
    rw [harmonic_eq_sum_Icc] at a
    push_cast at a
    simpa using b.trans a
  have h3 : ∑ i ∈ Icc 1 r, 1 / (i : ℝ) = 1 + ∑ i ∈ Icc 2 r, 1 / (i : ℝ) := by
    rw [← add_sum_Ioc_eq_sum_Icc hr]; simp; rfl
  have h4 : ∑ i ∈ Icc 2 r, ((r : ℝ) / i - 1) = r * ∑ i ∈ Icc 2 r, 1 / (i : ℝ) - (r - 1) := by
    rw [sum_sub_distrib, mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · simp [Nat.cast_sub hr]
  have : (r : ℝ) * Real.log r ≤ r * (1 + ∑ i ∈ Icc 2 r, 1 / (i : ℝ)) := by
    rw [← h3]; gcongr
  linarith

/-- comb.approx.false-largest-degree.witness. In the first part `G` is any graph as in the atom with
`r = 16`; such a graph exists, `A` is a cover with `16` elements, and every finished run of
the rule takes `34` vertices, the vertices of all `B_i`. The second part is the refuted claim.
The third part is the count for every `r`, and the fourth says that no constant factor is
guaranteed. -/
theorem witness :
    ((∃ (G : SimpleGraph (Vertex 16)) (_ : DecidableRel G.Adj), Good G) ∧
      ∀ (G : SimpleGraph (Vertex 16)) [DecidableRel G.Adj], Good G →
        (∃ C : Finset (Vertex 16), G.IsVertexCover C ∧ #C = 16) ∧ (∃ l, Finished G l) ∧
        ∀ l, Finished G l → (∀ v, v ∈ l ↔ ∃ b, v = .inr b) ∧ l.length = 34 ∧
          2 * 16 < l.length) ∧
    (¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (l : List V) (C : Finset V), Finished G l → G.IsVertexCover C → l.length ≤ 2 * #C) ∧
    (∀ r, 1 ≤ r → ∀ (G : SimpleGraph (Vertex r)) [DecidableRel G.Adj], Good G →
      ∀ l, Finished G l → l.length = ∑ i ∈ Icc 2 r, r / i ∧
        r * (Real.log r - 2) < (l.length : ℝ)) ∧
    ∀ c : ℝ, ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj] (l : List V) (C : Finset V), Finished G l → G.IsVertexCover C →
        (l.length : ℝ) ≤ c * #C := by
  have cov (r : ℕ) (G : SimpleGraph (Vertex r)) [DecidableRel G.Adj] (hG : Good G) :
      ∃ C : Finset (Vertex r), G.IsVertexCover C ∧ #C = r :=
    ⟨univ.map .inl, by simpa using cover hG, by simp⟩
  have sum : ∑ i ∈ Icc 2 16, 16 / i = 34 := by decide
  refine ⟨⟨⟨graph 16, inferInstance, graph_good 16⟩, fun G _ hG => ⟨cov 16 G hG,
    exists_finished G, fun l hl => ?_⟩⟩, fun claim => ?_, fun r hr G _ hG l hl => ?_,
    fun c claim => ?_⟩
  · have t := takes hG hl
    exact ⟨t.1, t.2.trans sum, by rw [t.2, sum]; norm_num⟩
  · obtain ⟨l, hl⟩ := exists_finished (graph 16)
    obtain ⟨C, hC, e⟩ := cov 16 _ (graph_good 16)
    have := claim _ _ l C hl hC
    rw [(takes (graph_good 16) hl).2, sum, e] at this
    omega
  · have t := (takes hG hl).2
    exact ⟨t, by rw [t]; exact growth hr⟩
  · obtain ⟨r, hr⟩ := exists_nat_gt (Real.exp (c + 2))
    have r0 : (0 : ℝ) < r := (Real.exp_pos _).trans hr
    have r1 : 1 ≤ r := by exact_mod_cast r0
    obtain ⟨l, hl⟩ := exists_finished (graph r)
    obtain ⟨C, hC, e⟩ := cov r _ (graph_good r)
    have a := claim _ _ l C hl hC
    rw [(takes (graph_good r) hl).2, e] at a
    have b := growth r1
    have : c + 2 < Real.log r := (Real.lt_log_iff_exp_lt r0).mpr hr
    nlinarith

end Arche.Lessons.Approximate.LargestDegree
