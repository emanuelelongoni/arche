import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

/-!
The greedy vertex cover. A finite graph is a finite type `V` of vertices and the list `es`
of its edges, in the order in which the method looks at them; an edge is a pair of
different vertices. The method keeps a set `C`: if an edge has no end in `C`, both ends
are put into `C`. Each edge is looked at once, by the fold over the list.
-/

namespace Arche.Lessons.Complexity.VertexCover

variable {V : Type} [DecidableEq V]

/-- `D` is a vertex cover of the edges `es`. -/
def IsCover (es : List (V × V)) (D : Finset V) : Prop := ∀ e ∈ es, e.1 ∈ D ∨ e.2 ∈ D

/-- One look at an edge. -/
def step (C : Finset V) (e : V × V) : Finset V :=
  if e.1 ∉ C ∧ e.2 ∉ C then insert e.1 (insert e.2 C) else C

/-- The set at the end, starting from `C`. -/
def run (C : Finset V) (es : List (V × V)) : Finset V := es.foldl step C

/-- The edges that were chosen. -/
def chosen : Finset V → List (V × V) → List (V × V)
  | _, [] => []
  | C, e :: es => if e.1 ∉ C ∧ e.2 ∉ C then e :: chosen (step C e) es else chosen (step C e) es

/-- The ends of a list of edges. -/
def ends : List (V × V) → Finset V
  | [] => ∅
  | e :: K => insert e.1 (insert e.2 (ends K))

lemma sub_run (C : Finset V) (es : List (V × V)) : C ⊆ run C es := by
  induction es generalizing C with
  | nil => exact le_rfl
  | cons e es ih =>
    refine subset_trans ?_ (ih (step C e))
    unfold step; split_ifs
    · intro x hx; simp [hx]
    · exact le_rfl

/-- Step 1. At the end `C` is a vertex cover; nothing is ever removed. -/
lemma cover (C : Finset V) (es : List (V × V)) : IsCover es (run C es) := by
  induction es generalizing C with
  | nil => intro e he; simp at he
  | cons e es ih =>
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · have h : f.1 ∈ step C f ∨ f.2 ∈ step C f := by
        unfold step; split_ifs with h
        · simp
        · by_cases h1 : f.1 ∈ C
          · exact Or.inl h1
          · exact Or.inr (by tauto)
      rcases h with h | h
      · exact Or.inl (sub_run _ es h)
      · exact Or.inr (sub_run _ es h)
    · exact ih (step C e) f hf

/-- Step 2, the invariant: the set at the end is `C` with the ends of the chosen edges, these
ends are new and different (two for each chosen edge), and a cover contains an end of each
chosen edge, which are different vertices. -/
lemma invariant (es : List (V × V)) (hes : ∀ e ∈ es, e.1 ≠ e.2) (C : Finset V) :
    run C es = C ∪ ends (chosen C es) ∧ Disjoint C (ends (chosen C es)) ∧
    (ends (chosen C es)).card = 2 * (chosen C es).length ∧
    ∀ D : Finset V, (∀ e ∈ chosen C es, e.1 ∈ D ∨ e.2 ∈ D) →
      (chosen C es).length ≤ (ends (chosen C es) ∩ D).card := by
  induction es generalizing C with
  | nil => simp [run, chosen, ends]
  | cons e es ih =>
    have ih := ih (fun f hf => hes f (List.mem_cons_of_mem _ hf)) (step C e)
    have ne := hes e (List.mem_cons_self ..)
    by_cases h : e.1 ∉ C ∧ e.2 ∉ C
    · have hs : step C e = insert e.1 (insert e.2 C) := by simp [step, h]
      have hc : chosen C (e :: es) = e :: chosen (step C e) es := by simp [chosen, h]
      rw [hs] at ih
      obtain ⟨r, d, c, k⟩ := ih
      have hr : run C (e :: es) = run (insert e.1 (insert e.2 C)) es := by
        simp [run, List.foldl, step, h]
      have e1 : e.1 ∉ ends (chosen (insert e.1 (insert e.2 C)) es) :=
        Finset.disjoint_left.1 d (by simp)
      have e2 : e.2 ∉ ends (chosen (insert e.1 (insert e.2 C)) es) :=
        Finset.disjoint_left.1 d (by simp)
      rw [hc, hs, hr, r]
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext x; simp only [ends, Finset.mem_union, Finset.mem_insert]; tauto
      · simp only [ends, Finset.disjoint_insert_right]
        exact ⟨h.1, h.2, Finset.disjoint_of_subset_left (by intro x hx; simp [hx]) d⟩
      · simp only [ends, List.length_cons]
        rw [Finset.card_insert_of_notMem (by simp [ne, e1]), Finset.card_insert_of_notMem e2, c]
        ring
      · intro D hD
        have hk := k D (fun f hf => hD f (List.mem_cons_of_mem _ hf))
        obtain ⟨x, hx, hxD⟩ : ∃ x, (x = e.1 ∨ x = e.2) ∧ x ∈ D := by
          rcases hD e (List.mem_cons_self ..) with h1 | h1
          · exact ⟨_, Or.inl rfl, h1⟩
          · exact ⟨_, Or.inr rfl, h1⟩
        have hxn : x ∉ ends (chosen (insert e.1 (insert e.2 C)) es) ∩ D := by
          rcases hx with rfl | rfl <;> simp [e1, e2]
        have sub : insert x (ends (chosen (insert e.1 (insert e.2 C)) es) ∩ D) ⊆
            ends (e :: chosen (insert e.1 (insert e.2 C)) es) ∩ D := by
          intro y hy
          rcases Finset.mem_insert.1 hy with rfl | hy
          · rcases hx with rfl | rfl <;> simp [ends, hxD]
          · simp only [ends, Finset.mem_inter, Finset.mem_insert] at hy ⊢; tauto
        have := Finset.card_le_card sub
        rw [Finset.card_insert_of_notMem hxn] at this
        simp only [List.length_cons]; omega
    · have hs : step C e = C := by simp [step, h]
      have hc : chosen C (e :: es) = chosen (step C e) es := by simp [chosen, h]
      have hr : run C (e :: es) = run (step C e) es := rfl
      rw [hc, hr, hs]; rw [hs] at ih; exact ih

/-- The smallest size of a vertex cover (the whole vertex set is one). -/
noncomputable def tau [Fintype V] (es : List (V × V)) : ℕ :=
  sInf {k | ∃ D : Finset V, IsCover es D ∧ D.card = k}

omit [DecidableEq V] in
lemma tau_spec [Fintype V] (es : List (V × V)) :
    (∃ D : Finset V, IsCover es D ∧ D.card = tau es) ∧
    ∀ D : Finset V, IsCover es D → tau es ≤ D.card := by
  have ne : {k | ∃ D : Finset V, IsCover es D ∧ D.card = k}.Nonempty :=
    ⟨_, Finset.univ, fun e _ => Or.inl (Finset.mem_univ _), rfl⟩
  exact ⟨Nat.sInf_mem ne, fun D hD => Nat.sInf_le ⟨D, hD, rfl⟩⟩

lemma chosen_sub (es : List (V × V)) : ∀ C : Finset V, ∀ e ∈ chosen C es, e ∈ es := by
  induction es with
  | nil => simp [chosen]
  | cons f es ih =>
    intro C e he
    unfold chosen at he; split_ifs at he
    · rcases List.mem_cons.1 he with rfl | he
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih _ _ he)
    · exact List.mem_cons_of_mem _ (ih _ _ he)

/-- Step 2. With `k` chosen edges, `|C| = 2k` and every cover has at least `k` vertices. -/
lemma compare (es : List (V × V)) (hes : ∀ e ∈ es, e.1 ≠ e.2) :
    (run ∅ es).card = 2 * (chosen ∅ es).length ∧
    ∀ D, IsCover es D → (chosen ∅ es).length ≤ D.card := by
  obtain ⟨r, -, c, k⟩ := invariant es hes ∅
  refine ⟨by rw [r, Finset.empty_union, c], fun D hD => ?_⟩
  exact (k D (fun e he => hD e (chosen_sub es ∅ e he))).trans (Finset.card_le_card Finset.inter_subset_right)

/-- Edges whose ends are pairwise different are all chosen, if `C` meets none of them. -/
lemma all_chosen (es : List (V × V))
    (hp : es.Pairwise (fun e f => e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2))
    (C : Finset V) (hC : ∀ e ∈ es, e.1 ∉ C ∧ e.2 ∉ C) : chosen C es = es := by
  induction es generalizing C with
  | nil => rfl
  | cons e es ih =>
    have h := hC e (List.mem_cons_self ..)
    rw [List.pairwise_cons] at hp
    simp only [chosen, h, not_false_eq_true, and_self, ite_true, step]
    congr 1
    refine ih hp.2 _ (fun f hf => ?_)
    have := hp.1 f hf
    have := hC f (List.mem_cons_of_mem _ hf)
    simp only [Finset.mem_insert]; tauto

/-- logic.complexity.vertex-cover.proof. The greedy set is a vertex cover with
`|C| ≤ 2τ`, for every order of the edges; and for every `n ≥ 1` the graph of `n` edges
without common ends on `2n` vertices gives `|C| = 2n` and `τ = n` in every order. -/
theorem certificate :
    (∀ (V : Type) [DecidableEq V] [Fintype V] (es : List (V × V)), (∀ e ∈ es, e.1 ≠ e.2) →
      IsCover es (run ∅ es) ∧ (run ∅ es).card ≤ 2 * tau es) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ es : List ((Fin n × Bool) × (Fin n × Bool)),
      es.Perm ((List.finRange n).map (fun i => ((i, false), (i, true)))) →
      (run ∅ es).card = 2 * n ∧ tau es = n := by
  refine ⟨fun V _ _ es hes => ?_, fun n _ es hperm => ?_⟩
  · -- Steps 1 and 2.
    obtain ⟨c, k⟩ := compare es hes
    obtain ⟨⟨D, hD, hDc⟩, -⟩ := tau_spec es
    exact ⟨cover ∅ es, by rw [c, ← hDc]; exact Nat.mul_le_mul_left 2 (k D hD)⟩
  · -- Step 3.
    have hes : ∀ e ∈ es, e.1 ≠ e.2 := by
      intro e he; rw [hperm.mem_iff] at he
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 he; simp
    have hp : es.Pairwise (fun e f => e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) := by
      refine hperm.symm.pairwise ?_ (fun h => by tauto)
      rw [List.pairwise_map]
      exact (List.nodup_finRange n).imp (fun h => by simp [h])
    have all := all_chosen es hp ∅ (by simp)
    have len : es.length = n := by rw [hperm.length_eq]; simp
    obtain ⟨c, k⟩ := compare es hes
    rw [all, len] at c k
    refine ⟨c, le_antisymm ?_ ?_⟩
    · -- One end of each edge is a cover with `n` vertices.
      have hD : IsCover es ((Finset.univ : Finset (Fin n)) ×ˢ {true}) := by
        intro e he; rw [hperm.mem_iff] at he
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 he; simp
      have card : ((Finset.univ : Finset (Fin n)) ×ˢ ({true} : Finset Bool)).card = n := by
        simp
      exact ((tau_spec es).2 _ hD).trans card.le
    · obtain ⟨⟨D, hD, hDc⟩, -⟩ := tau_spec es
      rw [← hDc]; exact k D hD

end Arche.Lessons.Complexity.VertexCover
