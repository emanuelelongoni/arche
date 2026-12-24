import Mathlib

namespace Arche.Lessons.TruthInStructures.Connected

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory

private theorem extendTheory {L : FirstOrder.Language.{0,0}} (T : L.Theory)
    (p : ℕ → L.Sentence)
    (h : ∀ n : ℕ, ∃ M : ModelType.{0,0,0} T, ∀ i ≤ n, M ⊨ p i) :
    (T ∪ Set.range p : L.Theory).IsSatisfiable := by
  apply isSatisfiable_iff_isFinitelySatisfiable.mpr
  intro s hs
  have bound : ∃ n : ℕ, ∀ φ ∈ s, φ ∈ T ∨ ∃ i ≤ n, p i = φ := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨n, hn⟩ := ih (fun _ hx => hs (Finset.mem_insert_of_mem hx))
      have ha : a ∈ T ∨ ∃ i, p i = a := hs (Finset.mem_insert_self _ _)
      obtain ⟨m, hm⟩ : ∃ m : ℕ, a ∈ T ∨ ∃ i ≤ m, p i = a := by
        rcases ha with ha | ⟨i,rfl⟩
        · exact ⟨0,.inl ha⟩
        · exact ⟨i,.inr ⟨i,le_rfl,rfl⟩⟩
      refine ⟨max m n, fun φ hφ => ?_⟩
      rcases Finset.mem_insert.mp hφ with rfl | hx
      · exact hm.imp_right fun ⟨i,hi,e⟩ => ⟨i,le_max_of_le_left hi,e⟩
      · exact (hn φ hx).imp_right fun ⟨i,hi,e⟩ => ⟨i,le_max_of_le_right hi,e⟩
  obtain ⟨n, hn⟩ := bound
  obtain ⟨M, hM⟩ := h n
  have inst : M ⊨ (s : L.Theory) := by
    constructor
    intro φ hφ
    rcases hn φ hφ with ht | ⟨i,hi,rfl⟩
    · exact realize_sentence_of_mem T ht
    · exact hM i hi
  exact ⟨ModelType.of _ M⟩

open FirstOrder.Language.Structure SimpleGraph
abbrev L := FirstOrder.Language.graph
abbrev inc := L.lhomWithConstants Bool

noncomputable def delta (n : ℕ) : L[[Bool]].Sentence :=
  let v : Fin (n+1) → L[[Bool]].Term (Empty ⊕ Fin (n+1)) := fun i => .var (.inr i)
  (BoundedFormula.exs
    (((v 0).bdEqual (L.con false).term) ⊓
     ((v (Fin.last n)).bdEqual (L.con true).term) ⊓
     BoundedFormula.iInf fun i : Fin n =>
       (inc.onRelation FirstOrder.Language.adj).boundedFormula ![v i.castSucc,v i.succ])).not

private theorem meaning (M : Type) [L[[Bool]].Structure M] (n : ℕ) :
    M ⊨ delta n ↔ ¬ ∃ x : Fin (n+1) → M,
      (x 0 = (L.con false : M) ∧ x (Fin.last n) = (L.con true : M)) ∧
      ∀ i : Fin n, RelMap (inc.onRelation FirstOrder.Language.adj) ![x i.castSucc,x i.succ] := by
  rw [delta, Sentence.realize_not, Sentence.Realize, BoundedFormula.realize_exs]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_iInf,
    BoundedFormula.realize_rel, BoundedFormula.realize_bdEqual]
  apply not_congr
  apply exists_congr
  intro x
  apply and_congr
  · simp [Term.realize]
  apply forall_congr'
  intro i
  apply iff_of_eq
  congr 1
  funext j
  fin_cases j <;> rfl

/-- x.logic.models.connected.solution, even on the class of simple graphs. -/
theorem impossible (T : L.Theory)
    (h : ∀ (V : Type) [Nonempty V] (G : SimpleGraph V),
      @Theory.Model _ V G.structure T ↔ G.Connected) : False := by
  let S := inc.onTheory (T ∪ Theory.simpleGraph)
  have sat := extendTheory S delta (by
    intro n
    let V := Fin (n+2)
    let G := pathGraph (n+2)
    let : L.Structure V := G.structure
    let : (constantsOn Bool).Structure V :=
      constantsOn.structure (fun b => if b then Fin.last (n+1) else 0)
    have modelS : V ⊨ S := (inc.onTheory_model _).mpr
      (((h V G).mpr (connected_pathGraph_add_one (n+1))).union (simpleGraph_model G))
    refine ⟨ModelType.of S V, fun i hi => (meaning V i).mpr ?_⟩
    rintro ⟨x, ⟨hx,hy⟩, step⟩
    change x 0 = 0 at hx
    change x (Fin.last i) = Fin.last (n+1) at hy
    have bound (j : Fin (i+1)) : (x j).val ≤ j.val := by
      induction j using Fin.induction with
      | zero => simp [hx]
      | succ j ih =>
        have a : G.Adj (x j.castSucc) (x j.succ) := step j
        have b := pathGraph_adj.mp a
        simp only [Fin.val_castSucc,Fin.val_succ] at *
        omega
    have last := bound (Fin.last i)
    rw [hy,Fin.val_last,Fin.val_last] at last
    omega)
  let M := sat.some
  let : L.Structure M := inc.reduct M
  have ms : M ⊨ S := Model.mono M.is_model Set.subset_union_left
  obtain ⟨mt,mg⟩ := model_union_iff.mp ((inc.onTheory_model _).mp ms)
  let G := simpleGraphOfStructure M
  have conn : G.Connected := (h M G).mp (by
    unfold G
    rw [structure_simpleGraphOfStructure]
    exact mt)
  obtain ⟨w⟩ := conn.preconnected (L.con false : M) (L.con true : M)
  have md : M ⊨ delta w.length :=
    realize_sentence_of_mem (S ∪ Set.range delta) (.inr ⟨_,rfl⟩)
  apply (meaning M _).mp md
  exact ⟨fun i => w.getVert i, ⟨w.getVert_zero,w.getVert_length⟩,
    fun i => w.adj_getVert_succ i.isLt⟩

end Arche.Lessons.TruthInStructures.Connected
