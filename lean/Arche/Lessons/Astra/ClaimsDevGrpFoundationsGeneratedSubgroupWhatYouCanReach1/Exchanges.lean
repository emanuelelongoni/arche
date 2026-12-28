import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGrpFoundationsGeneratedSubgroupWhatYouCanReach1.Exchanges

theorem blocks {n : ℕ} {B : Type} [Fintype B] (f : Fin n → B)
    (H : Subgroup (Equiv.Perm (Fin n)))
    (h : ∀ σ : Equiv.Perm (Fin n), σ ∈ H ↔ ∀ i, f (σ i) = f i) :
    Nat.card H = ∏ b : B, (Nat.card {i // f i = b}).factorial := by
  have e : (H : Set (Equiv.Perm (Fin n))) = {σ : Equiv.Perm (Fin n) | f ∘ σ = f} := by
    ext σ
    exact (h σ).trans funext_iff.symm
  change Nat.card ↥(H : Set (Equiv.Perm (Fin n))) = _
  rw [e, Nat.card_coe_set_eq, DomMulAct.stabilizer_ncard]
  simp only [← Nat.card_coe_set_eq, Set.coe_ofPred]

open SimpleGraph

theorem spanning {n : ℕ} (G : SimpleGraph (Fin n)) (h : G.Connected) :
    n - 1 ≤ G.edgeSet.ncard ∧
    (G.edgeSet.ncard = n-1 → ∀ H : SimpleGraph (Fin n), H < G → ¬ H.Connected) ∧
    (n ≤ G.edgeSet.ncard → ∃ e ∈ G.edgeSet, (G.deleteEdges {e}).Connected) := by
  have bound (H : SimpleGraph (Fin n)) (hc : H.Connected) : n - 1 ≤ H.edgeSet.ncard := by
    apply Nat.sub_le_iff_le_add.mpr
    simpa only [Nat.card_coe_set_eq, Nat.card_fin] using hc.card_vert_le_card_edgeSet_add_one
  refine ⟨bound G h, ?_, ?_⟩
  · intro eq H lt hc
    exact (Set.ncard_lt_ncard (edgeSet_strict_mono lt)).not_ge (eq ▸ bound H hc)
  · intro many
    by_contra! hdel
    have ac : G.IsAcyclic := isAcyclic_iff_forall_isBridge.mpr fun e he ↦
      by_contra fun nb ↦ hdel e he (h.preconnected.connected_deleteEdges_of_not_isBridge nb)
    have tree : G.IsTree := ⟨h, ac⟩
    have eq := tree.ncard_edgeSet_add_one
    rw [Nat.card_fin] at eq
    omega

open Equiv
variable {n : ℕ}

/-- An edge is exactly an allowed exchange of two different positions. -/
def graph (T : Set (Perm (Fin n))) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ swap i j ∈ T
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [swap_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def exchange : Sym2 (Fin n) → Perm (Fin n) := Sym2.lift ⟨swap,swap_comm⟩

variable (T : Set (Perm (Fin n))) (ht : ∀ g ∈ T, g.IsSwap)

lemma inj : Set.InjOn exchange (graph T).edgeSet := by
  intro e he f hf eq
  induction e using Sym2.inductionOn with
  | mk a b =>
    induction f using Sym2.inductionOn with
    | mk c d =>
      have ne := ((graph T).mem_edgeSet.mp he).1
      change swap a b = swap c d at eq
      have ha : a = c ∨ a = d := (swap_apply_ne_self_iff.mp (show swap c d a ≠ a by
        rw [←eq,swap_apply_left]; exact ne.symm)).2
      have hb : b = c ∨ b = d := (swap_apply_ne_self_iff.mp (show swap c d b ≠ b by
        rw [←eq,swap_apply_right]; exact ne)).2
      rw [Sym2.eq_iff]
      grind

include ht in
lemma count : (graph T).edgeSet.ncard = T.ncard := by
  have eq : exchange '' (graph T).edgeSet = T := by
    ext g
    constructor
    · rintro ⟨e,he,rfl⟩
      induction e using Sym2.inductionOn with
      | mk i j => exact ((graph T).mem_edgeSet.mp he).2
    · intro hg
      obtain ⟨i,j,ne,rfl⟩ := ht g hg
      exact ⟨s(i,j),(graph T).mem_edgeSet.mpr ⟨ne,hg⟩,rfl⟩
  exact (inj T).ncard_image.symm.trans (congrArg Set.ncard eq)

include ht in
lemma linked (g : Perm (Fin n)) :
    g ∈ Subgroup.closure T ↔ ∀ i, (graph T).Reachable i (g i) := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem f hf =>
      obtain ⟨x,y,ne,rfl⟩ := ht f hf
      have h : (graph T).Adj x y := ⟨ne,hf⟩
      intro i
      rw [swap_apply_def]
      split_ifs with a b
      · exact a ▸ h.reachable
      · exact b ▸ h.reachable.symm
      · exact .rfl
    | one => exact fun _ => .rfl
    | mul f g _ _ hf hg => exact fun i => (hg i).trans (hf (g i))
    | inv f _ hf =>
      intro i
      simpa using (hf (f⁻¹ i)).symm
  · intro h
    refine (mem_closure_isSwap ht).mpr ⟨Set.toFinite _,fun i => ?_⟩
    apply (swap_mem_closure_isSwap ht).mp
    rw [swap_comm]
    have p := (reachable_iff_reflTransGen _ _).mp (h i)
    generalize g i = j at p ⊢
    induction p with
    | refl => rw [swap_self]; exact (Subgroup.closure T).one_mem
    | tail _ a ih => exact SubmonoidClass.swap_mem_trans _ ih (Subgroup.subset_closure a.2)

include ht in
lemma connected (hn : 1 ≤ n) : Subgroup.closure T = ⊤ ↔ (graph T).Connected := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  constructor
  · intro h
    constructor
    intro i j
    simpa using (linked T ht (swap i j)).mp (by rw [h]; trivial) i
  · intro h
    exact top_unique fun f _ => (linked T ht f).mpr fun i => h.preconnected _ _

include ht in
theorem certificate (hn : 1 ≤ n) :
    Equivalence (graph T).Reachable ∧
    (∀ g : Perm (Fin n), g ∈ Subgroup.closure T ↔ ∀ i, (graph T).Reachable i (g i)) ∧
    Nat.card (Subgroup.closure T) = ∏ c : (graph T).ConnectedComponent,
      (Nat.card {i // (graph T).connectedComponentMk i = c}).factorial ∧
    (Subgroup.closure T = ⊤ ↔ ∀ i j, (graph T).Reachable i j) ∧
    (Subgroup.closure T = ⊤ → n-1 ≤ T.ncard ∧
      (T.ncard = n-1 → ∀ U : Set (Perm (Fin n)), U ⊂ T → Subgroup.closure U ≠ ⊤) ∧
      (n ≤ T.ncard → ∃ e ∈ T, Subgroup.closure (T \ {e}) = ⊤)) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨reachable_is_equivalence _, linked T ht, blocks _ _ ?_, ?_, ?_⟩
  · intro g
    simp only [linked T ht, ConnectedComponent.eq]
    exact forall_congr' fun _ => reachable_comm
  · rw [connected T ht hn]
    exact ⟨fun h => h.preconnected,fun h => ⟨h⟩⟩
  · intro h
    have conn := (connected T ht hn).mp h
    obtain ⟨bound,_,del⟩ := spanning (graph T) conn
    rw [count T ht] at bound del
    refine ⟨bound,?_,?_⟩
    · intro eq U sub hu
      have hU := fun g hg => ht g (sub.1 hg)
      have low := (spanning (graph U) ((connected U hU hn).mp hu)).1
      rw [count U hU] at low
      exact (Set.ncard_lt_ncard sub).not_ge (eq.symm ▸ low)
    · intro many
      obtain ⟨e,he,hdel⟩ := del many
      have heT : exchange e ∈ T := by
        induction e using Sym2.inductionOn with
        | mk i j => exact ((graph T).mem_edgeSet.mp he).2
      refine ⟨exchange e,heT,(connected (T \ {exchange e}) (fun g hg => ht g hg.1) hn).mpr ?_⟩
      apply hdel.mono
      intro i j hij
      obtain ⟨a,b⟩ := deleteEdges_adj.mp hij
      refine ⟨a.1,a.2,fun heq => b ?_⟩
      exact inj T ((graph T).mem_edgeSet.mpr a) he heq

end Arche.Lessons.Astra.ClaimsDevGrpFoundationsGeneratedSubgroupWhatYouCanReach1.Exchanges
