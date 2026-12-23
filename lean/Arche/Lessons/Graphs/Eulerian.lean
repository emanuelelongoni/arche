import Mathlib
open SimpleGraph Finset
namespace Arche.Lessons.Graphs.Eulerian
open Walk
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  [DecidableEq V] {u v : V}

-- Each internal visit contributes a pair. Consing toggles the two endpoints.
lemma parity (p : G.Walk u v) (hp : p.IsTrail) (x : V)
    (used : ∀ y, G.Adj x y → s(x,y) ∈ p.edges) :
    Even (G.degree x) ↔ u ≠ v → x ≠ u ∧ x ≠ v := by
  have pair : Even (p.edges.countP fun e => x ∈ e) ↔ u ≠ v → x ≠ u ∧ x ≠ v := by
    clear used
    induction p with
    | nil => simp
    | cons h q ih => grind [isTrail_cons, edges_cons, G.irrefl]
  have eq : G.incidenceFinset x = p.edges.toFinset.filter (fun e => x ∈ e) := by
    ext e
    rw [incidenceFinset_eq_filter, mem_filter, mem_filter, List.mem_toFinset,mem_edgeFinset]
    refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨p.edges_subset_edgeSet h.1,h.2⟩⟩
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp h.2
    exact used y h.1
  rw [← card_incidenceFinset_eq_degree,eq,← pair,← Multiset.coe_countP,
    Multiset.countP_eq_card_filter]
  have e : p.edges.toFinset.val = (p.edges : Multiset (Sym2 V)) :=
    by simp [List.dedup_eq_self.mpr hp.edges_nodup]
  rw [Finset.card_def,Finset.filter_val,e]

omit [Fintype V] [DecidableRel G.Adj] in
lemma saturated (p : G.Walk u v) (hp : p.IsTrail)
    (long : ∀ a b (q : G.Walk a b), q.IsTrail → q.length ≤ p.length) :
    ∀ y, G.Adj u y → s(u,y) ∈ p.edges := by
  intro y h
  by_contra he
  have bad := long y v (.cons h.symm p)
    ((isTrail_cons ..).mpr ⟨hp,by rwa [Sym2.eq_swap]⟩)
  simp at bad

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
lemma propagate {a b : V} (w : G.Walk a b) (P : V → Prop)
    (step : ∀ x y, P x → G.Adj x y → P y) (ha : P a) : P b := by
  induction w with
  | nil => exact ha
  | cons h _ ih => exact ih (step _ _ ha h)

/-- comb.graphs.eulerian.proof - count visits, close a longest trail, rotate to extend.
The trail is stored backwards, so extension is cons. -/
theorem circuit (hc : G.Connected) :
    (∃ (x : V) (p : G.Walk x x), p.IsEulerian) ↔ ∀ x, Even (G.degree x) := by
  constructor
  · rintro ⟨a,p,hp⟩ x
    exact (parity p hp.isTrail x (fun y h => hp.mem_edges_iff.mpr h)).mpr
      (fun h => False.elim (h rfl))
  intro even
  let := hc.nonempty
  obtain ⟨a,b,p,hp,long⟩ := exists_isTrail_forall_isTrail_length_le_length G
  have closed : a = b := by
    by_contra ne
    exact ((parity p hp a (saturated p hp long)).mp (even a) ne).1 rfl
  subst b
  have allAt (x) (hx : x ∈ p.support) (y) (h : G.Adj x y) : s(x,y) ∈ p.edges := by
    have hr := hp.rotate hx
    exact (p.rotate_edges x hx).perm.mem_iff.mp
      (saturated (p.rotate x hx) hr (by simpa using long) y h)
  refine ⟨a,p,hp.isEulerian_of_forall_mem ?_⟩
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨w⟩ := hc a x
    have hx := propagate w (· ∈ p.support)
      (fun i j hi h => p.snd_mem_support_of_mem_edges (allAt i hi j h)) (by simp)
    exact allAt x hx y
end Arche.Lessons.Graphs.Eulerian
