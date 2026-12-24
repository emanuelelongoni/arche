import Mathlib
open SimpleGraph Finset
namespace Arche.Lessons.Graphs.Ore
open Walk
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}

-- Starting at y, the new edge must be the first or the last.
lemma cut (ne : x ≠ y) (bad : ¬ G.IsHamiltonian)
    (added : (G ⊔ edge x y).IsHamiltonian) (hn : 3 ≤ Fintype.card V) :
    ∃ p : G.Walk x y, p.IsHamiltonian := by
  let := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card V by omega)
  let H := G ⊔ edge x y
  obtain ⟨p,hp⟩ := added.exists_isHamiltonianCycle y
  have keep (e) (he : e ∈ H.edgeSet) (diff : e ≠ s(y,x)) : e ∈ G.edgeSet := by
    rw [show H = G ⊔ edge x y from rfl, edgeSet_sup, edgeSet_edge_of_ne ne] at he
    exact he.resolve_right (by simpa [Sym2.eq_swap] using diff)
  have used : s(y,x) ∈ p.edges := by
    by_contra miss
    have ok (e) (h : e ∈ p.edges) := keep e (p.edges_subset_edgeSet h) (by rintro rfl; contradiction)
    exact bad ((isHamiltonianCycle_transfer ok).mpr hp).isHamiltonian
  have parts : s(y,p.snd) :: p.tail.edges = p.edges := by
    rw [← edges_cons (p.adj_snd hp.not_nil),p.cons_tail_eq hp.not_nil]
  have oriented : ∃ q : H.Walk y y, q.IsHamiltonianCycle ∧ q.snd = x := by
    rw [← parts,List.mem_cons] at used
    rcases used with first|last
    · exact ⟨p,hp,by simp at first; grind⟩
    refine ⟨p.reverse,hp.reverse,?_⟩
    have e := hp.isHamiltonian_tail.isPath.eq_penultimate_of_mem_edges last
    rw [snd_reverse,← penultimate_tail_eq_penultimate (by have := hp.three_le_length; omega)]
    exact e.symm
  obtain ⟨q,hq,eq⟩ := oriented
  have miss : s(y,x) ∉ q.tail.edges := by
    have tr := hq.isTrail.edges_nodup
    have parts' : s(y,q.snd) :: q.tail.edges = q.edges := by
      rw [← edges_cons (q.adj_snd hq.not_nil),q.cons_tail_eq hq.not_nil]
    rw [← parts',List.nodup_cons] at tr
    rw [← eq]
    exact tr.1
  have ok (e) (h : e ∈ q.tail.edges) := keep e (q.tail.edges_subset_edgeSet h)
    (by rintro rfl; contradiction)
  exact ⟨(q.tail.transfer G ok).copy eq rfl,
    ((isHamiltonian_transfer ok).mpr hq.isHamiltonian_tail).copy eq rfl⟩

omit [Fintype V] in
lemma positions {a b : V} (p : G.Walk a b) (f g : V → ℕ)
    (one : ∀ i, f i ≤ 1) (two : ∀ i, g i ≤ 1)
    (more : p.length + f a + g b < (p.support.map f).sum + (p.support.map g).sum) :
    ∃ (i j : V) (l : G.Walk a i) (r : G.Walk j b),
      f j = 1 ∧ g i = 1 ∧ p.support = l.support ++ r.support := by
  induction p with
  | nil => simp at more
  | @cons a v b e p ih =>
    by_cases both : f v = 1 ∧ g a = 1
    · exact ⟨a,v,.nil,p,both.1,both.2,by simp⟩
    have smaller : p.length + f v + g b < (p.support.map f).sum + (p.support.map g).sum := by
      simp only [length_cons,support_cons,List.map_cons,List.sum_cons] at more
      have := one v
      have := two a
      omega
    obtain ⟨i,j,l,r,hf,hg,eq⟩ := ih smaller
    exact ⟨i,j,.cons e l,r,hf,hg,by simp [eq]⟩

lemma close [DecidableRel G.Adj] (p : G.Walk x y) (hp : p.IsHamiltonian)
    (hn : 3 ≤ Fintype.card V) (deg : Fintype.card V ≤ G.degree x + G.degree y) :
    G.IsHamiltonian := by
  classical
  let f (z i : V) : ℕ := if G.Adj z i then 1 else 0
  have cnt (z) : (p.support.map (f z)).sum = G.degree z := by
    rw [← List.sum_toFinset _ hp.isPath.support_nodup,hp.toFinset_support]
    simp [f,← neighborFinset_eq_filter]
  have small (z i) : f z i ≤ 1 := by unfold f; split <;> omega
  have more : p.length + f x x + f y y <
      (p.support.map (f x)).sum + (p.support.map (f y)).sum := by
    rw [cnt,cnt]
    have := hp.length_add_one_eq
    simp [f]; omega
  obtain ⟨i,j,l,r,hj,hi,eq⟩ := positions p _ _ (small x) (small y) more
  have a : G.Adj x j := by simpa [f] using hj
  have b : G.Adj y i := by simpa [f] using hi
  let q := r.append (.cons b l.reverse)
  have hq : q.IsHamiltonian := by
    intro z
    have h := hp z
    rw [eq,List.count_append] at h
    simp [q,support_append,support_reverse,add_comm,h]
  exact hq.isHamiltonian_of_adj a.symm (by have := hq.length_add_one_eq; omega)

/-- comb.graphs.ore.proof (a) - maximal extension, cut the new edge and reverse a prefix. -/
theorem ore (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (d : ∀ x y, x ≠ y → ¬G.Adj x y → Fintype.card V ≤ G.degree x + G.degree y) :
    G.IsHamiltonian := by
  classical
  by_contra bad
  let S := {H : SimpleGraph V | G ≤ H ∧ ¬H.IsHamiltonian}
  obtain ⟨H,⟨le,no⟩,maxH⟩ := (Set.toFinite S).exists_maximal ⟨G,le_rfl,bad⟩
  have missing : ∃ x y, x ≠ y ∧ ¬H.Adj x y := by
    by_contra! all
    have top : H = ⊤ := by
      apply top_unique
      intro x y e
      exact all x y e.ne
    exact no (top.symm ▸ isHamiltonian_top hn)
  obtain ⟨x,y,ne,na⟩ := missing
  have added : (H ⊔ edge x y).IsHamiltonian := by
    by_contra still
    exact (H.lt_sup_edge x y ne na).not_ge (maxH (y := H ⊔ edge x y)
      ⟨le.trans le_sup_left,still⟩ le_sup_left)
  obtain ⟨p,hp⟩ := cut ne no added hn
  have deg := (d x y ne (mt (fun h => le h) na)).trans
    (Nat.add_le_add (degree_le_of_le le) (degree_le_of_le le))
  exact no (close p hp hn deg)

/-- comb.graphs.ore.proof (b) - Dirac's special case. -/
theorem dirac (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (d : ∀ x, Fintype.card V ≤ 2 * G.degree x) : G.IsHamiltonian := by
  apply ore G hn
  intro x y _ _
  have := d x
  have := d y
  omega
/-- comb.graphs.ore.proof - both degree conditions on the given graph. -/
theorem both (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) :
    ((∀ x y, x ≠ y → ¬G.Adj x y → Fintype.card V ≤ G.degree x + G.degree y) →
      G.IsHamiltonian) ∧
    ((∀ x, Fintype.card V ≤ 2 * G.degree x) → G.IsHamiltonian) :=
  ⟨ore G hn,dirac G hn⟩

end Arche.Lessons.Graphs.Ore
