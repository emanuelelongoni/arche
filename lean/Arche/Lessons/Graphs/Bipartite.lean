import Mathlib
open SimpleGraph Finset
namespace Arche.Lessons.Graphs.Bipartite
open Walk
variable {V : Type*} {G : SimpleGraph V} {a b : V}

lemma alternate (c : V → Bool) (hc : ∀ x y, G.Adj x y → c x ≠ c y)
    (p : G.Walk a b) : c a = c b ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons x y z h q ih =>
    rw [length_cons,Nat.even_add_one,← ih]
    have ne := hc x y h
    cases ex : c x <;> cases ey : c y <;> cases c z <;> simp_all

-- Split off a positive closed subwalk at a repeated vertex.
lemma splitWalk (p : G.Walk a b) (bad : ¬ p.IsPath) :
    ∃ (x : V) (q : G.Walk x x) (r : G.Walk a b),
      0 < q.length ∧ p.length = q.length + r.length := by
  induction p with
  | nil => simp at bad
  | @cons x y z h p ih =>
    rw [cons_isPath_iff] at bad
    by_cases hp : p.IsPath
    · obtain ⟨q,r,rfl⟩ := mem_support_iff_exists_append.mp
        (show x ∈ p.support from by by_contra hn; exact bad ⟨hp,hn⟩)
      exact ⟨x,.cons h q,r,by simp,by simp; omega⟩
    obtain ⟨v,q,r,pos,e⟩ := ih hp
    exact ⟨v,q,.cons h r,pos,by simp; omega⟩

lemma closedEven (h : ∀ (x : V) (p : G.Walk x x), p.IsCycle → Even p.length)
    (a : V) (p : G.Walk a a) : Even p.length := by
  by_contra odd
  let P (n : ℕ) := ∃ (x : V) (q : G.Walk x x), q.length = n ∧ ¬ Even n
  classical
  have ex : ∃ n, P n := ⟨_,a,p,rfl,odd⟩
  obtain ⟨x,q,eq,no⟩ := Nat.find_spec ex
  have shorter (y : V) (r : G.Walk y y) (lt : r.length < q.length) : Even r.length := by
    by_contra ho
    exact (Nat.find_min ex (lt.trans_eq eq)) ⟨y,r,rfl,ho⟩
  rw [← eq] at no
  have three : 3 ≤ q.length := by
    have := q.length_ne_one
    rw [Nat.even_iff] at no
    omega
  apply no
  apply h
  refine isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,three⟩
  cases q with
  | nil => simp at three
  | cons e t =>
    rw [tail_cons]
    apply (t.isPath_copy _ _).mpr
    by_contra bad
    obtain ⟨y,w,r,pos,eqr⟩ := splitWalk t bad
    have hw := shorter y w (by simp; omega)
    have hr := shorter _ (.cons e r) (by simp; omega)
    apply no
    rw [length_cons] at hr ⊢
    rw [eqr,add_assoc]
    exact hw.add hr

/-- comb.graphs.bipartite.proof - alternate, split a shortest odd walk, colour by parity. -/
theorem coloring :
    (∃ c : V → Bool, ∀ x y, G.Adj x y → c x ≠ c y) ↔
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → Even p.length := by
  constructor
  · rintro ⟨c,hc⟩ x p _
    exact (alternate c hc p).mp rfl
  intro h
  classical
  let root (x : V) := (G.connectedComponentMk x).out
  have reach (x) : G.Reachable (root x) x := ConnectedComponent.exact
    (G.connectedComponentMk x).out_eq
  let path (x) := (reach x).some
  let c (x) := decide (Even (path x).length)
  have unique (x) (w : G.Walk (root x) x) : c x = true ↔ Even w.length := by
    have ev := closedEven h _ (w.append (path x).reverse)
    simp only [length_append,length_reverse,Nat.even_add] at ev
    simpa [c] using ev.symm
  refine ⟨c,fun x y e same => ?_⟩
  have er : root x = root y := congrArg (fun z : G.ConnectedComponent => z.out) (ConnectedComponent.sound e.reachable)
  have u := unique y (((path x).copy er rfl).concat e)
  rw [← same,unique x (path x)] at u
  simp only [length_concat,length_copy,Nat.even_add_one] at u
  tauto
end Arche.Lessons.Graphs.Bipartite
