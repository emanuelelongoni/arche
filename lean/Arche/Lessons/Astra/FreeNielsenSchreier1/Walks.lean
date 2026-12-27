import Mathlib

namespace Arche.Lessons.Astra.FreeNielsenSchreier1.Walks

open SimpleGraph SimpleGraph.Walk

variable {V : Type*} {Γ : SimpleGraph V} {u v : V}

/-- In a simple graph an immediate reversal is exactly a repeated consecutive edge. -/
def Reduced (p : Γ.Walk u v) := List.IsChain (· ≠ ·) p.edges

theorem closed (ht : Γ.IsTree) (p : Γ.Walk u u) (hr : Reduced p) : p.Nil := by
  induction n : p.length using Nat.strong_induction_on generalizing u with
  | _ k ih =>
  subst k
  cases p with
  | nil => simp
  | @cons _ w _ e p =>
    rw [Reduced, edges_cons, List.isChain_cons] at hr
    -- Every closed subwalk in the tail is shorter.
    have hp : p.IsPath := by
      apply isPath_iff_isSubwalk_imp_nil.mpr
      rintro x q ⟨l,r,rfl⟩
      have hh := hr.2
      rw [edges_append, edges_append, List.isChain_append, List.isChain_append] at hh
      exact ih q.length (by simp only [length_cons, length_append]; omega) q hh.1.2.1 rfl
    have big : 3 ≤ (cons e p).length := by
      cases p with
      | nil => exact (e.ne rfl).elim
      | cons e' q =>
        cases q with
        | nil =>
          have h := hr.1 s(w,u) (by simp)
          exact (h Sym2.eq_swap).elim
        | cons => simp
    apply False.elim
    apply ht.isAcyclic (cons e p)
    exact isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using hp, big⟩

theorem no_return (ht : Γ.IsTree) (p : Γ.Walk u v) (hr : Reduced p)
    (h : 0 < p.length) : v ≠ u := by
  rintro rfl
  exact (not_nil_iff_lt_length.mpr h) (closed ht p hr)

theorem path (ht : Γ.IsTree) {p : Γ.Walk u v} : Reduced p ↔ p.IsPath := by
  refine ⟨fun hr => isPath_iff_isSubwalk_imp_nil.mpr ?_, fun h => h.isTrail.edges_nodup.isChain⟩
  rintro x q ⟨l,r,rfl⟩
  rw [Reduced, edges_append, edges_append, List.isChain_append, List.isChain_append] at hr
  exact closed ht q hr.1.2.1

/-- Cancel common initial steps (the last steps if the walks are read backwards).
At the first disagreement the reversed first walk and second walk join without reversal. -/
theorem unique (ht : Γ.IsTree) (p q : Γ.Walk u v) (hp : Reduced p) (hq : Reduced q) : p = q := by
  induction p with
  | nil => exact (closed ht q hq).eq_nil.symm
  | @cons u w v e p ih =>
    cases q with
    | nil => exact (closed ht _ hp).eq_nil
    | @cons _ z _ e' q =>
      by_cases h : w = z
      · subst z
        rw [Reduced, edges_cons, List.isChain_cons] at hp hq
        rw [ih q hp.2 hq.2]
      have hr : Reduced ((cons e p).reverse.append (cons e' q)) := by
        rw [Reduced, edges_append, List.isChain_append]
        refine ⟨((path ht).mpr ((path ht).mp hp).reverse), hq, ?_⟩
        simp [edges_reverse, h, e.ne.symm]
      have hh := (closed ht _ hr).length_eq_zero
      simp at hh

theorem geodesic (ht : Γ.IsTree) (u v : V) :
    ∃ p : Γ.Walk u v, Reduced p ∧ (∀ q : Γ.Walk u v, Reduced q → q = p) ∧
      p.length = Γ.dist u v ∧ ∀ q : Γ.Walk u v, p.length ≤ q.length := by
  obtain ⟨p,hp⟩ := ht.connected.exists_walk_length_eq_dist u v
  have hr := (path ht).mpr (p.isPath_of_length_eq_dist hp)
  exact ⟨p, hr, fun q hq => unique ht q p hq hr, hp, fun q => hp.symm ▸ dist_le q⟩

private theorem inside {D : Set V} (hd : (Γ.induce D).Connected) (hu : u ∈ D) (hv : v ∈ D) :
    ∃ p : Γ.Walk u v, p.IsPath ∧ ∀ x ∈ p.support, x ∈ D := by
  obtain ⟨p,hp⟩ := hd.exists_walk_length_eq_dist ⟨u,hu⟩ ⟨v,hv⟩
  let i : Γ.induce D ↪g Γ := SimpleGraph.Embedding.induce D
  refine ⟨p.map i.toHom, (p.isPath_of_length_eq_dist hp).map i.injective, ?_⟩
  intro x hx
  change x ∈ (p.map i.toHom).support at hx
  rw [Walk.support_map] at hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact y.property

theorem convex (ht : Γ.IsTree) {D : Set V} (hd : (Γ.induce D).Connected)
    (hu : u ∈ D) (hv : v ∈ D) (p : Γ.Walk u v) (hp : Reduced p) :
    ∀ x ∈ p.support, x ∈ D := by
  obtain ⟨q,hq,hs⟩ := inside hd hu hv
  rw [unique ht p q hp ((path ht).mpr hq)]
  exact hs

theorem unique_edge (ht : Γ.IsTree) {D E : Set V} (hd : (Γ.induce D).Connected)
    (he : (Γ.induce E).Connected) (dis : Disjoint D E) {p q p' q' : V}
    (hp : p ∈ D) (hq : q ∈ E) (hp' : p' ∈ D) (hq' : q' ∈ E)
    (e : Γ.Adj p q) (e' : Γ.Adj p' q') : p = p' ∧ q = q' := by
  obtain ⟨l,hl,ld⟩ := inside hd hp hp'
  obtain ⟨r,hr,re⟩ := inside he hq' hq
  have long : (l.append (cons e' r)).IsPath := by
    rw [isPath_append]
    refine ⟨hl, by simpa using hr, ?_⟩
    simp only [support_cons, List.tail_cons]
    exact fun x hx hy => Set.disjoint_left.mp dis (ld x hx) (re x hy)
  have short : (cons e nil).IsPath := by simp [cons_isPath_iff, e.ne]
  have eq := unique ht _ _ ((path ht).mpr long) ((path ht).mpr short)
  have heq := congrArg Walk.length eq
  simp only [length_append, length_cons, length_nil] at heq
  exact ⟨eq_of_length_eq_zero (p := l) (by omega), (eq_of_length_eq_zero (p := r) (by omega)).symm⟩

theorem certificate (ht : Γ.IsTree) :
    (∀ {x y : V} (p : Γ.Walk x y), Reduced p → 0 < p.length → y ≠ x) ∧
    (∀ x y : V, ∃ p : Γ.Walk x y, Reduced p ∧ (∀ q : Γ.Walk x y, Reduced q → q = p) ∧
      p.length = Γ.dist x y ∧ ∀ q : Γ.Walk x y, p.length ≤ q.length) ∧
    (∀ {D : Set V}, (Γ.induce D).Connected → ∀ {x y : V}, x ∈ D → y ∈ D →
      ∀ p : Γ.Walk x y, Reduced p → ∀ a ∈ p.support, a ∈ D) ∧
    (∀ {D E : Set V}, (Γ.induce D).Connected → (Γ.induce E).Connected → Disjoint D E →
      ∀ {p q p' q' : V}, p ∈ D → q ∈ E → p' ∈ D → q' ∈ E →
        Γ.Adj p q → Γ.Adj p' q' → p = p' ∧ q = q') :=
  ⟨fun p => no_return ht p, geodesic ht, fun hd _ _ hu => convex ht hd hu,
    fun hd he dis _ _ _ _ hp => unique_edge ht hd he dis hp⟩

end Arche.Lessons.Astra.FreeNielsenSchreier1.Walks
