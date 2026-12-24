import Mathlib

namespace Arche.Lessons.Trees.FiniteFixes

open SimpleGraph
variable {G : Type*} [Group G] {V : Type*} [MulAction G V] {X : SimpleGraph V}

lemma restrictAction (S : Set V) (hs : ∀ g : G, ∀ x ∈ S, g • x ∈ S)
    (adj : ∀ g : G, ∀ x y, X.Adj x y → X.Adj (g • x) (g • y))
    (rev : ∀ g : G, ∀ x y, X.Adj x y → g • x = y → g • y ≠ x)
    (solve : ∀ [MulAction G S],
      (∀ g : G, ∀ x y, (X.induce S).Adj x y → (X.induce S).Adj (g • x) (g • y)) →
      (∀ g : G, ∀ x y, (X.induce S).Adj x y → g • x = y → g • y ≠ x) →
      ∃ x : S, ∀ g : G, g • x = x) : ∃ x : V, ∀ g : G, g • x = x := by
  let : MulAction G S := {
    smul := fun g x => ⟨g • x.val, hs g _ x.property⟩
    one_smul := fun x => Subtype.ext (one_smul G x.val)
    mul_smul := fun g h x => Subtype.ext (mul_smul g h x.val) }
  obtain ⟨x, hx⟩ := solve (fun g x y => adj g x y)
    (fun g x y e a b => rev g x y e (congrArg Subtype.val a) (congrArg Subtype.val b))
  exact ⟨x, fun g => congrArg Subtype.val (hx g)⟩

lemma prune [Finite V] (n : ℕ) (bound : Nat.card V ≤ n) (tree : X.IsTree)
    (adj : ∀ g : G, ∀ x y, X.Adj x y → X.Adj (g • x) (g • y))
    (rev : ∀ g : G, ∀ x y, X.Adj x y → g • x = y → g • y ≠ x) :
    ∃ x : V, ∀ g : G, g • x = x := by
  classical
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    let := tree.connected.nonempty
    cases subsingleton_or_nontrivial V with
    | inl h => exact ⟨Classical.arbitrary V, fun _ => h.elim _ _⟩
    | inr h =>
      let S : Set V := {x | ¬ (X.neighborSet x).Subsingleton}
      by_cases ne : S.Nonempty
      · have stable : ∀ g : G, ∀ x ∈ S, g • x ∈ S := by
          intro g x hx small
          apply hx
          intro y hy z hz
          exact (MulAction.injective g) (small (adj g x y hy) (adj g x z hz))
        let : Nonempty S := ne.to_subtype
        have sub : (X.induce S).IsTree :=
          ⟨⟨tree.connected.preconnected.induce_of_degree_eq_one (s := S)
            (fun v hv => not_not.mp hv)⟩, tree.isAcyclic.induce S⟩
        let := Fintype.ofFinite V
        obtain ⟨v, hv⟩ := tree.exists_vert_degree_one_of_nontrivial
        obtain ⟨w, _, hw⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
        have out : v ∉ S := fun hs => hs (fun _ hy _ hz => (hw _ hy).trans (hw _ hz).symm)
        have lt : Nat.card S < n := by
          have lt := Set.ncard_lt_ncard (show S ⊂ Set.univ from
            ⟨Set.subset_univ _, fun he => out (he (Set.mem_univ _))⟩)
          rw [Set.ncard_univ, Set.ncard_def] at lt
          exact lt.trans_le bound
        exact restrictAction S stable adj rev (by intro inst; exact ih _ lt le_rfl sub)
      · have small (v : V) : (X.neighborSet v).Subsingleton :=
          by_contra fun hv => ne ⟨v, hv⟩
        let x := Classical.arbitrary V
        refine ⟨x, fun g => ?_⟩
        by_contra diff
        let T : Set V := {x, g • x}
        let a : T := ⟨x, by simp [T]⟩
        let b : T := ⟨g • x, by simp [T]⟩
        let : Nontrivial T := ⟨b, a, fun e => diff (congrArg Subtype.val e)⟩
        obtain ⟨c, hc⟩ := (tree.connected.preconnected.induce_of_degree_eq_one
          (s := T) (fun v _ => small v)).exists_adj_of_nontrivial a
        have e : X.Adj x (g • x) := by
          change X.Adj x c.val at hc
          rcases (show c.val = x ∨ c.val = g • x from c.property) with eq | eq
          · exact (hc.ne eq.symm).elim
          · rwa [← eq]
        exact rev g x _ e rfl (small _ (adj g _ _ e) e.symm)

/-- grp.trees.finite-fixes.proof. The translates of paths from v to orbit
points are precisely the paths between orbit points. -/
theorem fixed [Finite G] (tree : X.IsTree)
    (adj : ∀ g : G, ∀ x y, X.Adj x y → X.Adj (g • x) (g • y))
    (rev : ∀ g : G, ∀ x y, X.Adj x y → g • x = y → g • y ≠ x) :
    ∃ x : V, ∀ g : G, g • x = x := by
  classical
  obtain ⟨v⟩ := tree.connected.nonempty
  choose p hp using fun g : G => (tree.existsUnique_path v (g • v)).exists
  let S : Set V := ⋃ g : G, ⋃ h : G, ↑((p h).support.map (g • ·)).toFinset
  have mem (x : V) : x ∈ S ↔ ∃ g h : G, ∃ y ∈ (p h).support, g • y = x := by
    simp [S]
  have fin : S.Finite := Set.finite_iUnion fun _ => Set.finite_iUnion fun _ =>
    Finset.finite_toSet _
  let := fin.to_subtype
  have stable : ∀ g : G, ∀ x ∈ S, g • x ∈ S := by
    intro g x hx
    obtain ⟨k,h,y,hy,rfl⟩ := (mem x).mp hx
    exact (mem _).mpr ⟨g*k,h,y,hy,mul_smul _ _ _⟩
  have inc (h : G) : ∀ x ∈ (p h).support, x ∈ S :=
    fun x hx => (mem x).mpr ⟨1,h,x,hx,one_smul _ _⟩
  let a : S := ⟨v, inc 1 _ (p 1).start_mem_support⟩
  have reach (x : S) : (X.induce S).Reachable a x := by
    obtain ⟨x,hx⟩ := x
    obtain ⟨g,h,y,hy,rfl⟩ := (mem x).mp hx
    let f : X →g X := ⟨(g • ·), fun {_ _} => adj g _ _⟩
    let q := ((p h).takeUntil y hy).map f
    have sub : ∀ z ∈ q.support, z ∈ S := by
      intro z hz
      rw [Walk.support_map] at hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact stable g _ (inc h w ((p h).support_takeUntil_subset_support hy hw))
    exact ⟨((p g).induce S (inc g)).append (q.induce S sub)⟩
  let : Nonempty S := ⟨a⟩
  have sub : (X.induce S).IsTree :=
    ⟨⟨fun x y => (reach x).symm.trans (reach y)⟩, tree.isAcyclic.induce S⟩
  exact restrictAction S stable adj rev (by intro inst; exact prune (G := G) _ le_rfl sub)

end Arche.Lessons.Trees.FiniteFixes
