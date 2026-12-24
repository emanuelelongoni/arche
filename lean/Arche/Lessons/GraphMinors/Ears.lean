import Arche.Lessons.GraphMinors.Defs
import Arche.Lessons.GraphMinors.SharedB

/-! Ear decompositions of 2-connected graphs. -/

namespace Arche.Lessons.GraphMinors.Ears
open SimpleGraph SharedB

variable {V : Type*} {G : SimpleGraph V}

/-- An ear of `H`: a path in `G` whose two ends are different vertices of `H`, while its inner
vertices and its edges do not belong to `H`. (The length is at least 1, as the ends differ.) -/
structure IsEar (H : G.Subgraph) {u v : V} (q : G.Walk u v) : Prop where
  path : q.IsPath
  ne : u ≠ v
  left : u ∈ H.verts
  right : v ∈ H.verts
  inner : ∀ x ∈ q.support, x ≠ u → x ≠ v → x ∉ H.verts
  edges : ∀ e ∈ q.edges, e ∉ H.edgeSet

/-- The subgraphs that arise from the closed walk `C` by adding one ear after another. -/
inductive Built {c : V} (C : G.Walk c c) : G.Subgraph → Prop
  | cycle : Built C C.toSubgraph
  | ear {H : G.Subgraph} {u v : V} {q : G.Walk u v} :
      Built C H → IsEar H q → Built C (H ⊔ q.toSubgraph)

/-- `G` has an ear decomposition with `G₀ = C`. -/
def EarDecomposition {c : V} (C : G.Walk c c) : Prop := C.IsCycle ∧ Built C ⊤

/-- 2-connected, for subgraphs: at least three vertices, and connected if at most one vertex is
removed. -/
def Two (H : G.Subgraph) : Prop :=
  3 ≤ H.verts.ncard ∧ ∀ W : Set V, W.Subsingleton → ∀ a ∈ H.verts, a ∉ W → ∀ b ∈ H.verts, b ∉ W →
    Joined H.Adj Wᶜ a b

lemma along {H : G.Subgraph} {S : Set V} {a b : V} (p : G.Walk a b) (hH : p.toSubgraph ≤ H)
    (hS : ∀ x ∈ p.support, x ∈ S) : ∀ x ∈ p.support, Joined H.Adj S a x := by
  induction p with
  | nil => intro x hx; obtain rfl : x = _ := by simpa using hx
           exact .refl (hS _ hx)
  | @cons a w b k p ih =>
    intro x hx
    rw [Walk.toSubgraph, sup_le_iff] at hH
    rcases List.mem_cons.mp (by simpa using hx) with rfl | hx
    · exact .refl (hS _ (by simp))
    · exact (Joined.single (hS _ (by simp)) (hH.1.2 (by simp)) (hS _ (by simp))).trans
        (ih hH.2 (fun y hy => hS y (by simp [hy])) x hx)

lemma along₂ {H : G.Subgraph} {S : Set V} {a b : V} (p : G.Walk a b) (hH : p.toSubgraph ≤ H)
    (hS : ∀ x ∈ p.support, x ∈ S) {x y : V} (hx : x ∈ p.support) (hy : y ∈ p.support) :
    Joined H.Adj S x y :=
  ((along p hH hS x hx).symm fun _ _ h => h.symm).trans (along p hH hS y hy)

/-- Step 1, a cycle is 2-connected: it becomes a path if a vertex is removed. -/
lemma two_cycle {c : V} {C : G.Walk c c} (hC : C.IsCycle) : Two C.toSubgraph := by
  classical
  constructor
  · have h : (C.support.tail.toFinset : Set V) ⊆ C.toSubgraph.verts := by
      intro x hx
      rw [Walk.mem_verts_toSubgraph]
      exact List.mem_of_mem_tail (by simpa using hx)
    have h2 := Set.ncard_le_ncard h (by rw [Walk.verts_toSubgraph]; exact C.support.finite_toSet)
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hC.support_nodup] at h2
    have := hC.three_le_length
    rw [List.length_tail, Walk.length_support] at h2
    omega
  · intro W hW a ha haW b hb hbW
    rw [Walk.mem_verts_toSubgraph] at ha hb
    by_cases hw : ∃ w ∈ C.support, w ∈ W
    · obtain ⟨w, hw, hwW⟩ := hw
      have hn : ∀ x, x ≠ w → x ∈ Wᶜ := fun x hx h => hx (hW h hwW)
      -- the cycle read from `w`
      have key : ∀ D : G.Walk w w, D.IsCycle → ∃ (s t : V) (q : G.Walk s t),
          q.toSubgraph ≤ D.toSubgraph ∧ w ∉ q.support ∧ ∀ x ∈ D.support, x = w ∨ x ∈ q.support := by
        intro D hD
        cases D with
        | nil => exact absurd hD Walk.not_isCycle_nil
        | @cons _ s _ h p =>
          have hp := ((Walk.cons_isCycle_iff p h).mp hD).1
          have hs : (Walk.cons h p).support = w :: p.support := by simp
          generalize hr : p.reverse = r at *
          have hrp : r.IsPath := hr ▸ hp.reverse
          have hsub : r.toSubgraph ≤ (Walk.cons h p).toSubgraph := by
            rw [← hr, Walk.toSubgraph_reverse, Walk.toSubgraph]; exact le_sup_right
          have hmem : ∀ x, x ∈ p.support ↔ x ∈ r.support := by simp [← hr]
          cases r with
          | nil => exact absurd rfl h.ne
          | @cons _ t _ k q =>
            obtain ⟨_, hn⟩ := (Walk.cons_isPath_iff _ _).mp hrp
            refine ⟨_, _, q, le_trans (by rw [Walk.toSubgraph]; exact le_sup_right) hsub, hn, ?_⟩
            intro x hx
            rw [hs, List.mem_cons, hmem, Walk.support_cons, List.mem_cons] at hx
            tauto
      obtain ⟨s, t, q, h1, h2, h3⟩ := key _ (hC.rotate hw)
      rw [Walk.toSubgraph_rotate] at h1
      have h4 : ∀ x ∈ C.support, x ∉ W → x ∈ q.support := fun x hx hxW =>
        (h3 x ((Walk.mem_support_rotate_iff _ _ _).mpr hx)).resolve_left fun e => hxW (e ▸ hwW)
      exact along₂ q h1 (fun x hx => hn x fun e => h2 (e ▸ hx)) (h4 a ha haW) (h4 b hb hbW)
    · push Not at hw
      exact along₂ C le_rfl hw ha hb

/-- Step 1, an ear keeps the property. -/
lemma two_ear {H : G.Subgraph} [Finite V] (hH : Two H) {u v : V} {q : G.Walk u v}
    (hq : IsEar H q) : Two (H ⊔ q.toSubgraph) := by
  classical
  refine ⟨hH.1.trans (Set.ncard_le_ncard (by simp) (Set.toFinite _)), ?_⟩
  intro W hW
  -- each vertex outside of `W` is joined to a vertex of `H` outside of `W`
  have key : ∀ a ∈ (H ⊔ q.toSubgraph).verts, a ∉ W →
      ∃ h ∈ H.verts, h ∉ W ∧ Joined (H ⊔ q.toSubgraph).Adj Wᶜ a h := by
    intro a ha haW
    by_cases haH : a ∈ H.verts
    · exact ⟨a, haH, haW, .refl haW⟩
    have ha' : a ∈ q.support := by
      rw [Subgraph.verts_sup] at ha
      exact (Walk.mem_verts_toSubgraph _).mp (ha.resolve_left haH)
    have hs := q.take_spec ha'
    have hsub : (q.takeUntil a ha').toSubgraph ⊔ (q.dropUntil a ha').toSubgraph
        ≤ H ⊔ q.toSubgraph := by
      rw [← Walk.toSubgraph_append, hs]; exact le_sup_right
    by_cases h1 : ∀ x ∈ (q.takeUntil a ha').support, x ∈ Wᶜ
    · exact ⟨u, hq.left, h1 u (by simp),
        along₂ _ (le_sup_left.trans hsub) h1 (by simp) (by simp)⟩
    · push Not at h1
      obtain ⟨w, hw, hwW⟩ := h1
      have h2 : ∀ x ∈ (q.dropUntil a ha').support, x ∈ Wᶜ := by
        intro x hx hxW
        obtain rfl : x = w := hW hxW (not_not.mp hwW)
        have hp := hq.path
        rw [← hs] at hp
        have hxa : x ≠ a := fun e => haW (e ▸ hxW)
        exact hp.ne_of_mem_support_of_append hxa hw hx rfl
      exact ⟨v, hq.right, h2 v (by simp),
        along₂ _ (le_sup_right.trans hsub) h2 (by simp) (by simp)⟩
  intro a ha haW b hb hbW
  obtain ⟨h, hh, hhW, h1⟩ := key a ha haW
  obtain ⟨k, hk, hkW, h2⟩ := key b hb hbW
  exact (h1.trans ((hH.2 W hW h hh hhW k hk hkW).mono (fun _ _ e => Or.inl e) subset_rfl)).trans
    (h2.symm fun _ _ e => e.symm)

lemma two_built [Finite V] {c : V} {C : G.Walk c c} (hC : C.IsCycle) {H : G.Subgraph}
    (h : Built C H) : Two H := by
  induction h with
  | cycle => exact two_cycle hC
  | ear _ hq ih => exact two_ear ih hq

/-- Step 1. A graph with an ear decomposition is 2-connected. -/
lemma step1 [Finite V] {c : V} {C : G.Walk c c} (h : EarDecomposition C) : TwoConnected G := by
  obtain ⟨h3, hW⟩ := two_built h.1 h.2
  have hj : ∀ W : Set V, W.Subsingleton → ∀ a ∉ W, ∀ b ∉ W, Joined G.Adj Wᶜ a b :=
    fun W h a ha b hb => (hW W h a trivial ha b trivial hb).mono (fun _ _ e => e.adj_sub) subset_rfl
  have hc : 3 ≤ Nat.card V := by rwa [Subgraph.verts_top, Set.ncard_univ] at h3
  refine ⟨hc, connected_univ_iff.mpr ⟨⟨c⟩, fun a b => ?_⟩, fun w => connected_iff.mpr ⟨?_, ?_⟩⟩
  · exact (hj ∅ Set.subsingleton_empty a (by simp) b (by simp)).mono (fun _ _ e => e)
      (Set.subset_univ _)
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
    have := Set.ncard_univ V
    rw [← hne, Set.ncard_singleton] at this
    omega
  · exact fun a ha b hb => hj {w} Set.subsingleton_singleton a ha b hb

/-- Step 2. A 2-connected graph contains a cycle. -/
lemma step2 [Finite V] (h : TwoConnected G) : ∃ (c : V) (C : G.Walk c c), C.IsCycle := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨h3, hc, hv⟩ := h
  by_contra! hno
  have hT : G.IsTree := ⟨hc, fun c C hC => hno c C hC⟩
  rw [Nat.card_eq_fintype_card] at h3
  -- the sum of the degrees is `2n - 2 > n`
  have hE := hT.card_edgeFinset
  have hD := G.sum_degrees_eq_twice_card_edges
  obtain ⟨w, hw⟩ : ∃ w, 1 < G.degree w := by
    by_contra! hle
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => G.degree v) 1 (fun v _ => hle v)
    simp only [Finset.card_univ, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨u, hu, u', hu', hne⟩ := Finset.one_lt_card.mp hw
  rw [mem_neighborFinset] at hu hu'
  -- a path from `u` to `u'` without `w`
  obtain ⟨p, hp, hpw⟩ := ((connected_iff.mp (hv w)).2 u (by simpa using hu.ne')
    u' (by simpa using hu'.ne')).path
  have hq : (Walk.cons hu.symm (Walk.cons hu' .nil)).IsPath := by
    simp [Walk.cons_isPath_iff, hu.ne', hu'.ne, hne]
  have := congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨_, hq⟩)
  exact hpw w (by rw [show p = _ from this]; simp) rfl

/-- Step 3. In a 2-connected graph every cycle begins an ear decomposition. -/
lemma step3 [Finite V] (h : TwoConnected G) {c : V} {C : G.Walk c c} (hC : C.IsCycle) :
    EarDecomposition C := by
  classical
  refine ⟨hC, ?_⟩
  obtain ⟨H, hH, hmax⟩ := exists_max (Built C) (fun H => H.edgeSet.ncard) G.edgeSet.ncard
    (fun H _ => Set.ncard_le_ncard H.edgeSet_subset (Set.toFinite _)) ⟨_, .cycle⟩
  -- the largest subgraph has no ear
  have noear : ∀ {u v : V} (q : G.Walk u v), IsEar H q → False := by
    intro u v q hq
    refine (hmax _ (.ear hH hq)).not_gt (Set.ncard_lt_ncard ?_ (Set.toFinite _))
    rw [Subgraph.edgeSet_sup, Walk.edgeSet_toSubgraph]
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_union_left, fun he => ?_⟩
    cases q with
    | nil => exact hq.ne rfl
    | cons k p =>
      have hm : ∀ e ∈ (Walk.cons k p).edges, e ∈ H.edgeSet := fun e h => he ▸ Or.inr h
      exact hq.edges _ List.mem_cons_self (hm _ List.mem_cons_self)
  -- all edges of `G` between vertices of `H` are in `H`
  have hedge : ∀ x ∈ H.verts, ∀ y ∈ H.verts, G.Adj x y → H.Adj x y := by
    intro x hx y hy hxy
    by_contra hn
    exact noear hxy.toWalk ⟨.of_adj hxy, hxy.ne, hx, hy, by simp, by simpa using hn⟩
  have hTwo := two_built hC hH
  have hverts : ∀ z, z ∈ H.verts := by
    by_contra! hz
    obtain ⟨z, hz⟩ := hz
    obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (show H.verts.ncard ≠ 0 by have := hTwo.1; omega)
    obtain ⟨p⟩ := h.2.1.preconnected y z
    obtain ⟨d, -, hv, hw⟩ := p.exists_boundary_dart H.verts hy hz
    obtain ⟨⟨v, w⟩, hvw⟩ := d
    simp only at hv hw hvw
    -- another vertex of `H`
    obtain ⟨y', hy', hne⟩ := Set.exists_ne_of_one_lt_ncard (show 1 < H.verts.ncard by have := hTwo.1; omega) v
    obtain ⟨p, hp, hpv⟩ := ((connected_iff.mp (h.2.2 v)).2 w (by simpa using hvw.ne')
      y' (by simpa using hne)).path
    obtain ⟨u, hu, q, hq, hs, -, hfirst⟩ := first_meet p hp hy'
    have hvq : v ∉ q.support := fun hv => hpv v (hs hv) rfl
    refine noear (Walk.cons hvw q) ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hq, hvq⟩,
      fun e => hvq (e ▸ q.end_mem_support), hv, hu, ?_, ?_⟩
    · intro x hx h1 h2 hxH
      rcases List.mem_cons.mp (by simpa using hx) with rfl | hx
      · exact h1 rfl
      · exact h2 (hfirst x hx hxH)
    · intro e he heH
      rcases List.mem_cons.mp (by simpa using he) with rfl | he
      · exact hw (H.edge_vert (Subgraph.mem_edgeSet.mp heH).symm)
      · induction e with | _ x y =>
        have hxy := Subgraph.mem_edgeSet.mp heH
        have h1 := hfirst x (q.fst_mem_support_of_mem_edges he) (H.edge_vert hxy)
        have h2 := hfirst y (q.snd_mem_support_of_mem_edges he) (H.edge_vert hxy.symm)
        exact hxy.ne (h1.trans h2.symm)
  have : H = ⊤ := by
    ext x y
    · simp [hverts]
    · exact ⟨fun h => h.adj_sub, fun h => hedge x (hverts x) y (hverts y) h⟩
  exact this ▸ hH

/-- comb.minors.ears.proof. A finite graph is 2-connected if and only if it has an ear
decomposition, and in a 2-connected graph every cycle can be taken as `G₀`. -/
theorem ears [Finite V] (G : SimpleGraph V) :
    (TwoConnected G ↔ ∃ (c : V) (C : G.Walk c c), EarDecomposition C) ∧
    (TwoConnected G → ∀ (c : V) (C : G.Walk c c), C.IsCycle → EarDecomposition C) := by
  refine ⟨⟨fun h => ?_, fun ⟨_, _, h⟩ => step1 h⟩, fun h c C hC => step3 h hC⟩
  obtain ⟨c, C, hC⟩ := step2 h
  exact ⟨c, C, step3 h hC⟩

end Arche.Lessons.GraphMinors.Ears
