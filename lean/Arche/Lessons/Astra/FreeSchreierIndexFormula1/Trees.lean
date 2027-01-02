import Arche.Lessons.GroupProofs.FreeGraphs1.TreeTransversal

namespace Arche.Lessons.Astra.FreeSchreierIndexFormula1.Trees
open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.TreeTransversal
open Arche.Lessons.GroupProofs.FreeGraphs1.SchreierBasis

universe u v w
variable {X : Type u} {Δ : XGraph.{u,v,w} X} {v₀ : Δ.V}

lemma shortest (hc : Δ.Connected) (v₀ : Δ.V) :
    ∃ d : Δ.V → ℕ, d v₀ = 0 ∧
      (∀ z s, Δ.IsWalk v₀ s z → d z ≤ s.length) ∧
      ∀ z, z ≠ v₀ → ∃ p, Δ.to' p = z ∧ d z = d (Δ.from' p) + 1 := by
  classical
  have ex (z : Δ.V) : ∃ n, ∃ s, Δ.IsWalk v₀ s z ∧ s.length = n := by
    obtain ⟨s,h⟩ := hc v₀ z
    exact ⟨_,s,h,rfl⟩
  let d z := Nat.find (ex z)
  have low (z s) (h : Δ.IsWalk v₀ s z) : d z ≤ s.length := Nat.find_min' (ex z) ⟨s,h,rfl⟩
  refine ⟨d,Nat.eq_zero_of_le_zero (low v₀ [] rfl),low,?_⟩
  intro z hz
  obtain ⟨s,hs,ls⟩ := Nat.find_spec (ex z)
  change s.length = d z at ls
  have ne : s ≠ [] := by
    rintro rfl
    exact hz (show v₀ = z from hs).symm
  obtain ⟨t,p,rfl⟩ : ∃ t p, s = t ++ [p] := ⟨_,_,(List.dropLast_append_getLast ne).symm⟩
  obtain ⟨a,ht,hp⟩ := XGraph.isWalk_append.mp hs
  have ha : Δ.from' p = a := hp.1
  subst a
  obtain ⟨s,hw,l⟩ := Nat.find_spec (ex (Δ.from' p))
  change s.length = d (Δ.from' p) at l
  have h₁ := low _ _ ht
  have h₂ := low z (s ++ [p]) (XGraph.isWalk_append.mpr ⟨_,hw,hp⟩)
  simp only [List.length_append,List.length_singleton] at h₂ ls
  exact ⟨p,hp.2,by omega⟩

theorem exists_spanning (hc : Δ.Connected) (v₀ : Δ.V) :
    ∃ (Y : Set Δ.E) (h : IsSpanningTree Δ v₀ Y),
      ∀ z s, Δ.IsWalk v₀ s z → (h.walk z).length ≤ s.length := by
  classical
  obtain ⟨d,hd,low,par⟩ := shortest hc v₀
  choose p hp using par
  let Y : Set Δ.E := {e | ∃ z, ∃ h : z ≠ v₀, (p z h).1 = e}
  have last {z : Δ.V} {s : List (Δ.E × Bool)} (hs : Δ.IsWalk v₀ s z) (hr : IsReduced s)
      (hy : ∀ q ∈ s, q.1 ∈ Y) :
      (s = [] ∧ z = v₀) ∨ ∃ h : z ≠ v₀, ∃ t, s = t ++ [p z h] := by
    induction s using List.reverseRecOn generalizing z with
    | nil => exact .inl ⟨rfl,(show v₀ = z from hs).symm⟩
    | append_singleton t q ih =>
      obtain ⟨a,ht,hq⟩ := XGraph.isWalk_append.mp hs
      obtain ⟨b,hb,hbq⟩ := hy q (by simp)
      have ha : Δ.from' q = a := hq.1
      have hz : Δ.to' q = z := hq.2
      by_cases e : q.2 = (p b hb).2
      · have eq : q = p b hb := Prod.ext hbq.symm e
        rw [eq,(hp b hb).1] at hz
        subst z
        exact .inr ⟨hb,t,by rw [eq]⟩
      have eq : q = bar (p b hb) := Prod.ext hbq.symm (by
        change q.2 = !(p b hb).2
        revert e
        cases q.2 <;> cases (p b hb).2 <;> simp)
      rw [eq,from_bar,(hp b hb).1] at ha
      subst a
      obtain ⟨ht',_,hbnd⟩ := isReduced_append.mp hr
      rcases ih ht ht' (fun r h => hy r (List.mem_append_left _ h)) with ⟨_,e⟩|⟨_,u,rfl⟩
      · exact (hb e).elim
      · exact (hbnd (p b hb) (by simp) q (by simp) eq).elim
  have paths (z : Δ.V) : ∃! s,
      Δ.IsWalk v₀ s z ∧ IsReduced s ∧ ∀ q ∈ s, q.1 ∈ Y := by
    induction z using WellFounded.induction (measure d).wf with
    | h z ih =>
      by_cases h : z = v₀
      · subst z
        refine ⟨[],⟨rfl,IsReduced.nil,by simp⟩,fun s hs => ?_⟩
        exact (last hs.1 hs.2.1 hs.2.2).elim And.left fun x => (x.choose rfl).elim
      obtain ⟨hz,hstep⟩ := hp z h
      obtain ⟨s,⟨hw,hr,hy⟩,uniq⟩ := ih (Δ.from' (p z h)) (show d _ < d z by omega)
      refine ⟨s ++ [p z h],⟨XGraph.isWalk_append.mpr ⟨_,hw,rfl,hz⟩,?_,?_⟩,?_⟩
      · refine isReduced_append.mpr ⟨hr,IsReduced.singleton,?_⟩
        intro a ha b hb eq
        obtain rfl : p z h = b := by simpa using hb
        rcases last hw hr hy with ⟨rfl,_⟩ | ⟨k,t,rfl⟩
        · simp at ha
        · obtain rfl : p (Δ.from' (p z h)) k = a := by simpa using ha
          have hd' := (hp _ k).2
          have back := congrArg Δ.to' eq
          rw [hz,to_bar] at back
          rw [← back] at hd'
          omega
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hy q hq
        · exact List.mem_singleton.mp hq ▸ (show (p z h).1 ∈ Y from ⟨z,h,rfl⟩)
      · rintro t ⟨ht,hrt,hyt⟩
        rcases last ht hrt hyt with ⟨_,e⟩ | ⟨_,t,rfl⟩
        · exact (h e).elim
        obtain ⟨b,hb,hq⟩ := XGraph.isWalk_append.mp ht
        have he : Δ.from' (p z h) = b := hq.1
        subst b
        rw [uniq t ⟨hb,(isReduced_append.mp hrt).1,fun q hq => hyt q (List.mem_append_left _ hq)⟩]
  have tree : IsSpanningTree Δ v₀ Y := paths
  have dist (z : Δ.V) : (tree.walk z).length = d z := by
    induction z using WellFounded.induction (measure d).wf with
    | h z ih =>
      rcases last (tree.isWalk z) (tree.reduced z) (tree.inside z) with ⟨e,rfl⟩|⟨h,t,e⟩
      · rw [e,hd]; rfl
      obtain ⟨a,ha,hq⟩ := tree.walk_prefix e
      have he : Δ.from' (p z h) = a := hq.1
      subst a
      have hstep := (hp z h).2
      rw [e,List.length_append,ha,ih _ (show d (Δ.from' (p z h)) < d z by omega),hstep]
      rfl
  exact ⟨Y,tree,fun z s hs => (dist z).trans_le (low z s hs)⟩

variable {H : Subgroup (FreeGroup X)} {r : Cosets H → FreeGroup X}

theorem tree_rep {Y : Set (cosetGraph H).E}
    (h : IsSpanningTree (cosetGraph H) (coset H 1) Y) :
    IsSchreier H (fun c => mk (treeLabel h c)) where
  mem c := by
    have e := walk_end H (h.isWalk c)
    rw [move_coset,one_mul] at e
    exact e.symm
  pre c l l' hl hc := by
    have e : (cosetGraph H).label (h.walk c) = l ++ l' :=
      eq_of_mk (treeLabel_reduced (cosetGraph_folded H) h c) hl hc
    obtain ⟨s,t,hs,rfl,_⟩ := List.map_eq_append_iff.mp e
    obtain ⟨a,rfl,_⟩ := h.walk_prefix hs
    exact ⟨a,rfl⟩

theorem exists_rep (H : Subgroup (FreeGroup X)) : ∃ r, IsSchreier H r := by
  obtain ⟨_,h,_⟩ := exists_spanning
    (Arche.Lessons.GroupProofs.FreeGraphs1.CosetGraph.cosetGraph_connected H) (coset H 1)
  exact ⟨_,tree_rep h⟩

lemma inside_iff (hr : IsSchreier H r) {c : Cosets H} {s : List ((cosetGraph H).E × Bool)}
    (hw : (cosetGraph H).IsWalk (coset H 1) s c) (hs : IsReduced s) :
    (∀ p ∈ s, r p.1.1 * of p.1.2 ∈ Set.range r) ↔
      mk ((cosetGraph H).label s) = r c := by
  induction s using List.reverseRecOn generalizing c with
  | nil =>
    obtain rfl : coset H 1 = c := hw
    exact ⟨fun _ => hr.rep_one.symm,by simp⟩
  | append_singleton t p ih =>
    obtain ⟨a,ht,hp⟩ := XGraph.isWalk_append.mp hw
    have ha : (cosetGraph H).from' p = a := hp.1
    have hc : (cosetGraph H).to' p = c := hp.2
    subst a c
    have step : r p.1.1 * of p.1.2 ∈ Set.range r ↔
        r ((cosetGraph H).from' p) * mk ((cosetGraph H).label [p]) =
          r ((cosetGraph H).to' p) := by
      obtain ⟨⟨a,x⟩,b⟩ := p
      have e : r a * of x ∈ Set.range r ↔ r a * of x = r (move H (of x) a) := by
        rw [hr.move_rep]
        exact ⟨fun h => (hr.rep_of_mem h).symm,fun h => ⟨_,h.symm⟩⟩
      cases b
      · change _ ↔ r (move H (of x) a) * mk [(x,false)] = r a
        rw [mk_eq_inv_of,mul_inv_eq_iff_eq_mul,eq_comm]
        exact e
      · exact e
    have red := XGraph.label_reduced (cosetGraph_folded H) hw hs
    rw [XGraph.label_append] at red ⊢
    rw [List.forall_mem_append,List.forall_mem_singleton,ih ht (isReduced_append.mp hs).1,step]
    constructor
    · rintro ⟨e,h⟩
      rw [← mul_mk,e,h]
    · intro he
      have mem := hr.pre _ _ _ red he.symm
      have h := walk_end H ht
      rw [move_coset,one_mul] at h
      have e := hr.rep_of_mem mem
      rw [← h] at e
      rw [← mul_mk,← e] at he
      exact ⟨e.symm,he⟩

theorem from_rep_explicit (hr : IsSchreier H r) :
    ∃ h : IsSpanningTree (cosetGraph H) (coset H 1)
      {e | r e.1 * of e.2 ∈ Set.range r}, ∀ c, mk (treeLabel h c) = r c := by
  classical
  have h : IsSpanningTree (cosetGraph H) (coset H 1) {e | r e.1 * of e.2 ∈ Set.range r} := by
    intro c
    change Cosets H at c
    obtain ⟨s,hs,ls⟩ := exists_walk H (r c).toWord (coset H 1)
    erw [mk_toWord,move_coset,one_mul,hr.mem c] at hs
    have rs := XGraph.reduced_of_label (Δ := cosetGraph H) (s := s)
      (by rw [ls]; exact isReduced_toWord)
    have val : mk ((cosetGraph H).label s) = r c := by rw [ls,mk_toWord]
    refine ⟨s,⟨hs,rs,(inside_iff hr hs rs).mpr val⟩,?_⟩
    rintro t ⟨ht,rt,hyt⟩
    exact eq_of_mk rt rs (XGraph.mk_eq_of_label (cosetGraph_folded H) ht hs
      (((inside_iff hr ht rt).mp hyt).trans val.symm))
  exact ⟨h,fun c => (inside_iff hr (h.isWalk c) (h.reduced c)).mp (h.inside c)⟩

theorem from_rep (hr : IsSchreier H r) :
    ∃! Y : Set (cosetGraph H).E, ∃ h : IsSpanningTree (cosetGraph H) (coset H 1) Y,
      ∀ c, mk (treeLabel h c) = r c := by
  obtain ⟨Y,hY⟩ := from_rep_explicit hr
  refine ⟨_,⟨Y,hY⟩,?_⟩
  rintro Z ⟨h,hh⟩
  have eq (z : (cosetGraph H).V) : h.walk z = Y.walk z :=
    XGraph.walk_unique (cosetGraph_folded H) (h.isWalk z) (Y.isWalk z)
      (eq_of_mk (treeLabel_reduced (cosetGraph_folded H) h z)
        (treeLabel_reduced (cosetGraph_folded H) Y z) ((hh z).trans (hY z).symm))
  ext e
  constructor
  · intro he
    rcases h.step_cases (p := (e,true)) he with a|a <;> rw [eq] at a
    · exact Y.inside _ (e,true) (by rw [a]; simp)
    · exact Y.inside _ (e,false) (by rw [a]; simp [bar])
  · intro he
    rcases Y.step_cases (p := (e,true)) he with a|a <;> rw [← eq] at a
    · exact h.inside _ (e,true) (by rw [a]; simp)
    · exact h.inside _ (e,false) (by rw [a]; simp [bar])

variable {Y : Set Δ.E}

/-- Retain the actual bijection of the card_add_one construction, even on infinite graphs. -/
lemma last_bijection (h : IsSpanningTree Δ v₀ Y) :
    ∃ f : {z // z ≠ v₀} ≃ Y, ∀ z, ∃ p : Δ.E × Bool, p.1 = (f z).1 ∧ Δ.to' p = z.1 ∧
      h.walk z.1 = h.walk (Δ.from' p) ++ [p] := by
  have hne (z : {z // z ≠ v₀}) : h.walk z.1 ≠ [] := fun h0 => by
    have := h.isWalk z.1
    rw [h0] at this
    exact z.2 (show v₀ = z.1 from this).symm
  let f : {z // z ≠ v₀} → Y := fun z =>
    ⟨((h.walk z.1).getLast (hne z)).1, h.inside _ _ (List.getLast_mem _)⟩
  -- the last step of a tree walk
  have hlast (z : {z // z ≠ v₀}) : ∃ p : Δ.E × Bool, p.1 = (f z).1 ∧ Δ.to' p = z.1 ∧
      h.walk z.1 = h.walk (Δ.from' p) ++ [p] := by
    have h1 := (List.dropLast_append_getLast (hne z)).symm
    obtain ⟨m, h2, h3⟩ := h.walk_prefix h1
    refine ⟨(h.walk z.1).getLast (hne z), rfl, h3.2, ?_⟩
    rw [h3.1, ← h2]
    exact h1
  have hf : Function.Bijective f := by
    constructor
    · intro z z' hzz
      obtain ⟨p, h1, h2, h3⟩ := hlast z
      obtain ⟨q, h4, h5, h6⟩ := hlast z'
      have h7 : p.1 = q.1 := h1.trans ((congrArg Subtype.val hzz).trans h4.symm)
      by_cases h8 : p.2 = q.2
      · exact Subtype.ext (h2.symm.trans ((congrArg Δ.to' (Prod.ext h7 h8)).trans h5))
      · exfalso
        have h9 : q = bar p := Prod.ext h7.symm (by
          change q.2 = !p.2
          revert h8
          cases p.2 <;> cases q.2 <;> simp)
        rw [h9, from_bar, h2] at h6
        rw [h9, to_bar] at h5
        rw [h5] at h3
        have := congrArg List.length h3
        rw [h6] at this
        simp at this
    · rintro ⟨e, he⟩
      have key (p : Δ.E × Bool) (hp : p.1 = e)
          (hw : h.walk (Δ.to' p) = h.walk (Δ.from' p) ++ [p]) : ∃ z, f z = ⟨e, he⟩ := by
        have hz : Δ.to' p ≠ v₀ := fun h0 => by
          rw [h0, h.walk_base] at hw
          simp at hw
        refine ⟨⟨_, hz⟩, Subtype.ext ?_⟩
        change ((h.walk (Δ.to' p)).getLast _).1 = e
        simp only [hw, List.getLast_append_singleton, hp]
      rcases h.step_cases (p := (e, true)) he with h1 | h1
      · exact key _ rfl h1
      · exact key (e, false) rfl h1
  exact ⟨Equiv.ofBijective f hf,hlast⟩

lemma alternatives (h : IsSpanningTree Δ v₀ Y) (e : Δ.E) (he : e ∈ Y) :
    Δ.start e ≠ Δ.stop e ∧
    ((h.walk (Δ.stop e) = h.walk (Δ.start e) ++ [(e,true)]) ↔
      ¬ (h.walk (Δ.start e) = h.walk (Δ.stop e) ++ [(e,false)])) := by
  have cases' : h.walk (Δ.stop e) = h.walk (Δ.start e) ++ [(e,true)] ∨
      h.walk (Δ.start e) = h.walk (Δ.stop e) ++ [(e,false)] := h.step_cases (p := (e,true)) he
  constructor
  · intro eq
    rw [eq] at cases'
    rcases cases' with h|h <;> simpa using congrArg List.length h
  · refine ⟨fun a b => ?_,fun hn => cases'.resolve_right hn⟩
    rw [b] at a
    simpa using congrArg List.length a

lemma folded (hf : Δ.Folded) (h : IsSpanningTree Δ v₀ Y) :
    (∀ z, IsReduced (treeLabel h z)) ∧ Function.Injective (treeLabel h) ∧
      (∀ z l t, treeLabel h z = l ++ t → l ∈ Set.range (treeLabel h)) := by
  refine ⟨treeLabel_reduced hf h,?_,?_⟩
  · intro z z' e
    have eq := XGraph.walk_unique hf (h.isWalk z) (h.isWalk z') e
    exact end_unique (h.isWalk z) (eq.symm ▸ h.isWalk z')
  · intro z l t e
    obtain ⟨s,s',hs,rfl,_⟩ := List.map_eq_append_iff.mp e
    obtain ⟨a,rfl,_⟩ := h.walk_prefix hs
    exact ⟨a,rfl⟩

/-- The subgraph with all vertices and just the edges in S. -/
def restrictEdges (Δ : XGraph.{u,v,w} X) (S : Set Δ.E) : XGraph.{u,v,w} X where
  V := Δ.V
  E := S
  start e := Δ.start e.1
  stop e := Δ.stop e.1
  lab e := Δ.lab e.1

lemma ambient {S : Set Δ.E} {Z : Set S}
    (h : IsSpanningTree (restrictEdges Δ S) v₀ Z) :
    IsSpanningTree Δ v₀ (Subtype.val '' Z) := by
  let f : S × Bool → Δ.E × Bool := fun p => (p.1.val,p.2)
  have read (a b : Δ.V) (s : List (S × Bool)) :
      Δ.IsWalk a (s.map f) b ↔ (restrictEdges Δ S).IsWalk a s b := by
    induction s generalizing a with
    | nil => exact Iff.rfl
    | cons p t ih =>
      rw [List.map_cons]
      cases p with
      | mk e c => cases c <;> exact and_congr Iff.rfl (ih _)
  have red (s : List (S × Bool)) : IsReduced (s.map f) ↔ IsReduced s :=
    (List.isChain_map _).trans ⟨fun h => h.imp fun _ _ he eq => he (congrArg Subtype.val eq),
      fun h => h.imp fun _ _ he eq => he (Subtype.ext eq)⟩
  intro z
  refine ⟨(h.walk z).map f,⟨(read _ _ _).mpr (h.isWalk z),(red _).mpr (h.reduced z),?_⟩,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨_,h.inside z q hq,rfl⟩
  · rintro s ⟨hw,hr,hy⟩
    obtain ⟨t,rfl,ht⟩ : ∃ t : List (S × Bool), t.map f = s ∧ ∀ p ∈ t, p.1 ∈ Z := by
      clear hw hr
      induction s with
      | nil => exact ⟨[],rfl,by simp⟩
      | cons q s ih =>
        obtain ⟨e,he,hq⟩ := hy q (by simp)
        obtain ⟨t,rfl,ht⟩ := ih fun p hp => hy p (List.mem_cons_of_mem _ hp)
        exact ⟨(e,q.2)::t,congrArg (· :: t.map f) (Prod.ext hq rfl),List.forall_mem_cons.mpr ⟨he,ht⟩⟩
    rw [h.eq_walk ((read _ _ _).mp hw) ((red _).mp hr) ht]

theorem certificate (hc : Δ.Connected) (v₀ : Δ.V) (H : Subgroup (FreeGroup X)) :
    (∃ (Y : Set Δ.E) (h : IsSpanningTree Δ v₀ Y),
      ∀ z s, Δ.IsWalk v₀ s z → (h.walk z).length ≤ s.length) ∧
    (∀ Y (h : IsSpanningTree Δ v₀ Y),
      h.walk v₀ = [] ∧
      (∀ e ∈ Y, Δ.start e ≠ Δ.stop e ∧
        ((h.walk (Δ.stop e) = h.walk (Δ.start e) ++ [(e,true)]) ↔
          ¬ (h.walk (Δ.start e) = h.walk (Δ.stop e) ++ [(e,false)]))) ∧
      (∃ f : {z // z ≠ v₀} ≃ Y, ∀ z, ∃ p : Δ.E × Bool, p.1 = (f z).1 ∧ Δ.to' p = z.1 ∧
        h.walk z.1 = h.walk (Δ.from' p) ++ [p]) ∧
      (∀ [Finite Δ.V], Nat.card Y + 1 = Nat.card Δ.V) ∧
      (Δ.Folded → (∀ z, IsReduced (treeLabel h z)) ∧ Function.Injective (treeLabel h) ∧
        ∀ z l t, treeLabel h z = l ++ t → l ∈ Set.range (treeLabel h))) ∧
    (∀ Y (h : IsSpanningTree (cosetGraph H) (coset H 1) Y),
      IsSchreier H (fun c => mk (treeLabel h c))) ∧
    (∀ r, IsSchreier H r →
      ∃! Y : Set (cosetGraph H).E, ∃ h : IsSpanningTree (cosetGraph H) (coset H 1) Y,
        ∀ c, mk (treeLabel h c) = r c) ∧
    (∀ (S : Set Δ.E) (Z : Set S), IsSpanningTree (restrictEdges Δ S) v₀ Z →
      IsSpanningTree Δ v₀ (Subtype.val '' Z)) :=
  ⟨exists_spanning hc v₀,fun _ h => ⟨h.walk_base,alternatives h,last_bijection h,
    h.card_add_one,fun hf => folded hf h⟩,fun _ h => tree_rep h,fun _ hr => from_rep hr,
    fun _ _ h => ambient h⟩

end Arche.Lessons.Astra.FreeSchreierIndexFormula1.Trees
