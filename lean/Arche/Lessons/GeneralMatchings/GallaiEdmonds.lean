import Arche.Lessons.GeneralMatchings.Exchange
import Arche.Lessons.GeneralMatchings.Gallai

/-!
The structure theorem of Gallai and Edmonds. The graph `G - a` is treated as the graph `G[U]` on
the set `U` of the other vertices, so the three sets are first defined for each `G[U]`.
-/

namespace Arche.Lessons.GeneralMatchings.GallaiEdmonds
open SimpleGraph Shared Exchange

variable {V : Type*} [Finite V] {G M N : SimpleGraph V} {U W K T : Set V} {a u v : V}

/-- The vertices of `G[U]` that some maximum matching of `G[U]` misses. -/
def D (G : SimpleGraph V) (U : Set V) : Set V := {x ∈ U | ∃ M, IsMaximum (on G U) M ∧ ¬ Covers M x}

/-- The vertices of `G[U]` outside `D` with a neighbour in `D`. -/
def A (G : SimpleGraph V) (U : Set V) : Set V := {x ∈ U | x ∉ D G U ∧ ∃ y ∈ D G U, G.Adj x y}

/-- The other vertices of `G[U]`. -/
def C (G : SimpleGraph V) (U : Set V) : Set V := U \ (D G U ∪ A G U)

/-! ### Step 1 -/

omit [Finite V] in
lemma covers_of_notMem_D (hM : IsMaximum (on G U) M) (hu : u ∈ U) (h : u ∉ D G U) : Covers M u :=
  by_contra fun hc => h ⟨hu, M, hM, hc⟩

lemma nu_remove_A (ha : a ∈ A G U) : nu (on G (U \ {a})) + 1 = nu (on G U) :=
  nu_remove fun _ hM => covers_of_notMem_D hM ha.1 ha.2.1

/-- The main point: after the removal of `a` no new vertex can be missed. -/
lemma D_remove_subset (ha : a ∈ A G U) : D G (U \ {a}) ⊆ D G U := by
  rintro u ⟨hu, N, hN, hNu⟩
  by_contra huD
  obtain ⟨haU, haD, w, ⟨hwU, M, hM, hMw⟩, haw⟩ := ha
  have hν := nu_remove_A (G := G) ⟨haU, haD, w, ⟨hwU, M, hM, hMw⟩, haw⟩
  have hNa : ¬ Covers N a := fun h => (hN.1.covers_mem h).2 rfl
  have hN1 : IsMatching (on G U) N :=
    ⟨fun x y h => ⟨(hN.1.le h).1, (hN.1.le h).2.1.1, (hN.1.le h).2.2.1⟩, hN.1.unique⟩
  have hMu : Covers M u := covers_of_notMem_D hM hu.1 huD
  have hMa : Covers M a := covers_of_notMem_D hM haU haD
  have sM := (isMaximum_iff.1 hM).2
  have sN := (isMaximum_iff.1 hN).2
  -- The component `K` of `u` is a path from `u` to a vertex `y`.
  let K := (symmDiff M N).connectedComponentMk u
  have huK : u ∈ K.supp := rfl
  obtain ⟨y, hy, hyu, hyc, hrest⟩ := other_end hM.1 hN1 (fun h => hNu (h.1 hMu)) K huK
  have hc : Closed (symmDiff M N) K.supp := fun x y h hx =>
    (ConnectedComponent.sound h.reachable.symm).trans hx
  have hc' : Closed (symmDiff N M) K.supp := by rwa [symmDiff_comm]
  have hK := Set.ncard_sdiff_singleton_add_one huK
  by_cases hyN : Covers N y
  · -- The last edge is in `N`. Then `M △ E_K` is a maximum matching that misses `u`.
    have hyM : ¬ Covers M y := fun h => hyc ⟨fun _ => hyN, fun _ => h⟩
    have e1 : {x ∈ K.supp | Covers M x} = K.supp \ {y} := by
      ext x
      refine and_congr_right fun hx => ⟨fun h (e : x = y) => hyM (e ▸ h), fun h => ?_⟩
      by_cases hxu : x = u
      exacts [hxu ▸ hMu, (hrest x hx hxu h).1]
    have e2 : {x ∈ K.supp | Covers N x} = K.supp \ {u} := by
      ext x
      refine and_congr_right fun hx => ⟨fun h (e : x = u) => hNu (e ▸ h), fun h => ?_⟩
      by_cases hxy : x = y
      exacts [hxy ▸ hyN, (hrest x hx h hxy).2]
    have s := swap_size hM.1 hN1 hc
    have hK' := Set.ncard_sdiff_singleton_add_one hy
    rw [e1, e2] at s
    refine huD ⟨hu.1, swap M N K.supp, isMaximum_iff.2 ⟨swap_matching hM.1 hN1 hc, by omega⟩, ?_⟩
    rw [swap_covers hc]; tauto
  have hyM : Covers M y := by_contra fun h => hyc ⟨fun h' => (h h').elim, fun h' => (hyN h').elim⟩
  -- The last edge is in `M`. Then `M` covers all vertices of `K`, and `N` all except `u` and `y`.
  have cM : ∀ x ∈ K.supp, Covers M x := fun x hx => by
    by_cases hxu : x = u
    · exact hxu ▸ hMu
    by_cases hxy : x = y
    exacts [hxy ▸ hyM, (hrest x hx hxu hxy).1]
  have e1 : {x ∈ K.supp | Covers M x} = K.supp := Set.ext fun x => ⟨And.left, fun h => ⟨h, cM x h⟩⟩
  have e2 : {x ∈ K.supp | Covers N x} = (K.supp \ {u}) \ {y} := by
    ext x
    constructor
    · exact fun h => ⟨⟨h.1, fun e : x = u => hNu (e ▸ h.2)⟩, fun e : x = y => hyN (e ▸ h.2)⟩
    · exact fun h => ⟨h.1.1, (hrest x h.1.1 h.1.2 h.2).2⟩
  have hK' := Set.ncard_sdiff_singleton_add_one (show y ∈ K.supp \ {u} from ⟨hy, hyu⟩)
  by_cases hya : y = a
  · -- The last vertex is `a`. Then `M △ E_K` misses `u`, `a` and `w`, and `aw` can be added.
    subst hya
    have hwK : w ∉ K.supp := fun h => hMw (cM w h)
    have hm := swap_matching hM.1 hN1 hc
    have c1 : ¬ Covers (swap M N K.supp) y := by rw [swap_covers hc]; tauto
    have c2 : ¬ Covers (swap M N K.supp) w := by rw [swap_covers hc]; tauto
    have hadj : (on G U).Adj y w := ⟨haw, haU, hwU⟩
    have s := swap_size hM.1 hN1 hc
    rw [e1, e2] at s
    have s' := size_add_edge hm hadj c1 c2
    obtain ⟨h1, h2⟩ := add_edge hm hadj c1 c2
    refine huD ⟨hu.1, _, isMaximum_iff.2 ⟨h1, by omega⟩, ?_⟩
    rw [h2, swap_covers hc]
    rintro ((h | h) | h | h)
    exacts [hNu h.2, h.1 huK, hyu h.symm, hwK (h ▸ huK)]
  · -- The last vertex is not `a`. Then `N △ E_K` is too large a matching of `G - a`.
    have haK : a ∉ K.supp := fun h => hNa (hrest a h (fun e => hu.2 e.symm) fun e => hya e.symm).2
    have hm := swap_matching hN1 hM.1 hc'
    have s := swap_size hN1 hM.1 hc'
    rw [e1, e2] at s
    have hm' : IsMatching (on G (U \ {a})) (swap N M K.supp) := by
      refine hm.ofOn.toOn fun x hx => ⟨hm.covers_mem hx, fun e : x = a => ?_⟩
      rw [e, swap_covers hc'] at hx
      tauto
    have := size_le_nu hm'
    omega

lemma D_remove (ha : a ∈ A G U) : D G (U \ {a}) = D G U := by
  refine (D_remove_subset ha).antisymm ?_
  rintro u ⟨hu, M, hM, hMu⟩
  obtain ⟨b, hb⟩ := covers_of_notMem_D hM ha.1 ha.2.1
  have hν := nu_remove_A ha
  have hua : u ≠ a := fun e => ha.2.1 (e ▸ ⟨hu, M, hM, hMu⟩)
  have h1 : IsMatching (on G (U \ {a})) (drop M a b) :=
    (drop_matching hM.1).ofOn.toOn fun x hx => by
      have := (drop_covers hM.1 hb).1 hx
      exact ⟨hM.1.covers_mem this.1, this.2.1⟩
  have h2 := drop_size hM.1 hb
  have h3 := (isMaximum_iff.1 hM).2
  exact ⟨⟨hu, hua⟩, _, isMaximum_iff.2 ⟨h1, by omega⟩, fun h => hMu ((drop_covers hM.1 hb).1 h).1⟩

/-- **Step 1.** The removal of one vertex of `A`. -/
theorem remove_one (ha : a ∈ A G U) : nu (on G (U \ {a})) + 1 = nu (on G U) ∧
    D G (U \ {a}) = D G U ∧ A G (U \ {a}) = A G U \ {a} ∧ C G (U \ {a}) = C G U := by
  have hA : A G (U \ {a}) = A G U \ {a} := by
    ext x
    simp only [A, D_remove ha, Set.mem_ofPred_eq, Set.mem_sdiff]
    tauto
  refine ⟨nu_remove_A ha, D_remove ha, hA, ?_⟩
  ext x
  have : x = a → x ∈ A G U := fun e => e ▸ ha
  simp only [C, hA, D_remove ha, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
  tauto

/-! ### Step 2 -/

/-- **Step 2.** The removal of all vertices of `A`, one after the other. -/
theorem remove_all (G : SimpleGraph V) (U : Set V) :
    nu (on G (U \ A G U)) + (A G U).ncard = nu (on G U) ∧
    D G (U \ A G U) = D G U ∧ A G (U \ A G U) = ∅ ∧ C G (U \ A G U) = C G U := by
  induction hn : (A G U).ncard generalizing U with
  | zero =>
    rw [Set.ncard_eq_zero] at hn
    simp [hn]
  | succ n ih =>
    obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (s := A G U) (by omega)
    obtain ⟨h1, h2, h3, h4⟩ := remove_one ha
    have h5 := Set.ncard_sdiff_singleton_add_one ha
    have h6 := ih (U \ {a}) (by rw [h3]; omega)
    have h7 : (U \ {a}) \ A G (U \ {a}) = U \ A G U := by
      rw [h3]; ext x
      have : x = a → x ∈ A G U := fun e => e ▸ ha
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]; tauto
    rw [h7, h2, h4] at h6
    exact ⟨by omega, h6.2⟩

/-! ### Step 3: a graph `G[W]` in which `A` is empty -/

section Empty
variable (hA : A G W = ∅)
include hA

omit [Finite V] in
/-- There are no edges between `D` and `C`. -/
lemma closed_D : Closed (on G W) (D G W) := fun x y h hx => by_contra fun hy =>
  Set.notMem_empty y (hA ▸ (⟨h.2.2, hy, x, hx, h.1.symm⟩ : y ∈ A G W))

omit [Finite V] in
lemma mem_C {x : V} : x ∈ C G W ↔ x ∈ W ∧ x ∉ D G W := by simp [C, hA]

omit [Finite V] in
lemma closed_C : Closed (on G W) (C G W) := fun x y h hx => by
  rw [mem_C hA] at hx ⊢
  exact ⟨h.2.2, fun hy => hx.2 (closed_D hA h.symm hy)⟩

omit [Finite V] in
/-- A maximum matching contains a perfect matching of `G[C]`. -/
lemma perfect_C (hM : IsMaximum (on G W) M) {x : V} (hx : x ∈ C G W) : ∃ y ∈ C G W, M.Adj x y := by
  obtain ⟨y, hy⟩ := covers_of_notMem_D hM ((mem_C hA).1 hx).1 ((mem_C hA).1 hx).2
  exact ⟨y, closed_C hA (hM.1.le hy) hx, hy⟩

omit [Finite V] in
lemma piece_D (hK : IsPiece G (D G W) K) : IsPiece G W K ∧ K ⊆ D G W := by
  have h : D G W = W ∩ D G W := 
    (Set.inter_eq_self_of_subset_right (fun x (h : x ∈ D G W) => h.1)).symm
  rw [h] at hK
  exact (isPiece_inter (closed_D hA)).1 hK

/-- In a component `K` of `G[D]` every vertex is missed by some maximum matching of `K`. So Gallai's
lemma applies. -/
lemma gallai_K (hK : IsPiece G (D G W) K) :
    (∀ v ∈ K, ∃ M, IsMaximum (on G K) M ∧ ¬ Covers M v) ∧
      ∀ M, IsMaximum (on G K) M → (missed M K).ncard = 1 := by
  obtain ⟨hKW, hKD⟩ := piece_D hA hK
  have h1 : ∀ v ∈ K, ∃ M, IsMaximum (on G K) M ∧ ¬ Covers M v := by
    intro v hv
    obtain ⟨-, M, hM, hMv⟩ := hKD hv
    exact ⟨_, local_max hM hKW.subset hKW.closed, fun ⟨y, h⟩ => hMv ⟨y, h.1⟩⟩
  have h2 : IsPiece G K K := by
    have := (isPiece_inter hKW.closed).2 ⟨hKW, le_rfl⟩
    rwa [Set.inter_eq_self_of_subset_right hKW.subset] at this
  exact ⟨h1, fun M hM => Gallai.missed_one (fun x hx y hy => h2.reachable hx hy) hK.nonempty h1 hM⟩

/-- A maximum matching misses exactly one vertex of `K`. -/
lemma one_missed (hM : IsMaximum (on G W) M) (hK : IsPiece G (D G W) K) :
    (missed M W ∩ K).ncard = 1 := by
  have h := (piece_D hA hK).1
  rw [← missed_local hM.1 h.subset h.closed]
  exact (gallai_K hA hK).2 _ (local_max hM h.subset h.closed)

/-- So it misses as many vertices as `G[D]` has components. -/
lemma missed_count (hM : IsMaximum (on G W) M) :
    (missed M W).ncard = {K | IsPiece G (D G W) K}.ncard := by
  rw [← sum_pieces G (U := D G W) (X := missed M W) fun x hx => ⟨hx.1, M, hM, hx.2⟩,
    Set.ncard_eq_toFinset_card _ (Set.toFinite _), Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun K hK => one_missed hA hM (by simpa using hK)

/-- The components of `G[D]` are odd and those of `G[C]` even. -/
lemma odd_iff : oddPieces G W = {K | IsPiece G (D G W) K} := by
  obtain ⟨M, hM, -⟩ := exists_maximum (on G W)
  have hDW : W ∩ D G W = D G W := Set.inter_eq_self_of_subset_right fun x h => h.1
  have count : ∀ K, IsPiece G W K → (missed M W ∩ K).ncard + 2 * size (on M K) = K.ncard := by
    intro K hK
    rw [← missed_local hM.1 hK.subset hK.closed]
    exact missed_add (hM.1.ofOn.restrict K)
  ext K
  constructor
  · rintro ⟨hK, ho⟩
    have h1 := count K hK
    have h2 : (missed M W ∩ K).Nonempty := by
      refine Set.nonempty_of_ncard_ne_zero fun h => ?_
      rw [Nat.odd_iff] at ho; omega
    obtain ⟨x, hx, hxK⟩ := h2
    have hxD : x ∈ D G W := ⟨hx.1, M, hM, hx.2⟩
    have := (isPiece_inter (closed_D hA)).2 ⟨hK, fun y hy =>
      reachable_closed (closed_D hA) hxD (hK.reachable hxK hy)⟩
    rwa [hDW] at this
  · intro hK
    have h1 := count K (piece_D hA hK).1
    rw [one_missed hA hM hK] at h1
    exact ⟨(piece_D hA hK).1, by rw [Nat.odd_iff]; omega⟩

end Empty

/-! ### Step 4 -/

/-- At most `|A|` edges have an end in `A`. If a maximum matching is restricted to `G - A`, it is a
maximum matching there, and it joins the vertices of `A` to vertices outside `A`. -/
theorem restrict_max (hM : IsMaximum (on G U) M) :
    IsMaximum (on G (U \ A G U)) (on M (U \ A G U)) ∧
      ∀ a ∈ A G U, ∃ y ∈ U \ A G U, M.Adj a y := by
  have hAU : A G U ⊆ U := fun x h => h.1
  have hM0 := hM.1.ofOn.restrict (U \ A G U)
  have hν := (remove_all G U).1
  have hsize := (isMaximum_iff.1 hM).2
  have h0 := size_le_nu hM0
  set E : Set (Sym2 V) := {e ∈ M.edgeSet | ∃ a ∈ A G U, a ∈ e} with hE
  have h1 : M.edgeSet ⊆ (on M (U \ A G U)).edgeSet ∪ E := by
    intro e he
    by_cases h : ∃ a ∈ A G U, a ∈ e
    · exact .inr ⟨he, h⟩
    · refine .inl ?_
      push Not at h
      induction e with
      | _ x y =>
        have h' := hM.1.le ((mem_edgeSet M).1 he)
        exact ⟨he, ⟨h'.2.1, fun hx => h x hx (by simp)⟩, ⟨h'.2.2, fun hy => h y hy (by simp)⟩⟩
  have h2 : size M ≤ size (on M (U \ A G U)) + E.ncard :=
    (Set.ncard_le_ncard h1).trans (Set.ncard_union_le _ _)
  -- Different edges have different ends in `A`.
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨isMaximum_iff.2 ⟨hM0, by
      have : (A G U).ncard = 0 := by rw [Set.eq_empty_of_isEmpty (A G U), Set.ncard_empty]
      have : E.ncard = 0 := by
        rw [Set.eq_empty_of_forall_notMem fun e (he : e ∈ E) => hV.elim he.2.choose, Set.ncard_empty]
      omega⟩, fun a => hV.elim a⟩
  have h3 : ∀ e ∈ E, ∃ a, a ∈ A G U ∧ a ∈ e := fun e he => he.2
  choose! f hfA hfe using h3
  have hinj : Set.InjOn f E := fun e he e' he' h =>
    (isMatching_iff_edges.1 hM.1).2 e he.1 e' he'.1 (f e) (hfe e he) (h ▸ hfe e' he')
  have h4 := hinj.ncard_image
  have h5 : f '' E ⊆ A G U := by rintro _ ⟨e, he, rfl⟩; exact hfA e he
  have h6 := Set.ncard_le_ncard h5
  -- So there are exactly `|A|` of them.
  have h7 : f '' E = A G U := Set.eq_of_subset_of_ncard_le h5 (by omega)
  refine ⟨isMaximum_iff.2 ⟨hM0, by omega⟩, fun a ha => ?_⟩
  obtain ⟨e, he, rfl⟩ := h7 ▸ ha
  obtain ⟨y, hy⟩ := hfe e he
  have hay : M.Adj (f e) y := (mem_edgeSet M).1 (hy ▸ he.1)
  refine ⟨y, ⟨(hM.1.le hay).2.2, fun hyA => ?_⟩, hay⟩
  obtain ⟨e', he', h⟩ := h7 ▸ hyA
  have : e' = e := (isMatching_iff_edges.1 hM.1).2 e' he'.1 e he.1 y (h ▸ hfe e' he')
    (hy ▸ Sym2.mem_mk_right _ _)
  rw [this] at h
  exact hay.ne h

/-- The partners of the vertices of `A` are the only missed vertices of their components. -/
lemma partner (hM : IsMaximum (on G U) M) (ha : a ∈ A G U) {y : V} (hy : M.Adj a y) :
    y ∈ D G U ∧ y ∈ missed (on M (U \ A G U)) (U \ A G U) := by
  obtain ⟨h1, h2⟩ := restrict_max hM
  obtain ⟨-, hD, -, -⟩ := remove_all G U
  obtain ⟨z, hz, haz⟩ := h2 a ha
  obtain rfl := hM.1.unique hy haz
  have h3 : ¬ Covers (on M (U \ A G U)) y := fun ⟨b, hb⟩ =>
    hb.2.2.2 (hM.1.unique hb.1 hy.symm ▸ ha)
  exact ⟨hD ▸ ⟨hz, _, h1, h3⟩, hz, h3⟩

lemma one_left (hM : IsMaximum (on G U) M) (hK : IsPiece G (D G U) K) :
    (missed (on M (U \ A G U)) (U \ A G U) ∩ K).ncard = 1 := by
  obtain ⟨-, hD, hA, -⟩ := remove_all G U
  exact one_missed hA (restrict_max hM).1 (hD.symm ▸ hK)

/-! ### Step 5 -/

/-- **Step 5.** There are edges from `T` to at least `|T| + 1` components of `G[D]`. -/
theorem more_components (hT : T ⊆ A G U) (hne : T.Nonempty) :
    T.ncard + 1 ≤ {K | IsPiece G (D G U) K ∧ ∃ t ∈ T, ∃ x ∈ K, G.Adj t x}.ncard := by
  by_contra! hlt
  obtain ⟨t, ht⟩ := hne
  obtain ⟨-, -, v, hvD, htv⟩ := hT ht
  obtain ⟨hvU, M, hM, hMv⟩ := id hvD
  -- `M` joins the vertices of `T` to different components, so to all that have edges to `T`.
  have h1 : ∀ t ∈ T, ∃ y, M.Adj t y := fun t ht =>
    covers_of_notMem_D hM (hT ht).1 (hT ht).2.1
  have : Nonempty V := ⟨v⟩
  choose! p hp using h1
  have hpD := fun t ht => partner hM (hT ht) (hp t ht)
  have hinj : Set.InjOn (fun t => piece G (D G U) (p t)) T := by
    intro s hs t ht e
    have hK := isPiece_piece (G := G) (hpD s hs).1
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.1 (one_left hM hK)
    have h2 : p s ∈ ({z} : Set V) := hz ▸ ⟨(hpD s hs).2, mem_piece⟩
    have h3 : p t ∈ ({z} : Set V) := hz ▸ ⟨(hpD t ht).2, by
      dsimp only at e; rw [e]; exact mem_piece⟩
    have h4 : p s = p t := h2.trans h3.symm
    exact hM.1.unique (hp s hs).symm (h4 ▸ (hp t ht).symm)
  have hsub : (fun t => piece G (D G U) (p t)) '' T ⊆
      {K | IsPiece G (D G U) K ∧ ∃ t ∈ T, ∃ x ∈ K, G.Adj t x} := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨isPiece_piece (hpD s hs).1, s, hs, p s, mem_piece, (hM.1.le (hp s hs)).1⟩
  have hall := Set.eq_of_subset_of_ncard_le hsub (by rw [hinj.ncard_image]; omega)
  -- The component of `v` is one of them, so its only missed vertex is covered by `M`.
  have hK := isPiece_piece (G := G) hvD
  obtain ⟨s, hs, e⟩ : piece G (D G U) v ∈ (fun t => piece G (D G U) (p t)) '' T :=
    hall ▸ ⟨hK, t, ht, v, mem_piece, htv⟩
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.1 (one_left hM hK)
  have h2 : p s ∈ ({z} : Set V) := hz ▸ ⟨(hpD s hs).2, by
    dsimp only at e; rw [← e]; exact mem_piece⟩
  have h3 : v ∈ ({z} : Set V) := hz ▸ ⟨⟨⟨hvU, fun h => h.2.1 hvD⟩, fun ⟨y, h⟩ => hMv ⟨y, h.1⟩⟩,
    mem_piece⟩
  have h4 : v = p s := h3.trans h2.symm
  exact hMv ⟨s, h4 ▸ (hp s hs).symm⟩

/-! ### The theorem -/

/-- The vertices that are missed by some maximum matching. -/
def setD (G : SimpleGraph V) : Set V := {x | ∃ M, IsMaximum G M ∧ ¬ Covers M x}

/-- The vertices outside `D` that have a neighbour in `D`. -/
def setA (G : SimpleGraph V) : Set V := {x | x ∉ setD G ∧ ∃ y ∈ setD G, G.Adj x y}

def setC (G : SimpleGraph V) : Set V := (setD G ∪ setA G)ᶜ

omit [Finite V] in
lemma sets_eq (G : SimpleGraph V) :
    D G Set.univ = setD G ∧ A G Set.univ = setA G ∧ C G Set.univ = setC G := by
  have h1 : D G Set.univ = setD G := by simp [D, setD, on_univ]
  have h2 : A G Set.univ = setA G := by simp [A, setA, h1]
  exact ⟨h1, h2, by rw [C, h1, h2, setC, Set.compl_eq_univ_sdiff]⟩

/-- **The theorem of Gallai and Edmonds**, `comb.matchings.gallai-edmonds`, by the proof
`comb.matchings.gallai-edmonds.proof`. The five parts are (a) to (e) of the statement. -/
theorem gallai_edmonds (G : SimpleGraph V) :
    (∀ K : (G.induce (setD G)).ConnectedComponent,
      FactorCritical ((G.induce (setD G)).induce K.supp)) ∧
    (∃ M, IsPerfect (G.induce (setC G)) M) ∧
    (∀ M, IsMaximum G M →
      IsPerfect (G.induce (setC G)) (M.induce (setC G)) ∧
      (∀ K : (G.induce (setD G)).ConnectedComponent,
        ∃! x : setD G, x ∈ K.supp ∧ ¬ ∃ y ∈ K.supp, M.Adj x y) ∧
      ∃ f : setA G → setD G, (∀ a : setA G, M.Adj a (f a)) ∧
        Function.Injective fun a => (G.induce (setD G)).connectedComponentMk (f a)) ∧
    ((deficiency G : ℤ) = Nat.card (G.induce (setD G)).ConnectedComponent - (setA G).ncard ∧
      (deficiency G : ℤ) = oddComp (G.induce (setA G)ᶜ) - (setA G).ncard) ∧
    ∀ T ⊆ setA G, T.Nonempty → T.ncard + 1 ≤
      {K : (G.induce (setD G)).ConnectedComponent | ∃ t ∈ T, ∃ x ∈ K.supp, G.Adj t x}.ncard := by
  obtain ⟨eD, eA, eC⟩ := sets_eq G
  obtain ⟨hν, hD, hA, hC⟩ := remove_all G Set.univ
  have bij := bij_pieces G (setD G)
  have key : ∀ M, IsMaximum G M → IsPerfect (G.induce (setC G)) (M.induce (setC G)) := by
    intro M hM
    have hM' : IsMaximum (on G Set.univ) M := by rwa [on_univ]
    refine ⟨matching_comap Subtype.val_injective hM.1, fun x => ?_⟩
    obtain ⟨y, hy, h⟩ := perfect_C hA (restrict_max hM').1 (x := x) (by rw [hC, eC]; exact x.2)
    rw [hC, eC] at hy
    exact ⟨⟨y, hy⟩, h.1⟩
  obtain ⟨M₀, hM₀, -⟩ := exists_maximum G
  refine ⟨fun K v => ?_, ⟨_, key M₀ hM₀⟩, fun M hM => ⟨key M hM, fun K => ?_, ?_⟩, ?_, ?_⟩
  · -- (a)
    have hK : IsPiece G (D G (Set.univ \ A G Set.univ)) (Subtype.val '' K.supp) := by
      rw [hD, eD]; exact bij.mapsTo trivial
    obtain ⟨h1, h2⟩ := gallai_K hA hK
    obtain ⟨M, hM, hMv⟩ := h1 v.1.1 ⟨v.1, v.2, rfl⟩
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.1 (h2 M hM)
    have hvz : v.1.1 = z := hz.subset ⟨⟨v.1, v.2, rfl⟩, hMv⟩
    refine ⟨_, perfect_comap (f := fun x : ({v}ᶜ : Set K.supp) => x.1.1.1)
      (fun x y h => Subtype.ext (Subtype.ext (Subtype.ext h))) hM.1.ofOn fun x => ⟨fun hx => ?_, ?_⟩⟩
    · obtain ⟨x, hx', rfl⟩ := hM.1.covers_mem hx
      exact ⟨⟨⟨x, hx'⟩, fun e => hMv (by rw [← show _ = v from e]; exact hx)⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      by_contra hx
      have : x.1.1.1 = z := hz.subset ⟨⟨x.1.1, x.1.2, rfl⟩, hx⟩
      exact x.2 (Subtype.ext (Subtype.ext (this.trans hvz.symm)))
  · -- (c), the components of `G[D]`
    have hM' : IsMaximum (on G Set.univ) M := by rwa [on_univ]
    have hK : IsPiece G (D G Set.univ) (Subtype.val '' K.supp) := by
      rw [eD]; exact bij.mapsTo trivial
    have hK0 := (piece_D hA (hD.symm ▸ hK)).1
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.1 (one_left hM' hK)
    rw [← missed_local (restrict_max hM').1.1 hK0.subset hK0.closed] at hz
    have h1 : ∀ x : setD G, (x ∈ K.supp ∧ ¬ ∃ y ∈ K.supp, M.Adj x y) ↔ x.1 = z := by
      intro x
      have h2 := Set.ext_iff.1 hz x.1
      rw [Set.mem_singleton_iff] at h2
      rw [← h2]
      refine and_congr ⟨fun h => ⟨x, h, rfl⟩, ?_⟩ (not_congr ⟨?_, ?_⟩)
      · rintro ⟨y, hy, e⟩; exact Subtype.ext e ▸ hy
      · rintro ⟨y, hy, h⟩
        have hx : x ∈ K.supp := K.mem_supp_of_adj_mem_supp hy
          (show (G.induce (setD G)).Adj y x from (hM.1.le h).symm)
        exact ⟨y, ⟨h, hK0.subset ⟨x, hx, rfl⟩, hK0.subset ⟨y, hy, rfl⟩⟩, ⟨x, hx, rfl⟩, y, hy, rfl⟩
      · rintro ⟨_, h, -, y, hy, rfl⟩; exact ⟨y, hy, h.1⟩
    obtain ⟨x, hx, hxz⟩ := (hz.symm.subset rfl).1
    exact ⟨x, (h1 x).2 hxz, fun y hy => Subtype.ext (((h1 y).1 hy).trans hxz.symm)⟩
  · -- (c), the vertices of `A`
    have hM' : IsMaximum (on G Set.univ) M := by rwa [on_univ]
    have h1 : ∀ a : setA G, ∃ y : setD G, M.Adj a y := by
      intro a
      have ha : a.1 ∈ A G Set.univ := eA.symm.subset a.2
      obtain ⟨y, -, hy⟩ := (restrict_max hM').2 a ha
      exact ⟨⟨y, eD.subset (partner hM' ha hy).1⟩, hy⟩
    choose f hf using h1
    refine ⟨f, hf, fun a b e => ?_⟩
    have hK : IsPiece G (D G Set.univ)
        (Subtype.val '' ((G.induce (setD G)).connectedComponentMk (f a)).supp) := by
      rw [eD]; exact bij.mapsTo trivial
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.1 (one_left hM' hK)
    have h2 : (f a).1 ∈ ({z} : Set V) :=
      hz.subset ⟨(partner hM' (eA.symm.subset a.2) (hf a)).2, f a, rfl, rfl⟩
    have h3 : (f b).1 ∈ ({z} : Set V) :=
      hz.subset ⟨(partner hM' (eA.symm.subset b.2) (hf b)).2, f b, e.symm, rfl⟩
    have h4 : (f a).1 = f b := h2.trans h3.symm
    exact Subtype.ext (hM.1.unique (hf a).symm (h4 ▸ (hf b).symm))
  · -- (d)
    have c1 : Nat.card (G.induce (setD G)).ConnectedComponent = {K | IsPiece G (setD G) K}.ncard := by
      rw [← bij.ncard_eq, Set.ncard_univ]
    have c2 : oddComp (G.induce (setA G)ᶜ) = {K | IsPiece G (setD G) K}.ncard := by
      rw [oddComp_induce, Set.compl_eq_univ_sdiff, ← eA, odd_iff hA, hD, eD]
    obtain ⟨M, hM, -⟩ := exists_maximum (on G (Set.univ \ A G Set.univ))
    have c3 := missed_maximum hM
    rw [missed_count hA hM, hD, eD] at c3
    have c4 := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ (A G Set.univ))
    have c5 := (missed_deficiency hM₀).2
    rw [Set.ncard_univ] at c4
    rw [on_univ] at hν
    rw [c1, c2, ← eA]
    omega
  · -- (e)
    intro T hT hne
    have h := more_components (G := G) (U := Set.univ) (eA ▸ hT) hne
    rw [eD] at h
    refine h.trans (le_of_eq ?_)
    rw [← (bij.injOn.mono (Set.subset_univ _)).ncard_image]
    congr 1; ext L
    constructor
    · rintro ⟨hL, t, ht, x, hx, h⟩
      obtain ⟨K, -, rfl⟩ := bij.surjOn hL
      obtain ⟨x, hx, rfl⟩ := hx
      exact ⟨K, ⟨t, ht, x, hx, h⟩, rfl⟩
    · rintro ⟨K, ⟨t, ht, x, hx, h⟩, rfl⟩
      exact ⟨bij.mapsTo trivial, t, ht, x, ⟨x, hx, rfl⟩, h⟩

end Arche.Lessons.GeneralMatchings.GallaiEdmonds
