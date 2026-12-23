import Arche.Lessons.GraphMinors.ThreeConnected
import Arche.Lessons.GraphMinors.MengerContraction
import Arche.Lessons.GraphMinors.Chordal

/-! Graphs without the minor `K₄` can be coloured with three colours. -/

namespace Arche.Lessons.GraphMinors.HadwigerFour
open SimpleGraph SharedB
universe u v
variable {V : Type u} {G : SimpleGraph V}

/-- The complete graph with four vertices. -/
abbrev K4 : SimpleGraph (Fin 4) := ⊤

lemma minor_of_injective {V' : Type v} {G' : SimpleGraph V'} {W : Type*} {H : SimpleGraph W}
    (f : V' → V) (hf : Function.Injective f) (hadj : ∀ a b, G'.Adj a b → G.Adj (f a) (f b))
    (h : IsMinor H G') : IsMinor H G := by
  obtain ⟨B, h1, h2, h3⟩ := h
  refine ⟨fun i => f '' B i, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · obtain ⟨hne, hj⟩ := SharedB.connected_iff.mp (h1 i)
    refine SharedB.connected_iff.mpr ⟨hne.image f, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (hj a ha b hb).induct (P := fun b => Joined G.Adj (f '' B i) (f a) (f b))
      (.refl ⟨a, ha, rfl⟩) fun x y ih _ hxy hy => ih.step (hadj x y hxy) ⟨y, hy, rfl⟩
  · exact (Set.disjoint_image_iff hf).mpr (h2 i j hij)
  · obtain ⟨a, ha, b, hb, hab⟩ := h3 i j hij
    exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, hadj a b hab⟩

/-- A minor of `G/xy` is a minor of `G`: the sets of vertices that are contracted are branch
sets. -/
lemma minor_of_contract {W : Type*} {H : SimpleGraph W} {x y : V} (hxy : G.Adj x y)
    (h : IsMinor H (contract G x y)) : IsMinor H G := by
  obtain ⟨B, h1, h2, h3⟩ := h
  refine ⟨fun i => MengerContraction.pr hxy ⁻¹' B i, fun i => ?_,
    fun i j hij => (h2 i j hij).preimage _, fun i j hij => ?_⟩
  · obtain ⟨⟨a, ha⟩, hj⟩ := SharedB.connected_iff.mp (h1 i)
    refine SharedB.connected_iff.mpr ⟨⟨a, ?_⟩, fun b hb c hc =>
      MengerContraction.lift_path hxy (hj _ hb _ hc)⟩
    change MengerContraction.pr hxy a ∈ B i
    rwa [MengerContraction.pr_ne hxy a.2]
  · obtain ⟨a, ha, b, hb, hab⟩ := h3 i j hij
    obtain ⟨c, d, rfl, rfl, hcd⟩ := MengerContraction.adj_lift hxy hab
    exact ⟨c, ha, d, hb, hcd⟩

lemma minor_of_contracts {W : Type*} {H : SimpleGraph W} {V V' : Type u} {G : SimpleGraph V}
    {G' : SimpleGraph V'} (h : ThreeConnected.Contracts G G') : IsMinor H G' → IsMinor H G := by
  induction h with
  | refl => exact id
  | step G x y G' _ hxy _ ih => exact fun h => minor_of_contract hxy (ih h)

/-- A 3-connected graph has the minor `K₄`. -/
lemma minor_of_threeConnected [Finite V] (h : ThreeConnected G) : IsMinor K4 G := by
  obtain ⟨V', G', hc, h4, rfl⟩ := ThreeConnected.threeConnected.2.2 h
  refine minor_of_contracts hc ?_
  have : Finite V' := Nat.finite_of_card_ne_zero (by omega)
  have e : Fin 4 ≃ V' := (Finite.equivFinOfCardEq h4).symm
  refine ⟨fun i => {e i}, fun i => SharedB.connected_iff.mpr ⟨⟨_, rfl⟩, ?_⟩, fun i j hij => ?_,
    fun i j hij => ⟨_, rfl, _, rfl, fun h => hij.ne (e.injective h)⟩⟩
  · rintro _ rfl _ rfl; exact .refl rfl
  · simpa using fun h => hij (e.injective h)

/-- The subgraph induced by `D ∪ X`, in which any two vertices of `X` are made neighbours. -/
def part (G : SimpleGraph V) (D X : Set V) : SimpleGraph {v // v ∈ D ∨ v ∈ X} where
  Adj a b := G.Adj a b ∨ (a ≠ b ∧ a.1 ∈ X ∧ b.1 ∈ X)
  symm := ⟨fun _ _ h => h.imp (fun h => h.symm) fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) fun h => h.1 rfl⟩

/-- If `X = {x, y}`, and `{x} ∪ D'` is connected and contains a neighbour of `y`, then a minor of
the part with the edge `xy` is a minor of `G`: add `D'` to the branch set of `x`. -/
lemma minor_of_part {W : Type*} {H : SimpleGraph W} {D D' X : Set V} {x y d : V} (hx : x ∈ X)
    (hX : ∀ z ∈ X, z = x ∨ z = y) (hD : ∀ z ∈ D', z ∉ D ∧ z ∉ X)
    (hjoin : ∀ z ∈ D', Joined G.Adj (insert x D') x z) (hd : d ∈ D') (hdy : G.Adj d y)
    (h : IsMinor H (part G D X)) : IsMinor H G := by
  obtain ⟨B, h1, h2, h3⟩ := h
  let x' : {v // v ∈ D ∨ v ∈ X} := ⟨x, Or.inr hx⟩
  let B' : W → Set V := fun i => {v | (∃ hv, (⟨v, hv⟩ : {v // v ∈ D ∨ v ∈ X}) ∈ B i) ∨
    (v ∈ D' ∧ x' ∈ B i)}
  have hB : ∀ i (a : {v // v ∈ D ∨ v ∈ X}), a ∈ B i → a.1 ∈ B' i := fun i a ha => Or.inl ⟨a.2, ha⟩
  -- if `x` is in the branch set, `{x} ∪ D'` is contained in the new one
  have hins : ∀ i, x' ∈ B i → insert x D' ⊆ B' i := by
    rintro i hi z (rfl | hz)
    · exact hB i x' hi
    · exact Or.inr ⟨hz, hi⟩
  -- the added edge is replaced by a way through `D'`
  have hedge : ∀ a b : {v // v ∈ D ∨ v ∈ X}, a ≠ b → a.1 ∈ X → b.1 ∈ X →
      (a = x' ∧ b.1 = y) ∨ (b = x' ∧ a.1 = y) := by
    intro a b hab ha hb
    rcases hX _ ha with h | h <;> rcases hX _ hb with h' | h'
    · exact absurd (Subtype.ext (h.trans h'.symm)) hab
    · exact Or.inl ⟨Subtype.ext h, h'⟩
    · exact Or.inr ⟨Subtype.ext h', h⟩
    · exact absurd (Subtype.ext (h.trans h'.symm)) hab
  refine ⟨B', fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · obtain ⟨⟨c, hc⟩, hj⟩ := SharedB.connected_iff.mp (h1 i)
    have hold : ∀ b ∈ B i, Joined G.Adj (B' i) c b := by
      intro b hb
      refine (hj c hc b hb).induct (P := fun b => Joined G.Adj (B' i) c.1 b.1)
        (.refl (hB i c hc)) fun a b ih ha hab hb => ?_
      rcases hab with hab | ⟨hab, haX, hbX⟩
      · exact ih.step hab (hB i b hb)
      · rcases hedge a b hab haX hbX with ⟨rfl, hy⟩ | ⟨rfl, hy⟩
        · exact (ih.trans ((hjoin d hd).mono (fun _ _ e => e) (hins i ha))).step (hy ▸ hdy)
            (hB i b hb)
        · exact (ih.step (hy ▸ hdy.symm) (hins i hb (Or.inr hd))).trans
            (((hjoin d hd).mono (fun _ _ e => e) (hins i hb)).symm fun _ _ e => e.symm)
    have hall : ∀ b ∈ B' i, Joined G.Adj (B' i) c b := by
      rintro b (⟨hb, hb'⟩ | ⟨hb, hx'⟩)
      · exact hold _ hb'
      · exact (hold x' hx').trans ((hjoin b hb).mono (fun _ _ e => e) (hins i hx'))
    exact SharedB.connected_iff.mpr ⟨⟨c, hB i c hc⟩, fun a ha b hb =>
      ((hall a ha).symm fun _ _ e => e.symm).trans (hall b hb)⟩
  · refine Set.disjoint_left.mpr ?_
    have hno : ∀ z ∈ D', ¬ (z ∈ D ∨ z ∈ X) := fun z hz h => h.elim (hD z hz).1 (hD z hz).2
    rintro z (⟨h4, h5⟩ | ⟨h4, h5⟩) (⟨h6, h7⟩ | ⟨h6, h7⟩)
    · exact Set.disjoint_left.mp (h2 i j hij) h5 h7
    · exact hno z h6 h4
    · exact hno z h4 h6
    · exact Set.disjoint_left.mp (h2 i j hij) h5 h7
  · obtain ⟨a, ha, b, hb, hab⟩ := h3 i j hij
    rcases hab with hab | ⟨hab, haX, hbX⟩
    · exact ⟨a, hB i a ha, b, hB j b hb, hab⟩
    · rcases hedge a b hab haX hbX with ⟨rfl, hy⟩ | ⟨rfl, hy⟩
      · exact ⟨d, hins i ha (Or.inr hd), b, hB j b hb, hy ▸ hdy⟩
      · exact ⟨a, hB i a ha, d, hins j hb (Or.inr hd), hy ▸ hdy.symm⟩

/-- A set that separates `G` leaves two vertices that are not joined. -/
lemma exists_of_separates {X : Set V} (h : Separates G X) :
    ∃ a b, a ∉ X ∧ b ∉ X ∧ ¬ Joined G.Adj (Set.univ \ X) a b := by
  by_contra! hno
  refine h fun a b => ?_
  obtain ⟨p, hp⟩ := (hno a b a.2 b.2).walk
  exact ⟨p.induce Xᶜ fun z hz => (hp z hz).2⟩

/-- Step 1. If `K₄` is not a minor of `G`, and `K` is a set of at most two vertices, not all
vertices, that are neighbours if there are two, then some vertex outside of `K` has at most two
neighbours. -/
lemma step1 (n : ℕ) : ∀ (V : Type u) [Finite V] (G : SimpleGraph V), Nat.card V = n →
    ¬ IsMinor K4 G → ∀ K : Set V, K.ncard ≤ 2 → K ≠ Set.univ → G.IsClique K →
    ∃ v ∉ K, (G.neighborSet v).ncard ≤ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ G hn hG K hK hKu hKc
  by_cases h3 : Nat.card V ≤ 3
  · -- at most three vertices
    obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem K).mp hKu
    refine ⟨v, hv, ?_⟩
    have h1 := Set.ncard_le_ncard (show G.neighborSet v ⊆ Set.univ \ {v} from
      fun u hu => ⟨trivial, G.ne_of_adj (G.adj_symm hu)⟩) (Set.toFinite _)
    have h2 := Set.ncard_sdiff_singleton_add_one (Set.mem_univ v) (Set.toFinite _)
    rw [Set.ncard_univ] at h2
    omega
  -- a smallest separating set
  have hex : ∃ m, ∃ X : Finset V, Separates G (X : Set V) ∧ X.card = m ∧ m ≤ 2 := by
    by_contra! hno
    refine hG (minor_of_threeConnected ⟨by omega, fun X hX hs => ?_⟩)
    have := hno _ X hs rfl
    omega
  classical
  obtain ⟨X, hXs, hXm, hX2⟩ := Nat.find_spec hex
  have hmin : ∀ Y : Finset V, Separates G (Y : Set V) → X.card ≤ Y.card := by
    intro Y hY
    by_cases hY2 : Y.card ≤ 2
    · exact hXm ▸ Nat.find_min' hex ⟨Y, hY, rfl, hY2⟩
    · omega
  obtain ⟨a, b, ha, hb, hab⟩ := exists_of_separates hXs
  have hsep : ∀ a b, a ∉ (X : Set V) → b ∉ (X : Set V) →
      ¬ Joined G.Adj (Set.univ \ (X : Set V)) a b → Chordal.MinSep G Set.univ a b X := by
    refine fun a b ha hb hab => ⟨Set.subset_univ _, ⟨trivial, ha⟩, ⟨trivial, hb⟩, hab,
      fun Y hY hj => ?_⟩
    obtain ⟨Z, rfl⟩ := (Set.toFinite Y).exists_finset_coe
    rw [Finset.coe_inj]
    refine Finset.eq_of_subset_of_card_le (Finset.coe_subset.mp hY) (hmin Z fun hp => hj ?_)
    obtain ⟨p⟩ := hp ⟨a, fun h => ha (hY h)⟩ ⟨b, fun h => hb (hY h)⟩
    refine joined_of_walk (p.map (Embedding.induce (Z : Set V)ᶜ).toHom) fun z hz => ?_
    erw [Walk.support_map] at hz
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz
    exact ⟨trivial, w.2⟩
  -- the component `D` of `a` contains no element of `K`; `D'` is the component of `b`
  have half : ∀ a b, Chordal.MinSep G Set.univ a b X →
      (∀ z ∈ Chordal.comp G Set.univ X a, z ∉ K) → ∃ v ∉ K, (G.neighborSet v).ncard ≤ 2 := by
    intro a b h hDK
    set D := Chordal.comp G Set.univ X a with hD
    set D' := Chordal.comp G Set.univ X b with hD'
    have hDD : ∀ z ∈ D', z ∉ D ∧ z ∉ (X : Set V) := fun z hz =>
      ⟨fun hz' => h.sep (SharedB.Joined.trans hz' (SharedB.Joined.symm (fun _ _ e => e.symm) hz)), hz.right.2⟩
    -- `K₄` is not a minor of the part
    have hpart : ¬ IsMinor K4 (part G D (X : Set V)) := by
      intro hm
      by_cases hc : G.IsClique (X : Set V)
      · refine hG (minor_of_injective Subtype.val Subtype.val_injective (fun u v huv => ?_) hm)
        rcases huv with huv | ⟨h1, h2, h3⟩
        · exact huv
        · exact hc h2 h3 fun e => h1 (Subtype.ext e)
      · obtain ⟨x, hx, y, hy, hxy, -⟩ : ∃ x ∈ (X : Set V), ∃ y ∈ (X : Set V), x ≠ y ∧
            ¬ G.Adj x y := by
          by_contra! h; exact hc fun a ha b hb hab => h a ha b hb hab
        have hXxy : ∀ z ∈ (X : Set V), z = x ∨ z = y := by
          intro z hz
          have h1 : ({x, y} : Finset V) = X := Finset.eq_of_subset_of_card_le
            (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
            (by rw [Finset.card_pair hxy]; omega)
          have h2 : z ∈ ({x, y} : Finset V) := h1 ▸ hz
          simpa using h2
        -- both `x` and `y` have neighbours in `D'`
        obtain ⟨c, hc, hcx⟩ := Chordal.has_neighbour h.symm hx
        obtain ⟨d, hd, hdy⟩ := Chordal.has_neighbour h.symm hy
        have hin : ∀ z ∈ D', Joined G.Adj D' b z := fun z hz =>
          (hz.induct (P := fun z => z ∈ D' ∧ Joined G.Adj D' b z)
            ⟨.refl hz.1, .refl (.refl hz.1)⟩ fun s t ih _ hst ht =>
              have := Chordal.comp_step ih.1 hst ht.1 ht.2
              ⟨this, ih.2.step hst this⟩).2
        refine hG (minor_of_part hx hXxy hDD (fun z hz => ?_) hd hdy hm)
        exact (SharedB.Joined.single (Or.inl rfl) hcx.symm (Or.inr hc)).trans
          ((((hin c hc).symm fun _ _ e => e.symm).trans (hin z hz)).mono (fun _ _ e => e)
            (Set.subset_insert _ _))
    -- the part has fewer vertices
    have hlt : Nat.card {v // v ∈ D ∨ v ∈ (X : Set V)} < n := by
      rw [← hn]
      exact Finite.card_subtype_lt (x := b) fun h' => h'.elim h.sep h.right.2
    have haD : a ∈ D := .refl h.left
    have hXn : (Subtype.val ⁻¹' (X : Set V) : Set {v // v ∈ D ∨ v ∈ (X : Set V)}).ncard ≤ 2 := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      refine (Set.ncard_le_ncard (t := (X : Set V)) ?_ (Set.toFinite _)).trans
        (by rw [Set.ncard_coe_finset]; omega)
      rintro _ ⟨z, hz, rfl⟩; exact hz
    obtain ⟨v, hv, hv2⟩ := ih _ hlt _ (part G D (X : Set V)) rfl hpart (Subtype.val ⁻¹' (X : Set V))
      hXn (fun e => h.left.2 ((Set.eq_univ_iff_forall.mp e) ⟨a, Or.inl haD⟩))
      fun u hu w hw huw => Or.inr ⟨huw, hu, hw⟩
    have hvD : v.1 ∈ D := v.2.resolve_right hv
    refine ⟨v, hDK v hvD, le_trans ?_ hv2⟩
    -- all neighbours of `v` are in the part
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine Set.ncard_le_ncard (fun u hu => ?_) (Set.toFinite _)
    have hu' : u ∈ D ∨ u ∈ (X : Set V) := by
      by_cases huX : u ∈ (X : Set V)
      · exact Or.inr huX
      · exact Or.inl (Chordal.comp_step hvD hu trivial huX)
    exact ⟨⟨u, hu'⟩, Or.inl hu, rfl⟩
  have h1 := hsep a b ha hb hab
  -- the elements of `K` outside of `X` lie in at most one component
  by_cases hKa : ∀ z ∈ Chordal.comp G Set.univ X a, z ∉ K
  · exact half a b h1 hKa
  · refine half b a h1.symm fun w hw hwK => ?_
    push Not at hKa
    obtain ⟨z, hz, hzK⟩ := hKa
    have hzw : z ≠ w := by
      rintro rfl; exact hab (SharedB.Joined.trans hz (SharedB.Joined.symm (fun _ _ e => e.symm) hw))
    exact hab (SharedB.Joined.trans (Chordal.comp_step hz (hKc hzK hwK hzw) trivial hw.right.2)
      (SharedB.Joined.symm (fun _ _ e => e.symm) hw))

/-- Step 2, part (b): colour the graph without a vertex with at most two neighbours first. -/
lemma step2 (n : ℕ) : ∀ (V : Type u) [Finite V] (G : SimpleGraph V), Nat.card V = n →
    ¬ IsMinor K4 G → ∃ c : V → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  induction n with
  | zero =>
    intro V _ G hn _
    have := (Nat.card_eq_zero.mp hn).resolve_right (not_infinite_iff_finite.mpr ‹_›)
    exact ⟨fun _ => 0, fun u => isEmptyElim u⟩
  | succ n ih =>
    intro V _ G hn hG
    have hne : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
    obtain ⟨v, -, hv⟩ := step1 _ V G rfl hG ∅ (by simp) Set.empty_ne_univ (by simp)
    obtain ⟨c, hc⟩ := ih {u // u ≠ v} (G.comap Subtype.val)
      (by have := ThreeConnected.card_contract v; omega)
      fun h => hG (minor_of_injective Subtype.val Subtype.val_injective (fun _ _ h => h) h)
    -- one of the three colours does not occur at the neighbours of `v`
    let c' : V → Fin 3 := fun u => if h : u = v then 0 else c ⟨u, h⟩
    obtain ⟨f, hf⟩ : ∃ f, f ∉ c' '' G.neighborSet v := by
      by_contra! hall
      have h1 := Set.ncard_image_le (f := c') (Set.toFinite (G.neighborSet v))
      rw [Set.eq_univ_of_forall hall, Set.ncard_univ, Nat.card_fin] at h1
      omega
    refine ⟨fun u => if u = v then f else c' u, fun u w huw => ?_⟩
    by_cases hu : u = v
    · have hw : w ≠ v := fun h => huw.ne (hu.trans h.symm)
      simp only [hu, hw, ite_true, ite_false]
      exact fun h => hf ⟨w, hu ▸ huw, h.symm⟩
    · by_cases hw : w = v
      · simp only [hu, hw, ite_true, ite_false]
        exact fun h => hf ⟨u, hw ▸ huw.symm, h⟩
      · simp only [hu, hw, ite_false, c', dite_false]
        exact hc ⟨u, hu⟩ ⟨w, hw⟩ huw

/-- comb.minors.hadwiger-four.proof. Let `G` be a finite graph with at least one vertex of which
`K₄` is not a minor. Then (a) some vertex has at most two neighbours, and (b) the vertices can be
coloured with three colours such that neighbours have different colours. -/
theorem hadwiger_four [Finite V] [Nonempty V] (G : SimpleGraph V) (h : ¬ IsMinor K4 G) :
    (∃ v, (G.neighborSet v).ncard ≤ 2) ∧ ∃ c : V → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v := by
  refine ⟨?_, step2 _ V G rfl h⟩
  obtain ⟨v, -, hv⟩ := step1 _ V G rfl h ∅ (by simp) Set.empty_ne_univ (by simp)
  exact ⟨v, hv⟩

end Arche.Lessons.GraphMinors.HadwigerFour
