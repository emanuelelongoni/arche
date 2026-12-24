import Arche.Lessons.CombWqo.Shared
import Arche.Lessons.Termination.WellQuasiOrder

/-! Finitely many forbidden minors (comb.wqo.obstructions). -/

open SimpleGraph Relation
namespace Arche.Lessons.CombWqo.Obstructions
open GraphMinors Termination.WellQuasiOrder
universe u v w
variable {V : Type u} {W : Type v} {U : Type w}
  {G : SimpleGraph V} {H : SimpleGraph W} {F : SimpleGraph U}

/-! ### Step 1. A partial order -/

lemma minor_refl (G : SimpleGraph V) : IsMinor G G := by
  refine ⟨fun v => {v}, fun v => ?_, fun h k ne => by simpa using ne, fun h k e =>
    ⟨h, rfl, k, rfl, e⟩⟩
  rw [GraphMinors.connected_iff]
  exact ⟨⟨v, rfl⟩, by rintro _ rfl _ rfl; exact .refl⟩

/-- The union of the branch sets `C g` for `g ∈ B h` is a branch set. -/
lemma minor_trans (h1 : IsMinor H G) (h2 : IsMinor G F) : IsMinor H F := by
  obtain ⟨B, conB, disB, edgeB⟩ := h1
  obtain ⟨C, conC, disC, edgeC⟩ := h2
  refine ⟨fun h => ⋃ g ∈ B h, C g, fun h => ?_, fun h k ne => ?_, fun h k e => ?_⟩
  · have cB := GraphMinors.connected_iff.1 (conB h)
    have cC := fun g => GraphMinors.connected_iff.1 (conC g)
    have sub {g} (hg : g ∈ B h) : C g ⊆ ⋃ g ∈ B h, C g := Set.subset_biUnion_of_mem hg
    have move {g g'} (l : Link G (B h) g g') (hg : g ∈ B h) : ∀ x ∈ C g, ∀ y ∈ C g',
        Link F (⋃ g ∈ B h, C g) x y := by
      induction l with
      | refl => exact fun x hx y hy => ((cC g).2 x hx y hy).mono (fun _ _ _ _ e => e) (sub hg)
      | @tail a b _ s ih =>
        intro x hx y hy
        obtain ⟨p, hp, q, hq, e⟩ := edgeC a b s.1
        refine Link.trans' (ReflTransGen.tail (ih x hx p hp) ⟨e, sub s.2.1 hp, sub s.2.2 hq⟩) ?_
        exact ((cC b).2 q hq y hy).mono (fun _ _ _ _ e => e) (sub s.2.2)
    rw [GraphMinors.connected_iff]
    constructor
    · obtain ⟨g, hg⟩ := cB.1
      obtain ⟨x, hx⟩ := (cC g).1
      exact ⟨x, sub hg hx⟩
    · intro x hx y hy
      obtain ⟨g, hg, hx⟩ := Set.mem_iUnion₂.1 hx
      obtain ⟨g', hg', hy⟩ := Set.mem_iUnion₂.1 hy
      exact move (cB.2 g hg g' hg') hg x hx y hy
  · rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨g, hg, hx⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨g', hg', hy⟩ := Set.mem_iUnion₂.1 hy
    by_cases q : g = g'
    · exact Set.disjoint_left.1 (disB h k ne) hg (q ▸ hg')
    · exact Set.disjoint_left.1 (disC g g' q) hx hy
  · obtain ⟨a, ha, b, hb, e⟩ := edgeB h k e
    obtain ⟨x, hx, y, hy, e⟩ := edgeC a b e
    exact ⟨x, Set.mem_biUnion ha hx, y, Set.mem_biUnion hb hy, e⟩

/-- The pairs of neighbours; there are twice as many as edges. -/
abbrev Pairs (G : SimpleGraph V) : Type u := {p : V × V // G.Adj p.1 p.2}

/-- If `H` is a minor of `G`, then `H` has at most as many vertices and edges as `G`. If both
numbers agree, all branch sets have one element, all edges of `G` are used, and the graphs are
isomorphic. -/
lemma count [Finite V] [Finite W] (h : IsMinor H G) :
    Nat.card W ≤ Nat.card V ∧ Nat.card (Pairs H) ≤ Nat.card (Pairs G) ∧
    (Nat.card V ≤ Nat.card W → Nat.card (Pairs G) ≤ Nat.card (Pairs H) → Nonempty (H ≃g G)) := by
  obtain ⟨B, con, dis, edge⟩ := h
  have same {x : V} {h k : W} (hh : x ∈ B h) (hk : x ∈ B k) : h = k := by
    by_contra ne; exact Set.disjoint_left.1 (dis h k ne) hh hk
  choose f hf using fun h => (GraphMinors.connected_iff.1 (con h)).1
  have fi : Function.Injective f := fun h k q => same (hf h) (q ▸ hf k)
  choose a ha b hb e using fun p : Pairs H => edge p.1.1 p.1.2 p.2
  let φ : Pairs H → Pairs G := fun p => ⟨(a p, b p), e p⟩
  have φi : Function.Injective φ := by
    intro p q h
    have h1 : a p = a q := congrArg (fun r => r.1.1) h
    have h2 : b p = b q := congrArg (fun r => r.1.2) h
    exact Subtype.ext (Prod.ext (same (ha p) (h1 ▸ ha q)) (same (hb p) (h2 ▸ hb q)))
  refine ⟨Nat.card_le_card_of_injective f fi, Nat.card_le_card_of_injective φ φi,
    fun c1 c2 => ?_⟩
  have fb : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card f).2 ⟨fi, (Nat.card_le_card_of_injective f fi).antisymm c1⟩
  have φb : Function.Bijective φ := (Nat.bijective_iff_injective_and_card φ).2
    ⟨φi, (Nat.card_le_card_of_injective φ φi).antisymm c2⟩
  have single {x h} (hx : x ∈ B h) : x = f h := by
    obtain ⟨k, rfl⟩ := fb.2 x
    rw [same hx (hf k)]
  refine ⟨⟨Equiv.ofBijective f fb, fun {h k} => ⟨fun q => ?_, fun q => ?_⟩⟩⟩
  · obtain ⟨p, hp⟩ := φb.2 ⟨(f h, f k), q⟩
    have h1 : a p = f h := congrArg (fun r => r.1.1) hp
    have h2 : b p = f k := congrArg (fun r => r.1.2) hp
    have := p.2
    rwa [same (ha p) (h1 ▸ hf h), same (hb p) (h2 ▸ hf k)] at this
  · obtain ⟨x, hx, y, hy, q⟩ := edge h k q
    rwa [single hx, single hy] at q

lemma minor_of_iso (e : H ≃g G) : IsMinor H G :=
  (hasSubdiv_of_hom e e.injective fun _ _ h => e.map_rel_iff.2 h).isMinor

/-- Finite graphs; every finite graph is isomorphic to one of these. -/
abbrev FinGraph : Type := Σ n : ℕ, SimpleGraph (Fin n)

instance isoSetoid : Setoid FinGraph where
  r G H := Nonempty (G.2 ≃g H.2)
  iseqv := ⟨fun _ => ⟨.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The set `𝒢` of all finite graphs, where isomorphic graphs are equal. -/
def Graphs : Type := Quotient isoSetoid

/-- The element of `𝒢` that a finite graph gives. -/
noncomputable def cls [Finite V] (G : SimpleGraph V) : Graphs :=
  Quotient.mk _ ⟨Nat.card V, G.map (Finite.equivFin V).toEmbedding⟩

/-- `𝒢` with the relation `H ≼ G`: `H` is a minor of `G`. This is a partial order. -/
instance : PartialOrder Graphs where
  le := Quotient.lift₂ (fun H G => IsMinor H.2 G.2) fun _ _ _ _ ⟨e⟩ ⟨f⟩ => propext
    ⟨fun h => minor_trans (minor_of_iso e.symm) (minor_trans h (minor_of_iso f)),
      fun h => minor_trans (minor_of_iso e) (minor_trans h (minor_of_iso f.symm))⟩
  le_refl := by rintro ⟨G⟩; exact minor_refl G.2
  le_trans := by rintro ⟨F⟩ ⟨G⟩ ⟨H⟩ h k; exact minor_trans h k
  le_antisymm := by
    rintro ⟨H⟩ ⟨G⟩ h k
    have a := count (H := H.2) (G := G.2) h
    have b := count (H := G.2) (G := H.2) k
    exact Quotient.sound (a.2.2 b.1 b.2.1)

/-- The order of `𝒢` is the relation of being a minor, for graphs on any finite sets. -/
lemma cls_le [Finite V] [Finite W] (H : SimpleGraph W) (G : SimpleGraph V) :
    cls H ≤ cls G ↔ IsMinor H G :=
  let e := Iso.map (Finite.equivFin W) H
  let f := Iso.map (Finite.equivFin V) G
  ⟨fun h => minor_trans (minor_of_iso e) (minor_trans h (minor_of_iso f.symm)),
    fun h => minor_trans (minor_of_iso e.symm) (minor_trans h (minor_of_iso f))⟩

/-! ### Steps 2 and 3 -/

/-- A set of finite graphs that is closed under minors. -/
def Closed (P : Set Graphs) : Prop := ∀ H G, H ≤ G → G ∈ P → H ∈ P

/-- (a): in each sequence some member is a minor of a later one. -/
def Good (C : Set Graphs) : Prop :=
  ∀ G : ℕ → Graphs, (∀ i, G i ∈ C) → ∃ i j, i < j ∧ G i ≤ G j

/-- (b): each closed subset is described by finitely many forbidden minors. -/
def FiniteTests (C : Set Graphs) : Prop :=
  ∀ P ⊆ C, Closed P → ∃ F ⊆ C, F.Finite ∧ ∀ G ∈ C, (G ∈ P ↔ ∀ H ∈ F, ¬ H ≤ G)

/-- Step 2: a finite set of graphs below all graphs that fail. -/
lemma step2 {C : Set Graphs} (h : Good C) : FiniteTests C := by
  intro P _ hP
  have q : QuasiOrder fun G H : C => G.1 ≤ H.1 := ⟨fun _ => le_rfl, fun _ _ _ => le_trans⟩
  have w : IsWQO fun G H : C => G.1 ≤ H.1 := ⟨q, fun G => h (fun i => G i) fun i => (G i).2⟩
  obtain ⟨F, sub, fin, below⟩ := ((wellQuasiOrder.{0, 0}.1 C _ q).2.1 w) {G | G.1 ∉ P}
  refine ⟨Subtype.val '' F, by rintro _ ⟨G, -, rfl⟩; exact G.2, fin.image _, fun G hG => ?_⟩
  constructor
  · rintro hGP _ ⟨H, hH, rfl⟩ le
    exact sub hH (hP _ _ le hGP)
  · intro none
    by_contra hGP
    obtain ⟨H, hH, le⟩ := below ⟨G, hG⟩ hGP
    exact none _ ⟨H, hH, rfl⟩ le

/-- Step 3: apply (b) to the set of the graphs of which no member of the sequence is a minor. -/
lemma step3 {C : Set Graphs} (hC : Closed C) (h : FiniteTests C) : Good C := by
  intro G hG
  obtain ⟨F, sub, fin, test⟩ := h {H | H ∈ C ∧ ∀ i, ¬ G i ≤ H} (fun _ h => h.1)
    fun H K le hK => ⟨hC H K le hK.1, fun i hi => hK.2 i (hi.trans le)⟩
  -- no forbidden graph belongs to the set, so each has some `G i` as a minor
  have above (H : F) : ∃ i, G i ≤ H.1 := by
    by_contra! none
    exact (test H (sub H.2)).1 ⟨sub H.2, none⟩ H H.2 le_rfl
  choose i hi using above
  have := fin.to_subtype
  obtain ⟨m, hm⟩ := (Set.finite_range i).bddAbove
  have out : G (m + 1) ∉ {H | H ∈ C ∧ ∀ i, ¬ G i ≤ H} := fun h => h.2 _ le_rfl
  rw [test _ (hG _)] at out
  push Not at out
  obtain ⟨H, hH, le⟩ := out
  exact ⟨i ⟨H, hH⟩, m + 1, Nat.lt_succ_of_le (hm ⟨_, rfl⟩), (hi ⟨H, hH⟩).trans le⟩

/-- comb.wqo.obstructions.proof -/
theorem obstructions :
    (∀ (V W : Type) [Finite V] [Finite W] (H : SimpleGraph W) (G : SimpleGraph V),
      (cls H ≤ cls G ↔ IsMinor H G) ∧ (cls H = cls G ↔ Nonempty (H ≃g G))) ∧
    (∀ g : Graphs, ∃ (n : ℕ) (G : SimpleGraph (Fin n)), g = cls G) ∧
    ∀ C : Set Graphs, Closed C → (Good C ↔ FiniteTests C) := by
  refine ⟨fun V W _ _ H G => ⟨cls_le H G, fun h => ?_, fun ⟨e⟩ => ?_⟩, ?_,
    fun C hC => ⟨step2, step3 hC⟩⟩
  · obtain ⟨e⟩ := Quotient.exact h
    exact ⟨(Iso.map (Finite.equivFin W) H).trans (e.trans (Iso.map (Finite.equivFin V) G).symm)⟩
  · exact le_antisymm ((cls_le H G).2 (minor_of_iso e)) ((cls_le G H).2 (minor_of_iso e.symm))
  · rintro ⟨n, G⟩
    exact ⟨n, G, Quotient.sound ⟨Iso.map (Finite.equivFin (Fin n)) G⟩⟩

end Arche.Lessons.CombWqo.Obstructions
