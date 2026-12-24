import Mathlib.Combinatorics.SimpleGraph.Ends.Defs
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! The components that remain when a finite set of vertices is removed from a connected graph in
which every vertex has finitely many neighbours. Auxiliary to `Ends` and `TwoEnds`. -/

namespace Arche.Lessons.IntegerMatrices.Components

variable {V : Type*} {X : SimpleGraph V}

/-- The set `C` is connected in `X`: a subset that is closed under edges inside `C` and contains
one point of `C` contains all of `C`. -/
def Conn (X : SimpleGraph V) (C : Set V) : Prop :=
  ∀ P : Set V, (∃ x ∈ C, x ∈ P) → (∀ x ∈ C, ∀ y ∈ C, X.Adj x y → x ∈ P → y ∈ P) → C ⊆ P

/-- `C` is a component of the graph `X` without `K`, described as a set. -/
structure IsComp (X : SimpleGraph V) (K C : Set V) : Prop where
  nonempty : C.Nonempty
  conn : Conn X C
  disj : ∀ x ∈ C, x ∉ K
  edge : ∀ x ∈ C, ∀ y, X.Adj x y → y ∉ C → y ∈ K

lemma isComp_supp {K : Set V} (c : X.ComponentCompl K) : IsComp X K c.supp where
  nonempty := c.nonempty
  conn := by
    rintro P ⟨x, ⟨hxK, hx⟩, hxP⟩ hP y ⟨hyK, hy⟩
    have hr : (X.induce Kᶜ).Reachable ⟨x, hxK⟩ ⟨y, hyK⟩ :=
      SimpleGraph.ConnectedComponent.eq.mp (hx.trans hy.symm)
    obtain ⟨w⟩ := hr
    have key : ∀ (a b : (Kᶜ : Set V)) (_ : (X.induce Kᶜ).Walk a b),
        (a : V) ∈ c.supp → (a : V) ∈ P → (b : V) ∈ P := by
      intro a b w
      induction w with
      | nil => exact fun _ h => h
      | @cons a b d hab w ih =>
        intro ha haP
        have hb : (b : V) ∈ c.supp := SimpleGraph.ComponentCompl.mem_of_adj _ _ ha b.2 hab
        exact ih hb (hP _ ha _ hb hab haP)
    exact key _ _ w ⟨hxK, hx⟩ hxP
  disj x hx := hx.1
  edge x hx y hxy hy := by
    by_contra hyK
    exact hy (SimpleGraph.ComponentCompl.mem_of_adj x y hx hyK hxy)

lemma cover {K : Set V} {x : V} (hx : x ∉ K) : ∃ C, IsComp X K C ∧ x ∈ C :=
  ⟨_, isComp_supp (X.componentComplMk hx), X.componentComplMk_mem hx⟩

/-- A connected set that avoids `K` and meets a component is contained in it. -/
lemma IsComp.absorb {K C L : Set V} (hC : IsComp X K C) (hL : Conn X L) (hLK : ∀ x ∈ L, x ∉ K)
    (hm : ∃ x ∈ L, x ∈ C) : L ⊆ C :=
  hL C hm fun x _ y hy hxy hxC => by
    by_contra h; exact hLK y hy (hC.edge x hxC y hxy h)

lemma IsComp.eq {K C D : Set V} (hC : IsComp X K C) (hD : IsComp X K D)
    (hm : ∃ x ∈ C, x ∈ D) : C = D :=
  (hD.absorb hC.conn hC.disj hm).antisymm
    (hC.absorb hD.conn hD.disj (by obtain ⟨x, h, h'⟩ := hm; exact ⟨x, h', h⟩))

/-- The sets `C` with `IsComp X K C` are the vertex sets of the components in the sense of Mathlib. -/
lemma isComp_iff {K C : Set V} : IsComp X K C ↔ ∃ c : X.ComponentCompl K, c.supp = C := by
  refine ⟨fun h => ?_, by rintro ⟨c, rfl⟩; exact isComp_supp c⟩
  obtain ⟨x, hx⟩ := h.nonempty
  exact ⟨X.componentComplMk (h.disj x hx),
    (isComp_supp _).eq h ⟨x, X.componentComplMk_mem _, hx⟩⟩

lemma inside {K L : Set V} (hL : Conn X L) (hne : L.Nonempty) (hLK : ∀ x ∈ L, x ∉ K) :
    ∃ C, IsComp X K C ∧ L ⊆ C := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨C, hC, hxC⟩ := cover (X := X) (hLK x hx)
  exact ⟨C, hC, hC.absorb hL hLK ⟨x, hx, hxC⟩⟩

/-- Each component has a vertex with a neighbour in `K`, because `X` is connected. -/
lemma IsComp.neighbour (hX : X.Preconnected) {K C : Set V} (hK : K.Nonempty) (hC : IsComp X K C) :
    ∃ x ∈ C, ∃ y ∈ K, X.Adj x y := by
  obtain ⟨c, rfl⟩ := isComp_iff.mp hC
  obtain ⟨⟨x, y⟩, h1, h2, h3⟩ := SimpleGraph.ComponentCompl.exists_adj_boundary_pair hX hK c
  exact ⟨x, h1, y, h2, h3⟩

/-- The infinite components of `X` without `K`. -/
def Inf (X : SimpleGraph V) (K : Set V) : Set (Set V) := {C | IsComp X K C ∧ C.Infinite}

section Finite
variable (hX : X.Preconnected) (hl : ∀ v, {w | X.Adj v w}.Finite)
include hl

lemma finite_neighbours {K : Set V} (hK : K.Finite) : {x | ∃ y ∈ K, X.Adj x y}.Finite :=
  (hK.biUnion fun y _ => hl y).subset fun x ⟨y, hy, h⟩ =>
    Set.mem_biUnion hy (show X.Adj y x from h.symm)

include hX

/-- There are finitely many components: each one contains one of the finitely many vertices with a
neighbour in `K`. -/
lemma finite_comps {K : Set V} (hK : K.Finite) (hne : K.Nonempty) : {C | IsComp X K C}.Finite := by
  have : Nonempty V := ⟨hne.some⟩
  choose! f hf using fun C (hC : IsComp X K C) => hC.neighbour hX hne
  refine Set.Finite.of_finite_image (f := f) (Set.Finite.subset (finite_neighbours hl hK) ?_) ?_
  · rintro _ ⟨C, hC, rfl⟩; exact (hf C hC).2
  · intro C hC D hD h
    refine IsComp.eq hC hD ⟨f C, (hf C hC).1, ?_⟩
    rw [h]; exact (hf D hD).1

/-- An infinite set contains, apart from `K`, infinitely many points of one component. -/
lemma infinite_part {K A : Set V} (hK : K.Finite) (hne : K.Nonempty) (hA : A.Infinite) :
    ∃ C ∈ Inf X K, ∃ x ∈ A, x ∈ C := by
  by_contra! h
  refine hA (((hK.union ((finite_comps hX hl hK hne).sep _ |>.biUnion
    (t := fun C => C) (s := {C ∈ {C | IsComp X K C} | C.Finite}) fun C hC => hC.2))).subset ?_)
  intro x hx
  by_cases hxK : x ∈ K
  · exact Or.inl hxK
  obtain ⟨C, hC, hxC⟩ := cover (X := X) hxK
  refine Or.inr (Set.mem_biUnion (show C ∈ {C ∈ {C | IsComp X K C} | C.Finite} from ⟨hC, ?_⟩) hxC)
  by_contra hi
  exact h C ⟨hC, hi⟩ x hx hxC

/-- If more points are removed, the number of infinite components does not become smaller. -/
lemma mono {K L : Set V} (hKL : K ⊆ L) (hL : L.Finite) (hne : L.Nonempty) :
    (Inf X K).encard ≤ (Inf X L).encard := by
  choose! f hf using fun C (hC : C ∈ Inf X K) => infinite_part hX hl hL hne hC.2
  have hsub : ∀ C ∈ Inf X K, f C ⊆ C := fun C hC => by
    obtain ⟨h1, x, hx, hx'⟩ := hf C hC
    exact hC.1.absorb h1.1.conn (fun y hy hyK => h1.1.disj y hy (hKL hyK)) ⟨x, hx', hx⟩
  refine Set.encard_le_encard_of_injOn (f := f) (fun C hC => (hf C hC).1) ?_
  intro C hC D hD h
  obtain ⟨x, hx⟩ := (hf C hC).1.1.nonempty
  exact hC.1.eq hD.1 ⟨x, hsub C hC hx, hsub D hD (h ▸ hx)⟩

omit hl in
/-- Finitely many paths make a finite set connected. -/
lemma hull {K : Set V} (hK : K.Finite) (hne : K.Nonempty) :
    ∃ L : Set V, L.Finite ∧ K ⊆ L ∧ Conn X L := by
  obtain ⟨o, ho⟩ := hne
  have path : ∀ x, ∃ P : Set V, P.Finite ∧ o ∈ P ∧ x ∈ P ∧ Conn X P := by
    intro x
    obtain ⟨w⟩ := hX x o
    induction w with
    | @nil u =>
      refine ⟨{u}, Set.finite_singleton _, rfl, rfl, ?_⟩
      rintro P ⟨x, hx, hxP⟩ _ y hy
      rw [Set.mem_singleton_iff] at hx hy; rw [hy, ← hx]; exact hxP
    | @cons u v o h w ih =>
      obtain ⟨P, h1, h2, h3, h4⟩ := ih ho
      refine ⟨insert u P, h1.insert u, Or.inr h2, Or.inl rfl, ?_⟩
      intro Q hQ hc
      have hv : v ∈ Q := by
        obtain ⟨x, hx | hx, hxQ⟩ := hQ
        · subst hx; exact hc x (Or.inl rfl) v (Or.inr h3) h hxQ
        · exact h4 Q ⟨x, hx, hxQ⟩ (fun x hx y hy => hc x (Or.inr hx) y (Or.inr hy)) h3
      rintro y (rfl | hy)
      · exact hc v (Or.inr h3) y (Or.inl rfl) h.symm hv
      · exact h4 Q ⟨v, h3, hv⟩ (fun x hx y hy => hc x (Or.inr hx) y (Or.inr hy)) hy
  choose P h1 h2 h3 h4 using path
  refine ⟨⋃ x ∈ K, P x, hK.biUnion fun x _ => h1 x, fun x hx => Set.mem_biUnion hx (h3 x), ?_⟩
  intro Q hQ hc
  have sub : ∀ x ∈ K, P x ⊆ ⋃ x ∈ K, P x := fun x hx => Set.subset_biUnion_of_mem (u := P) hx
  have hoQ : o ∈ Q := by
    obtain ⟨y, hy, hyQ⟩ := hQ
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp hy
    exact h4 x Q ⟨y, hyx, hyQ⟩ (fun a ha b hb => hc a (sub x hx ha) b (sub x hx hb)) (h2 x)
  intro y hy
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp hy
  exact h4 x Q ⟨o, h2 x, hoQ⟩ (fun a ha b hb => hc a (sub x hx ha) b (sub x hx hb)) hyx

/-- Finite sets can be enlarged so that they are connected and leave only infinite components. The
number of infinite components does not become smaller. -/
lemma fill {K₀ : Set V} (hK₀ : K₀.Finite) (hne₀ : K₀.Nonempty) :
    ∃ K : Set V, K.Finite ∧ K.Nonempty ∧ Conn X K ∧ (∀ C, IsComp X K C → C.Infinite) ∧
      (Inf X K₀).encard ≤ (Inf X K).encard := by
  obtain ⟨L, hL, hKL, hc⟩ := hull hX hK₀ hne₀
  have hne : L.Nonempty := hne₀.mono hKL
  set T : Set (Set V) := {C | IsComp X L C ∧ C.Finite} with hT
  set K : Set V := L ∪ ⋃₀ T with hKdef
  have hTf : (⋃₀ T).Finite :=
    ((finite_comps hX hl hL hne).subset fun C (hC : C ∈ T) => hC.1).sUnion fun C hC => hC.2
  have hKf : K.Finite := hL.union hTf
  have hKne : K.Nonempty := hne.mono Set.subset_union_left
  refine ⟨K, hKf, hKne, ?_, ?_,
    (mono hX hl hKL hL hne).trans (mono hX hl Set.subset_union_left hKf hKne)⟩
  · intro Q hQ hcl
    have hLQ : ∀ x ∈ L, x ∈ Q → L ⊆ Q := fun x hx hxQ => hc Q ⟨x, hx, hxQ⟩
      fun a ha b hb => hcl a (Or.inl ha) b (Or.inl hb)
    have hCQ : ∀ C ∈ T, ∀ x ∈ C, x ∈ Q → C ⊆ Q := fun C hC x hx hxQ => hC.1.conn Q ⟨x, hx, hxQ⟩
      fun a ha b hb => hcl a (Or.inr ⟨C, hC, ha⟩) b (Or.inr ⟨C, hC, hb⟩)
    have hLQ' : L ⊆ Q := by
      obtain ⟨x, hx | ⟨C, hC, hx⟩, hxQ⟩ := hQ
      · exact hLQ x hx hxQ
      · obtain ⟨a, ha, b, hb, hab⟩ := hC.1.neighbour hX hne
        exact hLQ b hb (hcl a (Or.inr ⟨C, hC, ha⟩) b (Or.inl hb) hab (hCQ C hC x hx hxQ ha))
    rintro x (hx | ⟨C, hC, hx⟩)
    · exact hLQ' hx
    · obtain ⟨a, ha, b, hb, hab⟩ := hC.1.neighbour hX hne
      exact hCQ C hC a ha (hcl b (Or.inl hb) a (Or.inr ⟨C, hC, ha⟩) hab.symm (hLQ' hb)) hx
  · intro D hD
    obtain ⟨C, hC, hDC⟩ := inside (K := L) hD.conn hD.nonempty fun x hx h => hD.disj x hx (Or.inl h)
    obtain ⟨x, hx⟩ := hD.nonempty
    have hCi : C.Infinite := fun hf => hD.disj x hx (Or.inr ⟨C, ⟨hC, hf⟩, hDC hx⟩)
    refine hCi.mono (hD.absorb hC.conn ?_ ⟨x, hDC hx, hx⟩)
    rintro y hy (h | ⟨E, hE, h⟩)
    · exact hC.disj y hy h
    · exact hCi (hC.eq hE.1 ⟨y, hy, h⟩ ▸ hE.2)

end Finite

end Arche.Lessons.IntegerMatrices.Components
