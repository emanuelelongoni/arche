import Arche.Lessons.Next.N7Series.Kinds
import Arche.Lessons.Next.N7Series.TreeShapes

/-!
Shapes of trees with a marked edge. They are the pairs without order of shapes of trees with a
marked vertex. The two shapes are equal if and only if a symmetry exchanges the ends of the edge,
and a tree has at most one edge of this kind.
-/

namespace Arche.Lessons.Next.N7Series.TwinEdges
open Species Species.Shared Species.Shared.Joyal Species.ParentMaps Species.Markings
open Species.EdgeCuts Species.RootCuts Function SimpleGraph TreeShapes Kinds
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {U V : Type} [Finite U] [Finite V]

/-! ### Isomorphisms and transports -/

/-- A transport of a graph is an isomorphism. -/
def isoOf {G : SimpleGraph U} {H : SimpleGraph V} (σ : U ≃ V) (h : G.comap σ.symm = H) :
    G ≃g H where
  toEquiv := σ
  map_rel_iff' := by intro a b; subst h; simp

lemma comap_iso {G : SimpleGraph U} {H : SimpleGraph V} (e : G ≃g H) :
    G.comap e.toEquiv.symm = H := by
  ext x y; exact e.symm.map_rel_iff'

/-! ### An edge with exchanged ends is unique -/

/-- The part of the tree without the edge `uv` that contains `u`. -/
def side (G : SimpleGraph V) (u v : V) : Set V := {x | (G.deleteEdges {s(u, v)}).Reachable u x}

section
variable {G : SimpleGraph V} {u v x y : V}

lemma side_step (h : x ∈ side G u v) (a : G.Adj x y) (ne : s(x, y) ≠ s(u, v)) : y ∈ side G u v :=
  Reachable.trans h (Adj.reachable (deleteEdges_adj.mpr ⟨a, ne⟩))

/-- Without `uv` each vertex is connected with `u` or with `v`. -/
lemma side_or (hG : G.IsTree) (u v x : V) : x ∈ side G u v ∨ x ∈ side G v u := by
  obtain ⟨w⟩ := hG.connected x u
  induction w with
  | nil => exact .inl .rfl
  | @cons a b c h w ih =>
    by_cases e : s(b, a) = s(c, v)
    · rcases Sym2.eq_iff.mp e with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact .inr .rfl
      · exact .inl .rfl
    · exact ih.imp (fun k => side_step k h.symm e)
        fun k => side_step k h.symm (by rwa [Sym2.eq_swap (a := v)])

lemma side_not (hG : G.IsTree) (a : G.Adj u v) (h : x ∈ side G u v) : x ∉ side G v u := by
  intro k
  have b := (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic a))
  refine b ?_
  have k : (G.deleteEdges {s(v, u)}).Reachable v x := k
  rw [Sym2.eq_swap] at k
  exact Reachable.trans h k.symm

lemma side_map (σ : G ≃g G) (h : x ∈ side G u v) : σ x ∈ side G (σ u) (σ v) := by
  let f : G.deleteEdges {s(u, v)} →g G.deleteEdges {s(σ u, σ v)} := ⟨σ, fun {a b} k => by
    obtain ⟨k, ne⟩ := deleteEdges_adj.mp k
    refine deleteEdges_adj.mpr ⟨σ.map_adj_iff.mpr k, fun e => ne ?_⟩
    exact Sym2.map.injective σ.injective e⟩
  exact Reachable.map f h

/-- If a symmetry exchanges the ends of `uv`, then the two parts have half of the vertices. -/
lemma side_half (hG : G.IsTree) (a : G.Adj u v) (σ : G ≃g G) (hu : σ u = v) (hv : σ v = u) :
    2 * (side G u v).ncard = Nat.card V ∧ 2 * (side G v u).ncard = Nat.card V := by
  have le {u v : V} (hu : σ u = v) (hv : σ v = u) : (side G u v).ncard ≤ (side G v u).ncard :=
    Set.ncard_le_ncard_of_injOn σ (fun x h => by simpa only [hu, hv] using side_map σ h)
      σ.injective.injOn (Set.toFinite _)
  have e := le_antisymm (le hu hv) (le hv hu)
  have c : side G v u = (side G u v)ᶜ := by
    ext x
    exact ⟨fun h k => side_not hG a k h, fun h => (side_or hG u v x).resolve_left h⟩
  have := Set.ncard_add_ncard_compl (side G u v)
  rw [← c] at this
  omega

/-- If `x` and `y` are on the side of `v`, then the part without `xy` that contains the edge `uv`
contains the whole side of `u` and also `v`. So it has more than half of the vertices. -/
lemma too_large (hG : G.IsTree) (a : G.Adj u v) (b : G.Adj x y) (ne : s(x, y) ≠ s(u, v))
    (hu : 2 * (side G u v).ncard = Nat.card V) (hx : 2 * (side G x y).ncard = Nat.card V)
    (kx : x ∈ side G v u) (ku : u ∈ side G x y) : False := by
  have sub : side G u v ⊆ side G x y := by
    rintro z ⟨w⟩
    have key : ∀ {c d : V} (w : (G.deleteEdges {s(u, v)}).Walk c d), c ∈ side G u v →
        c ∈ side G x y → d ∈ side G x y := by
      intro c d w
      induction w with
      | nil => exact fun _ h => h
      | @cons c d f h w ih =>
        intro h₁ h₂
        obtain ⟨h, n⟩ := deleteEdges_adj.mp h
        have h₃ := side_step h₁ h n
        refine ih h₃ (side_step h₂ h fun e => ?_)
        rcases Sym2.eq_iff.mp e with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact side_not hG a h₁ kx
        · exact side_not hG a h₃ kx
    exact key w .rfl ku
  have hv : v ∈ side G x y := side_step ku a ne.symm
  have nv : v ∉ side G u v := fun h => side_not hG a h .rfl
  have := Set.ncard_lt_ncard ⟨sub, fun h => nv (h hv)⟩ (Set.toFinite _)
  omega

/-- Step 4. There is at most one edge whose ends are exchanged by a symmetry. -/
theorem one_exchange (hG : G.IsTree) (a : G.Adj u v) (b : G.Adj x y)
    (h : ∃ σ : G ≃g G, σ u = v ∧ σ v = u) (k : ∃ σ : G ≃g G, σ x = y ∧ σ y = x) :
    s(x, y) = s(u, v) := by
  by_contra ne
  obtain ⟨σ, h₁, h₂⟩ := h
  obtain ⟨τ, k₁, k₂⟩ := k
  obtain ⟨s₁, s₂⟩ := side_half hG a σ h₁ h₂
  obtain ⟨t₁, t₂⟩ := side_half hG b τ k₁ k₂
  have swap (a b c d : V) (h : s(a, b) ≠ s(c, d)) : s(a, b) ≠ s(d, c) := by
    rwa [Sym2.eq_swap (a := d)]
  have swap' (a b c d : V) (h : s(a, b) ≠ s(c, d)) : s(b, a) ≠ s(c, d) := by
    rwa [Sym2.eq_swap (a := b)]
  -- both ends of the second edge are on the same side
  have both {u v : V} (n : s(x, y) ≠ s(v, u)) (kx : x ∈ side G v u) : y ∈ side G v u :=
    side_step kx b n
  rcases side_or hG u v x with kx | kx <;> rcases side_or hG x y u with ku | ku <;>
    rcases side_or hG x y v with kv | kv
  · exact too_large hG a.symm b (swap _ _ _ _ ne) s₂ t₁ kx kv
  · exact too_large hG a.symm b.symm (swap' _ _ _ _ (swap _ _ _ _ ne)) s₂ t₂ (both ne kx) kv
  · exact too_large hG a.symm b (swap _ _ _ _ ne) s₂ t₁ kx kv
  · exact too_large hG a.symm b.symm (swap' _ _ _ _ (swap _ _ _ _ ne)) s₂ t₂ (both ne kx) kv
  · exact too_large hG a b ne s₁ t₁ kx ku
  · exact too_large hG a b ne s₁ t₁ kx ku
  · exact too_large hG a b.symm (swap' _ _ _ _ ne) s₁ t₂ (both (swap _ _ _ _ ne) kx) ku
  · exact too_large hG a b.symm (swap' _ _ _ _ ne) s₁ t₂ (both (swap _ _ _ _ ne) kx) ku
end

/-! ### Marked edges -/

/-- Reverse the direction of the marked edge. -/
def rev : Hom directed directed :=
  ⟨fun _ _ t => ⟨(t.1.1, t.1.2.2, t.1.2.1), t.2.1, t.2.2.symm⟩, fun _ _ => rfl⟩

/-- Forget the direction. -/
def undirect : Hom directed edged :=
  ⟨fun _ _ t => ⟨(t.1.1, s(t.1.2.1, t.1.2.2)), t.2⟩, fun _ _ => rfl⟩

/-- Forget the marked edge. -/
def base : Hom edged trees := ⟨fun _ _ t => ⟨t.1.1, t.2.1⟩, fun _ _ => rfl⟩

/-- Remove the marked edge and mark its ends. -/
def cutIso : Iso directed (mul maps maps) := forestsDirected.symm.trans productForests.symm

/-- The shapes of the two trees that remain. -/
def cut : Shape directed ≃ Shape maps × Shape maps := (onIso cutIso).trans pairs

lemma size_cut (s : Shape directed) : size s = size (cut s).1 + size (cut s).2 :=
  (size_onIso cutIso s).symm.trans (size_pairs _)

/-- The other direction gives the two trees in the other order. -/
lemma cut_rev (s : Shape directed) : cut (rev.on s) = (cut s).swap := by
  rw [← shape_out s]
  generalize out s = d
  obtain ⟨t, rfl⟩ := (productForests.trans forestsDirected).app _ |>.surjective d
  have c {W : Type} [Finite W] (t : (mul maps maps).Str W) :
      cut (shape ((productForests.trans forestsDirected).app _ t)) = pair t := by
    change pairs (onIso cutIso _) = _
    rw [onIso_shape, pairs_shape]
    refine congrArg pair ?_
    change (productForests.app _).symm ((forestsDirected.app _).symm (forestsDirected.app _
      (productForests.app _ t))) = t
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  obtain ⟨S, f, g⟩ := t
  let t' : (mul maps maps).Str _ := ⟨Sᶜ, g, maps.map (castSet (compl_compl S).symm) f⟩
  have h : rev.app _ ((productForests.trans forestsDirected).app _ ⟨S, f, g⟩) =
      (productForests.trans forestsDirected).app _ t' := by
    have e₁ : ((productForests.app _ t').1.1) = (productForests.app _ ⟨S, f, g⟩).1.1 := by
      funext x
      change paste _ _ _ x = paste _ _ _ x
      by_cases h : x ∈ S
      · have h' : x ∈ Sᶜᶜ := (compl_compl S).symm ▸ h
        exact (paste_right ⟨x, h'⟩).trans (paste_left (S := S) ⟨x, h⟩).symm
      · exact (paste_left (S := Sᶜ) ⟨x, h⟩).trans (paste_right (S := S) ⟨x, h⟩).symm
    refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl ?_))
    · refine (link_eq (productForests.app _ ⟨S, f, g⟩)).symm.trans (Eq.trans ?_
        (link_eq (productForests.app _ t')))
      rw [e₁]
    · exact (congrArg Subtype.val (top_map (castSet (compl_compl S).symm) f)).symm
  refine (congrArg cut ((rev.on_shape _).trans (congrArg shape h))).trans ((c t').trans ?_)
  have k : pair t' = (pair (⟨S, f, g⟩ : (mul maps maps).Str _)).swap :=
    Prod.ext rfl (shape_map (F := maps) (castSet (compl_compl S).symm) f)
  exact k.trans (congrArg Prod.swap (c ⟨S, f, g⟩)).symm

/-- Two trees with a marked directed edge have the same shape without the direction if they have
the same shape after a possible change of one direction. -/
lemma undirect_eq (s s' : Shape directed) :
    undirect.on s = undirect.on s' ↔ s = s' ∨ rev.on s = s' := by
  rw [← shape_out s, ← shape_out s']
  generalize out s = d
  generalize out s' = d'
  simp only [Hom.on_shape]
  constructor
  · intro h
    obtain ⟨σ, h⟩ := shape_eq.mp h
    obtain ⟨⟨G, u, v⟩, hd⟩ := d
    obtain ⟨⟨G', u', v'⟩, hd'⟩ := d'
    have h₁ : G.comap σ.symm = G' := congrArg (fun t => t.1.1) h
    have h₂ : s(σ u, σ v) = s(u', v') := congrArg (fun t => t.1.2) h
    rcases Sym2.eq_iff.mp h₂ with ⟨e, e'⟩ | ⟨e, e'⟩
    · exact .inl (shape_eq.mpr ⟨σ, Subtype.ext (Prod.ext h₁ (Prod.ext e e'))⟩)
    · exact .inr (shape_eq.mpr ⟨σ, Subtype.ext (Prod.ext h₁ (Prod.ext e' e))⟩)
  · rintro (h | h)
    · obtain ⟨σ, h⟩ := shape_eq.mp h
      exact shape_eq.mpr ⟨σ, by rw [← undirect.nat, h]⟩
    · obtain ⟨σ, h⟩ := shape_eq.mp h
      refine shape_eq.mpr ⟨σ, ?_⟩
      rw [← h, undirect.nat]
      exact congrArg _ (Subtype.ext (Prod.ext rfl Sym2.eq_swap))

lemma undirect_surjective : Surjective undirect.on := by
  intro s
  rw [← shape_out s]
  obtain ⟨⟨G, e⟩, h⟩ := out s
  induction e with
  | _ x y => exact ⟨shape (F := directed) ⟨(G, x, y), h⟩, Hom.on_shape _ _⟩

/-- Step 3. The shapes of trees with a marked edge are the pairs without order of shapes of trees
with a marked vertex. -/
theorem edge_pairs : ∃ e : Shape edged ≃ Sym2 (Shape maps),
    ∀ s : Shape directed, e (undirect.on s) = Sym2.mk (cut s).1 (cut s).2 := by
  have sw (p : Shape maps × Shape maps) : s(p.swap.1, p.swap.2) = s(p.1, p.2) := Sym2.eq_swap
  have key (s s' : Shape directed) : undirect.on s = undirect.on s' ↔
      s((cut s).1, (cut s).2) = s((cut s').1, (cut s').2) := by
    rw [undirect_eq]
    constructor
    · rintro (rfl | rfl)
      · rfl
      · rw [cut_rev, sw]
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
      · exact .inl (cut.injective (Prod.ext a b))
      · refine .inr (cut.injective ?_)
        rw [cut_rev]; exact Prod.ext b a
  choose d hd using undirect_surjective
  let f (s : Shape edged) : Sym2 (Shape maps) := s((cut (d s)).1, (cut (d s)).2)
  have hf (s) : f (undirect.on s) = s((cut s).1, (cut s).2) := (key _ _).mp (hd _)
  refine ⟨.ofBijective f ⟨fun s t h => ?_, fun z => ?_⟩, hf⟩
  · rw [← hd s, ← hd t]; exact (key _ _).mpr h
  · induction z with
    | _ A B => exact ⟨undirect.on (cut.symm (A, B)), by rw [hf, Equiv.apply_symm_apply]⟩

/-! ### Two equal halves -/

/-- The tree without its marked directed edge. -/
def under (s : Shape directed) : Shape trees := base.on (undirect.on s)

lemma under_shape (d : directed.Str U) : under (shape d) = shape (F := trees) ⟨d.1.1, d.2.1⟩ := by
  rw [under, Hom.on_shape, Hom.on_shape]; rfl

lemma size_under (s : Shape directed) : size (under s) = size s := by
  rw [under, Hom.size_on, Hom.size_on]

/-- A marked edge of a tree of the shape of `G` can be found in `G`. -/
lemma exists_in {G : trees.Str U} {s : Shape directed} (h : under s = shape G) :
    ∃ u v, ∃ a : G.1.Adj u v, s = shape (F := directed) ⟨(G.1, u, v), G.2, a⟩ := by
  rw [← shape_out s, under_shape] at h
  rw [← shape_out s]
  obtain ⟨σ, h⟩ := shape_eq.mp h
  generalize out s = d at h
  obtain ⟨⟨H, u, v⟩, hd⟩ := d
  have h : H.comap σ.symm = G.1 := congrArg Subtype.val h
  refine ⟨σ u, σ v, ?_, shape_eq.mpr ⟨σ, Subtype.ext (Prod.ext h rfl)⟩⟩
  rw [← h]; simpa using hd.2

/-- The two halves are equal if and only if a symmetry exchanges the ends of the edge. -/
lemma rev_eq {G : trees.Str U} {u v : U} (a : G.1.Adj u v) :
    rev.on (shape (F := directed) ⟨(G.1, u, v), G.2, a⟩) = shape (F := directed) ⟨(G.1, u, v), G.2, a⟩ ↔
      ∃ σ : G.1 ≃g G.1, σ u = v ∧ σ v = u := by
  refine Iff.trans (Eq.congr_left (rev.on_shape _)) (shape_eq.trans ?_)
  constructor
  · rintro ⟨σ, h⟩
    have h₁ : G.1.comap σ.symm = G.1 := congrArg (fun t => t.1.1) h
    exact ⟨isoOf σ h₁, congrArg (fun t => t.1.2.2) h, congrArg (fun t => t.1.2.1) h⟩
  · rintro ⟨σ, h₁, h₂⟩
    exact ⟨σ.toEquiv, Subtype.ext (Prod.ext (comap_iso σ) (Prod.ext h₂ h₁))⟩

lemma rev_eq_iff (s : Shape directed) : rev.on s = s ↔ (cut s).1 = (cut s).2 := by
  rw [← cut.injective.eq_iff, cut_rev, Prod.ext_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.symm, h⟩⟩

/-- Two equal trees with a marked vertex, joined at these vertices. -/
def double (A : Shape maps) : Shape trees := under (cut.symm (A, A))

lemma size_double (A : Shape maps) : size (double A) = 2 * size A := by
  rw [double, size_under, size_cut, Equiv.apply_symm_apply, two_mul]

/-- Step 4. The shape of the half is determined by the tree. -/
theorem double_injective : Injective double := by
  intro A B h
  have rA : rev.on (cut.symm (A, A)) = cut.symm (A, A) := by
    rw [rev_eq_iff, Equiv.apply_symm_apply]
  have rB : rev.on (cut.symm (B, B)) = cut.symm (B, B) := by
    rw [rev_eq_iff, Equiv.apply_symm_apply]
  obtain ⟨u, v, a, eA⟩ := exists_in (shape_out (double A)).symm
  obtain ⟨x, y, b, eB⟩ := exists_in (h.symm.trans (shape_out (double A)).symm)
  have e : s(x, y) = s(u, v) := by
    rw [eA] at rA
    rw [eB] at rB
    exact one_exchange (out (double A)).2 a b ((rev_eq a).mp rA) ((rev_eq b).mp rB)
  have k : undirect.on (cut.symm (A, A)) = undirect.on (cut.symm (B, B)) := by
    have k : undirect.app _ ⟨((out (double A)).1, u, v), (out (double A)).2, a⟩ =
        undirect.app _ ⟨((out (double A)).1, x, y), (out (double A)).2, b⟩ :=
      Subtype.ext (Prod.ext rfl e.symm)
    rw [eA, eB]
    exact (undirect.on_shape _).trans ((congrArg shape k).trans (undirect.on_shape _).symm)
  have : cut.symm (A, A) = cut.symm (B, B) := by
    rcases (undirect_eq _ _).mp k with k | k
    · exact k
    · rwa [rA] at k
  exact congrArg Prod.fst (cut.symm.injective this)

/-- Step 4. The trees in which a symmetry exchanges the ends of an edge are the doubles. -/
theorem exchange_iff (G : trees.Str U) : Exchange G.1 ↔ ∃ A, double A = shape G := by
  constructor
  · rintro ⟨σ, u, v, a, h⟩
    have r := (rev_eq (G := G) a).mpr ⟨σ, h⟩
    refine ⟨(cut (shape (F := directed) ⟨(G.1, u, v), G.2, a⟩)).1, ?_⟩
    have e := (rev_eq_iff _).mp r
    rw [double]
    conv_lhs => enter [1, 2, 2]; rw [e]
    rw [Prod.mk.eta, Equiv.symm_apply_apply]
    exact under_shape _
  · rintro ⟨A, h⟩
    obtain ⟨u, v, a, e⟩ := exists_in h
    have r : rev.on (cut.symm (A, A)) = cut.symm (A, A) := by
      rw [rev_eq_iff, Equiv.apply_symm_apply]
    rw [e] at r
    obtain ⟨σ, h⟩ := (rev_eq a).mp r
    exact ⟨σ, u, v, a, h⟩

end
end Arche.Lessons.Next.N7Series.TwinEdges
