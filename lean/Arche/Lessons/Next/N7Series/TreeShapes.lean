import Arche.Lessons.Examples.SharedUnlabelled
import Arche.Lessons.Species.RootCuts

/-!
Shapes. Two structures have the same shape if a bijection of the points carries one to the other.
The shape of a pair of structures is the pair of the shapes, and the shape of a set of structures is
the collection of the shapes. So a tree with a marked vertex has the shape of a collection of such
trees, and a tree with a marked directed edge has the shape of an ordered pair of them.
The cuts of the trees are those of `Species/EdgeCuts.lean` and `Species/RootCuts.lean`.
-/

namespace Arche.Lessons.Next.N7Series.TreeShapes
open Species Species.Shared Species.Shared.Joyal Species.ParentMaps Species.Markings
open Species.EdgeCuts Species.RootCuts Function
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {F G H : Joyal} {U V : Type} [Finite U] [Finite V]

/-! ### Shapes -/

/-- Structures on `{1, …, n}` and on `{1, …, m}` that correspond to each other. -/
def same (F : Joyal) : Setoid (Σ n, F.Str (Fin n)) where
  r a b := ∃ σ : Fin a.1 ≃ Fin b.1, F.map σ a.2 = b.2
  iseqv := ⟨fun a => ⟨.refl _, F.map_id _⟩,
    fun ⟨σ, h⟩ => ⟨σ.symm, by rw [← h, F.map_symm_map]⟩,
    fun ⟨σ, h⟩ ⟨τ, k⟩ => ⟨σ.trans τ, by rw [F.map_comp, h, k]⟩⟩

/-- The shapes of the structures of `F`. -/
def Shape (F : Joyal) : Type := Quotient (same F)

/-- The shape of a structure. -/
def shape (a : F.Str U) : Shape F := Quotient.mk _ ⟨Nat.card U, F.map (Finite.equivFin U) a⟩

lemma shape_eq {a : F.Str U} {b : F.Str V} : shape a = shape b ↔ ∃ σ : U ≃ V, F.map σ a = b := by
  constructor
  · intro h
    obtain ⟨σ, h⟩ := Quotient.exact h
    refine ⟨((Finite.equivFin U).trans σ).trans (Finite.equivFin V).symm, ?_⟩
    rw [F.map_comp, F.map_comp]
    exact (congrArg _ h).trans (F.map_symm_map _ _)
  · rintro ⟨σ, rfl⟩
    refine Quotient.sound ⟨((Finite.equivFin U).symm.trans σ).trans (Finite.equivFin V), ?_⟩
    change F.map _ (F.map _ a) = F.map _ (F.map σ a)
    rw [F.map_comp, F.map_comp, F.map_symm_map]

lemma shape_map (σ : U ≃ V) (a : F.Str U) : shape (F.map σ a) = shape a :=
  (shape_eq.mpr ⟨σ, rfl⟩).symm

/-- The number of points. -/
def size : Shape F → ℕ := Quotient.lift (fun a => a.1) fun a b ⟨σ, _⟩ => by
  simpa using Nat.card_congr σ

@[simp] lemma size_shape (a : F.Str U) : size (shape a) = Nat.card U := rfl

lemma exists_out (s : Shape F) : ∃ a : F.Str (Fin (size s)), shape a = s := by
  induction s using Quotient.inductionOn with
  | _ a =>
    obtain ⟨n, a⟩ := a
    exact ⟨a, Quotient.sound ⟨(Finite.equivFin (Fin n)).symm, F.map_symm_map _ _⟩⟩

/-- A structure of a given shape. -/
def out (s : Shape F) : F.Str (Fin (size s)) := (exists_out s).choose

@[simp] lemma shape_out (s : Shape F) : shape (out s) = s := (exists_out s).choose_spec

lemma exists_shape (s : Shape F) {n : ℕ} (h : size s = n) : ∃ a : F.Str (Fin n), shape a = s := by
  subst h; exact exists_out s

instance (n : ℕ) : Finite {s : Shape F // size s = n} :=
  Finite.of_surjective (fun a : F.Str (Fin n) => ⟨shape a, by simp⟩) fun s =>
    (exists_shape s.1 s.2).imp fun _ h => Subtype.ext h

/-- The number of shapes with `n` points. -/
def num (F : Joyal) (n : ℕ) : ℕ := Nat.card {s : Shape F // size s = n}

/-- A natural map between structures gives a map between shapes. -/
structure Hom (F G : Joyal) where
  /-- The map on each finite set. -/
  app : (U : Type) → [Finite U] → F.Str U → G.Str U
  nat : ∀ {U V : Type} [Finite U] [Finite V] (σ : U ≃ V) (a : F.Str U),
    app V (F.map σ a) = G.map σ (app U a)

/-- The map between shapes. -/
def Hom.on (f : Hom F G) (s : Shape F) : Shape G := shape (f.app _ (out s))

@[simp] lemma Hom.on_shape (f : Hom F G) (a : F.Str U) : f.on (shape a) = shape (f.app U a) := by
  obtain ⟨σ, h⟩ := shape_eq.mp (shape_out (shape a))
  exact shape_eq.mpr ⟨σ, by rw [← f.nat, h]⟩

@[simp] lemma Hom.size_on (f : Hom F G) (s : Shape F) : size (f.on s) = size s :=
  (size_shape _).trans (Nat.card_fin _)

/-- An isomorphism as a natural map. -/
def hom (e : Iso F G) : Hom F G := ⟨fun U _ => e.app U, e.nat⟩

/-- Isomorphic species have the same shapes. -/
def onIso (e : Iso F G) : Shape F ≃ Shape G where
  toFun := (hom e).on
  invFun := (hom e.symm).on
  left_inv s := by
    rw [← shape_out s, Hom.on_shape, Hom.on_shape]
    exact congrArg shape ((e.app _).symm_apply_apply _)
  right_inv s := by
    rw [← shape_out s, Hom.on_shape, Hom.on_shape]
    exact congrArg shape ((e.app _).apply_symm_apply _)

lemma onIso_shape (e : Iso F G) (a : F.Str U) : onIso e (shape a) = shape (e.app U a) :=
  (hom e).on_shape a

lemma size_onIso (e : Iso F G) (s : Shape F) : size (onIso e s) = size s := (hom e).size_on s

lemma num_iso (e : Iso F G) (n : ℕ) : num F n = num G n :=
  Nat.card_congr ((onIso e).subtypeEquiv fun s => by rw [size_onIso])

/-! ### Pairs -/

/-- The shapes of the two structures of a product. -/
def pair (t : (mul F G).Str U) : Shape F × Shape G := (shape t.2.1, shape t.2.2)

lemma pair_map (σ : U ≃ V) (t : (mul F G).Str U) : pair ((mul F G).map σ t) = pair t :=
  Prod.ext (shape_map _ _) (shape_map _ _)

/-- The shapes of the two parts determine the shape of the whole. -/
lemma shape_eq_of_pair {t : (mul F G).Str U} {t' : (mul F G).Str V} (h : pair t = pair t') :
    shape t = shape t' := by
  obtain ⟨S, a, b⟩ := t
  obtain ⟨T, a', b'⟩ := t'
  obtain ⟨σ, hσ⟩ := shape_eq.mp (congrArg Prod.fst h)
  obtain ⟨τ, hτ⟩ := shape_eq.mp (congrArg Prod.snd h)
  let ρ : U ≃ V := (Equiv.Set.sumCompl S).symm.trans ((σ.sumCongr τ).trans (Equiv.Set.sumCompl T))
  have r₁ (x : S) : ρ x = σ x := by
    simp [ρ, Equiv.Set.sumCompl_symm_apply]
  have r₂ (x : (Sᶜ : Set U)) : ρ x = τ x := by
    simp [ρ, Equiv.Set.sumCompl_symm_apply_compl]
  have e : ρ.symm ⁻¹' S = T := by
    ext y
    obtain ⟨x, rfl⟩ := ρ.surjective y
    rw [Set.mem_preimage, Equiv.symm_apply_apply]
    by_cases hx : x ∈ S
    · exact iff_of_true hx (by rw [r₁ ⟨x, hx⟩]; exact Subtype.property _)
    · exact iff_of_false hx (by rw [r₂ ⟨x, hx⟩]; exact (τ ⟨x, hx⟩).2)
  refine shape_eq.mpr ⟨ρ, mul_ext e ?_ ?_⟩
  · refine Eq.trans ?_ hσ
    exact (F.map_comp _ _ _).symm.trans (F.map_eq_map (fun x => Subtype.ext (r₁ x)) a)
  · refine Eq.trans ?_ hτ
    exact (G.map_comp _ _ _).symm.trans (G.map_eq_map (fun x => Subtype.ext (r₂ x)) b)

/-- Each pair of shapes occurs. -/
lemma exists_pair (A : Shape F) (B : Shape G) :
    ∃ t : (mul F G).Str (Fin (size A) ⊕ Fin (size B)), pair t = (A, B) := by
  let σ : Fin (size A) ≃ (Set.range Sum.inl : Set (Fin (size A) ⊕ Fin (size B))) :=
    Equiv.ofInjective _ Sum.inl_injective
  let τ : Fin (size B) ≃ ((Set.range Sum.inl)ᶜ : Set (Fin (size A) ⊕ Fin (size B))) :=
    (Equiv.ofInjective _ Sum.inr_injective).trans (castSet Set.compl_range_inl.symm)
  refine ⟨⟨Set.range Sum.inl, F.map σ (out A), G.map τ (out B)⟩, Prod.ext ?_ ?_⟩
  · exact (shape_map _ _).trans (shape_out A)
  · exact (shape_map _ _).trans (shape_out B)

/-- The shapes of the pairs are the pairs of shapes. -/
def pairs : Shape (mul F G) ≃ Shape F × Shape G :=
  .ofBijective (fun s => pair (out s)) (by
    constructor
    · intro s t h
      rw [← shape_out s, ← shape_out t]
      exact shape_eq_of_pair h
    · rintro ⟨A, B⟩
      obtain ⟨t, h⟩ := exists_pair A B
      obtain ⟨σ, e⟩ := shape_eq.mp (shape_out (shape t))
      exact ⟨shape t, ((pair_map σ _).symm.trans (congrArg pair e)).trans h⟩)

lemma pairs_shape (t : (mul F G).Str U) : pairs (shape t) = pair t := by
  obtain ⟨σ, e⟩ := shape_eq.mp (shape_out (shape t))
  change pair (out (shape t)) = _
  rw [← pair_map σ, e]

lemma size_pairs (s : Shape (mul F G)) : size s = size (pairs s).1 + size (pairs s).2 := by
  rw [← shape_out s, pairs_shape, size_shape]
  change _ = Nat.card _ + Nat.card _
  rw [← Nat.card_sum]
  exact (Nat.card_congr (Equiv.Set.sumCompl _)).symm

/-! ### Sets of structures -/

/-- One set of structures, without a condition on the number. -/
abbrev setsOf (G : Joyal) : Joyal := comp (ofSize fun _ => True) G

instance (s : Setoid U) : Fintype (Quotient s) := Fintype.ofFinite _

/-- The collection of the shapes of the structures on the blocks. -/
def collection (t : (setsOf G).Str U) : Multiset (Shape G) :=
  Finset.univ.val.map fun q : Quotient t.1 => shape (t.2.2 q)

lemma map_univ_congr {I J : Type} [Fintype I] [Fintype J] {α : Type} (e : I ≃ J) (f : J → α) :
    Finset.univ.val.map (f ∘ e) = Finset.univ.val.map f := by
  rw [← Multiset.map_map]
  exact congrArg (Multiset.map f) (congrArg Finset.val (Finset.map_univ_equiv e))

lemma collection_map (σ : U ≃ V) (t : (setsOf G).Str U) :
    collection ((setsOf G).map σ t) = collection t := by
  refine Eq.trans ?_ (map_univ_congr (blocks σ t.1).symm fun q => shape (t.2.2 q))
  exact Multiset.map_congr rfl fun q _ => shape_map (onBlock σ t.1 q) _

/-- The collection of the shapes determines the shape of the whole. -/
lemma shape_eq_of_collection {t : (setsOf G).Str U} {t' : (setsOf G).Str V}
    (h : collection t = collection t') : shape t = shape t' := by
  obtain ⟨s, a, b⟩ := t
  obtain ⟨s', a', b'⟩ := t'
  -- a bijection between the blocks that keeps the shapes
  obtain ⟨τ, hτ⟩ : ∃ τ : Quotient s ≃ Quotient s', ∀ q, shape (b' (τ q)) = shape (b q) :=
    Examples.SharedUnlabelled.match_values _ _ h
  choose β hβ using fun q => shape_eq.mp (hτ q).symm
  let ρ : U ≃ V := (Equiv.sigmaFiberEquiv (Quotient.mk s)).symm.trans
    ((Equiv.sigmaCongr τ β).trans (Equiv.sigmaFiberEquiv (Quotient.mk s')))
  have r (q) (x : Block s q) : ρ x.1 = (β q x).1 := by obtain ⟨x, rfl⟩ := x; rfl
  have r' (x : U) : Quotient.mk s' (ρ x) = τ (Quotient.mk s x) := by
    rw [r _ ⟨x, rfl⟩]; exact (β _ _).2
  have e : moveSetoid ρ s = s' := by
    refine Setoid.ext fun x y => ?_
    obtain ⟨x, rfl⟩ := ρ.surjective x
    obtain ⟨y, rfl⟩ := ρ.surjective y
    rw [Setoid.comap_rel, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (Quotient.eq (r := s'))
    · rw [r', r']; exact congrArg τ (Quotient.sound h)
    · rw [r', r'] at h; exact Quotient.exact (τ.injective h)
  refine shape_eq.mpr ⟨ρ, comp_ext e (ofSize_ext _ _) fun y => ?_⟩
  obtain ⟨x, rfl⟩ := ρ.surjective y
  have key (q q') (h : τ q = q') (γ : Block s q ≃ Block s' q') (hγ : ∀ z, (γ z).1 = ρ z.1) :
      G.map γ (b q) = b' q' := by
    subst h
    rw [← hβ q]
    exact G.map_eq_map (fun z => Subtype.ext ((hγ z).trans (r q z))) _
  refine (G.map_comp _ _ _).symm.trans (key _ _ ?_ _ fun z => rfl)
  change τ (Quotient.mk s (ρ.symm (ρ x))) = _
  rw [Equiv.symm_apply_apply, r']

/-- Each collection of shapes with at least one point occurs. -/
lemma exists_collection (S : Multiset (Shape G)) (hS : ∀ A ∈ S, size A ≠ 0) :
    ∃ s : Shape (setsOf G), collection (out s) = S := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep S
  let I := Fin l.length
  let f : I → Shape G := l.get
  have hf : Finset.univ.val.map f = (l : Multiset (Shape G)) := by
    rw [Fin.univ_val_map]; exact congrArg _ (List.ofFn_get l)
  have pos (i : I) : size (f i) ≠ 0 := hS _ (List.get_mem l i)
  let W := Σ i : I, Fin (size (f i))
  have sur : Surjective (Sigma.fst : W → I) := fun i =>
    ⟨⟨i, ⟨0, Nat.pos_of_ne_zero (pos i)⟩⟩, rfl⟩
  let s : Setoid W := Setoid.ker Sigma.fst
  let τ : Quotient s ≃ I := Setoid.quotientKerEquivOfSurjective _ sur
  have hτ (x : W) : τ (Quotient.mk s x) = x.1 := rfl
  let β (q : Quotient s) : Block s q ≃ Fin (size (f (τ q))) :=
    (Equiv.subtypeEquivRight fun x => by rw [← hτ, τ.injective.eq_iff]).trans
      (Equiv.sigmaSubtype (τ q))
  let t : (setsOf G).Str W := ⟨s, ⟨trivial⟩, fun q => G.map (β q).symm (out (f (τ q)))⟩
  refine ⟨shape t, ?_⟩
  obtain ⟨σ, e⟩ := shape_eq.mp (shape_out (shape t))
  rw [← collection_map σ, e]
  refine Eq.trans ?_ ((map_univ_congr τ f).trans hf)
  exact Multiset.map_congr rfl fun q _ => (shape_map _ _).trans (shape_out _)

/-- If there is no structure on the empty set, then the shapes of the sets of structures are the
collections of shapes. -/
def collections (h : ∀ A : Shape G, size A ≠ 0) : Shape (setsOf G) ≃ Multiset (Shape G) :=
  .ofBijective (fun s => collection (out s)) ⟨fun s t e => by
    rw [← shape_out s, ← shape_out t]; exact shape_eq_of_collection e,
    fun S => exists_collection S fun A _ => h A⟩

lemma size_collections (h : ∀ A : Shape G, size A ≠ 0) (s : Shape (setsOf G)) :
    size s = ((collections h s).map size).sum := by
  change size s = ((collection (out s)).map size).sum
  rw [collection, Multiset.map_map]
  change _ = ∑ q : Quotient (out s).1, Nat.card (Block (out s).1 q)
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv _), Nat.card_fin]

/-! ### Trees with a marked vertex -/

/-- A tree with a marked vertex has a vertex. -/
lemma size_maps (A : Shape maps) : size A ≠ 0 := by
  obtain ⟨_, o, _⟩ := out A
  exact fun e => (e ▸ o).elim0

/-- Remove the marked vertex, and mark its former neighbours. The shapes of trees with a marked
vertex are the collections of such shapes, and the size becomes smaller by one. -/
theorem root_collections : ∃ e : Shape maps ≃ Multiset (Shape maps),
    ∀ s, size s = ((e s).map size).sum + 1 := by
  have one (a : Shape point) : size a = 1 := (Nat.card_fin _).symm.trans (out a).1
  have : Unique (Shape point) := ⟨⟨shape (F := point) (U := Fin 1) ⟨Nat.card_fin 1⟩⟩, fun a => by
    obtain ⟨b, rfl⟩ := exists_shape a (one a)
    exact congrArg shape (point_ext _ _)⟩
  let e₁ := (onIso rootIso).symm.trans pairs
  let e₂ := (onIso (forestsIso fun _ => True)).symm.trans (collections size_maps)
  refine ⟨(e₁.trans (Equiv.uniqueProd _ _)).trans e₂, fun s => ?_⟩
  have h₁ : size s = size (e₁ s).1 + size (e₁ s).2 := by
    refine Eq.trans ?_ (size_pairs _)
    exact (size_onIso rootIso.symm s).symm
  have h₂ (t) : size t = ((e₂ t).map size).sum := by
    refine Eq.trans ?_ (size_collections size_maps _)
    exact (size_onIso (forestsIso fun _ => True).symm t).symm
  rw [h₁, one, add_comm, h₂]
  rfl

end
end Arche.Lessons.Next.N7Series.TreeShapes
