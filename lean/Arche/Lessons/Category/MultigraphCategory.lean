import Arche.Lessons.Category.Thin
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
Directed multigraphs, their homomorphisms, and the graph of a category (issue 487). `K.comp f g` is the
prose `g ∘ f`. Mathlib's category of quivers is not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.MultigraphCategory

open CategoryTheory Arche.Lessons.Category.Thin

universe u v u' v' w w'

/-- cat.graphs.multigraph. Vertices, edges, sources and targets. -/
structure Graph : Type (max (u + 1) (w + 1)) where
  V : Type u
  E : Type w
  s : E → V
  t : E → V

/-- cat.graphs.multigraph. The two compatibility conditions on a pair of functions. -/
structure Hom (G : Graph.{u, w}) (H : Graph.{u', w'}) where
  onV : G.V → H.V
  onE : G.E → H.E
  source : H.s ∘ onE = onV ∘ G.s
  target : H.t ∘ onE = onV ∘ G.t

variable {G H K L : Graph.{u, w}}

/-- Homomorphisms with equal components are equal, for graphs in any universes. -/
theorem Hom.eq {G : Graph.{u, w}} {H : Graph.{u', w'}} {f g : Hom G H} (hV : f.onV = g.onV) (hE : f.onE = g.onE) : f = g := by
  obtain ⟨fV, fE, _, _⟩ := f
  obtain ⟨gV, gE, _, _⟩ := g
  obtain rfl : fV = gV := hV
  obtain rfl : fE = gE := hE
  rfl

/-- cat.graphs.multigraph, the example. Two vertices and two edges, both from `false` to `true`. -/
def twoEdges : Graph.{0, 0} := ⟨Bool, Bool, fun _ => false, fun _ => true⟩

/-- cat.graphs.multigraph, the example. The same two vertices and no edges. -/
def noEdges : Graph.{0, 0} := ⟨Bool, Empty, Empty.elim, Empty.elim⟩

/-- cat.graphs.multigraph, the example. Neither component determines the other. -/
theorem component_counts :
    ((∀ f : Hom twoEdges twoEdges, ∀ x, f.onV x = x) ∧ Nat.card (Hom twoEdges twoEdges) = 4) ∧
    (∀ f g : Hom noEdges noEdges, f.onE = g.onE) ∧ Nat.card (Hom noEdges noEdges) = 4 := by
  have fixed (f : Hom twoEdges twoEdges) : ∀ x, f.onV x = x
    | false => (congrFun f.source false).symm
    | true => (congrFun f.target false).symm
  have empty (f g : Hom noEdges noEdges) : f.onE = g.onE := funext fun e => e.elim
  have four : Nat.card (Bool → Bool) = 4 := by simp
  refine ⟨⟨fixed, ?_⟩, empty, ?_⟩
  · let edges : Hom twoEdges twoEdges ≃ (Bool → Bool) :=
      { toFun := fun f => f.onE
        invFun := fun k => ⟨fun x => x, k, rfl, rfl⟩
        left_inv := fun f => Hom.eq (funext fun x => (fixed f x).symm) rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr edges).trans four
  · let vertices : Hom noEdges noEdges ≃ (Bool → Bool) :=
      { toFun := fun f => f.onV
        invFun := fun k => ⟨k, fun e => e, funext fun e => e.elim, funext fun e => e.elim⟩
        left_inv := fun f => Hom.eq rfl (empty _ f)
        right_inv := fun _ => rfl }
    exact (Nat.card_congr vertices).trans four

/-- cat.graphs.category.proof step 1. -/
def Hom.one (G : Graph.{u, w}) : Hom G G := ⟨fun x => x, fun e => e, rfl, rfl⟩

/-- cat.graphs.category.proof step 2. Move one function past one homomorphism at a time. -/
theorem past {E₁ E₂ E₃ V₁ V₂ V₃ : Type*} {r₁ : E₁ → V₁} {r₂ : E₂ → V₂} {r₃ : E₃ → V₃}
    {fE : E₁ → E₂} {gE : E₂ → E₃} {fV : V₁ → V₂} {gV : V₂ → V₃}
    (hg : r₃ ∘ gE = gV ∘ r₂) (hf : r₂ ∘ fE = fV ∘ r₁) :
    r₃ ∘ (gE ∘ fE) = (gV ∘ fV) ∘ r₁ := by
  calc
    r₃ ∘ (gE ∘ fE) = (r₃ ∘ gE) ∘ fE := rfl
    _ = (gV ∘ r₂) ∘ fE := by rw [hg]
    _ = gV ∘ (r₂ ∘ fE) := rfl
    _ = gV ∘ (fV ∘ r₁) := by rw [hf]
    _ = (gV ∘ fV) ∘ r₁ := rfl

/-- cat.graphs.category.proof step 2. The composite `g ∘ f`, for sources and for targets. -/
def Hom.after (g : Hom H K) (f : Hom G H) : Hom G K where
  onV := g.onV ∘ f.onV
  onE := g.onE ∘ f.onE
  source := past g.source f.source
  target := past g.target f.target

/-- cat.graphs.category.proof step 3. The laws hold in each component. -/
theorem hom_laws :
    (∀ (f : Hom G H) (g : Hom H K) (h : Hom K L), h.after (g.after f) = (h.after g).after f) ∧
    ∀ f : Hom G H, f.after (Hom.one G) = f ∧ (Hom.one H).after f = f := by
  refine ⟨fun f g h => Hom.eq ?_ ?_, fun f => ⟨Hom.eq ?_ ?_, Hom.eq ?_ ?_⟩⟩
  · exact funext fun x => Eq.refl (h.onV (g.onV (f.onV x)))
  · exact funext fun e => Eq.refl (h.onE (g.onE (f.onE e)))
  · exact funext fun x => Eq.refl (f.onV x)
  · exact funext fun e => Eq.refl (f.onE e)
  · exact funext fun x => Eq.refl (f.onV x)
  · exact funext fun e => Eq.refl (f.onE e)

/-- cat.graphs.category.proof steps 1–3. -/
theorem graph_category :
    (∀ G : Graph.{u, w}, ∃ i : Hom G G, (∀ x, i.onV x = x) ∧ ∀ e, i.onE e = e) ∧
    (∀ (G H K : Graph.{u, w}) (f : Hom G H) (g : Hom H K),
      ∃ k : Hom G K, k.onV = g.onV ∘ f.onV ∧ k.onE = g.onE ∘ f.onE) ∧
    ∃ C : CatOn (fun G H : Graph.{u, w} => Hom G H),
      (∀ G, (∀ x, (C.id G).onV x = x) ∧ ∀ e, (C.id G).onE e = e) ∧
      ∀ (G H K : Graph.{u, w}) (f : Hom G H) (g : Hom H K),
        (C.comp f g).onV = g.onV ∘ f.onV ∧ (C.comp f g).onE = g.onE ∘ f.onE :=
  ⟨fun G => ⟨Hom.one G, fun _ => rfl, fun _ => rfl⟩,
    fun _ _ _ f g => ⟨g.after f, rfl, rfl⟩,
    ⟨{ id := Hom.one
       comp := fun f g => g.after f
       id_comp := fun {_ H} f => ((hom_laws (K := H) (L := H)).2 f).1
       comp_id := fun {_ H} f => ((hom_laws (K := H) (L := H)).2 f).2
       assoc := hom_laws.1 },
     fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩⟩

section Underlying

/-- cat.graphs.underlying. The edges are all the arrows, each with its two ends. -/
def under {P : Type u} {Ar : P → P → Type v} (_ : CatOn Ar) : Graph.{u, max u v} where
  V := P
  E := Σ a b, Ar a b
  s e := e.1
  t e := e.2.1

/-- cat.graphs.underlying.proof step 1. Only the ends of the images are used. -/
def ofFunctor {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    Hom (under (CatOn.ofCategory C)) (under (CatOn.ofCategory D)) where
  onV := F.obj
  onE e := ⟨F.obj e.1, F.obj e.2.1, F.map e.2.2⟩
  source := rfl
  target := rfl

/-- An isomorphism of graphs: a homomorphism that is bijective on vertices and on edges. -/
def SameGraph (G : Graph.{u, w}) (H : Graph.{u', w'}) : Prop :=
  ∃ f : Hom G H, Function.Bijective f.onV ∧ Function.Bijective f.onE

/-- cat.graphs.underlying. One vertex and no edges. -/
def dot : Graph.{0, 0} := ⟨Unit, Empty, Empty.elim, Empty.elim⟩

/-- cat.graphs.underlying.proof step 2. Identities give loops and composites give edges. -/
theorem loops {P : Type u} {Ar : P → P → Type v} (K : CatOn Ar) :
    (∀ a, ∃ e, (under K).s e = a ∧ (under K).t e = a) ∧
    (∀ e e', (under K).t e = (under K).s e' →
      ∃ k, (under K).s k = (under K).s e ∧ (under K).t k = (under K).t e') ∧
    ¬ SameGraph (under K) dot := by
  have loop (a : P) : ∃ e, (under K).s e = a ∧ (under K).t e = a := ⟨⟨a, a, K.id a⟩, rfl, rfl⟩
  refine ⟨loop, ?_, ?_⟩
  · rintro ⟨a, b, f⟩ ⟨b', c, g⟩ h
    obtain rfl : b = b' := h
    exact ⟨⟨a, c, K.comp f g⟩, rfl, rfl⟩
  · rintro ⟨f, ⟨_, onto⟩, _⟩
    obtain ⟨a, _⟩ := onto ()
    obtain ⟨e, _⟩ := loop a
    exact (f.onE e).elim

/-- cat.graphs.underlying, part 3. The two loops. -/
inductive Loop : Type
  | p
  | q

/-- cat.graphs.underlying, part 3. One vertex with the two loops. -/
def two : Graph.{0, 0} := ⟨Unit, Loop, fun _ => (), fun _ => ()⟩

/-- The table with identity `p` and the given value of `q ∘ q`. -/
def table (qq : Loop) : Loop → Loop → Loop
  | .p, x => x
  | .q, .p => .q
  | .q, .q => qq

/-- cat.graphs.underlying.proof step 3. If one factor is `p` it can be left out, and one case is
left. -/
theorem table_assoc (qq : Loop) (x y z : Loop) :
    table qq (table qq x y) z = table qq x (table qq y z) := by
  have right (x : Loop) : table qq x .p = x := by cases x <;> rfl
  cases x with
  | p => rfl
  | q => cases y with
    | p => rfl
    | q => cases z with
      | p => rw [right, right]
      | q => cases qq <;> rfl

/-- cat.graphs.underlying.proof step 3. A category on one object for each value of `q ∘ q`. -/
def onLoops (qq : Loop) : CatOn (fun _ _ : Unit => Loop) where
  id _ := .p
  comp x y := table qq x y
  id_comp _ := rfl
  comp_id x := by cases x <;> rfl
  assoc x y z := table_assoc qq x y z

/-- Exchange the two letters. -/
def exchange : Loop → Loop
  | .p => .q
  | .q => .p

theorem exchange_exchange (x : Loop) : exchange (exchange x) = x := by cases x <;> rfl

/-- cat.graphs.underlying.proof step 5. The table of `P` with the two letters exchanged. -/
def swapped : CatOn (fun _ _ : Unit => Loop) where
  id _ := .q
  comp x y := exchange (table .p (exchange x) (exchange y))
  id_comp x := exchange_exchange x
  comp_id x := by cases x <;> rfl
  assoc x y z := by
    rw [exchange_exchange, exchange_exchange, table_assoc]

/-- Every category on these two arrows has the graph of the two loops. -/
theorem same_graph (K : CatOn (fun _ _ : Unit => Loop)) : SameGraph two (under K) := by
  refine ⟨⟨fun x => x, fun e => ⟨(), (), e⟩, rfl, rfl⟩, ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩, ?_, ?_⟩
  · intro e e' h
    cases h
    rfl
  · rintro ⟨_, _, e⟩
    exact ⟨e, rfl⟩

variable {J K : CatOn (fun _ _ : Unit => Loop)}

/-- What a functor between two categories on the two loops does to the loops. -/
def onLoop (F : @Functor Unit J.toCategory Unit K.toCategory) : Loop → Loop :=
  @CategoryTheory.Functor.map Unit J.toCategory Unit K.toCategory F () ()

/-- It preserves the identity and the composites. -/
theorem onLoop_laws (F : @Functor Unit J.toCategory Unit K.toCategory) :
    onLoop F (J.id ()) = K.id () ∧
    ∀ x y : Loop, onLoop F (J.comp (a := ()) (b := ()) (c := ()) x y) =
      K.comp (a := ()) (b := ()) (c := ()) (onLoop F x) (onLoop F y) :=
  ⟨@CategoryTheory.Functor.map_id Unit J.toCategory Unit K.toCategory F (),
    fun x y =>
      @CategoryTheory.Functor.map_comp Unit J.toCategory Unit K.toCategory F () () () x y⟩

/-- cat.graphs.underlying.proof step 4. Such a functor sends `q ∘ q = p` to `q ∘ q = q`. -/
theorem no_functor (F : @Functor Unit (onLoops .p).toCategory Unit (onLoops .q).toCategory) :
    ¬ Function.Injective (onLoop F) := by
  intro inj
  have hp : onLoop F .p = .p := (onLoop_laws F).1
  have hq : onLoop F .q = .q := by
    cases h : onLoop F .q with
    | p => cases inj (h.trans hp.symm)
    | q => rfl
  have clash : Loop.p = Loop.q := by
    calc
      Loop.p = onLoop F .p := hp.symm
      _ = onLoop F (table .p .q .q) := rfl
      _ = table .q (onLoop F .q) (onLoop F .q) := (onLoop_laws F).2 .q .q
      _ = .q := by rw [hq]; rfl
  cases clash

/-- cat.graphs.underlying.proof step 5. Exchanging the loops is a homomorphism of graphs. -/
def swap : Hom two two := ⟨fun x => x, exchange, rfl, rfl⟩

/-- cat.graphs.underlying.proof steps 1–5. -/
theorem underlying :
    (∀ (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] (F : C ⥤ D),
      ∃ φ : Hom (under (CatOn.ofCategory C)) (under (CatOn.ofCategory D)), φ.onV = F.obj ∧
        ∀ (a b : C) (f : a ⟶ b), φ.onE ⟨a, b, f⟩ = ⟨F.obj a, F.obj b, F.map f⟩) ∧
    (∀ (P : Type u) (Ar : P → P → Type v) (K : CatOn Ar),
      (∀ a, ∃ e, (under K).s e = a ∧ (under K).t e = a) ∧
      (∀ e e', (under K).t e = (under K).s e' →
        ∃ k, (under K).s k = (under K).s e ∧ (under K).t k = (under K).t e') ∧
      ¬ SameGraph (under K) dot) ∧
    (∃ P Q : CatOn (fun _ _ : Unit => Loop),
      SameGraph two (under P) ∧ SameGraph two (under Q) ∧ P.id () = .p ∧ Q.id () = .p ∧
      P.comp (a := ()) (b := ()) (c := ()) .q .q = .p ∧
      Q.comp (a := ()) (b := ()) (c := ()) .q .q = .q ∧
      (∀ F : @Functor Unit P.toCategory Unit Q.toCategory,
        ¬ Function.Bijective (onLoop F)) ∧
      ∃ φ : Hom two two, φ.onE .p = .q ∧ φ.onE .q = .p ∧
        ¬ ∃ F : @Functor Unit P.toCategory Unit P.toCategory,
          onLoop F = φ.onE) ∧
    ∃ K : CatOn (fun _ _ : Unit => Loop), SameGraph two (under K) ∧ K.id () = .q := by
  refine ⟨fun C _ D _ F => ⟨ofFunctor F, rfl, fun _ _ _ => rfl⟩, fun _ _ => loops,
    ⟨onLoops .p, onLoops .q, same_graph _, same_graph _, rfl, rfl, rfl, rfl,
      fun F h => no_functor F h.1, swap, rfl, rfl, ?_⟩, swapped, same_graph _, rfl⟩
  rintro ⟨F, h⟩
  have hp : onLoop F .p = .p := (onLoop_laws F).1
  rw [h] at hp
  cases hp

end Underlying

end Arche.Lessons.Category.MultigraphCategory
