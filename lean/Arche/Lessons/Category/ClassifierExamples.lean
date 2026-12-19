import Arche.Lessons.Category.CountableExponentials
import Arche.Lessons.Category.TruthValues

/-!
Subobject classifiers of pairs of sets, graphs, sets with an idempotent, pointed sets and some of the
sets (issue 522). In Lean, `f ≫ g` is the prose `g ∘ f`. Monic arrows, pullbacks and characteristic
arrows are found by hand with the small test objects of the written proofs.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.ClassifierExamples

open CategoryTheory Arche.Lessons.Category.Universal IsomorphismRules PullbackLaws SubobjectMeets
  TerminalObjects Classifiers Transposes TruthValues

universe v u w v' u'

/-! ### cat.classifiers.pairs -/

section Pairs

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- cat.classifiers.pairs.proof step 1. -/
theorem pairMonic {S X : C × D} (m : S ⟶ X) : Mono m ↔ Mono m.1 ∧ Mono m.2 := by
  constructor
  · intro mono
    constructor
    · refine ⟨fun {T} a b h => ?_⟩
      have same := mono.right_cancellation (Z := (T, S.2)) (a, 𝟙 S.2) (b, 𝟙 S.2) (Prod.ext h rfl)
      exact congrArg Prod.fst same
    · refine ⟨fun {T} a b h => ?_⟩
      have same := mono.right_cancellation (Z := (S.1, T)) (𝟙 S.1, a) (𝟙 S.1, b) (Prod.ext rfl h)
      exact congrArg Prod.snd same
  · rintro ⟨one, two⟩
    exact ⟨fun a b h => Prod.ext (one.right_cancellation _ _ (congrArg Prod.fst h))
      (two.right_cancellation _ _ (congrArg Prod.snd h))⟩

/-- cat.classifiers.pairs.proof step 2. -/
theorem pairPullback {X Y W P : C × D} (f : X ⟶ W) (g : Y ⟶ W) (p : P ⟶ X) (q : P ⟶ Y) :
    Pullback f g p q ↔ Pullback f.1 g.1 p.1 q.1 ∧ Pullback f.2 g.2 p.2 q.2 := by
  constructor
  · intro h
    have first : p.1 ≫ f.1 = q.1 ≫ g.1 := congrArg Prod.fst h.comm
    have second : p.2 ≫ f.2 = q.2 ≫ g.2 := congrArg Prod.snd h.comm
    constructor
    · refine ⟨first, fun T a b e => ?_⟩
      obtain ⟨t, ⟨ta, tb⟩, only⟩ := h.mediate (T, P.2) (a, p.2) (b, q.2)
        (Prod.ext e second)
      have ta₁ : t.1 ≫ p.1 = a := congrArg Prod.fst ta
      have tb₁ : t.1 ≫ q.1 = b := congrArg Prod.fst tb
      refine ⟨t.1, ⟨ta₁, tb₁⟩, fun m hm => ?_⟩
      have one := only (t.1, 𝟙 P.2) ⟨Prod.ext ta₁ (Category.id_comp _),
        Prod.ext tb₁ (Category.id_comp _)⟩
      have two := only (m, 𝟙 P.2) ⟨Prod.ext hm.1 (Category.id_comp _), Prod.ext hm.2 (Category.id_comp _)⟩
      exact congrArg Prod.fst (two.trans one.symm)
    · refine ⟨second, fun T a b e => ?_⟩
      obtain ⟨t, ⟨ta, tb⟩, only⟩ := h.mediate (P.1, T) (p.1, a) (q.1, b)
        (Prod.ext first e)
      have ta₂ : t.2 ≫ p.2 = a := congrArg Prod.snd ta
      have tb₂ : t.2 ≫ q.2 = b := congrArg Prod.snd tb
      refine ⟨t.2, ⟨ta₂, tb₂⟩, fun m hm => ?_⟩
      have one := only (𝟙 P.1, t.2) ⟨Prod.ext (Category.id_comp _) ta₂,
        Prod.ext (Category.id_comp _) tb₂⟩
      have two := only (𝟙 P.1, m) ⟨Prod.ext (Category.id_comp _) hm.1, Prod.ext (Category.id_comp _) hm.2⟩
      exact congrArg Prod.snd (two.trans one.symm)
  · rintro ⟨one, two⟩
    refine ⟨Prod.ext one.comm two.comm, fun T a b e => ?_⟩
    obtain ⟨t, ht, only⟩ := one.mediate T.1 a.1 b.1 (congrArg Prod.fst e)
    obtain ⟨t', ht', only'⟩ := two.mediate T.2 a.2 b.2 (congrArg Prod.snd e)
    exact ⟨(t, t'), ⟨Prod.ext ht.1 ht'.1, Prod.ext ht.2 ht'.2⟩, fun m hm =>
      Prod.ext (only m.1 ⟨congrArg Prod.fst hm.1, congrArg Prod.fst hm.2⟩)
        (only' m.2 ⟨congrArg Prod.snd hm.1, congrArg Prod.snd hm.2⟩)⟩

theorem pairTerminal {T : C} {T' : D} (h : Terminal T) (h' : Terminal T') : Terminal ((T, T') : C × D) := by
  intro X
  obtain ⟨f, only⟩ := h X.1
  obtain ⟨g, only'⟩ := h' X.2
  exact ⟨(f, g), fun k => Prod.ext (only k.1) (only' k.2)⟩

variable {One Ω : C} {tr : One ⟶ Ω} {One' Ω' : D} {tr' : One' ⟶ Ω'}

/-- cat.classifiers.pairs.proof step 3. -/
theorem pairClassifier (h : Classifier tr) (h' : Classifier tr') :
    ∃ k : Classifier (C := C × D) (One := (One, One')) (Ω := (Ω, Ω')) (tr, tr'),
      ∀ {S X : C × D} (s : S ⟶ X) (hs : Mono s) (m : Mono s.1) (n : Mono s.2),
        k.char s hs = (h.char s.1 m, h'.char s.2 n) := by
  have one := pairTerminal h.one h'.one
  have classifies {S X : C × D} (s : S ⟶ X) (χ : X ⟶ (Ω, Ω')) :
      Pullback (S := (One, One')) χ (tr, tr') s (bang one S) ↔
        Pullback χ.1 tr s.1 (bang h.one S.1) ∧ Pullback χ.2 tr' s.2 (bang h'.one S.2) := by
    have e : bang one S = (bang h.one S.1, bang h'.one S.2) := sameInto one _ _
    rw [pairPullback, e]
  have only {S X : C × D} (s : S ⟶ X) (m : Mono s.1) (n : Mono s.2) (χ : X ⟶ (Ω, Ω'))
      (p : Pullback (S := (One, One')) χ (tr, tr') s (bang one S)) :
      χ = (h.char s.1 m, h'.char s.2 n) := by
    obtain ⟨a, b⟩ := (classifies s χ).mp p
    exact Prod.ext (h.unique s.1 m a) (h'.unique s.2 n b)
  have k : Classifier (C := C × D) (One := (One, One')) (Ω := (Ω, Ω')) (tr, tr') := by
    refine ⟨one, fun {S X} s hs => ?_⟩
    obtain ⟨m, n⟩ := (pairMonic s).mp hs
    exact ⟨(h.char s.1 m, h'.char s.2 n), (classifies s (h.char s.1 m, h'.char s.2 n)).mpr ⟨h.square s.1 m, h'.square s.2 n⟩, only s m n⟩
  exact ⟨k, fun s hs m n => only s m n _ (k.square s hs)⟩

end Pairs

/-- Every corner of sets has a pullback. -/
theorem setPullbacks : TradingLimits.HasPullbacks (Type u) := fun f g =>
  ⟨_, _, _, SeparatingTerminal.pullSet f g⟩

/-- A point of the pair `(Ω, Ω)`. -/
def twoPicks (z : Bool × Bool) : ((PUnit, PUnit) : Type u × Type u) ⟶ (ULift.{u} Bool, ULift.{u} Bool) :=
  (Classifiers.pick z.1, Classifiers.pick z.2)

/-- The classifier of pairs of sets. -/
theorem pairSets : Classifier (twoPicks.{u} (true, true)) :=
  (pairClassifier (setClassifier true) (setClassifier true)).choose

theorem noPairs : Initial ((PEmpty, PEmpty) : Type u × Type u) := fun _ =>
  ⟨(↾fun x => x.elim, ↾fun x => x.elim), fun _ => Prod.ext
    (ConcreteCategory.hom_ext _ _ fun x => x.elim) (ConcreteCategory.hom_ext _ _ fun x => x.elim)⟩

/-- cat.classifiers.pairs.proof step 4. -/
theorem pairsOfSets :
    TradingLimits.HasPullbacks (Type u × Type u) ∧ Classifier (twoPicks.{u} (true, true)) ∧
    Function.Bijective twoPicks.{u} ∧
    Nat.card (((PUnit, PUnit) : Type u × Type u) ⟶ (ULift.{u} Bool, ULift.{u} Bool)) = 4 ∧
    ∃ m : Mono (zero noPairs.{u} (PUnit, PUnit)), bot pairSets.{u} noPairs m = twoPicks (false, false) := by
  have points : Function.Bijective twoPicks.{u} := by
    refine ⟨fun z z' h => ?_, fun f => ⟨((f.1 .unit).down, (f.2 .unit).down), rfl⟩⟩
    have one := congrArg ULift.down (types_congr_hom (congrArg Prod.fst h) .unit)
    have two := congrArg ULift.down (types_congr_hom (congrArg Prod.snd h) .unit)
    exact Prod.ext one two
  refine ⟨fun {X Y W} f g => ?_, pairSets, points, ?_, ?_⟩
  · obtain ⟨P, p, q, h⟩ := setPullbacks f.1 g.1
    obtain ⟨P', p', q', h'⟩ := setPullbacks f.2 g.2
    exact ⟨(P, P'), (p, p'), (q, q'), (pairPullback f g _ _).mpr ⟨h, h'⟩⟩
  · rw [← Nat.card_congr (Equiv.ofBijective _ points)]
    simp
  · have l : Mono (zero noPairs.{u} (PUnit, PUnit)).1 := (Cancellation.monoSet _).mpr fun x => x.elim
    have r : Mono (zero noPairs.{u} (PUnit, PUnit)).2 := (Cancellation.monoSet _).mpr fun x => x.elim
    refine ⟨(pairMonic _).mpr ⟨l, r⟩, ?_⟩
    refine ((pairClassifier (setClassifier true) (setClassifier true)).choose_spec _ _ l r).trans ?_
    refine Prod.ext (bits fun x => ?_) (bits fun x => ?_)
    · exact Bool.eq_false_of_not_eq_true fun t => ((charAt true _ l x).mpr t).elim fun z _ => z.elim
    · exact Bool.eq_false_of_not_eq_true fun t => ((charAt true _ r x).mpr t).elim fun z _ => z.elim

/-- cat.classifiers.pairs, all four clauses. -/
theorem pairs :
    (∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D],
      (∀ {S X : C × D} (m : S ⟶ X), Mono m ↔ Mono m.1 ∧ Mono m.2) ∧
      (∀ {X Y W P : C × D} (f : X ⟶ W) (g : Y ⟶ W) (p : P ⟶ X) (q : P ⟶ Y), p ≫ f = q ≫ g →
        (Pullback f g p q ↔ Pullback f.1 g.1 p.1 q.1 ∧ Pullback f.2 g.2 p.2 q.2)) ∧
      ∀ {One Ω : C} {tr : One ⟶ Ω} {One' Ω' : D} {tr' : One' ⟶ Ω'} (h : Classifier tr) (h' : Classifier tr'),
        ∃ k : Classifier (C := C × D) (One := (One, One')) (Ω := (Ω, Ω')) (tr, tr'),
          ∀ {S X : C × D} (s : S ⟶ X) (hs : Mono s) (m : Mono s.1) (n : Mono s.2),
            k.char s hs = (h.char s.1 m, h'.char s.2 n)) ∧
    TradingLimits.HasPullbacks (Type w × Type w) ∧ Classifier (twoPicks.{w} (true, true)) ∧
    Function.Bijective twoPicks.{w} ∧
    Nat.card (((PUnit, PUnit) : Type w × Type w) ⟶ (ULift.{w} Bool, ULift.{w} Bool)) = 4 ∧
    ∃ m : Mono (zero noPairs.{w} (PUnit, PUnit)), bot pairSets.{w} noPairs m = twoPicks (false, false) :=
  ⟨⟨pairMonic, fun f g p q _ => pairPullback f g p q, pairClassifier⟩, pairsOfSets⟩

/-! ### cat.classifiers.graphs -/

namespace Graphs

open MultigraphCategory EndsExamples

/-- A homomorphism from its two functions. -/
def arrow {G H : Graph.{u, w}} (onV : G.V → H.V) (onE : G.E → H.E) (hs : ∀ e, H.s (onE e) = onV (G.s e))
    (ht : ∀ e, H.t (onE e) = onV (G.t e)) : G ⟶ H := (⟨onV, onE, funext hs, funext ht⟩ : Hom G H)

/-- The function on vertices. -/
def vert {G H : Graph.{u, w}} (f : G ⟶ H) : G.V → H.V := Hom.onV f

/-- The function on edges. -/
def edge {G H : Graph.{u, w}} (f : G ⟶ H) : G.E → H.E := Hom.onE f

variable {G H K : Graph.{u, w}}

theorem src (f : G ⟶ H) (e : G.E) : H.s (edge f e) = vert f (G.s e) := congrFun (Hom.source f) e

theorem tgt (f : G ⟶ H) (e : G.E) : H.t (edge f e) = vert f (G.t e) := congrFun (Hom.target f) e

theorem eq {f g : G ⟶ H} (hV : ∀ x, vert f x = vert g x) (hE : ∀ e, edge f e = edge g e) : f = g :=
  Hom.eq (funext hV) (funext hE)

theorem read (f : G ⟶ H) (g : H ⟶ K) (k : G ⟶ K) :
    f ≫ g = k ↔ (∀ x, vert g (vert f x) = vert k x) ∧ ∀ e, edge g (edge f e) = edge k e :=
  ⟨fun e => ⟨fun x => congrFun (congrArg vert e) x, fun d => congrFun (congrArg edge e) d⟩,
    fun e => eq e.1 e.2⟩

/-- The test graph `N`. -/
def node : Graph.{u, w} := ⟨PUnit, PEmpty, PEmpty.elim, PEmpty.elim⟩

/-- The test graph `I`, with one edge from `false` to `true`. -/
def line : Graph.{u, w} := ⟨ULift Bool, PUnit, fun _ => ⟨false⟩, fun _ => ⟨true⟩⟩

/-- The homomorphism of a vertex. -/
def atVertex (x : G.V) : node ⟶ G := arrow (fun _ => x) (fun e => e.elim) (fun e => e.elim) fun e => e.elim

/-- The homomorphism of an edge. -/
def atEdge (e : G.E) : line ⟶ G :=
  arrow (fun b => if b.down then G.t e else G.s e) (fun _ => e) (fun _ => rfl) fun _ => rfl

/-- cat.classifiers.graphs.proof step 1. -/
theorem probes :
    (∀ (x : G.V) (f : node ⟶ G), vert f .unit = x ↔ f = atVertex x) ∧
    ∀ (e : G.E) (f : line ⟶ G), edge f .unit = e ↔ f = atEdge e := by
  refine ⟨fun x f => ⟨fun h => eq (fun _ => h) fun e => e.elim, fun h => h ▸ rfl⟩,
    fun e f => ⟨fun h => eq ?_ fun _ => h, fun h => h ▸ rfl⟩⟩
  rintro ⟨_ | _⟩
  · exact (src f .unit).symm.trans (congrArg G.s h)
  · exact (tgt f .unit).symm.trans (congrArg G.t h)

/-- cat.classifiers.graphs.proof step 2. -/
theorem monic_iff (f : G ⟶ H) : Mono f ↔ Function.Injective (vert f) ∧ Function.Injective (edge f) := by
  constructor
  · intro mono
    constructor
    · intro x y h
      have same : atVertex x = atVertex y := mono.right_cancellation _ _
        (eq (fun _ => h) fun e => e.elim)
      exact congrFun (congrArg vert same) .unit
    · intro e d h
      have one := ((probes (G := H)).2 (edge f e) (atEdge e ≫ f)).mp rfl
      have two := ((probes (G := H)).2 (edge f e) (atEdge d ≫ f)).mp h.symm
      have same : atEdge e = atEdge d := mono.right_cancellation _ _ (one.trans two.symm)
      exact congrFun (congrArg edge same) .unit
  · rintro ⟨hV, hE⟩
    refine ⟨fun a b h => ?_⟩
    obtain ⟨v, e⟩ := (read a f (b ≫ f)).mp h
    exact eq (fun x => hV (v x)) fun d => hE (e d)

/-- cat.classifiers.graphs.proof step 3. -/
theorem pullbacks : TradingLimits.HasPullbacks Graph.{u, w} := by
  intro X Y W f g
  let E : Graph.{u, w} := ⟨Pairs (vert f) (vert g), Pairs (edge f) (edge g),
    fun e => ⟨(X.s e.1.1, Y.s e.1.2), by rw [← src, ← src, e.2]⟩,
    fun e => ⟨(X.t e.1.1, Y.t e.1.2), by rw [← tgt, ← tgt, e.2]⟩⟩
  refine ⟨E, arrow (fun z => z.1.1) (fun e => e.1.1) (fun _ => rfl) fun _ => rfl,
    arrow (fun z => z.1.2) (fun e => e.1.2) (fun _ => rfl) fun _ => rfl,
    eq (fun z => z.2) fun e => e.2, fun T a b h => ?_⟩
  obtain ⟨hV, hE⟩ := (read a f (b ≫ g)).mp h
  refine ⟨arrow (fun z => ⟨(vert a z, vert b z), hV z⟩) (fun e => ⟨(edge a e, edge b e), hE e⟩)
    (fun e => Subtype.ext (Prod.ext (src a e) (src b e))) (fun e => Subtype.ext (Prod.ext (tgt a e) (tgt b e))),
    ⟨eq (fun _ => rfl) fun _ => rfl, eq (fun _ => rfl) fun _ => rfl⟩, fun m hm => ?_⟩
  obtain ⟨av, ae⟩ := (read _ _ _).mp hm.1
  obtain ⟨bv, be⟩ := (read _ _ _).mp hm.2
  exact eq (fun z => Subtype.ext (Prod.ext (av z) (bv z))) fun e => Subtype.ext (Prod.ext (ae e) (be e))

/-- The five edges of `Ω`. -/
inductive Edge
  | all | both | source | target | none
  deriving DecidableEq

/-- Where an edge starts, with `true` for in and `false` for out. -/
def Edge.from' : Edge → Bool
  | all | both | source => true
  | target | none => false

/-- Where an edge ends. -/
def Edge.to : Edge → Bool
  | all | both | target => true
  | source | none => false

/-- The graph `Ω`. -/
def truth : Graph.{u, w} := ⟨ULift Bool, ULift Edge, fun e => ⟨e.down.from'⟩, fun e => ⟨e.down.to⟩⟩

theorem terminal : Terminal oneLoop.{u, w} := fun G => by
  refine ⟨arrow (fun _ => .unit) (fun _ => .unit) (fun _ => rfl) fun _ => rfl, fun g => eq (fun _ => rfl) fun _ => rfl⟩

/-- The point of a loop of `Ω`. -/
def loop (l : Edge) (h : l.from' = l.to) : oneLoop.{u, w} ⟶ truth :=
  arrow (fun _ => ⟨l.from'⟩) (fun _ => ⟨l⟩) (fun _ => rfl) fun _ => ULift.ext h.symm

/-- The arrow true. -/
def yes : oneLoop.{u, w} ⟶ truth := loop .all rfl

open Classical in
/-- The edge of `Ω` for an edge that belongs to `S` or not, and its two ends. -/
noncomputable def place (e s t : Prop) : Edge :=
  if e then .all else if s then (if t then .both else .source) else if t then .target else .none

theorem place_values (e s t : Prop) (hs : e → s) (ht : e → t) :
    (e → place e s t = .all) ∧ (¬ e → s → t → place e s t = .both) ∧
    (¬ e → s → ¬ t → place e s t = .source) ∧ (¬ e → ¬ s → t → place e s t = .target) ∧
    (¬ e → ¬ s → ¬ t → place e s t = .none) ∧ (place e s t = .all ↔ e) ∧
    ((place e s t).from' = true ↔ s) ∧ ((place e s t).to = true ↔ t) := by
  by_cases he : e <;> by_cases h₁ : s <;> by_cases h₂ : t <;>
    simp_all [place, Edge.from', Edge.to]

/-- Without the loop all, an edge of `Ω` is known from its two ends. -/
theorem edge_known : ∀ a b : Edge, a ≠ .all → b ≠ .all → a.from' = b.from' → a.to = b.to → a = b := by
  intro a b
  cases a <;> cases b <;> simp [Edge.from', Edge.to]

section Classify

variable {S X T : Graph.{u, w}} (s : S ⟶ X)

/-- If an edge belongs to `S`, so do its ends. -/
theorem ends (e : X.E) (h : e ∈ Set.range (edge s)) :
    X.s e ∈ Set.range (vert s) ∧ X.t e ∈ Set.range (vert s) := by
  obtain ⟨d, rfl⟩ := h
  exact ⟨⟨_, (src s d).symm⟩, ⟨_, (tgt s d).symm⟩⟩

open Classical in
/-- cat.classifiers.graphs.proof step 4. -/
noncomputable def mark : X ⟶ truth :=
  arrow (fun x => ⟨decide (x ∈ Set.range (vert s))⟩)
    (fun e => ⟨place (e ∈ Set.range (edge s)) (X.s e ∈ Set.range (vert s)) (X.t e ∈ Set.range (vert s))⟩)
    (fun e => ULift.ext (Bool.eq_iff_iff.mpr (by
      have h := place_values _ _ _ (fun h => (ends s e h).1) fun h => (ends s e h).2
      exact h.2.2.2.2.2.2.1.trans (decide_eq_true_iff).symm)))
    (fun e => ULift.ext (Bool.eq_iff_iff.mpr (by
      have h := place_values _ _ _ (fun h => (ends s e h).1) fun h => (ends s e h).2
      exact h.2.2.2.2.2.2.2.trans (decide_eq_true_iff).symm)))

open Classical in
theorem mark_vertex (x : X.V) : vert (mark s) x = ⟨true⟩ ↔ x ∈ Set.range (vert s) :=
  ⟨fun e => of_decide_eq_true (congrArg ULift.down e), fun h => ULift.ext (decide_eq_true h)⟩

theorem mark_edge (e : X.E) : edge (mark s) e = ⟨.all⟩ ↔ e ∈ Set.range (edge s) := by
  have h := place_values _ _ _ (fun h => (ends s e h).1) fun h => (ends s e h).2
  exact ULift.ext_iff.trans h.2.2.2.2.2.1

variable {s}

/-- cat.classifiers.graphs.proof step 5. The two functions form a homomorphism. -/
theorem below_iff (inj : Function.Injective (vert s) ∧ Function.Injective (edge s)) (a : T ⟶ X) :
    Below a s ↔ (∀ x, vert a x ∈ Set.range (vert s)) ∧ ∀ e, edge a e ∈ Set.range (edge s) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fun x => ⟨vert f x, rfl⟩, fun e => ⟨edge f e, rfl⟩⟩
  · rintro ⟨hV, hE⟩
    obtain ⟨f, hf⟩ := factor (vert s) (vert a) hV
    obtain ⟨g, hg⟩ := factor (edge s) (edge a) hE
    refine ⟨arrow f g (fun e => inj.1 ?_) (fun e => inj.1 ?_), eq hf hg⟩
    · rw [← src, hg, src, hf]
    · rw [← tgt, hg, tgt, hf]

theorem membership (hs : Mono s) : Membership terminal yes s (mark s) := by
  intro T a
  rw [read, below_iff ((monic_iff s).mp hs)]
  exact and_congr (forall_congr' fun x => mark_vertex s _) (forall_congr' fun e => mark_edge s _)

/-- cat.classifiers.graphs.proof step 6. -/
theorem only (hs : Mono s) (χ : X ⟶ truth) (p : Pullback χ yes s (bang terminal S)) : χ = mark s := by
  have vertex (x : X.V) : vert χ x = ⟨true⟩ ↔ x ∈ Set.range (vert s) := by
    have test := members terminal p node (atVertex x)
    rw [read, below_iff ((monic_iff s).mp hs)] at test
    exact ⟨fun h => (test.mp ⟨fun _ => h, fun e => e.elim⟩).1 .unit,
      fun h => (test.mpr ⟨fun _ => h, fun e => e.elim⟩).1 .unit⟩
  have edges (e : X.E) : edge χ e = ⟨.all⟩ ↔ e ∈ Set.range (edge s) := by
    have test := members terminal p line (atEdge e)
    rw [read, below_iff ((monic_iff s).mp hs)] at test
    constructor
    · intro h
      refine (test.mp ⟨?_, fun _ => h⟩).2 .unit
      rintro ⟨_ | _⟩
      · exact (src χ e).symm.trans (congrArg truth.s h)
      · exact (tgt χ e).symm.trans (congrArg truth.t h)
    · intro h
      refine (test.mpr ⟨?_, fun _ => h⟩).2 .unit
      rintro ⟨_ | _⟩
      · exact (ends s e h).1
      · exact (ends s e h).2
  have sameV (x : X.V) : vert χ x = vert (mark s) x :=
    ULift.ext (Bool.eq_iff_iff.mpr
      (ULift.ext_iff.symm.trans (((vertex x).trans (mark_vertex s x).symm).trans ULift.ext_iff)))
  refine eq sameV fun e => ?_
  by_cases h : e ∈ Set.range (edge s)
  · rw [(edges e).mpr h, (mark_edge s e).mpr h]
  · -- The ends are known, and the loop all is excluded.
    refine ULift.ext (edge_known _ _ (fun k => h ((edges e).mp (ULift.ext k)))
      (fun k => h ((mark_edge s e).mp (ULift.ext k))) ?_ ?_)
    · have l := (src χ e).trans ((sameV _).trans (src (mark s) e).symm)
      exact congrArg ULift.down l
    · have r := (tgt χ e).trans ((sameV _).trans (tgt (mark s) e).symm)
      exact congrArg ULift.down r

end Classify

/-- cat.classifiers.graphs, the classifier. -/
theorem classifier : Classifier yes.{u, w} :=
  ⟨terminal, fun s hs => ⟨mark s, square _ (fork _ hs (membership hs)), only hs⟩⟩

theorem char_eq {S X : Graph.{u, w}} (s : S ⟶ X) (hs : Mono s) : classifier.char s hs = mark s :=
  only hs _ (classifier.square s hs)

/-- The graph without vertices. -/
def empty : Graph.{u, w} := ⟨PEmpty, PEmpty, PEmpty.elim, PEmpty.elim⟩

theorem initial : Initial empty.{u, w} := fun _ =>
  ⟨arrow (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim,
    fun _ => eq (fun x => x.elim) fun x => x.elim⟩

/-- The exchange of the loops all and both. -/
def exchange : Edge → Edge
  | .all => .both
  | .both => .all
  | e => e

/-- The isomorphism that exchanges the loops all and both. -/
def swap : truth.{u, w} ≅ truth where
  hom := arrow id (fun e => ⟨exchange e.down⟩) (fun ⟨e⟩ => by cases e <;> rfl) fun ⟨e⟩ => by cases e <;> rfl
  inv := arrow id (fun e => ⟨exchange e.down⟩) (fun ⟨e⟩ => by cases e <;> rfl) fun ⟨e⟩ => by cases e <;> rfl
  hom_inv_id := eq (fun _ => rfl) fun ⟨e⟩ => by cases e <;> rfl
  inv_hom_id := eq (fun _ => rfl) fun ⟨e⟩ => by cases e <;> rfl

/-- cat.classifiers.graphs.proof step 8. There are two loops at in and only one at out. -/
theorem noSwap (j : truth.{u, w} ≅ truth) : loop .none rfl ≠ yes ≫ j.hom := by
  intro h
  have out : vert j.hom ⟨true⟩ = ⟨false⟩ := (congrFun (congrArg vert h) .unit).symm
  have goes (l : Edge) (a : l.from' = true) (b : l.to = true) : edge j.hom ⟨l⟩ = ⟨.none⟩ := by
    have one := (src j.hom ⟨l⟩).trans ((congrArg (vert j.hom) (ULift.ext a)).trans out)
    have two := (tgt j.hom ⟨l⟩).trans ((congrArg (vert j.hom) (ULift.ext b)).trans out)
    have known : ∀ d : Edge, d.from' = false → d.to = false → d = .none := by
      intro d
      cases d <;> simp [Edge.from', Edge.to]
    exact ULift.ext (known _ (congrArg ULift.down one) (congrArg ULift.down two))
  have same : edge j.hom ⟨.all⟩ = edge j.hom ⟨.both⟩ := (goes .all rfl rfl).trans (goes .both rfl rfl).symm
  have back (e : truth.E) : edge j.inv (edge j.hom e) = e := congrFun (congrArg edge j.hom_inv_id) e
  have equal : (⟨.all⟩ : truth.{u, w}.E) = ⟨.both⟩ :=
    (back ⟨.all⟩).symm.trans ((congrArg (edge j.inv) same).trans (back ⟨.both⟩))
  exact Edge.noConfusion (congrArg ULift.down equal)

end Graphs

open MultigraphCategory EndsExamples Graphs in
/-- cat.classifiers.graphs, all five clauses. -/
theorem graphs :
    (∀ {G H : Graph.{u, w}} (f : G ⟶ H), Mono f ↔ Function.Injective (vert f) ∧ Function.Injective (edge f)) ∧
    TradingLimits.HasPullbacks Graph.{u, w} ∧
    (∃ h : Classifier yes.{u, w}, ∀ {S X : Graph.{u, w}} (s : S ⟶ X) (hs : Mono s),
      (∀ x, (x ∈ Set.range (vert s) → vert (h.char s hs) x = ⟨true⟩) ∧
        (x ∉ Set.range (vert s) → vert (h.char s hs) x = ⟨false⟩)) ∧
      ∀ e, (e ∈ Set.range (edge s) → edge (h.char s hs) e = ⟨.all⟩ ∧
          X.s e ∈ Set.range (vert s) ∧ X.t e ∈ Set.range (vert s)) ∧
        (e ∉ Set.range (edge s) →
          (X.s e ∈ Set.range (vert s) → X.t e ∈ Set.range (vert s) → edge (h.char s hs) e = ⟨.both⟩) ∧
          (X.s e ∈ Set.range (vert s) → X.t e ∉ Set.range (vert s) → edge (h.char s hs) e = ⟨.source⟩) ∧
          (X.s e ∉ Set.range (vert s) → X.t e ∈ Set.range (vert s) → edge (h.char s hs) e = ⟨.target⟩) ∧
          (X.s e ∉ Set.range (vert s) → X.t e ∉ Set.range (vert s) → edge (h.char s hs) e = ⟨.none⟩))) ∧
    ((∀ p : oneLoop.{u, w} ⟶ truth, p = yes ∨ p = loop .none rfl ∨ p = loop .both rfl) ∧
      yes.{u, w} ≠ loop .none rfl ∧ yes.{u, w} ≠ loop .both rfl ∧
      loop.{u, w} .none rfl ≠ loop .both rfl ∧
      ∃ m : Mono (zero initial.{u, w} oneLoop), bot classifier initial m = loop .none rfl) ∧
    Classifier (loop.{u, w} .both rfl) ∧ ¬ Classifier (loop.{u, w} .none rfl) := by
  have value (l l' : Edge) (h : l.from' = l.to) (h' : l'.from' = l'.to)
      (e : loop.{u, w} l h = loop l' h') : l = l' :=
    congrArg ULift.down (congrFun (congrArg edge e) .unit)
  have choice := (unique classifier.{u, w}).2.2.2
  refine ⟨monic_iff, pullbacks, ⟨classifier, fun {S X} s hs => ?_⟩, ⟨fun p => ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [char_eq s hs]
    refine ⟨fun x => ⟨(mark_vertex s x).mpr, fun h => ULift.ext (Bool.eq_false_of_not_eq_true fun t =>
      h ((mark_vertex s x).mp (ULift.ext t)))⟩, fun e => ⟨fun h => ⟨(mark_edge s e).mpr h, ends s e h⟩, fun h => ?_⟩⟩
    have v := place_values _ _ _ (fun h => (ends s e h).1) fun h => (ends s e h).2
    exact ⟨fun a b => ULift.ext (v.2.1 h a b), fun a b => ULift.ext (v.2.2.1 h a b),
      fun a b => ULift.ext (v.2.2.2.1 h a b), fun a b => ULift.ext (v.2.2.2.2.1 h a b)⟩
  · -- Step 7. A point is a loop.
    have point (l : Edge) (h : l.from' = l.to) (e : edge p .unit = ⟨l⟩) : p = loop l h :=
      eq (fun _ => (src p .unit).symm.trans (congrArg truth.s e)) fun _ => e
    have closed : (edge p .unit).down.from' = (edge p .unit).down.to :=
      congrArg ULift.down ((src p .unit).trans (tgt p .unit).symm)
    cases h : (edge p .unit).down with
    | all => exact .inl (point .all rfl (ULift.ext h))
    | none => exact .inr (.inl (point .none rfl (ULift.ext h)))
    | both => exact .inr (.inr (point .both rfl (ULift.ext h)))
    | source => exact absurd closed (by rw [h]; decide)
    | target => exact absurd closed (by rw [h]; decide)
  · exact fun e => Edge.noConfusion (value _ _ _ _ e)
  · exact fun e => Edge.noConfusion (value _ _ _ _ e)
  · exact fun e => Edge.noConfusion (value _ _ _ _ e)
  · have m : Mono (zero initial.{u, w} oneLoop) := (monic_iff _).mpr ⟨fun x => x.elim, fun x => x.elim⟩
    refine ⟨m, (char_eq _ m).trans (eq (fun x => ?_) fun e => ?_)⟩
    · exact ULift.ext (Bool.eq_false_of_not_eq_true fun t =>
        ((mark_vertex _ x).mp (ULift.ext t)).elim fun z _ => z.elim)
    · exact ULift.ext ((place_values _ _ _ (fun h => (ends _ e h).1) fun h => (ends _ e h).2).2.2.2.2.1
        (fun ⟨z, _⟩ => z.elim) (fun ⟨z, _⟩ => z.elim) fun ⟨z, _⟩ => z.elim)
  · exact (choice _).mpr ⟨swap, rfl⟩
  · intro h
    obtain ⟨j, hj⟩ := (choice _).mp h
    exact noSwap j hj

/-! ### cat.classifiers.idempotents -/

namespace Idempotents

open ConcreteCategories SetsWithAction FunctionCategories

/-- An arrow from a function that commutes with the idempotents. -/
def arrow {A B : IdemSet.{u}} (f : A.carrier → B.carrier) (h : ∀ x, f (A.e x) = B.e (f x)) : A ⟶ B :=
  (⟨f, funext h⟩ : Arrow (U := fun A : IdemSet.{u} => A.carrier) (fun A B => Commutes A.e B.e) A B)

/-- The function of an arrow. -/
def fn {A B : IdemSet.{u}} (f : A ⟶ B) : A.carrier → B.carrier := Arrow.fn f

theorem step {A B : IdemSet.{u}} (f : A ⟶ B) (x : A.carrier) : fn f (A.e x) = B.e (fn f x) :=
  congrFun (Arrow.adm f) x

theorem eq {A B : IdemSet.{u}} {f g : A ⟶ B} (h : ∀ x, fn f x = fn g x) : f = g := Arrow.eq h

theorem read {A B D : IdemSet.{u}} (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D) :
    f ≫ g = k ↔ ∀ x, fn g (fn f x) = fn k x :=
  ⟨fun e x => congrFun (congrArg fn e) x, fun e => eq e⟩

theorem twice (A : IdemSet.{u}) (x : A.carrier) : A.e (A.e x) = A.e x := congrFun A.idem x

/-- The underlying functions. -/
@[reducible] def functions : Functions.{u + 1, u, u} IdemSet.{u} where
  carrier A := A.carrier
  fn := fn
  ext _ _ h := eq h
  one _ _ := rfl
  comp _ _ _ := rfl

/-- The object `F`, with `true` for `g` and `false` for `h`. -/
def free : IdemSet.{u} := ⟨ULift Bool, fun _ => ⟨false⟩, rfl⟩

/-- The arrow of an element. -/
def hat {A : IdemSet.{u}} (x : A.carrier) : free ⟶ A := arrow (fun b => if b.down then x else A.e x) (by
  rintro ⟨_ | _⟩
  · exact (twice A x).symm
  · rfl)

/-- cat.classifiers.idempotents.proof step 1. -/
theorem hat_only {A : IdemSet.{u}} (x : A.carrier) :
    fn (hat x) ⟨true⟩ = x ∧ ∀ b : free ⟶ A, fn b ⟨true⟩ = x → b = hat x := by
  refine ⟨rfl, fun b hb => eq ?_⟩
  rintro ⟨_ | _⟩
  · exact (step b ⟨true⟩).trans (congrArg A.e hb)
  · exact hb

/-- cat.classifiers.idempotents.proof step 1. -/
theorem monic_iff {A B : IdemSet.{u}} (f : A ⟶ B) : Mono f ↔ Function.Injective (fn f) :=
  ⟨injectiveByElements functions (E := free) ⟨true⟩ (fun _ x => ⟨hat x, hat_only x⟩) f,
    monicOfInjective functions f⟩

/-- cat.classifiers.idempotents.proof step 2. -/
theorem pullbacks : TradingLimits.HasPullbacks IdemSet.{u} := by
  intro X Y W f g
  let E : IdemSet.{u} := ⟨Pairs (fn f) (fn g),
    fun z => ⟨(X.e z.1.1, Y.e z.1.2), (step f _).trans ((congrArg W.e z.2).trans (step g _).symm)⟩,
    funext fun z => Subtype.ext (Prod.ext (twice X _) (twice Y _))⟩
  refine ⟨E, arrow (fun z => z.1.1) (fun _ => rfl), arrow (fun z => z.1.2) (fun _ => rfl), eq fun z => z.2,
    fun T a b h => ?_⟩
  have match' := (read a f (b ≫ g)).mp h
  refine ⟨arrow (fun z => ⟨(fn a z, fn b z), match' z⟩)
    (fun z => Subtype.ext (Prod.ext (step a z) (step b z))), ⟨eq fun _ => rfl, eq fun _ => rfl⟩,
    fun m hm => eq fun z => ?_⟩
  exact Subtype.ext (Prod.ext ((read _ _ _).mp hm.1 z) ((read _ _ _).mp hm.2 z))

/-- The three members of `Ψ`. -/
inductive When
  | now | next | never
  deriving DecidableEq

/-- The function `ψ`. -/
def psi : When → When
  | .now => .now
  | .next => .now
  | .never => .never

open Classical in
/-- The member for an element that lies in the image now, or after one step. -/
noncomputable def sort (a b : Prop) : When := if a then .now else if b then .next else .never

theorem sort_values (a b : Prop) (h : a → b) : (a → sort a b = .now) ∧ (¬ a → b → sort a b = .next) ∧
    (¬ b → sort a b = .never) ∧ (sort a b = .now ↔ a) := by
  by_cases ha : a <;> by_cases hb : b <;> simp_all [sort]

/-- The object `(Ψ, ψ)`. -/
def truth : IdemSet.{u} := ⟨ULift When, fun x => ⟨psi x.down⟩, funext fun ⟨x⟩ => by cases x <;> rfl⟩

/-- The object 1. -/
def one : IdemSet.{u} := ⟨PUnit, fun x => x, rfl⟩

theorem terminal : Terminal one.{u} := fun _ => ⟨arrow (fun _ => .unit) fun _ => rfl, fun _ => eq fun _ => rfl⟩

/-- The point of a member that `ψ` fixes. -/
def point (x : When) (h : x = psi x) : one.{u} ⟶ truth := arrow (fun _ => ⟨x⟩) fun _ => ULift.ext h

/-- The arrow true. -/
def yes : one.{u} ⟶ truth := point .now rfl

section Classify

variable {S X T : IdemSet.{u}} (s : S ⟶ X)

theorem stable (x : X.carrier) (h : x ∈ Set.range (fn s)) : X.e x ∈ Set.range (fn s) := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨_, step s z⟩

/-- The three cases. -/
noncomputable def phase (x : X.carrier) : When := sort (x ∈ Set.range (fn s)) (X.e x ∈ Set.range (fn s))

theorem phase_values (x : X.carrier) : (x ∈ Set.range (fn s) → phase s x = .now) ∧
    (x ∉ Set.range (fn s) → X.e x ∈ Set.range (fn s) → phase s x = .next) ∧
    (X.e x ∉ Set.range (fn s) → phase s x = .never) ∧ (phase s x = .now ↔ x ∈ Set.range (fn s)) :=
  sort_values _ _ (stable s x)

/-- cat.classifiers.idempotents.proof step 3. -/
noncomputable def mark : X ⟶ truth := arrow (fun x => ⟨phase s x⟩) fun x => ULift.ext (by
  change phase s (X.e x) = psi (phase s x)
  by_cases h₁ : x ∈ Set.range (fn s)
  · rw [(phase_values s x).1 h₁, (phase_values s _).1 (stable s x h₁)]
    rfl
  · by_cases h₂ : X.e x ∈ Set.range (fn s)
    · rw [(phase_values s x).2.1 h₁ h₂, (phase_values s _).1 h₂]
      rfl
    · rw [(phase_values s x).2.2.1 h₂, (phase_values s _).2.2.1 ((twice X x).symm ▸ h₂)]
      rfl)

variable {s}

/-- cat.classifiers.idempotents.proof step 4. The factor is an arrow. -/
theorem below_iff (inj : Function.Injective (fn s)) (a : T ⟶ X) :
    Below a s ↔ ∀ t, fn a t ∈ Set.range (fn s) := by
  constructor
  · rintro ⟨f, rfl⟩ t
    exact ⟨fn f t, rfl⟩
  · intro h
    obtain ⟨f, hf⟩ := factor (fn s) (fn a) h
    refine ⟨arrow f fun w => inj ?_, eq hf⟩
    calc
      fn s (f (T.e w)) = fn a (T.e w) := hf _
      _ = X.e (fn a w) := step a w
      _ = X.e (fn s (f w)) := by rw [hf]
      _ = fn s (S.e (f w)) := (step s _).symm

theorem membership (hs : Mono s) : Membership terminal yes s (mark s) := by
  intro T a
  rw [read, below_iff ((monic_iff s).mp hs)]
  exact forall_congr' fun t => ULift.ext_iff.trans (phase_values s (fn a t)).2.2.2

/-- cat.classifiers.idempotents.proof step 5. -/
theorem only (hs : Mono s) (χ : X ⟶ truth) (p : Pullback χ yes s (bang terminal S)) : χ = mark s := by
  have now (x : X.carrier) : fn χ x = ⟨.now⟩ ↔ x ∈ Set.range (fn s) := by
    have test := members terminal p free (hat x)
    rw [read, below_iff ((monic_iff s).mp hs)] at test
    constructor
    · intro h
      refine (test.mp ?_) ⟨true⟩
      rintro ⟨_ | _⟩
      · exact (step χ x).trans (congrArg truth.e h)
      · exact h
    · intro h
      refine (test.mpr ?_) ⟨true⟩
      rintro ⟨_ | _⟩
      · exact stable s x h
      · exact h
  refine eq fun x => ULift.ext ?_
  change (fn χ x).down = phase s x
  have moved : (fn χ (X.e x)).down = psi (fn χ x).down := congrArg ULift.down (step χ x)
  by_cases h₁ : x ∈ Set.range (fn s)
  · rw [(phase_values s x).1 h₁, (now x).mpr h₁]
  · have not : (fn χ x).down ≠ .now := fun k => h₁ ((now x).mp (ULift.ext k))
    by_cases h₂ : X.e x ∈ Set.range (fn s)
    · rw [(phase_values s x).2.1 h₁ h₂]
      rw [(now _).mpr h₂] at moved
      cases k : (fn χ x).down with
      | now => exact (not k).elim
      | next => rfl
      | never => exact When.noConfusion (moved.trans (congrArg psi k))
    · rw [(phase_values s x).2.2.1 h₂]
      have not' : (fn χ (X.e x)).down ≠ .now := fun k => h₂ ((now _).mp (ULift.ext k))
      cases k : (fn χ x).down with
      | now => exact (not k).elim
      | next => exact (not' (moved.trans (congrArg psi k))).elim
      | never => rfl

end Classify

/-- cat.classifiers.idempotents, the classifier. -/
theorem classifier : Classifier yes.{u} :=
  ⟨terminal, fun s hs => ⟨mark s, square _ (fork _ hs (membership hs)), only hs⟩⟩

theorem char_eq {S X : IdemSet.{u}} (s : S ⟶ X) (hs : Mono s) : classifier.char s hs = mark s :=
  only hs _ (classifier.square s hs)

theorem initial : Initial (⟨PEmpty, fun x => x, rfl⟩ : IdemSet.{u}) := fun _ =>
  ⟨arrow (fun x => x.elim) fun x => x.elim, fun _ => eq fun x => x.elim⟩

/-- cat.classifiers.idempotents.proof step 7. The value now is taken twice and never once. -/
theorem noSwap (j : truth.{u} ≅ truth) : point .never rfl ≠ yes ≫ j.hom := by
  intro h
  have out : fn j.hom ⟨.now⟩ = ⟨.never⟩ := (congrFun (congrArg fn h) .unit).symm
  have twoNow : (fn j.hom ⟨.next⟩).down = .never := by
    have moved : fn j.hom ⟨.now⟩ = ⟨psi (fn j.hom ⟨.next⟩).down⟩ := step j.hom ⟨.next⟩
    have value : psi (fn j.hom ⟨.next⟩).down = .never := congrArg ULift.down (moved.symm.trans out)
    cases k : (fn j.hom ⟨.next⟩).down with
    | now => exact When.noConfusion ((congrArg psi k).symm.trans value)
    | next => exact When.noConfusion ((congrArg psi k).symm.trans value)
    | never => rfl
  have same : fn j.hom ⟨.now⟩ = fn j.hom ⟨.next⟩ := out.trans (ULift.ext twoNow.symm)
  have back (x : truth.carrier) : fn j.inv (fn j.hom x) = x := congrFun (congrArg fn j.hom_inv_id) x
  have equal : (⟨.now⟩ : truth.{u}.carrier) = ⟨.next⟩ :=
    (back ⟨.now⟩).symm.trans ((congrArg (fn j.inv) same).trans (back ⟨.next⟩))
  exact When.noConfusion (congrArg ULift.down equal)

theorem points (p : one.{u} ⟶ truth) : p = yes ∨ p = point .never rfl := by
  have fixed : (fn p .unit).down = psi (fn p .unit).down := congrArg ULift.down (step p .unit)
  cases k : (fn p .unit).down with
  | now => exact .inl (eq fun _ => ULift.ext k)
  | next => exact When.noConfusion (k.symm.trans (fixed.trans (congrArg psi k)))
  | never => exact .inr (eq fun _ => ULift.ext k)

end Idempotents

open SetsWithAction Idempotents in
/-- cat.classifiers.idempotents, all five clauses, with the sentence that the three cases exclude each
other and cover everything, and the sentence on the member next. -/
theorem idempotents :
    (∀ {A B : IdemSet.{u}} (f : A ⟶ B), Mono f ↔ Function.Injective (fn f)) ∧
    TradingLimits.HasPullbacks IdemSet.{u} ∧
    (∃ h : Classifier yes.{u}, ∀ {S X : IdemSet.{u}} (s : S ⟶ X) (hs : Mono s) (x : X.carrier),
      (x ∈ Set.range (fn s) → fn (h.char s hs) x = ⟨.now⟩ ∧ X.e x ∈ Set.range (fn s)) ∧
      (x ∉ Set.range (fn s) → X.e x ∈ Set.range (fn s) → fn (h.char s hs) x = ⟨.next⟩) ∧
      (X.e x ∉ Set.range (fn s) → fn (h.char s hs) x = ⟨.never⟩ ∧ x ∉ Set.range (fn s))) ∧
    (Nat.card truth.{u}.carrier = 3 ∧ (∀ p : one.{u} ⟶ truth, p = yes ∨ p = point .never rfl) ∧
      yes.{u} ≠ point .never rfl ∧ (∀ p : one.{u} ⟶ truth, fn p .unit ≠ ⟨.next⟩) ∧
      ∃ m : Mono (zero initial.{u} one), bot classifier initial m = point .never rfl) ∧
    ∀ p : one.{u} ⟶ truth, Classifier p → p = yes := by
  have different : yes.{u} ≠ point .never rfl := fun e =>
    When.noConfusion (congrArg ULift.down (congrFun (congrArg fn e) .unit))
  refine ⟨monic_iff, pullbacks, ⟨classifier, fun {S X} s hs x => ?_⟩, ⟨?_, points, different, ?_, ?_⟩, ?_⟩
  · rw [char_eq s hs]
    have v := phase_values s x
    exact ⟨fun h => ⟨ULift.ext (v.1 h), stable s x h⟩, fun a b => ULift.ext (v.2.1 a b),
      fun h => ⟨ULift.ext (v.2.2.1 h), fun k => h (stable s x k)⟩⟩
  · let three : truth.{u}.carrier ≃ Fin 3 :=
      { toFun := fun x => match x.down with | .now => 0 | .next => 1 | .never => 2
        invFun := fun i => match i with | 0 => ⟨.now⟩ | 1 => ⟨.next⟩ | 2 => ⟨.never⟩
        left_inv := fun ⟨x⟩ => by cases x <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    rw [Nat.card_congr three]
    simp
  · intro p e
    rcases points p with rfl | rfl <;> exact When.noConfusion (congrArg ULift.down e)
  · have m : Mono (zero initial.{u} one) := (monic_iff _).mpr fun x => x.elim
    refine ⟨m, (char_eq _ m).trans (eq fun x => ULift.ext ((phase_values _ x).2.2.1 ?_))⟩
    exact fun ⟨z, _⟩ => z.elim
  · intro p h
    rcases points p with e | rfl
    · exact e
    · obtain ⟨j, hj⟩ := ((unique classifier.{u}).2.2.2 _).mp h
      exact (noSwap j hj).elim

/-! ### cat.classifiers.pointed -/

namespace PointedSets

open FunctionCategories

/-- A pointed map. -/
def arrow {A B : Pointed.{u}} (f : A.X → B.X) (h : f A.point = B.point) : A ⟶ B := (⟨f, h⟩ : Pointed.Hom A B)

/-- The function of a pointed map. -/
def fn {A B : Pointed.{u}} (f : A ⟶ B) : A.X → B.X := Pointed.Hom.toFun f

theorem base {A B : Pointed.{u}} (f : A ⟶ B) : fn f A.point = B.point := Pointed.Hom.map_point f

theorem eq {A B : Pointed.{u}} {f g : A ⟶ B} (h : ∀ x, fn f x = fn g x) : f = g :=
  Pointed.Hom.ext (funext h)

theorem read {A B D : Pointed.{u}} (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D) :
    f ≫ g = k ↔ ∀ x, fn g (fn f x) = fn k x :=
  ⟨fun e x => congrFun (congrArg fn e) x, fun e => eq e⟩

/-- The underlying functions. -/
@[reducible] def functions : Functions.{u + 1, u, u} Pointed.{u} where
  carrier A := A.X
  fn := fn
  ext _ _ h := eq h
  one _ _ := rfl
  comp _ _ _ := rfl

/-- The pointed set `F`, with `false` for `b` and `true` for `t`. -/
def free : Pointed.{u} := ⟨ULift Bool, ⟨false⟩⟩

/-- The pointed map of an element. -/
def hat {A : Pointed.{u}} (x : A.X) : free ⟶ A := arrow (fun b => if b.down then x else A.point) rfl

/-- cat.classifiers.pointed.proof step 1. -/
theorem hat_only {A : Pointed.{u}} (x : A.X) :
    fn (hat x) ⟨true⟩ = x ∧ ∀ b : free ⟶ A, fn b ⟨true⟩ = x → b = hat x := by
  refine ⟨rfl, fun b hb => eq ?_⟩
  rintro ⟨_ | _⟩
  · exact base b
  · exact hb

/-- cat.classifiers.pointed.proof step 1. -/
theorem monic_iff {A B : Pointed.{u}} (f : A ⟶ B) : Mono f ↔ Function.Injective (fn f) :=
  ⟨injectiveByElements functions (E := free) ⟨true⟩ (fun _ x => ⟨hat x, hat_only x⟩) f,
    monicOfInjective functions f⟩

/-- cat.classifiers.pointed.proof step 2. -/
theorem pullbacks : TradingLimits.HasPullbacks Pointed.{u} := by
  intro X Y W f g
  let E : Pointed.{u} := ⟨Pairs (fn f) (fn g), ⟨(X.point, Y.point), (base f).trans (base g).symm⟩⟩
  refine ⟨E, arrow (fun z => z.1.1) rfl, arrow (fun z => z.1.2) rfl, eq fun z => z.2, fun T a b h => ?_⟩
  have match' := (read a f (b ≫ g)).mp h
  refine ⟨arrow (fun z => ⟨(fn a z, fn b z), match' z⟩) (Subtype.ext (Prod.ext (base a) (base b))),
    ⟨eq fun _ => rfl, eq fun _ => rfl⟩, fun m hm => eq fun z => ?_⟩
  exact Subtype.ext (Prod.ext ((read _ _ _).mp hm.1 z) ((read _ _ _).mp hm.2 z))

/-- The object `Ω`, with base point yes. -/
def truth : Pointed.{u} := ⟨ULift Bool, ⟨true⟩⟩

/-- The one-element pointed set. -/
def one : Pointed.{u} := ⟨PUnit, .unit⟩

theorem null : Null one.{u} := pointedNull _ fun _ => rfl

/-- The arrow true. -/
def yes : one.{u} ⟶ truth := arrow (fun _ => ⟨true⟩) rfl

section Classify

variable {S X T : Pointed.{u}} (s : S ⟶ X)

open Classical in
/-- cat.classifiers.pointed.proof step 3. The characteristic function is pointed. -/
noncomputable def mark : X ⟶ truth :=
  arrow (fun x => ⟨decide (x ∈ Set.range (fn s))⟩) (ULift.ext (decide_eq_true ⟨S.point, base s⟩))

open Classical in
theorem mark_yes (x : X.X) : fn (mark s) x = ⟨true⟩ ↔ x ∈ Set.range (fn s) :=
  ⟨fun e => of_decide_eq_true (congrArg ULift.down e), fun h => ULift.ext (decide_eq_true h)⟩

variable {s}

/-- cat.classifiers.pointed.proof step 3. The factor is pointed. -/
theorem below_iff (inj : Function.Injective (fn s)) (a : T ⟶ X) :
    Below a s ↔ ∀ t, fn a t ∈ Set.range (fn s) := by
  constructor
  · rintro ⟨f, rfl⟩ t
    exact ⟨fn f t, rfl⟩
  · intro h
    obtain ⟨f, hf⟩ := factor (fn s) (fn a) h
    exact ⟨arrow f (inj (by rw [hf, base, base])), eq hf⟩

theorem membership (hs : Mono s) : Membership null.2 yes s (mark s) := by
  intro T a
  rw [read, below_iff ((monic_iff s).mp hs)]
  exact forall_congr' fun t => mark_yes s _

/-- cat.classifiers.pointed.proof step 4. -/
theorem only (hs : Mono s) (χ : X ⟶ truth) (p : Pullback χ yes s (bang null.2 S)) : χ = mark s := by
  have value (x : X.X) : fn χ x = ⟨true⟩ ↔ x ∈ Set.range (fn s) := by
    have test := members null.2 p free (hat x)
    rw [read, below_iff ((monic_iff s).mp hs)] at test
    constructor
    · intro h
      refine (test.mp ?_) ⟨true⟩
      rintro ⟨_ | _⟩
      · exact base χ
      · exact h
    · intro h
      refine (test.mpr ?_) ⟨true⟩
      rintro ⟨_ | _⟩
      · exact ⟨S.point, base s⟩
      · exact h
  exact eq fun x => ULift.ext (Bool.eq_iff_iff.mpr
    (ULift.ext_iff.symm.trans (((value x).trans (mark_yes s x).symm).trans ULift.ext_iff)))

end Classify

theorem classifier : Classifier yes.{u} :=
  ⟨null.2, fun s hs => ⟨mark s, square _ (fork _ hs (membership hs)), only hs⟩⟩

theorem char_eq {S X : Pointed.{u}} (s : S ⟶ X) (hs : Mono s) : classifier.char s hs = mark s :=
  only hs _ (classifier.square s hs)

end PointedSets

open PointedSets in
/-- cat.classifiers.pointed, all four clauses, with the sentence that pointed sets are not Cartesian
closed and the paragraph on the base point. -/
theorem pointed :
    (∀ {A B : Pointed.{u}} (f : A ⟶ B), Mono f ↔ Function.Injective (fn f)) ∧
    TradingLimits.HasPullbacks Pointed.{u} ∧
    (∃ h : Classifier yes.{u}, ∀ {S X : Pointed.{u}} (s : S ⟶ X) (hs : Mono s) (x : X.X),
      fn (h.char s hs) x = ⟨true⟩ ↔ x ∈ Set.range (fn s)) ∧
    ((∀ p : one.{u} ⟶ truth, p = yes) ∧ (∃ m : Mono (zero null.{u}.1 one), bot classifier null.1 m = yes) ∧
      ¬ InitialInClosed.Degenerate Pointed.{u}) ∧
    ¬ CartesianClosed Pointed.{u} ∧
    (∀ {S X : Pointed.{u}} (s : S ⟶ X), X.point ∈ Set.range (fn s)) ∧
    ∀ (O : Pointed.{u}) (y : O.X) {S X : Pointed.{u}} (s : S ⟶ X) (χ : X ⟶ O),
      (∀ x, fn χ x = y ↔ x ∈ Set.range (fn s)) → y = O.point := by
  have onePoint (p : one.{u} ⟶ truth) : p = yes := eq fun _ => base p
  refine ⟨monic_iff, pullbacks, ⟨classifier, fun {S X} s hs x => ?_⟩, ⟨onePoint, ?_, fun h => ?_⟩,
    InitialInClosed.nullObject.{0, u, 0}.2.2.1.2, fun {S _} s => ⟨S.point, base s⟩, fun O y S X s χ h => ?_⟩
  · rw [char_eq s hs]
    exact mark_yes s x
  · exact ⟨(leastSubobject null.{u}.1 null.{u}.2).2.2.2.1 null.{u}.2, onePoint _⟩
  · -- Two pointed maps of F to itself.
    obtain ⟨f, only⟩ := h.2 free.{u} free
    have same : hat (A := free.{u}) ⟨false⟩ = hat (A := free.{u}) ⟨true⟩ := (only _).trans (only _).symm
    exact Bool.noConfusion (congrArg ULift.down (congrFun (congrArg fn same) ⟨true⟩))
  · exact ((h X.point).mpr ⟨S.point, base s⟩).symm.trans (base χ)

/-! ### cat.classifiers.some-sets -/

section SomeSets

open CartesianClosedLaws (Some arrow fn arrow_eq setClosed someClosed)

variable {P : Type u → Prop}

theorem read {X Y W : Some P} (f : X ⟶ Y) (g : Y ⟶ W) (k : X ⟶ W) :
    f ≫ g = k ↔ ∀ x, fn g (fn f x) = fn k x :=
  ⟨fun e x => congrFun (congrArg fn e) x, fun e => arrow_eq e⟩

/-- The underlying functions. -/
@[reducible] def someFunctions (P : Type u → Prop) : Functions.{u + 1, u, u} (Some P) where
  carrier X := X.1
  fn := fn
  ext _ _ h := arrow_eq h
  one _ _ := rfl
  comp _ _ _ := rfl

/-- The object 1. -/
def single (h : P PUnit) : Some P := ⟨PUnit, h⟩

theorem singleTerminal (h : P PUnit) : Terminal (single h) := fun _ =>
  ⟨arrow fun _ => PUnit.unit, fun _ => arrow_eq fun _ => rfl⟩

/-- The object `Ω`. -/
def values (h : P (ULift.{u} Bool)) : Some P := ⟨ULift Bool, h⟩

/-- The arrow true. -/
def yes (h : P PUnit) (h' : P (ULift.{u} Bool)) : single h ⟶ values h' := arrow fun _ => ⟨true⟩

/-- cat.classifiers.some-sets.proof step 1. -/
theorem someMonic (h : P PUnit) {X Y : Some P} (f : X ⟶ Y) : Mono f ↔ Function.Injective (fn f) :=
  FunctionCategories.monicIffInjective (someFunctions P)
    ⟨single h, PUnit.unit, fun _ => rfl, fun _ g => ⟨arrow g, fun _ => rfl⟩⟩ f

/-- A pullback of sets whose corners are objects of the subcategory is a pullback there. -/
theorem inherit {X Y W V : Some P} (f : X ⟶ W) (g : Y ⟶ W) (p : V ⟶ X) (q : V ⟶ Y)
    (h : Pullback (↾fn f) (↾fn g) (↾fn p) (↾fn q)) : Pullback f g p q := by
  refine ⟨arrow_eq (types_congr_hom h.comm), fun T a b e => ?_⟩
  obtain ⟨m, hm, only⟩ := h.mediate T.1 (↾fn a) (↾fn b)
    (ConcreteCategory.hom_ext _ _ ((read a f (b ≫ g)).mp e))
  refine ⟨arrow m, ⟨arrow_eq (types_congr_hom hm.1), arrow_eq (types_congr_hom hm.2)⟩, fun k hk => ?_⟩
  have same := only (↾fn k) ⟨ConcreteCategory.hom_ext _ _ ((read _ _ _).mp hk.1),
    ConcreteCategory.hom_ext _ _ ((read _ _ _).mp hk.2)⟩
  exact arrow_eq (types_congr_hom same)

/-- cat.classifiers.some-sets.proof steps 2 and 3. -/
theorem someClassifier (h : P PUnit) (h' : P (ULift.{u} Bool)) :
    ∃ k : Classifier (yes h h'), ∀ {S X : Some P} (s : S ⟶ X) (hs : Mono s) (x : X.1),
      fn (k.char s hs) x = ⟨true⟩ ↔ x ∈ Set.range (fn s) := by
  have one := singleTerminal h
  -- Step 3. One test object is enough.
  have value {S X : Some P} (s : S ⟶ X) (χ : X ⟶ values h') (p : Pullback χ (yes h h') s (bang one S)) (x : X.1) :
      fn χ x = ⟨true⟩ ↔ x ∈ Set.range (fn s) := by
    have test := members one p (single h) (arrow fun _ => x)
    rw [read] at test
    constructor
    · intro e
      obtain ⟨f, hf⟩ := test.mp fun _ => e
      exact ⟨fn f PUnit.unit, (read _ _ _).mp hf PUnit.unit⟩
    · rintro ⟨d, hd⟩
      exact test.mpr ⟨arrow fun _ => d, arrow_eq fun _ => hd⟩ PUnit.unit
  have k : Classifier (yes h h') := by
    refine ⟨one, fun {S X} s hs => ?_⟩
    -- Step 2. The characteristic function of sets.
    have mono : Mono (↾fn s) := (Cancellation.monoSet _).mpr ((someMonic h s).mp hs)
    have sets := (setClassifier true).square (↾fn s) mono
    rw [show bang (setClassifier true).one S.1 = ↾fn (bang one S) from sameInto point _ _] at sets
    have here : Pullback (arrow (Y := values h') ((setClassifier true).char (↾fn s) mono)) (yes h h') s
        (bang one S) := inherit _ _ _ _ sets
    refine ⟨_, here, fun χ p => arrow_eq fun x => ULift.ext (Bool.eq_iff_iff.mpr ?_)⟩
    exact ULift.ext_iff.symm.trans (((value s χ p x).trans (value s _ here x).symm).trans ULift.ext_iff)
  exact ⟨k, fun s hs => value s _ (k.square s hs)⟩

/-- cat.classifiers.some-sets.proof step 4, for a property that passes to the matching pairs. -/
theorem somePullbacks (pairs : ∀ {X Y W : Type u} (f : X → W) (g : Y → W), P X → P Y → P (Pairs f g)) :
    TradingLimits.HasPullbacks (Some P) := fun {X Y _} f g =>
  ⟨⟨Pairs (fn f) (fn g), pairs _ _ X.2 Y.2⟩, arrow fun z => z.1.1, arrow fun z => z.1.2,
    inherit _ _ _ _ (SeparatingTerminal.pullSet (↾fn f) (↾fn g))⟩

/-- At most two members. -/
def AtMostTwo (X : Type u) : Prop := ∀ x y z : X, x = y ∨ y = z ∨ x = z

theorem twoValues : AtMostTwo (ULift.{u} Bool) := by
  rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ <;> simp

theorem oneValue : AtMostTwo (PUnit : Type u) := fun _ _ _ => .inl rfl

/-- cat.classifiers.some-sets.proof step 5. The four pairs need different members. -/
theorem tooSmall {V : Some AtMostTwo.{u}} (p q : V ⟶ values twoValues) :
    ¬ ∀ x y : Bool, ∃ v : V.1, fn p v = ⟨x⟩ ∧ fn q v = ⟨y⟩ := by
  intro all
  obtain ⟨a, pa, qa⟩ := all true true
  obtain ⟨b, pb, qb⟩ := all true false
  obtain ⟨c, pc, qc⟩ := all false true
  have differ {x y : Bool} (e : (⟨x⟩ : ULift.{u} Bool) = ⟨y⟩) : x = y := congrArg ULift.down e
  rcases V.2 a b c with h | h | h
  · exact Bool.noConfusion (differ (qa.symm.trans ((congrArg (fn q) h).trans qb)))
  · exact Bool.noConfusion (differ (pb.symm.trans ((congrArg (fn p) h).trans pc)))
  · exact Bool.noConfusion (differ (pa.symm.trans ((congrArg (fn p) h).trans pc)))

open CountableExponentials (Count countableSets)

/-- cat.classifiers.some-sets, all four clauses, and the paragraph on exponentials. `Some P` is the full
subcategory of the sets with the property `P`. -/
theorem someSets :
    (∀ {P : Type u → Prop} (h : P PUnit) (h' : P (ULift.{u} Bool)),
      (∀ {X Y : Some P} (f : X ⟶ Y), Mono f ↔ Function.Injective (fn f)) ∧
      ∃ k : Classifier (yes h h'), ∀ {S X : Some P} (s : S ⟶ X) (hs : Mono s) (x : X.1),
        fn (k.char s hs) x = ⟨true⟩ ↔ x ∈ Set.range (fn s)) ∧
    (TradingLimits.HasPullbacks (Some (Finite : Type u → Prop)) ∧
      HasClassifier (Some (Finite : Type u → Prop)) ∧ CartesianClosed (Some (Finite : Type u → Prop))) ∧
    (TradingLimits.HasPullbacks Count.{u} ∧ HasClassifier Count.{u} ∧ ¬ CartesianClosed Count.{u}) ∧
    Classifier (yes oneValue.{u} twoValues) ∧
    (∀ f g : values twoValues.{u} ⟶ single oneValue,
      ¬ ∃ (V : Some AtMostTwo.{u}) (p q : V ⟶ values twoValues), Pullback f g p q) ∧
    ¬ ∃ (V : Some AtMostTwo.{u}) (p q : V ⟶ values twoValues), Product p q := by
  have noPullback (f g : values twoValues.{u} ⟶ single oneValue) :
      ¬ ∃ (V : Some AtMostTwo.{u}) (p q : V ⟶ values twoValues), Pullback f g p q := by
    rintro ⟨V, p, q, h⟩
    refine tooSmall p q fun x y => ?_
    obtain ⟨m, hm, _⟩ := h.mediate (single oneValue) (arrow fun _ => ⟨x⟩) (arrow fun _ => ⟨y⟩)
      (sameInto (singleTerminal oneValue) _ _)
    exact ⟨fn m PUnit.unit, (read _ _ _).mp hm.1 PUnit.unit, (read _ _ _).mp hm.2 PUnit.unit⟩
  refine ⟨fun h h' => ⟨someMonic h, someClassifier h h'⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    (someClassifier oneValue twoValues).choose, noPullback, ?_⟩
  · exact somePullbacks fun f g hX hY => by
      have := hX; have := hY
      exact inferInstanceAs (Finite {z : _ × _ // f z.1 = g z.2})
  · exact ⟨_, _, _, (someClassifier (P := Finite) inferInstance inferInstance).choose⟩
  · exact (CartesianClosedLaws.examples.{u, u}).1.2
  · exact somePullbacks (P := Countable) fun f g hX hY => by
      have := hX; have := hY
      exact inferInstanceAs (Countable {z : _ × _ // f z.1 = g z.2})
  · have h := (someClassifier (P := Countable) inferInstance inferInstance).choose
    exact (⟨_, _, _, h⟩ : HasClassifier (Some (Countable : Type u → Prop)))
  · exact fun closed => countableSets.1 (CartesianClosedLaws.closed_iff.mp closed).2.2
  · -- A product would be a pullback over the terminal object.
    rintro ⟨V, p, q, h⟩
    have one := singleTerminal oneValue.{u}
    exact noPullback _ _ ⟨V, p, q, (TradingLimits.overTerminal one (bang one _) (bang one _) p q).mp h⟩

end SomeSets

/-! ### x.cat.classifiers.three -/

section Three

/-- The inclusion of a pair of subsets. -/
def pairOfSubsets {X Y : Type u} (A : Set X) (B : Set Y) : ((A, B) : Type u × Type u) ⟶ (X, Y) :=
  ((Subobjects.subset A).arrow, (Subobjects.subset B).arrow)

theorem pairOfSubsets_monic {X Y : Type u} (A : Set X) (B : Set Y) : Mono (pairOfSubsets A B) :=
  (pairMonic _).mpr ⟨(Subobjects.subset A).mono, (Subobjects.subset B).mono⟩

/-- x.cat.classifiers.three.solution, part (a), in general. -/
theorem pairValues {X Y : Type u} (A : Set X) (B : Set Y) :
    (∀ x, (((pairSets.{u}).char (pairOfSubsets A B) (pairOfSubsets_monic A B)).1 x).down = true ↔ x ∈ A) ∧
    ∀ y, (((pairSets.{u}).char (pairOfSubsets A B) (pairOfSubsets_monic A B)).2 y).down = true ↔ y ∈ B := by
  have e := (pairClassifier (setClassifier.{u} true) (setClassifier true)).choose_spec (pairOfSubsets A B)
    (pairOfSubsets_monic A B) (Subobjects.subset A).mono (Subobjects.subset B).mono
  have m {Z : Type u} (A : Set Z) (z : Z) : z ∈ Set.range (Subobjects.subset A).arrow ↔ z ∈ A :=
    ⟨fun ⟨d, e⟩ => e ▸ d.2, fun h => ⟨⟨z, h⟩, rfl⟩⟩
  constructor
  · intro x
    refine Iff.trans ?_ ((charAt true _ (Subobjects.subset A).mono x).symm.trans (m A x))
    exact iff_of_eq (congrArg (fun f : X ⟶ ULift.{u} Bool => (f x).down = true) (congrArg Prod.fst e))
  · intro y
    refine Iff.trans ?_ ((charAt true _ (Subobjects.subset B).mono y).symm.trans (m B y))
    exact iff_of_eq (congrArg (fun f : Y ⟶ ULift.{u} Bool => (f y).down = true) (congrArg Prod.snd e))

/-- x.cat.classifiers.three.solution, part (a). The numbers 1, 2, 3 are 0, 1, 2 here, and the letters
a and b are `false` and `true`. -/
theorem threePairs :
    Classifier (twoPicks.{0} (true, true)) ∧
    ((∀ x : Fin 3, ((pairSets.char (pairOfSubsets ({0, 2} : Set (Fin 3)) (∅ : Set Bool))
        (pairOfSubsets_monic _ _)).1 x).down = true ↔ x = 0 ∨ x = 2) ∧
      ∀ y : Bool, ((pairSets.char (pairOfSubsets ({0, 2} : Set (Fin 3)) (∅ : Set Bool))
        (pairOfSubsets_monic _ _)).2 y).down = false) ∧
    ∀ A B : Set (PUnit : Type), ∀ a b : Bool, (A = if a then Set.univ else ∅) → (B = if b then Set.univ else ∅) →
      pairSets.char (pairOfSubsets A B) (pairOfSubsets_monic A B) = twoPicks (a, b) := by
  refine ⟨pairSets, ⟨fun x => ((pairValues _ _).1 x).trans (by simp), fun y =>
    Bool.eq_false_of_not_eq_true fun h => ((pairValues _ _).2 y).mp h⟩, fun A B a b hA hB => ?_⟩
  refine Prod.ext (bits fun x => Bool.eq_iff_iff.mpr (((pairValues A B).1 x).trans ?_))
    (bits fun x => Bool.eq_iff_iff.mpr (((pairValues A B).2 x).trans ?_))
  · subst hA
    cases a <;> simp [twoPicks, Classifiers.pick]
  · subst hB
    cases b <;> simp [twoPicks, Classifiers.pick]

open MultigraphCategory EndsExamples

/-- The five edges of part (b). -/
inductive Road
  | c | d | e | f | l
  deriving DecidableEq

/-- The graph `X` of part (b). The vertices 1, 2, 3 are 0, 1, 2. -/
def roads : Graph.{0, 0} where
  V := Fin 3
  E := Road
  s := fun | .c => 0 | .d => 1 | .e => 1 | .f => 2 | .l => 2
  t := fun | .c => 1 | .d => 0 | .e => 2 | .f => 0 | .l => 2

/-- The subgraph `S` with the vertices 1, 2 and the edge `c`. -/
def part' : Graph.{0, 0} where
  V := {x : Fin 3 // x = 0 ∨ x = 1}
  E := {r : Road // r = .c}
  s := fun _ => ⟨0, .inl rfl⟩
  t := fun _ => ⟨1, .inr rfl⟩

/-- Its inclusion. -/
def partIn : part' ⟶ roads := Graphs.arrow (G := part') (H := roads) Subtype.val Subtype.val
  (by rintro ⟨_, rfl⟩; rfl) (by rintro ⟨_, rfl⟩; rfl)

/-- x.cat.classifiers.three.solution, part (b). -/
theorem threeGraphs : ∃ m : Mono partIn,
    (∀ x : Fin 3, (Graphs.vert (Graphs.classifier.char partIn m) x).down = decide (x = 0 ∨ x = 1)) ∧
    ((Graphs.edge (Graphs.classifier.char partIn m) Road.c).down = .all ∧
      (Graphs.edge (Graphs.classifier.char partIn m) Road.d).down = .both ∧
      (Graphs.edge (Graphs.classifier.char partIn m) Road.e).down = .source ∧
      (Graphs.edge (Graphs.classifier.char partIn m) Road.f).down = .target ∧
      (Graphs.edge (Graphs.classifier.char partIn m) Road.l).down = .none) ∧
    ∀ r : Road, (r ∉ Set.range (Graphs.edge partIn) ∧ roads.s r ∈ Set.range (Graphs.vert partIn) ∧
      roads.t r ∈ Set.range (Graphs.vert partIn)) ↔ r = .d := by
  have m : Mono partIn := (Graphs.monic_iff partIn).mpr
    ⟨fun a b h => Subtype.ext h, fun a b h => Subtype.ext h⟩
  have v (x : Fin 3) : x ∈ Set.range (Graphs.vert partIn) ↔ x = 0 ∨ x = 1 :=
    ⟨fun ⟨⟨_, k⟩, h⟩ => h ▸ k, fun h => ⟨(⟨x, h⟩ : {x : Fin 3 // x = 0 ∨ x = 1}), rfl⟩⟩
  have w (r : Road) : r ∈ Set.range (Graphs.edge partIn) ↔ r = .c :=
    ⟨fun ⟨⟨_, k⟩, h⟩ => h ▸ k, fun h => ⟨(⟨r, h⟩ : {r : Road // r = .c}), rfl⟩⟩
  have p (r : Road) := Graphs.place_values _ _ _ (fun h => (Graphs.ends partIn r h).1)
    fun h => (Graphs.ends partIn r h).2
  have outside (r : Road) (h : r ≠ .c) : r ∉ Set.range (Graphs.edge partIn) := fun k => h ((w r).mp k)
  have one : (0 : Fin 3) ∈ Set.range (Graphs.vert partIn) := (v 0).mpr (.inl rfl)
  have two : (1 : Fin 3) ∈ Set.range (Graphs.vert partIn) := (v 1).mpr (.inr rfl)
  have three : (2 : Fin 3) ∉ Set.range (Graphs.vert partIn) := fun h => absurd ((v 2).mp h) (by decide)
  refine ⟨m, ?_, ?_, fun r => ?_⟩
  · rw [Graphs.char_eq]
    exact fun x => Bool.eq_iff_iff.mpr (ULift.ext_iff.symm.trans
      (((Graphs.mark_vertex partIn x).trans (v x)).trans decide_eq_true_iff.symm))
  · rw [Graphs.char_eq]
    exact ⟨(p .c).1 ((w .c).mpr rfl), (p .d).2.1 (outside .d nofun) two one,
      (p .e).2.2.1 (outside .e nofun) two three, (p .f).2.2.2.1 (outside .f nofun) three one,
      (p .l).2.2.2.2.1 (outside .l nofun) three three⟩
  · cases r
    · exact ⟨fun h => (h.1 ((w .c).mpr rfl)).elim, nofun⟩
    · exact ⟨fun _ => rfl, fun _ => ⟨outside .d nofun, two, one⟩⟩
    · exact ⟨fun h => (three h.2.2).elim, nofun⟩
    · exact ⟨fun h => (three h.2.1).elim, nofun⟩
    · exact ⟨fun h => (three h.2.1).elim, nofun⟩

open SetsWithAction

/-- The set `X` of part (c). The numbers 1 to 5 are 0 to 4. -/
def steps' : IdemSet.{0} := ⟨Fin 5, ![0, 0, 2, 2, 0], by decide⟩

/-- The subset `J` with the restricted function. -/
def settled : IdemSet.{0} := ⟨{x : Fin 5 // x = 0 ∨ x = 4}, fun _ => ⟨0, .inl rfl⟩, rfl⟩

/-- Its inclusion. -/
def settledIn : settled ⟶ steps' := Idempotents.arrow Subtype.val fun ⟨x, h⟩ => by
  rcases h with rfl | rfl <;> rfl

open Idempotents in
/-- x.cat.classifiers.three.solution, part (c). -/
theorem threeSteps : ∃ m : Mono settledIn,
    (∀ x : Fin 5, (fn (classifier.char settledIn m) x).down = ![.now, .next, .never, .never, .now] x) ∧
    ¬ ∃ f : steps' ⟶ truth, fn f (1 : Fin 5) = ⟨.never⟩ ∧ fn f (0 : Fin 5) = ⟨.now⟩ := by
  have m : Mono settledIn := (monic_iff _).mpr Subtype.val_injective
  have w (x : Fin 5) : x ∈ Set.range (fn settledIn) ↔ x = 0 ∨ x = 4 :=
    ⟨fun ⟨d, h⟩ => h ▸ d.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  refine ⟨m, fun x => ?_, ?_⟩
  · rw [char_eq]
    have p (x : Fin 5) := phase_values settledIn x
    have one : (0 : Fin 5) ∈ Set.range (fn settledIn) := (w 0).mpr (.inl rfl)
    have three : (2 : Fin 5) ∉ Set.range (fn settledIn) := fun h => absurd ((w 2).mp h) (by decide)
    fin_cases x
    · exact (p 0).1 one
    · exact (p 1).2.1 (fun h => absurd ((w 1).mp h) (by decide)) one
    · exact (p 2).2.2.1 three
    · exact (p 3).2.2.1 three
    · exact (p 4).1 ((w 4).mpr (.inr rfl))
  · rintro ⟨f, one, two⟩
    have moved := step f (1 : Fin 5)
    have e : (⟨.now⟩ : ULift.{0} When) = ⟨.never⟩ := two.symm.trans (moved.trans (congrArg truth.e one))
    exact When.noConfusion (congrArg ULift.down e)

/-- x.cat.classifiers.three.solution, part (d). -/
theorem threePoints :
    (∃ p : ((PUnit, PUnit) : Type × Type) ⟶ (ULift Bool, ULift Bool),
      p ≠ twoPicks (true, true) ∧ p ≠ twoPicks (false, false)) ∧
    (∃ p : oneLoop.{0, 0} ⟶ Graphs.truth, p ≠ Graphs.yes ∧ p ≠ Graphs.loop .none rfl) ∧
    (∀ p : Idempotents.one.{0} ⟶ Idempotents.truth, p = Idempotents.yes ∨ p = Idempotents.point .never rfl) ∧
    Nat.card Idempotents.truth.{0}.carrier = 3 := by
  have two := pairsOfSets.{0}.2.2.1.1
  exact ⟨⟨twoPicks (true, false), fun h => by simpa using two h, fun h => by simpa using two h⟩,
    ⟨Graphs.loop .both rfl, graphs.{0, 0}.2.2.2.1.2.2.1.symm, graphs.{0, 0}.2.2.2.1.2.2.2.1.symm⟩,
    idempotents.{0}.2.2.2.1.2.1, idempotents.{0}.2.2.2.1.1⟩

end Three

/-- x.cat.classifiers.three.solution, parts (a) to (d). -/
theorem three : type_of% threePairs ∧ type_of% threeGraphs ∧ type_of% threeSteps ∧ type_of% threePoints :=
  ⟨threePairs, threeGraphs, threeSteps, threePoints⟩

end Arche.Lessons.Category.ClassifierExamples
