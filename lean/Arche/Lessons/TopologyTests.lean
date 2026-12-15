import Mathlib.Topology.Constructions

/-! B 4.3.3. The maps of the diagram are continuous in Top. The two
continuity tests themselves only need the functions defining the carriers.
Lean orders topologies by reverse inclusion of opens. -/

namespace Arche.TopologyTests
open scoped Topology

variable {X Y Z W : Type*}

section Pullback
variable (f : X → Z) (g : Y → Z)

abbrev Pull := {p : X × Y // f p.1 = g p.2}

def px (p : Pull f g) : X := p.val.1
def py (p : Pull f g) : Y := p.val.2

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]

theorem pullLegs : Continuous (px f g) ∧ Continuous (py f g) :=
  ⟨continuous_fst.comp continuous_subtypeVal, continuous_snd.comp continuous_subtypeVal⟩

theorem pullSquare [TopologicalSpace Z] (hf : Continuous f) (hg : Continuous g) :
    Continuous (px f g) ∧ Continuous (py f g) ∧ f ∘ px f g = g ∘ py f g ∧
    Continuous (f ∘ px f g) ∧ Continuous (g ∘ py f g) := by
  obtain ⟨hx, hy⟩ := pullLegs f g
  exact ⟨hx, hy, funext (fun p ↦ p.property), hf.comp hx, hg.comp hy⟩

/-- Postcompose by the two projections. Quote the subspace and product tests in reverse. -/
theorem pullTest (u : W → Pull f g) :
    Continuous u ↔ Continuous (px f g ∘ u) ∧ Continuous (py f g ∘ u) := by
  constructor
  · intro hu
    exact ⟨(pullLegs f g).1.comp hu, (pullLegs f g).2.comp hu⟩
  · rintro ⟨hx, hy⟩
    exact continuous_induced_rng.mpr (continuous_prodMk.mpr ⟨hx, hy⟩)

theorem pullLift (a : W → X) (b : W → Y) (ha : Continuous a) (hb : Continuous b)
    (h : f ∘ a = g ∘ b) :
    ∃! u : W → Pull f g, Continuous u ∧ px f g ∘ u = a ∧ py f g ∘ u = b := by
  let pair : W → Pull f g := fun w ↦ ⟨(a w, b w), congrFun h w⟩
  refine ⟨pair, ⟨(pullTest f g pair).mpr ⟨ha, hb⟩, rfl, rfl⟩, ?_⟩
  rintro v ⟨_, hx, hy⟩
  exact funext fun w ↦ Subtype.ext (Prod.ext (congrFun hx w) (congrFun hy w))

/-- The identity from any competing topology into the subspace is continuous. -/
theorem coarsest (t : TopologicalSpace (Pull f g))
    (hx : Continuous[t, ‹TopologicalSpace X›] (px f g))
    (hy : Continuous[t, ‹TopologicalSpace Y›] (py f g)) :
    t ≤ (TopologicalSpace.induced Subtype.val (inferInstance : TopologicalSpace (X × Y))) := by
  exact continuous_id_iff_le.mp ((@pullTest X Y Z (Pull f g) f g _ _ t id).mpr ⟨hx, hy⟩)

end Pullback

section Pushout
variable (f : Z → X) (g : Z → Y)

/-- Quot identifies these generator pairs, so a map descends once it respects each generator. -/
inductive Seam : X ⊕ Y → X ⊕ Y → Prop
  | join (z : Z) : Seam (.inl (f z)) (.inr (g z))

abbrev Push := Quot (Seam f g)
def ix (x : X) : Push f g := Quot.mk _ (.inl x)
def iy (y : Y) : Push f g := Quot.mk _ (.inr y)

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]

theorem pushLegs : Continuous (ix f g) ∧ Continuous (iy f g) :=
  ⟨continuous_quot_mk.comp continuous_inl, continuous_quot_mk.comp continuous_inr⟩

theorem pushSquare [TopologicalSpace Z] (hf : Continuous f) (hg : Continuous g) :
    Continuous (ix f g) ∧ Continuous (iy f g) ∧ ix f g ∘ f = iy f g ∘ g ∧
    Continuous (ix f g ∘ f) ∧ Continuous (iy f g ∘ g) := by
  obtain ⟨hx, hy⟩ := pushLegs f g
  exact ⟨hx, hy, funext (fun z ↦ Quot.sound (.join z)), hx.comp hf, hy.comp hg⟩

/-- Precompose by the two coprojections. Quote the quotient and disjoint union tests in reverse. -/
theorem pushTest (v : Push f g → W) :
    Continuous v ↔ Continuous (v ∘ ix f g) ∧ Continuous (v ∘ iy f g) := by
  constructor
  · intro hv
    exact ⟨hv.comp (pushLegs f g).1, hv.comp (pushLegs f g).2⟩
  · intro both
    exact continuous_coinduced_dom.mpr (continuous_sum_dom.mpr both)

theorem pushDesc (a : X → W) (b : Y → W) (ha : Continuous a) (hb : Continuous b)
    (h : a ∘ f = b ∘ g) :
    ∃! v : Push f g → W, Continuous v ∧ v ∘ ix f g = a ∧ v ∘ iy f g = b := by
  have respect : ∀ s t, Seam f g s t → Sum.elim a b s = Sum.elim a b t := by
    rintro _ _ ⟨z⟩
    exact congrFun h z
  let glue : Push f g → W := Quot.lift (Sum.elim a b) respect
  refine ⟨glue, ⟨(pushTest f g glue).mpr ⟨ha, hb⟩, rfl, rfl⟩, ?_⟩
  rintro v ⟨_, hx, hy⟩
  funext p
  refine Quot.inductionOn p ?_
  rintro (x | y)
  · exact congrFun hx x
  · exact congrFun hy y

/-- The identity from the quotient to any competing topology is continuous. -/
theorem finest (t : TopologicalSpace (Push f g))
    (hx : Continuous[‹TopologicalSpace X›, t] (ix f g))
    (hy : Continuous[‹TopologicalSpace Y›, t] (iy f g)) :
    TopologicalSpace.coinduced (Quot.mk (Seam f g)) (inferInstance : TopologicalSpace (X ⊕ Y)) ≤ t :=
  continuous_id_iff_le.mp ((@pushTest X Y Z (Push f g) f g _ _ t id).mpr ⟨hx, hy⟩)

end Pushout

section Trials

/-- An open set whose inverse image contains one point but misses another. -/
theorem cannotSeparate {A B : Type*} [t : TopologicalSpace B] (u : A → B) (a b : A)
    {V : Set B} (hV : IsOpen V) (yes : u a ∈ V) (no : u b ∉ V) :
    ¬ Continuous[⊤, t] u := by
  intro hu
  rcases (TopologicalSpace.isOpen_top_iff _).mp (continuous_def.mp hu V hV) with none | all
  · have ha : a ∈ u ⁻¹' V := yes
    rw [none] at ha
    exact ha
  · exact no (show b ∈ u ⁻¹' V from all.symm ▸ Set.mem_univ _)

theorem pointPreimage (u : Unit → W) (V : Set W) :
    u ⁻¹' V = ∅ ∨ u ⁻¹' V = Set.univ := by
  by_cases h : u () ∈ V
  · right
    ext x
    cases x
    simp [h]
  · left
    ext x
    cases x
    simp [h]

theorem pointMap (t : TopologicalSpace W) (u : Unit → W) :
    Continuous[⊥, t] u := by
  apply continuous_def.mpr
  intro V _
  rcases pointPreimage u V with empty | full
  · rw [empty]
    exact isOpen_empty
  · rw [full]
    exact isOpen_univ

theorem pointInclusions (t : TopologicalSpace (Unit ⊕ Unit)) :
    Continuous[⊥, t] (@Sum.inl Unit Unit) ∧ Continuous[⊥, t] (@Sum.inr Unit Unit) :=
  ⟨pointMap t _, pointMap t _⟩

theorem lampExtension [TopologicalSpace W] (a b : Unit → W) :
    ∃! v : Unit ⊕ Unit → W, Continuous v ∧ v ∘ Sum.inl = a ∧ v ∘ Sum.inr = b := by
  refine ⟨Sum.elim a b, ⟨continuous_of_discreteTopology, rfl, rfl⟩, ?_⟩
  rintro v ⟨_, hx, hy⟩
  funext p
  cases p with
  | inl x => exact congrFun hx x
  | inr y => exact congrFun hy y

theorem brokenLamp :
    Continuous[⊥, ⊤] (@Sum.inl Unit Unit) ∧ Continuous[⊥, ⊤] (@Sum.inr Unit Unit) ∧
    Continuous (fun _ : Unit ↦ true) ∧ Continuous (fun _ : Unit ↦ false) ∧
    ¬ ∃ v : Unit ⊕ Unit → Bool, Continuous[⊤, ⊥] v ∧
      v ∘ Sum.inl = (fun _ ↦ true) ∧ v ∘ Sum.inr = (fun _ ↦ false) := by
  refine ⟨(pointInclusions ⊤).1, (pointInclusions ⊤).2, pointMap _ _, pointMap _ _, ?_⟩
  rintro ⟨v, hv, hl, hr⟩
  have yes : v (.inl ()) = true := congrFun hl ()
  have off : v (.inr ()) = false := congrFun hr ()
  exact cannotSeparate v (.inl ()) (.inr ()) (isOpen_discrete {true}) yes (by simp [off]) hv

inductive Fog | zero | one
instance : TopologicalSpace Fog := ⊤
def readStar (_ : Fog) : Unit := ()

/-- The projections land in the indiscrete pair and a singleton respectively. -/
theorem recordLegs (t : TopologicalSpace (Pull readStar id)) :
    Continuous[t, ⊤] (px readStar id) ∧ Continuous[t, ⊥] (py readStar id) :=
  ⟨continuous_top, @continuous_const _ _ t ⊥ ()⟩

/-- Choose the indiscrete target directly, before any general topology tests. -/
theorem elementaryRecord [t : TopologicalSpace W] (a : W → Fog) (b : W → Unit) :
    ∃! u : W → Pull readStar id, Continuous[t, ⊤] u ∧
      px readStar id ∘ u = a ∧ py readStar id ∘ u = b := by
  let record : W → Pull readStar id := fun w ↦ ⟨(a w, ()), rfl⟩
  have star : py readStar id ∘ record = b := funext fun _ ↦ Subsingleton.elim _ _
  refine ⟨record, ⟨continuous_top, rfl, star⟩, ?_⟩
  rintro rival ⟨_, hx, hy⟩
  exact funext fun w ↦ Subtype.ext (Prod.ext (congrFun hx w) (congrFun (hy.trans star.symm) w))

/-- Later, compare this choice with the matching-pair subspace. -/
theorem recordTopology : (inferInstance : TopologicalSpace (Pull readStar id)) = ⊤ := by
  apply top_unique
  exact coarsest readStar id ⊤ (recordLegs ⊤).1 (recordLegs ⊤).2

theorem brokenRecord :
    Continuous readStar ∧ Continuous (@id Unit) ∧
    Continuous[⊥, ⊤] (px readStar id) ∧ Continuous[⊥, ⊥] (py readStar id) ∧
    Continuous (@id Fog) ∧ Continuous readStar ∧ readStar ∘ id = id ∘ readStar ∧
    ¬ ∃ u : Fog → Pull readStar id, Continuous[⊤, ⊥] u ∧
      px readStar id ∘ u = id ∧ py readStar id ∘ u = readStar := by
  refine ⟨continuous_const, continuous_id, (recordLegs ⊥).1, (recordLegs ⊥).2,
    continuous_id, continuous_const, rfl, ?_⟩
  rintro ⟨u, hu, hx, _⟩
  let z : Pull readStar id := ⟨(.zero, ()), rfl⟩
  have yes : u .zero = z := Subtype.ext (Prod.ext (congrFun hx .zero) (Subsingleton.elim _ _))
  have no : u .one ≠ z := by
    intro he
    have contra : Fog.one = .zero := (congrFun hx .one).symm.trans (congrArg (px readStar id) he)
    cases contra
  exact @cannotSeparate _ _ ⊥ u .zero .one {z} trivial yes no hu

end Trials

section Gluing

variable (Z : Type*)
def plug (_ : Z) := false
def off (_ : Bool) := false
abbrev Corner := Push (plug Z) (plug Z)
def centre := ix (plug Z) (plug Z) false
def left := ix (plug Z) (plug Z) true
def right := iy (plug Z) (plug Z) true

/-- All sets pull back to open sets on both sides. Light just the left tip. -/
theorem transfer [TopologicalSpace Z] :
    Continuous (plug Z) ∧ (∀ U : Set (Corner Z), IsOpen U) ∧
    (∃! v : Corner Z → Bool, Continuous v ∧
      v ∘ ix (plug Z) (plug Z) = id ∧ v ∘ iy (plug Z) (plug Z) = off) := by
  refine ⟨continuous_const, ?_, pushDesc _ _ _ _ continuous_id continuous_const rfl⟩
  intro U
  exact isOpen_coinduced.mpr (isOpen_sum_iff.mpr ⟨isOpen_discrete _, isOpen_discrete _⟩)

/-- Nonemptiness is used for one actual identification. Two lamps distinguish all survivors. -/
theorem threePoints [TopologicalSpace Z] [Nonempty Z] :
    centre Z = iy (plug Z) (plug Z) false ∧
    (∀ p : Corner Z, p = centre Z ∨ p = left Z ∨ p = right Z) ∧
    centre Z ≠ left Z ∧ centre Z ≠ right Z ∧ left Z ≠ right Z := by
  obtain ⟨z⟩ := ‹Nonempty Z›
  have join : centre Z = iy (plug Z) (plug Z) false := Quot.sound (.join z)
  refine ⟨join, ?_, ?_⟩
  · intro p
    refine Quot.inductionOn p ?_
    rintro ((_|_)|(_|_))
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inl join.symm
    · exact .inr (.inr rfl)
  · obtain ⟨v, ⟨_, vl, vr⟩, _⟩ := (transfer Z).2.2
    obtain ⟨w, ⟨_, wl, wr⟩, _⟩ :=
      pushDesc (plug Z) (plug Z) off id continuous_const continuous_id rfl
    have vc : v (centre Z) = false := congrFun vl false
    have vx : v (left Z) = true := congrFun vl true
    have vy : v (right Z) = false := congrFun vr true
    have wc : w (centre Z) = false := congrFun wl false
    have wy : w (right Z) = true := congrFun wr true
    exact ⟨fun h ↦ Bool.false_ne_true (vc.symm.trans ((congrArg v h).trans vx)),
      fun h ↦ Bool.false_ne_true (wc.symm.trans ((congrArg w h).trans wy)),
      fun h ↦ Bool.false_ne_true (vy.symm.trans ((congrArg v h.symm).trans vx))⟩

theorem brokenTransfer :
    Continuous[⊥, ⊤] (ix (plug Z) (plug Z)) ∧ Continuous[⊥, ⊤] (iy (plug Z) (plug Z)) ∧
    Continuous (@id Bool) ∧ Continuous off ∧ id ∘ plug Z = off ∘ plug Z ∧
    ¬ ∃ v : Corner Z → Bool, Continuous[⊤, ⊥] v ∧
      v ∘ ix (plug Z) (plug Z) = id ∧ v ∘ iy (plug Z) (plug Z) = off := by
  refine ⟨continuous_top, continuous_top, continuous_id, continuous_const, rfl, ?_⟩
  rintro ⟨v, hv, hl, hr⟩
  have yes : v (left Z) = true := congrFun hl true
  have dim : v (right Z) = false := congrFun hr true
  exact cannotSeparate v (left Z) (right Z) (isOpen_discrete {true}) yes (by simp [dim]) hv

end Gluing

theorem lampTopology : (inferInstance : TopologicalSpace (Unit ⊕ Unit)) = ⊥ ∧
    Continuous (@Sum.inl Unit Unit) ∧ Continuous (@Sum.inr Unit Unit) :=
  ⟨DiscreteTopology.eq_bot, pointInclusions _⟩

theorem pairRecord [TopologicalSpace W] (a : W → Fog) (b : W → Unit) :
    ∃! u : W → Pull readStar id, Continuous u ∧ px readStar id ∘ u = a ∧
      py readStar id ∘ u = b :=
  pullLift _ _ a b continuous_top (show Continuous (fun _ ↦ ()) from continuous_const)
    (Subsingleton.elim _ _)

/-- If the subspace were finest, continuity would survive changing the target to discrete. -/
theorem pullNotFinest :
    ¬ ((inferInstance : TopologicalSpace (Pull readStar id)) ≤ ⊥) := by
  intro h
  obtain ⟨u, ⟨hu, hx, hy⟩, _⟩ := pairRecord id readStar
  exact brokenRecord.2.2.2.2.2.2.2 ⟨u, continuous_le_rng h hu, hx, hy⟩

/-- If the quotient were coarsest, continuity would survive changing the source to indiscrete. -/
theorem pushNotCoarsest (Z : Type*) [TopologicalSpace Z] :
    ¬ (⊤ ≤ (inferInstance : TopologicalSpace (Corner Z))) := by
  intro h
  obtain ⟨v, ⟨hv, hx, hy⟩, _⟩ := (transfer Z).2.2
  exact (brokenTransfer Z).2.2.2.2.2 ⟨v, continuous_le_dom h hv, hx, hy⟩

end Arche.TopologyTests
