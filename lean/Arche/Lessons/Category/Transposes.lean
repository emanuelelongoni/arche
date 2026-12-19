import Arche.Lessons.Category.Evaluation
import Arche.Lessons.Category.FiniteProducts
import Arche.Lessons.Category.PointsAndProbes
import Arche.Lessons.Category.SetQuotients

/-!
Certificates for exponentials in an arbitrary category (issue 505). In Lean, `f ≫ g` is the prose
`g ∘ f`. A product `A × B` is chosen for every two objects, as in cat.transpose.all, and every theorem
holds for every such choice. `IsExp` is the textbook condition "exactly one `h` with
`ev ∘ (h × 1) = f`". Mathlib's exponentials, currying and limits are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.Transposes

open CategoryTheory Arche.PairCodes Arche.Lessons.Category.Universal IsomorphismRules ProductArrows
  TerminalObjects

universe v u

section General

variable {C : Type u} [Category.{v} C] (c : Choice C)

/-- `h × 1_B`, between the chosen products. -/
noncomputable def cross {A A' : C} (h : A ⟶ A') (B : C) : c.prod A B ⟶ c.prod A' B :=
  times (c.binary A B) (c.binary A' B) h (𝟙 B)

theorem cross_fst {A A' : C} (h : A ⟶ A') (B : C) : cross c h B ≫ c.fst A' B = c.fst A B ≫ h :=
  times_fst _ _ _ _

theorem cross_snd {A A' : C} (h : A ⟶ A') (B : C) : cross c h B ≫ c.snd A' B = c.snd A B := by
  rw [cross, times_snd, Category.comp_id]

/-- `h × 1_B` is recognised by its two components. -/
theorem cross_eq {A A' : C} (h : A ⟶ A') (B : C) {m : c.prod A B ⟶ c.prod A' B}
    (h₁ : m ≫ c.fst A' B = c.fst A B ≫ h) (h₂ : m ≫ c.snd A' B = c.snd A B) : cross c h B = m :=
  sameReadings (c.binary A' B) _ _ ((cross_fst c h B).trans h₁.symm) ((cross_snd c h B).trans h₂.symm)

/-- cat.pairing.interchange, clause 1. -/
theorem cross_id (A B : C) : cross c (𝟙 A) B = 𝟙 (c.prod A B) := (interchange (c.binary A B)).1

/-- cat.pairing.interchange, clause 2, with an identity in the second place. -/
theorem cross_comp {A A' A'' : C} (h : A ⟶ A') (k : A' ⟶ A'') (B : C) :
    cross c (h ≫ k) B = cross c h B ≫ cross c k B := by
  have law := (interchange (c.binary A B)).2.1 (c.binary A' B) (c.binary A'' B) h k (𝟙 B) (𝟙 B)
  rw [Category.comp_id] at law
  exact law.symm

variable {c}

/-- cat.transpose.all. `E` with `ev` is an exponential of `K` by `B`. -/
def IsExp (c : Choice C) {B K E : C} (ev : c.prod E B ⟶ K) : Prop :=
  ∀ (A : C) (f : c.prod A B ⟶ K), ∃! h : A ⟶ E, cross c h B ≫ ev = f

/-- cat.transpose.all. The transpose `f♯`. -/
noncomputable def sharp {B K E : C} {ev : c.prod E B ⟶ K} (hE : IsExp c ev) {A : C}
    (f : c.prod A B ⟶ K) : A ⟶ E := (hE A f).exists.choose

/-- cat.transpose.all. The arrow `h♭ = ev ∘ (h × 1)`. -/
noncomputable def flat {B K E : C} (ev : c.prod E B ⟶ K) {A : C} (h : A ⟶ E) : c.prod A B ⟶ K :=
  cross c h B ≫ ev

/-- cat.transpose.all. Every two objects have an exponential. No choice of products is made. -/
def HasExponentials (C : Type u) [Category.{v} C] : Prop :=
  ∀ B K : C, ∃ (E Q : C) (q₁ : Q ⟶ E) (q₂ : Q ⟶ B) (ev : Q ⟶ K), Exponential q₁ q₂ ev

/-- cat.closed.category. All finite products and all exponentials. -/
def CartesianClosed (C : Type u) [Category.{v} C] : Prop :=
  FiniteProducts.HasFiniteProducts C ∧ HasExponentials C

/-- The chosen products and the products given with their projections define the same notion. -/
theorem exponential_iff {B K E : C} (ev : c.prod E B ⟶ K) :
    Exponential (c.fst E B) (c.snd E B) ev ↔ IsExp c ev := by
  -- `h × 1` is the only arrow with the two required components.
  have read {A P : C} {p₁ : P ⟶ A} {p₂ : P ⟶ B} (hP : Product p₁ p₂) (f : P ⟶ K) (h : A ⟶ E) :
      (∀ m : P ⟶ c.prod E B, m ≫ c.fst E B = p₁ ≫ h → m ≫ c.snd E B = p₂ → m ≫ ev = f) ↔
        times hP (c.binary E B) h (𝟙 B) ≫ ev = f := by
    constructor
    · exact fun all => all _ (times_fst _ _ _ _) ((times_snd _ _ _ _).trans (Category.comp_id _))
    · intro one m h₁ h₂
      rw [(times_spec hP (c.binary E B) h (𝟙 B)).2 m h₁ (h₂.trans (Category.comp_id _).symm)]
      exact one
  constructor
  · intro H A f
    obtain ⟨h, hh, only⟩ := H.transpose (c.fst A B) (c.snd A B) (c.binary A B) f
    exact ⟨h, (read (c.binary A B) f h).mp hh, fun k hk => only k ((read (c.binary A B) f k).mpr hk)⟩
  · refine fun H => ⟨c.binary E B, fun {A P} p₁ p₂ hP f => ?_⟩
    -- Compare `P` with the chosen product of `A` and `B`.
    obtain ⟨i, ⟨i₁, i₂⟩, _⟩ := comparison (c.binary A B) hP
    have move (h : A ⟶ E) : i.hom ≫ times hP (c.binary E B) h (𝟙 B) = cross c h B := by
      apply sameReadings (c.binary E B)
      · rw [Category.assoc, times_fst, cross_fst, ← Category.assoc, i₁]
      · rw [Category.assoc, times_snd, cross_snd, Category.comp_id, i₂]
    obtain ⟨h, hh, only⟩ := H A (i.hom ≫ f)
    have turn (k : A ⟶ E) : cross c k B ≫ ev = i.hom ≫ f ↔
        times hP (c.binary E B) k (𝟙 B) ≫ ev = f := by
      rw [← move, Category.assoc]
      exact ⟨fun e => (cancel_epi i.hom).mp e, fun e => by rw [e]⟩
    exact ⟨h, (read hP f h).mpr ((turn h).mp hh),
      fun k hk => only k ((turn k).mpr ((read hP f k).mp hk))⟩

/-- cat.transpose.all, the remark on the choice of products. `θ` respects the projections, the square
commutes, and evaluation is carried over by the inverse of `θ`. -/
theorem otherProducts {c c' : Choice C} {B K E : C} (ev : c.prod E B ⟶ K) (hE : IsExp c ev)
    (θ : ∀ A : C, c.prod A B ≅ c'.prod A B)
    (h₁ : ∀ A, (θ A).hom ≫ c'.fst A B = c.fst A B) (h₂ : ∀ A, (θ A).hom ≫ c'.snd A B = c.snd A B) :
    (∀ {A A' : C} (h : A ⟶ A'), (θ A).hom ≫ cross c' h B = cross c h B ≫ (θ A').hom) ∧
    IsExp c' ((θ E).inv ≫ ev) := by
  have square {A A' : C} (h : A ⟶ A') : (θ A).hom ≫ cross c' h B = cross c h B ≫ (θ A').hom := by
    -- Both sides have the same two components.
    apply sameReadings (c'.binary A' B)
    · rw [Category.assoc, cross_fst, ← Category.assoc, h₁, Category.assoc, h₁, cross_fst]
    · rw [Category.assoc, cross_snd, h₂, Category.assoc, h₂, cross_snd]
  refine ⟨square, fun A f => ?_⟩
  have turn (h : A ⟶ E) : cross c' h B ≫ (θ E).inv ≫ ev = f ↔ cross c h B ≫ ev = (θ A).hom ≫ f := by
    have moved : (θ A).hom ≫ cross c' h B ≫ (θ E).inv ≫ ev = cross c h B ≫ ev := by
      rw [← Category.assoc, square, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← moved]
    exact ⟨fun e => by rw [e], fun e => (cancel_epi (θ A).hom).mp e⟩
  obtain ⟨h, hh, only⟩ := hE A ((θ A).hom ≫ f)
  exact ⟨h, (turn h).mpr hh, fun k hk => only k ((turn k).mp hk)⟩

/-- An exponential with any product as source of evaluation gives one, on the same object, for the
chosen products. -/
theorem ofExponential (c : Choice C) {B K E Q : C} {q₁ : Q ⟶ E} {q₂ : Q ⟶ B} {ev : Q ⟶ K}
    (H : Exponential q₁ q₂ ev) : ∃ i : c.prod E B ≅ Q, i.hom ≫ q₁ = c.fst E B ∧
      i.hom ≫ q₂ = c.snd E B ∧ IsExp c (i.hom ≫ ev) := by
  obtain ⟨i, ⟨i₁, i₂⟩, _⟩ := comparison (c.binary E B) H.product
  refine ⟨i, i₁, i₂, fun A f => ?_⟩
  obtain ⟨h, hh, only⟩ := H.transpose (c.fst A B) (c.snd A B) (c.binary A B) f
  refine ⟨h, ?_, fun k hk => only k fun m m₁ m₂ => ?_⟩
  · change cross c h B ≫ i.hom ≫ ev = f
    rw [← Category.assoc]
    apply hh
    · rw [Category.assoc, i₁, cross_fst]
    · rw [Category.assoc, i₂, cross_snd]
  · have same : m = cross c k B ≫ i.hom := by
      apply sameReadings H.product
      · rw [m₁, Category.assoc, i₁, cross_fst]
      · rw [m₂, Category.assoc, i₂, cross_snd]
    rw [same, Category.assoc, hk]

/-- "Has all exponentials", read with chosen products. -/
theorem hasExponentials_iff (c : Choice C) :
    HasExponentials C ↔ ∀ B K : C, ∃ (E : C) (ev : c.prod E B ⟶ K), IsExp c ev := by
  constructor
  · intro H B K
    obtain ⟨E, Q, q₁, q₂, ev, h⟩ := H B K
    obtain ⟨i, _, _, hE⟩ := ofExponential c h
    exact ⟨E, _, hE⟩
  · intro H B K
    obtain ⟨E, ev, hE⟩ := H B K
    exact ⟨E, _, _, _, ev, (exponential_iff ev).mpr hE⟩

/-- If all binary products exist, one can be chosen for every two objects. -/
theorem chosen (h : FiniteProducts.HasBinaryProducts C) : Nonempty (Choice C) := by
  choose prod fst snd binary using h
  exact ⟨⟨prod, fst, snd, binary⟩⟩

variable {B K E : C} {ev : c.prod E B ⟶ K}

/-- cat.transpose.correspondence.proof, step 1. The definition of the transpose. -/
theorem flat_sharp (hE : IsExp c ev) {A : C} (f : c.prod A B ⟶ K) : flat ev (sharp hE f) = f :=
  (hE A f).exists.choose_spec

/-- cat.transpose.correspondence.proof, step 2. Uniqueness of the transpose. -/
theorem sharp_flat (hE : IsExp c ev) {A : C} (g : A ⟶ E) : sharp hE (flat ev g) = g :=
  -- Both arrows have the same flat.
  (hE A (flat ev g)).unique (flat_sharp hE (flat ev g)) rfl

/-- Arrows into an exponential are equal if their flats are. -/
theorem sameFlat (hE : IsExp c ev) {A : C} {g g' : A ⟶ E} (h : flat ev g = flat ev g') : g = g' := by
  rw [← sharp_flat hE g, h, sharp_flat hE g']

/-- cat.transpose.correspondence.proof, step 3, first equation. -/
theorem flat_id : flat ev (𝟙 E) = ev := by rw [flat, cross_id, Category.id_comp]

/-- cat.transpose.correspondence.proof, step 4, first equation. -/
theorem flat_comp {A A' : C} (h : A' ⟶ A) (g : A ⟶ E) : flat ev (h ≫ g) = cross c h B ≫ flat ev g := by
  rw [flat, cross_comp, Category.assoc, flat]

/-- cat.transpose.correspondence.proof, step 4, second equation. -/
theorem sharp_comp (hE : IsExp c ev) {A A' : C} (h : A' ⟶ A) (f : c.prod A B ⟶ K) :
    sharp hE (cross c h B ≫ f) = h ≫ sharp hE f := by
  have step : flat ev (h ≫ sharp hE f) = cross c h B ≫ f := by rw [flat_comp, flat_sharp hE]
  rw [← step, sharp_flat hE]

/-- cat.transpose.correspondence.proof, clauses 1–3. -/
theorem correspondence (hE : IsExp c ev) :
    (∀ A : C, (∀ f : c.prod A B ⟶ K, flat ev (sharp hE f) = f) ∧
      ∀ g : A ⟶ E, sharp hE (flat ev g) = g) ∧
    (flat ev (𝟙 E) = ev ∧ sharp hE ev = 𝟙 E) ∧
    (∀ {A A' : C} (h : A' ⟶ A),
      (∀ g : A ⟶ E, flat ev (h ≫ g) = cross c h B ≫ flat ev g) ∧
      ∀ f : c.prod A B ⟶ K, sharp hE (cross c h B ≫ f) = h ≫ sharp hE f) ∧
    ∀ {A : C} (g g' : A ⟶ E), flat ev g = flat ev g' → g = g' := by
  refine ⟨fun A => ⟨flat_sharp hE, sharp_flat hE⟩, ⟨flat_id, ?_⟩,
    fun h => ⟨flat_comp h, sharp_comp hE h⟩, fun _ _ => sameFlat hE⟩
  -- Step 3. Apply ♯ to both sides.
  have both : sharp hE (flat ev (𝟙 E)) = sharp hE ev := congrArg _ flat_id
  rw [← both, sharp_flat hE]

/-! ### Uniqueness, directly -/

/-- cat.transpose.unique.proof-direct, steps 2 and 3. -/
theorem thereAndBack {E' : C} {ev' : c.prod E' B ⟶ K} (hE : IsExp c ev) {w : E ⟶ E'} {z : E' ⟶ E}
    (hw : cross c w B ≫ ev' = ev) (hz : cross c z B ≫ ev = ev') : w ≫ z = 𝟙 E := by
  -- Step 2.
  have trip : cross c (w ≫ z) B ≫ ev = ev := by
    calc
      cross c (w ≫ z) B ≫ ev = cross c w B ≫ cross c z B ≫ ev := by rw [cross_comp, Category.assoc]
      _ = cross c w B ≫ ev' := by rw [hz]
      _ = ev := hw
  -- Step 3. The identity has the same property.
  have home : cross c (𝟙 E) B ≫ ev = ev := by rw [cross_id, Category.id_comp]
  exact (hE E ev).unique trip home

/-- cat.transpose.unique.proof-direct. -/
theorem uniqueDirect {E' : C} {ev' : c.prod E' B ⟶ K} (hE : IsExp c ev) (hE' : IsExp c ev') :
    ∃ (w : E ⟶ E') (z : E' ⟶ E),
      (cross c w B ≫ ev' = ev ∧ ∀ w', cross c w' B ≫ ev' = ev → w' = w) ∧
      (cross c z B ≫ ev = ev' ∧ ∀ z', cross c z' B ≫ ev = ev' → z' = z) ∧ Inverse w z := by
  -- Step 1.
  obtain ⟨w, hw, onlyW⟩ := hE' E ev
  obtain ⟨z, hz, onlyZ⟩ := hE E' ev'
  -- Steps 2 to 4.
  exact ⟨w, z, ⟨hw, onlyW⟩, ⟨hz, onlyZ⟩, thereAndBack hE hw hz, thereAndBack hE' hz hw⟩

/-- cat.transpose.unique, the sentence "exactly one isomorphism". -/
theorem uniqueIso {E' : C} {ev' : c.prod E' B ⟶ K} (hE : IsExp c ev) (hE' : IsExp c ev') :
    ∃! i : E ≅ E', cross c i.hom B ≫ ev' = ev := by
  obtain ⟨w, z, ⟨hw, only⟩, _, one, two⟩ := uniqueDirect hE hE'
  exact ⟨⟨w, z, one, two⟩, hw, fun j hj => Iso.ext (only j.hom hj)⟩

/-! ### The category of parameterised arrows -/

/-- cat.transpose.parameterised. An object `A` with an arrow `A × B → K`. -/
structure Param (c : Choice C) (B K : C) where
  obj : C
  arr : c.prod obj B ⟶ K

/-- cat.transpose.parameterised. The two objects belong to the type of the arrow. -/
def Param.Hom (X Y : Param c B K) : Type v := {h : X.obj ⟶ Y.obj // cross c h B ≫ Y.arr = X.arr}

/-- cat.transpose.terminal.proof, steps 1 and 2. -/
noncomputable instance : Category.{v} (Param c B K) where
  Hom X Y := Param.Hom X Y
  -- Step 1, identities.
  id X := ⟨𝟙 X.obj, by rw [cross_id, Category.id_comp]⟩
  -- Step 1, composites.
  comp {X Y Z} h k := ⟨h.1 ≫ k.1, by
    calc
      cross c (h.1 ≫ k.1) B ≫ Z.arr = cross c h.1 B ≫ cross c k.1 B ≫ Z.arr := by
        rw [cross_comp, Category.assoc]
      _ = cross c h.1 B ≫ Y.arr := by rw [k.2]
      _ = X.arr := h.2⟩
  -- Step 2. The laws hold in C.
  id_comp h := Subtype.ext (Category.id_comp h.1)
  comp_id h := Subtype.ext (Category.comp_id h.1)
  assoc h k l := Subtype.ext (Category.assoc h.1 k.1 l.1)

/-- cat.transpose.terminal.proof, step 3. The two conditions are one sentence. -/
theorem terminal_iff_exp (ev : c.prod E B ⟶ K) : IsExp c ev ↔ Terminal (⟨E, ev⟩ : Param c B K) := by
  constructor
  · rintro hE ⟨A, f⟩
    obtain ⟨h, hh, only⟩ := hE A f
    exact ⟨⟨h, hh⟩, fun k => Subtype.ext (only k.1 k.2)⟩
  · intro t A f
    obtain ⟨h, only⟩ := t ⟨A, f⟩
    exact ⟨h.1, h.2, fun k hk => congrArg Subtype.val (only ⟨k, hk⟩)⟩

/-- cat.transpose.terminal.proof, step 4. The inverse in `C` satisfies the condition. -/
theorem iso_iff {X Y : Param c B K} (h : X ⟶ Y) :
    (∀ k : Y ⟶ X, Inverse h k → Inverse h.1 k.1) ∧
    (∀ k : Y.obj ⟶ X.obj, Inverse h.1 k → ∃ hk : cross c k B ≫ X.arr = Y.arr,
      Inverse h (⟨k, hk⟩ : Y ⟶ X)) ∧ (IsIso h ↔ IsIso h.1) := by
  have one (k : Y ⟶ X) (i : Inverse h k) : Inverse h.1 k.1 :=
    ⟨congrArg Subtype.val i.1, congrArg Subtype.val i.2⟩
  have two (k : Y.obj ⟶ X.obj) (i : Inverse h.1 k) : ∃ hk : cross c k B ≫ X.arr = Y.arr,
      Inverse h (⟨k, hk⟩ : Y ⟶ X) := by
    have hk : cross c k B ≫ X.arr = Y.arr := by
      calc
        cross c k B ≫ X.arr = cross c k B ≫ cross c h.1 B ≫ Y.arr := by rw [h.2]
        _ = cross c (k ≫ h.1) B ≫ Y.arr := by rw [cross_comp, Category.assoc]
        _ = Y.arr := by rw [i.2, cross_id, Category.id_comp]
    exact ⟨hk, Subtype.ext i.1, Subtype.ext i.2⟩
  refine ⟨one, two, ?_⟩
  rw [isIso_iff, isIso_iff]
  exact ⟨fun ⟨k, i⟩ => ⟨k.1, one k i⟩, fun ⟨k, i⟩ => ⟨_, (two k i).choose_spec⟩⟩

/-- cat.transpose.terminal.proof, all steps. The composites and the identities are those of `C`, and
the laws are the fields of the category. -/
theorem terminalTheorem (c : Choice C) (B K : C) :
    ((∀ X : Param c B K, (𝟙 X : X ⟶ X).1 = 𝟙 X.obj) ∧
      (∀ {X Y Z : Param c B K} (h : X ⟶ Y) (k : Y ⟶ Z), (h ≫ k).1 = h.1 ≫ k.1) ∧
      ∀ {X Y : Param c B K} (h : X ⟶ Y), 𝟙 X ≫ h = h ∧ h ≫ 𝟙 Y = h) ∧
    (∀ (E : C) (ev : c.prod E B ⟶ K), IsExp c ev ↔ Terminal (⟨E, ev⟩ : Param c B K)) ∧
    ∀ {X Y : Param c B K} (h : X ⟶ Y), IsIso h ↔ IsIso h.1 :=
  ⟨⟨fun _ => rfl, fun _ _ => rfl, fun h => ⟨Category.id_comp h, Category.comp_id h⟩⟩,
    fun _ => terminal_iff_exp, fun h => (iso_iff h).2.2⟩

/-- cat.transpose.unique.proof-terminal. -/
theorem uniqueTerminal {E' : C} {ev' : c.prod E' B ⟶ K} (hE : IsExp c ev) (hE' : IsExp c ev') :
    ∃ (w : E ⟶ E') (z : E' ⟶ E),
      (cross c w B ≫ ev' = ev ∧ ∀ w', cross c w' B ≫ ev' = ev → w' = w) ∧
      (cross c z B ≫ ev = ev' ∧ ∀ z', cross c z' B ≫ ev = ev' → z' = z) ∧ Inverse w z := by
  -- Step 1.
  have t := (terminal_iff_exp ev).mp hE
  have t' := (terminal_iff_exp ev').mp hE'
  -- Step 2. One arrow in each direction.
  obtain ⟨w, onlyW⟩ := t' ⟨E, ev⟩
  obtain ⟨z, onlyZ⟩ := t ⟨E', ev'⟩
  -- Step 3. Initial objects of the opposite category are isomorphic, and the arrow is forced.
  have start {X : Param c B K} (h : Terminal X) : SetQuotients.Initial (Opposite.op X) := fun Y =>
    ⟨_, trivial, fun g _ => ((FormalDuality.endNotions X).2.mp h Y).choose_spec g⟩
  obtain ⟨i, _, _⟩ := SetQuotients.initialIso (start t') (start t)
  have inv : Inverse w z := by
    have a : i.hom.unop = w := onlyW _
    have b : i.inv.unop = z := onlyZ _
    rw [← a, ← b]
    exact ⟨Quiver.Hom.op_inj i.inv_hom_id, Quiver.Hom.op_inj i.hom_inv_id⟩
  -- Step 4. Back to C.
  exact ⟨w.1, z.1, ⟨w.2, fun w' h => congrArg Subtype.val (onlyW ⟨w', h⟩)⟩,
    ⟨z.2, fun z' h => congrArg Subtype.val (onlyZ ⟨z', h⟩)⟩, (iso_iff w).1 z inv⟩

/-! ### A terminal base or exponent -/

/-- cat.transpose.trivial.proof, step 1. -/
theorem baseTerminal {T : C} (hT : Terminal T) (e : c.prod T B ⟶ T) : IsExp c e := by
  intro A f
  obtain ⟨h, only⟩ := hT A
  exact ⟨h, sameInto hT _ _, fun k _ => only k⟩

/-- cat.transpose.trivial.proof, steps 2 and 3. -/
theorem exponentTerminal {T : C} (hT : Terminal T) (K : C) : IsExp c (c.fst K T) ∧
    ∀ {A : C} (hE : IsExp c (c.fst K T)) (j : A ⟶ c.prod A T), Inverse (c.fst A T) j →
      ∀ f : c.prod A T ⟶ K, sharp hE f = j ≫ f := by
  -- Step 2. The first component of h × 1.
  have reads {A : C} (h : A ⟶ K) : cross c h T ≫ c.fst K T = c.fst A T ≫ h := cross_fst c h T
  -- Step 3. Cancel the projection.
  have solve {A : C} {j : A ⟶ c.prod A T} (hj : Inverse (c.fst A T) j) (f : c.prod A T ⟶ K)
      (h : A ⟶ K) : c.fst A T ≫ h = f ↔ h = j ≫ f := by
    constructor
    · rintro rfl
      rw [← Category.assoc, hj.2, Category.id_comp]
    · rintro rfl
      rw [← Category.assoc, hj.1, Category.id_comp]
  constructor
  · intro A f
    obtain ⟨e, _⟩ := hT A
    have hj := TerminalFactors.dropSecond hT e (c.binary A T)
    exact ⟨_, (reads _).trans ((solve hj f _).mpr rfl), fun k hk => (solve hj f k).mp ((reads k).symm.trans hk)⟩
  · intro A hE j hj f
    exact (solve hj f _).mp ((reads _).symm.trans (flat_sharp hE f))

/-- cat.transpose.trivial.proof, with "a copy of" for every exponential of the two kinds. -/
theorem trivialExponentials (c : Choice C) {T : C} (hT : Terminal T) :
    (∀ B : C, (∃ e : c.prod T B ⟶ T, IsExp c e) ∧
      ∀ {E : C} {ev : c.prod E B ⟶ T}, IsExp c ev → Nonempty (E ≅ T)) ∧
    (∀ K : C, IsExp c (c.fst K T) ∧
      (∀ {E : C} {ev : c.prod E T ⟶ K}, IsExp c ev → Nonempty (E ≅ K)) ∧
      ∀ {A : C} (hE : IsExp c (c.fst K T)) (j : A ⟶ c.prod A T), Inverse (c.fst A T) j →
        ∀ f : c.prod A T ⟶ K, sharp hE f = j ≫ f) := by
  refine ⟨fun B => ?_, fun K => ⟨(exponentTerminal hT K).1, fun h => ?_, (exponentTerminal hT K).2⟩⟩
  · obtain ⟨e, _⟩ := hT (c.prod T B)
    exact ⟨⟨e, baseTerminal hT e⟩, fun h => ⟨(uniqueIso h (baseTerminal hT e)).choose⟩⟩
  · exact ⟨(uniqueIso h (exponentTerminal hT K).1).choose⟩

/-! ### Exchange -/

/-- cat.transpose.exchange.proof. `s` and `s'` are the two swaps. -/
theorem exchange {A B K E E' : C} {ev : c.prod E B ⟶ K} {ev' : c.prod E' A ⟶ K} (hE : IsExp c ev)
    (hE' : IsExp c ev') {s : c.prod B A ⟶ c.prod A B} {s' : c.prod A B ⟶ c.prod B A}
    (h₁ : s ≫ c.fst A B = c.snd B A) (h₂ : s ≫ c.snd A B = c.fst B A)
    (h₁' : s' ≫ c.fst B A = c.snd A B) (h₂' : s' ≫ c.snd B A = c.fst A B) :
    Inverse s s' ∧
    (∀ g : A ⟶ E, sharp hE (s' ≫ flat ev' (sharp hE' (s ≫ flat ev g))) = g) ∧
    ∀ h : B ⟶ E', sharp hE' (s ≫ flat ev (sharp hE (s' ≫ flat ev' h))) = h := by
  -- cat.products.crossed. The swap has an inverse.
  have inv : Inverse s s' := by
    constructor
    · apply sameReadings (c.binary B A)
      · rw [Category.assoc, h₁', h₂, Category.id_comp]
      · rw [Category.assoc, h₂', h₁, Category.id_comp]
    · apply sameReadings (c.binary A B)
      · rw [Category.assoc, h₁, h₂', Category.id_comp]
      · rw [Category.assoc, h₂, h₁', Category.id_comp]
  -- Step 2. Each stage undoes the corresponding one.
  refine ⟨inv, fun g => ?_, fun h => ?_⟩
  · rw [flat_sharp hE', ← Category.assoc, inv.2, Category.id_comp, sharp_flat hE]
  · rw [flat_sharp hE, ← Category.assoc, inv.1, Category.id_comp, sharp_flat hE']

/-! ### Points and names -/

/-- cat.transpose.points.proof. `j` is the inverse of the projection `T × B → B`. -/
theorem points {T : C} (hT : Terminal T) (hE : IsExp c ev) :
    IsIso (c.snd T B) ∧ ∀ j : B ⟶ c.prod T B, Inverse (c.snd T B) j →
      (∀ f : B ⟶ K, j ≫ flat ev (sharp hE (c.snd T B ≫ f)) = f) ∧
      (∀ p : T ⟶ E, sharp hE (c.snd T B ≫ j ≫ flat ev p) = p) ∧
      ∀ p : T ⟶ E, j ≫ flat ev p = j ≫ cross c p B ≫ ev := by
  refine ⟨?_, fun j hj => ⟨fun f => ?_, fun p => ?_, fun p => rfl⟩⟩
  · obtain ⟨e, _⟩ := hT B
    exact (isIso_iff _).mpr ⟨_, TerminalFactors.dropFirst hT e (c.binary T B)⟩
  · -- Step 2, then step 1.
    rw [flat_sharp hE, ← Category.assoc, hj.2, Category.id_comp]
  · rw [← Category.assoc, hj.1, Category.id_comp, sharp_flat hE]

/-- cat.transpose.name. The name of `f` is the transpose of `f ∘ π`. -/
noncomputable def name (T : C) (hE : IsExp c ev) (f : B ⟶ K) : T ⟶ E := sharp hE (c.snd T B ≫ f)

/-- cat.transpose.name. A name determines its arrow, and every point is the name of one arrow. -/
theorem names {T : C} (hT : Terminal T) (hE : IsExp c ev) :
    (∀ (j : B ⟶ c.prod T B), Inverse (c.snd T B) j → ∀ f : B ⟶ K,
      f = j ≫ flat ev (name T hE f) ∧ f = j ≫ cross c (name T hE f) B ≫ ev) ∧
    ∀ p : T ⟶ E, ∃! f : B ⟶ K, name T hE f = p := by
  obtain ⟨iso, h⟩ := points hT hE
  refine ⟨fun j hj f => ⟨((h j hj).1 f).symm, ((h j hj).1 f).symm⟩, fun p => ?_⟩
  obtain ⟨j, hj⟩ := (isIso_iff _).mp iso
  refine ⟨_, (h j hj).2.1 p, fun f hf => ?_⟩
  rw [← hf]
  exact ((h j hj).1 f).symm

end General

/-! ### Sets -/

section Sets

/-- Ordered pairs, as chosen products in sets. -/
abbrev setChoice : Choice (Type u) where
  prod X Y := X × Y
  fst _ _ := ↾Prod.fst
  snd _ _ := ↾Prod.snd
  binary X Y := setBinary X Y

/-- The evaluation `(h, b) ↦ h(b)`. -/
def setEv (B K : Type u) : setChoice.prod (B → K) B ⟶ K := ↾(Arche.Evaluation.ev : (B → K) × B → K)

theorem setCross {A A' : Type u} (h : A ⟶ A') {B K : Type u} (ev : (A' × B : Type u) ⟶ K) (a : A) (b : B) :
    (cross setChoice h B ≫ ev) (a, b) = ev (h a, b) := by
  exact congrArg (fun x => ev x) (setTimes h (𝟙 B) a b)

/-- The equation `ev ∘ (h × 1) = f`, read on pairs. -/
theorem set_iff {A E B K : Type u} (ev : (E × B : Type u) ⟶ K) (h : A ⟶ E) (f : (A × B : Type u) ⟶ K) :
    cross setChoice h B ≫ ev = f ↔ ∀ a b, ev (h a, b) = f (a, b) := by
  constructor
  · rintro rfl a b
    exact (setCross h ev a b).symm
  · exact fun H => ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ => (setCross h ev a b).trans (H a b)

/-- cat.exponentials.set, read in the category of sets. -/
theorem setExp (B K : Type u) : IsExp setChoice (setEv B K) := by
  intro A f
  obtain ⟨g, hg, only⟩ := Arche.Evaluation.setReader (f : A × B → K)
  refine ⟨↾g, (set_iff _ _ _).mpr hg, fun k hk => ?_⟩
  have same : (k : A → B → K) = g := only k ((set_iff _ _ _).mp hk)
  exact ConcreteCategory.hom_ext _ _ (congrFun same)

theorem setSharp {A B K : Type u} (f : (A × B : Type u) ⟶ K) (a : A) (b : B) :
    (sharp (setExp B K) f a : B → K) b = f (a, b) :=
  (set_iff _ _ _).mp (flat_sharp (setExp B K) f) a b

theorem setFlat {A B K : Type u} (g : A ⟶ (B → K)) (a : A) (b : B) :
    flat (setEv B K) g (a, b) = (g a : B → K) b := setCross g _ a b

/-- cat.transpose.all, the example of sets and the remark on the choice of products. -/
theorem definition :
    HasExponentials (Type u) ∧
    (∀ {A B K : Type u} (f : (A × B : Type u) ⟶ K) (a : A) (b : B),
      (sharp (setExp B K) f a : B → K) b = f (a, b)) ∧
    ∀ {C : Type u} [Category.{v} C] (c c' : Choice C) {B K E : C} (ev : c.prod E B ⟶ K), IsExp c ev →
      ∀ θ : ∀ A : C, c.prod A B ≅ c'.prod A B, (∀ A, (θ A).hom ≫ c'.fst A B = c.fst A B) →
        (∀ A, (θ A).hom ≫ c'.snd A B = c.snd A B) →
        (∀ {A A' : C} (h : A ⟶ A'), (θ A).hom ≫ cross c' h B = cross c h B ≫ (θ A').hom) ∧
        IsExp c' ((θ E).inv ≫ ev) :=
  ⟨(hasExponentials_iff setChoice).mpr fun B K => ⟨_, _, setExp B K⟩, setSharp,
    fun _ _ _ _ _ ev hE θ h₁ h₂ => otherProducts ev hE θ h₁ h₂⟩

/-- cat.transpose.unique, the last remark. The exchange of the two functions from a set with one member
to {0, 1} is an isomorphism that does not respect evaluation. Here `false` is 0. -/
theorem notCompatible : ∃ i : (Unit → Bool) ≅ (Unit → Bool),
    (i.hom (fun _ => false) : Unit → Bool) () = true ∧
    cross setChoice i.hom Unit ≫ setEv Unit Bool ≠ setEv Unit Bool := by
  let w : (Unit → Bool) ⟶ (Unit → Bool) := ↾(fun h x => !(h x))
  have twice : w ≫ w = 𝟙 _ := ConcreteCategory.hom_ext _ _ fun h =>
    show (fun x => !(!(h x))) = h from funext fun x => Bool.not_not (h x)
  refine ⟨⟨w, w, twice, twice⟩, rfl, fun same => ?_⟩
  exact Bool.noConfusion ((set_iff _ _ _).mp same (fun _ => false) ())

/-- cat.transpose.exchange, in sets. -/
theorem setExchange {A B K : Type u} (g : A ⟶ (B → K)) (a : A) (b : B) :
    let s : (B × A : Type u) ⟶ (A × B : Type u) := ↾Prod.swap
    (sharp (setExp A K) (c := setChoice) (s ≫ flat (setEv B K) g) b : A → K) a = (g a : B → K) b := by
  intro s
  exact (setSharp _ b a).trans (setFlat g a b)

/-- cat.transpose.parameterised, in sets: the condition on an arrow, and the example. The labels p, q, r
are 0, 1, 2. -/
theorem parameterised :
    (∀ {B K : Type u} (X Y : Param setChoice B K) (h : X.obj ⟶ Y.obj),
      cross setChoice h B ≫ Y.arr = X.arr ↔ ∀ (a : X.obj) (b : B), Y.arr (h a, b) = X.arr (a, b)) ∧
    (let Y : Param (C := Type) setChoice Bool Bool :=
        ⟨Fin 3, ↾(fun x : Fin 3 × Bool => if x.1 = 2 then false else x.2)⟩
      let X : Param (C := Type) setChoice Bool Bool := ⟨Unit, ↾(fun x : Unit × Bool => x.2)⟩
      (∃ h k : X ⟶ Y, h.1 () = (0 : Fin 3) ∧ k.1 () = (1 : Fin 3)) ∧
      (∀ h : X ⟶ Y, h.1 () = (0 : Fin 3) ∨ h.1 () = (1 : Fin 3)) ∧ IsEmpty (Y ⟶ X)) := by
  refine ⟨fun X Y h => set_iff _ _ _, ?_⟩
  intro Y X
  refine ⟨⟨⟨↾(fun _ => (0 : Fin 3)), (set_iff _ _ _).mpr ?_⟩, ⟨↾(fun _ => (1 : Fin 3)),
    (set_iff _ _ _).mpr ?_⟩, rfl, rfl⟩, fun h => ?_, ⟨fun h => ?_⟩⟩
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · have value := (set_iff _ _ _).mp h.2 () true
    change (if (h.1 () : Fin 3) = 2 then false else true) = true at value
    generalize (h.1 () : Fin 3) = x at value ⊢
    revert x
    decide
  · -- The label r has nowhere to go.
    have value := (set_iff _ _ _).mp h.2 (2 : Fin 3) true
    exact absurd value (by change ¬ (true = false); decide)

/-- cat.transpose.terminal, in sets. In an exponential every function has exactly one label. -/
theorem oneLabel {B K E : Type u} (ev : (E × B : Type u) ⟶ K) (hE : IsExp setChoice ev) (s : B → K) :
    ∃! e : E, ∀ b, ev (e, b) = s b := by
  obtain ⟨h, hh, only⟩ := hE PUnit.{u+1} (↾(fun x : PUnit.{u+1} × B => s x.2))
  refine ⟨h .unit, fun b => (set_iff _ _ _).mp hh .unit b, fun e he => ?_⟩
  exact types_congr_hom (only (↾(fun _ => e)) ((set_iff _ _ _).mpr fun _ => he)) .unit

/-- cat.transpose.name, in sets. The name of `f` picks `f`. -/
theorem setName {B K : Type u} (f : B ⟶ K) :
    (name PUnit.{u+1} (setExp B K) f .unit : B → K) = f :=
  funext fun b => setSharp _ _ b

/-- cat.transpose.trivial, in sets. -/
theorem setTrivial (B K : Type u) {T : Type u} {t : T} (one : ∀ t', t' = t) :
    (∃ f : B → T, ∀ g : B → T, g = f) ∧ ∀ f : T → K, f = fun _ => f t :=
  ⟨⟨fun _ => t, fun g => funext fun _ => one _⟩, fun f => funext fun t' => by rw [one t']⟩

end Sets

end Arche.Lessons.Category.Transposes
