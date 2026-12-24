import Arche.Lessons.Toposes.Shared
import Arche.Lessons.Adjunctions.Limits
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
A slice of a topos is a topos. The slice is Mathlib's category `Over X`. Finite limits, power objects,
exponentials and classifiers are those of Archē's own files. Mathlib's theorems on slices, on locally
Cartesian closed categories and on classifiers are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Toposes.Slice

open CategoryTheory Arche.PairCodes Arche.Lessons.Category Arche.Lessons.Category.Universal
  ProductArrows SubobjectMeets Classifiers Transposes PowerObjects Shared

universe v u j k

variable {C : Type u} [Category.{v} C] {X : C}

/-! ### Step 1. Finite limits -/

theorem terminal (X : C) : Terminal (Over.mk (𝟙 X)) := fun a =>
  ⟨Over.homMk a.hom (Category.comp_id _), fun g => Over.OverMorphism.ext
    ((Category.comp_id _).symm.trans (Over.w g))⟩

/-- A square in `C/X` is a pullback if it is one in `C`. -/
theorem pullback_over {a b z p : Over X} {f : a ⟶ z} {g : b ⟶ z} {m : p ⟶ a} {n : p ⟶ b}
    (h : Pullback f.left g.left m.left n.left) : Pullback f g m n := by
  refine ⟨Over.OverMorphism.ext h.comm, fun t i j e => ?_⟩
  obtain ⟨u, ⟨hi, hj⟩, only⟩ := h.mediate t.left i.left j.left (congrArg Over.Hom.left e)
  refine ⟨Over.homMk u ?_, ⟨Over.OverMorphism.ext hi, Over.OverMorphism.ext hj⟩, fun w hw =>
    Over.OverMorphism.ext (only _ ⟨congrArg Over.Hom.left hw.1, congrArg Over.Hom.left hw.2⟩)⟩
  rw [← Over.w m, ← Category.assoc, hi, Over.w i]

theorem pullbacks (pull : TradingLimits.HasPullbacks C) : TradingLimits.HasPullbacks (Over X) := by
  intro a b z f g
  obtain ⟨P, p, q, h⟩ := pull f.left g.left
  have e : q ≫ b.hom = p ≫ a.hom := by
    rw [← Over.w f, ← Category.assoc, h.comm, Category.assoc, Over.w g]
  exact ⟨Over.mk (p ≫ a.hom), Over.homMk p rfl, Over.homMk q e, pullback_over h⟩

/-- Part (a). Products in `C/X` are pullbacks over `X`. -/
theorem product_iff {a b p : Over X} (m : p ⟶ a) (n : p ⟶ b) :
    Binary m n ↔ Pullback a.hom b.hom m.left n.left := by
  have w : m.left ≫ a.hom = n.left ≫ b.hom := (Over.w m).trans (Over.w n).symm
  constructor
  · refine fun h => ⟨w, fun T i j e => ?_⟩
    obtain ⟨x, ⟨hi, hj⟩, only⟩ := h (Over.mk (i ≫ a.hom)) (Over.homMk i rfl) (Over.homMk j e.symm)
    refine ⟨x.left, ⟨congrArg Over.Hom.left hi, congrArg Over.Hom.left hj⟩, fun y hy => ?_⟩
    have wy : y ≫ p.hom = i ≫ a.hom := by rw [← Over.w m, ← Category.assoc, hy.1]
    exact congrArg Over.Hom.left (only (Over.homMk (U := Over.mk (i ≫ a.hom)) y wy)
      ⟨Over.OverMorphism.ext hy.1, Over.OverMorphism.ext hy.2⟩)
  · intro h t i j
    obtain ⟨x, ⟨hi, hj⟩, only⟩ := h.mediate t.left i.left j.left ((Over.w i).trans (Over.w j).symm)
    refine ⟨Over.homMk x ?_, ⟨Over.OverMorphism.ext hi, Over.OverMorphism.ext hj⟩, fun y hy =>
      Over.OverMorphism.ext (only _ ⟨congrArg Over.Hom.left hy.1, congrArg Over.Hom.left hy.2⟩)⟩
    rw [← Over.w m, ← Category.assoc, hi, Over.w i]

/-! ### Step 2. Power objects -/

/-- Subobjects in `C/X` are subobjects in `C`. -/
theorem mono_iff {a b : Over X} (m : a ⟶ b) : Mono m ↔ Mono m.left := by
  constructor
  · intro h
    refine ⟨fun {T} f g e => ?_⟩
    have w : g ≫ a.hom = f ≫ a.hom := by
      rw [← Over.w m, ← Category.assoc, ← Category.assoc, e]
    exact congrArg Over.Hom.left (h.right_cancellation (Z := Over.mk (f ≫ a.hom))
      (Over.homMk f rfl) (Over.homMk g w) (Over.OverMorphism.ext e))
  · intro h
    exact ⟨fun f g e => Over.OverMorphism.ext
      (h.right_cancellation _ _ (congrArg Over.Hom.left e))⟩

theorem below_left_iff {t n z : Over X} (f : t ⟶ z) (g : n ⟶ z) :
    Below f g ↔ Below f.left g.left := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.left, rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨Over.homMk x ?_, Over.OverMorphism.ext hx⟩
    rw [← Over.w g, ← Category.assoc, hx, Over.w f]

section Power

variable {Y : C} (y : Y ⟶ X) (p : With C Y)

/-- `A ×_X Y` as a subobject of `A × Y`: the pairs `(s, v)` with `a(s) = y(v)`. -/
structure Fibre {A : C} (a : A ⟶ X) where
  obj : C
  inc : obj ⟶ p.prod A
  eq : Equaliser inc (p.fst A ≫ a) (p.snd A ≫ y)

variable {y p}

theorem Fibre.mono {A : C} {a : A ⟶ X} (S : Fibre y p a) : Mono S.inc :=
  ⟨fun _ _ e => Equalisers.monic S.eq _ _ e⟩

/-- The elements of `A ×_X Y`. -/
theorem Fibre.below {A T : C} {a : A ⟶ X} (S : Fibre y p a) (t : T ⟶ p.prod A) :
    Below t S.inc ↔ t ≫ p.fst A ≫ a = t ≫ p.snd A ≫ y := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [Category.assoc, Category.assoc, S.eq.fork]
  · intro e
    obtain ⟨x, hx, _⟩ := S.eq.mediate T t e
    exact ⟨x, hx⟩

/-- The products with `y` in the slice. -/
def slicing (S : ∀ a : Over X, Fibre y p a.hom) : With (Over X) (Over.mk y) where
  prod a := Over.mk ((S a).inc ≫ p.fst a.left ≫ a.hom)
  fst a := Over.homMk ((S a).inc ≫ p.fst a.left) (Category.assoc _ _ _)
  snd a := Over.homMk ((S a).inc ≫ p.snd a.left) ((Category.assoc _ _ _).trans (S a).eq.fork.symm)
  binary a := by
    refine (product_iff _ _).mpr ⟨?_, fun T i j e => ?_⟩
    · exact (Category.assoc _ _ _).trans ((S a).eq.fork.trans (Category.assoc _ _ _).symm)
    · obtain ⟨u, ⟨hi, hj⟩, only⟩ := p.binary a.left T i j
      obtain ⟨x, hx, onlyx⟩ := (S a).eq.mediate T u (by
        rw [← Category.assoc, ← Category.assoc, hi, hj]; exact e)
      refine ⟨x, ⟨?_, ?_⟩, fun x' hx' => onlyx x' (only _ ⟨?_, ?_⟩)⟩
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p.fst a.left) hx).trans hi)
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p.snd a.left) hx).trans hj)
      · exact (Category.assoc _ _ _).trans hx'.1
      · exact (Category.assoc _ _ _).trans hx'.2

/-- The arrow `f × 1` of the slice, as an arrow of `C`. -/
noncomputable def restr (S : ∀ a : Over X, Fibre y p a.hom) {a b : Over X} (f : a ⟶ b) :
    (S a).obj ⟶ (S b).obj := ((slicing S).along f).left

/-- It is the restriction of the arrow `f × 1` of `C`. -/
theorem slicing_along (S : ∀ a : Over X, Fibre y p a.hom) {a b : Over X} (f : a ⟶ b) :
    restr S f ≫ (S b).inc = (S a).inc ≫ p.along f.left := by
  have one : restr S f ≫ (S b).inc ≫ p.fst b.left = ((S a).inc ≫ p.fst a.left) ≫ f.left :=
    congrArg Over.Hom.left (along_fst (slicing S) f)
  have two : restr S f ≫ (S b).inc ≫ p.snd b.left = (S a).inc ≫ p.snd a.left :=
    congrArg Over.Hom.left (along_snd (slicing S) f)
  refine sameReadings (p.binary b.left) _ _ ?_ ?_
  · rw [Category.assoc, one, Category.assoc, Category.assoc, along_fst]
  · rw [Category.assoc, two, Category.assoc, along_snd]

end Power

/-- Step 2. Every object `y` of the slice has a power object: the equaliser `Q` of `m` and `m'`. -/
theorem powerObject (one : ∃ T : C, Terminal T) (pull : TradingLimits.HasPullbacks C)
    (hP : HasPowerObjects C) (y : Over X) :
    ∃ (p' : With (Over X) y) (P' N' : Over X) (ε' : N' ⟶ p'.prod P'), PowerObject p' ε' := by
  obtain ⟨binary, equalisers⟩ := FiniteLimits.twoFromThree one pull
  obtain ⟨p, P, N, ε, h⟩ := hP y.left
  have fibre {A : C} (a : A ⟶ X) : Nonempty (Fibre y.hom p a) := by
    obtain ⟨S, i, hi⟩ := equalisers _ _ (p.fst A ≫ a) (p.snd A ≫ y.hom)
    exact ⟨⟨S, i, hi⟩⟩
  let S (a : Over X) : Fibre y.hom p a.hom := (fibre a.hom).some
  -- `W = PY × X`, with `m` the projection.
  obtain ⟨W, m, x, hW⟩ := binary P X
  let SW := (fibre x).some
  -- `m'` belongs to the relation `{(U, x, v) : v ∈ U, y(v) = x}`.
  have second : ∃ m' : W ⟶ P, ∀ {T : C} (t : T ⟶ p.prod W),
      In p ε t m' ↔ In p ε t m ∧ t ≫ p.fst W ≫ x = t ≫ p.snd W ≫ y.hom := by
    obtain ⟨R, r, g, pb⟩ := pull (p.along m) ε
    have hr := PullbackLaws.monic pb h.mono
    obtain ⟨D, d, d', pbD⟩ := pull r SW.inc
    have hd : Mono d := PullbackLaws.monic pbD SW.mono
    have hD : Mono (d ≫ r) := diagonal_mono hd hr
    obtain ⟨m', b, _⟩ := h.only (d ≫ r) hD
    refine ⟨m', fun t => ?_⟩
    rw [← (belongs_iff h.mono hD m').mp b t, ← (belongs_iff h.mono hr m).mp ⟨g, pb⟩ t, ← SW.below t]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨⟨k ≫ d, Category.assoc _ _ _⟩, ⟨k ≫ d', by rw [Category.assoc, pbD.comm]⟩⟩
    · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
      obtain ⟨n, hn, _⟩ := pbD.mediate _ k l (hk.trans hl.symm)
      exact ⟨n, by rw [← Category.assoc, hn.1, hk]⟩
  obtain ⟨m', hm'⟩ := second
  obtain ⟨Q, i, hi⟩ := equalisers _ _ m m'
  -- An arrow into `Q` over `X` is a relation inside `A ×_X Y`.
  have inside {A : C} (w : A ⟶ W) : w ≫ m = w ≫ m' ↔
      ∀ {T : C} (t : T ⟶ p.prod A), In p ε t (w ≫ m) →
        t ≫ p.fst A ≫ w ≫ x = t ≫ p.snd A ≫ y.hom := by
    have second (T : C) (t : T ⟶ p.prod A) : In p ε t (w ≫ m') ↔
        In p ε t (w ≫ m) ∧ t ≫ p.fst A ≫ w ≫ x = t ≫ p.snd A ≫ y.hom := by
      rw [in_comp, in_comp, hm']
      have e₁ : (t ≫ p.along w) ≫ p.fst W ≫ x = t ≫ p.fst A ≫ w ≫ x := by
        rw [Category.assoc, ← Category.assoc (p.along w), along_fst, Category.assoc]
      have e₂ : (t ≫ p.along w) ≫ p.snd W ≫ y.hom = t ≫ p.snd A ≫ y.hom := by
        rw [Category.assoc, ← Category.assoc (p.along w), along_snd]
      rw [e₁, e₂]
    constructor
    · intro e T t ht
      rw [e] at ht
      exact ((second T t).mp ht).2
    · intro e
      exact ext_in pull h fun {T} t => ⟨fun ht => (second T t).mpr ⟨ht, e t ht⟩, fun ht =>
        ((second T t).mp ht).1⟩
  -- The object `Q → X` and the universal subobject of `Q ×_X Y`.
  let q : Over X := Over.mk (i ≫ x)
  obtain ⟨N', n, g, pbN⟩ := pull ((S q).inc ≫ p.along (i ≫ m)) ε
  have hn : Mono n := PullbackLaws.monic pbN h.mono
  let p' : With (Over X) y := slicing (y := y.hom) S
  let ε' : Over.mk (n ≫ (p'.prod q).hom) ⟶ p'.prod q := Over.homMk n rfl
  have hε' : Mono ε' := (mono_iff ε').mpr hn
  have universal {T : C} (t : T ⟶ (S q).obj) : Below t n ↔ In p ε (t ≫ (S q).inc) (i ≫ m) := by
    refine ((pullback_iff h.mono hn).mp ⟨g, pbN⟩ t).trans ?_
    rw [In, Category.assoc]
  -- Membership in the slice.
  have member {a t : Over X} (s : t ⟶ p'.prod a) (f : a ⟶ q) :
      In p' ε' s f ↔ In p ε (s.left ≫ (S a).inc) (f.left ≫ i ≫ m) := by
    refine (below_left_iff _ _).trans ?_
    have e : ((show t.left ⟶ (S a).obj from s.left) ≫ restr S f) ≫ (S q).inc =
        ((show t.left ⟶ (S a).obj from s.left) ≫ (S a).inc) ≫ p.along f.left := by
      rw [Category.assoc, slicing_along S f, Category.assoc]
    refine (universal ((show t.left ⟶ (S a).obj from s.left) ≫ restr S f)).trans ?_
    rw [e, ← in_comp]
    exact Iff.rfl
  have overX {a : Over X} (f : a ⟶ q) : f.left ≫ i ≫ x = a.hom := Over.w f
  refine ⟨p', q, _, ε', hε', fun {r a} s hs => ?_⟩
  have hs' : Mono s.left := (mono_iff s).mp hs
  have hR : Mono (s.left ≫ (S a).inc) := diagonal_mono hs' (S a).mono
  -- The relation `R` between `A` and `Y`, and its arrow `u`.
  obtain ⟨u, bu, onlyu⟩ := h.only (s.left ≫ (S a).inc) hR
  have hu : ∀ {T : C} (t : T ⟶ p.prod a.left), Below t (s.left ≫ (S a).inc) ↔ In p ε t u :=
    (belongs_iff h.mono hR u).mp bu
  obtain ⟨w, ⟨wm, wx⟩, onlyw⟩ := hW a.left u a.hom
  have eqw : w ≫ m = w ≫ m' := by
    refine (inside w).mpr fun t ht => ?_
    rw [wm] at ht
    rw [wx]
    obtain ⟨k, hk⟩ := (hu t).mpr ht
    exact ((S a).below t).mp ⟨k ≫ s.left, (Category.assoc _ _ _).trans hk⟩
  obtain ⟨f, hf, _⟩ := hi.mediate _ w eqw
  have value (f' : a ⟶ q) : Belongs p' ε' s f' ↔ f'.left ≫ i ≫ m = u := by
    rw [belongs_iff hε' hs f']
    constructor
    · intro b
      refine onlyu _ ((belongs_iff h.mono hR _).mpr fun {T} t => ?_)
      have into (k : T ⟶ (S a).obj) (hk : k ≫ (S a).inc = t) :
          Below t (s.left ≫ (S a).inc) ↔ In p ε t (f'.left ≫ i ≫ m) := by
        subst hk
        have := (below_left_iff _ _).symm.trans ((b (Over.homMk k rfl : Over.mk (k ≫ (p'.prod a).hom) ⟶
          p'.prod a)).trans (member _ f'))
        refine Iff.trans ⟨?_, ?_⟩ this
        · rintro ⟨l, hl⟩
          exact ⟨l, (S a).mono.right_cancellation _ _ ((Category.assoc _ _ _).trans hl)⟩
        · rintro ⟨l, hl⟩
          exact ⟨l, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (S a).inc) hl)⟩
      constructor
      · intro ht
        obtain ⟨k, hk⟩ := ht
        exact (into (k ≫ s.left) ((Category.assoc _ _ _).trans hk)).mp ⟨k, hk⟩
      · intro ht
        have fork : (f'.left ≫ i) ≫ m = (f'.left ≫ i) ≫ m' := by
          rw [Category.assoc, Category.assoc, hi.fork]
        have ht' : In p ε t ((f'.left ≫ i) ≫ m) := by rwa [Category.assoc]
        have e := (inside (f'.left ≫ i)).mp fork t ht'
        rw [Category.assoc, overX f'] at e
        obtain ⟨k, hk⟩ := ((S a).below t).mpr e
        exact (into k hk).mpr ht
    · intro e T t
      rw [member, e, ← hu]
      refine (below_left_iff _ _).trans ⟨?_, ?_⟩
      · rintro ⟨l, hl⟩
        exact ⟨l, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (S a).inc) hl)⟩
      · rintro ⟨l, hl⟩
        exact ⟨l, (S a).mono.right_cancellation _ _ ((Category.assoc _ _ _).trans hl)⟩
  have wf : f ≫ q.hom = a.hom := by
    change f ≫ i ≫ x = _
    rw [← Category.assoc, hf, wx]
  refine ⟨Over.homMk f wf, (value _).mpr ?_, fun f' b => Over.OverMorphism.ext ?_⟩
  · change f ≫ i ≫ m = u
    rw [← Category.assoc, hf, wm]
  · refine Equalisers.monic hi _ _ ((onlyw _ ⟨?_, ?_⟩).trans hf.symm)
    · rw [Category.assoc]; exact (value f').mp b
    · rw [Category.assoc]; exact overX f'

/-! ### Step 3. The slice is a topos -/

theorem slice_topos (h : Topos C) (X : C) : Topos (Over X) := by
  have limits := complete (C := Over X) ⟨_, terminal X⟩ (pullbacks (hasPullbacks h.limits))
  have powers : HasPowerObjects (Over X) := powerObject (smallShapes h).1 (hasPullbacks h.limits)
    ((giveExponentials.{v, u, 0, 0}.2.1 h.limits).mpr ⟨h.exponentials, h.classifier⟩)
  obtain ⟨e, c⟩ := (giveExponentials.{v, max u v, 0, 0}.2.1 limits).mp powers
  exact ⟨limits, e, c⟩
where smallShapes (h : Topos C) := FiniteLimits.smallShapes h.limits

/-- Step 3. The classifier of the slice is the projection of `X × Ω` with the arrow `(1_X, ⊤_X)`. -/
theorem classifier {One Ω W : C} {tr : One ⟶ Ω} (h : Classifier tr) {x : W ⟶ X} {ω : W ⟶ Ω}
    (hW : Binary x ω) : Classifier (C := Over X) (One := Over.mk (𝟙 X)) (Ω := Over.mk x)
      (Over.homMk (pairing hW (𝟙 X) (everywhere h.one tr X)) (pairing_fst hW _ _)) := by
  refine ⟨terminal X, fun {s y} m hm => ?_⟩
  have hm' := (mono_iff m).mp hm
  -- The pullback of `(1_X, ⊤_X)` along `(y, χ)` is the pullback of `⊤` along `χ`.
  have key (χ : y ⟶ Over.mk x) : Pullback χ (Over.homMk (pairing hW (𝟙 X) (everywhere h.one tr X))
        (pairing_fst hW _ _) : Over.mk (𝟙 X) ⟶ Over.mk x) m (bang (terminal X) s) ↔
      Pullback (χ.left ≫ ω) tr m.left (bang h.one s.left) := by
    have test {T : C} (t : T ⟶ y.left) (z : T ⟶ X) :
        t ≫ χ.left = z ≫ pairing hW (𝟙 X) (everywhere h.one tr X) ↔
          t ≫ y.hom = z ∧ t ≫ χ.left ≫ ω = everywhere h.one tr T := by
      have wχ : χ.left ≫ x = y.hom := Over.w χ
      constructor
      · intro e
        constructor
        · rw [← wχ, ← Category.assoc, e, Category.assoc, pairing_fst, Category.comp_id]
        · rw [← Category.assoc, e, Category.assoc, pairing_snd, everywhere_comp]
      · rintro ⟨rfl, e⟩
        refine sameReadings hW _ _ ?_ ?_
        · rw [Category.assoc, Category.assoc, pairing_fst, wχ, Category.comp_id]
        · rw [Category.assoc, Category.assoc, pairing_snd, e, everywhere_comp]
    constructor
    · intro pb
      refine ⟨((test m.left _).mp (congrArg Over.Hom.left pb.comm)).2, fun T i j e => ?_⟩
      have e' : i ≫ χ.left ≫ ω = everywhere h.one tr T := by
        rw [e, everywhere, ← bang_only h.one j]
      obtain ⟨k, hk, only⟩ := pb.mediate (Over.mk (i ≫ y.hom)) (Over.homMk i rfl)
        (Over.homMk (i ≫ y.hom) (Category.comp_id _)) (Over.OverMorphism.ext ((test i _).mpr ⟨rfl, e'⟩))
      have hk1 : k.left ≫ m.left = i := congrArg Over.Hom.left hk.1
      exact ⟨k.left, ⟨hk1, (bang_only h.one _).trans (bang_only h.one _).symm⟩, fun k' hk' =>
        hm'.right_cancellation _ _ (hk'.1.trans hk1.symm)⟩
    · intro pb
      refine pullback_over ⟨(test m.left _).mpr ⟨?_, pb.comm⟩, fun T i j e => ?_⟩
      · exact (Over.w m).trans ((Over.w (bang (terminal X) s)).symm.trans (Category.comp_id _))
      · obtain ⟨hj, hi⟩ := (test i j).mp e
        obtain ⟨k, hk, only⟩ := pb.mediate T i (bang h.one T) hi
        refine ⟨k, ⟨hk.1, ?_⟩, fun k' hk' => hm'.right_cancellation _ _ (hk'.1.trans hk.1.symm)⟩
        have b : (bang (terminal X) s).left = s.hom :=
          (Category.comp_id _).symm.trans (Over.w (bang (terminal X) s))
        change k ≫ (bang (terminal X) s).left = j
        rw [b, ← hj, ← hk.1, Category.assoc, Over.w m]
  -- The arrows `Y → X × Ω` over `X` are the arrows `Y → Ω`.
  refine ⟨Over.homMk (pairing hW y.hom (h.char m.left hm')) (pairing_fst hW _ _), (key _).mpr ?_,
    fun χ' pb => Over.OverMorphism.ext (recognise hW (Over.w χ') (h.unique _ hm' ((key χ').mp pb)))⟩
  change Pullback (pairing hW y.hom (h.char m.left hm') ≫ ω) _ _ _
  rw [pairing_snd]
  exact h.square _ hm'

/-! ### Steps 4 and 5. The two adjoints -/

section Base

variable {X' : C} (f : X ⟶ X') (c : Choice (Over X'))

/-- The pullback functor `f^*`. The pullback of `z` and `f` is the product of `z` and `f` over `X'`. -/
noncomputable def base : Over X' ⥤ Over X where
  obj z := Over.mk (c.snd z (Over.mk f)).left
  map g := Over.homMk (cross c g (Over.mk f)).left (congrArg Over.Hom.left (cross_snd c g _))
  map_id z := Over.OverMorphism.ext (show (cross c (𝟙 z) (Over.mk f)).left = 𝟙 _ from congrArg Over.Hom.left (cross_id c z (Over.mk f)))
  map_comp g g' := Over.OverMorphism.ext (show (cross c (g ≫ g') (Over.mk f)).left =
    (cross c g (Over.mk f)).left ≫ (cross c g' (Over.mk f)).left from congrArg Over.Hom.left (cross_comp c g g' (Over.mk f)))

/-- The other projection `f^* Z → Z`. -/
def upper (z : Over X') : ((base f c).obj z).left ⟶ z.left := (c.fst z (Over.mk f)).left

theorem base_square (z : Over X') :
    Pullback z.hom f (upper f c z) ((base f c).obj z).hom :=
  (product_iff _ _).mp (c.binary z (Over.mk f))

theorem upper_natural {z z' : Over X'} (g : z ⟶ z') :
    ((base f c).map g).left ≫ upper f c z' = upper f c z ≫ g.left :=
  congrArg Over.Hom.left (cross_fst c g (Over.mk f))

/-- Step 4. An arrow from `fy` to `z` over `X'` is an arrow into the pullback over `X`. The bijection is
composition with the other projection. -/
noncomputable def down (y : Over X) (z : Over X') (h : y ⟶ (base f c).obj z) : (Over.map f).obj y ⟶ z :=
  Over.homMk (h.left ≫ upper f c z) (by
    have e : h.left ≫ ((base f c).obj z).hom = y.hom := Over.w h
    rw [Category.assoc, (base_square f c z).comm, ← Category.assoc, e]
    rfl)

theorem down_bijective (y : Over X) (z : Over X') : Function.Bijective (down f c y z) := by
  refine (Function.bijective_iff_existsUnique _).mpr fun g => ?_
  obtain ⟨u, ⟨hu, hy⟩, only⟩ := (base_square f c z).mediate y.left g.left y.hom (Over.w g).symm.symm
  exact ⟨Over.homMk u hy, Over.OverMorphism.ext hu, fun h e => Over.OverMorphism.ext
    (only h.left ⟨congrArg Over.Hom.left e, Over.w h⟩)⟩

noncomputable def sumAdj : Over.map f ⊣ base f c := Adjunction.mkOfHomEquiv
  { homEquiv := fun y z => (Equiv.ofBijective _ (down_bijective f c y z)).symm
    homEquiv_naturality_left_symm := fun {y y' z} g h => Over.OverMorphism.ext
      (Category.assoc g.left h.left (upper f c z))
    homEquiv_naturality_right := fun {y z z'} g h => by
      rw [Equiv.symm_apply_eq]
      apply Over.OverMorphism.ext
      let k := (Equiv.ofBijective _ (down_bijective f c y z)).symm g
      have e : k.left ≫ upper f c z = g.left :=
        congrArg Over.Hom.left ((Equiv.ofBijective _ (down_bijective f c y z)).apply_symm_apply g)
      change g.left ≫ h.left = (k.left ≫ ((base f c).map h).left) ≫ upper f c z'
      rw [Category.assoc, upper_natural, ← Category.assoc, e] }

end Base

/-- Step 5 over a terminal object. `Pi(y)` is the pullback of `y^F` along the name of the identity. -/
theorem sections {D : Type u} [Category.{v} D] {c : Choice D} {One F Y : D} (one : Terminal One)
    (pull : TradingLimits.HasPullbacks D) (hE : HasExponentials D) (y : Y ⟶ F) :
    ∃ (Q : D) (ev : c.prod Q F ⟶ Y), ev ≫ y = c.snd Q F ∧
      ∀ (Z : D) (g : c.prod Z F ⟶ Y), g ≫ y = c.snd Z F → ∃! h : Z ⟶ Q, cross c h F ≫ ev = g := by
  obtain ⟨E, e, he⟩ := (hasExponentials_iff c).mp hE F Y
  obtain ⟨E', e', he'⟩ := (hasExponentials_iff c).mp hE F F
  let power : E ⟶ E' := sharp he' (e ≫ y)
  let identity : One ⟶ E' := sharp he' (c.snd One F)
  obtain ⟨Q, i, b, pb⟩ := pull power identity
  -- The arrow `Z → E` composed with `y^F` names the projection.
  have names {Z : D} (w : Z ⟶ E) (z : Z ⟶ One) :
      w ≫ power = z ≫ identity ↔ (cross c w F ≫ e) ≫ y = c.snd Z F := by
    have left : cross c (w ≫ power) F ≫ e' = (cross c w F ≫ e) ≫ y := by
      have := flat_sharp he' (e ≫ y)
      rw [flat] at this
      rw [cross_comp, Category.assoc, this, Category.assoc]
    have right : cross c (z ≫ identity) F ≫ e' = c.snd Z F := by
      have := flat_sharp he' (c.snd One F)
      rw [flat] at this
      rw [cross_comp, Category.assoc, this, cross_snd]
    rw [← left, ← right]
    exact ⟨fun h => by rw [h], fun h => (he' Z _).unique h rfl⟩
  refine ⟨Q, cross c i F ≫ e, (names i b).mp pb.comm, fun Z g hg => ?_⟩
  obtain ⟨w, hw, only⟩ := he Z g
  obtain ⟨h, ⟨hi, _⟩, onlyh⟩ := pb.mediate Z w (bang one Z) ((names w _).mpr (by rw [hw, hg]))
  refine ⟨h, ?_, fun h' e' => onlyh h' ⟨only _ ?_, bang_only one _⟩⟩
  · change cross c h F ≫ cross c i F ≫ e = g
    rw [← Category.assoc, ← cross_comp, hi, hw]
  · change cross c (h' ≫ i) F ≫ e = g
    rw [cross_comp, Category.assoc]
    exact e'

/-- Step 5. The slice over `X` is the slice over the object `f` of the topos `C/X'`. -/
theorem products {X' : C} (h : Topos C) (f : X ⟶ X') (c : Choice (Over X')) (y : Over X) :
    ∃ (Q : Over X') (ev : (base f c).obj Q ⟶ y), ∀ (z : Over X') (g : (base f c).obj z ⟶ y),
      ∃! k : z ⟶ Q, (base f c).map k ≫ ev = g := by
  have h' := slice_topos h X'
  let y' : Over.mk (y.hom ≫ f) ⟶ Over.mk f := Over.homMk y.hom rfl
  obtain ⟨Q, ev, hev, univ⟩ := sections (c := c) (terminal X') (hasPullbacks h'.limits) h'.exponentials y'
  -- An arrow over `X` is an arrow over `X'` that commutes with the arrows to `f`.
  have lift (z : Over X') (g : (base f c).obj z ⟶ y) : ∃ g' : c.prod z (Over.mk f) ⟶ Over.mk (y.hom ≫ f),
      g'.left = g.left ∧ g' ≫ y' = c.snd z (Over.mk f) := by
    have w : g.left ≫ y.hom = (c.snd z (Over.mk f)).left := Over.w g
    refine ⟨Over.homMk g.left ?_, rfl, Over.OverMorphism.ext w⟩
    change g.left ≫ y.hom ≫ f = _
    rw [← Category.assoc, w]
    exact Over.w (c.snd z (Over.mk f))
  refine ⟨Q, Over.homMk ev.left (congrArg Over.Hom.left hev), fun z g => ?_⟩
  obtain ⟨g', hg, hy⟩ := lift z g
  obtain ⟨k, hk, only⟩ := univ z g' hy
  refine ⟨k, Over.OverMorphism.ext ((congrArg Over.Hom.left hk).trans hg), fun k' hk' =>
    only k' (Over.OverMorphism.ext ((congrArg Over.Hom.left hk').trans hg.symm))⟩

theorem right_adjoint {X' : C} (h : Topos C) (f : X ⟶ X') (c : Choice (Over X')) :
    ∃ Q : Over X ⥤ Over X', Nonempty (base f c ⊣ Q) := by
  choose Q ev univ using products h f c
  let e (z : Over X') (y : Over X) : ((base f c).obj z ⟶ y) ≃ (z ⟶ Q y) :=
    (Equiv.ofBijective (fun k => (base f c).map k ≫ ev y) ((Function.bijective_iff_existsUnique _).mpr
      (univ y z))).symm
  have natural (z' z : Over X') (y : Over X) (k : z' ⟶ z) (g : (base f c).obj z ⟶ y) :
      e z' y ((base f c).map k ≫ g) = k ≫ e z y g := by
    apply (e z' y).symm.injective
    rw [Equiv.symm_apply_apply]
    have := (e z y).symm_apply_apply g
    change (base f c).map (e z y g) ≫ ev y = g at this
    change _ = (base f c).map (k ≫ e z y g) ≫ ev y
    rw [Functor.map_comp, Category.assoc, this]
  exact ⟨_, ⟨Adjunction.adjunctionOfEquivRight e natural⟩⟩

/-- cat.topos.slice.proof. Part (a), and part (b) for the pullback functor and for every functor that is
right adjoint to the composition with `f`, with the preservation of limits and colimits. -/
theorem slice (h : Topos C) :
    -- (a)
    (∀ X : C, Topos (Over X) ∧ Terminal (Over.mk (𝟙 X)) ∧
      (∀ {a b p : Over X} (m : p ⟶ a) (n : p ⟶ b), Binary m n ↔ Pullback a.hom b.hom m.left n.left) ∧
      ∀ {One Ω W : C} {tr : One ⟶ Ω} (k : Classifier tr) {x : W ⟶ X} {ω : W ⟶ Ω} (hW : Binary x ω),
        Classifier (C := Over X) (One := Over.mk (𝟙 X)) (Ω := Over.mk x)
          (Over.homMk (pairing hW (𝟙 X) (everywhere k.one tr X)) (pairing_fst hW _ _))) ∧
    -- (b)
    ∀ {X X' : C} (f : X ⟶ X'),
      (∃ (B : Over X' ⥤ Over X) (q : ∀ z, (B.obj z).left ⟶ z.left),
        (∀ z, Pullback z.hom f (q z) (B.obj z).hom) ∧
        (∀ {z z' : Over X'} (g : z ⟶ z'), (B.map g).left ≫ q z' = q z ≫ g.left) ∧
        Nonempty (Over.map f ⊣ B)) ∧
      ∀ B : Over X' ⥤ Over X, (Over.map f ⊣ B) → (∃ Q : Over X ⥤ Over X', Nonempty (B ⊣ Q)) ∧
        (∀ {J : Type j} [Category.{k} J] {K : J ⥤ Over X'} {l : Limits.Cone K},
          Limits.IsLimit l → Nonempty (Limits.IsLimit (B.mapCone l))) ∧
        ∀ {J : Type j} [Category.{k} J] {K : J ⥤ Over X'} {l : Limits.Cocone K},
          Limits.IsColimit l → Nonempty (Limits.IsColimit (B.mapCocone l)) := by
  refine ⟨fun X => ⟨slice_topos h X, terminal X, product_iff, fun k => classifier k⟩, fun {X X'} f => ?_⟩
  obtain ⟨c⟩ := hasChoice (slice_topos h X').limits
  refine ⟨⟨base f c, upper f c, base_square f c, upper_natural f c, ⟨sumAdj f c⟩⟩, fun B a => ?_⟩
  obtain ⟨Q, ⟨adj⟩⟩ := right_adjoint h f c
  have adj' : B ⊣ Q := adj.ofNatIsoLeft ((sumAdj f c).rightAdjointUniq a)
  exact ⟨⟨Q, ⟨adj'⟩⟩, (Adjunctions.Limits.by_arrows a).1, (Adjunctions.Limits.by_arrows adj').2⟩

end Arche.Lessons.Toposes.Slice
