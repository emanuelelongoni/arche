import Arche.Lessons.Category.BuildCategories
import Arche.Lessons.Category.EndsExamples
import Arche.Lessons.Category.Equalisers
import Arche.Lessons.Category.PastingAndSlices
import Arche.Lessons.Category.SeparatingTerminal
import Arche.Lessons.Category.Subobjects
import Arche.Lessons.Category.TradingLimits

/-!
Subobject classifiers in an arbitrary category (issue 520). In Lean, `f ≫ g` is the prose `g ∘ f`.
`Classifier tr` is the condition of cat.classifiers.classifier on the arrow `tr`, which is the prose `⊤`.
Pullbacks and equalisers are those of `Universal`, and subobjects are the `Monic X` of `SubobjectMeets`.
Mathlib's classifiers, its `Subobject` and its pasting lemmas are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.Classifiers

open CategoryTheory Arche.Lessons.Category.Universal IsomorphismRules PullbackLaws SubobjectMeets
  TerminalObjects

attribute [local instance] Monic.setoid

universe v u w t

section General

variable {C : Type u} [Category.{v} C] {One One' Ω Ω' S X Z : C}

/-! ### The definition -/

/-- The only arrow `!_T` to a terminal object. -/
noncomputable def bang (one : Terminal One) (T : C) : T ⟶ One := (one T).choose

theorem bang_only (one : Terminal One) {T : C} (f : T ⟶ One) : f = bang one T :=
  (one T).choose_spec f

/-- The arrow `⊤_T`, true everywhere on `T`. -/
noncomputable def everywhere (one : Terminal One) (tr : One ⟶ Ω) (T : C) : T ⟶ Ω := bang one T ≫ tr

/-- cat.classifiers.classifier. A terminal object, and for every monic `s` exactly one `χ` for which
`s` and `!_S` are the legs of a pullback of `χ` and `tr`. -/
structure Classifier (tr : One ⟶ Ω) : Prop where
  one : Terminal One
  only : ∀ {S X : C} (s : S ⟶ X), Mono s → ∃ χ : X ⟶ Ω, Pullback χ tr s (bang one S) ∧
    ∀ χ' : X ⟶ Ω, Pullback χ' tr s (bang one S) → χ' = χ

/-- The category has a subobject classifier. -/
def HasClassifier (C : Type u) [Category.{v} C] : Prop :=
  ∃ (One Ω : C) (tr : One ⟶ Ω), Classifier tr

/-- The characteristic arrow `χ_s`. -/
noncomputable def Classifier.char {tr : One ⟶ Ω} (h : Classifier tr) (s : S ⟶ X) (hs : Mono s) :
    X ⟶ Ω := (h.only s hs).choose

variable {tr : One ⟶ Ω} {tr' : One' ⟶ Ω'}

theorem Classifier.square (h : Classifier tr) (s : S ⟶ X) (hs : Mono s) :
    Pullback (h.char s hs) tr s (bang h.one S) := (h.only s hs).choose_spec.1

theorem Classifier.unique (h : Classifier tr) (s : S ⟶ X) (hs : Mono s) {χ : X ⟶ Ω}
    (p : Pullback χ tr s (bang h.one S)) : χ = h.char s hs := (h.only s hs).choose_spec.2 χ p

/-! ### cat.classifiers.test -/

/-- `!_S ∘ u = !_T`. -/
theorem bang_comp (one : Terminal One) {T : C} (u : T ⟶ S) : u ≫ bang one S = bang one T :=
  bang_only one _

/-- `⊤_X ∘ a = ⊤_T`. -/
theorem everywhere_comp (one : Terminal One) (tr : One ⟶ Ω) {T : C} (a : T ⟶ X) :
    a ≫ everywhere one tr X = everywhere one tr T := by
  rw [everywhere, ← Category.assoc, bang_comp, everywhere]

/-- Condition 2. The arrows on which `χ` is true are those that factor through `s`. -/
def Membership (one : Terminal One) (tr : One ⟶ Ω) (s : S ⟶ X) (χ : X ⟶ Ω) : Prop :=
  ∀ (T : C) (a : T ⟶ X), a ≫ χ = everywhere one tr T ↔ Below a s

variable {s : S ⟶ X} {χ : X ⟶ Ω}

/-- cat.classifiers.test.proof step 1, from 1 to 2. -/
theorem members (one : Terminal One) (p : Pullback χ tr s (bang one S)) : Membership one tr s χ := by
  intro T a
  constructor
  · intro h
    obtain ⟨x, hx, _⟩ := p.mediate T a (bang one T) h
    exact ⟨x, hx.1⟩
  · rintro ⟨x, rfl⟩
    calc
      (x ≫ s) ≫ χ = x ≫ s ≫ χ := Category.assoc _ _ _
      _ = x ≫ bang one S ≫ tr := by rw [p.comm]
      _ = (x ≫ bang one S) ≫ tr := (Category.assoc _ _ _).symm
      _ = everywhere one tr T := by rw [bang_comp, everywhere]

/-- cat.classifiers.test.proof step 2, from 2 to 3. Only here `s` has to be monic. -/
theorem fork (one : Terminal One) (hs : Mono s) (m : Membership one tr s χ) :
    Equaliser s χ (everywhere one tr X) := by
  constructor
  · have through : s ≫ χ = everywhere one tr S := (m S s).mpr ⟨𝟙 S, Category.id_comp s⟩
    rw [through, everywhere_comp]
  · intro T a h
    rw [everywhere_comp] at h
    obtain ⟨x, hx⟩ := (m T a).mp h
    exact ⟨x, hx, fun y hy => hs.right_cancellation y x (hy.trans hx.symm)⟩

/-- cat.classifiers.test.proof step 3, from 3 to 1. -/
theorem square (one : Terminal One) (e : Equaliser s χ (everywhere one tr X)) :
    Pullback χ tr s (bang one S) := by
  refine ⟨by rw [e.fork, everywhere_comp, everywhere], fun T a b h => ?_⟩
  -- The condition on the square is the condition on a fork.
  have condition : a ≫ χ = a ≫ everywhere one tr X := by
    rw [h, bang_only one b, everywhere_comp, everywhere]
  obtain ⟨x, hx, only⟩ := e.mediate T a condition
  exact ⟨x, ⟨hx, (bang_only one _).trans (bang_only one b).symm⟩, fun y hy => only y hy.1⟩

/-- A characteristic arrow, recognised by membership. -/
theorem Classifier.recognise (h : Classifier tr) (hs : Mono s) (m : Membership h.one tr s χ) :
    χ = h.char s hs := h.unique s hs (Classifiers.square h.one (fork h.one hs m))

theorem Classifier.members (h : Classifier tr) (s : S ⟶ X) (hs : Mono s) :
    Membership h.one tr s (h.char s hs) := Classifiers.members h.one (h.square s hs)

/-- cat.classifiers.test.proof, all steps, with the last sentence of the statement (step 4) and the
remark on the hypothesis that `s` is monic. -/
theorem test :
    (∀ {One Ω S X : C} (one : Terminal One) (tr : One ⟶ Ω) (s : S ⟶ X) (χ : X ⟶ Ω), Mono s →
      (Pullback χ tr s (bang one S) ↔ Membership one tr s χ) ∧
      (Membership one tr s χ ↔ Equaliser s χ (everywhere one tr X)) ∧
      (Equaliser s χ (everywhere one tr X) ↔ Pullback χ tr s (bang one S))) ∧
    (∀ {One Ω S X : C} {tr : One ⟶ Ω} (h : Classifier tr) (s : S ⟶ X) (hs : Mono s) (χ : X ⟶ Ω),
      (Pullback χ tr s (bang h.one S) ↔ χ = h.char s hs) ∧
      (Membership h.one tr s χ ↔ χ = h.char s hs) ∧
      (Equaliser s χ (everywhere h.one tr X) ↔ χ = h.char s hs)) ∧
    ∀ {One Ω S X : C} (one : Terminal One) (tr : One ⟶ Ω) (s : S ⟶ X) (χ : X ⟶ Ω),
      (Pullback χ tr s (bang one S) → Equaliser s χ (everywhere one tr X)) ∧
      (Equaliser s χ (everywhere one tr X) → Mono s) := by
  refine ⟨fun one tr s χ hs => ?_, fun h s hs χ => ?_, fun one tr s χ => ⟨fun p => ?_, fun e => ?_⟩⟩
  · exact ⟨⟨members one, fun m => square one (fork one hs m)⟩,
      ⟨fork one hs, fun e => members one (square one e)⟩, ⟨square one, fun p => fork one hs (members one p)⟩⟩
  · have first : Pullback χ _ s (bang h.one _) ↔ χ = h.char s hs :=
      ⟨h.unique s hs, fun e => e ▸ h.square s hs⟩
    exact ⟨first, ⟨h.recognise hs, fun e => members h.one (first.mpr e)⟩,
      ⟨fun e => first.mp (square h.one e), fun e => fork h.one hs (members h.one (first.mpr e))⟩⟩
  · exact fork one (PullbackLaws.monic p ((TerminalObjects.monic one).1 tr)) (members one p)
  · exact ⟨fun a b h => Equalisers.monic e a b h⟩

/-! ### cat.classifiers.matching -/

/-- The characteristic arrow of a subobject. -/
noncomputable def Classifier.of (h : Classifier tr) (s : Monic X) : X ⟶ Ω := h.char s.arrow s.mono

/-- cat.classifiers.matching.proof step 1. -/
theorem inclusion (h : Classifier tr) (r s : Monic X) :
    r.Le s ↔ r.arrow ≫ h.of s = everywhere h.one tr r.source :=
  (h.members s.arrow s.mono r.source r.arrow).symm

/-- cat.classifiers.matching.proof step 2. -/
theorem equivalence (h : Classifier tr) (r s : Monic X) : r ≈ s ↔ h.of r = h.of s := by
  constructor
  · rintro ⟨rs, sr⟩
    have sameArrows (T : C) (a : T ⟶ X) : Below a r.arrow ↔ Below a s.arrow := by
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨f, hf⟩ := rs
        exact ⟨x ≫ f, by rw [Category.assoc, hf, hx]⟩
      · rintro ⟨x, hx⟩
        obtain ⟨f, hf⟩ := sr
        exact ⟨x ≫ f, by rw [Category.assoc, hf, hx]⟩
    have property : Membership h.one tr s.arrow (h.of r) := fun T a =>
      (h.members r.arrow r.mono T a).trans (sameArrows T a)
    exact h.recognise s.mono property
  · intro same
    have one (r s : Monic X) (same : h.of r = h.of s) : r.Le s := by
      rw [inclusion h, ← same]
      exact (inclusion h r r).mp r.refl
    exact ⟨one r s same, one s r same.symm⟩

/-- cat.classifiers.matching.proof step 3. -/
theorem pulling (h : Classifier tr) {X' S' : C} (f : X' ⟶ X) (hs : Mono s) {s' : S' ⟶ X'} {q : S' ⟶ S}
    (p : Pullback f s s' q) : ∃ hs' : Mono s', h.char s' hs' = f ≫ h.char s hs := by
  have hs' : Mono s' := PullbackLaws.monic p hs
  have outer := PastingAndSlices.paste (h.square s hs) p
  rw [bang_comp] at outer
  exact ⟨hs', (h.unique s' hs' outer).symm⟩

/-- cat.classifiers.matching.proof step 4. Only the pullback of `χ` and `tr` is used. -/
theorem every (h : Classifier tr) (χ : X ⟶ Ω)
    (pull : ∃ (S : C) (s : S ⟶ X) (q : S ⟶ One), Pullback χ tr s q) :
    ∃ s : Monic X, h.of s = χ ∧ ∀ s' : Monic X, h.of s' = χ → s' ≈ s := by
  obtain ⟨S, s, q, p⟩ := pull
  have hs : Mono s := PullbackLaws.monic p ((TerminalObjects.monic h.one).1 tr)
  rw [bang_only h.one q] at p
  have char : h.of ⟨S, s, hs⟩ = χ := (h.unique s hs p).symm
  exact ⟨⟨S, s, hs⟩, char, fun s' hs' => (equivalence h _ _).mpr (hs'.trans char.symm)⟩

/-- The characteristic arrow of a class of equivalent subobjects. -/
noncomputable def Classifier.ofClass (h : Classifier tr) (X : C) : SubobjectMeets.Sub X → (X ⟶ Ω) :=
  Quotient.lift h.of fun r s e => (equivalence h r s).mp e

/-- cat.classifiers.matching.proof, clauses 1 to 4, the matching of classes with arrows, and the
paragraph on the arrows that fit into the square of `s`. -/
theorem matching {One Ω : C} {tr : One ⟶ Ω} (h : Classifier tr) :
    (∀ {X : C} (r s : Monic X), r.Le s ↔ r.arrow ≫ h.of s = everywhere h.one tr r.source) ∧
    (∀ {X : C} (r s : Monic X), r ≈ s ↔ h.of r = h.of s) ∧
    (∀ {X X' S S' : C} (f : X' ⟶ X) (s : S ⟶ X) (hs : Mono s) (s' : S' ⟶ X') (q : S' ⟶ S),
      Pullback f s s' q → ∃ hs' : Mono s', h.char s' hs' = f ≫ h.char s hs) ∧
    ((∀ {X : C} (χ : X ⟶ Ω), ∃ (S : C) (s : S ⟶ X) (q : S ⟶ One), Pullback χ tr s q) →
      ∀ {X : C} (χ : X ⟶ Ω), ∃ s : Monic X, h.of s = χ ∧ ∀ s' : Monic X, h.of s' = χ → s' ≈ s) ∧
    (TradingLimits.HasPullbacks C → ∀ X : C, (∀ s : Monic X, h.ofClass X (cls s) = h.of s) ∧
      Function.Bijective (h.ofClass X)) ∧
    ∀ {X : C} (s s' : Monic X),
      (s.arrow ≫ h.of s' = bang h.one s.source ≫ tr ↔ s.Le s') ∧
      (Pullback (h.of s') tr s.arrow (bang h.one s.source) ↔ h.of s' = h.of s) := by
  refine ⟨inclusion h, equivalence h, fun f s hs s' q => pulling h f hs, fun all _ χ => every h χ (all χ),
    fun all X => ⟨fun _ => rfl, ?_, fun χ => ?_⟩, fun s s' => ⟨(inclusion h s s').symm,
      h.unique s.arrow s.mono, fun e => e ▸ h.square s.arrow s.mono⟩⟩
  · intro a b same
    obtain ⟨r, rfl⟩ := Quotient.exists_rep a
    obtain ⟨s, rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound ((equivalence h r s).mpr same)
  · obtain ⟨s, hs, _⟩ := every h χ (all χ tr)
    exact ⟨cls s, hs⟩

/-! ### cat.classifiers.unique -/

/-- Pulling back along an identity, with the two sides of the corner exchanged. -/
theorem alongIdentity (s : S ⟶ X) : Pullback (𝟙 X) s s (𝟙 S) := by
  have h := (onSource (identityInverse X) s).swap
  rwa [Category.comp_id] at h

/-- cat.classifiers.unique.proof step 2, one of the two composites. -/
theorem thereAndBack (h : Classifier tr) (h' : Classifier tr')
    (mono : Mono tr) (mono' : Mono tr') : h'.char tr mono ≫ h.char tr' mono' = 𝟙 Ω := by
  have pasted := PastingAndSlices.paste (h.square tr' mono') (h'.square tr mono)
  rw [bang_comp] at pasted
  have home := alongIdentity tr
  rw [bang_only h.one (𝟙 One)] at home
  exact (h.unique tr mono pasted).trans (h.unique tr mono home).symm

/-- cat.classifiers.unique.proof step 3. -/
theorem carry (h : Classifier tr) (j : Ω ≅ Ω') :
    ∃ k : Classifier (tr ≫ j.hom), ∀ {S X : C} (s : S ⟶ X) (hs : Mono s),
      k.char s hs = h.char s hs ≫ j.hom := by
  have cancel {T X : C} (χ : X ⟶ Ω) (a : T ⟶ X) :
      a ≫ χ ≫ j.hom = everywhere h.one (tr ≫ j.hom) T ↔ a ≫ χ = everywhere h.one tr T := by
    rw [everywhere, ← Category.assoc, ← Category.assoc]
    exact ⟨fun e => (cancel_mono j.hom).mp e, fun e => by rw [e, everywhere]⟩
  have classifies {S X : C} (s : S ⟶ X) (hs : Mono s) (χ : X ⟶ Ω) :
      Pullback (χ ≫ j.hom) (tr ≫ j.hom) s (bang h.one S) ↔ Pullback χ tr s (bang h.one S) := by
    rw [(test.1 h.one (tr ≫ j.hom) s (χ ≫ j.hom) hs).1, (test.1 h.one tr s χ hs).1]
    exact forall₂_congr fun T a => by rw [cancel]
  have only {S X : C} (s : S ⟶ X) (hs : Mono s) (ψ : X ⟶ Ω')
      (p : Pullback ψ (tr ≫ j.hom) s (bang h.one S)) : ψ = h.char s hs ≫ j.hom := by
    have form : ψ = (ψ ≫ j.inv) ≫ j.hom := by rw [Category.assoc, j.inv_hom_id, Category.comp_id]
    rw [form] at p ⊢
    rw [h.unique s hs ((classifies s hs _).mp p)]
  have k : Classifier (tr ≫ j.hom) := ⟨h.one, fun s hs => ⟨h.char s hs ≫ j.hom,
    (classifies s hs _).mpr (h.square s hs), only s hs⟩⟩
  exact ⟨k, fun s hs => only s hs _ (k.square s hs)⟩

/-- cat.classifiers.unique.proof step 4. An isomorphism that respects true is the characteristic arrow
of true. -/
theorem onlyIso (h : Classifier tr) (h' : Classifier tr') (mono : Mono tr) (i : Ω ≅ Ω')
    (hi : tr ≫ i.hom = bang h'.one One ≫ tr') : i.hom = h'.char tr mono := by
  obtain ⟨k, formula⟩ := carry h i
  have home := alongIdentity tr
  rw [bang_only h.one (𝟙 One)] at home
  have itself : k.char tr mono = i.hom := by
    rw [formula, ← h.unique tr mono home, Category.id_comp]
  have m := k.members tr mono
  rw [itself] at m
  refine h'.recognise mono fun T a => ?_
  rw [← m T a]
  have sameTrue : everywhere k.one (tr ≫ i.hom) T = everywhere h'.one tr' T := by
    refine (congrArg (bang k.one T ≫ ·) hi).trans ?_
    rw [← Category.assoc, bang_comp, everywhere]
  rw [sameTrue]

/-- cat.classifiers.unique, the three clauses, as a property of one classifier. -/
def Uniqueness {One Ω : C} {tr : One ⟶ Ω} (h : Classifier tr) : Prop :=
  (∀ {One' Ω' : C} {tr' : One' ⟶ Ω'} (h' : Classifier tr') (mono : Mono tr),
    ∃ j : Ω ≅ Ω', tr ≫ j.hom = bang h'.one One ≫ tr' ∧ j.hom = h'.char tr mono ∧
      ∀ i : Ω ≅ Ω', tr ≫ i.hom = bang h'.one One ≫ tr' → i = j) ∧
  (∀ {Ω' : C} (j : Ω ≅ Ω'), ∃ k : Classifier (tr ≫ j.hom), ∀ {S X : C} (s : S ⟶ X) (hs : Mono s),
    k.char s hs = h.char s hs ≫ j.hom) ∧
  ∀ u : One ⟶ Ω, Classifier u ↔ ∃ j : Ω ≅ Ω, u = tr ≫ j.hom

/-- The third clause follows from the other two, as in step 5 of the first proof and step 4 of the
second. -/
theorem choice
    (compare : ∀ {Ω' : C} {tr' : One ⟶ Ω'} (h' : Classifier tr'),
      ∃ j : Ω ≅ Ω', tr ≫ j.hom = bang h'.one One ≫ tr')
    (copy : ∀ {Ω' : C} (j : Ω ≅ Ω'), Classifier (tr ≫ j.hom)) (u : One ⟶ Ω) :
    Classifier u ↔ ∃ j : Ω ≅ Ω, u = tr ≫ j.hom := by
  constructor
  · intro hu
    obtain ⟨j, hj⟩ := compare hu
    exact ⟨j, by rw [hj, ← bang_only hu.one (𝟙 One), Category.id_comp]⟩
  · rintro ⟨j, rfl⟩
    exact copy j

/-- cat.classifiers.unique.proof. Any proof that `tr` is monic gives the same arrow, and there is one by
cat.terminal.monic. -/
theorem unique (h : Classifier tr) : Mono tr ∧ Uniqueness h := by
  -- Step 1. True is monic.
  have mono : Mono tr := (TerminalObjects.monic h.one).1 tr
  have clause₁ {One' Ω' : C} {tr' : One' ⟶ Ω'} (h' : Classifier tr') (mono : Mono tr) :
      ∃ j : Ω ≅ Ω', tr ≫ j.hom = bang h'.one One ≫ tr' ∧ j.hom = h'.char tr mono ∧
        ∀ i : Ω ≅ Ω', tr ≫ i.hom = bang h'.one One ≫ tr' → i = j := by
    have mono' : Mono tr' := (TerminalObjects.monic h'.one).1 tr'
    -- Step 2. The two arrows are inverse to each other.
    let j : Ω ≅ Ω' := ⟨h'.char tr mono, h.char tr' mono', thereAndBack h h' mono mono',
      thereAndBack h' h mono' mono⟩
    exact ⟨j, (h'.square tr mono).comm, rfl, fun i hi => Iso.ext (onlyIso h h' mono i hi)⟩
  refine ⟨mono, clause₁, carry h, choice (fun h' => ?_) fun j => (carry h j).choose⟩
  obtain ⟨j, hj, _⟩ := clause₁ h' mono
  exact ⟨j, hj⟩

/-! ### cat.classifiers.terminal-source -/

/-- The hypothesis of cat.classifiers.terminal-source on `s` and `χ`. -/
def Classifies {Z Ω S X : C} (tr : Z ⟶ Ω) (s : S ⟶ X) (χ : X ⟶ Ω) : Prop :=
  ∃ g : S ⟶ Z, Pullback χ tr s g

/-- Every monic is a pullback of `tr` along exactly one arrow. -/
def Generic {Z Ω : C} (tr : Z ⟶ Ω) : Prop :=
  ∀ {S X : C} (s : S ⟶ X), Mono s → ∃ χ : X ⟶ Ω, Classifies tr s χ ∧
    ∀ χ' : X ⟶ Ω, Classifies tr s χ' → χ' = χ

/-- With a terminal source the leg `g` is `!_S`. -/
theorem classifies_iff (one : Terminal One) (s : S ⟶ X) (χ : X ⟶ Ω) :
    Classifies tr s χ ↔ Pullback χ tr s (bang one S) :=
  ⟨fun ⟨g, p⟩ => bang_only one g ▸ p, fun p => ⟨_, p⟩⟩

/-- cat.classifiers.terminal-source.proof step 2. -/
theorem overIdentity {true' : Z ⟶ Ω} (mono : Mono true') (g : X ⟶ Z) :
    Pullback (g ≫ true') true' (𝟙 X) g := by
  refine ⟨Category.id_comp _, fun T a b h => ?_⟩
  have same : a ≫ g = b := mono.right_cancellation _ _ ((Category.assoc _ _ _).trans h)
  exact ⟨a, ⟨Category.comp_id a, same⟩, fun y hy => (Category.comp_id y).symm.trans hy.1⟩

/-- cat.classifiers.terminal-source.proof. -/
theorem terminalSource {Z Ω : C} (tr : Z ⟶ Ω) (mono : Mono tr) (gen : Generic tr) :
    Terminal Z ∧ Classifier tr := by
  have identity (X : C) : Mono (𝟙 X) := Retractions.identityMonic X
  -- Step 1. There is an arrow.
  have some (X : C) : Nonempty (X ⟶ Z) := by
    obtain ⟨_, ⟨g, _⟩, _⟩ := gen (𝟙 X) (identity X)
    exact ⟨g⟩
  -- Step 3. There is only one.
  have one {X : C} (f g : X ⟶ Z) : f = g := by
    obtain ⟨_, _, only⟩ := gen (𝟙 X) (identity X)
    have same : f ≫ tr = g ≫ tr :=
      (only _ ⟨f, overIdentity mono f⟩).trans (only _ ⟨g, overIdentity mono g⟩).symm
    exact mono.right_cancellation f g same
  -- Step 4.
  have hZ : Terminal Z := fun X => ⟨(some X).some, fun g => one g _⟩
  refine ⟨hZ, hZ, fun s hs => ?_⟩
  obtain ⟨χ, hχ, only⟩ := gen s hs
  exact ⟨χ, (classifies_iff hZ s χ).mp hχ, fun χ' p => only χ' ((classifies_iff hZ s χ').mpr p)⟩

/-- The converse. A classifier is a generic monic. -/
theorem Classifier.generic (h : Classifier tr) : Generic tr := fun s hs =>
  ⟨h.char s hs, ⟨_, h.square s hs⟩, fun _ p => h.unique s hs ((classifies_iff h.one s _).mp p)⟩

/-! ### cat.classifiers.monic-category and cat.classifiers.terminal-monic -/

section MonicCategory

open SliceCategories EndsExamples

/-- cat.classifiers.terminal-monic.proof step 1. -/
theorem identitySquare (m : S ⟶ X) : Pullback (𝟙 X) m m (𝟙 S) := by
  refine ⟨by rw [Category.comp_id, Category.id_comp], fun T c d h => ?_⟩
  rw [Category.comp_id] at h
  exact ⟨d, ⟨h.symm, Category.comp_id d⟩, fun y hy => (Category.comp_id y).symm.trans hy.2⟩

/-- cat.classifiers.monic-category, as a choice of objects and arrows of the arrow category. Its
conditions are steps 1 and 2 of cat.classifiers.terminal-monic.proof. -/
def monics (C : Type u) [Category.{v} C] : BuildCategories.Subcategory (Ar C) where
  obj f := Mono f.arr
  arr {f g} (t : Sq f g) := (Mono f.arr ∧ Mono g.arr) ∧ Pullback t.k g.arr f.arr t.j
  ends _ h := h.1
  id f hf := ⟨⟨hf, hf⟩, identitySquare f.arr⟩
  comp _ _ p q := ⟨⟨p.1.1, q.1.2⟩, PastingAndSlices.paste q.2 p.2⟩

/-- The objects of `Monic(C)`. -/
abbrev MonicOb (C : Type u) [Category.{v} C] : Type (max u v) := {f : Ar C // (monics C).obj f}

instance : Category.{v} (MonicOb C) := (monics C).category

/-- A monic arrow as an object. -/
def ob (m : S ⟶ X) (hm : Mono m) : MonicOb C := ⟨⟨S, X, m⟩, hm⟩

/-- The arrow `(a, b)` of a pullback square. -/
def arrow {X Y X' Y' : C} {m : X ⟶ Y} {m' : X' ⟶ Y'} (hm : Mono m) (hm' : Mono m') (a : X ⟶ X')
    (b : Y ⟶ Y') (p : Pullback b m' m a) : ob m hm ⟶ ob m' hm' := ⟨(⟨a, b, p.comm⟩ : Sq _ _), ⟨hm, hm'⟩, p⟩

/-- The upper side of an arrow. -/
def up {m n : MonicOb C} (f : m ⟶ n) : m.1.src ⟶ n.1.src := Sq.j f.1

/-- The lower side of an arrow. -/
def low {m n : MonicOb C} (f : m ⟶ n) : m.1.tar ⟶ n.1.tar := Sq.k f.1

theorem arrowSquare {m n : MonicOb C} (f : m ⟶ n) : Pullback (low f) n.1.arr m.1.arr (up f) := f.2.2

/-- cat.classifiers.terminal-monic.proof step 3. -/
theorem lower {m n : MonicOb C} (f g : m ⟶ n) (h : low f = low g) : f = g := by
  have upper : up f = up g := by
    refine n.2.right_cancellation _ _ ?_
    rw [← (arrowSquare f).comm, ← (arrowSquare g).comm, h]
  exact Subtype.ext (Sq.eq upper h)

/-- cat.classifiers.terminal-monic.proof step 4, the first half. -/
theorem terminal_iff_generic {Z Ω : C} (tr : Z ⟶ Ω) (mono : Mono tr) :
    Terminal (ob tr mono) ↔ Generic tr := by
  constructor
  · intro h S X s hs
    obtain ⟨f, only⟩ := h (ob s hs)
    refine ⟨low f, ⟨up f, arrowSquare f⟩, ?_⟩
    rintro χ ⟨g, p⟩
    exact congrArg low (only (arrow hs mono g χ p))
  · rintro h ⟨⟨S, X, s⟩, hs⟩
    obtain ⟨χ, ⟨g, p⟩, only⟩ := h s hs
    exact ⟨arrow hs mono g χ p, fun f => lower _ _ (only (low f) ⟨up f, arrowSquare f⟩)⟩

/-- cat.classifiers.terminal-monic.proof, all three clauses. Clause 1 says that the category has the
squares of the definition as its arrows, and that its identities and composites are the pairs. -/
theorem terminalMonic (C : Type u) [Category.{v} C] :
    ((∀ {X Y X' Y' : C} {m : X ⟶ Y} {m' : X' ⟶ Y'} (hm : Mono m) (hm' : Mono m') (a : X ⟶ X')
        (b : Y ⟶ Y'), (∃ f : ob m hm ⟶ ob m' hm', up f = a ∧ low f = b) ↔ Pullback b m' m a) ∧
      (∀ m : MonicOb C, up (𝟙 m) = 𝟙 _ ∧ low (𝟙 m) = 𝟙 _) ∧
      ∀ {m n k : MonicOb C} (f : m ⟶ n) (g : n ⟶ k),
        up (f ≫ g) = up f ≫ up g ∧ low (f ≫ g) = low f ≫ low g) ∧
    (∀ {m n : MonicOb C} (f g : m ⟶ n), low f = low g → f = g) ∧
    ∀ {Z Ω : C} (tr : Z ⟶ Ω) (mono : Mono tr),
      Terminal (ob tr mono) ↔ Terminal Z ∧ Classifier tr := by
  refine ⟨⟨fun hm hm' a b => ⟨?_, fun p => ⟨arrow hm hm' a b p, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl⟩,
    fun _ _ => ⟨rfl, rfl⟩⟩, lower, fun tr mono => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rintro ⟨f, rfl, rfl⟩
    exact arrowSquare f
  · exact terminalSource tr mono ((terminal_iff_generic tr mono).mp h)
  · exact (terminal_iff_generic tr mono).mpr h.2.generic

/-! ### The second proof of uniqueness -/

/-- cat.classifiers.unique.proof-terminal step 1, first half. -/
theorem isoParts {m n : MonicOb C} {f : m ⟶ n} {g : n ⟶ m} (h : Inverse f g) :
    Inverse (up f) (up g) ∧ Inverse (low f) (low g) :=
  ⟨⟨congrArg up h.1, congrArg up h.2⟩, congrArg low h.1, congrArg low h.2⟩

/-- cat.classifiers.unique.proof-terminal step 1. The square of `1_X` and an isomorphism `b`. -/
theorem stretch {X Y Y' : C} (m : X ⟶ Y) {b : Y ⟶ Y'} (hb : Mono b) : Pullback b (m ≫ b) m (𝟙 X) := by
  refine ⟨(Category.id_comp _).symm, fun T c d h => ?_⟩
  have same : c = d ≫ m := hb.right_cancellation _ _ (h.trans (Category.assoc _ _ _).symm)
  exact ⟨d, ⟨same.symm, Category.comp_id d⟩, fun y hy => (Category.comp_id y).symm.trans hy.2⟩

/-- cat.classifiers.unique.proof-terminal step 1, second half. -/
theorem stretched {X Y Y' : C} (m : X ⟶ Y) (hm : Mono m) (b : Y ≅ Y') :
    ∃ (hm' : Mono (m ≫ b.hom)) (i : ob m hm ≅ ob (m ≫ b.hom) hm'), up i.hom = 𝟙 X ∧ low i.hom = b.hom := by
  have hm' : Mono (m ≫ b.hom) := CancelRules.monicComposite m b.hom hm inferInstance
  have back : Pullback b.inv m (m ≫ b.hom) (𝟙 X) := by
    have h := stretch (m ≫ b.hom) (b := b.inv) inferInstance
    rwa [Category.assoc, b.hom_inv_id, Category.comp_id] at h
  exact ⟨hm', ⟨arrow hm hm' _ _ (stretch m inferInstance), arrow hm' hm _ _ back,
    lower _ _ b.hom_inv_id, lower _ _ b.inv_hom_id⟩, rfl, rfl⟩

/-- cat.classifiers.unique.proof-terminal. -/
theorem uniqueTerminal (h : Classifier tr) : Mono tr ∧ Uniqueness h := by
  have terminal {One Ω : C} {tr : One ⟶ Ω} (h : Classifier tr) (mono : Mono tr) : Terminal (ob tr mono) :=
    ((terminalMonic C).2.2 tr mono).mpr ⟨h.one, h⟩
  have clause₁ {One' Ω' : C} {tr' : One' ⟶ Ω'} (h' : Classifier tr') (mono : Mono tr) :
      ∃ j : Ω ≅ Ω', tr ≫ j.hom = bang h'.one One ≫ tr' ∧ j.hom = h'.char tr mono ∧
        ∀ i : Ω ≅ Ω', tr ≫ i.hom = bang h'.one One ≫ tr' → i = j := by
    -- Step 2. Two terminal objects.
    have mono' : Mono tr' := (TerminalObjects.monic h'.one).1 tr'
    have T := terminal h mono
    have T' := terminal h' mono'
    obtain ⟨f, only⟩ := T' (ob tr mono)
    obtain ⟨g, _⟩ := T (ob tr' mono')
    have inv : Inverse f g := ⟨sameInto T _ _, sameInto T' _ _⟩
    have part := (isoParts inv).2
    have upper : up f = bang h'.one One := bang_only h'.one _
    have sq := arrowSquare f
    rw [upper] at sq
    refine ⟨⟨low f, low g, part.1, part.2⟩, sq.comm, h'.unique tr mono sq, fun i hi => ?_⟩
    -- Another isomorphism gives another arrow.
    have t : IsIso (bang h'.one One) := by
      rw [← upper]
      exact (isIso_iff _).mpr ⟨_, (isoParts inv).1⟩
    obtain ⟨t', ht⟩ := (isIso_iff _).mp t
    obtain ⟨mi, first, upFirst, lowFirst⟩ := stretched tr mono i
    have second : Pullback (𝟙 Ω') tr' (tr ≫ i.hom) (bang h'.one One) := by
      refine ⟨by rw [Category.comp_id, hi], fun T c d e => ?_⟩
      rw [Category.comp_id] at e
      refine ⟨d ≫ t', ⟨?_, by rw [Category.assoc, ht.2, Category.comp_id]⟩, fun y hy => ?_⟩
      · rw [hi, Category.assoc, ← Category.assoc t', ht.2, Category.id_comp, e]
      · rw [← hy.2, Category.assoc, ht.1, Category.comp_id]
    let whole : ob tr mono ⟶ ob tr' mono' := first.hom ≫ arrow mi mono' _ _ second
    have lowWhole : low whole = i.hom := by
      exact (Category.comp_id (low first.hom)).trans lowFirst
    exact Iso.ext (lowWhole.symm.trans (congrArg low (only whole)))
  have mono : Mono tr := (TerminalObjects.monic h.one).1 tr
  -- Step 3. A copy of a terminal object.
  have clause₂ {Ω' : C} (j : Ω ≅ Ω') : ∃ k : Classifier (tr ≫ j.hom), ∀ {S X : C} (s : S ⟶ X) (hs : Mono s),
      k.char s hs = h.char s hs ≫ j.hom := by
    obtain ⟨mj, i, upI, lowI⟩ := stretched tr mono j
    have copy := ((closedUnderIso i).2.1 (terminal h mono)).1
    have k := (((terminalMonic C).2.2 _ mj).mp copy).2
    refine ⟨k, fun {S X} s hs => ?_⟩
    have composite := congrArg low (sameInto copy (arrow hs mj _ _ (k.square s hs))
      (arrow hs mono _ _ (h.square s hs) ≫ i.hom))
    have split : low (arrow hs mono _ _ (h.square s hs) ≫ i.hom) = h.char s hs ≫ j.hom := by
      exact congrArg (h.char s hs ≫ ·) lowI
    exact composite.trans split
  -- Step 4.
  refine ⟨mono, clause₁, clause₂, choice (fun h' => ?_) fun j => (clause₂ j).choose⟩
  obtain ⟨j, hj, _⟩ := clause₁ h' mono
  exact ⟨j, hj⟩

end MonicCategory

/-! ### cat.classifiers.equaliser -/

/-- cat.classifiers.equaliser.proof step 1. -/
theorem equalises (h : Classifier tr) (s : S ⟶ X) (hs : Mono s) :
    Equaliser s (h.char s hs) (everywhere h.one tr X) := fork h.one hs (h.members s hs)

/-- cat.classifiers.equaliser.proof, both clauses, with the paragraph on why step 2 works. -/
theorem balanced {One Ω : C} {tr : One ⟶ Ω} (h : Classifier tr) :
    (∀ {S X : C} (s : S ⟶ X) (hs : Mono s), Equaliser s (h.char s hs) (everywhere h.one tr X)) ∧
    (∀ {S X : C} (s : S ⟶ X), Mono s → Epi s → IsIso s) ∧
    ∀ {X : C} (s : Monic X), Epi s.arrow → h.of s = everywhere h.one tr X ∧
      h.of s = h.of (Subobjects.whole X) ∧ s ≈ Subobjects.whole X := by
  have agree {S X : C} (s : S ⟶ X) (hs : Mono s) (he : Epi s) : h.char s hs = everywhere h.one tr X :=
    Equalisers.equalOfEpic (equalises h s hs) he
  refine ⟨equalises h, fun s hs he => ?_, fun {X} s he => ?_⟩
  · -- Step 2.
    exact (isIso_iff s).mpr (Equalisers.inverseOfEqual (equalises h s hs) (agree s hs he))
  · have whole : h.of (Subobjects.whole X) = everywhere h.one tr X := by
      have e := (inclusion h (Subobjects.whole X) (Subobjects.whole X)).mp (Monic.refl _)
      change 𝟙 X ≫ _ = _ at e
      rwa [Category.id_comp] at e
    have same := (agree s.arrow s.mono he).trans whole.symm
    exact ⟨agree s.arrow s.mono he, same, (equivalence h _ _).mpr same⟩

end General

/-! ### Sets -/

section Sets

open SeparatingTerminal (yes)

/-- A pullback square of functions, as in cat.cues.square. -/
theorem pulls_iff {S X B Y : Type u} (s : S ⟶ X) (j : B ⟶ Y) (χ : X ⟶ Y) :
    Cues.Pulls (⇑s) (⇑j) (⇑χ) ↔ ∃ q : S ⟶ B, Pullback χ j s q := by
  constructor
  · rintro ⟨q, comm, lift⟩
    exact ⟨↾q, ofFunctions comm lift⟩
  · rintro ⟨q, comm, lift⟩
    refine ⟨q, funext (types_congr_hom comm), fun T a b e => ?_⟩
    obtain ⟨w, ⟨wa, wb⟩, only⟩ := lift T (↾a) (↾b) (ConcreteCategory.hom_ext _ _ (congrFun e))
    refine ⟨w, ⟨funext (types_congr_hom wa), funext (types_congr_hom wb)⟩, ?_⟩
    rintro z ⟨za, zb⟩
    exact funext (types_congr_hom (only (↾z)
      ⟨ConcreteCategory.hom_ext _ _ (congrFun za), ConcreteCategory.hom_ext _ _ (congrFun zb)⟩))

/-- cat.cues.square in the category of sets. -/
theorem setSquare {S X B Y : Type u} (s : S ⟶ X) (hs : Mono s) (j : B ⟶ Y) (hj : Mono j) (χ : X ⟶ Y) :
    (∃ q : S ⟶ B, Pullback χ j s q) ↔ ∀ x, x ∈ Set.range s ↔ χ x ∈ Set.range j :=
  (pulls_iff s j χ).symm.trans
    (Cues.square ((Cancellation.monoSet s).mp hs) ((Cancellation.monoSet j).mp hj) χ)

theorem point : Terminal (PUnit : Type u) := (terminalSet PUnit).mpr ⟨.unit, trivial, fun _ _ => rfl⟩

/-- Functions with the same values are equal. -/
theorem bits {X : Type u} {f g : X ⟶ ULift.{u} Bool} (h : ∀ x, (f x).down = (g x).down) : f = g :=
  ConcreteCategory.hom_ext f g fun x => ULift.ext (h x)

/-- The arrow that selects `b`. -/
def pick (b : Bool) : (PUnit : Type u) ⟶ ULift.{u} Bool := ↾fun _ => ⟨b⟩

/-- With `b` as true, a square is a pullback when its function has the value `b` exactly on the image. -/
theorem truthTable (b : Bool) {S X : Type u} (s : S ⟶ X) (hs : Mono s) (χ : X ⟶ ULift.{u} Bool) :
    Pullback χ (pick b) s (bang point S) ↔ ∀ x, x ∈ Set.range s ↔ (χ x).down = b := by
  rw [← classifies_iff, Classifies, setSquare s hs (pick b) ((TerminalObjects.monic point).1 _)]
  refine forall_congr' fun x => iff_congr Iff.rfl ⟨?_, fun h => ⟨.unit, ?_⟩⟩
  · rintro ⟨_, h⟩
    exact (congrArg ULift.down h).symm
  · exact ULift.ext h.symm

/-- Each of the two members can serve as true. -/
theorem setClassifier (b : Bool) : Classifier (pick.{u} b) := by
  classical
  refine ⟨point, fun {S X} s hs => ?_⟩
  refine ⟨↾fun x => ⟨if x ∈ Set.range s then b else !b⟩, (truthTable b s hs _).mpr fun x => ?_, ?_⟩
  · by_cases h : x ∈ Set.range s <;> cases b <;> simp_all
  · intro χ p
    have h := (truthTable b s hs χ).mp p
    refine bits fun x => ?_
    change (χ x).down = if x ∈ Set.range s then b else !b
    by_cases m : x ∈ Set.range s
    · rw [ite_eq_left m, (h x).mp m]
    · rw [ite_eq_right m]
      have other : (χ x).down ≠ b := fun e => m ((h x).mpr e)
      cases b <;> simpa using other

theorem charAt (b : Bool) {S X : Type u} (s : S ⟶ X) (hs : Mono s) (x : X) :
    x ∈ Set.range s ↔ ((setClassifier b).char s hs x).down = b :=
  (truthTable b s hs _).mp ((setClassifier b).square s hs) x

/-- The function from a one-element set to `{0, 1}` with value `b`. -/
def spot (b : Bool) : (PUnit : Type u) ⟶ ULift.{u} Bool := ↾fun _ => ⟨b⟩

theorem spotMonic (b : Bool) : Mono (spot.{u} b) := (TerminalObjects.monic point).1 _

/-- cat.classifiers.classifier, the two examples. The numbers 0 and 1 are `false` and `true`. -/
theorem setExamples :
    Classifier (pick.{u} true) ∧
    (∀ {S X : Type u} (s : S ⟶ X) (hs : Mono s) (x : X),
      x ∈ Set.range s ↔ ((setClassifier true).char s hs x).down = true) ∧
    ∀ a x : Bool, ((setClassifier.{u} true).char (spot a) (spotMonic a) ⟨x⟩).down = (x == a) := by
  refine ⟨setClassifier true, charAt true, fun a x => ?_⟩
  have h := charAt true (spot.{u} a) (spotMonic a) ⟨x⟩
  have r : (⟨x⟩ : ULift.{u} Bool) ∈ Set.range (spot.{u} a) ↔ (x == a) = true := by
    rw [beq_iff_eq]
    exact ⟨fun ⟨_, e⟩ => (congrArg ULift.down e).symm, fun e => ⟨.unit, ULift.ext e.symm⟩⟩
  exact Bool.eq_iff_iff.mpr (h.symm.trans r)

/-- cat.classifiers.matching, the paragraph on sets. -/
theorem matchingSets {X : Type u} :
    (∀ r s : Monic X, (setClassifier true).of r = (setClassifier true).of s ↔
      Set.range r.arrow = Set.range s.arrow) ∧
    ∀ χ : X ⟶ ULift.{u} Bool, (setClassifier true).of (Subobjects.subset {x | (χ x).down = true}) = χ := by
  refine ⟨fun r s => ((equivalence (setClassifier true) r s).symm).trans (Subobjects.sameClass r s), fun χ => ?_⟩
  refine ((setClassifier true).unique _ (Subobjects.subset _).mono ((truthTable true _
    (Subobjects.subset _).mono χ).mpr fun x => ?_)).symm
  exact ⟨fun ⟨d, e⟩ => e ▸ d.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

/-- cat.classifiers.unique, the paragraph on sets. If no is chosen as true, the function of a subset has
the value no on the subset and yes outside. -/
theorem exchanged :
    (∃ j : ULift.{u} Bool ≅ ULift.{u} Bool, (∀ b, (j.hom ⟨b⟩).down = !b) ∧ pick true ≫ j.hom = pick false) ∧
    (∀ u : (PUnit : Type u) ⟶ ULift.{u} Bool, Classifier u) ∧
    ∀ {X : Type u} (A : Set X) (x : X),
      (x ∈ A → ((setClassifier false).of (Subobjects.subset A) x).down = false) ∧
      (x ∉ A → ((setClassifier false).of (Subobjects.subset A) x).down = true) := by
  refine ⟨⟨⟨↾fun b => ⟨!b.down⟩, ↾fun b => ⟨!b.down⟩, ?_, ?_⟩, fun _ => rfl, rfl⟩, fun t => ?_, fun A x => ?_⟩
  · exact bits fun b => Bool.not_not b.down
  · exact bits fun b => Bool.not_not b.down
  · have e : t = pick (t .unit).down := ConcreteCategory.hom_ext _ _ fun _ => rfl
    rw [e]
    exact setClassifier _
  · have h := charAt false _ (Subobjects.subset A).mono x
    have m : x ∈ Set.range (Subobjects.subset A).arrow ↔ x ∈ A :=
      ⟨fun ⟨d, e⟩ => e ▸ d.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
    rw [m] at h
    exact ⟨h.mp, fun n => Bool.eq_true_of_not_eq_false fun e => n (h.mpr e)⟩

/-- cat.classifiers.terminal-source, the paragraph on sets. Each value of the injective function `tr`
gives an arrow with the property, so two different members of `Z` give two arrows. -/
theorem twoMembers {Z Ω : Type u} (tr : Z ⟶ Ω) (mono : Mono tr) :
    (∀ z : Z, Classifies tr (𝟙 (PUnit : Type u)) (↾fun _ => tr z)) ∧
    ∀ z z' : Z, z ≠ z' → (↾fun _ => tr z : (PUnit : Type u) ⟶ Ω) ≠ ↾fun _ => tr z' :=
  ⟨fun z => ⟨↾fun _ => z, overIdentity mono (↾fun _ : PUnit => z)⟩, fun _ _ different same =>
    different ((Cancellation.monoSet tr).mp mono (types_congr_hom same PUnit.unit))⟩

/-- cat.classifiers.monic-category, the example on inclusions of subsets. The last clause is the arrow
category. -/
theorem inclusions {Y Y' : Type u} (X : Set Y) (X' : Set Y') (b : Y ⟶ Y') :
    ((∃ f : ob _ (Subobjects.subset X).mono ⟶ ob _ (Subobjects.subset X').mono, low f = b) ↔
      ∀ y, y ∈ X ↔ b y ∈ X') ∧
    ((∃ a : (X : Type u) ⟶ X', (Subobjects.subset X).arrow ≫ b = a ≫ (Subobjects.subset X').arrow) ↔
      ∀ y, y ∈ X → b y ∈ X') := by
  have m {Z : Type u} (A : Set Z) (z : Z) : z ∈ Set.range (Subobjects.subset A).arrow ↔ z ∈ A :=
    ⟨fun ⟨d, e⟩ => e ▸ d.2, fun h => ⟨⟨z, h⟩, rfl⟩⟩
  constructor
  · have h := setSquare _ (Subobjects.subset X).mono _ (Subobjects.subset X').mono b
    simp only [m] at h
    rw [← h]
    exact ⟨fun ⟨f, e⟩ => ⟨up f, e ▸ arrowSquare f⟩, fun ⟨q, p⟩ => ⟨arrow _ _ q b p, rfl⟩⟩
  · constructor
    · rintro ⟨a, e⟩ y hy
      have := types_congr_hom e ⟨y, hy⟩
      exact (show b y = (a ⟨y, hy⟩).1 from this) ▸ (a ⟨y, hy⟩).2
    · exact fun h => ⟨↾fun y => ⟨b y.1, h y.1 y.2⟩, rfl⟩

/-! ### x.cat.classifiers.larger-subset -/

/-- The function `χ_A`. -/
noncomputable def mark {X : Type u} (A : Set X) : X ⟶ ULift.{u} Bool := ↾fun x => ⟨Equalisers.mark A x⟩

/-- x.cat.classifiers.larger-subset.solution, parts (a), (b) and (c), the paragraph on the empty subset,
and the sentence on a category with a classifier. -/
theorem largerSubset :
    (∀ {X : Type u} (S S' : Set X), S ⊆ S' →
      (Subobjects.subset S).arrow ≫ mark S' = bang point S ≫ pick true) ∧
    (∀ {X : Type u} (S S' : Set X) (x : X), x ∈ S' → x ∉ S →
      (↾fun _ => x : (PUnit : Type u) ⟶ X) ≫ mark S' = 𝟙 PUnit ≫ pick true ∧
      (¬ ∃ u : (PUnit : Type u) ⟶ S, u ≫ (Subobjects.subset S).arrow = ↾fun _ => x) ∧
      ¬ Pullback (mark S') (pick true) (Subobjects.subset S).arrow (bang point S)) ∧
    (∀ {X : Type u} (S A : Set X),
      ((Subobjects.subset S).arrow ≫ mark A = bang point S ≫ pick true ↔ S ⊆ A) ∧
      (Pullback (mark A) (pick true) (Subobjects.subset S).arrow (bang point S) ↔ A = S)) ∧
    (∀ {X : Type u} (χ : X ⟶ ULift.{u} Bool),
      (Subobjects.subset (∅ : Set X)).arrow ≫ χ = bang point _ ≫ pick true ∧
      (Pullback χ (pick true) (Subobjects.subset (∅ : Set X)).arrow (bang point _) ↔
        ∀ x, (χ x).down = false)) ∧
    ∀ {C : Type w} [Category.{v} C] {One Ω X : C} {tr : One ⟶ Ω} (h : Classifier tr) (s a : Monic X),
      (s.arrow ≫ h.of a = bang h.one s.source ≫ tr ↔ s.Le a) ∧
      (Pullback (h.of a) tr s.arrow (bang h.one s.source) ↔ a ≈ s) := by
  have m {Z : Type u} (A : Set Z) (z : Z) : z ∈ Set.range (Subobjects.subset A).arrow ↔ z ∈ A :=
    ⟨fun ⟨d, e⟩ => e ▸ d.2, fun h => ⟨⟨z, h⟩, rfl⟩⟩
  -- (a)
  have commute {X : Type u} (S S' : Set X) (h : S ⊆ S') :
      (Subobjects.subset S).arrow ≫ mark S' = bang point S ≫ pick true :=
    bits fun d => (Equalisers.mark_yes S' d.1).mpr (h d.2)
  -- (b)
  have probe {X : Type u} (S S' : Set X) (x : X) (hx : x ∈ S') (no : x ∉ S) :
      (↾fun _ => x : (PUnit : Type u) ⟶ X) ≫ mark S' = 𝟙 PUnit ≫ pick true ∧
      (¬ ∃ u : (PUnit : Type u) ⟶ S, u ≫ (Subobjects.subset S).arrow = ↾fun _ => x) ∧
      ¬ Pullback (mark S') (pick true) (Subobjects.subset S).arrow (bang point S) := by
    have agree : (↾fun _ => x : (PUnit : Type u) ⟶ X) ≫ mark S' = 𝟙 PUnit ≫ pick true :=
      bits fun _ => (Equalisers.mark_yes S' x).mpr hx
    have never : ¬ ∃ u : (PUnit : Type u) ⟶ S, u ≫ (Subobjects.subset S).arrow = ↾fun _ => x := by
      rintro ⟨t, e⟩
      have value : (t PUnit.unit).1 = x := types_congr_hom e PUnit.unit
      exact no (value ▸ (t PUnit.unit).2)
    refine ⟨agree, never, fun p => ?_⟩
    obtain ⟨t, ht, _⟩ := p.mediate _ _ _ agree
    exact never ⟨t, ht.1⟩
  -- (c)
  have subset {X : Type u} (S A : Set X) :
      (Subobjects.subset S).arrow ≫ mark A = bang point S ≫ pick true ↔ S ⊆ A := by
    refine ⟨fun e d hd => ?_, commute S A⟩
    exact (Equalisers.mark_yes A d).mp (congrArg ULift.down (types_congr_hom e ⟨d, hd⟩))
  refine ⟨commute, probe, fun S A => ⟨subset S A, fun p => ?_, ?_⟩, fun {X} χ => ⟨?_, ?_⟩, fun h s a => ?_⟩
  · have le : S ⊆ A := (subset S A).mp p.comm
    refine Set.Subset.antisymm (fun x hx => ?_) le
    by_contra no
    exact (probe S A x hx no).2.2 p
  · rintro rfl
    exact (truthTable true _ (Subobjects.subset A).mono _).mpr fun x =>
      (m A x).trans (Equalisers.mark_yes A x).symm
  · exact ConcreteCategory.hom_ext _ _ fun d => d.2.elim
  · rw [truthTable true _ (Subobjects.subset (∅ : Set X)).mono]
    refine forall_congr' fun x => ?_
    rw [m]
    cases (χ x).down <;> simp
  · obtain ⟨one, two⟩ := (matching h).2.2.2.2.2 s a
    exact ⟨one, two.trans (equivalence h a s).symm⟩

end Sets

end Arche.Lessons.Category.Classifiers
