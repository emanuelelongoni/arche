import Arche.Lessons.Category.Forks

set_option autoImplicit false

namespace Arche.Lessons.Category.QuotientSchemes

open Arche.Forks Arche.SetQuotients

universe u v w t

variable {Y : Type u} {Q : Type v} {X : Type t}

/-- cat.forks.scheme. The three clauses for quotienting by R. -/
structure Scheme (R : Setoid Y) (q : Y → Q) : Prop where
  respects : ∀ a b, R.r a b → q a = q b
  separates : ∀ a b, q a = q b → R.r a b
  onto : Function.Surjective q

/-- cat.forks.scheme-law. Respect and unique factorisation through q. -/
def Universal (R : Setoid Y) (q : Y → Q) : Prop :=
  (∀ a b, R.r a b → q a = q b) ∧
  ∀ (Z : Type w) (k : Y → Z), (∀ a b, R.r a b → k a = k b) →
    ∃! h : Q → Z, h ∘ q = k

/-- cat.forks.cofork. The coequaliser test in Set. -/
def IsCoequaliser (f g : X → Y) (q : Y → Q) : Prop :=
  q ∘ f = q ∘ g ∧
  ∀ (Z : Type w) (k : Y → Z), k ∘ f = k ∘ g → ∃! h : Q → Z, h ∘ q = k

/-- cat.forks.kernel-pair. The set of related pairs. -/
def Pairs (R : Setoid Y) := {p : Y × Y // R.r p.1 p.2}

/-- cat.forks.kernel-pair. First projection. -/
def first (R : Setoid Y) : Pairs R → Y := fun p => p.val.1

/-- cat.forks.kernel-pair. Second projection. -/
def second (R : Setoid Y) : Pairs R → Y := fun p => p.val.2

/-- cat.forks.scheme. The projection onto classes satisfies all three clauses. -/
theorem classScheme (R : Setoid Y) : Scheme R (project R) :=
  ⟨fun a b => (classTest R a b).mpr, fun a b => (classTest R a b).mp, classOnto R⟩

/-! The next three lemmas restate `forced`, `formula` and `classLaw` of
Arche.SetQuotients, with the same proofs, for targets in any universe. -/

/-- cat.forks.scheme-law.proof, step 1. Surjectivity forces every value of a factor. -/
private lemma forcedAny {Z : Type w} {q : Y → Q} (onto : Function.Surjective q)
    {h k : Q → Z} {φ : Y → Z} (hh : h ∘ q = φ) (hk : k ∘ q = φ) : h = k := by
  funext x
  obtain ⟨a, rfl⟩ := onto x
  exact (congrFun hh a).trans (congrFun hk a).symm

/-- cat.forks.scheme-law.proof, step 2. A consistent formula on names defines a factor. -/
private lemma formulaAny {Z : Type w} {q : Y → Q} (onto : Function.Surjective q)
    (φ : Y → Z) (well : ∀ a b, q a = q b → φ a = φ b) : ∃ h : Q → Z, h ∘ q = φ := by
  have graph (x : Q) : ∃! z, ∃ a, q a = x ∧ φ a = z := by
    obtain ⟨a, rfl⟩ := onto x
    refine ⟨φ a, ⟨a, rfl, rfl⟩, ?_⟩
    rintro z ⟨b, hb, rfl⟩
    exact well b a hb
  refine ⟨fun x => (graph x).exists.choose, ?_⟩
  funext a
  exact (graph (q a)).unique (graph (q a)).exists.choose_spec ⟨a, rfl, rfl⟩

/-- cat.forks.kernel-pair.proof, step 4. The factorisation law for classes. -/
private lemma classLawAny {Z : Type w} (R : Setoid Y) (φ : Y → Z)
    (ok : ∀ a b, R.r a b → φ a = φ b) : ∃! h : Classes R → Z, h ∘ project R = φ := by
  have only {h k : Classes R → Z} (hh : h ∘ project R = φ) (hk : k ∘ project R = φ) :=
    forcedAny (classOnto R) hh hk
  obtain ⟨h, hh⟩ := formulaAny (classOnto R) φ fun a b e => ok a b ((classTest R a b).mp e)
  exact ⟨h, hh, fun _ hk => only hk hh⟩

/-- cat.forks.scheme-law.proof, forward direction with arbitrary test sets. -/
private lemma schemeUniversal (R : Setoid Y) (q : Y → Q) (s : Scheme R q) :
    Universal.{u,v,w} R q := by
  refine ⟨s.respects, ?_⟩
  intro Z k hk
  -- Step 1. Surjectivity forces each value.
  have only {h j : Q → Z} (hh : h ∘ q = k) (hj : j ∘ q = k) : h = j :=
    forcedAny s.onto hh hj
  -- Step 2. Equal names have the same value.
  have defined : ∃ h : Q → Z, h ∘ q = k := by
    have well (a b : Y) (e : q a = q b) := hk a b (s.separates a b e)
    exact formulaAny s.onto k well
  obtain ⟨h, hh⟩ := defined
  exact ⟨h, hh, fun _ hj => only hj hh⟩

/-- cat.forks.scheme-law.proof. Test existence on classes and uniqueness on two values. -/
theorem schemeLaw (R : Setoid Y) (q : Y → Q) : Scheme R q ↔ Universal.{u,v,u} R q := by
  constructor
  · exact schemeUniversal R q
  · intro law
    -- Step 3. Test on classes.
    have separates (a b : Y) (e : q a = q b) : R.r a b := by
      obtain ⟨h, hh⟩ := (law.2 (Classes R) (project R)
        (fun i j => (classTest R i j).mpr)).exists
      apply (classTest R a b).mp
      exact (congrFun hh a).symm.trans ((congrArg h e).trans (congrFun hh b))
    -- Step 4. Test on two values.
    have onto : Function.Surjective q := by
      classical
      let k : Y → ULift.{u} Bool := fun _ => ⟨false⟩
      let zero : Q → ULift.{u} Bool := fun _ => ⟨false⟩
      let outside : Q → ULift.{u} Bool := fun t =>
        if t ∈ Set.range q then ⟨false⟩ else ⟨true⟩
      have hz : zero ∘ q = k := rfl
      have ho : outside ∘ q = k := by
        funext a
        exact ite_eq_left (show q a ∈ Set.range q from ⟨a, rfl⟩)
      have eq := (law.2 _ k (fun _ _ _ => rfl)).unique hz ho
      intro t
      change t ∈ Set.range q
      by_contra miss
      have clash := congrFun eq t
      unfold outside at clash
      rw [ite_eq_right miss] at clash
      cases clash
    exact ⟨law.1, separates, onto⟩

/-- cat.forks.kernel-pair.proof, step 2. Evaluate on each related pair. -/
private lemma translate (R : Setoid Y) (Z : Type w) (k : Y → Z) :
    k ∘ first R = k ∘ second R ↔ ∀ a b, R.r a b → k a = k b :=
  ⟨fun e a b h => congrFun e ⟨(a, b), h⟩,
   fun hk => funext fun p => hk _ _ p.property⟩

/-- cat.forks.kernel-pair.proof. Recover R and factor coforks through its classes. -/
theorem kernelPair (R : Setoid Y) :
    (∀ a b, row (first R) (second R) a b ↔ R.r a b) ∧
    generated (first R) (second R) = R ∧
    (∀ (Z : Type w) (k : Y → Z), k ∘ first R = k ∘ second R ↔
      ∀ a b, R.r a b → k a = k b) ∧
    IsCoequaliser.{u,u,w,u} (first R) (second R) (project R) := by
  -- Step 1. Recover the relation and its closure.
  have returns : (∀ a b, row (first R) (second R) a b ↔ R.r a b) ∧
      generated (first R) (second R) = R := by
    have raw (a b : Y) : row (first R) (second R) a b ↔ R.r a b := by
      constructor
      · rintro ⟨p, rfl, rfl⟩
        exact p.property
      · exact fun h => ⟨⟨(a, b), h⟩, rfl, rfl⟩
    refine ⟨raw, ?_⟩
    apply Setoid.ext
    intro a b
    exact ⟨fun h => h R (fun i j => (raw i j).mp), fun h => contains ((raw a b).mpr h)⟩
  -- Step 3. Apply the equation test to the projection.
  have commutes : project R ∘ first R = project R ∘ second R :=
    (translate R _ (project R)).mpr fun a b => (classTest R a b).mpr
  -- Step 4. Factor by the class law.
  have factors (Z : Type w) (k : Y → Z) (e : k ∘ first R = k ∘ second R) :
      ∃! h : Classes R → Z, h ∘ project R = k :=
    classLawAny R k ((translate R Z k).mp e)
  exact ⟨returns.1, returns.2, translate R, commutes, factors⟩

/-- cat.forks.scheme-coequaliser.proof, part 3 from a scheme, for any test universe. -/
theorem schemeIsCoequaliser (R : Setoid Y) (q : Y → Q) (s : Scheme R q) :
    IsCoequaliser.{u,v,w,u} (first R) (second R) q := by
  -- Translate the cofork equation on related pairs.
  have tests := translate.{u,w} R
  -- Apply the scheme law to the resulting relation test.
  have law := schemeUniversal.{u,v,w} R q s
  exact ⟨(translate R _ q).mpr law.1, fun Z k e => law.2 Z k ((tests Z k).mp e)⟩

/-- cat.forks.scheme-coequaliser.proof. Translate both tests, then specialise to projections. -/
theorem schemeCoequaliser {X Q : Type u} (f g : X → Y) (q : Y → Q) :
    (IsCoequaliser.{u,u,u,u} f g q ↔ Scheme (generated f g) q) ∧
    (IsCoequaliser.{u,u,u,u} f g q → ∀ a b, (generated f g).r a b ↔ q a = q b) ∧
    ∀ R : Setoid Y, IsCoequaliser.{u,u,u,u} (first R) (second R) q ↔ Scheme R q := by
  -- Step 1. Translate the equation into respect for the closure.
  have tests {D : Type u} (p r : D → Y) (Z : Type u) (k : Y → Z) :
      k ∘ p = k ∘ r ↔ ∀ a b, (generated p r).r a b → k a = k b :=
    ⟨respectsRows p r k, fun hk => funext fun x => hk _ _ (atRow p r x)⟩
  -- Step 2. Translate both universal properties.
  have universal {D : Type u} (p r : D → Y) :
      IsCoequaliser.{u,u,u,u} p r q ↔ Universal.{u,u,u} (generated p r) q := by
    simp only [IsCoequaliser, Universal, tests p r]
  -- Step 3. Recover the scheme and its equality test.
  have scheme {D : Type u} (p r : D → Y) :
      IsCoequaliser.{u,u,u,u} p r q ↔ Scheme (generated p r) q :=
    (universal p r).trans (schemeLaw (generated p r) q).symm
  have equality (h : IsCoequaliser.{u,u,u,u} f g q) (a b : Y) :
      (generated f g).r a b ↔ q a = q b := by
    have s := (scheme f g).mp h
    exact ⟨s.respects a b, s.separates a b⟩
  -- Step 4. Specialise to the two projections.
  have given (R : Setoid Y) : IsCoequaliser.{u,u,u,u} (first R) (second R) q ↔ Scheme R q := by
    have result := scheme (first R) (second R)
    rw [(kernelPair.{u,u} R).2.1] at result
    exact result
  exact ⟨scheme f g, equality, given⟩

end Arche.Lessons.Category.QuotientSchemes
