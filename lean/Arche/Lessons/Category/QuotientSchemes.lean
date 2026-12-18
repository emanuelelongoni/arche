import Arche.Lessons.Category.Forks

set_option autoImplicit false

namespace Arche.Lessons.Category.QuotientSchemes

open Arche.Forks Arche.SetQuotients

universe u

variable {X Y Q : Type u}

/-- cat.forks.scheme. The three clauses for quotienting by R. -/
structure Scheme (R : Setoid Y) (q : Y → Q) : Prop where
  respects : ∀ a b, R.r a b → q a = q b
  separates : ∀ a b, q a = q b → R.r a b
  onto : Function.Surjective q

/-- cat.forks.scheme-law. Respect and unique factorisation through q. -/
def Universal (R : Setoid Y) (q : Y → Q) : Prop :=
  (∀ a b, R.r a b → q a = q b) ∧
  ∀ (Z : Type u) (k : Y → Z), (∀ a b, R.r a b → k a = k b) →
    ∃! h : Q → Z, h ∘ q = k

/-- cat.forks.cofork. The coequaliser test in Set. -/
def IsCoequaliser (f g : X → Y) (q : Y → Q) : Prop :=
  q ∘ f = q ∘ g ∧
  ∀ (Z : Type u) (k : Y → Z), k ∘ f = k ∘ g → ∃! h : Q → Z, h ∘ q = k

/-- cat.forks.kernel-pair. The set of related pairs. -/
def Pairs (R : Setoid Y) := {p : Y × Y // R.r p.1 p.2}

/-- cat.forks.kernel-pair. First projection. -/
def first (R : Setoid Y) : Pairs R → Y := fun p => p.val.1

/-- cat.forks.kernel-pair. Second projection. -/
def second (R : Setoid Y) : Pairs R → Y := fun p => p.val.2

/-- cat.forks.scheme. The projection onto classes satisfies all three clauses. -/
theorem classScheme (R : Setoid Y) : Scheme R (project R) :=
  ⟨fun a b => (classTest R a b).mpr, fun a b => (classTest R a b).mp, classOnto R⟩

/-- cat.forks.scheme-law.proof. Test existence on classes and uniqueness on two values. -/
theorem schemeLaw (R : Setoid Y) (q : Y → Q) : Scheme R q ↔ Universal R q := by
  constructor
  · intro s
    refine ⟨s.respects, ?_⟩
    intro Z k hk
    have only {h j : Q → Z} (hh : h ∘ q = k) (hj : j ∘ q = k) : h = j :=
      forced s.onto hh hj
    have defined : ∃ h : Q → Z, h ∘ q = k := by
      have well (a b : Y) (e : q a = q b) := hk a b (s.separates a b e)
      exact formula s.onto k well
    obtain ⟨h, hh⟩ := defined
    exact ⟨h, hh, fun _ hj => only hj hh⟩
  · intro law
    have separates (a b : Y) (e : q a = q b) : R.r a b := by
      obtain ⟨h, hh⟩ := (law.2 (Classes R) (project R)
        (fun i j => (classTest R i j).mpr)).exists
      apply (classTest R a b).mp
      exact (congrFun hh a).symm.trans ((congrArg h e).trans (congrFun hh b))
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

/-- cat.forks.kernel-pair.proof. Recover R and factor coforks through its classes. -/
theorem kernelPair (R : Setoid Y) :
    (∀ a b, row (first R) (second R) a b ↔ R.r a b) ∧
    generated (first R) (second R) = R ∧
    (∀ (Z : Type u) (k : Y → Z), k ∘ first R = k ∘ second R ↔
      ∀ a b, R.r a b → k a = k b) ∧
    IsCoequaliser (first R) (second R) (project R) := by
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
  have translate (Z : Type u) (k : Y → Z) :
      k ∘ first R = k ∘ second R ↔ ∀ a b, R.r a b → k a = k b :=
    ⟨fun e a b h => congrFun e ⟨(a, b), h⟩,
     fun hk => funext fun p => hk _ _ p.property⟩
  have commutes : project R ∘ first R = project R ∘ second R :=
    (translate _ (project R)).mpr fun a b => (classTest R a b).mpr
  have factors (Z : Type u) (k : Y → Z) (e : k ∘ first R = k ∘ second R) :
      ∃! h : Classes R → Z, h ∘ project R = k :=
    classLaw R k ((translate Z k).mp e)
  exact ⟨returns.1, returns.2, translate, commutes, factors⟩

/-- cat.forks.scheme-coequaliser.proof. Translate both tests, then specialise to projections. -/
theorem schemeCoequaliser (f g : X → Y) (q : Y → Q) :
    (IsCoequaliser f g q ↔ Scheme (generated f g) q) ∧
    (IsCoequaliser f g q → ∀ a b, (generated f g).r a b ↔ q a = q b) ∧
    ∀ R : Setoid Y, IsCoequaliser (first R) (second R) q ↔ Scheme R q := by
  have tests {D : Type u} (p r : D → Y) (Z : Type u) (k : Y → Z) :
      k ∘ p = k ∘ r ↔ ∀ a b, (generated p r).r a b → k a = k b :=
    ⟨respectsRows p r k, fun hk => funext fun x => hk _ _ (atRow p r x)⟩
  have universal {D : Type u} (p r : D → Y) :
      IsCoequaliser p r q ↔ Universal (generated p r) q := by
    simp only [IsCoequaliser, Universal, tests p r]
  have scheme {D : Type u} (p r : D → Y) :
      IsCoequaliser p r q ↔ Scheme (generated p r) q :=
    (universal p r).trans (schemeLaw (generated p r) q).symm
  have equality (h : IsCoequaliser f g q) (a b : Y) :
      (generated f g).r a b ↔ q a = q b := by
    have s := (scheme f g).mp h
    exact ⟨s.respects a b, s.separates a b⟩
  have given (R : Setoid Y) : IsCoequaliser (first R) (second R) q ↔ Scheme R q := by
    have result := scheme (first R) (second R)
    rw [(kernelPair R).2.1] at result
    exact result
  exact ⟨scheme f g, equality, given⟩

end Arche.Lessons.Category.QuotientSchemes
