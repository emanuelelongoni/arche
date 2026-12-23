import Arche.Lessons.RealClosed.Closed

/-! # A largest ordered algebraic extension (step 1 of logic.real.closure.proof) -/

open Polynomial IntermediateField
namespace Arche.Lessons.RealClosed.ClosureExists
open Shared Closed

/-- `R` is a real closure of the ordered field `K`: real closed, algebraic over `K`, and its order
extends the one of `K`. -/
structure IsRealClosure (K R : Type*) [Field K] [LinearOrder K] [Field R] [LinearOrder R]
    [Algebra K R] : Prop where
  closed : IsRealClosed R
  algebraic : Algebra.IsAlgebraic K R
  le_iff : ∀ x y : K, algebraMap K R x ≤ algebraMap K R y ↔ x ≤ y

universe u
variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {Ω : Type u} [Field Ω] [Algebra K Ω]

/-- An order of the field `F ⊆ Ω` that extends the one of `K`, given by the set `P` of the elements
`≥ 0`. -/
structure IsOrderOf (F : IntermediateField K Ω) (P : Set Ω) : Prop where
  sub : ∀ x ∈ P, x ∈ F
  add : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P
  mul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P
  total : ∀ x ∈ F, x ∈ P ∨ -x ∈ P
  anti : ∀ x ∈ P, -x ∈ P → x = 0
  base : ∀ a : K, 0 ≤ a → algebraMap K Ω a ∈ P

omit [IsStrictOrderedRing K] in
/-- Such a set is a cone and gives an order. -/
lemma IsOrderOf.exists_order {F : IntermediateField K Ω} {P : Set Ω} (h : IsOrderOf F P) :
    ∃ _ : LinearOrder F, IsStrictOrderedRing F ∧ ∀ x y : F, x ≤ y ↔ ((y - x : F) : Ω) ∈ P := by
  have hsq : ∀ a : F, ((a ^ 2 : F) : Ω) ∈ P := by
    intro a
    rcases h.total a a.2 with ha | ha
    · simpa [sq] using h.mul _ ha _ ha
    · simpa [sq] using h.mul _ ha _ ha
  refine Orders.exists_order (P := {x : F | (x : Ω) ∈ P})
    ⟨fun ha hb => h.add _ ha _ hb, fun ha hb => h.mul _ ha _ hb, hsq, fun hneg => ?_⟩
    fun b => h.total b b.2
  have h1 : (1 : Ω) ∈ P := by simpa using hsq 1
  exact one_ne_zero (h.anti 1 h1 (by simpa using hneg))

variable (K Ω) in
/-- The pairs of a field between `K` and `Ω` and an order. -/
abbrev Pairs : Type u := {q : IntermediateField K Ω × Set Ω // IsOrderOf q.1 q.2}

/-- The field `K` itself. -/
lemma isOrderOf_bot : IsOrderOf (⊥ : IntermediateField K Ω) (algebraMap K Ω '' {a | 0 ≤ a}) where
  sub := by rintro _ ⟨a, -, rfl⟩; exact mem_bot.2 ⟨a, rfl⟩
  add := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_nonneg (α := K) ha hb, map_add _ _ _⟩
  mul := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_nonneg (α := K) ha hb, map_mul _ _ _⟩
  total := by
    intro x hx
    obtain ⟨a, rfl⟩ := mem_bot.1 hx
    rcases le_total 0 a with h | h
    · exact Or.inl ⟨a, h, rfl⟩
    · exact Or.inr ⟨-a, neg_nonneg.2 h, map_neg _ _⟩
  anti := by
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
    rw [← map_neg] at h
    have h' := (algebraMap K Ω).injective h
    have ha' : 0 ≤ a := ha
    have hb' : 0 ≤ b := hb
    rw [show a = 0 by linarith, map_zero]
  base a ha := ⟨a, ha, rfl⟩

omit [IsStrictOrderedRing K] in
/-- The union of a chain of ordered fields. -/
lemma bddAbove_chain (c : Set (Pairs K Ω)) (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    BddAbove c := by
  have : Nonempty c := hne.to_subtype
  have hdir : Directed (· ≤ ·) fun q : c => q.1.1.1 := fun p q => by
    rcases hc.total p.2 q.2 with h | h
    · exact ⟨q, h.1, le_rfl⟩
    · exact ⟨p, le_rfl, h.1⟩
  have hmem : ∀ x, x ∈ (⨆ q : c, q.1.1.1) ↔ ∃ q : c, x ∈ q.1.1.1 := fun x => by
    rw [← SetLike.mem_coe, coe_iSup_of_directed hdir, Set.mem_iUnion]
    rfl
  -- Two elements lie in one member of the chain.
  have two : ∀ x y, (∃ q : c, x ∈ q.1.1.2) → (∃ q : c, y ∈ q.1.1.2) →
      ∃ q : c, x ∈ q.1.1.2 ∧ y ∈ q.1.1.2 := by
    rintro x y ⟨p, hp⟩ ⟨q, hq⟩
    rcases hc.total p.2 q.2 with h | h
    · exact ⟨q, h.2 hp, hq⟩
    · exact ⟨p, hp, h.2 hq⟩
  refine ⟨⟨(⨆ q : c, q.1.1.1, {x | ∃ q : c, x ∈ q.1.1.2}), ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro x ⟨q, hq⟩
      exact (hmem x).2 ⟨q, q.1.2.sub x hq⟩
    · intro x hx y hy
      obtain ⟨q, h1, h2⟩ := two x y hx hy
      exact ⟨q, q.1.2.add x h1 y h2⟩
    · intro x hx y hy
      obtain ⟨q, h1, h2⟩ := two x y hx hy
      exact ⟨q, q.1.2.mul x h1 y h2⟩
    · intro x hx
      obtain ⟨q, hq⟩ := (hmem x).1 hx
      exact (q.1.2.total x hq).imp (fun h => ⟨q, h⟩) fun h => ⟨q, h⟩
    · intro x hx hx'
      obtain ⟨q, h1, h2⟩ := two _ _ hx hx'
      exact q.1.2.anti x h1 h2
    · intro a ha
      obtain ⟨q⟩ := this
      exact ⟨q, q.1.2.base a ha⟩
  · intro q hq
    exact ⟨le_iSup (fun q : c => q.1.1.1) ⟨q, hq⟩, fun x hx => ⟨⟨q, hq⟩, hx⟩⟩

/-- Part (a): the order of a largest pair does not extend to a larger algebraic extension. -/
theorem exists_realClosure (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ (R : Type u) (_ : Field R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R) (_ : Algebra K R),
      IsRealClosure K R := by
  let Ω := AlgebraicClosure K
  have : Nonempty (Pairs K Ω) := ⟨⟨(_, _), isOrderOf_bot⟩⟩
  obtain ⟨⟨⟨F, P⟩, hF⟩, hmax⟩ := zorn_le_nonempty (bddAbove_chain (K := K) (Ω := Ω))
  replace hF : IsOrderOf F P := hF
  obtain ⟨o, ho, hle⟩ := hF.exists_order
  have hle0 : ∀ x : F, 0 ≤ x ↔ (x : Ω) ∈ P := fun x => by rw [hle, sub_zero]
  refine ⟨F, inferInstance, o, ho, inferInstance, ?_, inferInstance, ?_⟩
  · refine isRealClosed_of_noOrderedExtension ?_
    intro L _ _ _ hL y
    obtain ⟨_, _, hFL⟩ := hL
    let φ : L →ₐ[F] Ω := IsAlgClosed.lift
    have hφ : Function.Injective φ := φ.toRingHom.injective
    -- The larger pair.
    have hnew : IsOrderOf (φ.fieldRange.restrictScalars K) (φ '' {x | 0 ≤ x}) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨x, -, rfl⟩
        exact ⟨x, rfl⟩
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact ⟨a + b, add_nonneg (α := L) ha hb, map_add _ _ _⟩
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_nonneg (α := L) ha hb, map_mul _ _ _⟩
      · rintro _ ⟨x, rfl⟩
        rcases le_total 0 x with h | h
        · exact Or.inl ⟨x, h, rfl⟩
        · exact Or.inr ⟨-x, neg_nonneg.2 h, map_neg _ _⟩
      · rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
        rw [← map_neg] at h
        have h' := hφ h
        have ha' : 0 ≤ a := ha
        have hb' : 0 ≤ b := hb
        rw [show a = 0 by linarith, map_zero]
      · intro a ha
        refine ⟨algebraMap F L (algebraMap K F a), ?_, by rw [φ.commutes]; rfl⟩
        have : (0 : F) ≤ algebraMap K F a := (hle0 _).2 (hF.base a ha)
        simpa using (hFL 0 _).2 this
    have hge : (⟨(F, P), hF⟩ : Pairs K Ω) ≤ ⟨(_, _), hnew⟩ := by
      constructor
      · intro x hx
        exact ⟨algebraMap F L ⟨x, hx⟩, φ.commutes _⟩
      · intro x hx
        refine ⟨algebraMap F L ⟨x, hF.sub x hx⟩, ?_, φ.commutes _⟩
        have : (0 : F) ≤ ⟨x, hF.sub x hx⟩ := (hle0 _).2 hx
        simpa using (hFL 0 _).2 this
    have hy : φ y ∈ F := (hmax hge).1 ⟨y, rfl⟩
    exact ⟨⟨φ y, hy⟩, hφ (φ.commutes _)⟩
  · intro x y
    constructor
    · intro h
      by_contra! hlt
      have h1 := (hle _ _).1 h
      have h2 := hF.base (x - y) (sub_nonneg.2 hlt.le)
      have h3 : algebraMap K Ω (x - y) = 0 := by
        refine hF.anti _ h2 ?_
        rw [← map_neg, neg_sub, map_sub]
        exact h1
      exact hlt.ne' (sub_eq_zero.1 ((map_eq_zero _).1 h3))
    · intro h
      rw [hle]
      have := hF.base (y - x) (sub_nonneg.2 h)
      rw [map_sub] at this
      exact this

end Arche.Lessons.RealClosed.ClosureExists
