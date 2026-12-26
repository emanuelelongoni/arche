import Arche.Lessons.First.W6Modules.Presented
import Arche.Lessons.Next.N9Lost.Injective

/-!
# Injective means that equations without contradiction can be solved

Certificate for `mod.lost.systems.proof`.  A system with the unknowns `J` and the equations `I` is given by
its rows `r i : J →₀ R`, which have only finitely many entries different from `0`, and by its right
sides `e i` in `E`.
-/

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Next.N9Lost.Systems

open Injective Modules.FreeCoordinates

universe u v w i j

variable {R : Type u} {E : Type v} [Ring R] [AddCommGroup E] [Module R E]
  {I : Type i} {J : Type j}

/-- The family `y` satisfies all equations `∑ j, r i j • y j = e i`. -/
def Solves (r : I → J →₀ R) (e : I → E) (y : J → E) : Prop :=
  ∀ i, (r i).sum (fun j a => a • y j) = e i

/-- Each finite combination of the rows that is `0` in every unknown has the right side `0`. -/
def Consistent (r : I → J →₀ R) (e : I → E) : Prop :=
  ∀ c : I →₀ R, (∀ j, c.sum (fun i a => a * r i j) = 0) → c.sum (fun i a => a • e i) = 0

/-- The combination `∑ i, c i • r i` of the rows, unknown by unknown. -/
theorem rows_apply (r : I → J →₀ R) (c : I →₀ R) (j : J) :
    (c.sum fun i a => a • r i) j = c.sum fun i a => a * r i j := by
  rw [Finsupp.sum_apply]
  rfl

/-- The map on the free module that sends the unknown `j` to `y j`. -/
theorem lift_apply (y : J → E) (x : J →₀ R) :
    Finsupp.linearCombination R y x = x.sum fun j a => a • y j := rfl

/-- Step 1. A system with a solution is consistent. -/
theorem consistent_of_solves {r : I → J →₀ R} {e : I → E} {y : J → E} (h : Solves r e y) :
    Consistent r e := by
  intro c hc
  have zero : (c.sum fun i a => a • r i) = 0 := Finsupp.ext fun j => by
    rw [rows_apply, hc]; rfl
  calc c.sum (fun i a => a • e i)
      = c.sum (fun i a => a • Finsupp.linearCombination R y (r i)) := by
        simp only [lift_apply, h _]
    _ = Finsupp.linearCombination R y (c.sum fun i a => a • r i) := by
        rw [map_finsuppSum]; simp only [map_smul]
    _ = 0 := by rw [zero, map_zero]

/-- Step 2. In an injective module a consistent system has a solution. -/
theorem solve (hE : ∀ (A : Submodule R (J →₀ R)) (f : A →ₗ[R] E),
      ∃ g : (J →₀ R) →ₗ[R] E, ∀ a : A, g a = f a)
    {r : I → J →₀ R} {e : I → E} (h : Consistent r e) : ∃ y, Solves r e y := by
  -- the submodule `K` that the rows generate
  let K := Submodule.span R (Set.range r)
  let ρ : I → K := fun i => ⟨r i, Submodule.subset_span ⟨i, rfl⟩⟩
  have val (c : I →₀ R) : (combination ρ c : K).1 = c.sum fun i a => a • r i := by
    simp only [combination, Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul, ρ]
  have gen : Generates R ρ := by
    rintro ⟨x, hx⟩
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hx
    exact ⟨c, Subtype.ext ((val c).trans hc)⟩
  -- the right sides define a map on `K`
  obtain ⟨k, hk⟩ := First.W6Modules.Presented.prescribe gen (y := e) fun c hc => by
    refine h c fun j => ?_
    rw [← rows_apply, ← val, show combination ρ c = 0 from hc]
    rfl
  obtain ⟨g, hg⟩ := hE K k
  refine ⟨fun j => g (Finsupp.single j 1), fun i => ?_⟩
  calc (r i).sum (fun j a => a • g (Finsupp.single j 1))
      = g ((r i).sum fun j a => a • Finsupp.single j 1) := by
        rw [map_finsuppSum]; simp only [map_smul]
    _ = g (ρ i) := by simp [ρ]
    _ = e i := by rw [hg, hk]

/-- Step 3. If the consistent systems with a single unknown can be solved, maps can be extended from a left
ideal to the ring: there is one equation `r y = h r` for each `r` in the ideal. -/
theorem extend {L : Ideal R} (h : L →ₗ[R] E)
    (hS : ∀ (r : ULift.{i} L → PUnit.{j + 1} →₀ R) (e : ULift.{i} L → E),
      Consistent r e → ∃ y, Solves r e y) :
    ∃ g : R →ₗ[R] E, ∀ (x : R) (hx : x ∈ L), g x = h ⟨x, hx⟩ := by
  obtain ⟨y, hy⟩ := hS (fun r => Finsupp.single PUnit.unit r.down.1) (fun r => h r.down) (by
    intro c hc
    have zero : (c.sum fun r a => a • r.down) = 0 := Subtype.ext <| by
      have e := hc PUnit.unit
      simp only [Finsupp.single_eq_same] at e
      simpa only [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul,
        Submodule.coe_zero] using e
    calc c.sum (fun r a => a • h r.down) = h (c.sum fun r a => a • r.down) := by
          simp only [Finsupp.sum, map_sum, map_smul]
      _ = 0 := by rw [zero, map_zero])
  -- the map `r ↦ r y`
  refine ⟨LinearMap.toSpanSingleton R E (y PUnit.unit), fun x hx => ?_⟩
  have one : ((Finsupp.single PUnit.unit x).sum fun j a => a • y j) = x • y PUnit.unit :=
    Finsupp.sum_single_index (zero_smul R _)
  exact one.symm.trans (hy ⟨⟨x, hx⟩⟩)

/-- `mod.lost.systems.proof`.  A system with a solution is consistent.  These are equivalent: (a) `E` is
injective; (b) every consistent system with right sides in `E` has a solution in `E`; (c) every consistent
system with a single unknown and right sides in `E` has a solution in `E`.  The universes of the modules in
(a), of the unknowns and of the equations are arbitrary, as soon as those of the modules and of the
equations contain `R`. -/
theorem systems (R : Type u) (E : Type v) [Ring R] [AddCommGroup E] [Module R E] :
    (∀ (I : Type i) (J : Type j) (r : I → J →₀ R) (e : I → E),
      (∃ y, Solves r e y) → Consistent r e) ∧
    [IsInjective.{u, v, max u w} R E,
      ∀ (I : Type (max u i)) (J : Type j) (r : I → J →₀ R) (e : I → E),
        Consistent r e → ∃ y, Solves r e y,
      ∀ (I : Type (max u i)) (r : I → PUnit.{j + 1} →₀ R) (e : I → E),
        Consistent r e → ∃ y, Solves r e y].TFAE := by
  refine ⟨fun _ _ _ _ ⟨_, h⟩ => consistent_of_solves h, ?_⟩
  tfae_have 1 → 2 := fun hE _ J _ _ => solve (hE.all (J →₀ R))
  tfae_have 2 → 3 := fun h I => h I _
  tfae_have 3 → 1 := fun h => of_baer fun _ k => extend k (h _)
  tfae_finish

end Arche.Lessons.Next.N9Lost.Systems
