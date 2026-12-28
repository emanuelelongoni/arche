import Arche.Lessons.Astra.TopCellsPSurfacesOnTrust1.Loops
import Arche.Lessons.Astra.TopCellsPSurfacesOnTrust1.Relative
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute

namespace Arche.Lessons.Astra.TopCellsPSurfacesOnTrust1.Winding

noncomputable section
open CategoryTheory AlgebraicTopology TauCeti Shared Relative Set
open scoped Topology.Homotopy

variable {n : ℕ}

lemma low (P : Set (E (n+3))) (hp : P.Finite) (x : ↥(Pᶜ)) :
    ∀ j < n+2, Subsingleton (HomotopyGroup (Fin j) ↥(Pᶜ) x) := by
  have : SimplyConnectedSpace ↥(Pᶜ) := Loops.simple (by omega) P hp
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases h : j < 2
    · exact subsingleton_homotopyGroup_of_lt_two x h
    obtain ⟨l,rfl⟩ : ∃ l, j = l+2 := ⟨j-2,by omega⟩
    have := positive P hp (j := l+1) (by omega)
    have e := HomotopyGroup.hurewiczAddEquiv (x := x) (n := l)
      (fun k hk => ih k hk (hk.trans hj))
    exact (Additive.ofMul.trans e.toEquiv).injective.subsingleton

/-- A coordinate first forgets every other puncture, then applies
the integral Hurewicz map and reads the local integer. -/
def wind (P : Set (E (n+3))) (x : ↥(Pᶜ))
    (a : HomotopyGroup (Fin (n+2)) ↥(Pᶜ) x) (p : P) : ℤ :=
  point p.val (HomotopyGroup.hurewiczIntHom _ (keep P p x) (n+1)
    (Additive.ofMul (HomotopyGroup.map (keep P p) rfl a)))

def wrap (P : Set (E (n+3))) (hp : P.Finite) (x : ↥(Pᶜ)) :
    Additive (HomotopyGroup (Fin (n+2)) ↥(Pᶜ) x) ≃+ (P → ℤ) :=
  (HomotopyGroup.hurewiczAddEquiv (low P hp x)).trans
    (coordinates P hp)

lemma wrap_apply (P : Set (E (n+3))) (hp : P.Finite) (x : ↥(Pᶜ))
    (a : HomotopyGroup (Fin (n+2)) ↥(Pᶜ) x) (p : P) :
    wrap P hp x (Additive.ofMul a) p = wind P x a p := by
  change coordinates P hp (HomotopyGroup.hurewiczAddEquiv (low P hp x) (Additive.ofMul a)) p = _
  rw [component, HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom,wind,
    HomotopyGroup.hurewiczIntHom_map]

lemma nullity {X : Type} [TopologicalSpace X] {x : X} (f : Ω^ (Fin 2) X x) :
    (⟦f⟧ : HomotopyGroup (Fin 2) X x) = (1 : HomotopyGroup (Fin 2) X x) ↔
      f.val.HomotopicRel (ContinuousMap.const _ x) (Cube.boundary (Fin 2)) := by
  rw [HomotopyGroup.one_def]
  exact ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

lemma square (P : Set (E 3)) (hp : P.Finite) (x : ↥(Pᶜ))
    (f : Ω^ (Fin 2) ↥(Pᶜ) x) :
    (f.val.HomotopicRel (ContinuousMap.const _ x) (Cube.boundary (Fin 2)) ↔
      ∀ p : P, wind (n := 0) P x ⟦f⟧ p = 0) ∧
    ((∀ p : P, ((keep P p).comp f.val).HomotopicRel (ContinuousMap.const _ (keep P p x))
       (Cube.boundary (Fin 2))) →
       f.val.HomotopicRel (ContinuousMap.const _ x) (Cube.boundary (Fin 2))) := by
  have e : f.val.HomotopicRel (ContinuousMap.const _ x) (Cube.boundary (Fin 2)) ↔
      ∀ p : P, wind (n := 0) P x ⟦f⟧ p = 0 := by
    rw [← nullity]
    change Additive.ofMul (⟦f⟧ : HomotopyGroup (Fin 2) ↥(Pᶜ) x) =
      (0 : Additive (HomotopyGroup (Fin 2) ↥(Pᶜ) x)) ↔ _
    let a : HomotopyGroup (Fin 2) ↥(Pᶜ) x := ⟦f⟧
    refine ((wrap (n := 0) P hp x).map_eq_zero_iff (x := Additive.ofMul a)).symm.trans ?_
    rw [funext_iff]
    exact forall_congr' fun p => by rw [wrap_apply]; rfl
  refine ⟨e,fun h => e.mpr fun p => ?_⟩
  have hp' := (nullity (GenLoop.map (keep P p) (rfl : keep P p x = keep P p x) f)).mpr (h p)
  unfold wind
  rw [HomotopyGroup.map_mk,hp']
  simp

/-- Ambient dimension n+3, so the first possible nontrivial group
is in degree n+2. The finite subtype P indexes the integer tuple. -/
theorem certificate :
    (∀ (n : ℕ) (P : Set (E (n+3))) (_ : P.Finite) (x : ↥(Pᶜ)),
      SimplyConnectedSpace ↥(Pᶜ) ∧
      (∀ j < n+2, Subsingleton (HomotopyGroup (Fin j) ↥(Pᶜ) x)) ∧
      (∀ j ≠ n+2, Subsingleton ((reducedSingularHomologyFunctor (C := ModuleCat.{0} ℤ) Z j).obj (TopCat.of ↥(Pᶜ)))) ∧
      ∃ e : Additive (HomotopyGroup (Fin (n+2)) ↥(Pᶜ) x) ≃+ (P → ℤ),
        ∀ a p, e (Additive.ofMul a) p = wind P x a p) ∧
    ∀ (P : Set (E 3)) (_ : P.Finite) (x : ↥(Pᶜ)) (f : Ω^ (Fin 2) ↥(Pᶜ) x),
      (f.val.HomotopicRel (ContinuousMap.const _ x) (Cube.boundary (Fin 2)) ↔
        ∀ p : P, wind (n := 0) P x ⟦f⟧ p = 0) ∧
      ((∀ p : P, ((keep P p).comp f.val).HomotopicRel (ContinuousMap.const _ (keep P p x))
         (Cube.boundary (Fin 2))) →
         f.val.HomotopicRel (ContinuousMap.const _ x) (Cube.boundary (Fin 2))) := by
  refine ⟨?_,square⟩
  intro n P hp x
  exact ⟨Loops.simple (by omega) P hp,low P hp x,fun j hj => vanish P hp (by omega),
    wrap P hp x,wrap_apply P hp x⟩
end
end Arche.Lessons.Astra.TopCellsPSurfacesOnTrust1.Winding
