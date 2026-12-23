import Mathlib
open MeasureTheory MeasureTheory.Measure Module Matrix Set Filter
open scoped ENNReal Pointwise Topology
noncomputable section
namespace Arche.Lessons.LatticePoints.Midpoint

variable {n : ℕ}
def parity (p : Fin n → ℤ) (i : Fin n) : Fin 2 :=
  ⟨(p i % 2).toNat, by omega⟩

def HasMid (p q : Fin n → ℤ) := ∃ z : Fin n → ℤ, ∀ i, p i + q i = 2 * z i

lemma criterion (p q : Fin n → ℤ) : HasMid p q ↔ parity p = parity q := by
  constructor
  · rintro ⟨z,h⟩
    ext i
    have := h i
    simp only [parity]
    omega
  · intro h
    refine ⟨fun i => (p i + q i) / 2, fun i => ?_⟩
    have := congrArg Fin.val (congrFun h i)
    simp only [parity] at this
    dsimp
    omega

lemma collision {m : ℕ} (p : Fin m → Fin n → ℤ) (h : 2^n < m) :
    ∃ i j, i ≠ j ∧ HasMid (p i) (p j) := by
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (parity ∘ p)
    (by simpa [Fintype.card_fun] using h)
  exact ⟨i,j,ne,(criterion _ _).mpr eq⟩

def castPt (p : Fin n → ℤ) : Fin n → ℝ := fun i => p i

/-- x.geo.lattice.midpoint.solution. Five points, the sharp general threshold,
and the nonvertex conclusion for a convex set with five integral extreme points. -/
theorem cert (d : ℕ) :
    (∀ p : Fin 5 → Fin 2 → ℤ, ∃ i j, i ≠ j ∧ HasMid (p i) (p j)) ∧
    (∀ p : Fin (2^d+1) → Fin d → ℤ, ∃ i j, i ≠ j ∧ HasMid (p i) (p j)) ∧
    (∃ p : Fin (2^d) → Fin d → ℤ, Function.Injective p ∧
      ∀ i j, i ≠ j → ¬ HasMid (p i) (p j)) ∧
    (∀ C : Set (Fin 2 → ℝ), Convex ℝ C → ∀ p : Fin 5 → Fin 2 → ℤ,
      Function.Injective p → (∀ i, castPt (p i) ∈ C.extremePoints ℝ) →
      ∃ z : Fin 2 → ℤ, castPt z ∈ C ∧ castPt z ∉ C.extremePoints ℝ) := by
  have five := fun p : Fin 5 → Fin 2 → ℤ => collision p (by decide)
  refine ⟨five, fun p => collision p (by omega), ?_, ?_⟩
  · let e := Fintype.equivOfCardEq (α := Fin (2^d)) (β := Fin d → Fin 2)
      (by simp)
    let p (i : Fin (2^d)) (j : Fin d) : ℤ := (e i j).val
    have key (i) : parity (p i) = e i := by
      ext j
      simp only [p, parity]
      omega
    have inj : Function.Injective (parity ∘ p) := by
      simpa only [Function.comp_def, key] using e.injective
    exact ⟨p, inj.of_comp, fun i j ne h => ne (inj ((criterion _ _).mp h))⟩
  · intro C hc p hi hv
    obtain ⟨i,j,ne,z,hz⟩ := five p
    have eq : castPt z = midpoint ℝ (castPt (p i)) (castPt (p j)) := by
      ext k
      simp [castPt, midpoint_eq_smul_add]
      have h : (p i k : ℝ) + p j k = 2 * z k := by exact_mod_cast hz k
      linarith
    have a := extremePoints_subset (hv i)
    have b := extremePoints_subset (hv j)
    refine ⟨z, eq.symm ▸ hc.midpoint_mem a b, fun he => ?_⟩
    rw [eq] at he
    obtain ⟨u,v⟩ := (mem_extremePoints.mp he).2 _ a _ b (midpoint_mem_openSegment _ _)
    apply ne
    apply hi
    ext k
    exact_mod_cast (show (p i k : ℝ) = p j k from congrFun (u.trans v.symm) k)
end Arche.Lessons.LatticePoints.Midpoint
