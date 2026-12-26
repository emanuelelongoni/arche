import Arche.Developments.AllLampsOn.Claim2
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
Certificates for the treatise "Elimination and rank" (`planes`), first part of six.

- `Planes`: equations and planes.
- `Planes2`: the lamps.
- `Planes3`: moves on the rows and the reduced table.
- `Planes4`: stamps, rank, and moves on rows and columns.
- `Planes5`: slides and the determinant.
- `Planes6`: the volume.
-/

set_option autoImplicit false

namespace Arche.Developments.Treatises.Planes
open Matrix

/-- "Add to one equation a multiple of another. **The solutions are the same.**" The system is
`A x = b` over any field; to equation `i` one adds `c` times another equation `j`. -/
theorem same {K m n : Type*} [Field K] [DecidableEq m] [Fintype n] (A : Matrix m n K) (b : m → K)
    {i j : m} (hij : i ≠ j) (c : K) :
    {x : n → K | A.updateRow i (A i + c • A j) *ᵥ x = Function.update b i (b i + c * b j)} =
      {x | A *ᵥ x = b} := by
  ext x
  have e : ∀ k, (A.updateRow i (A i + c • A j) *ᵥ x) k =
      if k = i then (A *ᵥ x) i + c * (A *ᵥ x) j else (A *ᵥ x) k := by
    intro k
    by_cases h : k = i
    · subst h
      rw [ite_eq_left rfl]
      change (A.updateRow k (A k + c • A j)) k ⬝ᵥ x = A k ⬝ᵥ x + c * (A j ⬝ᵥ x)
      rw [updateRow_self, add_dotProduct, smul_dotProduct, smul_eq_mul]
    · simp [mulVec, h]
  simp only [Set.mem_ofPred_eq, funext_iff, e, Function.update_apply]
  constructor
  · intro h k
    have hj := h j
    rw [ite_eq_right hij.symm, ite_eq_right hij.symm] at hj
    by_cases hk : k = i
    · subst hk
      have := h k
      rw [ite_eq_left rfl, ite_eq_left rfl, hj] at this
      exact add_right_cancel this
    · have := h k
      rwa [ite_eq_right hk, ite_eq_right hk] at this
  · intro h k
    split_ifs
    · rw [h, h]
    · exact h k

/-- Two independent linear functions take any two values at some point. -/
theorem reach {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {f g : V →ₗ[K] K}
    (h : LinearIndependent K ![f, g]) (p q : K) : ∃ x, f x = p ∧ g x = q := by
  have one : ∀ {f g : V →ₗ[K] K}, LinearIndependent K ![f, g] → ∃ x, f x = 1 ∧ g x = 0 := by
    intro f g h
    by_contra no
    push Not at no
    have le : LinearMap.ker g ≤ LinearMap.ker f := fun x hx => by
      by_contra hf
      exact no ((f x)⁻¹ • x) (by simpa using inv_mul_cancel₀ hf) (by simp [LinearMap.mem_ker.mp hx])
    have : f ∈ Submodule.span K (Set.range fun _ : Unit => g) :=
      mem_span_of_iInf_ker_le_ker (by simpa using le)
    rw [Set.range_const, Submodule.mem_span_singleton] at this
    obtain ⟨a, ha⟩ := this
    have := (LinearIndependent.pair_iff.mp h) 1 (-a) (by rw [← ha]; module)
    exact one_ne_zero this.1
  obtain ⟨x, hx, hx'⟩ := one h
  obtain ⟨y, hy, hy'⟩ := one (LinearIndependent.pair_symm_iff.mp h)
  exact ⟨p • x + q • y, by simp [hx, hy'], by simp [hx', hy]⟩

/-- "The plane `E₁ + t E₂ = 0` holds that line, whatever `t` is. If `t` runs through all numbers, it
swings about the line and takes every position but that of the second plane." The planes are
`f x = b` and `g x = d` with independent `f` and `g`. (1) Each plane of the family holds the line, and
is a plane; (2) none is the second plane; (3) every other plane through the line is one of them, for
exactly one `t`. -/
theorem hinge {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (f g : V →ₗ[K] K) (b d : K)
    (h : LinearIndependent K ![f, g]) :
    (∀ t : K, {x | f x = b ∧ g x = d} ⊆ {x | (f x - b) + t * (g x - d) = 0} ∧ f + t • g ≠ 0) ∧
    (∀ t : K, {x | (f x - b) + t * (g x - d) = 0} ≠ {x | g x = d}) ∧
    (∀ (k : V →ₗ[K] K) (c : K), k ≠ 0 → {x | f x = b ∧ g x = d} ⊆ {x | k x = c} →
      {x | k x = c} ≠ {x | g x = d} →
      ∃! t : K, {x | k x = c} = {x | (f x - b) + t * (g x - d) = 0}) := by
  refine ⟨fun t => ⟨?_, fun e => ?_⟩, fun t e => ?_, fun k c hk hL hne => ?_⟩
  · rintro x ⟨h1, h2⟩
    simp [h1, h2]
  · exact one_ne_zero ((LinearIndependent.pair_iff.mp h) 1 t (by simpa using e)).1
  · obtain ⟨x, hx, hx'⟩ := reach h (b + 1) d
    have : x ∈ {x | g x = d} := hx'
    rw [← e] at this
    simp [hx, hx'] at this
  · obtain ⟨x₀, h1, h2⟩ := reach h b d
    have h0 : k x₀ = c := hL ⟨h1, h2⟩
    have ks : k ∈ Submodule.span K (Set.range ![f, g]) := by
      refine mem_span_of_iInf_ker_le_ker fun v hv => ?_
      simp only [Submodule.mem_iInf, Fin.forall_fin_two, LinearMap.mem_ker] at hv
      have : k (x₀ + v) = c := hL ⟨by simpa [h1] using hv.1, by simpa [h2] using hv.2⟩
      simpa [h0] using this
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Submodule.mem_span_pair] at ks
    obtain ⟨s, u, rfl⟩ := ks
    have hc : c = s * b + u * d := by rw [← h0]; simp [h1, h2]
    have hs : s ≠ 0 := by
      rintro rfl
      have hu : u ≠ 0 := by rintro rfl; simp at hk
      refine hne (Set.ext fun x => ?_)
      simp [hc, hu]
    refine ⟨u / s, Set.ext fun x => ?_, fun t ht => ?_⟩
    · simp only [Set.mem_ofPred_eq, hc, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      have e : s * (f x - b + u / s * (g x - d)) = s * f x + u * g x - (s * b + u * d) := by
        field_simp; ring
      rw [← sub_eq_zero, ← e, mul_eq_zero, or_iff_right hs]
    · obtain ⟨x, hx, hx'⟩ := reach h (b - t) (d + 1)
      have : x ∈ {x | (f x - b) + t * (g x - d) = 0} := by simp [hx, hx']
      rw [← ht] at this
      simp only [Set.mem_ofPred_eq, hc, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hx,
        hx'] at this
      rw [eq_div_iff hs]
      linear_combination -this

/-- The left side of an equation `p x + q y + r z`. -/
noncomputable def form (p q r : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ ![p, q, r]

theorem form_apply (p q r : ℝ) (v : Fin 3 → ℝ) : form p q r v = p * v 0 + q * v 1 + r * v 2 := by
  simp [form, Fintype.linearCombination_apply, Fin.sum_univ_three]; ring

/-- The first two planes of the page are as in `hinge`, so it holds for them. -/
theorem hinge_here : LinearIndependent ℝ ![form 1 1 1, form 1 2 (-1)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := LinearMap.congr_fun h ![1, 0, 0]
  have h1 := LinearMap.congr_fun h ![0, 1, 0]
  simp [form_apply] at h0 h1
  constructor <;> linarith

/-- The elimination of the page: "Subtract the first equation from the second, and twice the first
from the third, and `x` is gone from both. Add three times the second to the third, and `y` is gone
as well. What is left of the third equation is `-7z = -21`. Its height is `z = 3`. ... `y = 2` and
`x = 1`." Each system has the same solutions as the next, the new equations are made as the text
says, and `(1, 2, 3)` is the only point on all three planes. -/
theorem point (x y z : ℝ) :
    ((x + y + z = 6 ∧ x + 2 * y - z = 2 ∧ 2 * x - y + z = 3) ↔
      (x + y + z = 6 ∧ y - 2 * z = -4 ∧ -3 * y - z = -9)) ∧
    ((x + y + z = 6 ∧ y - 2 * z = -4 ∧ -3 * y - z = -9) ↔
      (x + y + z = 6 ∧ y - 2 * z = -4 ∧ -7 * z = -21)) ∧
    ((x + y + z = 6 ∧ y - 2 * z = -4 ∧ -7 * z = -21) ↔ (x = 1 ∧ y = 2 ∧ z = 3)) ∧
    ((x + 2 * y - z) - (x + y + z) = y - 2 * z ∧ (2 : ℝ) - 6 = -4) ∧
    ((2 * x - y + z) - 2 * (x + y + z) = -3 * y - z ∧ (3 : ℝ) - 2 * 6 = -9) ∧
    ((-3 * y - z) + 3 * (y - 2 * z) = -7 * z ∧ (-9 : ℝ) + 3 * (-4) = -21) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨by ring, by norm_num⟩, ⟨by ring, by norm_num⟩,
    ⟨by ring, by norm_num⟩⟩ <;>
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- "The black point": the three planes have exactly one point in common. -/
theorem black_point : {p : ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2 = 6 ∧ p.1 + 2 * p.2.1 - p.2.2 = 2 ∧
    2 * p.1 - p.2.1 + p.2.2 = 3} = {(1, 2, 3)} := by
  ext ⟨x, y, z⟩
  have := point x y z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  exact this.1.trans (this.2.1.trans this.2.2.1)

/-- The line through `p` in the direction `d`. -/
def line (p d : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) := Set.range fun t : ℝ => p + t • d

/-- The three planes of the tent. -/
def side : Fin 3 → Set (ℝ × ℝ × ℝ) := ![{p | p.1 + p.2.1 + p.2.2 = 6},
  {p | p.1 + 2 * p.2.1 - p.2.2 = 2}, {p | 2 * p.1 + 3 * p.2.1 = 9}]

/-- "Take the first two as before, and as the third `2x + 3y = 9`. Each two of them meet in a line,
the three lines are parallel, and the space between is a tent without ends." The three lines have the
same direction `(-3, 2, 1)`, no two of them have a point in common, and no point lies on all three
planes. The last two parts: the first two equations add up to `2x + 3y = 8`, and taken from the third
this leaves `0 = 1`. -/
theorem tent :
    side 0 ∩ side 1 = line (10, -4, 0) (-3, 2, 1) ∧
    side 0 ∩ side 2 = line (9 / 2, 0, 3 / 2) (-3, 2, 1) ∧
    side 1 ∩ side 2 = line (9 / 2, 0, 5 / 2) (-3, 2, 1) ∧
    Disjoint (side 0 ∩ side 1) (side 0 ∩ side 2) ∧ Disjoint (side 0 ∩ side 1) (side 1 ∩ side 2) ∧
    Disjoint (side 0 ∩ side 2) (side 1 ∩ side 2) ∧
    side 0 ∩ side 1 ∩ side 2 = ∅ ∧
    (∀ x y z : ℝ, (x + y + z) + (x + 2 * y - z) = 2 * x + 3 * y ∧ (6 : ℝ) + 2 = 8) ∧
    (∀ x y : ℝ, (2 * x + 3 * y) - (2 * x + 3 * y) = 0 ∧ (9 : ℝ) - 8 = 1) := by
  have e : side 0 ∩ side 1 ∩ side 2 = ∅ := by
    ext ⟨x, y, z⟩
    simp only [side, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨h1, h2⟩, h3⟩
    simp at h1 h2 h3
    linarith
  have no : ∀ p, p ∈ side 0 → p ∈ side 1 → p ∈ side 2 → False := fun p h0 h1 h2 => by
    have : p ∈ side 0 ∩ side 1 ∩ side 2 := ⟨⟨h0, h1⟩, h2⟩
    rwa [e] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, e, fun x y z => ⟨by ring, by norm_num⟩,
    fun x y => ⟨by ring, by norm_num⟩⟩
  · ext ⟨x, y, z⟩
    simp only [side, line, Set.mem_inter_iff, Set.mem_range, Prod.smul_mk, Prod.mk_add_mk,
      Prod.mk.injEq, smul_eq_mul]
    simp
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
  · ext ⟨x, y, z⟩
    simp only [side, line, Set.mem_inter_iff, Set.mem_range, Prod.smul_mk, Prod.mk_add_mk,
      Prod.mk.injEq, smul_eq_mul]
    simp
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨y / 2, by linarith, by linarith, by linarith⟩
    · rintro ⟨t, h1, h2, h3⟩
      constructor <;> linarith
  · ext ⟨x, y, z⟩
    simp only [side, line, Set.mem_inter_iff, Set.mem_range, Prod.smul_mk, Prod.mk_add_mk,
      Prod.mk.injEq, smul_eq_mul]
    simp
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨y / 2, by linarith, by linarith, by linarith⟩
    · rintro ⟨t, h1, h2, h3⟩
      constructor <;> linarith
  · exact Set.disjoint_left.mpr fun p h k => no p h.1 h.2 k.2
  · exact Set.disjoint_left.mpr fun p h k => no p h.1 h.2 k.2
  · exact Set.disjoint_left.mpr fun p h k => no p h.1 k.1 h.2

/-- "*If a system has no solution, then some combination of its equations says `0 = 1`.*" For any
field and any finite system `A x = b`; and conversely, so exactly one of the two exists. -/
theorem obstruct {K m n : Type*} [Field K] [Fintype m] [Fintype n] (A : Matrix m n K) (b : m → K) :
    (¬ ∃ x, A *ᵥ x = b) ↔ ∃ y : m → K, y ᵥ* A = 0 ∧ y ⬝ᵥ b = 1 := by
  rw [AllLampsOn.Claim2.solvable_iff]
  constructor
  · intro h
    push Not at h
    obtain ⟨y, hy, hb⟩ := h
    exact ⟨(y ⬝ᵥ b)⁻¹ • y, by rw [smul_vecMul, hy, smul_zero],
      by rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hb]⟩
  · rintro ⟨y, hy, hb⟩ h
    exact one_ne_zero (hb.symm.trans (h y hy))

end Arche.Developments.Treatises.Planes
