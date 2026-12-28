import Arche.Lessons.Polytopes.Cyclic

/-! The polytope in coefficient space, before eliminating the sum equation. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsPolytopes1.CurvesBase

open Polynomial Module Arche.Lessons.Polytopes
open Shared TwoDescriptions Walls Faces

abbrev Coeff (d : ℕ) := Fin (d+1) → ℝ

variable {n d : ℕ} {t : Fin n → ℝ}

/-- The linear identification of d+1 real coefficients with polynomials
of degree at most d. -/
def polynomial (d : ℕ) : Coeff d →ₗ[ℝ] ℝ[X] :=
  (degreeLT ℝ (d+1)).subtype.comp (degreeLTEquiv ℝ (d+1)).symm.toLinearMap

lemma inj (d : ℕ) : Function.Injective (polynomial d) :=
  Subtype.val_injective.comp (degreeLTEquiv ℝ (d+1)).symm.injective

lemma deg (x : Coeff d) : (polynomial d x).natDegree ≤ d := by
  by_cases h : polynomial d x = 0
  · simp [h]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr
    (mem_degreeLT.mp ((degreeLTEquiv ℝ (d+1)).symm x).property))

lemma realize {p : ℝ[X]} (hp : p.natDegree ≤ d) : ∃ x, polynomial d x = p := by
  have mem : p ∈ degreeLT ℝ (d+1) := by
    by_cases h : p = 0
    · simp [h]
    exact mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt h).mp (Nat.lt_succ_of_le hp))
  let e := degreeLTEquiv ℝ (d+1)
  exact ⟨e ⟨p, mem⟩, congrArg Subtype.val (e.symm_apply_apply ⟨p, mem⟩)⟩

def value (d : ℕ) (t : Fin n → ℝ) (i : Fin n) : Coeff d →ₗ[ℝ] ℝ :=
  (leval (t i)).comp (polynomial d)

lemma val_eq (t : Fin n → ℝ) (x : Coeff d) (i : Fin n) :
    value d t i x = (polynomial d x).eval (t i) := rfl

def total (d : ℕ) (t : Fin n → ℝ) := ∑ i, value d t i

lemma total_eq (x : Coeff d) : total d t x = ∑ i, value d t i x :=
  LinearMap.sum_apply _ _ _

def demand (d : ℕ) (t : Fin n → ℝ) (i : Fin n) : Coeff d →ₗ[ℝ] ℝ := -value d t i

def solid (d : ℕ) (t : Fin n → ℝ) :=
  poly (cutA (demand d t) (total d t)) (cutB (fun _ => 0) 1)

lemma mem {x : Coeff d} :
    x ∈ solid d t ↔ (∀ i, 0 ≤ value d t i x) ∧ total d t x = 1 := by
  rw [solid, poly_cut]
  simp [poly, demand]

def zeros (t : Fin n → ℝ) (x : Coeff d) : Finset (Fin n) :=
  Finset.univ.filter fun i => value d t i x = 0

@[simp] lemma mem_zeros {x : Coeff d} {i : Fin n} :
    i ∈ zeros t x ↔ value d t i x = 0 := by simp [zeros]

lemma zeros_bound (mono : StrictMono t) {x : Coeff d} (hx : x ∈ solid d t) :
    (zeros t x).card ≤ d := by
  have ne : polynomial d x ≠ 0 := by
    intro h
    have hz := (inj d) (h.trans (map_zero (polynomial d)).symm)
    simpa [hz] using (mem.mp hx).2
  exact Cyclic.zeros mono ne (deg x) _ fun _ hi => mem_zeros.mp hi

/-- Fixed linear reconstruction from the samples carries the bounded box
of possible values to a bounded set of coefficients. -/
lemma bounded (mono : StrictMono t) (hn : d < n) : Bornology.IsBounded (solid d t) := by
  let f : Coeff d →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi (value d t)
  have hk : f.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have zero : f x = 0 := hx
    have hp : polynomial d x = 0 := by
      by_contra h
      have q := Cyclic.zeros mono h (deg x) Finset.univ (fun i _ => congrFun zero i)
      simp at q
      omega
    exact (inj d) (hp.trans (map_zero _).symm)
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hk
  have box : IsCompact (Set.Icc (0 : Fin n → ℝ) 1) := isCompact_Icc
  apply (box.image g.continuous_of_finiteDimensional).isBounded.subset
  intro x hx
  obtain ⟨nn, norm⟩ := mem.mp hx
  rw [total_eq] at norm
  refine ⟨f x, ⟨nn, fun i => ?_⟩, DFunLike.congr_fun hg x⟩
  exact (Finset.single_le_sum (f := fun j => value d t j x) (fun j _ => nn j)
    (Finset.mem_univ i)).trans_eq norm

lemma polytope (mono : StrictMono t) (hn : d < n) : IsPolytope (solid d t) := by
  have h : IsPolyhedron (solid d t) := isPolyhedron_poly _ _
  exact ⟨_, finite_vertices h, eq_hull h (bounded mono hn)⟩

/-- Scale a polynomial strictly positive away from the prescribed zeros. -/
lemma normalize {p : ℝ[X]} (hp : p.natDegree ≤ d) {S : Finset (Fin n)}
    (somewhere : S.card < n)
    (z : ∀ i ∈ S, p.eval (t i) = 0)
    (pos : ∀ i ∉ S, 0 < p.eval (t i)) :
    ∃ x ∈ solid d t, zeros t x = S := by
  obtain ⟨x, rfl⟩ := realize hp
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra! h
    simp [Finset.eq_univ_iff_forall.mpr h] at somewhere
  have nn (i) : 0 ≤ value d t i x := by
    by_cases h : i ∈ S
    · exact (z i h).ge
    · exact (pos i h).le
  have ht : 0 < total d t x := by
    rw [total_eq]
    exact Finset.sum_pos' (fun i _ => nn i) ⟨j, Finset.mem_univ _, pos j hj⟩
  refine ⟨(total d t x)⁻¹ • x, mem.mpr ⟨fun i => ?_, ?_⟩, ?_⟩
  · rw [map_smul, smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr ht).le (nn i)
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ht.ne']
  · ext i
    rw [mem_zeros, map_smul, smul_eq_mul, mul_eq_zero]
    exact ⟨fun h => by
      by_contra he
      exact (pos i he).ne' (h.resolve_left (inv_ne_zero ht.ne')), fun hi => Or.inr (z i hi)⟩

lemma flat (hn : d < n) : ∃ x ∈ solid d t, zeros t x = ∅ := by
  apply normalize (p := 1)
  · simp
  · simp; omega
  · simp
  · simp

lemma square (mono : StrictMono t) (hd : 2 ≤ d) (hn : d < n) (i : Fin n) :
    ∃ x ∈ solid d t, zeros t x = {i} := by
  apply normalize (p := (X - C (t i)) ^ 2)
  · simpa [natDegree_pow] using hd
  · simp; omega
  · simp
  · intro j hj
    simp only [eval_pow, eval_sub, eval_X, eval_C]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (mono.injective.ne (by simpa using hj)))

/-- Step from the flat polynomial past the normalized square while keeping
all the other inequalities. Hence deleting any one demand enlarges the solid. -/
lemma essential (mono : StrictMono t) (hd : 2 ≤ d) (hn : d < n) (i : Fin n) :
    ∃ x : Coeff d, total d t x = 1 ∧ value d t i x < 0 ∧ ∀ j ≠ i, 0 ≤ value d t j x := by
  obtain ⟨x, hx, hz⟩ := square mono hd hn i
  obtain ⟨y, hy, hu⟩ := flat (t := t) hn
  obtain ⟨nn, nx⟩ := mem.mp hx
  obtain ⟨np, ny⟩ := mem.mp hy
  let a (j : {j : Fin n // j ≠ i}) := demand d t j.val
  have hh : x ∈ poly a (fun _ => 0) := fun j => neg_nonpos.mpr (nn j)
  have strict (j) (h : j ∈ tight a (fun _ => 0) x) : False := by
    have ze : -value d t j.val x = 0 := h
    have m := mem_zeros.mpr (neg_eq_zero.mp ze)
    rw [hz, Finset.mem_singleton] at m
    exact j.property m
  obtain ⟨ε, he, h⟩ := step (v := x - y) hh (fun j hj => (strict j hj).elim)
  refine ⟨x + ε • (x - y), ?_, ?_, fun j hj => neg_nonpos.mp (h ε he.le le_rfl ⟨j, hj⟩)⟩
  · simp [nx, ny]
  · have zi : value d t i x = 0 := mem_zeros.mp (by simp [hz])
    have pi : 0 < value d t i y := (np i).lt_of_ne (by
      intro e
      have := mem_zeros.mpr e.symm
      simp [hu] at this)
    rw [map_add, map_smul, map_sub, smul_eq_mul, zi]
    nlinarith

end Arche.Lessons.Astra.ClaimsPolytopes1.CurvesBase
