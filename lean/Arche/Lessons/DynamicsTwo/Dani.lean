import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic

/-!
# Dani's correspondence for badly approximable numbers

The lattice `Λ α t` consists of the vectors `(e^t (qα - p), e^{-t} q)`; its shortest nonzero
length is `shortest α t`, an infimum over the nonzero vectors of the lattice.
-/

noncomputable section

namespace Arche.Lessons.DynamicsTwo.Dani

open Real

/-- The vector of `Λ_t` that belongs to `(p, q)`. -/
noncomputable def vec (α t : ℝ) (p q : ℤ) : ℝ × ℝ :=
  (exp t * (q * α - p), exp (-t) * q)

/-- The lattice `Λ_t`. -/
def lat (α t : ℝ) : Set (ℝ × ℝ) := Set.range fun pq : ℤ × ℤ => vec α t pq.1 pq.2

/-- Euclidean length in the plane. -/
noncomputable def len (v : ℝ × ℝ) : ℝ := √(v.1 ^ 2 + v.2 ^ 2)

/-- `λ(Λ_t)`: the infimum of the lengths of the nonzero vectors of `Λ_t`. -/
noncomputable def shortest (α t : ℝ) : ℝ :=
  ⨅ v : {v // v ∈ lat α t ∧ v ≠ 0}, len v.1

/-- Badly approximable: irrational, and `|qα - p| ≥ c/q` for all `p` and `q ≥ 1`. -/
def BadlyApproximable (α : ℝ) : Prop :=
  Irrational α ∧ ∃ c > 0, ∀ p q : ℤ, 1 ≤ q → c / q ≤ |q * α - p|

/-- The matrix of step 1. -/
noncomputable def M (α t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-exp t, exp t * α; 0, exp (-t)]

/-- Step 1: `Λ_t` is the image of `ℤ²` under `M`, whose determinant is `-1`. -/
theorem step1 (α t : ℝ) :
    (M α t).det = -1 ∧ ∀ p q : ℤ,
      (M α t).mulVec ![(p : ℝ), q] = ![(vec α t p q).1, (vec α t p q).2] := by
  refine ⟨?_, fun p q => ?_⟩
  · simp only [M, Matrix.det_fin_two_of]
    rw [neg_mul, ← exp_add]; simp
  · ext i; fin_cases i <;> simp [M, vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Consequence of step 1: the vector of `(p, q)` vanishes only for `(p, q) = 0`. -/
lemma vec_eq_zero {α t : ℝ} {p q : ℤ} (h : vec α t p q = 0) : p = 0 ∧ q = 0 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [vec, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, exp_ne_zero, false_or] at h1 h2
  have hq : q = 0 := by exact_mod_cast h2
  subst hq
  simp at h1
  exact ⟨by exact_mod_cast h1, rfl⟩

lemma len_nonneg (v : ℝ × ℝ) : 0 ≤ len v := Real.sqrt_nonneg _

lemma abs_fst_le_len (v : ℝ × ℝ) : |v.1| ≤ len v := by
  unfold len; rw [← Real.sqrt_sq_eq_abs]; gcongr; nlinarith [sq_nonneg v.2]

lemma abs_snd_le_len (v : ℝ × ℝ) : |v.2| ≤ len v := by
  unfold len; rw [← Real.sqrt_sq_eq_abs]; gcongr; nlinarith [sq_nonneg v.1]

/-- `ε ≤ λ(Λ_t)` says that every nonzero vector of `Λ_t` has length at least `ε`. -/
lemma le_shortest_iff (α t ε : ℝ) :
    ε ≤ shortest α t ↔ ∀ p q : ℤ, (p, q) ≠ (0, 0) → ε ≤ len (vec α t p q) := by
  have ne : Nonempty {v // v ∈ lat α t ∧ v ≠ 0} := by
    refine ⟨⟨vec α t 0 1, ⟨(0, 1), rfl⟩, fun h => ?_⟩⟩
    simpa using (vec_eq_zero h).2
  constructor
  · intro h p q hpq
    have hv : vec α t p q ≠ 0 := fun e => hpq (by rw [(vec_eq_zero e).1, (vec_eq_zero e).2])
    have bdd : BddBelow (Set.range fun v : {v // v ∈ lat α t ∧ v ≠ 0} => len v.1) :=
      ⟨0, by rintro _ ⟨v, rfl⟩; exact len_nonneg _⟩
    exact h.trans (ciInf_le bdd ⟨vec α t p q, ⟨(p, q), rfl⟩, hv⟩)
  · intro h
    refine le_ciInf fun ⟨v, ⟨⟨p, q⟩, hpq⟩, hv⟩ => ?_
    subst hpq
    refine h p q fun e => hv ?_
    simp only [Prod.mk.injEq] at e
    simp [vec, e.1, e.2]

/-- Step 2: if `|qα - p| ≥ c/q` for all `p`, `q ≥ 1`, with `0 < c ≤ 1`, then
`λ(Λ_t) ≥ √c` for all `t ≥ 0`. -/
theorem step2 {α c : ℝ} (_hc0 : 0 < c) (hc1 : c ≤ 1)
    (h : ∀ p q : ℤ, 1 ≤ q → c / q ≤ |q * α - p|) {t : ℝ} (ht : 0 ≤ t) :
    √c ≤ shortest α t := by
  rw [le_shortest_iff]
  intro p q hpq
  set v := vec α t p q
  by_cases hq : q = 0
  · -- `p ≠ 0`, and `|v₁| = e^t |p| ≥ 1 ≥ √c`.
    subst hq
    have hp : p ≠ 0 := fun e => hpq (by simp [e])
    have hp1 : (1 : ℝ) ≤ |(p : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hp
    have he : 1 ≤ exp t := one_le_exp ht
    have : |v.1| = exp t * |(p : ℝ)| := by
      simp [v, vec, abs_mul, abs_of_pos (exp_pos t)]
    calc √c ≤ 1 := Real.sqrt_le_one.mpr hc1
      _ ≤ exp t * |(p : ℝ)| := by nlinarith
      _ ≤ len v := this ▸ abs_fst_le_len v
  · -- `‖v‖² ≥ |v₁||v₂| = |q||qα - p| ≥ c`, with `‖v‖` the larger coordinate.
    have key : c ≤ |(q : ℝ)| * |q * α - p| := by
      rcases lt_or_gt_of_ne hq with hn | hpos
      · have := h (-p) (-q) (by omega)
        have hq' : (0 : ℝ) < ((-q : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < -q)
        rw [div_le_iff₀ hq'] at this
        have e1 : |(q : ℝ)| = ((-q : ℤ) : ℝ) := by
          push_cast; rw [abs_of_neg (by exact_mod_cast hn)]
        have e2 : |((-q : ℤ) : ℝ) * α - ((-p : ℤ) : ℝ)| = |q * α - p| := by
          push_cast; rw [← abs_neg]; ring_nf
        rw [e1]; nlinarith [e2]
      · have hq' : (0 : ℝ) < q := by exact_mod_cast hpos
        have := h p q (by omega)
        rw [div_le_iff₀ hq'] at this
        rw [abs_of_pos hq']; linarith
    have prod : |v.1| * |v.2| = |(q : ℝ)| * |q * α - p| := by
      simp only [v, vec, abs_mul, abs_of_pos (exp_pos _)]
      have : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
      calc exp t * |q * α - p| * (exp (-t) * |(q : ℝ)|)
          = (exp t * exp (-t)) * (|(q : ℝ)| * |q * α - p|) := by ring
        _ = _ := by rw [this, one_mul]
    set m := max |v.1| |v.2|
    have hm : c ≤ m ^ 2 := by
      have a1 : |v.1| ≤ m := le_max_left _ _
      have a2 : |v.2| ≤ m := le_max_right _ _
      nlinarith [abs_nonneg v.1, abs_nonneg v.2]
    have hlen : m ≤ len v := max_le (abs_fst_le_len v) (abs_snd_le_len v)
    calc √c ≤ √(m ^ 2) := Real.sqrt_le_sqrt hm
      _ = m := Real.sqrt_sq (le_max_of_le_left (abs_nonneg _))
      _ ≤ len v := hlen

/-- Step 3: if `λ(Λ_t) ≥ ε > 0` for all `t ≥ 0`, then `α` is badly approximable. -/
theorem step3 {α ε : ℝ} (hε : 0 < ε) (h : ∀ t, 0 ≤ t → ε ≤ shortest α t) :
    BadlyApproximable α := by
  -- We may suppose `ε ≤ 1`.
  set ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε one_pos
  have h' : ∀ t, 0 ≤ t → ∀ p q : ℤ, (p, q) ≠ (0, 0) → ε' ≤ len (vec α t p q) :=
    fun t ht => (le_shortest_iff α t ε').1 ((min_le_left _ _).trans (h t ht))
  refine ⟨?_, ?_⟩
  · -- If `α = p/q`, the vector of `(p, q)` is `(0, e^{-t} q)`, which becomes short.
    rintro ⟨r, hr⟩
    set q : ℤ := (r.den : ℤ)
    have hq : (0 : ℝ) < q := by simp [q, r.den_pos]
    have hzero : (q : ℝ) * α - r.num = 0 := by
      rw [← hr, Rat.cast_def]; field_simp; simp [q]
    set t := log (2 * q / ε')
    have h2 : 1 ≤ 2 * (q : ℝ) / ε' := by
      rw [le_div_iff₀ hε']
      have : (1 : ℝ) ≤ q := by simp [q]; exact_mod_cast r.den_pos
      have := min_le_right ε 1
      linarith
    have ht : 0 ≤ t := log_nonneg h2
    have := h' t ht r.num q (by simp [q, r.den_ne_zero])
    have hv : vec α t r.num q = (0, ε' / 2) := by
      simp only [vec, hzero, mul_zero, Prod.mk.injEq, true_and, t]
      rw [exp_neg, exp_log (by positivity)]; field_simp
    rw [hv, len] at this
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at this
    rw [Real.sqrt_sq (by positivity)] at this
    linarith
  · -- With `η = ε/2 < ε/√2`, choose `t` with `e^{-t} q = η`.
    set η := ε' / 2
    have hη : 0 < η := by positivity
    have hεη : ε' = 2 * η := by simp only [η]; ring
    refine ⟨η ^ 2, by positivity, fun p q hq => ?_⟩
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : (0 : ℤ) < q)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hηq : η < q := by
      have := min_le_right ε 1; simp only [η]; linarith
    set t := log (q / η)
    have ht : 0 ≤ t := log_nonneg (by rw [le_div_iff₀ hη]; linarith)
    have het : exp t = q / η := exp_log (by positivity)
    have hv2 : (vec α t p q).2 = η := by
      simp only [vec, exp_neg, het]; field_simp
    have hlen := h' t ht p q (fun e => by simp at e; omega)
    -- If `|v₁| < η`, then `|v| < √2 η < ε`.
    have hv1 : η ≤ |(vec α t p q).1| := by
      by_contra hlt
      push Not at hlt
      have : len (vec α t p q) ^ 2 < ε' ^ 2 := by
        rw [len, Real.sq_sqrt (by positivity), hv2]
        have := sq_abs (vec α t p q).1
        nlinarith [abs_nonneg (vec α t p q).1, abs_lt.1 hlt]
      nlinarith [len_nonneg (vec α t p q)]
    have e1 : |(vec α t p q).1| = q / η * |q * α - p| := by
      simp [vec, abs_mul, het, abs_of_pos (div_pos hq0 hη)]
    rw [e1] at hv1
    rw [div_le_iff₀ hq0]
    rw [div_mul_eq_mul_div, le_div_iff₀ hη] at hv1
    nlinarith

/-- geo.lattice.dani.proof. Dani's correspondence: `α` is badly approximable if and only if
there is `ε > 0` with `λ(Λ_t) ≥ ε` for all `t ≥ 0`. -/
theorem certificate (α : ℝ) :
    BadlyApproximable α ↔ ∃ ε > 0, ∀ t, 0 ≤ t → ε ≤ shortest α t := by
  constructor
  · rintro ⟨-, c, hc, h⟩
    -- Shrink `c` to at most `1`.
    refine ⟨√(min c 1), Real.sqrt_pos.2 (lt_min hc one_pos), fun t ht => ?_⟩
    refine step2 (lt_min hc one_pos) (min_le_right _ _) (fun p q hq => ?_) ht
    exact (div_le_div_of_nonneg_right (min_le_left _ _) (by exact_mod_cast (by omega : (0:ℤ) ≤ q))).trans
      (h p q hq)
  · rintro ⟨ε, hε, h⟩
    exact step3 hε h

end Arche.Lessons.DynamicsTwo.Dani

end
