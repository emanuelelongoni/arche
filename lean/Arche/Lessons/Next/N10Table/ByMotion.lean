import Arche.Lessons.Conics.Focal
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Every equation of degree two is a conic or almost nothing

Certificate for `geo.table.by-motion.proof`: a basis of eigenvectors removes the term with `xy`, a shift
removes terms of degree one, and the signs of the coefficients decide the kind.
-/

namespace Arche.Lessons.Next.N10Table.ByMotion

open Arche.Lessons.Conics.Focal (Plane ellipse hyperbola parabola)

/-- A line, given by a point and a direction. -/
def IsLine (S : Set Plane) : Prop := ∃ p u : Plane, u ≠ 0 ∧ S = {X | ∃ t : ℝ, X = p + t • u}

/-- The list of the statement. -/
def Listed (S : Set Plane) : Prop :=
  (∃ a b : ℝ, 0 < b ∧ b ≤ a ∧ S = ellipse a b) ∨ (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ S = hyperbola a b) ∨
  (∃ p : ℝ, 0 < p ∧ S = parabola p) ∨ S = ∅ ∨ (∃ P, S = {P}) ∨ IsLine S ∨
  ∃ L₁ L₂, IsLine L₁ ∧ IsLine L₂ ∧ L₁ ≠ L₂ ∧ S = L₁ ∪ L₂

/-- After a map that keeps distances the set of zeros of `f` is in the list. -/
def Good (f : ℝ → ℝ → ℝ) : Prop := ∃ g : Plane ≃ᵢ Plane, Listed {X | f (g X 0) (g X 1) = 0}

/-! ### The maps that are used -/

/-- A shift. -/
noncomputable def shift (u v : ℝ) : Plane ≃ᵢ Plane := IsometryEquiv.addRight !₂[u, v]

lemma shift_apply (u v : ℝ) (X : Plane) : shift u v X 0 = X 0 + u ∧ shift u v X 1 = X 1 + v := by
  simp [shift]

/-- The exchange of the coordinates. -/
noncomputable def swap : Plane ≃ᵢ Plane :=
  IsometryEquiv.mk' (fun X => !₂[X 1, X 0]) (fun X => !₂[X 1, X 0])
    (fun X => by ext i; fin_cases i <;> simp)
    (Isometry.of_dist_eq fun X Y => by simp [EuclideanSpace.dist_eq, add_comm])

lemma swap_apply (X : Plane) : swap X 0 = X 1 ∧ swap X 1 = X 0 := ⟨rfl, rfl⟩

/-- `-x` in place of `x`. -/
noncomputable def flip : Plane ≃ᵢ Plane :=
  IsometryEquiv.mk' (fun X => !₂[-X 0, X 1]) (fun X => !₂[-X 0, X 1])
    (fun X => by ext i; fin_cases i <;> simp)
    (Isometry.of_dist_eq fun X Y => by 
      simp only [EuclideanSpace.dist_eq, Real.dist_eq, Fin.sum_univ_two, sq_abs]
      congr 1; simp; ring)

lemma flip_apply (X : Plane) : flip X 0 = -X 0 ∧ flip X 1 = X 1 := ⟨rfl, rfl⟩

/-- Maps can be done one after the other. -/
lemma Good.of {f k : ℝ → ℝ → ℝ} (h : Plane ≃ᵢ Plane) (e : ∀ X, f (h X 0) (h X 1) = k (X 0) (X 1))
    (hk : Good k) : Good f := by
  obtain ⟨g, hg⟩ := hk
  refine ⟨g.trans h, ?_⟩
  have : {X | f (g.trans h X 0) (g.trans h X 1) = 0} = {X | k (g X 0) (g X 1) = 0} := by
    ext X; simp only [Set.mem_ofPred_eq, IsometryEquiv.trans_apply, e]
  rw [this]; exact hg

lemma Good.now {f : ℝ → ℝ → ℝ} {S : Set Plane} (h : ∀ X : Plane, f (X 0) (X 1) = 0 ↔ X ∈ S) (hS : Listed S) :
    Good f := by
  refine ⟨IsometryEquiv.refl _, ?_⟩
  have : {X : Plane | f (IsometryEquiv.refl _ X 0) (IsometryEquiv.refl _ X 1) = 0} = S := by ext X; exact h X
  rw [this]; exact hS

/-- An equation of degree one gives a line. -/
lemma isLine_eq {α β γ : ℝ} (h : α ≠ 0 ∨ β ≠ 0) : IsLine {X | α * X 0 + β * X 1 = γ} := by
  have d : α ^ 2 + β ^ 2 ≠ 0 := by rcases h with h | h <;> positivity
  refine ⟨!₂[α * γ / (α ^ 2 + β ^ 2), β * γ / (α ^ 2 + β ^ 2)], !₂[-β, α], fun e => ?_, ?_⟩
  · have e0 := congrArg (fun X : Plane => X 0) e
    have e1 := congrArg (fun X : Plane => X 1) e
    simp at e0 e1
    exact h.elim (· e1) (· e0)
  · ext X
    constructor
    · intro hX
      have hX' : α * X 0 + β * X 1 = γ := hX
      refine ⟨(α * X 1 - β * X 0) / (α ^ 2 + β ^ 2), ?_⟩
      ext i; fin_cases i <;> simp <;> field_simp <;> rw [← hX'] <;> ring
    · rintro ⟨t, rfl⟩
      change α * _ + β * _ = γ
      simp; field_simp; ring

/-! ### Step 1 -/

/-- Step 1, the part of degree two: an orthonormal basis of eigenvectors of the symmetric matrix. -/
theorem step_one (A B C : ℝ) : ∃ (g : Plane ≃ₗᵢ[ℝ] Plane) (l μ : ℝ), ∀ X : Plane,
    A * g X 0 ^ 2 + B * (g X 0 * g X 1) + C * g X 1 ^ 2 = l * X 0 ^ 2 + μ * X 1 ^ 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![A, B / 2; B / 2, C]
  have hM : M.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  let b := hM.eigenvectorBasis
  have ev (j : Fin 2) : M.mulVec (b j) = hM.eigenvalues j • (b j : Fin 2 → ℝ) := hM.mulVec_eigenvectorBasis j
  refine ⟨b.repr.symm, hM.eigenvalues 0, hM.eigenvalues 1, fun X => ?_⟩
  have on (i j : Fin 2) : b i 0 * b j 0 + b i 1 * b j 1 = if i = j then 1 else 0 := by
    have := orthonormal_iff_ite.1 b.orthonormal i j
    rw [← this, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have e : b.repr.symm X = X 0 • b 0 + X 1 • b 1 := by
    rw [← OrthonormalBasis.sum_repr_symm, Fin.sum_univ_two]
  rw [e]
  have h00 := congrFun (ev 0) 0
  have h01 := congrFun (ev 0) 1
  have h10 := congrFun (ev 1) 0
  have h11 := congrFun (ev 1) 1
  simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h00 h01 h10 h11
  have o0 := on 0 0
  have o1 := on 1 1
  have o := on 0 1
  simp at o0 o1 o
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  generalize hM.eigenvalues 0 = l at *
  generalize hM.eigenvalues 1 = μ at *
  generalize b 0 0 = x at *
  generalize b 0 1 = y at *
  generalize b 1 0 = z at *
  generalize b 1 1 = w at *
  linear_combination X 0 ^ 2 * (x * h00 + y * h01 + l * o0) + X 1 ^ 2 * (z * h10 + w * h11 + μ * o1)
    + 2 * X 0 * X 1 * (z * h00 + w * h01 + l * o)

/-! ### Steps 2 and 3 -/

/-- Step 2: both numbers are positive. -/
theorem to_ellipse {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : ∃ a b : ℝ, 0 < b ∧ b ≤ a ∧
    ∃ g : Plane ≃ᵢ Plane, {X | g X 0 ^ 2 / A + g X 1 ^ 2 / B = 1} = ellipse a b := by
  have sA := Real.sq_sqrt hA.le
  have sB := Real.sq_sqrt hB.le
  rcases le_total B A with h | h
  · refine ⟨√A, √B, Real.sqrt_pos.2 hB, Real.sqrt_le_sqrt h, IsometryEquiv.refl _, ?_⟩
    ext X; simp only [ellipse, sA, sB]; rfl
  · refine ⟨√B, √A, Real.sqrt_pos.2 hA, Real.sqrt_le_sqrt h, swap, ?_⟩
    ext X
    simp only [ellipse, sA, sB, (swap_apply X).1, (swap_apply X).2, Set.mem_ofPred_eq, add_comm]

/-- Step 2: one of the numbers is negative. -/
theorem to_hyperbola {A B : ℝ} (h : A * B < 0) : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∃ g : Plane ≃ᵢ Plane, {X | g X 0 ^ 2 / A + g X 1 ^ 2 / B = 1} = hyperbola a b := by
  rcases mul_neg_iff.1 h with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · have sA := Real.sq_sqrt hA.le
    have sB := Real.sq_sqrt (neg_pos.2 hB).le
    refine ⟨√A, √(-B), Real.sqrt_pos.2 hA, Real.sqrt_pos.2 (neg_pos.2 hB), IsometryEquiv.refl _, ?_⟩
    ext X
    simp only [hyperbola, sA, sB, div_neg, sub_neg_eq_add]; rfl
  · have sA := Real.sq_sqrt (neg_pos.2 hA).le
    have sB := Real.sq_sqrt hB.le
    refine ⟨√B, √(-A), Real.sqrt_pos.2 hB, Real.sqrt_pos.2 (neg_pos.2 hA), swap, ?_⟩
    ext X
    simp only [hyperbola, sA, sB, div_neg, sub_neg_eq_add, (swap_apply X).1, (swap_apply X).2,
      Set.mem_ofPred_eq, add_comm]

lemma good_of_set {f : ℝ → ℝ → ℝ} {k : ℝ → ℝ → Prop} (hf : ∀ x y, f x y = 0 ↔ k x y) {S : Set Plane}
    (g : Plane ≃ᵢ Plane) (h : {X | k (g X 0) (g X 1)} = S) (hS : Listed S) : Good f :=
  ⟨g, by simp only [hf, h]; exact hS⟩

/-- Step 2. -/
theorem step_two {l μ : ℝ} (hl : l ≠ 0) (hμ : μ ≠ 0) (p q r : ℝ) :
    Good fun x y => l * x ^ 2 + μ * y ^ 2 + p * x + q * y + r := by
  -- the shift
  obtain ⟨t, ht⟩ : ∃ t, t = p ^ 2 / (4 * l) + q ^ 2 / (4 * μ) - r := ⟨_, rfl⟩
  refine Good.of (k := fun x y => l * x ^ 2 + μ * y ^ 2 - t) (shift (-(p / (2 * l))) (-(q / (2 * μ))))
    (fun X => ?_) ?_
  · rw [(shift_apply _ _ X).1, (shift_apply _ _ X).2, ht]; field_simp; ring
  by_cases t0 : t = 0
  · subst t0
    rcases lt_or_gt_of_ne (mul_ne_zero hl hμ) with s | s
    · -- different signs: two lines through `0`
      have hk : 0 < -(μ / l) := by
        have : μ / l < 0 := by rw [div_neg_iff]; rcases mul_neg_iff.1 s with s | s <;> tauto
        linarith
      have kk := Real.sq_sqrt hk.le
      have k0 := Real.sqrt_pos.2 hk
      set k := √(-(μ / l))
      refine Good.now (S := {X | 1 * X 0 + -k * X 1 = 0} ∪ {X | 1 * X 0 + k * X 1 = 0}) (fun X => ?_) ?_
      · have : l * X 0 ^ 2 + μ * X 1 ^ 2 - 0 = l * ((1 * X 0 + -k * X 1) * (1 * X 0 + k * X 1)) := by
          have e : (1 * X 0 + -k * X 1) * (1 * X 0 + k * X 1) = X 0 ^ 2 - k ^ 2 * X 1 ^ 2 := by ring
          rw [e, kk]; field_simp; ring
        simp only [this, mul_eq_zero, hl, false_or]; rfl
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, isLine_eq (Or.inl one_ne_zero),
          isLine_eq (Or.inl one_ne_zero), fun e => ?_, rfl⟩)))))
        have m : (!₂[k, 1] : Plane) ∈ {X : Plane | 1 * X 0 + -k * X 1 = 0} := by
          change _ = _; simp
        rw [e] at m
        have m' : 1 * k + k * 1 = 0 := m
        linarith
    · -- equal signs: one point
      refine Good.now (S := {0}) (fun X => ?_) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)))))
      rw [Set.mem_singleton_iff]
      constructor
      · intro h
        have h' : l * μ * X 0 ^ 2 + μ ^ 2 * X 1 ^ 2 = 0 := by linear_combination μ * h
        have a0 : 0 ≤ l * μ * X 0 ^ 2 := by positivity
        have a1 : 0 ≤ μ ^ 2 * X 1 ^ 2 := by positivity
        have z0 : l * μ * X 0 ^ 2 = 0 := by linarith
        have z1 : μ ^ 2 * X 1 ^ 2 = 0 := by linarith
        ext i; fin_cases i
        · simpa [hl, hμ] using z0
        · simpa [hμ] using z1
      · rintro rfl; simp
  · -- `x²/A + y²/B = 1`
    have form (x y : ℝ) : l * x ^ 2 + μ * y ^ 2 - t = 0 ↔ x ^ 2 / (t / l) + y ^ 2 / (t / μ) = 1 := by
      field_simp; constructor <;> intro h <;> linarith
    have nA : t / l ≠ 0 := div_ne_zero t0 hl
    have nB : t / μ ≠ 0 := div_ne_zero t0 hμ
    by_cases s : t / l * (t / μ) < 0
    · obtain ⟨a, b, ha, hb, g, hg⟩ := to_hyperbola s
      exact good_of_set form g hg (Or.inr (Or.inl ⟨a, b, ha, hb, rfl⟩))
    · have s' : 0 < t / l * (t / μ) := lt_of_le_of_ne (not_lt.1 s) (mul_ne_zero nA nB).symm
      rcases mul_pos_iff.1 s' with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · obtain ⟨a, b, hb, hab, g, hg⟩ := to_ellipse hA hB
        exact good_of_set form g hg (Or.inl ⟨a, b, hb, hab, rfl⟩)
      · refine Good.now (S := ∅) (fun X => ?_) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        rw [form]
        have a0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg (X 0)) hA.le
        have a1 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg (X 1)) hB.le
        exact ⟨fun h => by linarith, fun h => h.elim⟩

/-- Step 3, for `λ = 0`. -/
theorem step_three {μ : ℝ} (hμ : μ ≠ 0) (p q r : ℝ) : Good fun x y => μ * y ^ 2 + p * x + q * y + r := by
  -- a shift of `y`
  obtain ⟨r', hr⟩ : ∃ r', r' = r - q ^ 2 / (4 * μ) := ⟨_, rfl⟩
  refine Good.of (k := fun x y => μ * y ^ 2 + p * x + r') (shift 0 (-(q / (2 * μ)))) (fun X => ?_) ?_
  · rw [(shift_apply _ _ X).1, (shift_apply _ _ X).2, hr]; field_simp; ring
  by_cases hp : p = 0
  · subst hp
    have form (x y : ℝ) : μ * y ^ 2 + 0 * x + r' = 0 ↔ y ^ 2 = -(r' / μ) := by
      field_simp; constructor <;> intro h <;> linarith
    rcases lt_trichotomy (-(r' / μ)) 0 with h | h | h
    · refine Good.now (S := ∅) (fun X => ?_) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      rw [form]
      exact ⟨fun e => by have := sq_nonneg (X 1); linarith, fun h => h.elim⟩
    · refine Good.now (S := {X | 0 * X 0 + 1 * X 1 = 0}) (fun X => ?_)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (isLine_eq (Or.inr one_ne_zero))))))))
      rw [form, h, pow_eq_zero_iff two_ne_zero]
      change _ ↔ 0 * X 0 + 1 * X 1 = 0
      rw [zero_mul, zero_add, one_mul]
    · have kk := Real.sq_sqrt h.le
      have k0 := Real.sqrt_pos.2 h
      set k := √(-(r' / μ))
      refine Good.now (S := {X | 0 * X 0 + 1 * X 1 = k} ∪ {X | 0 * X 0 + 1 * X 1 = -k}) (fun X => ?_)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, isLine_eq (Or.inr one_ne_zero),
          isLine_eq (Or.inr one_ne_zero), fun e => ?_, rfl⟩))))))
      · rw [form, ← kk, sq_eq_sq_iff_eq_or_eq_neg]
        change _ ↔ 0 * X 0 + 1 * X 1 = k ∨ 0 * X 0 + 1 * X 1 = -k
        rw [zero_mul, zero_add, one_mul]
      · have m : (!₂[0, k] : Plane) ∈ {X : Plane | 0 * X 0 + 1 * X 1 = k} := by change _ = _; simp
        rw [e] at m
        have m' : 0 * 0 + 1 * k = -k := m
        linarith
  · -- a shift of `x`
    refine Good.of (k := fun x y => μ * y ^ 2 + p * x) (shift (-(r' / p)) 0) (fun X => ?_) ?_
    · rw [(shift_apply _ _ X).1, (shift_apply _ _ X).2]; field_simp; ring
    have key {p : ℝ} (h : 0 < -(p / μ)) : Good fun x y => μ * y ^ 2 + p * x := by
      refine Good.now (S := parabola (-(p / μ) / 4)) (fun X => ?_)
        (Or.inr (Or.inr (Or.inl ⟨_, by positivity, rfl⟩)))
      change _ ↔ X 1 ^ 2 = 4 * (-(p / μ) / 4) * X 0
      field_simp; constructor <;> intro h <;> linarith
    rcases lt_or_gt_of_ne (div_ne_zero hp hμ) with h | h
    · exact key (by linarith)
    · refine Good.of (k := fun x y => μ * y ^ 2 + -p * x) flip (fun X => ?_) (key (by rw [neg_div]; linarith))
      rw [(flip_apply X).1, (flip_apply X).2]; ring

/-! ### Polynomials -/

open MvPolynomial in
/-- A polynomial of degree two in two variables, written with its coefficients. -/
theorem coefficients (f : MvPolynomial (Fin 2) ℝ) (hf : f.totalDegree = 2) :
    ∃ A B C p q r : ℝ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧ ∀ x : Fin 2 → ℝ,
      eval x f = A * x 0 ^ 2 + B * (x 0 * x 1) + C * x 1 ^ 2 + p * x 0 + q * x 1 + r := by
  let e (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
  have e0 (i j) : e i j 0 = i := by simp [e]
  have e1 (i j) : e i j 1 = j := by simp [e]
  have he (d : Fin 2 →₀ ℕ) : d = e (d 0) (d 1) := by
    ext i; fin_cases i
    · exact (e0 _ _).symm
    · exact (e1 _ _).symm
  have deg (d : Fin 2 →₀ ℕ) : (d.sum fun _ k => k) = d 0 + d 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  let T : Finset (Fin 2 →₀ ℕ) := {e 2 0, e 1 1, e 0 2, e 1 0, e 0 1, e 0 0}
  have sub : f.support ⊆ T := by
    intro d hd
    have h := le_totalDegree hd
    rw [deg, hf] at h
    have small (i j : ℕ) (h : i + j ≤ 2) :
        (i, j) ∈ ({(2, 0), (1, 1), (0, 2), (1, 0), (0, 1), (0, 0)} : Finset (ℕ × ℕ)) := by
      have hi : i ≤ 2 := by omega
      have hj : j ≤ 2 := by omega
      interval_cases i <;> interval_cases j <;> first | decide | omega
    have := small _ _ h
    rw [he d]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this
    simp only [T, Finset.mem_insert, Finset.mem_singleton]
    rcases this with h | h | h | h | h | h <;> rw [h.1, h.2] <;> simp
  have ne {i j k l : ℕ} (h : ¬ (i = k ∧ j = l)) : e i j ≠ e k l := fun E =>
    h ⟨by rw [← e0 i j, E, e0], by rw [← e1 i j, E, e1]⟩
  refine ⟨f.coeff (e 2 0), f.coeff (e 1 1), f.coeff (e 0 2), f.coeff (e 1 0), f.coeff (e 0 1),
    f.coeff (e 0 0), ?_, fun x => ?_⟩
  · by_contra! h
    obtain ⟨h1, h2, h3⟩ := h
    have : f.totalDegree ≤ 1 := by
      refine Finset.sup_le fun d hd => ?_
      have hT := sub hd
      rw [deg]
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hT
      rw [mem_support_iff] at hd
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hd h1).elim
      · exact (hd h2).elim
      · exact (hd h3).elim
      all_goals simp [e0, e1]
    omega
  · rw [eval_eq', Finset.sum_subset sub fun d _ hd => by rw [notMem_support_iff.1 hd, zero_mul]]
    simp only [T]
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_singleton]
    · simp only [Fin.prod_univ_two, e0, e1]; ring
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      simp [ne]

/-- `geo.table.by-motion.proof`. -/
theorem by_motion (f : MvPolynomial (Fin 2) ℝ) (hf : f.totalDegree = 2) :
    ∃ g : Plane → Plane, Isometry g ∧
      ((∃ a b : ℝ, 0 < b ∧ b ≤ a ∧ {X | MvPolynomial.eval (g X) f = 0} = ellipse a b) ∨
        (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ {X | MvPolynomial.eval (g X) f = 0} = hyperbola a b) ∨
        (∃ p : ℝ, 0 < p ∧ {X | MvPolynomial.eval (g X) f = 0} = parabola p) ∨
        {X | MvPolynomial.eval (g X) f = 0} = ∅ ∨ (∃ P, {X | MvPolynomial.eval (g X) f = 0} = {P}) ∨
        IsLine {X | MvPolynomial.eval (g X) f = 0} ∨
        ∃ L₁ L₂, IsLine L₁ ∧ IsLine L₂ ∧ L₁ ≠ L₂ ∧ {X | MvPolynomial.eval (g X) f = 0} = L₁ ∪ L₂) := by
  obtain ⟨A, B, C, p, q, r, ne, hF⟩ := coefficients f hf
  suffices h : Good fun x y => A * x ^ 2 + B * (x * y) + C * y ^ 2 + p * x + q * y + r by
    obtain ⟨g, hg⟩ := h
    refine ⟨g, g.isometry, ?_⟩
    simp only [hF]; exact hg
  -- Step 1
  obtain ⟨g, l, μ, hg⟩ := step_one A B C
  have lin (X : Plane) (i : Fin 2) : g X i = X 0 * g !₂[1, 0] i + X 1 * g !₂[0, 1] i := by
    have e : X = X 0 • !₂[1, 0] + X 1 • !₂[0, 1] := by ext i; fin_cases i <;> simp
    nth_rewrite 1 [e]
    simp
  have nz : l ≠ 0 ∨ μ ≠ 0 := by
    by_contra! h
    obtain ⟨rfl, rfl⟩ := h
    have zero (Y : Plane) : A * Y 0 ^ 2 + B * (Y 0 * Y 1) + C * Y 1 ^ 2 = 0 := by
      have := hg (g.symm Y)
      rw [g.apply_symm_apply] at this
      linarith
    have h1 := zero !₂[1, 0]
    have h2 := zero !₂[0, 1]
    have h3 := zero !₂[1, 1]
    simp at h1 h2 h3
    rw [h1, h2] at h3
    simp at h3
    tauto
  refine Good.of (k := fun x y => l * x ^ 2 + μ * y ^ 2 + (p * g !₂[1, 0] 0 + q * g !₂[1, 0] 1) * x +
    (p * g !₂[0, 1] 0 + q * g !₂[0, 1] 1) * y + r) g.toIsometryEquiv (fun X => ?_) ?_
  · change A * g X 0 ^ 2 + B * (g X 0 * g X 1) + C * g X 1 ^ 2 + p * g X 0 + q * g X 1 + r = _
    rw [hg, lin X 0, lin X 1]; ring
  -- Steps 2 and 3
  by_cases hl : l = 0
  · subst hl
    simp only [zero_mul, zero_add]
    exact step_three (nz.resolve_left (· rfl)) _ _ _
  by_cases hμ : μ = 0
  · subst hμ
    refine Good.of (k := fun x y => l * y ^ 2 + (p * g !₂[0, 1] 0 + q * g !₂[0, 1] 1) * x +
      (p * g !₂[1, 0] 0 + q * g !₂[1, 0] 1) * y + r) swap (fun X => ?_) (step_three hl _ _ _)
    rw [(swap_apply X).1, (swap_apply X).2]; ring
  · exact step_two hl hμ _ _ _

end Arche.Lessons.Next.N10Table.ByMotion
