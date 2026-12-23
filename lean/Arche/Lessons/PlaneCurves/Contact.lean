import Arche.Lessons.PlaneCurves.Basic
import Arche.Lessons.PlaneCurves.Local
import Mathlib.RingTheory.MvPolynomial.Ideal

namespace Arche.Lessons.PlaneCurves.Contact

open MvPolynomial Basic

variable {k : Type*} [Field k]

/-- The polynomial ideal `(x^a, y^b)`. -/
noncomputable def boxIdeal (k : Type*) [Field k] (a b : ℕ) : Ideal (Aff k) :=
  Ideal.span {X 0 ^ a, X 1 ^ b}

/-- The exponent of `x^i y^j`. -/
noncomputable def ex (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

lemma monomial_ex (i j : ℕ) (c : k) : monomial (ex i j) c = C c * (X 0 ^ i * X 1 ^ j) := by
  rw [ex, ← mul_one c, ← C_mul_monomial, mul_one, ← one_mul (1 : k), ← monomial_mul_monomial, X_pow_eq_monomial,
    X_pow_eq_monomial]

@[simp] lemma ex_zero (i j : ℕ) : ex i j 0 = i := by simp [ex]
@[simp] lemma ex_one (i j : ℕ) : ex i j 1 = j := by simp [ex]

lemma eq_ex (s : Fin 2 →₀ ℕ) : s = ex (s 0) (s 1) := by
  ext l; fin_cases l <;> simp

/-- A polynomial lies in `(x^a, y^b)` if each of its monomials is divisible by `x^a` or `y^b`. -/
lemma mem_boxIdeal {a b : ℕ} {f : Aff k} :
    f ∈ boxIdeal k a b ↔ ∀ s ∈ f.support, a ≤ s 0 ∨ b ≤ s 1 := by
  have h : ({X 0 ^ a, X 1 ^ b} : Set (Aff k)) =
      (fun s => monomial s (1 : k)) '' {Finsupp.single 0 a, Finsupp.single 1 b} := by
    rw [Set.image_pair, X_pow_eq_monomial, X_pow_eq_monomial]
  rw [boxIdeal, h, mem_ideal_span_monomial_image]
  simp

/-- A polynomial that is not zero at the origin is invertible modulo `(x^a, y^b)`. -/
lemma unit_mod (a b : ℕ) {s : Aff k} (hs : eval 0 s ≠ 0) : ∃ t, s * t - 1 ∈ boxIdeal k a b := by
  set c := eval (0 : Fin 2 → k) s with hc
  have hx : (X 0 : Aff k) ∈ (boxIdeal k a b).radical :=
    ⟨a, Ideal.subset_span (by simp)⟩
  have hy : (X 1 : Aff k) ∈ (boxIdeal k a b).radical :=
    ⟨b, Ideal.subset_span (by simp)⟩
  have hn : ∀ f : Aff k, f - C (eval 0 f) ∈ (boxIdeal k a b).radical := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq =>
      have : p + q - C (eval (0 : Fin 2 → k) (p + q)) = (p - C (eval 0 p)) + (q - C (eval 0 q)) := by
        simp only [map_add]; ring
      rw [this]; exact Ideal.add_mem _ hp hq
    | mul_X p i _ =>
      simp only [map_mul, eval_X, Pi.zero_apply, mul_zero, map_zero, sub_zero]
      refine Ideal.mul_mem_left _ _ ?_
      fin_cases i
      · exact hx
      · exact hy
  obtain ⟨n, h⟩ := hn s
  rw [← hc] at h
  have hu : IsUnit (Ideal.Quotient.mk (boxIdeal k a b) s) := by
    have h1 : IsNilpotent (Ideal.Quotient.mk (boxIdeal k a b) (s - C c)) :=
      ⟨n, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 h⟩
    have h2 : IsUnit (Ideal.Quotient.mk (boxIdeal k a b) (C c)) :=
      ((isUnit_iff_ne_zero.2 hs).map C).map _
    have := h1.isUnit_add_right_of_commute h2 (Commute.all _ _)
    rwa [← map_add, sub_add_cancel] at this
  obtain ⟨t, ht⟩ := hu.exists_right_inv
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
  refine ⟨t, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ht, map_one, sub_self]

/-- The quotient `𝒪_P / (x^a, y^b)` at the origin. -/
abbrev Q (k : Type*) [Field k] (a b : ℕ) := Loc (0 : Fin 2 → k) ⧸ locIdeal (X 0 ^ a) (X 1 ^ b) 0

/-- The class of a polynomial. -/
noncomputable def cl (a b : ℕ) : Aff k →ₐ[k] Q k a b :=
  (Ideal.Quotient.mkₐ k _).comp (IsScalarTower.toAlgHom k (Aff k) (Loc 0))

lemma cl_eq_zero {a b : ℕ} {f : Aff k} : cl a b f = 0 ↔ f ∈ boxIdeal k a b := by
  change Ideal.Quotient.mk _ (toLoc 0 f) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, locIdeal_eq_map, toLoc_mem_map]
  refine ⟨fun ⟨s, hs, h⟩ => ?_, fun h => ⟨1, by simp, by rw [one_mul]; exact h⟩⟩
  obtain ⟨t, ht⟩ := unit_mod a b hs
  have : f = t * (s * f) - f * (s * t - 1) := by ring
  rw [this]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ ht)

lemma cl_surjective (a b : ℕ) : Function.Surjective (cl (k := k) a b) := by
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨f, s, rfl⟩ := IsLocalization.exists_mk'_eq (ptIdeal (0 : Fin 2 → k)).primeCompl x
  have hs : eval 0 (s : Aff k) ≠ 0 := s.2
  obtain ⟨t, ht⟩ := unit_mod a b hs
  refine ⟨f * t, ?_⟩
  have hu : IsUnit (cl a b (s : Aff k)) := (isUnit_toLoc.2 hs).map (Ideal.Quotient.mk _)
  apply hu.mul_left_cancel
  have e : cl a b (s : Aff k) * Ideal.Quotient.mk _ (IsLocalization.mk' (Loc 0) f s) = cl a b f := by
    change Ideal.Quotient.mk _ (toLoc 0 s) * _ = Ideal.Quotient.mk _ (toLoc 0 f)
    rw [← map_mul, mul_comm, IsLocalization.mk'_spec]
  rw [e, ← map_mul, ← sub_eq_zero, ← map_sub, cl_eq_zero]
  have : (s : Aff k) * (f * t) - f = f * (s * t - 1) := by ring
  rw [this]
  exact Ideal.mul_mem_left _ _ ht

/-- The monomials `x^i y^j` with `i < a`, `j < b` are a basis of `𝒪_P / (x^a, y^b)`. -/
theorem monomial_basis (a b : ℕ) :
    ∃ B : Module.Basis (Fin a × Fin b) k (Q k a b),
      ∀ n, B n = Ideal.Quotient.mk _ (toLoc 0 (X 0 ^ (n.1 : ℕ) * X 1 ^ (n.2 : ℕ))) := by
  classical
  let v : Fin a × Fin b → Q k a b := fun n => cl a b (X 0 ^ (n.1 : ℕ) * X 1 ^ (n.2 : ℕ))
  have li : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc n
    have h1 : cl a b (∑ n : Fin a × Fin b, monomial (ex n.1 n.2) (c n)) = 0 := by
      rw [← hc, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [monomial_ex, ← smul_eq_C_mul, map_smul]
    rw [cl_eq_zero, mem_boxIdeal] at h1
    by_contra hn
    have h2 := h1 (ex n.1 n.2) (by
      rw [mem_support_iff, coeff_sum, Finset.sum_eq_single n]
      · simpa using hn
      · intro m _ hm
        rw [coeff_monomial, ite_eq_right]
        intro h
        apply hm
        have h0 := DFunLike.congr_fun h 0
        have h1 := DFunLike.congr_fun h 1
        simp only [ex_zero, ex_one] at h0 h1
        exact Prod.ext (Fin.ext h0.symm) (Fin.ext h1.symm)
      · simp)
    simp only [ex_zero, ex_one] at h2
    have := n.1.2; have := n.2.2
    omega
  have sp : ⊤ ≤ Submodule.span k (Set.range v) := by
    rintro x -
    obtain ⟨f, rfl⟩ := cl_surjective a b x
    induction f using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
    | monomial s c =>
      by_cases h : s 0 < a ∧ s 1 < b
      · rw [eq_ex s, monomial_ex, ← smul_eq_C_mul, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨s 0, h.1⟩, ⟨s 1, h.2⟩), rfl⟩)
      · have : cl a b (monomial s c) = 0 := by
          rw [cl_eq_zero, mem_boxIdeal]
          intro t ht
          rw [Finset.mem_singleton.1 (support_monomial_subset ht)]
          omega
        rw [this]; exact Submodule.zero_mem _
  exact ⟨Module.Basis.mk li sp, fun n => by rw [Module.Basis.mk_apply]; rfl⟩

/-- `I_P(x^a, y^b) = a b`. -/
theorem interNum_monomials (a b : ℕ) :
    interNum (X 0 ^ a) (X 1 ^ b) (0 : Fin 2 → k) = a * b := by
  obtain ⟨B, -⟩ := monomial_basis (k := k) a b
  rw [interNum, rank_eq_card_basis B]
  simp

/-! ### The rules at the origin -/

/-- The intersection number at the origin. -/
local notation "I₀" f:max g:max => interNum (f : Aff k) (g : Aff k) (0 : Fin 2 → k)

/-- An invertible factor does not count. -/
lemma mul_unit {f g h : Aff k} (nf : f ≠ 0) (hh : eval 0 h ≠ 0) : I₀ f (g * h) = I₀ f g := by
  rw [Local.interNum_mul nf, Local.interNum_eq_zero.2 (Or.inr hh), add_zero]

lemma pow_right {f g : Aff k} (nf : f ≠ 0) (n : ℕ) : I₀ f (g ^ n) = n * I₀ f g := by
  induction n with
  | zero => rw [pow_zero, Local.interNum_eq_zero.2 (Or.inr (by simp)), Nat.cast_zero, zero_mul]
  | succ n ih => rw [pow_succ, Local.interNum_mul nf, ih, Nat.cast_succ, add_mul, one_mul]

lemma eq_of_add {f g h : Aff k} (b : Aff k) (e : g = h + b * f) : I₀ f g = I₀ f h := by
  simp only [e, Local.interNum_add]

lemma X_ne (i : Fin 2) : (X i : Aff k) ≠ 0 := X_ne_zero i

lemma ne_of_eval {f : Aff k} (v : Fin 2 → k) (h : eval v f ≠ 0) : f ≠ 0 := by
  rintro rfl; simp at h

/-- The cusp `y² = x³`. -/
noncomputable def cusp (k : Type*) [Field k] : Aff k := X 1 ^ 2 - X 0 ^ 3

lemma cusp_ne : cusp k ≠ 0 := ne_of_eval ![0, 1] (by simp [cusp])

lemma y_x : I₀ (X 1) (X 0) = 1 := by
  have := interNum_monomials (k := k) 1 1
  simp only [pow_one, Nat.cast_one, mul_one] at this
  rw [Local.interNum_comm] at this; exact this

/-! ### A cusp and its tangent -/

lemma cusp_tangent : I₀ (cusp k) (X 1) = I₀ (-X 0 ^ 3) (X 1) ∧ I₀ (-X 0 ^ 3) (X 1) = 3 := by
  constructor
  · rw [Local.interNum_comm, Local.interNum_comm (-X 0 ^ 3)]
    exact eq_of_add (X 1) (by rw [cusp]; ring)
  · rw [Local.interNum_comm, show (-X 0 ^ 3 : Aff k) = X 0 ^ 3 * C (-1) by simp]
    rw [show interNum (X 1) (X 0 ^ 3 * C (-1)) (0 : Fin 2 → k) = _ from
      mul_unit (X_ne 1) (by simp), Local.interNum_comm]
    simpa using interNum_monomials (k := k) 3 1

lemma cusp_vertical : I₀ (cusp k) (X 0) = I₀ (X 1 ^ 2) (X 0) ∧ I₀ (X 1 ^ 2) (X 0) = 2 := by
  constructor
  · rw [Local.interNum_comm, Local.interNum_comm (X 1 ^ 2)]
    exact eq_of_add (-X 0 ^ 2) (by rw [cusp]; ring)
  · rw [Local.interNum_comm]
    simpa using interNum_monomials (k := k) 1 2

/-- Every line through the cusp other than the tangent meets it twice there. -/
lemma cusp_line (α β : k) (hα : α ≠ 0) : I₀ (cusp k) (C α * X 0 + C β * X 1) = 2 := by
  set l : Aff k := C α * X 0 + C β * X 1 with hl
  have nl : l ≠ 0 := ne_of_eval ![1, 0] (by simpa [hl] using hα)
  have h1 : I₀ l (cusp k * C (α ^ 3)) = I₀ l (cusp k) := mul_unit nl (by simpa using hα)
  have h2 : I₀ l (cusp k * C (α ^ 3)) = I₀ l (X 1 ^ 2 * (C (α ^ 3) + C (β ^ 3) * X 1)) :=
    eq_of_add (-(l ^ 2 - 3 * l * (C β * X 1) + 3 * (C β * X 1) ^ 2)) (by
      rw [cusp, hl]; simp only [C_pow]; ring)
  have h3 : I₀ l (X 1 ^ 2 * (C (α ^ 3) + C (β ^ 3) * X 1)) = I₀ l (X 1 ^ 2) :=
    mul_unit nl (by simpa using hα)
  have h4 : I₀ (X 1) l = I₀ (X 1) (X 0 * C α) := eq_of_add (C β) (by rw [hl]; ring)
  have h5 : I₀ (X 1) (X 0 * C α) = I₀ (X 1) (X 0) := mul_unit (X_ne 1) (by simpa using hα)
  have h6 := pow_right (g := X 1) nl 2
  rw [Local.interNum_comm, ← h1, h2, h3, h6, Local.interNum_comm, h4, h5, y_x]
  norm_num

/-! ### Two cusps -/

lemma two_cusps :
    I₀ (cusp k) (X 1 ^ 2 - X 0 ^ 5) = I₀ (cusp k) (X 0 ^ 3) ∧
    I₀ (cusp k) (X 0 ^ 3) = 3 * I₀ (X 1 ^ 2) (X 0) ∧
    I₀ (cusp k) (X 1 ^ 2 - X 0 ^ 5) = 6 := by
  have h1 : I₀ (cusp k) (X 1 ^ 2 - X 0 ^ 5) = I₀ (cusp k) (X 0 ^ 3 * (1 - X 0 ^ 2)) :=
    eq_of_add 1 (by rw [cusp]; ring)
  have h2 : I₀ (cusp k) (X 0 ^ 3 * (1 - X 0 ^ 2)) = I₀ (cusp k) (X 0 ^ 3) :=
    mul_unit cusp_ne (by simp)
  have h3 : I₀ (cusp k) (X 0 ^ 3) = 3 * I₀ (cusp k) (X 0) := by
    simpa using pow_right (cusp_ne (k := k)) (g := X 0) 3
  have h4 := cusp_vertical (k := k)
  refine ⟨h1.trans h2, by rw [h3, h4.1], ?_⟩
  rw [h1, h2, h3, h4.1, h4.2]; norm_num

/-! ### A parabola and its circle of curvature -/

/-- The parabola `y = x²`. -/
noncomputable def parabola (k : Type*) [Field k] : Aff k := X 1 - X 0 ^ 2

/-- The circle `x² + y² = 2 r y` with the centre `(0, r)`, which touches the parabola at the
origin. -/
noncomputable def circle (r : k) : Aff k := X 0 ^ 2 + X 1 ^ 2 - C (2 * r) * X 1

lemma parabola_ne : parabola k ≠ 0 := ne_of_eval ![0, 1] (by simp [parabola])

lemma parabola_axis : I₀ (parabola k) (X 1) = I₀ (X 0 ^ 2) (X 1) ∧ I₀ (X 0 ^ 2) (X 1) = 2 := by
  constructor
  · rw [Local.interNum_comm, Local.interNum_comm (X 0 ^ 2)]
    have h1 : I₀ (X 1) (parabola k) = I₀ (X 1) (X 0 ^ 2 * C (-1)) :=
      eq_of_add 1 (by rw [parabola]; simp; ring)
    exact h1.trans (mul_unit (X_ne 1) (by simp))
  · simpa using interNum_monomials (k := k) 2 1

lemma curvature [CharZero k] :
    circle (1 / 2 : k) + parabola k = X 1 ^ 2 ∧
    I₀ (parabola k) (circle (1 / 2)) = I₀ (parabola k) (X 1 ^ 2) ∧
    I₀ (parabola k) (X 1 ^ 2) = 2 * I₀ (X 0 ^ 2) (X 1) ∧
    I₀ (parabola k) (circle (1 / 2)) = 4 := by
  have e : circle (1 / 2 : k) + parabola k = X 1 ^ 2 := by
    rw [circle, parabola, show (2 * (1 / 2) : k) = 1 by norm_num, C_1]; ring
  have h1 : I₀ (parabola k) (circle (1 / 2)) = I₀ (parabola k) (X 1 ^ 2) :=
    eq_of_add (-1) (by rw [← e]; ring)
  have h2 : I₀ (parabola k) (X 1 ^ 2) = 2 * I₀ (parabola k) (X 1) := by
    simpa using pow_right (parabola_ne (k := k)) (g := X 1) 2
  have h3 := parabola_axis (k := k)
  refine ⟨e, h1, by rw [h2, h3.1], ?_⟩
  rw [h1, h2, h3.1, h3.2]; norm_num

/-- The other circles that touch the parabola at the origin have contact of order two only. -/
lemma other_circles [CharZero k] {r : k} (hr : r ≠ 1 / 2) :
    I₀ (parabola k) (circle r) = 2 := by
  have h1 : I₀ (parabola k) (circle r) = I₀ (parabola k) (X 1 * (X 1 + C (1 - 2 * r))) :=
    eq_of_add (-1) (by rw [circle, parabola]; simp only [C_sub, C_1]; ring)
  have h2 : I₀ (parabola k) (X 1 * (X 1 + C (1 - 2 * r))) = I₀ (parabola k) (X 1) :=
    mul_unit parabola_ne (by
      simp only [map_add, eval_X, Pi.zero_apply, eval_C, zero_add]
      intro h; apply hr; linear_combination (-1 / 2 : k) * h)
  have h3 := parabola_axis (k := k)
  rw [h1, h2, h3.1, h3.2]

/-- A parabola is the image of `t ↦ (t, t²)` under an affine map with determinant
`a₀ b₁ - a₁ b₀ ≠ 0`. It has at most four common points with a circle. -/
lemma at_most_four [CharZero k] (a₀ a₁ b₀ b₁ c₀ c₁ p q r : k) (hdet : a₀ * b₁ - a₁ * b₀ ≠ 0) :
    {v : k × k | (∃ t, v = (a₀ * t + b₀ * t ^ 2 + c₀, a₁ * t + b₁ * t ^ 2 + c₁)) ∧
      (v.1 - p) ^ 2 + (v.2 - q) ^ 2 = r}.encard ≤ 4 := by
  classical
  let Q : Polynomial k := Polynomial.C (b₀ ^ 2 + b₁ ^ 2) * Polynomial.X ^ 4 + Polynomial.C (2 * (a₀ * b₀ + a₁ * b₁)) * Polynomial.X ^ 3
    + Polynomial.C (a₀ ^ 2 + a₁ ^ 2 + 2 * b₀ * (c₀ - p) + 2 * b₁ * (c₁ - q)) * Polynomial.X ^ 2
    + Polynomial.C (2 * a₀ * (c₀ - p) + 2 * a₁ * (c₁ - q)) * Polynomial.X + Polynomial.C ((c₀ - p) ^ 2 + (c₁ - q) ^ 2 - r)
  have hQ (t : k) : Q.eval t = (a₀ * t + b₀ * t ^ 2 + c₀ - p) ^ 2 +
      (a₁ * t + b₁ * t ^ 2 + c₁ - q) ^ 2 - r := by
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring
  have h0 : Q ≠ 0 := by
    intro h
    have h4 : b₀ ^ 2 + b₁ ^ 2 = 0 := by
      have := congrArg (fun P : Polynomial k => P.coeff 4) h
      simpa [Q, Polynomial.coeff_X, Polynomial.coeff_C, -map_add, -map_mul, -map_sub, -map_pow]
        using this
    have h3 : a₀ * b₀ + a₁ * b₁ = 0 := by
      have := congrArg (fun P : Polynomial k => P.coeff 3) h
      simpa [Q, Polynomial.coeff_X, Polynomial.coeff_C, -map_add, -map_mul, -map_sub, -map_pow]
        using this
    apply hdet
    have : (a₀ * b₁ - a₁ * b₀) ^ 2 = 0 := by
      linear_combination (a₀ ^ 2 + a₁ ^ 2) * h4 - (a₀ * b₀ + a₁ * b₁) * h3
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have hd : Q.natDegree ≤ 4 := by simp only [Q]; compute_degree
  have hsub : {v : k × k | (∃ t, v = (a₀ * t + b₀ * t ^ 2 + c₀, a₁ * t + b₁ * t ^ 2 + c₁)) ∧
      (v.1 - p) ^ 2 + (v.2 - q) ^ 2 = r} ⊆ ((Q.roots.toFinset.image fun t =>
        (a₀ * t + b₀ * t ^ 2 + c₀, a₁ * t + b₁ * t ^ 2 + c₁) : Finset (k × k)) : Set (k × k)) := by
    rintro v ⟨⟨t, rfl⟩, hv⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨t, ?_, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots h0, Polynomial.IsRoot.def, hQ]
    simp only at hv
    rw [hv, sub_self]
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  have := (Finset.card_image_le (s := Q.roots.toFinset) (f := fun t =>
    (a₀ * t + b₀ * t ^ 2 + c₀, a₁ * t + b₁ * t ^ 2 + c₁))).trans
      ((Multiset.toFinset_card_le _).trans (Q.card_roots'.trans hd))
  exact_mod_cast this

/-- geo.plane-curves.eg-contact. All numbers and claims of the example, at the origin of `k²`. -/
theorem contact {k : Type*} [Field k] [CharZero k] :
    -- the monomials `x^i y^j`, `i < a`, `j < b`, are a basis, and `I(x^a, y^b) = a b`
    (∀ a b : ℕ, (∃ B : Module.Basis (Fin a × Fin b) k
        (Loc (0 : Fin 2 → k) ⧸ locIdeal (X 0 ^ a) (X 1 ^ b) 0),
        ∀ n, B n = Ideal.Quotient.mk _ (toLoc 0 (X 0 ^ (n.1 : ℕ) * X 1 ^ (n.2 : ℕ)))) ∧
      interNum (X 0 ^ a) (X 1 ^ b) (0 : Fin 2 → k) = a * b) ∧
    -- a cusp with its tangent and with the other lines through the point
    (interNum (X 1 ^ 2 - X 0 ^ 3) (X 1) (0 : Fin 2 → k) = interNum (-X 0 ^ 3) (X 1) (0 : Fin 2 → k) ∧
      interNum (-X 0 ^ 3) (X 1) (0 : Fin 2 → k) = 3) ∧
    (interNum (X 1 ^ 2 - X 0 ^ 3) (X 0) (0 : Fin 2 → k) = interNum (X 1 ^ 2) (X 0) (0 : Fin 2 → k) ∧
      interNum (X 1 ^ 2) (X 0) (0 : Fin 2 → k) = 2) ∧
    (∀ α β : k, α ≠ 0 →
      interNum (X 1 ^ 2 - X 0 ^ 3) (C α * X 0 + C β * X 1) (0 : Fin 2 → k) = 2) ∧
    -- two cusps
    ((X 1 ^ 2 - X 0 ^ 5) - (X 1 ^ 2 - X 0 ^ 3) = (X 0 ^ 3 * (1 - X 0 ^ 2) : Aff k) ∧
      IsUnit (toLoc (0 : Fin 2 → k) (1 - X 0 ^ 2)) ∧
      interNum (X 1 ^ 2 - X 0 ^ 3) (X 1 ^ 2 - X 0 ^ 5) (0 : Fin 2 → k) =
        interNum (X 1 ^ 2 - X 0 ^ 3) (X 0 ^ 3) (0 : Fin 2 → k) ∧
      interNum (X 1 ^ 2 - X 0 ^ 3) (X 0 ^ 3) (0 : Fin 2 → k) = 3 * interNum (X 1 ^ 2) (X 0) (0 : Fin 2 → k) ∧
      interNum (X 1 ^ 2 - X 0 ^ 3) (X 1 ^ 2 - X 0 ^ 5) (0 : Fin 2 → k) = 6) ∧
    -- the circle `g` has the centre `(0, 1/2)` and the radius `1/2`, and touches the parabola
    (((X 0 ^ 2 + X 1 ^ 2 - X 1 : Aff k) = X 0 ^ 2 + (X 1 - C (1 / 2)) ^ 2 - C ((1 / 2) ^ 2)) ∧
      (eval (0 : Fin 2 → k) (X 1 - X 0 ^ 2 : Aff k) = 0 ∧ eval (0 : Fin 2 → k) (X 0 ^ 2 + X 1 ^ 2 - X 1 : Aff k) = 0) ∧
      (Local.grad (X 1 - X 0 ^ 2 : Aff k) (0 : Fin 2 → k) = ![0, 1] ∧
        Local.grad (X 0 ^ 2 + X 1 ^ 2 - X 1 : Aff k) (0 : Fin 2 → k) = ![0, -1])) ∧
    -- its intersection number with the parabola, and that of the other touching circles
    ((X 0 ^ 2 + X 1 ^ 2 - X 1) + (X 1 - X 0 ^ 2) = (X 1 ^ 2 : Aff k) ∧
      interNum (X 1 - X 0 ^ 2) (X 0 ^ 2 + X 1 ^ 2 - X 1) (0 : Fin 2 → k) =
        interNum (X 1 - X 0 ^ 2) (X 1 ^ 2) (0 : Fin 2 → k) ∧
      interNum (X 1 - X 0 ^ 2) (X 1 ^ 2) (0 : Fin 2 → k) = 2 * interNum (X 0 ^ 2) (X 1) (0 : Fin 2 → k) ∧
      interNum (X 1 - X 0 ^ 2) (X 0 ^ 2 + X 1 ^ 2 - X 1) (0 : Fin 2 → k) = 4 ∧
      ∀ r : k, r ≠ 1 / 2 →
        interNum (X 1 - X 0 ^ 2) (X 0 ^ 2 + X 1 ^ 2 - C (2 * r) * X 1) (0 : Fin 2 → k) = 2) ∧
    -- a circle and a parabola have at most four common points
    (∀ a₀ a₁ b₀ b₁ c₀ c₁ p q r : k, a₀ * b₁ - a₁ * b₀ ≠ 0 →
      {v : k × k | (∃ t, v = (a₀ * t + b₀ * t ^ 2 + c₀, a₁ * t + b₁ * t ^ 2 + c₁)) ∧
        (v.1 - p) ^ 2 + (v.2 - q) ^ 2 = r}.encard ≤ 4) ∧
    -- here the only common point is the origin
    ∀ v : Fin 2 → k, eval v (X 1 - X 0 ^ 2 : Aff k) = 0 →
      eval v (X 0 ^ 2 + X 1 ^ 2 - X 1 : Aff k) = 0 → v = 0 := by
  have hc : circle (1 / 2 : k) = X 0 ^ 2 + X 1 ^ 2 - X 1 := by
    rw [circle, show (2 * (1 / 2) : k) = 1 by norm_num, C_1, one_mul]
  have cur := curvature (k := k)
  rw [hc] at cur
  refine ⟨fun a b => ⟨monomial_basis a b, interNum_monomials a b⟩, cusp_tangent, cusp_vertical,
    cusp_line, ⟨by ring, isUnit_toLoc.2 (by simp), two_cusps⟩, ⟨?_, by simp, ?_, ?_⟩,
    ⟨cur.1, cur.2.1, cur.2.2.1, cur.2.2.2, fun r hr => other_circles hr⟩, at_most_four, ?_⟩
  · have h1 : (C (1 / 2) : Aff k) + C (1 / 2) = 1 := by rw [← C_add, ← C_1]; congr 1; norm_num
    rw [C_pow]
    linear_combination X 1 * h1
  · ext i; fin_cases i <;> simp [Local.grad, pderiv_X, Derivation.leibniz_pow]
  · ext i; fin_cases i <;> simp [Local.grad, pderiv_X, Derivation.leibniz_pow]
  · intro v h1 h2
    simp only [map_sub, map_add, map_pow, eval_X] at h1 h2
    have hy : v 1 = 0 := by
      have : v 1 ^ 2 = 0 := by linear_combination h1 + h2
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hx : v 0 = 0 := by
      have : v 0 ^ 2 = 0 := by linear_combination hy - h1
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    ext i; fin_cases i <;> assumption

end Arche.Lessons.PlaneCurves.Contact
