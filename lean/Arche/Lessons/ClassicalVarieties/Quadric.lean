import Arche.Lessons.ClassicalVarieties.Shared
import Arche.Lessons.Forms.Diagonal
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The two rulings of a smooth quadric surface

A point of `K⁴` is read as the pair of the rows `(x₀,x₁)` and `(x₂,x₃)`.
-/

namespace Arche.Lessons.ClassicalVarieties.Quadric

open MvPolynomial Module Shared

variable {K : Type*} [Field K]

/-! ### Quadratic forms as bilinear forms -/

/-- A form of degree 1 is the linear form of its partial derivatives, which are constants. -/
lemma eval_linear {n : ℕ} {l : MvPolynomial (Fin n) K} (h : l.IsHomogeneous 1)
    (x : Fin n → K) : eval x l = ∑ i, x i * (pderiv i l).coeff 0 := by
  have e := congrArg (eval x) h.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, one_smul] at e
  rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  have c : (pderiv i l).IsHomogeneous 0 := h.pderiv
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at c
  conv_lhs => rw [c, eval_C]

/-- The symmetric bilinear form of a quadratic form, with the partial derivatives. -/
theorem bilinear [CharZero K] {n : ℕ} {q : MvPolynomial (Fin n) K} (h : q.IsHomogeneous 2) :
    ∃ B : LinearMap.BilinForm K (Fin n → K), (∀ x y, B x y = B y x) ∧
      (∀ x, eval x q = B x x) ∧
      ∀ i x, eval x (pderiv i q) = 2 * B (Pi.single i 1) x := by
  let M : Matrix (Fin n) (Fin n) K := fun i j => 2⁻¹ * (pderiv j (pderiv i q)).coeff 0
  have two : (2 : K) ≠ 0 := two_ne_zero
  have part (i : Fin n) (x : Fin n → K) :
      eval x (pderiv i q) = 2 * M.toBilin' (Pi.single i 1) x := by
    rw [eval_linear (h.pderiv (i := i)), Matrix.toBilin'_apply', single_one_dotProduct,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [M]
    field_simp
  refine ⟨M.toBilin', fun x y => ?_, fun x => ?_, part⟩
  · rw [Matrix.toBilin'_apply, Matrix.toBilin'_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have c : pderiv i (pderiv j q) = pderiv j (pderiv i q) := pderiv_comm i j q
    simp only [M, c]
    ring
  · have e := congrArg (eval x) h.sum_X_mul_pderiv
    simp only [map_sum, map_mul, eval_X, part] at e
    apply mul_left_cancel₀ two
    have s : M.toBilin' x x = ∑ i, x i * M.toBilin' (Pi.single i 1) x := by
      have e : (∑ i, x i • (Pi.single i 1 : Fin n → K)) = x := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => enter [1]; rw [← e]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [s, Finset.mul_sum]
    simp only [nsmul_eq_mul, map_mul, Nat.cast_ofNat, map_ofNat] at e
    rw [← e]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- All partial derivatives of `q` are 0 at `x` exactly if the polar form of `q` at `x` is 0. -/
lemma critical_iff [CharZero K] {n : ℕ} {q : MvPolynomial (Fin n) K} (h : q.IsHomogeneous 2)
    (x : Fin n → K) : (∀ i, eval x (pderiv i q) = 0) ↔
      ∀ v, eval (v + x) q - eval v q - eval x q = 0 := by
  obtain ⟨B, sym, val, part⟩ := bilinear h
  have two : (2 : K) ≠ 0 := two_ne_zero
  have polar (v) : eval (v + x) q - eval v q - eval x q = 2 * B v x := by
    simp only [val, map_add, LinearMap.add_apply]
    linear_combination sym x v
  simp only [polar, part, mul_eq_zero, two, false_or]
  constructor
  · intro z v
    have : B.flip x = 0 := (Pi.basisFun K (Fin n)).ext fun i => by simpa using z i
    exact LinearMap.congr_fun this v
  · exact fun z i => z _

/-- The form `F` in the coordinates `T`, as a polynomial. -/
noncomputable def pull {m n : ℕ} (T : (Fin n → K) →ₗ[K] (Fin m → K))
    (F : MvPolynomial (Fin m) K) : MvPolynomial (Fin n) K :=
  aeval (fun i => ∑ j, MvPolynomial.C (T (Pi.single j 1) i) * X j) F

lemma eval_pull {m n : ℕ} (T : (Fin n → K) →ₗ[K] (Fin m → K)) (F : MvPolynomial (Fin m) K)
    (x : Fin n → K) : eval x (pull T F) = eval (T x) F := by
  have e : T x = fun i => eval x (∑ j, MvPolynomial.C (T (Pi.single j 1) i) * X j) := by
    ext i
    have d : x = ∑ j, x j • (Pi.single j 1 : Fin n → K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [d]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, eval_C,
      eval_X]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e, pull, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  exact comp_aeval_apply _ (aeval x) F

lemma pull_homogeneous {m n d : ℕ} (T : (Fin n → K) →ₗ[K] (Fin m → K))
    {F : MvPolynomial (Fin m) K} (h : F.IsHomogeneous d) : (pull T F).IsHomogeneous d := by
  have := h.aeval (fun i => ∑ j, MvPolynomial.C (T (Pi.single j 1) i) * X j) (n := 1)
    (fun i => IsHomogeneous.sum _ _ _ fun j _ => by
      simpa using (isHomogeneous_C (Fin n) (T (Pi.single j 1) i)).mul (isHomogeneous_X K j))
  rw [one_mul] at this
  exact this

lemma meets_iff {n : ℕ} {L M : Submodule K (Fin n → K)} :
    Meets L M ↔ ∃ x, x ≠ 0 ∧ x ∈ L ∧ x ∈ M := by
  simp only [Meets, Submodule.ne_bot_iff, Submodule.mem_inf]
  exact exists_congr fun x => and_comm

lemma meets_map {n : ℕ} (T : (Fin n → K) ≃ₗ[K] (Fin n → K)) (L M : Submodule K (Fin n → K)) :
    Meets (L.map (T : (Fin n → K) →ₗ[K] (Fin n → K)))
      (M.map (T : (Fin n → K) →ₗ[K] (Fin n → K))) ↔ Meets L M := by
  rw [Meets, Meets, ← Submodule.map_inf _ T.injective, Ne, Ne, Submodule.map_eq_bot_iff]

/-! ### Step 1: the coordinates -/

/-- The linear coordinates `T` give `q` the form `x₀x₃ - x₁x₂`. -/
def Adapted (q : MvPolynomial (Fin 4) K) (T : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)) : Prop :=
  ∀ x, eval x q = T x 0 * T x 3 - T x 1 * T x 2

/-- Step 1: sum of squares, no coefficient is 0, scale, and factor with `i² = -1`. -/
theorem coordinates [IsAlgClosed K] [CharZero K] {q : MvPolynomial (Fin 4) K}
    (h : q.IsHomogeneous 2) (smooth : Smooth q) : ∃ T, Adapted q T := by
  obtain ⟨B, sym, val, part⟩ := bilinear h
  obtain ⟨a', off', sum'⟩ := Forms.Diagonal.orthogonal (two_ne_zero : (2 : K) ≠ 0) B sym
  let e : Fin (finrank K (Fin 4 → K)) ≃ Fin 4 := finCongr (by simp)
  let a := a'.reindex e
  have off (i j) (ne : i ≠ j) : B (a i) (a j) = 0 := by
    simpa [a] using off' _ _ (e.symm.injective.ne ne)
  have sum (x) : B x x = ∑ i, B (a i) (a i) * (a.repr x i) ^ 2 := by
    rw [sum' x, ← e.symm.sum_comp]
    simp [a]
  -- no coefficient is 0
  have ne (i) : B (a i) (a i) ≠ 0 := by
    intro z
    apply a.ne_zero i
    apply smooth
    intro k
    have all : B.flip (a i) = 0 := by
      apply a.ext
      intro j
      by_cases hj : j = i
      · subst hj; simpa using z
      · simpa using off j i hj
    have := LinearMap.congr_fun all (Pi.single k 1)
    rw [part]
    simpa using this
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (B (a i) (a i)) (n := 2) (by norm_num)
  have rne (i) : r i ≠ 0 := by
    intro z
    apply ne i
    rw [← hr, z]; norm_num
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) (by norm_num)
  have Ine : I ≠ 0 := by rintro rfl; norm_num at hI
  let y : (Fin 4 → K) → Fin 4 → K := fun x i => r i * a.repr x i
  let f : (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
    { toFun := fun x => ![y x 0 + I * y x 1, y x 2 + I * y x 3,
        -y x 2 + I * y x 3, y x 0 - I * y x 1]
      map_add' := by intro x x'; ext j; fin_cases j <;> simp [y] <;> ring
      map_smul' := by intro c x; ext j; fin_cases j <;> simp [y] <;> ring }
  -- the four factors are independent
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have z : f x = 0 := hx
    have z0 : y x 0 + I * y x 1 = 0 := congrFun z 0
    have z1 : y x 2 + I * y x 3 = 0 := congrFun z 1
    have z2 : -y x 2 + I * y x 3 = 0 := congrFun z 2
    have z3 : y x 0 - I * y x 1 = 0 := congrFun z 3
    have w0 : y x 0 = 0 := by linear_combination (z0 + z3) / 2
    have w1 : y x 1 = 0 := by
      apply (mul_eq_zero.mp (show I * y x 1 = 0 by linear_combination (z0 - z3) / 2)).resolve_left Ine
    have w2 : y x 2 = 0 := by linear_combination (z1 - z2) / 2
    have w3 : y x 3 = 0 := by
      apply (mul_eq_zero.mp (show I * y x 3 = 0 by linear_combination (z1 + z2) / 2)).resolve_left Ine
    apply a.repr.injective
    rw [map_zero]
    ext i
    have w : y x i = 0 := by fin_cases i <;> assumption
    exact (mul_eq_zero.mp w).resolve_left (rne i)
  refine ⟨LinearEquiv.ofInjectiveEndo f inj, fun x => ?_⟩
  change eval x q = (y x 0 + I * y x 1) * (y x 0 - I * y x 1) -
    (y x 2 + I * y x 3) * (-y x 2 + I * y x 3)
  rw [val, sum, Fin.sum_univ_four]
  simp only [← hr, y]
  linear_combination ((r 1 * a.repr x 1) ^ 2 + (r 3 * a.repr x 3) ^ 2) * hI

/-! ### The two families -/

/-- The matrix with the rows `a₀v` and `a₁v`. -/
def pt (a v : Fin 2 → K) : Fin 4 → K := ![a 0 * v 0, a 0 * v 1, a 1 * v 0, a 1 * v 1]

/-- The determinant of the matrix with the rows `(x₀,x₁)` and `(x₂,x₃)`. -/
def det (x : Fin 4 → K) : K := x 0 * x 3 - x 1 * x 2

/-- `v ↦ (av, bv)`. -/
def rowMap (a : Fin 2 → K) : (Fin 2 → K) →ₗ[K] (Fin 4 → K) where
  toFun v := pt a v
  map_add' v w := by ext j; fin_cases j <;> simp [pt] <;> ring
  map_smul' c v := by ext j; fin_cases j <;> simp [pt] <;> ring

/-- `(a,b) ↦ (av, bv)`. -/
def colMap (v : Fin 2 → K) : (Fin 2 → K) →ₗ[K] (Fin 4 → K) where
  toFun a := pt a v
  map_add' v w := by ext j; fin_cases j <;> simp [pt] <;> ring
  map_smul' c v := by ext j; fin_cases j <;> simp [pt] <;> ring

/-- The line `R_{[a:b]}`. -/
def R (a : Fin 2 → K) : Submodule K (Fin 4 → K) := LinearMap.range (rowMap a)

/-- The line `C_{[v]}`. -/
def C (v : Fin 2 → K) : Submodule K (Fin 4 → K) := LinearMap.range (colMap v)

lemma mem_R {a : Fin 2 → K} {x : Fin 4 → K} : x ∈ R a ↔ ∃ v, pt a v = x := Iff.rfl
lemma mem_C {v : Fin 2 → K} {x : Fin 4 → K} : x ∈ C v ↔ ∃ a, pt a v = x := Iff.rfl

lemma nonzero {a : Fin 2 → K} (h : a ≠ 0) : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
  by_contra! c
  exact h (by ext i; fin_cases i <;> simp [c])

lemma pt_eq_zero {a v : Fin 2 → K} : pt a v = 0 ↔ a = 0 ∨ v = 0 := by
  constructor
  · intro h
    by_contra! c
    have h0 : a 0 * v 0 = 0 := congrFun h 0
    have h1 : a 0 * v 1 = 0 := congrFun h 1
    have h2 : a 1 * v 0 = 0 := congrFun h 2
    have h3 : a 1 * v 1 = 0 := congrFun h 3
    rcases nonzero c.1 with ha | ha <;> rcases nonzero c.2 with hv | hv <;> simp_all
  · rintro (rfl | rfl) <;> ext j <;> fin_cases j <;> simp [pt]

lemma det_pt (a v : Fin 2 → K) : det (pt a v) = 0 := by simp [det, pt]; ring

lemma isLine_R {a : Fin 2 → K} (h : a ≠ 0) : IsLine (R a) := by
  have inj : Function.Injective (rowMap a) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun v hv => (pt_eq_zero.mp hv).resolve_left h
  exact (LinearMap.finrank_range_of_inj inj).trans (by simp)

lemma isLine_C {v : Fin 2 → K} (h : v ≠ 0) : IsLine (C v) := by
  have inj : Function.Injective (colMap v) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun a ha => (pt_eq_zero.mp ha).resolve_right h
  exact (LinearMap.finrank_range_of_inj inj).trans (by simp)

/-- Two vectors of `K²` with determinant 0 are proportional. -/
lemma proportional {a b : Fin 2 → K} (ha : a ≠ 0) (hb : b ≠ 0) (h : a 0 * b 1 = b 0 * a 1) :
    ∃ c : K, c ≠ 0 ∧ b = c • a := by
  rcases nonzero ha with z | z
  · have e : b = (b 0 / a 0) • a := by
      ext i; fin_cases i <;> simp <;> field_simp
      linear_combination h
    exact ⟨_, fun c => hb (by rw [e, c, zero_smul]), e⟩
  · have e : b = (b 1 / a 1) • a := by
      ext i; fin_cases i <;> simp <;> field_simp
      linear_combination -h
    exact ⟨_, fun c => hb (by rw [e, c, zero_smul]), e⟩

/-- The rows of a singular matrix that is not 0 are proportional and not both 0. -/
lemma rank_one {x : Fin 4 → K} (nx : x ≠ 0) (h : det x = 0) :
    ∃ a v : Fin 2 → K, a ≠ 0 ∧ v ≠ 0 ∧ x = pt a v := by
  have key : ∃ a v : Fin 2 → K, x = pt a v := by
    unfold det at h
    by_cases z : x 0 = 0 ∧ x 1 = 0
    · exact ⟨![0, 1], ![x 2, x 3], by ext j; fin_cases j <;> simp [pt, z]⟩
    · rcases not_and_or.mp z with z | z
      · exact ⟨![1, x 2 / x 0], ![x 0, x 1], by
          ext j; fin_cases j <;> simp [pt] <;> field_simp
          linear_combination h⟩
      · exact ⟨![1, x 3 / x 1], ![x 0, x 1], by
          ext j; fin_cases j <;> simp [pt] <;> field_simp
          linear_combination -h⟩
  obtain ⟨a, v, e⟩ := key
  exact ⟨a, v, fun z => nx (by rw [e, pt_eq_zero]; exact .inl z),
    fun z => nx (by rw [e, pt_eq_zero]; exact .inr z), e⟩

/-! ### Step 2: all lines -/

/-- The displayed determinant of the matrix of `x + x'`. -/
lemma det_add (a a' v v' : Fin 2 → K) : det (pt a v + pt a' v') =
    (a 0 * a' 1 - a' 0 * a 1) * (v 0 * v' 1 - v 1 * v' 0) := by
  simp [det, pt]; ring

lemma pt_smul_left (c : K) (a v : Fin 2 → K) : pt (c • a) v = pt a (c • v) := by
  ext j; fin_cases j <;> simp [pt] <;> ring

lemma line_eq {L M : Submodule K (Fin 4 → K)} (hL : IsLine L) (hM : IsLine M) (le : L ≤ M) :
    L = M := Submodule.eq_of_le_of_finrank_eq le (hL.trans hM.symm)

/-- A line is spanned by two vectors. -/
lemma two_points {n : ℕ} {L : Submodule K (Fin n → K)} (h : IsLine L) :
    ∃ x y : Fin n → K, LinearIndependent K ![x, y] ∧ L = Submodule.span K {x, y} := by
  let b := finBasisOfFinrankEq K L h
  refine ⟨b 0, b 1, ?_, ?_⟩
  · have i := b.linearIndependent.map' L.subtype L.ker_subtype
    convert i using 1
    ext j; fin_cases j <;> rfl
  · have s := congrArg (Submodule.map L.subtype) b.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at s
    refine s.symm.trans (congrArg _ ?_)
    ext z
    simp [Fin.exists_fin_two, eq_comm]

/-- Step 2, the list of the lines. -/
theorem lines {L : Submodule K (Fin 4 → K)} (h : IsLine L) :
    (∀ x ∈ L, det x = 0) ↔ (∃ a, a ≠ 0 ∧ L = R a) ∨ ∃ v, v ≠ 0 ∧ L = C v := by
  constructor
  · intro z
    obtain ⟨x, x', ind, rfl⟩ := two_points h
    have mx : x ∈ Submodule.span K {x, x'} := Submodule.subset_span (by simp)
    have mx' : x' ∈ Submodule.span K {x, x'} := Submodule.subset_span (by simp)
    obtain ⟨a, v, ha, hv, ex⟩ := rank_one (ind.ne_zero 0) (z x mx)
    obtain ⟨a', v', ha', hv', ex'⟩ := rank_one (ind.ne_zero 1) (z x' mx')
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ex ex'
    have d := z _ (add_mem mx mx')
    rw [ex, ex', det_add] at d
    rcases mul_eq_zero.mp d with d | d
    · left
      obtain ⟨c, -, rfl⟩ := proportional ha ha' (sub_eq_zero.mp d)
      refine ⟨a, ha, line_eq h (isLine_R ha) (Submodule.span_le.mpr ?_)⟩
      rintro y (rfl | rfl)
      · exact ⟨v, ex.symm⟩
      · exact ⟨c • v', (ex'.trans (pt_smul_left ..)).symm⟩
    · right
      obtain ⟨c, -, rfl⟩ := proportional hv hv' (by linear_combination d)
      refine ⟨v, hv, line_eq h (isLine_C hv) (Submodule.span_le.mpr ?_)⟩
      rintro y (rfl | rfl)
      · exact ⟨a, ex.symm⟩
      · exact ⟨c • a', (ex'.trans (pt_smul_left ..).symm).symm⟩
  · rintro (⟨a, -, rfl⟩ | ⟨v, -, rfl⟩) x ⟨w, rfl⟩ <;> exact det_pt ..

/-- The point determines both parameters. -/
lemma pt_parameters {a a' v v' : Fin 2 → K} (ha : a ≠ 0) (hv : v ≠ 0) (ha' : a' ≠ 0)
    (hv' : v' ≠ 0) (h : pt a v = pt a' v') :
    (∃ c : K, c ≠ 0 ∧ a' = c • a) ∧ ∃ c : K, c ≠ 0 ∧ v' = c • v := by
  have h0 : a 0 * v 0 = a' 0 * v' 0 := congrFun h 0
  have h1 : a 0 * v 1 = a' 0 * v' 1 := congrFun h 1
  have h2 : a 1 * v 0 = a' 1 * v' 0 := congrFun h 2
  have h3 : a 1 * v 1 = a' 1 * v' 1 := congrFun h 3
  constructor
  · apply proportional ha ha'
    rcases nonzero hv' with z | z <;> apply mul_right_cancel₀ z
    · linear_combination a 1 * h0 - a 0 * h2
    · linear_combination a 1 * h1 - a 0 * h3
  · apply proportional hv hv'
    rcases nonzero ha' with z | z <;> apply mul_right_cancel₀ z
    · linear_combination v 1 * h0 - v 0 * h1
    · linear_combination v 1 * h2 - v 0 * h3

lemma R_smul {c : K} (hc : c ≠ 0) (a : Fin 2 → K) : R (c • a) = R a := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩; exact ⟨c • v, (pt_smul_left ..).symm⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨c⁻¹ • v, (pt_smul_left ..).trans (by rw [smul_inv_smul₀ hc]; rfl)⟩

lemma C_smul {c : K} (hc : c ≠ 0) (v : Fin 2 → K) : C (c • v) = C v := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩; exact ⟨c • a, pt_smul_left ..⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨c⁻¹ • a, (pt_smul_left ..).trans (by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]; rfl)⟩

/-- Every point of the quadric lies on exactly the lines of its two parameters. -/
lemma pt_mem_R {a b v : Fin 2 → K} (ha : a ≠ 0) (hv : v ≠ 0) (hb : b ≠ 0) :
    pt a v ∈ R b ↔ ∃ c : K, c ≠ 0 ∧ b = c • a := by
  constructor
  · rintro ⟨w, hw⟩
    have nw : w ≠ 0 := fun z => (pt_eq_zero.not.mpr (not_or.mpr ⟨ha, hv⟩))
      (hw.symm.trans (pt_eq_zero.mpr (.inr z)))
    exact (pt_parameters ha hv hb nw hw.symm).1
  · rintro ⟨c, hc, rfl⟩
    rw [R_smul hc]; exact ⟨v, rfl⟩

lemma pt_mem_C {a v w : Fin 2 → K} (ha : a ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    pt a v ∈ C w ↔ ∃ c : K, c ≠ 0 ∧ w = c • v := by
  constructor
  · rintro ⟨b, hb⟩
    have nb : b ≠ 0 := fun z => (pt_eq_zero.not.mpr (not_or.mpr ⟨ha, hv⟩))
      (hb.symm.trans (pt_eq_zero.mpr (.inl z)))
    exact (pt_parameters ha hv nb hw hb.symm).2
  · rintro ⟨c, hc, rfl⟩
    rw [C_smul hc]; exact ⟨a, rfl⟩

lemma one_ne : (![1, 0] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
lemma ne_one : (![0, 1] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 1)

/-- Different parameters give different lines. -/
lemma R_inj {a b : Fin 2 → K} (ha : a ≠ 0) (hb : b ≠ 0) :
    R a = R b ↔ ∃ c : K, c ≠ 0 ∧ b = c • a := by
  constructor
  · intro h
    exact (pt_mem_R ha one_ne hb).mp (h ▸ ⟨_, rfl⟩)
  · rintro ⟨c, hc, rfl⟩; exact (R_smul hc a).symm

lemma C_inj {v w : Fin 2 → K} (hv : v ≠ 0) (hw : w ≠ 0) :
    C v = C w ↔ ∃ c : K, c ≠ 0 ∧ w = c • v := by
  constructor
  · intro h
    exact (pt_mem_C one_ne hv hw).mp (h ▸ ⟨_, rfl⟩)
  · rintro ⟨c, hc, rfl⟩; exact (C_smul hc v).symm

/-- In `R` all rows occur, in `C` only multiples of `v`. -/
lemma R_ne_C {a v : Fin 2 → K} (ha : a ≠ 0) (hv : v ≠ 0) : R a ≠ C v := by
  intro h
  obtain ⟨c, -, e⟩ := (pt_mem_C ha one_ne hv).mp (h ▸ (⟨_, rfl⟩ : pt a ![1, 0] ∈ R a))
  obtain ⟨d, hd, e'⟩ := (pt_mem_C ha ne_one hv).mp (h ▸ (⟨_, rfl⟩ : pt a ![0, 1] ∈ R a))
  have := congrFun (e.symm.trans e') 1
  simp at this
  exact hd this.symm

/-! ### Step 3: how the lines meet -/

lemma R_disjoint {a b : Fin 2 → K} (ha : a ≠ 0) (hb : b ≠ 0) (ne : R a ≠ R b) :
    ¬ Meets (R a) (R b) := by
  unfold Meets
  rw [not_not, Submodule.eq_bot_iff]
  rintro _ ⟨⟨v, rfl⟩, h⟩
  by_contra n
  have hv : v ≠ 0 := fun z => n (pt_eq_zero.mpr (.inr z))
  exact ne ((R_inj ha hb).mpr ((pt_mem_R ha hv hb).mp h))

lemma C_disjoint {v w : Fin 2 → K} (hv : v ≠ 0) (hw : w ≠ 0) (ne : C v ≠ C w) :
    ¬ Meets (C v) (C w) := by
  unfold Meets
  rw [not_not, Submodule.eq_bot_iff]
  rintro _ ⟨⟨a, rfl⟩, h⟩
  by_contra n
  have ha : a ≠ 0 := fun z => n (pt_eq_zero.mpr (.inl z))
  exact ne ((C_inj hv hw).mpr ((pt_mem_C ha hv hw).mp h))

/-- The only common point of `R_{[a:b]}` and `C_{[v]}` is `(av, bv)`. -/
lemma R_inf_C {a v : Fin 2 → K} (ha : a ≠ 0) (hv : v ≠ 0) :
    R a ⊓ C v = Submodule.span K {pt a v} := by
  apply le_antisymm
  · rintro _ ⟨⟨w, rfl⟩, h⟩
    by_cases hw : w = 0
    · subst hw; simp
    · obtain ⟨c, hc, rfl⟩ := (pt_mem_C ha hw hv).mp h
      refine Submodule.mem_span_singleton.mpr ⟨c⁻¹, ?_⟩
      change c⁻¹ • rowMap a (c • w) = _
      rw [map_smul, inv_smul_smul₀ hc]
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨⟨v, rfl⟩, ⟨a, rfl⟩⟩

/-- `geo.classical-varieties.quadric-surface.proof`. For every quadratic form in four variables
whose partial derivatives have no common zero except 0: (a) adapted coordinates exist; in any
such coordinates (b) the lines are the `R a` and the `C v`, the parameters are determined, no
line is in both families; (c) the lines meet as stated. -/
theorem quadric_surface [IsAlgClosed K] [CharZero K] {q : MvPolynomial (Fin 4) K}
    (h : q.IsHomogeneous 2) (smooth : Smooth q) :
    (∃ T, Adapted q T) ∧ ∀ T : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K), Adapted q T →
      -- (b)
      ((Submodule.map (T : (Fin 4 → K) →ₗ[K] (Fin 4 → K))) '' linesOn q =
        {L | ∃ a, a ≠ 0 ∧ L = R a} ∪ {L | ∃ v, v ≠ 0 ∧ L = C v} ∧
      (∀ a b : Fin 2 → K, a ≠ 0 → b ≠ 0 → (R a = R b ↔ ∃ c : K, c ≠ 0 ∧ b = c • a)) ∧
      (∀ v w : Fin 2 → K, v ≠ 0 → w ≠ 0 → (C v = C w ↔ ∃ c : K, c ≠ 0 ∧ w = c • v)) ∧
      ∀ a v : Fin 2 → K, a ≠ 0 → v ≠ 0 → R a ≠ C v) ∧
      -- (c)
      (∀ a b : Fin 2 → K, a ≠ 0 → b ≠ 0 → R a ≠ R b → ¬ Meets (R a) (R b)) ∧
      (∀ v w : Fin 2 → K, v ≠ 0 → w ≠ 0 → C v ≠ C w → ¬ Meets (C v) (C w)) ∧
      (∀ a v : Fin 2 → K, a ≠ 0 → v ≠ 0 → finrank K ↥(R a ⊓ C v) = 1) ∧
      ∀ p : Fin 4 → K, p ≠ 0 → eval p q = 0 →
        (∃! L, (∃ a, a ≠ 0 ∧ L = R a) ∧ T p ∈ L) ∧ ∃! L, (∃ v, v ≠ 0 ∧ L = C v) ∧ T p ∈ L := by
  refine ⟨coordinates h smooth, fun T hT => ⟨⟨?_, fun a b => R_inj, fun v w => C_inj,
    fun a v => R_ne_C⟩, fun a b => R_disjoint, fun v w => C_disjoint, ?_, ?_⟩⟩
  · ext M
    constructor
    · rintro ⟨L, ⟨hL, zL⟩, rfl⟩
      refine (lines (show IsLine _ from (T.finrank_map_eq L).trans hL)).mp ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (hT x).symm.trans (zL x hx)
    · intro hM
      have lM : IsLine M := by
        rcases hM with ⟨a, ha, rfl⟩ | ⟨v, hv, rfl⟩
        exacts [isLine_R ha, isLine_C hv]
      have zM := (lines lM).mpr hM
      refine ⟨M.map (T.symm : (Fin 4 → K) →ₗ[K] (Fin 4 → K)),
        ⟨(T.symm.finrank_map_eq M).trans lM, ?_⟩, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        rw [hT]
        simpa [det] using zM x hx
      · rw [← Submodule.map_comp]; simp
  · intro a v ha hv
    rw [R_inf_C ha hv]
    exact finrank_span_singleton (pt_eq_zero.not.mpr (not_or.mpr ⟨ha, hv⟩))
  · intro p np hp
    obtain ⟨a, v, ha, hv, e⟩ := rank_one (T.map_ne_zero_iff.mpr np) ((hT p).symm.trans hp)
    rw [e]
    refine ⟨⟨R a, ⟨⟨a, ha, rfl⟩, v, rfl⟩, ?_⟩, ⟨C v, ⟨⟨v, hv, rfl⟩, a, rfl⟩, ?_⟩⟩
    · rintro _ ⟨⟨b, hb, rfl⟩, m⟩
      exact ((R_inj ha hb).mpr ((pt_mem_R ha hv hb).mp m)).symm
    · rintro _ ⟨⟨w, hw, rfl⟩, m⟩
      exact ((C_inj hv hw).mpr ((pt_mem_C ha hv hw).mp m)).symm

end Arche.Lessons.ClassicalVarieties.Quadric
