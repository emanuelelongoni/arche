import Mathlib
import Arche.Lessons.LinearOde.DeterminantTriangular
import Arche.Lessons.LieGroups.Derivative
import Arche.Lessons.LieGroups.Homomorphisms
import Arche.Lessons.LieGroups.Torus

noncomputable section
namespace Arche.Lessons.LieGroups.NoCharacters
open NormedSpace Matrix Haar.ClosedSubgroups Homomorphisms
open scoped Topology Matrix.Norms.Operator

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}

/-! ### Step 1: commutators -/

/-- The skew Hermitian matrices with the trace `0`. -/
def su (n : ℕ) : Submodule ℝ (M n) where
  carrier := {X | Xᴴ = -X ∧ X.trace = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨h, t⟩ ⟨h', t'⟩
    exact ⟨by rw [conjTranspose_add, h, h', neg_add], by rw [trace_add, t, t', add_zero]⟩
  smul_mem' := by
    rintro r X ⟨h, t⟩
    exact ⟨by rw [conjTranspose_smul, h, star_trivial, smul_neg], by rw [trace_smul, t, smul_zero]⟩

/-- The real span of the commutators of such matrices. -/
def comms (n : ℕ) : Submodule ℝ (M n) :=
  Submodule.span ℝ {W | ∃ Y ∈ su n, ∃ Z ∈ su n, W = Y * Z - Z * Y}

def P (j k : Fin n) : M n := single j k 1 - single k j 1
def Q (j k : Fin n) : M n := single j k Complex.I + single k j Complex.I
def R (j k : Fin n) : M n := single j j Complex.I - single k k Complex.I

lemma P_su {j k : Fin n} (h : j ≠ k) : P j k ∈ su n :=
  ⟨by simp [P, conjTranspose_single], by simp [P, trace_single_eq_of_ne, h, h.symm]⟩
lemma Q_su {j k : Fin n} (h : j ≠ k) : Q j k ∈ su n :=
  ⟨by simp [Q, conjTranspose_single, ← single_neg, add_comm],
    by simp [Q, trace_single_eq_of_ne, h, h.symm]⟩
lemma R_su (j k : Fin n) : R j k ∈ su n :=
  ⟨by simp [R, conjTranspose_single, ← single_neg, add_comm, sub_eq_add_neg], by simp [R]⟩

lemma brackets {j k : Fin n} (h : j ≠ k) :
    P j k * Q j k - Q j k * P j k = (2 : ℝ) • R j k ∧
    Q j k * R j k - R j k * Q j k = (2 : ℝ) • P j k ∧
    R j k * P j k - P j k * R j k = (2 : ℝ) • Q j k := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [P, Q, R, mul_add, add_mul, mul_sub, sub_mul, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ h, single_mul_single_of_ne _ _ _ _ h.symm, one_mul, mul_one,
      Complex.I_mul_I, ← single_neg] <;> module

/-- An entry off the diagonal, split into its real and its imaginary part. -/
lemma entry (j k : Fin n) (z : ℂ) : (single j k z - single k j (star z) : M n) =
    z.re • P j k + z.im • Q j k := by
  have h1 : z = z.re + z.im * Complex.I := (Complex.re_add_im z).symm
  have h2 : star z = z.re + -(z.im * Complex.I) := by
    apply Complex.ext <;> simp
  have h3 : (single j k z : M n) = single j k (z.re + z.im * Complex.I) := congrArg _ h1
  rw [h2, h3]
  simp only [P, Q, smul_sub, smul_add, smul_single, Complex.real_smul, mul_one, single_add,
    ← single_neg]
  abel

/-- The entry on the diagonal. -/
lemma entry' (j : Fin n) (z : ℂ) : ((1 / 2 : ℝ) • (single j j z - single j j (star z)) : M n) =
    single j j ((z.im : ℂ) * Complex.I) := by
  rw [sub_eq_add_neg, single_neg, ← single_add, smul_single]
  congr 1
  apply Complex.ext
  · simp
  · simp; ring

lemma half {W Y Z : M n} (hY : Y ∈ su n) (hZ : Z ∈ su n) (h : Y * Z - Z * Y = (2 : ℝ) • W) :
    W ∈ comms n := by
  have : W = (2 : ℝ)⁻¹ • (Y * Z - Z * Y) := by rw [h, smul_smul]; norm_num
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Y, hY, Z, hZ, rfl⟩)

/-- Step 1: the skew Hermitian matrices with the trace `0` are spanned by commutators. -/
theorem spanned (X : M n) (hX : X ∈ su n) : X ∈ comms n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim X 0]; exact zero_mem _
  let o : Fin n := ⟨0, hn⟩
  have hP {j k : Fin n} (h : j ≠ k) : P j k ∈ comms n := half (Q_su h) (R_su j k) (brackets h).2.1
  have hQ {j k : Fin n} (h : j ≠ k) : Q j k ∈ comms n := half (R_su j k) (P_su h) (brackets h).2.2
  have hR (j k : Fin n) : R j k ∈ comms n := by
    by_cases h : j = k
    · rw [h, R, sub_self]; exact zero_mem _
    · exact half (P_su h) (Q_su h) (brackets h).1
  -- the entries off the diagonal
  let t : Fin n → Fin n → M n := fun j k =>
    (1 / 2 : ℝ) • (single j k (X j k) - single k j (star (X j k)))
  let e : Fin n → M n := fun j => single j j (((X j j).im : ℂ) * Complex.I)
  have sum1 : ∑ j, ∑ k, t j k = X := by
    have a := matrix_eq_sum_single X
    have b : Xᴴ = ∑ j, ∑ k, single k j (star (X j k)) := by
      conv_lhs => rw [a]
      simp only [conjTranspose_sum, conjTranspose_single]
    simp only [t, ← Finset.smul_sum, Finset.sum_sub_distrib]
    rw [← b, ← a, hX.1]
    module
  have off {j k : Fin n} (h : j ≠ k) : t j k ∈ comms n := by
    have : t j k = (1 / 2 : ℝ) • ((X j k).re • P j k + (X j k).im • Q j k) := by
      simp only [t]
      congr 1
      exact entry j k (X j k)
    rw [this]
    exact Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ (hP h))
      (Submodule.smul_mem _ _ (hQ h)))
  have diag (j : Fin n) : t j j = e j := by
    exact entry' j (X j j)
  -- the diagonal, as the imaginary parts have the sum `0`
  have tr : ∑ j, (X j j).im = 0 := by
    have := congrArg Complex.im hX.2
    simpa [trace] using this
  have dg : ∑ j, e j = ∑ j, (X j j).im • R j o := by
    have z : ∑ j, (X j j).im • (single o o Complex.I : M n) = 0 := by
      rw [← Finset.sum_smul, tr, zero_smul]
    simp only [R, smul_sub, Finset.sum_sub_distrib, z, sub_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [e, smul_single, Complex.real_smul]
  have dgm : ∑ j, e j ∈ comms n := by
    rw [dg]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hR j o)
  rw [← sum1]
  have split : ∑ j, ∑ k, t j k = ∑ j, ∑ k ∈ Finset.univ.erase j, t j k + ∑ j, e j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← diag j, Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  rw [split]
  exact add_mem (Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k hk =>
    off (Finset.ne_of_mem_erase hk).symm) dgm

/-! ### Step 2: the special unitary group -/

abbrev SU (n : ℕ) := specialUnitaryGroup (Fin n) ℂ

/-- `SU(n)` as a subgroup of the invertible matrices. -/
def G (n : ℕ) : Subgroup (M n)ˣ where
  carrier := {u | u.val ∈ SU n}
  one_mem' := (SU n).one_mem
  mul_mem' := fun ha hb => (SU n).mul_mem ha hb
  inv_mem' := by
    intro u hu
    have h : (star u.val) * u.val = 1 := mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp hu).1
    have e : u⁻¹.val = star u.val := by
      calc _ = star u.val * u.val * u⁻¹.val := by rw [h, one_mul]
        _ = _ := by rw [mul_assoc, u.mul_inv, mul_one]
    change u⁻¹.val ∈ SU n
    rw [e]
    exact (star (⟨u.val, hu⟩ : SU n)).2

lemma G_closed : IsClosed (G n : Set (M n)ˣ) :=
  isClosed_specialUnitaryGroup.preimage Units.continuous_val

/-- The circle as a group of invertible `1` by `1` matrices. -/
def H : Subgroup ℂˣ where
  carrier := {z | ‖z.val‖ = 1}
  one_mem' := norm_one
  mul_mem' := by
    intro a b ha hb
    change ‖a.val * b.val‖ = 1
    rw [norm_mul, show ‖a.val‖ = 1 from ha, show ‖b.val‖ = 1 from hb, one_mul]
  inv_mem' := by
    intro a ha
    change ‖(a⁻¹).val‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, show ‖a.val‖ = 1 from ha, inv_one]

lemma H_closed : IsClosed (H : Set ℂˣ) :=
  isClosed_eq Units.continuous_val.norm continuous_const

/-- The exponentials of the matrices in `su(n)` lie in `SU(n)`. -/
lemma su_directions {X : M n} (hX : X ∈ su n) : X ∈ directions (G n) := by
  intro t
  have hs : star (t • X) = -(t • X) := by
    rw [star_eq_conjTranspose, conjTranspose_smul, hX.1, star_trivial, smul_neg]
  refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · change exp (t • X) * star (exp (t • X)) = 1
    have e : star (exp (t • X)) = exp (-(t • X)) := (star_exp _).trans (congrArg exp hs)
    rw [e]
    exact (Derivative.inv_exp (t • X)).1
  · refine (LinearOde.DeterminantTriangular.determinant (t • X)).trans ?_
    rw [trace_smul, hX.2, smul_zero, exp_zero]

/-- The angles of a special unitary matrix can be chosen with the sum `0`. -/
lemma angles (hn : 0 < n) (z : Fin n → Circle) (hz : ∏ i, (z i : ℂ) = 1) :
    ∃ θ : Fin n → ℝ, (∀ i, Complex.exp (θ i * Complex.I) = z i) ∧ ∑ i, θ i = 0 := by
  let o : Fin n := ⟨0, hn⟩
  let a : Fin n → ℝ := fun i => Complex.arg (z i)
  have ha (i : Fin n) : Complex.exp (a i * Complex.I) = z i := by
    have := Complex.norm_mul_exp_arg_mul_I (z i)
    rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at this
  have e : Complex.exp ((∑ i, a i : ℝ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, ← hz]
    exact Finset.prod_congr rfl fun i _ => ha i
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp e
  have hm : ∑ i, a i = m * (2 * Real.pi) := by
    refine Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero ?_)
    rw [hm]; push_cast; ring
  refine ⟨fun i => a i - if i = o then m * (2 * Real.pi) else 0, fun i => ?_, ?_⟩
  · beta_reduce
    by_cases h : i = o
    · rw [ite_eq_left h, ← ha i]
      refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨-m, ?_⟩
      push_cast; ring
    · rw [ite_eq_right h, sub_zero, ha]
  · rw [Finset.sum_sub_distrib, hm]; simp

/-- Every element of `SU(n)` is the exponential of a matrix in `su(n)`. -/
lemma surjective (hn : 0 < n) (g : SU n) : ∃ X ∈ su n, exp X = g.val := by
  obtain ⟨gu, gd⟩ := mem_specialUnitaryGroup_iff.mp g.2
  obtain ⟨s, z, h⟩ := Torus.diagonalise (⟨g.val, gu⟩ : Torus.U n)
  have h : g.val = s.val * diagonal (fun i => (z i : ℂ)) * star s.val := congrArg Subtype.val h
  have s1 : s.val * star s.val = 1 := mem_unitaryGroup_iff.mp s.2
  have s2 : star s.val * s.val = 1 := mem_unitaryGroup_iff'.mp s.2
  have pz : ∏ i, (z i : ℂ) = 1 := by
    rw [← det_diagonal, ← gd, h, det_mul, det_mul, mul_right_comm, ← det_mul, s1, det_one, one_mul]
  obtain ⟨θ, hθ, sθ⟩ := angles hn z pz
  let Y : M n := diagonal fun i => θ i * Complex.I
  have hY : Yᴴ = -Y := by
    rw [diagonal_conjTranspose, diagonal_neg]
    congr 1; funext i
    simp
  let S : (M n)ˣ := ⟨s.val, star s.val, s1, s2⟩
  refine ⟨S.val * Y * S⁻¹.val, ⟨?_, ?_⟩, ?_⟩
  · change (s.val * Y * star s.val)ᴴ = -(s.val * Y * star s.val)
    rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hY]
    noncomm_ring
  · rw [trace_mul_comm, ← mul_assoc, S.inv_mul, one_mul, trace_diagonal, ← Finset.sum_mul,
      ← Complex.ofReal_sum, sθ]
    simp
  · refine (Matrix.exp_units_conj S Y).trans ?_
    have eY : exp Y = diagonal fun i => (z i : ℂ) := by
      refine (Matrix.exp_diagonal _).trans ?_
      congr 1; funext i
      rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, hθ]
    rw [eY]; exact h.symm

/-- Step 2: a continuous homomorphism from `SU(n)` to the circle is trivial. -/
theorem special (hn : 0 < n) (φ : SU n →* Circle) (cφ : Continuous φ) (g : SU n) : φ g = 1 := by
  let ψ : G n →* H :=
    { toFun := fun g => ⟨Circle.toUnits (φ ⟨g.val.val, g.2⟩), Circle.norm_coe _⟩
      map_one' := Subtype.ext (Units.ext (by
        change ((φ 1 : Circle) : ℂ) = 1
        rw [map_one, Circle.coe_one]))
      map_mul' := fun a b => Subtype.ext (Units.ext (by
        change ((φ (⟨a.val.val, a.2⟩ * ⟨b.val.val, b.2⟩) : Circle) : ℂ) = _
        rw [map_mul, Circle.coe_mul]; rfl)) }
  have cψ : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    refine Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr ?_
    exact continuous_subtypeVal.comp (cφ.comp
      ((Units.continuous_val.comp continuous_subtypeVal).subtype_mk _))
  obtain ⟨D, hD, -, br⟩ := partA (unitalMatrix n) (Or.inr norm_one) G_closed H_closed ψ cψ
  -- the derivative vanishes on commutators, so on `su(n)`
  have zero (X : M n) (hX : X ∈ comms n) : ∃ h : X ∈ tangent (G n) G_closed, D ⟨X, h⟩ = 0 := by
    induction hX using Submodule.span_induction with
    | mem W h =>
      obtain ⟨Y, hY, Z, hZ, rfl⟩ := h
      have mY := su_directions hY
      have mZ := su_directions hZ
      refine ⟨bracket (G n) G_closed mY mZ, Subtype.ext ?_⟩
      refine (br ⟨Y, mY⟩ ⟨Z, mZ⟩ _ rfl).trans ?_
      rw [mul_comm, sub_self]; rfl
    | zero => exact ⟨zero_mem _, D.map_zero⟩
    | add X Y _ _ hX hY =>
      obtain ⟨a, ha⟩ := hX
      obtain ⟨b, hb⟩ := hY
      refine ⟨add_mem a b, ?_⟩
      have := D.map_add ⟨X, a⟩ ⟨Y, b⟩
      rw [ha, hb, add_zero] at this
      exact this
    | smul r X _ hX =>
      obtain ⟨a, ha⟩ := hX
      refine ⟨Submodule.smul_mem _ r a, ?_⟩
      have := D.map_smul r ⟨X, a⟩
      rw [ha, smul_zero] at this
      exact this
  obtain ⟨X, hX, e⟩ := surjective hn g
  obtain ⟨m, hm⟩ := zero X (spanned X hX)
  have h := congrArg (fun x : H => x.val.val) (hD ⟨X, m⟩ 1)
  change ((φ ⟨exp ((1 : ℝ) • X), _⟩ : Circle) : ℂ) = exp ((1 : ℝ) • (D ⟨X, m⟩).val) at h
  rw [hm] at h
  have h : ((φ ⟨exp ((1 : ℝ) • X), _⟩ : Circle) : ℂ) = 1 :=
    h.trans ((congrArg exp (smul_zero (1 : ℝ))).trans exp_zero)
  refine Circle.ext ?_
  rw [Circle.coe_one, ← h]
  congr 2
  refine Subtype.ext ?_
  change g.val = exp ((1 : ℝ) • X)
  rw [one_smul, e]

/-! ### Step 3: the unitary group -/

/-- The determinant of a unitary matrix as a point of the circle. -/
def detC (n : ℕ) : Torus.U n →* Circle where
  toFun g := ⟨g.val.det, mem_sphere_zero_iff_norm.mpr
    (CStarRing.norm_of_mem_unitary (det_of_mem_unitary g.2))⟩
  map_one' := Circle.ext (det_one (n := Fin n) (R := ℂ))
  map_mul' a b := Circle.ext (det_mul a.val b.val)

lemma detC_coe (g : Torus.U n) : (detC n g : ℂ) = g.val.det := rfl

lemma detC_cont : Continuous (detC n) :=
  (Continuous.matrix_det continuous_subtypeVal).subtype_mk _

/-- Step 3: a continuous homomorphism from `U(n)` to the circle is a power of the determinant. -/
theorem general (hn : 0 < n) (φ : Torus.U n →* Circle) (cφ : Continuous φ) :
    ∃ k : ℤ, ∀ g, φ g = detC n g ^ k := by
  let o : Fin n := ⟨0, hn⟩
  -- the matrix `diag(z, 1, …, 1)`
  let q : Circle → Torus.U n := fun z => Torus.dia (Function.update 1 o z)
  have q_mul (z w : Circle) : q (z * w) = q z * q w := by
    change Torus.dia _ = Torus.dia _ * Torus.dia _
    rw [← map_mul, ← Function.update_mul, one_mul]
  have q_one : q 1 = 1 := by
    change Torus.dia (Function.update 1 o 1) = 1
    have : Function.update (1 : Fin n → Circle) o 1 = 1 := Function.update_eq_self o 1
    rw [this, map_one]
  have q_cont : Continuous q := Torus.dia_cont.comp (continuous_const.update o continuous_id)
  have q_det (z : Circle) : detC n (q z) = z := by
    refine Circle.ext ?_
    rw [detC_coe]
    change (Torus.dia (Function.update 1 o z)).val.det = z
    rw [Torus.dia_val, det_diagonal, Finset.prod_eq_single o]
    · rw [Function.update_self]
    · intro i _ hi; rw [Function.update_of_ne hi]; rfl
    · simp
  -- `χ(e^{it}) = e^{ta}`
  obtain ⟨a, ha, -⟩ := line (fun t : ℝ => ((φ (q (Circle.exp t)) : Circle) : ℂ))
    (continuous_subtypeVal.comp (cφ.comp (q_cont.comp Circle.exp.continuous)))
    (by simp [q_one]) (fun s t => by simp [Circle.exp_add, q_mul])
  have ha (t : ℝ) : ((φ (q (Circle.exp t)) : Circle) : ℂ) = Complex.exp (t * a) := by
    rw [Complex.exp_eq_exp_ℂ, ← Complex.real_smul]; exact ha t
  -- `t = 2π` gives an integer
  obtain ⟨k, hk⟩ : ∃ k : ℤ, a = k * Complex.I := by
    have := ha (2 * Real.pi)
    rw [Circle.exp_two_pi, q_one, map_one, Circle.coe_one] at this
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp this.symm
    refine ⟨k, ?_⟩
    have p : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
    refine mul_left_cancel₀ p ?_
    push_cast at hk
    rw [hk]; ring
  refine ⟨k, fun g => ?_⟩
  set z := detC n g with hz
  -- `g diag(z, 1, …, 1)⁻¹` lies in `SU(n)`
  let ι : SU n →* Torus.U n := Submonoid.inclusion inf_le_left
  have one : φ (g * (q z)⁻¹) = 1 := by
    have m : (g * (q z)⁻¹).val ∈ SU n := by
      refine mem_specialUnitaryGroup_iff.mpr ⟨(g * (q z)⁻¹).2, ?_⟩
      rw [← detC_coe, map_mul, map_inv, q_det, ← hz, mul_inv_cancel, Circle.coe_one]
    exact special hn (φ.comp ι) (cφ.comp (continuous_subtypeVal.subtype_mk _)) ⟨_, m⟩
  have e : φ g = φ (q z) := by
    rw [map_mul, map_inv, mul_inv_eq_one] at one; exact one
  obtain ⟨t, ht⟩ : ∃ t : ℝ, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
  rw [e, ← ht]
  refine Circle.ext ?_
  rw [ha, hk, Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_intCast_mul]
  congr 1; ring

/-- x.grp.lie.no-characters.solution. For `n ≥ 2` the group `SU(n)` has only the trivial
continuous homomorphism to the circle, and those of `U(n)` are the powers of the determinant. -/
theorem solution (hn : 2 ≤ n) :
    (∀ φ : SU n →* Circle, Continuous φ → ∀ g, φ g = 1) ∧
    ∀ φ : Torus.U n →* Circle, Continuous φ ↔ ∃ k : ℤ, ∀ g, ((φ g : Circle) : ℂ) = g.val.det ^ k := by
  refine ⟨fun φ cφ => special (by omega) φ cφ, fun φ => ⟨fun cφ => ?_, ?_⟩⟩
  · obtain ⟨k, h⟩ := general (by omega) φ cφ
    exact ⟨k, fun g => by rw [h, Circle.coe_zpow, detC_coe]⟩
  · rintro ⟨k, h⟩
    have : (φ : Torus.U n → Circle) = fun g => detC n g ^ k := funext fun g =>
      Circle.ext (by rw [h, Circle.coe_zpow, detC_coe])
    rw [this]
    exact detC_cont.zpow k

end Arche.Lessons.LieGroups.NoCharacters
