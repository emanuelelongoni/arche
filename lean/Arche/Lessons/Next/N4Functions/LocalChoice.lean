import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Tactic

/-!
Square roots around the circle: a choice that is possible near each point, but not on the whole space.
-/

namespace Arche.Lessons.Next.N4Functions.LocalChoice

open Metric ComplexConjugate

/-- The circle of all complex numbers of absolute value one, with the distance of the plane. -/
abbrev X : Type := sphere (0 : ℂ) 1

/-- The set `C_z` of the numbers `w` with `w² = z`. -/
def roots (z : X) : Set ℂ := {w | w ^ 2 = (z : ℂ)}

theorem norm_eq (z : X) : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2

theorem ne_zero (z : X) : (z : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_eq z])

/-- `C_z` consists of two different numbers `w` and `-w`. -/
theorem roots_eq_pair (z : X) : ∃ w : ℂ, w ≠ -w ∧ roots z = {w, -w} := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (n := 2) (by norm_num)
  refine ⟨w, fun h => ne_zero z ?_, ?_⟩
  · have : w = 0 := self_eq_neg.1 h
    rw [← hw, this]; norm_num
  · ext v
    simp only [roots, Set.mem_ofPred_eq, ← hw, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact sq_eq_sq_iff_eq_or_eq_neg

/-! ### Near each point a choice is possible -/

/-- The function `s(z) = w₀ (1 + u) / |1 + u|` with `u = z / z₀`. -/
noncomputable def near (z₀ : X) (w₀ : ℂ) (z : X) : ℂ :=
  w₀ * ((1 + (z : ℂ) / z₀) / (‖1 + (z : ℂ) / z₀‖ : ℝ))

theorem one_add_ne_zero {z₀ z : X} (h : z ≠ -z₀) : 1 + (z : ℂ) / z₀ ≠ 0 := by
  intro h0
  apply h
  apply Subtype.ext
  have := ne_zero z₀
  field_simp at h0
  rw [mul_zero] at h0
  simpa using eq_neg_of_add_eq_zero_right h0

/-- The function is continuous away from `-z₀`. -/
theorem near_continuous (z₀ : X) (w₀ : ℂ) :
    Continuous fun z : {z : X | z ≠ -z₀} => near z₀ w₀ z := by
  have hu : Continuous fun z : {z : X | z ≠ -z₀} => 1 + ((z : X) : ℂ) / z₀ := by fun_prop
  refine continuous_const.mul (hu.div (Complex.continuous_ofReal.comp hu.norm) fun z => ?_)
  exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (one_add_ne_zero z.2))

/-- `(1 + u)² = u |1 + u|²`, since `u ū = 1`. -/
theorem one_add_sq {u : ℂ} (hu : ‖u‖ = 1) : (1 + u) ^ 2 = u * ((‖1 + u‖ : ℝ) : ℂ) ^ 2 := by
  have h1 : u * conj u = 1 := by rw [Complex.mul_conj', hu]; norm_num
  have h2 : 1 + u = u * (1 + conj u) := by rw [mul_add, h1]; ring
  have h3 : (1 + u) * (1 + conj u) = ((‖1 + u‖ : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.mul_conj' (1 + u)]; simp
  calc (1 + u) ^ 2 = u * (1 + conj u) * (1 + u) := by rw [← h2]; ring
    _ = u * ((1 + u) * (1 + conj u)) := by ring
    _ = _ := by rw [h3]

/-- `s(z)² = z₀ u = z`. -/
theorem near_sq {z₀ z : X} {w₀ : ℂ} (hw : w₀ ^ 2 = z₀) (h : z ≠ -z₀) :
    near z₀ w₀ z ^ 2 = z := by
  have hu : ‖(z : ℂ) / z₀‖ = 1 := by rw [norm_div, norm_eq, norm_eq, div_one]
  have hn : ((‖1 + (z : ℂ) / z₀‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (one_add_ne_zero h))
  rw [near, mul_pow, div_pow, one_add_sq hu, mul_div_assoc, div_self (pow_ne_zero 2 hn), mul_one, hw,
    mul_div_cancel₀ _ (ne_zero z₀)]

/-! ### On the whole circle none is possible -/

/-- The circle is the image of an interval under `t ↦ (cos t, sin t)`, so it is connected. -/
theorem circle_connected : IsPreconnected (Set.univ : Set X) := by
  let p : ℝ → X := fun t => ⟨Real.cos t + Real.sin t * Complex.I, by
    rw [mem_sphere_zero_iff_norm]
    push_cast
    rw [← Complex.exp_mul_I, Complex.norm_exp_ofReal_mul_I]⟩
  have hp : Continuous p := Continuous.subtype_mk (by fun_prop) _
  have himage : p '' Set.Icc (-Real.pi) Real.pi = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ⟨Complex.arg z, ?_, Subtype.ext ?_⟩
    · exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    · have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
      rw [norm_eq, Complex.ofReal_one, one_mul, Complex.exp_mul_I] at this
      simpa [p] using this
  rw [← himage]
  exact isPreconnected_Icc.image p hp.continuousOn

/-- There is no continuous choice of a square root on the whole circle. -/
theorem no_choice (w : X → ℂ) (hw : Continuous w) (hsq : ∀ z, w z ^ 2 = z) : False := by
  have h0 : ∀ z, w z ≠ 0 := fun z h => ne_zero z (by rw [← hsq z, h]; norm_num)
  let q : X → ℂ := fun z => w (-z) / w z
  have hq : Continuous q := (hw.comp continuous_neg).div hw h0
  have hq2 : ∀ z, q z ^ 2 = -1 := fun z => by
    simp only [q]
    rw [div_pow, hsq, hsq, coe_neg_sphere, neg_div, div_self (ne_zero z)]
  -- `q` has only the values `i` and `-i`
  have hval : ∀ z, q z = Complex.I ∨ q z = -Complex.I := fun z =>
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [hq2, Complex.I_sq])
  -- so it is constant, because the circle is connected
  have hconst : ∀ z z', q z = q z' := by
    have hI : Complex.I ≠ -Complex.I := fun h => Complex.I_ne_zero (self_eq_neg.1 h)
    intro z z'
    by_contra hne
    have hopen : ∀ a b : ℂ, a ≠ b → (∀ z, q z = a ∨ q z = b) → IsOpen {z | q z = a} := by
      intro a b hab hz
      have : {z | q z = a} = {z | q z ≠ b} := by
        ext y
        exact ⟨fun h h' => hab (h.symm.trans h'), fun h => (hz y).resolve_right h⟩
      rw [this]
      exact isOpen_ne_fun hq continuous_const
    obtain ⟨y, -, h1, h2⟩ := circle_connected _ _ (hopen _ _ hI hval)
      (hopen _ _ hI.symm fun z => (hval z).symm) (fun z _ => hval z)
      (by
        rcases hval z with h | h
        · exact ⟨z, trivial, h⟩
        · exact ⟨z', trivial, (hval z').resolve_right fun h' => hne (h.trans h'.symm)⟩)
      (by
        rcases hval z with h | h
        · exact ⟨z', trivial, (hval z').resolve_left fun h' => hne (h.trans h'.symm)⟩
        · exact ⟨z, trivial, h⟩)
    exact hI (h1.symm.trans h2)
  -- but `q(-z) = 1 / q(z)`
  let z : X := ⟨1, by simp⟩
  have hinv : q (-z) = 1 / q z := by simp only [q, neg_neg, one_div_div]
  have hqz : q z ≠ 0 := div_ne_zero (h0 _) (h0 _)
  have h1 : q z ^ 2 = 1 := by
    rw [hconst (-z) z, eq_div_iff hqz] at hinv
    rw [sq, hinv]
  rw [hq2] at h1
  norm_num at h1

/-! ### What fails -/

/-- The mean of the two roots is `0`, which is no root: `C_z` is not convex. -/
theorem not_convex (z : X) : ¬ Convex ℝ (roots z) := by
  intro hc
  obtain ⟨w, -, hr⟩ := roots_eq_pair z
  have h := hc (hr ▸ Set.mem_insert w _ : w ∈ roots z)
    (hr ▸ Set.mem_insert_of_mem _ rfl : -w ∈ roots z)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • -w = 0 := by rw [smul_neg, add_neg_cancel]
  rw [h0] at h
  exact ne_zero z (by rw [← (h : (0 : ℂ) ^ 2 = z)]; norm_num)

/-! ### The claim -/

/-- Each point of `X` has an open neighbourhood `U` with a continuous choice `s : U → E`. -/
def LocalChoices {X E : Type} [TopologicalSpace X] [TopologicalSpace E] (C : X → Set E) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ s : U → E, Continuous s ∧ ∀ y : U, s y ∈ C y

/-- There is a continuous choice on the whole space. -/
def GlobalChoice {X E : Type} [TopologicalSpace X] [TopologicalSpace E] (C : X → Set E) : Prop :=
  ∃ s : X → E, Continuous s ∧ ∀ x, s x ∈ C x

/-- The claim of `top.functions.false-local-choice`. -/
def Claim : Prop :=
  ∀ (X : Type) [MetricSpace X] (m : ℕ) (C : X → Set (EuclideanSpace ℝ (Fin m))),
    LocalChoices C → GlobalChoice C

/-- `top.functions.false-local-choice.witness`: for the square roots on the circle the function
`w₀ (1 + u) / |1 + u|` is a continuous choice on the open set of all `z ≠ -z₀`, there is no continuous
choice on the whole circle, and no `C_z` is convex. With the complex numbers as points of the plane this
refutes the claim. -/
theorem false_local_choice :
    (∀ z : X, ∃ w : ℂ, w ≠ -w ∧ roots z = {w, -w}) ∧
    (∀ (z₀ : X) (w₀ : ℂ), w₀ ^ 2 = z₀ →
      IsOpen {z : X | z ≠ -z₀} ∧ z₀ ∈ {z : X | z ≠ -z₀} ∧
      (Continuous fun z : {z : X | z ≠ -z₀} => near z₀ w₀ z) ∧
      ∀ z : {z : X | z ≠ -z₀}, near z₀ w₀ z ∈ roots z) ∧
    ¬ GlobalChoice roots ∧ (∀ z, ¬ Convex ℝ (roots z)) ∧ ¬ Claim := by
  have hnear : ∀ (z₀ : X) (w₀ : ℂ), w₀ ^ 2 = z₀ →
      IsOpen {z : X | z ≠ -z₀} ∧ z₀ ∈ {z : X | z ≠ -z₀} ∧
      (Continuous fun z : {z : X | z ≠ -z₀} => near z₀ w₀ z) ∧
      ∀ z : {z : X | z ≠ -z₀}, near z₀ w₀ z ∈ roots z := by
    refine fun z₀ w₀ hw => ⟨isOpen_ne, fun h => ne_zero z₀ ?_, near_continuous z₀ w₀,
      fun z => near_sq hw z.2⟩
    exact self_eq_neg.1 (by simpa using congrArg (Subtype.val : X → ℂ) h)
  have hglobal : ¬ GlobalChoice roots := fun ⟨w, hw, hsq⟩ => no_choice w hw hsq
  refine ⟨roots_eq_pair, hnear, hglobal, not_convex, fun claim => hglobal ?_⟩
  let e := Complex.orthonormalBasisOneI.repr
  obtain ⟨s, hs, hC⟩ := claim X 2 (fun z => {v | e.symm v ∈ roots z}) fun z₀ => by
    obtain ⟨w₀, -, hr⟩ := roots_eq_pair z₀
    obtain ⟨h1, h2, h3, h4⟩ := hnear z₀ w₀ (hr ▸ Set.mem_insert w₀ _ : w₀ ∈ roots z₀)
    refine ⟨_, h1, h2, fun z => e (near z₀ w₀ z), e.continuous.comp h3, fun z => ?_⟩
    simpa using h4 z
  exact ⟨fun z => e.symm (s z), e.symm.continuous.comp hs, hC⟩

end Arche.Lessons.Next.N4Functions.LocalChoice
