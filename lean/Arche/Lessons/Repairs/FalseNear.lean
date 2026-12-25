import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic

/-! Square roots on the circle: a choice that is right near the identity and cannot be repaired. -/

namespace Arche.Lessons.Repairs.FalseNear

open Real Set Function

/-- The claim `grp.repairs.false-near`, word for word: the two groups only carry some topology. -/
def Claim : Prop :=
  ∀ (G Q : Type) [Group G] [Group Q] [TopologicalSpace G] [TopologicalSpace Q] (q : G →* Q),
    Surjective q → ∀ s : Q → G, (∀ x, q (s x) = x) → s 1 = 1 →
    (∃ U : Set Q, IsOpen U ∧ 1 ∈ U ∧ ContinuousOn s U ∧ ∀ x ∈ U, ∀ y ∈ U, s x * s y = s (x * y)) →
    ∃ σ : Q →* G, ∀ x, q (σ x) = x

/-- The weaker claim, for topological groups and a continuous homomorphism. It is false too. -/
def TopologicalClaim : Prop :=
  ∀ (G Q : Type) [Group G] [Group Q] [TopologicalSpace G] [TopologicalSpace Q]
    [IsTopologicalGroup G] [IsTopologicalGroup Q] (q : G →* Q), Continuous q →
    Surjective q → ∀ s : Q → G, (∀ x, q (s x) = x) → s 1 = 1 →
    (∃ U : Set Q, IsOpen U ∧ 1 ∈ U ∧ ContinuousOn s U ∧ ∀ x ∈ U, ∀ y ∈ U, s x * s y = s (x * y)) →
    ∃ σ : Q →* G, ∀ x, q (σ x) = x

/-- The squaring map of the circle. -/
noncomputable def p : Circle →* Circle := powMonoidHom 2

@[simp] lemma p_apply (z : Circle) : p z = z ^ 2 := rfl

/-- Half the angle, for the angle in `(-π, π]`. -/
noncomputable def s (z : Circle) : Circle := Circle.exp (Complex.arg z / 2)

/-- The elements with an angle strictly between `-π/2` and `π/2`. -/
def U : Set Circle := {z | ∃ θ : ℝ, -(π / 2) < θ ∧ θ < π / 2 ∧ z = Circle.exp θ}

lemma exp_pi : Circle.exp π = -1 := by
  ext; simp [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- Every element has exactly one angle in `(-π, π]`. -/
lemma angle (z : Circle) : ∃! θ : ℝ, (-π < θ ∧ θ ≤ π) ∧ Circle.exp θ = z := by
  refine ⟨Complex.arg z, ⟨⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, Circle.exp_arg z⟩, ?_⟩
  rintro θ ⟨⟨h1, h2⟩, rfl⟩
  exact (Circle.arg_exp h1 h2).symm

lemma s_exp {θ : ℝ} (h1 : -π < θ) (h2 : θ ≤ π) : s (Circle.exp θ) = Circle.exp (θ / 2) := by
  rw [s, Circle.arg_exp h1 h2]

lemma s_sq (z : Circle) : s z ^ 2 = z := by
  rw [s, sq, ← Circle.exp_add, add_halves, Circle.exp_arg]

lemma s_one : s 1 = 1 := by simp [s]

lemma sq_eq_one {z : Circle} (h : z ^ 2 = 1) : z = 1 ∨ z = -1 := by
  have h' : (z : ℂ) ^ 2 = 1 := by rw [← Circle.coe_pow, h, Circle.coe_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h'.trans (one_pow 2).symm) with h | h
  · exact .inl (Circle.ext h)
  · exact .inr (Circle.ext (by simpa using h))

lemma p_surjective : Surjective p := fun z => ⟨s z, s_sq z⟩

lemma p_kernel (z : Circle) : z ∈ p.ker ↔ z = 1 ∨ z = -1 := by
  rw [MonoidHom.mem_ker, p_apply]
  refine ⟨sq_eq_one, ?_⟩
  rintro (rfl | rfl) <;> simp

/-! ### Right near 1 -/

lemma mem_U (z : Circle) : z ∈ U ↔ 0 < (z : ℂ).re := by
  have key : 0 < (z : ℂ).re ↔ |Complex.arg z| < π / 2 := by
    rw [Complex.abs_arg_lt_pi_div_two_iff]; simp
  rw [key, abs_lt]
  constructor
  · rintro ⟨θ, h1, h2, rfl⟩
    rw [Circle.arg_exp (by linarith [pi_pos]) (by linarith [pi_pos])]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, h2, (Circle.exp_arg z).symm⟩

lemma U_open : IsOpen U := by
  have : U = {z : Circle | 0 < (z : ℂ).re} := Set.ext mem_U
  rw [this]
  exact isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtypeVal)

lemma one_mem_U : (1 : Circle) ∈ U := by rw [mem_U]; simp

lemma s_continuousOn : ContinuousOn s U := by
  intro z hz
  have h : ContinuousAt (fun z : Circle => Complex.arg (z : ℂ)) z :=
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (.inl ((mem_U z).mp hz)))).comp
      continuous_subtypeVal.continuousAt
  exact (Circle.exp.continuous.continuousAt.comp (h.div_const 2)).continuousWithinAt

/-- If the sum of the angles stays in `(-π, π]`, the product is right. -/
lemma right {θ φ : ℝ} (hθ : -π < θ ∧ θ ≤ π) (hφ : -π < φ ∧ φ ≤ π) (h : -π < θ + φ ∧ θ + φ ≤ π) :
    s (Circle.exp θ) * s (Circle.exp φ) = s (Circle.exp θ * Circle.exp φ) := by
  rw [← Circle.exp_add, s_exp hθ.1 hθ.2, s_exp hφ.1 hφ.2, s_exp h.1 h.2, ← Circle.exp_add, add_div]

lemma right_near : ∀ x ∈ U, ∀ y ∈ U, s x * s y = s (x * y) := by
  rintro _ ⟨θ, h1, h2, rfl⟩ _ ⟨φ, h3, h4, rfl⟩
  apply right <;> constructor <;> linarith [pi_pos]

/-! ### Where it is wrong -/

/-- Otherwise the angle of the product is `θ + φ - 2π` or `θ + φ + 2π`, and the sign is wrong. -/
lemma wrong {θ φ : ℝ} (hθ : -π < θ ∧ θ ≤ π) (hφ : -π < φ ∧ φ ≤ π)
    (h : ¬(-π < θ + φ ∧ θ + φ ≤ π)) :
    (Complex.arg (Circle.exp θ * Circle.exp φ : Circle) = θ + φ - 2 * π ∨
      Complex.arg (Circle.exp θ * Circle.exp φ : Circle) = θ + φ + 2 * π) ∧
    s (Circle.exp θ) * s (Circle.exp φ) = -s (Circle.exp θ * Circle.exp φ) := by
  rw [s_exp hθ.1 hθ.2, s_exp hφ.1 hφ.2, ← Circle.exp_add, ← Circle.exp_add]
  rcases lt_or_ge π (θ + φ) with h' | h'
  · have e : Circle.exp (θ + φ) = Circle.exp (θ + φ - 2 * π) := (Circle.exp_sub_two_pi _).symm
    have l : -π < θ + φ - 2 * π := by linarith
    have u : θ + φ - 2 * π ≤ π := by linarith [hθ.2, hφ.2]
    refine ⟨.inl (by rw [e, Circle.arg_exp l u]), ?_⟩
    rw [e, s_exp l u, show θ / 2 + φ / 2 = (θ + φ - 2 * π) / 2 + π by ring, Circle.exp_add, exp_pi,
      mul_neg_one]
  · have h'' : θ + φ ≤ -π := by by_contra hc; exact h ⟨not_le.mp hc, h'⟩
    have e : Circle.exp (θ + φ) = Circle.exp (θ + φ + 2 * π) := (Circle.exp_add_two_pi _).symm
    have l : -π < θ + φ + 2 * π := by linarith [hθ.1, hφ.1]
    have u : θ + φ + 2 * π ≤ π := by linarith
    refine ⟨.inr (by rw [e, Circle.arg_exp l u]), ?_⟩
    rw [e, s_exp l u, show (θ + φ + 2 * π) / 2 = θ / 2 + φ / 2 + π by ring, Circle.exp_add _ π,
      exp_pi, mul_neg_one, neg_neg]

/-- The exact description of the right products. -/
lemma right_iff {θ φ : ℝ} (hθ : -π < θ ∧ θ ≤ π) (hφ : -π < φ ∧ φ ≤ π) :
    s (Circle.exp θ) * s (Circle.exp φ) = s (Circle.exp θ * Circle.exp φ) ↔
      -π < θ + φ ∧ θ + φ ≤ π := by
  refine ⟨fun h => ?_, right hθ hφ⟩
  by_contra hc
  exact Circle.neg_ne_self _ ((wrong hθ hφ hc).2.symm.trans h)

/-- The example: `s(-1)` is `i`, and `i · i = -1`, but `s((-1)(-1)) = s(1) = 1`. -/
lemma minus_one : ((s (-1) : Circle) : ℂ) = Complex.I ∧ s (-1) * s (-1) = -1 ∧
    s ((-1) * (-1)) = 1 := by
  refine ⟨?_, by rw [← sq, s_sq], by simp [s_one]⟩
  rw [← exp_pi, s_exp (by linarith [pi_pos]) le_rfl, Circle.coe_exp]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

/-! ### Why it cannot be repaired -/

/-- No function that chooses square roots is a homomorphism. -/
lemma no_homomorphism (r : Circle → Circle) (hr : ∀ z, r z ^ 2 = z) :
    ¬∃ σ : Circle →* Circle, ⇑σ = r := by
  rintro ⟨σ, rfl⟩
  have h1 : σ (-1) * σ (-1) = 1 := by rw [← map_mul, neg_mul_neg, one_mul, map_one]
  have h2 := hr (-1)
  rw [sq, h1] at h2
  exact Circle.neg_ne_self 1 h2.symm

/-- A continuous function on `[0, π]` with no values but `1` and `-1` has the same value at the
ends: otherwise it would take the value `0`. -/
lemma constant (g : ℝ → Circle) (hg : Continuous g) (h : ∀ θ, g θ = 1 ∨ g θ = -1) (h0 : g 0 = 1) :
    g π = 1 := by
  rcases h π with h1 | h1
  · exact h1
  exfalso
  have hc : Continuous fun θ => (g θ : ℂ).re :=
    Complex.continuous_re.comp (continuous_subtypeVal.comp hg)
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' pi_pos.le hc.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ by simp [h0, h1])
  rcases h θ with h2 | h2 <;> simp [h2] at hθ

/-- The case `r(1) = 1`, with the function `g(θ) = r(e^{iθ})² r(e^{2iθ})⁻¹`. -/
lemma no_continuous_normalised (r : Circle → Circle) (hc : Continuous r) (hr : ∀ z, r z ^ 2 = z)
    (h1 : r 1 = 1) : False := by
  let g : ℝ → Circle := fun θ => r (Circle.exp θ) ^ 2 * (r (Circle.exp (2 * θ)))⁻¹
  have hg : Continuous g := by fun_prop
  have hsq (θ : ℝ) : g θ ^ 2 = 1 := by
    simp only [g]
    rw [mul_pow, inv_pow, hr, hr, two_mul, Circle.exp_add, sq, mul_inv_cancel]
  have h0 : g 0 = 1 := by simp [g, h1]
  have hπ : g π = -1 := by simp only [g]; rw [hr, exp_pi, Circle.exp_two_pi, h1, inv_one, mul_one]
  have := constant g hg (fun θ => sq_eq_one (hsq θ)) h0
  exact Circle.neg_ne_self 1 (hπ.symm.trans this)

/-- There is not even a continuous choice of square roots. -/
lemma no_continuous (r : Circle → Circle) (hr : ∀ z, r z ^ 2 = z) : ¬Continuous r := by
  intro hc
  rcases sq_eq_one (hr 1) with h1 | h1
  · exact no_continuous_normalised r hc hr h1
  · refine no_continuous_normalised (fun z => -r z) ?_ (fun z => by simp [hr]) (by simp [h1])
    have : (fun z => -r z) = fun z => (-1) * r z := by funext z; simp
    rw [this]; fun_prop

/-! ### What is true -/

/-- A homomorphism that lifts each element of a set of generators is a section. -/
lemma generators {G Q : Type*} [Group G] [Group Q] (q : G →* Q) (σ : Q →* G) (S : Set Q)
    (hS : Subgroup.closure S = ⊤) (h : ∀ x ∈ S, q (σ x) = x) (x : Q) : q (σ x) = x :=
  DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense hS (f := q.comp σ) (g := MonoidHom.id Q) h) x

/-- Every relation between the generators then holds for the lifts. -/
lemma relations {G Q : Type*} [Group G] [Group Q] (σ : Q →* G) (S : Set Q) (w : FreeGroup S)
    (h : FreeGroup.lift (fun x : S => (x : Q)) w = 1) :
    FreeGroup.lift (fun x : S => σ x) w = 1 := by
  have : FreeGroup.lift (fun x : S => σ x) = σ.comp (FreeGroup.lift (fun x : S => (x : Q))) := by
    ext x; simp
  rw [this, MonoidHom.comp_apply, h, map_one]

/-- The lifts of `-1` are `i` and `-i`, and the relation `(-1)² = 1` holds for neither. -/
lemma lifts_of_minus_one (w : Circle) :
    (p w = -1 ↔ (w : ℂ) = Complex.I ∨ (w : ℂ) = -Complex.I) ∧ (p w = -1 → w ^ 2 ≠ 1) := by
  constructor
  · rw [p_apply, ← sq_eq_sq_iff_eq_or_eq_neg, Complex.I_sq, ← Circle.coe_inj]
    simp
  · intro h h'
    exact Circle.neg_ne_self 1 (h.symm.trans h')

/-- `grp.repairs.false-near.witness`: halving the angle is right near `1`, its right products are
those with a sum of angles in `(-π, π]`, and no choice of square roots is a homomorphism or
continuous. -/
theorem witness :
    (Surjective p ∧ ∀ z, z ∈ p.ker ↔ z = 1 ∨ z = -1) ∧
    ((∀ z, p (s z) = z) ∧ s 1 = 1 ∧
      ∀ θ : ℝ, -π < θ → θ ≤ π → s (Circle.exp θ) = Circle.exp (θ / 2)) ∧
    (IsOpen U ∧ 1 ∈ U ∧ ContinuousOn s U ∧ ∀ x ∈ U, ∀ y ∈ U, s x * s y = s (x * y)) ∧
    (∀ θ φ : ℝ, -π < θ ∧ θ ≤ π → -π < φ ∧ φ ≤ π →
      (s (Circle.exp θ) * s (Circle.exp φ) = s (Circle.exp θ * Circle.exp φ) ↔
        -π < θ + φ ∧ θ + φ ≤ π) ∧
      (¬(-π < θ + φ ∧ θ + φ ≤ π) →
        s (Circle.exp θ) * s (Circle.exp φ) = -s (Circle.exp θ * Circle.exp φ))) ∧
    (∀ r : Circle → Circle, (∀ z, r z ^ 2 = z) →
      (¬∃ σ : Circle →* Circle, ⇑σ = r) ∧ ¬Continuous r) ∧
    ¬Claim ∧ ¬TopologicalClaim := by
  have near : IsOpen U ∧ 1 ∈ U ∧ ContinuousOn s U ∧ ∀ x ∈ U, ∀ y ∈ U, s x * s y = s (x * y) :=
    ⟨U_open, one_mem_U, s_continuousOn, right_near⟩
  refine ⟨⟨p_surjective, p_kernel⟩, ⟨s_sq, s_one, fun _ => s_exp⟩, near,
    fun θ φ hθ hφ => ⟨right_iff hθ hφ, fun h => (wrong hθ hφ h).2⟩,
    fun r hr => ⟨no_homomorphism r hr, no_continuous r hr⟩, fun h => ?_, fun h => ?_⟩
  · obtain ⟨σ, hσ⟩ := h Circle Circle p p_surjective s s_sq s_one ⟨U, near⟩
    exact no_homomorphism σ hσ ⟨σ, rfl⟩
  · obtain ⟨σ, hσ⟩ := h Circle Circle p (continuous_pow 2) p_surjective s s_sq s_one ⟨U, near⟩
    exact no_homomorphism σ hσ ⟨σ, rfl⟩

end Arche.Lessons.Repairs.FalseNear
