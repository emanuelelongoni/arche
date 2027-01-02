import Arche.Lessons.Astra.ProbFamilies1.Selection
import Arche.Lessons.Astra.ProbFamilies1.Shared


namespace Arche.Lessons.Astra.ProbFamilies1.TwoClasses

open Shared Real MeasureTheory
noncomputable section

/-- Bayes weights for a binary parameter, with positive class weights w₁ and w₀. -/
def posterior (w₁ w₀ u v : ℝ) := w₁ * exp u / (w₁ * exp u + w₀ * exp v)

lemma odds {w₁ w₀ : ℝ} (h₁ : 0 < w₁) (h₀ : 0 < w₀) (u v : ℝ) :
    posterior w₁ w₀ u v = 1 / (1 + exp (-(log (w₁ / w₀) + u - v))) := by
  rw [posterior,exp_neg,exp_sub,exp_add,exp_log (by positivity)]
  field_simp

/-- Both posterior identities, independently of whether slopes are identifiable. -/
theorem identities {d : ℕ} (η₀ η₁ t : Fin d → ℝ) (A : (Fin d → ℝ) → ℝ)
    {q s₀ s₁ : ℝ} (hp : 0 < q) (hq : q < 1) (hs : 0 < s₀) (hr : 0 < s₁) :
    let a := log (q / (1 - q)) - A η₁ + A η₀
    let b := η₁ - η₀
    let u := η₁ ⬝ᵥ t - A η₁
    let v := η₀ ⬝ᵥ t - A η₀
    posterior q (1-q) u v = 1 / (1 + exp (-(a + b ⬝ᵥ t))) ∧
    posterior (q*s₁) ((1-q)*s₀) u v = 1 / (1 + exp (-(a + log (s₁/s₀) + b ⬝ᵥ t))) := by
  dsimp only
  have hn := sub_pos.mpr hq
  rw [odds hp hn, odds (mul_pos hp hr) (mul_pos hn hs), sub_dotProduct,
    mul_div_mul_comm, log_mul (by positivity) (by positivity)]
  constructor <;> congr 5 <;> ring

/-- One point, unit mass, constant zero statistic. Every parameter is admissible
and gives the same density. Even with η₀ fixed, η₁ − η₀ can be arbitrary. -/
theorem example_flat (η : Fin 1 → ℝ) :
    let μ := Measure.dirac ()
    let T := fun _ : Unit => (0 : Fin 1 → ℝ)
    η ∈ H μ T ∧ exp (η ⬝ᵥ T () - A μ T η) = 1 := by
  simp [H,weight,A,Z]


variable {X : Type*} [MeasurableSpace X] {d : ℕ} (μ : Measure X) (T : X → Fin d → ℝ)

def share (q s₀ s₁ : ℝ) := q*s₁/(q*s₁+(1-q)*s₀)
def component (η : Fin d → ℝ) (w : ℝ) (x : X) :=
  w * exp (η ⬝ᵥ T x - A μ T η)

/-- The joint law specified by the two measures on the class slices. -/
def study (η₀ η₁ : Fin d → ℝ) (q s₀ s₁ : ℝ) :=
  let m := share q s₀ s₁
  (μ.withDensity (fun x => ENNReal.ofReal (component μ T η₁ m x)),
   μ.withDensity (fun x => ENNReal.ofReal (component μ T η₀ (1-m) x)))

def intercept (η₀ η₁ : Fin d → ℝ) (q : ℝ) :=
  log (q/(1-q)) - A μ T η₁ + A μ T η₀

variable {μ T} [SigmaFinite μ]

private lemma recover (hT : Measurable T) {η ξ : Fin d → ℝ} {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (e : μ.withDensity (fun x => ENNReal.ofReal (component μ T η u x)) =
         μ.withDensity (fun x => ENNReal.ofReal (component μ T ξ v x))) :
    ∀ᵐ x ∂μ, component μ T η u x = component μ T ξ v x := by
  have m (a : Fin d → ℝ) (b : ℝ) :
      Measurable (fun x => ENNReal.ofReal (component μ T a b x)) := by
    unfold component dotProduct
    fun_prop
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite (m η u).aemeasurable
    (m ξ v).aemeasurable).mp e] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (by unfold component; positivity)
    (by unfold component; positivity)).mp hx

private lemma bounds {q s₀ s₁ : ℝ} (hp : 0 < q) (hq : q < 1)
    (hs : 0 < s₀) (hr : 0 < s₁) : 0 < share q s₀ s₁ ∧ 0 < 1 - share q s₀ s₁ := by
  have h := sub_pos.mpr hq
  unfold share
  exact ⟨by positivity, sub_pos.mpr ((div_lt_one (by positivity)).mpr
    (lt_add_of_pos_right _ (by positivity)))⟩

def sig (a : ℝ) := 1 / (1 + exp (-a))

omit [SigmaFinite μ] in
private lemma selected (η₀ η₁ : Fin d → ℝ) {q s₀ s₁ : ℝ} (hp : 0 < q) (hq : q < 1)
    (hs : 0 < s₀) (hr : 0 < s₁) (x : X) :
    let m := share q s₀ s₁
    let u := component μ T η₁ m x
    let v := component μ T η₀ (1-m) x
    u/(u+v) = sig (intercept μ T η₀ η₁ q + log (s₁/s₀) + (η₁-η₀) ⬝ᵥ T x) := by
  have h := sub_pos.mpr hq
  refine Eq.trans ?_ (identities η₀ η₁ (T x) (A μ T) hp hq hs hr).2
  have ee : 1 - share q s₀ s₁ = (1-q)*s₀/(q*s₁+(1-q)*s₀) := by
    unfold share; field_simp; ring
  rw [ee]
  unfold component share posterior
  field_simp

theorem certificate (hT : Measurable T) (η₀ η₁ : Fin d → ℝ)
    {q s₀ s₁ : ℝ} (hp : 0 < q) (hq : q < 1) (hs : 0 < s₀) (hr : 0 < s₁) :
    (∀ x, let a := intercept μ T η₀ η₁ q
          let b := η₁ - η₀
          let u := η₁ ⬝ᵥ T x - A μ T η₁
          let v := η₀ ⬝ᵥ T x - A μ T η₀
          posterior q (1-q) u v = sig (a + b ⬝ᵥ T x) ∧
          posterior (q*s₁) ((1-q)*s₀) u v = sig (a + log (s₁/s₀) + b ⬝ᵥ T x)) ∧
    ((∀ (u : ℝ) (v : Fin d → ℝ), (∀ᵐ x ∂μ, u + v ⬝ᵥ T x = 0) → u = 0 ∧ v = 0) →
      ∀ (ξ₀ ξ₁ : Fin d → ℝ) (p t₀ t₁ : ℝ), 0 < p → p < 1 → 0 < t₀ → 0 < t₁ →
        study μ T η₀ η₁ q s₀ s₁ = study μ T ξ₀ ξ₁ p t₀ t₁ →
        intercept μ T η₀ η₁ q + log (s₁/s₀) = intercept μ T ξ₀ ξ₁ p + log (t₁/t₀) ∧
        η₁ - η₀ = ξ₁ - ξ₀) ∧
    (∀ p : ℝ, 0 < p → p < 1 → ∃ t₀ t₁ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 < t₁ ∧ t₁ ≤ 1 ∧
      study μ T η₀ η₁ p t₀ t₁ = study μ T η₀ η₁ q s₀ s₁ ∧
      (p ≠ q → intercept μ T η₀ η₁ p ≠ intercept μ T η₀ η₁ q)) := by
  refine ⟨fun x => identities η₀ η₁ (T x) (A μ T) hp hq hs hr, ?_, ?_⟩
  · intro full ξ₀ ξ₁ p t₀ t₁ pp pq ps pr eq
    have b := bounds hp hq hs hr
    have c := bounds pp pq ps pr
    have e₁ := recover hT b.1 c.1 (congrArg Prod.fst eq)
    have e₀ := recover hT b.2 c.2 (congrArg Prod.snd eq)
    apply And.imp sub_eq_zero.mp sub_eq_zero.mp
    apply full
    filter_upwards [e₁,e₀] with x hx hy
    have e := selected (μ := μ) (T := T) η₀ η₁ hp hq hs hr x
    dsimp only at e
    rw [hx, hy, selected ξ₀ ξ₁ pp pq ps pr x] at e
    simp only [sig,one_div,inv_inj,add_right_inj] at e
    have he := congrArg Real.log e
    rw [log_exp,log_exp] at he
    rw [sub_dotProduct]
    linarith
  · intro p pp pq
    obtain ⟨t₀,t₁,h,k,l,m,e,n⟩ := Selection.changeShare hp hq hs hr pp pq
    refine ⟨t₀,t₁,h,k,l,m,?_,?_⟩
    · change share p t₀ t₁ = share q s₀ s₁ at e
      simp only [study,e]
    · intro hn eq
      unfold intercept at eq
      exact n hn (by linarith)

end
end Arche.Lessons.Astra.ProbFamilies1.TwoClasses
