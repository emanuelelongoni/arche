import Arche.Lessons.Astra.AnaEndsTwoEnds3.Lengths

/-! # The tones of a hanging chain -/

noncomputable section
namespace Arche.Lessons.Astra.AnaEndsTwoEnds3.Chain

open Set Filter Topology MeasureTheory Shared Kernel Green Modes Spectrum

open scoped InnerProductSpace Real

lemma multiples (l c : ℂ) : Sol l (c • Y l) (c • V l) ∧ BoundedEnd (c • Y l) := by
  refine ⟨fun x hx ↦ ?_, bounded_Y c l⟩
  obtain ⟨p,q⟩ := solY l x hx
  constructor
  · convert p.const_mul c using 1
    simp [mul_div_assoc]
  convert q.const_mul c using 1
  simp [mul_left_comm]

def swing (ω : ℝ) (u : Fn) (t x : ℝ) := u x * (Real.cos (ω*t) : ℂ)

lemma acceleration (u : Fn) (ω t x : ℝ) :
    deriv (deriv (fun s ↦ swing ω u s x)) t = -(ω:ℂ)^2 * swing ω u t x := by
  have h (s : ℝ) : HasDerivAt (fun s ↦ ω*s) ω s := by
    simpa using (hasDerivAt_id' s).const_mul ω
  have e : deriv (fun s ↦ swing ω u s x) =
      fun s ↦ (-u x * (ω:ℂ)) * (Real.sin (ω*s) : ℂ) := by
    funext s
    unfold swing
    rw [((h s).cos.ofReal_comp.const_mul (u x)).deriv]
    simp only [Complex.ofReal_mul,Complex.ofReal_neg]
    ring
  rw [e,((h t).sin.ofReal_comp.const_mul (-u x * (ω:ℂ))).deriv]
  simp only [swing,Complex.ofReal_mul]
  ring

/-- With height ℓx and unit mass per length the pull is gℓx.
The transverse force is thus g times the normalized flux. In the
linear model its x derivative equals ℓ times the acceleration. -/
def Motion (ℓ g ω : ℝ) (u v : Fn) : Prop :=
  ∀ t x : ℝ, x ∈ J →
    HasDerivWithinAt (swing ω u t) (swing ω v t x / (x : ℂ)) J x ∧
    HasDerivWithinAt (swing ω v t)
      ((ℓ:ℂ) / g * deriv (deriv (fun s ↦ swing ω u s x)) t) J x

lemma separation (ℓ g ω : ℝ) (u v : Fn) :
    Motion ℓ g ω u v ↔ Sol ↑(ℓ * ω^2 / g) u v := by
  have d (t x : ℝ) : (ℓ:ℂ) / g * deriv (deriv (fun s ↦ swing ω u s x)) t =
      -↑(ℓ * ω^2 / g) * swing ω u t x := by
    rw [acceleration]
    push_cast
    ring
  constructor
  · intro h x hx
    have q := h 0 x hx
    rw [d] at q
    simpa [swing,show swing ω u 0 = u by ext; simp [swing],
      show swing ω v 0 = v by ext; simp [swing]] using q
  intro s t x hx
  rw [d]
  obtain ⟨p,q⟩ := s x hx
  constructor
  · convert p.mul_const (Real.cos (ω*t) : ℂ) using 1
    · rfl
    unfold swing
    ring
  convert q.mul_const (Real.cos (ω*t) : ℂ) using 1
  · rfl
  unfold swing
  ring

def Threads (m : ℕ → ℝ) : Prop := ∀ ℓ g : ℝ, 0 < ℓ → 0 < g →
  (∀ ω : ℝ, (∃ u v, Motion ℓ g ω u v ∧ BoundedEnd u ∧ ¬ EqOn u 0 J ∧ u 1 = 0) ↔
    ∃ n, ω^2 = g * m n / ℓ) ∧
  (∀ n, 0 < ℓ / m n ∧ g * m n / ℓ = g / (ℓ / m n)) ∧
  HasSum (fun n ↦ ℓ / m n) ℓ

lemma physical {m : ℕ → ℝ} (h : Roots m) (t : HasSum (fun n ↦ (m n)⁻¹) 1) :
    Threads m := by
  intro ℓ g l p
  refine ⟨?_,?_,?_⟩
  · intro ω
    simp_rw [separation,zeros_solution,h.2.2.2,Complex.ofReal_inj]
    apply exists_congr
    intro n
    rw [div_eq_iff p.ne',eq_div_iff l.ne',mul_comm ℓ,mul_comm (m n)]
  · intro n
    exact ⟨div_pos l (h.1 n),by rw [div_div_eq_mul_div]⟩
  simpa only [div_eq_mul_inv,mul_one] using t.mul_left ℓ


/-- The singular boundary problem, its complete spectrum and the chain
application. Index 0 is the first tone. A vector `mode l` is the L² class
of x ↦ B(lx). In (c) each coefficient is chosen independently. -/
theorem certificate :
    (∀ z, HasSum (fun n : ℕ ↦ (-z)^n / (n.factorial:ℂ)^2) (B z)) ∧
    (∀ l c : ℂ, Sol l (c • Y l) (c • V l) ∧ BoundedEnd (c • Y l)) ∧
    (∀ l u v, Sol l u v →
      (BoundedEnd u ↔ ∃ c : ℂ, EqOn u (c • Y l) J) ∧
      (¬ BoundedEnd u → Tendsto (fun x ↦ ‖u x‖) (𝓝[>] (0:ℝ)) atTop)) ∧
    (∀ l, (∃ u v, Sol l u v ∧ BoundedEnd u ∧ ¬ EqOn u 0 J ∧ u 1 = 0) ↔ B l = 0) ∧
    ∃ m : ℕ → ℝ, Roots m ∧
      (∀ n, {x | x ∈ Ioo (0:ℝ) 1 ∧ Y ↑(m n) x = 0} =
        (fun j ↦ m j / m n) '' (Iio n) ∧
        {x | x ∈ Ioo (0:ℝ) 1 ∧ Y ↑(m n) x = 0}.ncard = n) ∧
      (∀ n, mode ↑(m n) ≠ 0 ∧ mode ↑(m n) =ᵐ[μ] Y ↑(m n)) ∧
      (∀ i j, i ≠ j → ⟪mode ↑(m i),mode ↑(m j)⟫_ℂ = 0) ∧
      (∀ c : ℕ → ℂ, (∀ n, ‖c n • mode ↑(m n)‖ = 1) →
        ∃ b : HilbertBasis ℕ ℂ H, ∀ n, b n = c n • mode ↑(m n)) ∧
      HasSum (fun n ↦ 1 / m n) 1 ∧ Threads m ∧
      (m 0)⁻¹ ∈ Ioo (0.6915:ℝ) 0.6925 ∧
      (m 1)⁻¹ ∈ Ioo (0.1305:ℝ) 0.1315 ∧
      (m 2)⁻¹ ∈ Ioo (0.0525:ℝ) 0.0535 := by
  obtain ⟨m,e,h,E,t,q⟩ := Spectrum.spectrum
  exact ⟨sumB,multiples,fun _ _ _ ↦ classify,zeros_solution,m,h,nodes h,
    fun _ ↦ ⟨nzMode _,coeMode _⟩,fun _ _ ↦ Spectrum.orthogonal h,Spectrum.arbitrary h e E,
    by simpa only [one_div] using t,physical h t,Lengths.first_three h q⟩

end Arche.Lessons.Astra.AnaEndsTwoEnds3.Chain
