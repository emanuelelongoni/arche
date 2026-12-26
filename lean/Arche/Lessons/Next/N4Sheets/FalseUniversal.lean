import Arche.Lessons.Coverings.Universal
import Arche.Lessons.Next.N4Turns.CircleIntegers

/-!
`top.sheets.false-universal`: circles that shrink to one point. Every neighbourhood of the common point
contains a whole ring, and pressing the other rings to the point shows that it cannot be contracted.
-/

namespace Arche.Lessons.Next.N4Sheets.FalseUniversal
open Set _root_.Topology unitInterval
open Arche.Lessons.Coverings Arche.Lessons.Next.N4Turns

noncomputable section

universe u

/-- The circle with the centre `(1/m, 0)` and the radius `1/m`. -/
def C (m : ℕ) : Set ℂ := Metric.sphere (1 / m : ℂ) (1 / m)

/-- The union `H` of the circles `C m` with `m ≥ 1`. -/
def H : Set ℂ := {z | ∃ m, 1 ≤ m ∧ z ∈ C m}

lemma mem_C {m : ℕ} (hm : 1 ≤ m) {z : ℂ} : z ∈ C m ↔ ‖1 - m * z‖ = 1 := by
  have h : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have h' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [C, mem_sphere_iff_norm, show (1 : ℂ) - m * z = -(m * (z - 1 / m)) by field_simp; ring,
    norm_neg, norm_mul, Complex.norm_natCast, eq_div_iff h'.ne', mul_comm]

lemma zero_C {m : ℕ} (hm : 1 ≤ m) : (0 : ℂ) ∈ C m := by simp [mem_C hm]

/-- The common point. -/
def o : H := ⟨0, 1, le_rfl, zero_C le_rfl⟩

/-- The number of the circle through `z ≠ 0`. It depends continuously on `z`. -/
def num (z : ℂ) : ℝ := 2 * z.re / Complex.normSq z

lemma num_eq {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (h : z ∈ C m) (hz : z ≠ 0) : num z = m := by
  have h' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [mem_C hm] at h
  have h := congrArg (· ^ 2) h
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  simp at h
  rw [num, div_eq_iff (Complex.normSq_pos.mpr hz).ne', Complex.normSq_apply]
  exact mul_left_cancel₀ h'.ne' (by linarith)

/-- No other point lies on two circles. -/
lemma one_circle {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {z : ℂ} (h : z ∈ C m) (h' : z ∈ C k)
    (hz : z ≠ 0) : m = k := by
  exact_mod_cast (num_eq hm h hz).symm.trans (num_eq hk h' hz)

/-- A point `x ≠ 0` of `C m` has a neighbourhood that meets only this circle. -/
lemma alone {m : ℕ} (hm : 1 ≤ m) {x : H} (h : x.1 ∈ C m) (hx : x.1 ≠ 0) :
    ∀ᶠ y : H in 𝓝 x, y.1 ∈ C m ∧ y.1 ≠ 0 := by
  have c : ContinuousAt num x.1 := by
    unfold num
    exact ContinuousAt.div (continuous_const.mul Complex.continuous_re).continuousAt
      Complex.continuous_normSq.continuousAt (Complex.normSq_pos.mpr hx).ne'
  have a : ∀ᶠ y in 𝓝 x.1, num y ∈ Ioo ((m : ℝ) - 1) (m + 1) :=
    c (Ioo_mem_nhds (by rw [num_eq hm h hx]; linarith) (by rw [num_eq hm h hx]; linarith))
  have b := a.and (isOpen_ne.mem_nhds hx : ∀ᶠ y in 𝓝 x.1, y ≠ 0)
  filter_upwards [continuous_subtypeVal.continuousAt.eventually b] with y hy
  obtain ⟨⟨l, r⟩, hy⟩ := hy
  obtain ⟨k, hk, yk⟩ := y.2
  rw [num_eq hk yk hy] at l r
  have : k = m := by
    have l : (m : ℤ) - 1 < k := by exact_mod_cast l
    have r : (k : ℤ) < m + 1 := by exact_mod_cast r
    omega
  exact ⟨this ▸ yk, hy⟩

/-! ### The rings and the maps that press the others to the point -/

/-- `w ↦ (1 - w)/m`, from the unit circle onto `C m`. -/
def ring {m : ℕ} (hm : 1 ≤ m) : C(Circle, H) where
  toFun w := ⟨(1 - w) / m, m, hm, by
    have h : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [mem_C hm, mul_div_cancel₀ _ h]; simp⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

lemma ring_val {m : ℕ} (hm : 1 ≤ m) (w : Circle) : (ring hm w).1 = (1 - w) / m := rfl
lemma ring_C {m : ℕ} (hm : 1 ≤ m) (w : Circle) : (ring hm w).1 ∈ C m := by
  have h : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [mem_C hm, ring_val, mul_div_cancel₀ _ h]; simp
lemma ring_one {m : ℕ} (hm : 1 ≤ m) : ring hm 1 = o := Subtype.ext (by simp [ring_val, o])

open Classical in
/-- The identity on `C m`, in the coordinate of the unit circle, and `1` on all other circles. -/
def press₀ (m : ℕ) (x : H) : ℂ := if x.1 ∈ C m then 1 - m * x.1 else 1

lemma press_on {m : ℕ} {x : H} (h : x.1 ∈ C m) : press₀ m x = 1 - m * x.1 := ite_eq_left h

/-- It is continuous on `C m` and constant on the union of the others, and both sets are closed. -/
lemma press_cont {m : ℕ} (hm : 1 ≤ m) : Continuous (press₀ m) := by
  let A : Set H := {x | x.1 ∈ C m}
  let B : Set H := {x | x.1 ∈ C m ∧ x.1 ≠ 0}ᶜ
  have cA : IsClosed A := Metric.isClosed_sphere.preimage continuous_subtypeVal
  have cB : IsClosed B := by
    refine isClosed_compl_iff.mpr (isOpen_iff_mem_nhds.mpr ?_)
    rintro x ⟨h, hx⟩
    exact alone hm h hx
  have all : A ∪ B = univ := eq_univ_of_forall fun x => by
    by_cases h : x.1 ∈ C m
    · exact Or.inl h
    · exact Or.inr fun h' => h h'.1
  rw [← continuousOn_univ, ← all]
  refine ContinuousOn.union_of_isClosed ?_ ?_ cA cB
  · exact ContinuousOn.congr (f := fun x : H => 1 - m * x.1) (by fun_prop) fun x h => press_on h
  · refine ContinuousOn.congr (f := fun _ : H => 1) (by fun_prop) fun x h => ?_
    by_cases hx : x.1 ∈ C m
    · have : x.1 = 0 := by by_contra h0; exact h ⟨hx, h0⟩
      simp [press_on hx, this]
    · exact ite_eq_right hx

/-- The map `r_m`. -/
def press {m : ℕ} (hm : 1 ≤ m) : C(H, Circle) where
  toFun x := ⟨press₀ m x, by
    refine mem_sphere_zero_iff_norm.mpr ?_
    by_cases h : x.1 ∈ C m
    · rw [press_on h]; exact (mem_C hm).mp h
    · rw [press₀, ite_eq_right h, norm_one]⟩
  continuous_toFun := (press_cont hm).subtype_mk _

lemma press_ring {m : ℕ} (hm : 1 ≤ m) (w : Circle) : press hm (ring hm w) = w := by
  have h : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  refine Circle.ext ((press_on (ring_C hm w)).trans ?_)
  rw [ring_val, mul_div_cancel₀ _ h]; ring

lemma ring_press {m : ℕ} (hm : 1 ≤ m) {x : H} (h : x.1 ∈ C m) : ring hm (press hm x) = x := by
  have h0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  refine Subtype.ext ?_
  change (1 - press₀ m x) / m = x.1
  rw [press_on h]; field_simp; ring

/-! ### Path connected and locally path connected -/

/-- Every point of `H` with `|x| < r` is joined to `0` on its circle inside this set. -/
lemma toZero (x : H) {r : ℝ} (hx : ‖x.1‖ < r) : JoinedIn {y : H | ‖y.1‖ < r} o x := by
  obtain ⟨m, hm, h⟩ := id x.2
  have h' : (0 : ℝ) < m := by exact_mod_cast hm
  let t := Complex.arg (press hm x)
  have ht : Circle.exp t = press hm x := Circle.exp_arg _
  have size (s : ℝ) : ‖(ring hm (Circle.exp s)).1‖ = ‖2 * Real.sin (s / 2)‖ / m := by
    rw [ring_val, norm_div, Complex.norm_natCast, norm_sub_rev, Circle.coe_exp, mul_comm,
      Complex.norm_exp_I_mul_ofReal_sub_one]
  have abs_sin {a : ℝ} (ha : |a| ≤ Real.pi / 2) : |Real.sin a| = Real.sin |a| := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg a) (by linarith [Real.pi_pos])
    rcases abs_cases a with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at this ⊢
    · exact abs_of_nonneg this
    · rw [Real.sin_neg] at this ⊢; exact abs_of_nonpos (by linarith)
  have hpi : |t / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_two]; have := Complex.abs_arg_le_pi (press hm x); gcongr
  have grow (s : I) : ‖(ring hm (Circle.exp (s * t))).1‖ < r := by
    refine lt_of_le_of_lt ?_ hx
    conv_rhs => rw [← ring_press hm h, ← ht, size]
    rw [size]
    have le : |s * t / 2| ≤ |t / 2| := by
      rw [mul_div_assoc, abs_mul, abs_of_nonneg s.2.1]
      exact mul_le_of_le_one_left (abs_nonneg _) s.2.2
    simp only [norm_mul, Real.norm_eq_abs]
    rw [abs_sin hpi, abs_sin (le.trans hpi)]
    gcongr
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg (s * t / 2), Real.pi_pos])
      hpi le
  refine ⟨⟨⟨fun s => ring hm (Circle.exp (s * t)), by fun_prop⟩, ?_, ?_⟩, grow⟩
  · simp [ring_one]
  · simp only [Icc.coe_one, one_mul]
    rw [ht, ring_press hm h]

lemma ball_conn {r : ℝ} (hr : 0 < r) : IsPathConnected {y : H | ‖y.1‖ < r} :=
  ⟨o, by simpa [o] using hr, fun {x} hx => toZero x hx⟩

instance : PathConnectedSpace H := by
  have j (x : H) : Joined o x := (toZero x (lt_add_one _)).joined
  exact ⟨⟨o⟩, fun x y => (j x).symm.trans (j y)⟩

instance : LocallyPathConnectedSpace Circle :=
  (Circle.isCoveringMap_exp.isOpenMap.isQuotientMap Circle.isCoveringMap_exp.continuous
    Circle.exp_surjective).locallyPathConnectedSpace

instance : LocallyPathConnectedSpace H := by
  refine ⟨fun x => Filter.hasBasis_self.mpr fun U hU => ?_⟩
  by_cases hx : x.1 = 0
  · -- the common point
    obtain rfl : x = o := Subtype.ext hx
    obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hU
    have eq : Metric.ball o r = {y : H | ‖y.1‖ < r} := by
      ext y
      rw [Metric.mem_ball, Subtype.dist_eq]
      simp [o]
    exact ⟨_, Metric.ball_mem_nhds _ hr, eq ▸ ball_conn hr, sub⟩
  · -- small arcs
    obtain ⟨m, hm, h⟩ := id x.2
    have hU' : ring hm ⁻¹' U ∈ 𝓝 (press hm x) :=
      (ring hm).continuous.continuousAt (by rwa [ring_press hm h])
    obtain ⟨W, ⟨hW, cW⟩, sub⟩ := (path_connected_basis (press hm x)).mem_iff.mp hU'
    refine ⟨ring hm '' W, ?_, cW.image (ring hm).continuous, image_subset_iff.mpr sub⟩
    filter_upwards [alone hm h hx, (press hm).continuous.continuousAt hW] with y hy hy'
    exact ⟨_, hy', ring_press hm hy.1⟩

/-! ### Small rings that cannot be contracted -/

/-- Once around `C m`. -/
def around {m : ℕ} (hm : 1 ≤ m) : Path o o :=
  ((CircleIntegers.film 1 1).map (ring hm).continuous).cast (ring_one hm).symm (ring_one hm).symm

lemma around_val {m : ℕ} (hm : 1 ≤ m) (t : I) :
    around hm t = ring hm (CircleIntegers.film 1 1 t) := rfl

/-- Once around the unit circle is not contractible. -/
lemma turn_ne : ¬ (CircleIntegers.film 1 1).Homotopic (.refl 1) := by
  intro h
  have z : CircleIntegers.film 1 0 = .refl 1 := by
    ext t; simp [(CircleIntegers.circleIntegers 1).2.2 0 |>.1 t]
  have := (CircleIntegers.circleIntegers 1).1 _ _ h
  rw [← z, ((CircleIntegers.circleIntegers 1).2.2 1).2, ((CircleIntegers.circleIntegers 1).2.2 0).2]
    at this
  exact one_ne_zero this

/-- The ring `C m` cannot be contracted: `r_m` would give a contraction in the circle. -/
theorem around_ne {m : ℕ} (hm : 1 ≤ m) : ¬ (around hm).Homotopic (.refl o) := by
  intro h
  have h := h.map (press hm)
  have one : press hm o = 1 := by rw [← ring_one hm, press_ring]
  have aux {z : Circle} (β : Path z z) (hz : z = 1) (l : ∀ t, β t = CircleIntegers.film 1 1 t)
      (c : β.Homotopic (.refl z)) : False := by
    subst hz
    exact turn_ne (by rwa [show β = CircleIntegers.film 1 1 from by ext t; rw [l t]] at c)
  exact aux _ one (fun t => press_ring hm _) h

/-- Every neighbourhood of `0` contains some `C m`. -/
theorem contains {U : Set H} (hU : U ∈ 𝓝 o) : ∃ (m : ℕ) (_ : 1 ≤ m), ∀ x : H, x.1 ∈ C m → x ∈ U := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / r)
  have pos : (0 : ℝ) < m := (by positivity : 0 < 2 / r).trans hm
  have hm1 : 1 ≤ m := by exact_mod_cast pos
  refine ⟨m, hm1, fun x hx => sub ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq]
  have : ‖x.1‖ ≤ 2 / m := by
    have := norm_le_norm_add_norm_sub' x.1 (1 / m)
    rw [C, mem_sphere_iff_norm] at hx
    rw [hx] at this
    simp at this
    rw [show (2 : ℝ) / m = (m : ℝ)⁻¹ + (m : ℝ)⁻¹ by ring]
    exact this
  simp only [o, dist_zero_right]
  refine this.trans_lt ?_
  rw [div_lt_iff₀ pos]
  rwa [div_lt_iff₀ hr, mul_comm] at hm

/-- Neighbourhoods homeomorphic to a ball are contractible, and so are their loops in the space. -/
lemma semi_of_balls {X : Type*} [TopologicalSpace X] (h : ∀ x : X, ∃ V ∈ 𝓝 x, ∃ n : ℕ,
    Nonempty (V ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∨
    Nonempty (V ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) : Universal.Semi X := by
  intro x
  obtain ⟨V, hV, n, hn⟩ := h x
  have : ContractibleSpace V := by
    rcases hn with ⟨⟨F⟩⟩ | ⟨⟨F⟩⟩
    · have := (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).contractibleSpace ⟨0, by simp⟩
      exact F.contractibleSpace
    · have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).contractibleSpace ⟨0, by simp⟩
      exact F.contractibleSpace
  refine ⟨V, hV, fun {y} γ r => ?_⟩
  have m (t) : γ t ∈ V := r ⟨t, rfl⟩
  have hy : y ∈ V := by simpa using m 0
  let δ : Path (⟨y, hy⟩ : V) ⟨y, hy⟩ := ⟨⟨fun t => ⟨γ t, m t⟩, by fun_prop⟩, by simp, by simp⟩
  exact (SimplyConnectedSpace.paths_homotopic δ (.refl _)).map ⟨Subtype.val, continuous_subtypeVal⟩

/-- `X` has a covering by a simply connected space. -/
def Unfolds (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (E : Type u) (_ : TopologicalSpace E), SimplyConnectedSpace E ∧
    ∃ p : E → X, IsCoveringMap p ∧ Function.Surjective p

/-- Certifies `top.sheets.false-universal.witness`. -/
theorem falseUniversal :
    -- the claim is false, with `H` as the witness
    (¬ ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X],
      Unfolds X) ∧
    PathConnectedSpace H ∧ LocallyPathConnectedSpace H ∧
    (∀ U ∈ 𝓝 o, ∃ γ : Path o o, range γ ⊆ U ∧ ¬ γ.Homotopic (.refl o)) ∧
    ¬ Universal.Semi H ∧
    (∀ (E : Type u) [TopologicalSpace E] [SimplyConnectedSpace E] (p : E → H), ¬ IsCoveringMap p) ∧
    -- what is true
    (∀ (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X],
      (Unfolds X ↔ Universal.Semi X) ∧
      ((∀ x : X, ∃ V ∈ 𝓝 x, ∃ n : ℕ,
        Nonempty (V ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∨
        Nonempty (V ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) → Unfolds X)) := by
  have small : ∀ U ∈ 𝓝 o, ∃ γ : Path o o, range γ ⊆ U ∧ ¬ γ.Homotopic (.refl o) := by
    intro U hU
    obtain ⟨m, hm, sub⟩ := contains hU
    refine ⟨around hm, ?_, around_ne hm⟩
    rintro _ ⟨t, rfl⟩
    exact sub _ (ring_C hm _)
  have semi : ¬ Universal.Semi H := fun h => by
    obtain ⟨U, hU, s⟩ := h o
    obtain ⟨γ, r, ne⟩ := small U hU
    exact ne (s γ r)
  refine ⟨fun all => ?_, inferInstance, inferInstance, small, semi,
    fun E _ _ p hp => semi (Universal.converse hp), fun X _ _ _ => ⟨Universal.universal.symm,
      fun h => Universal.universal.mp (semi_of_balls h)⟩⟩
  exact semi (Universal.universal.mpr (all H))

end

end Arche.Lessons.Next.N4Sheets.FalseUniversal
