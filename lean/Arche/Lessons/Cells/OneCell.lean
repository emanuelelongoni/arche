import Arche.Lessons.Cells.Complex
import Arche.Lessons.CompactSpaces.StoneWeierstrass

/-! Step 4 of `top.cells.extension.proof`: a map of a ball of smaller dimension can be moved off one cell. -/

set_option autoImplicit false

namespace Arche.Lessons.Cells.OneCell
open Set Metric Topology ContinuousMap
open Arche.Lessons.Cells.Complex
open scoped unitInterval

/-- Polynomials approximate a continuous map on a compact set. -/
theorem polynomial_near {i j : ℕ} (M : Set (E i)) (hM : IsCompact M) (f : C(M, E j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ p : E i → E j, Differentiable ℝ p ∧ ∀ x : M, ‖p x.1 - f x‖ < ε := by
  have : CompactSpace M := isCompact_iff_compactSpace.mp hM
  let co : Fin i → C(M, ℝ) := fun l => ⟨fun x => x.1 l, by fun_prop⟩
  let A : Subalgebra ℝ C(M, ℝ) := (MvPolynomial.aeval co).range
  have sep : ∀ x y : M, x ≠ y → ∃ k ∈ A, k x ≠ k y := by
    intro x y hxy
    have : ∃ l, x.1 l ≠ y.1 l := by
      by_contra h
      push Not at h
      exact hxy (Subtype.ext (PiLp.ext h))
    obtain ⟨l, hl⟩ := this
    exact ⟨co l, ⟨MvPolynomial.X l, by simp⟩, hl⟩
  have near : ∀ m : Fin j, ∃ q : MvPolynomial (Fin i) ℝ,
      ∀ x : M, |f x m - MvPolynomial.eval (fun l => x.1 l) q| ≤ ε / (j + 1) := by
    intro m
    obtain ⟨_, ⟨q, rfl⟩, hg⟩ := CompactSpaces.StoneWeierstrass.approximation.1 A sep
      ⟨fun x => f x m, by fun_prop⟩ (ε / (j + 1)) (by positivity)
    refine ⟨q, fun x => ?_⟩
    replace hg := hg x
    have ev : (MvPolynomial.aeval co q) x = MvPolynomial.eval (fun l => x.1 l) q := by
      clear hg
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => rw [map_add, map_add, add_apply, hp, hq]
      | mul_X p l hp =>
        rw [map_mul, map_mul, mul_apply, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]; rfl
    change |f x m - (MvPolynomial.aeval co q) x| ≤ _ at hg
    rwa [ev] at hg
  choose q hq using near
  refine ⟨fun x => WithLp.toLp 2 fun m => MvPolynomial.eval (fun l => x l) (q m), ?_, fun x => ?_⟩
  · rw [differentiable_euclidean]
    intro m
    change Differentiable ℝ fun x : E i => MvPolynomial.eval (fun l => x l) (q m)
    induction q m using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p l hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul (by fun_prop : Differentiable ℝ fun x : E i => x l)
  · set v : E j := WithLp.toLp 2 (fun m => MvPolynomial.eval (fun l => x.1 l) (q m)) - f x
    have hv : ∀ m, ‖v m‖ ≤ ε / (j + 1) := fun m => by
      have := hq m x
      rw [abs_sub_comm] at this
      simpa [v] using this
    have : ‖v‖ ≤ ∑ m, ‖v m‖ := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin j) ℝ).sum_repr v]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [norm_smul]; simp
    calc ‖v‖ ≤ ∑ m : Fin j, ε / (j + 1) := this.trans (Finset.sum_le_sum fun m _ => hv m)
      _ = j * (ε / (j + 1)) := by simp
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

/-- `W` arises from the closed subset `Z` by attaching one cell with the characteristic map `Φ`. -/
structure Attach {W : Type*} [TopologicalSpace W] {j : ℕ} (Z : Set W) (Φ : C(D j, W)) : Prop where
  base : IsClosed Z
  cover : ∀ w, w ∈ Z ∨ ∃ z : D j, ‖z.1‖ < 1 ∧ Φ z = w
  inj : ∀ z z' : D j, ‖z.1‖ < 1 → ‖z'.1‖ < 1 → Φ z = Φ z' → z = z'
  border : ∀ z : D j, ‖z.1‖ = 1 → Φ z ∈ Z
  inner : ∀ z : D j, ‖z.1‖ < 1 → Φ z ∉ Z
  closed : ∀ A : Set W, IsClosed (A ∩ Z) → IsClosed (Φ ⁻¹' A) → IsClosed A

/-- Shorten a vector to norm at most one. -/
noncomputable def clip {j : ℕ} : C(E j, D j) where
  toFun v := ⟨(max 1 ‖v‖)⁻¹ • v, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    simp⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀
      (continuous_const.max continuous_norm) fun v => ?_) continuous_id) _
    exact (lt_max_of_lt_left one_pos).ne'

lemma clip_of_le {j : ℕ} {v : E j} (h : ‖v‖ ≤ 1) : (clip v).1 = v := by
  change (max 1 ‖v‖)⁻¹ • v = v
  rw [max_eq_left h]; simp

lemma clip_coe {j : ℕ} (z : D j) : clip z.1 = z := Subtype.ext (clip_of_le (D_le z))

/-- The factor with which one leaves the ball on the ray from `q` through `z`; near `q` it is changed. -/
noncomputable def factor {j : ℕ} (q : E j) (ε : ℝ) (z : E j) : ℝ :=
  (-inner ℝ z (z - q) + √(inner ℝ z (z - q) ^ 2 + max (‖z - q‖ ^ 2) (ε ^ 2) * (1 - ‖z‖ ^ 2))) /
    max (‖z - q‖ ^ 2) (ε ^ 2)

lemma factor_continuous {j : ℕ} (q : E j) {ε : ℝ} (hε : 0 < ε) : Continuous (factor q ε) := by
  have c1 : Continuous fun z : E j => (inner ℝ z (z - q) : ℝ) :=
    continuous_id.inner (continuous_id.sub continuous_const)
  have c2 : Continuous fun z : E j => max (‖z - q‖ ^ 2) (ε ^ 2) := by fun_prop
  have c3 : Continuous fun z : E j => 1 - ‖z‖ ^ 2 := by fun_prop
  refine Continuous.div (c1.neg.add ((c1.pow 2).add (c2.mul c3)).sqrt) c2 fun z => ?_
  have : 0 < max (‖z - q‖ ^ 2) (ε ^ 2) := lt_max_of_lt_right (by positivity)
  exact this.ne'

lemma factor_border {j : ℕ} {q : E j} (hq : ‖q‖ < 1) (ε : ℝ) {z : E j} (hz : ‖z‖ = 1) :
    factor q ε z = 0 := by
  have : 0 ≤ inner ℝ z (z - q) := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hz]
    have := real_inner_le_norm z q
    rw [hz] at this; linarith
  unfold factor
  rw [hz]; simp [Real.sqrt_sq this]

lemma factor_norm {j : ℕ} {q : E j} {ε : ℝ} (hε : 0 < ε) {z : E j} (hz : ‖z‖ ≤ 1)
    (h : ε ≤ ‖z - q‖) : ‖z + factor q ε z • (z - q)‖ = 1 := by
  have m : max (‖z - q‖ ^ 2) (ε ^ 2) = ‖z - q‖ ^ 2 := max_eq_left (by gcongr)
  have pos : 0 < ‖z - q‖ ^ 2 := by have := hε.trans_le h; positivity
  set b := inner ℝ z (z - q) with hb
  set a := ‖z - q‖ ^ 2 with ha
  have rad : 0 ≤ b ^ 2 + a * (1 - ‖z‖ ^ 2) := by
    have : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    have := mul_nonneg pos.le (sub_nonneg.mpr this)
    positivity
  have fa : factor q ε z * a = -b + √(b ^ 2 + a * (1 - ‖z‖ ^ 2)) := by
    unfold factor; rw [m, ← hb, div_mul_cancel₀ _ pos.ne']
  have sq : ‖z + factor q ε z • (z - q)‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, ← hb, ← ha, Real.norm_eq_abs, sq_abs]
    have s := Real.sq_sqrt rad
    rw [show √(b ^ 2 + a * (1 - ‖z‖ ^ 2)) = factor q ε z * a + b by linarith] at s
    have : a * (‖z‖ ^ 2 + 2 * (factor q ε z * b) + factor q ε z ^ 2 * a) = a * 1 := by nlinarith
    exact mul_left_cancel₀ pos.ne' this
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [sq, one_pow])

lemma bent {j : ℕ} {c p : E j} {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hc : ‖c‖ ≤ 3 / 4)
    (h : ‖p - c‖ < 1 / 8) : ‖c + r • (p - c)‖ < 1 ∧ (‖c + r • (p - c)‖ < 1 / 4 → ‖c‖ < 1 / 2) := by
  have e : ‖r • (p - c)‖ < 1 / 8 := by
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt h
  refine ⟨(norm_add_le _ _).trans_lt (by linarith), fun h' => ?_⟩
  have := norm_sub_le (c + r • (p - c)) (r • (p - c))
  rw [add_sub_cancel_right] at this
  linarith

section
variable {W : Type*} [TopologicalSpace W] {i j : ℕ} {Z : Set W} {Φ : C(D j, W)}

namespace Attach
open Classical in
/-- The coordinate of a point of the open cell. -/
noncomputable def co (_ : Attach Z Φ) (w : W) : E j :=
  if h : ∃ z : D j, ‖z.1‖ < 1 ∧ Φ z = w then h.choose.1 else 0

variable (at' : Attach Z Φ)
include at'

lemma co_Φ {z : D j} (hz : ‖z.1‖ < 1) : at'.co (Φ z) = z.1 := by
  have h : ∃ z' : D j, ‖z'.1‖ < 1 ∧ Φ z' = Φ z := ⟨z, hz, rfl⟩
  unfold co
  rw [dite_eq_left h]
  exact congrArg _ (at'.inj _ _ h.choose_spec.1 hz h.choose_spec.2)

lemma co_spec {w : W} (hw : w ∉ Z) : ‖at'.co w‖ < 1 ∧ Φ (clip (at'.co w)) = w := by
  obtain ⟨z, hz, rfl⟩ := (at'.cover w).resolve_left hw
  rw [at'.co_Φ hz]
  exact ⟨hz, by rw [clip_coe]⟩

lemma co_continuousOn : ContinuousOn at'.co Zᶜ := by
  rw [continuousOn_iff_isClosed]
  intro V hV
  refine ⟨Z ∪ (at'.co ⁻¹' V), at'.closed _ ?_ ?_, ?_⟩
  · convert at'.base using 1
    exact inter_eq_right.mpr subset_union_left
  · convert (isClosed_eq (f := fun z : D j => ‖z.1‖) (g := fun _ => 1) (by fun_prop)
      continuous_const).union (hV.preimage continuous_subtypeVal) using 1
    ext z
    rcases (D_le z).lt_or_eq with h | h
    · simp [at'.inner z h, at'.co_Φ h, h.ne]
    · simp [at'.border z h, h]
  · ext w; simp only [mem_inter_iff, mem_union, mem_compl_iff, mem_preimage]; tauto

lemma closed_small {r : ℝ} (hr : r < 1) : IsClosed {w | w ∉ Z ∧ ‖at'.co w‖ ≤ r} := by
  refine at'.closed _ ?_ ?_
  · convert isClosed_empty
    ext w; simp +contextual
  · convert isClosed_le (f := fun z : D j => ‖z.1‖) (g := fun _ => r) (by fun_prop)
      continuous_const using 1
    ext z
    rcases (D_le z).lt_or_eq with h | h
    · simp [at'.inner z h, at'.co_Φ h]
    · simp [at'.border z h, h, hr]

set_option maxHeartbeats 800000 in
/-- First homotopy: near the centre `g` is replaced by a polynomial map `p`. -/
theorem first (g : C(D i, W)) (p : C(E i, E j))
    (hp : ∀ x : D i, g x ∉ Z → ‖at'.co (g x)‖ ≤ 3 / 4 → ‖p x.1 - at'.co (g x)‖ < 1 / 8) :
    ∃ g₁ : C(D i, W), g.HomotopicRel g₁ {x | g x ∈ Z} ∧
      ∀ x, g₁ x ∉ Z → ‖at'.co (g₁ x)‖ < 1 / 4 → at'.co (g₁ x) = p x.1 := by
  classical
  let χ : W → ℝ := fun w => max 0 (min 1 (3 - 4 * ‖at'.co w‖))
  let G : I × D i → W := fun s => if g s.2 ∈ Z then g s.2 else
    Φ (clip (at'.co (g s.2) + (s.1.1 * χ (g s.2)) • (p s.2.1 - at'.co (g s.2))))
  have G0 : ∀ s, g s.2 ∈ Z → G s = g s.2 := fun s h => ite_eq_left h
  have G1 : ∀ s, g s.2 ∉ Z → G s = Φ (clip (at'.co (g s.2) +
      (s.1.1 * χ (g s.2)) • (p s.2.1 - at'.co (g s.2)))) := fun s h => ite_eq_right h
  have cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    by_cases hx : g x ∈ Z
    · have op : IsOpen {s : I × D i | g s.2 ∈ {w | w ∉ Z ∧ ‖at'.co w‖ ≤ 3 / 4}ᶜ} :=
        (at'.closed_small (by norm_num)).isOpen_compl.preimage (g.continuous.comp continuous_snd)
      have : ∀ s ∈ {s : I × D i | g s.2 ∈ {w | w ∉ Z ∧ ‖at'.co w‖ ≤ 3 / 4}ᶜ}, g s.2 = G s := by
        intro s hs
        by_cases h : g s.2 ∈ Z
        · exact (G0 s h).symm
        · have : ¬ ‖at'.co (g s.2)‖ ≤ 3 / 4 := fun h' => hs ⟨h, h'⟩
          have : χ (g s.2) = 0 := by
            simp only [χ]
            rw [max_eq_left]
            exact (min_le_right _ _).trans (by linarith)
          rw [G1 s h, this, mul_zero, zero_smul, add_zero, (at'.co_spec h).2]
      refine ContinuousAt.congr (f := fun s : I × D i => g s.2) (by fun_prop) ?_
      exact Filter.eventually_of_mem (op.mem_nhds (by simp [hx])) this
    · have op : IsOpen {s : I × D i | g s.2 ∈ Zᶜ} :=
        at'.base.isOpen_compl.preimage (g.continuous.comp continuous_snd)
      have cc : ContinuousOn (fun s : I × D i => at'.co (g s.2)) {s | g s.2 ∈ Zᶜ} :=
        at'.co_continuousOn.comp (by fun_prop) fun s hs => hs
      have : ContinuousOn G {s | g s.2 ∈ Zᶜ} := by
        have c1 : ContinuousOn (fun s : I × D i => χ (g s.2)) {s | g s.2 ∈ Zᶜ} :=
          (by fun_prop : Continuous fun r : ℝ => max 0 (min 1 (3 - 4 * r))).comp_continuousOn cc.norm
        have c2 : Continuous fun s : I × D i => p s.2.1 := by fun_prop
        have c3 : Continuous fun s : I × D i => s.1.1 := by fun_prop
        have c4 := cc.add ((c3.continuousOn.mul c1).smul (c2.continuousOn.sub cc))
        exact ((Φ.comp clip).continuous.comp_continuousOn c4).congr fun s hs => G1 s hs
      exact this.continuousAt (op.mem_nhds hx)
  refine ⟨⟨fun x => G (1, x), cont.comp (Continuous.prodMk_right 1)⟩, ⟨⟨⟨⟨G, cont⟩, fun x => ?_, fun x => rfl⟩, ?_⟩⟩, ?_⟩
  · by_cases h : g x ∈ Z
    · exact G0 (0, x) h
    · refine (G1 (0, x) h).trans ?_
      simp [(at'.co_spec h).2]
  · intro t x hx
    exact G0 (t, x) hx
  · intro x h1 h2
    change G (1, x) ∉ Z at h1
    change ‖at'.co (G (1, x))‖ < 1 / 4 at h2
    change at'.co (G (1, x)) = p x.1
    by_cases h : g x ∈ Z
    · exact absurd (by rw [G0 (1, x) h]; exact h) h1
    · set c := at'.co (g x) with hc
      have hG : G (1, x) = Φ (clip (c + χ (g x) • (p x.1 - c))) := by
        rw [G1 (1, x) h]; simp [hc]
      have χ0 : 0 ≤ χ (g x) := le_max_left _ _
      have χ1 : χ (g x) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      by_cases hs : ‖c‖ ≤ 3 / 4
      · have d := hp x h hs
        obtain ⟨lt, back⟩ := bent χ0 χ1 hs d
        have co1 : at'.co (G (1, x)) = c + χ (g x) • (p x.1 - c) := by
          rw [hG, at'.co_Φ (by rwa [clip_of_le lt.le]), clip_of_le lt.le]
        rw [co1] at h2 ⊢
        have : ‖c‖ < 1 / 2 := back h2
        have : χ (g x) = 1 := by
          simp only [χ]
          rw [← hc, min_eq_left (by linarith), max_eq_right zero_le_one]
        rw [this, one_smul, add_sub_cancel]
      · have : χ (g x) = 0 := by
          simp only [χ]
          rw [← hc, max_eq_left]
          exact (min_le_right _ _).trans (by linarith)
        rw [hG, this, zero_smul, add_zero, (at'.co_spec h).2] at h2
        linarith

/-- Second homotopy: leave a point `q` along the rays. -/
theorem second (g : C(D i, W)) (q : E j) (hq : ‖q‖ < 1) {ε : ℝ} (hε : 0 < ε)
    (far : ∀ x, g x ∉ Z → ε ≤ ‖at'.co (g x) - q‖) :
    ∃ g₁ : C(D i, W), g.HomotopicRel g₁ {x | g x ∈ Z} ∧ ∀ x, g₁ x ∈ Z := by
  classical
  let R : I × W → W := fun s => if s.2 ∈ Z then s.2 else
    Φ (clip (at'.co s.2 + (s.1.1 * factor q ε (at'.co s.2)) • (at'.co s.2 - q)))
  have quot : IsQuotientMap (Sum.elim (Subtype.val : Z → W) Φ) := by
    refine isQuotientMap_iff_isClosed.mpr ⟨fun w => ?_, fun A => ⟨fun h => h.preimage (by fun_prop),
      fun h => ?_⟩⟩
    · rcases at'.cover w with h | ⟨z, _, h⟩
      · exact ⟨.inl ⟨w, h⟩, rfl⟩
      · exact ⟨.inr z, h⟩
    · rw [isClosed_sum_iff] at h
      refine at'.closed A ?_ h.2
      have := at'.base.isClosedEmbedding_subtypeVal.isClosedMap _ h.1
      convert this using 1
      ext w; simp [and_comm]
  have fc := factor_continuous q hε
  have cont : Continuous R := by
    refine quot.continuous_lift_prod_right ?_
    have key : ∀ (t : I) (z : D j), R (t, Φ z) =
        Φ (clip (z.1 + (t.1 * factor q ε z.1) • (z.1 - q))) := by
      intro t z
      rcases (D_le z).lt_or_eq with h | h
      · simp [R, at'.inner z h, at'.co_Φ h]
      · simp [R, at'.border z h, factor_border hq ε h, clip_coe]
    have : (fun p : I × (Z ⊕ D j) => R (p.1, Sum.elim (Subtype.val : Z → W) Φ p.2)) =
        Sum.elim (fun p : I × Z => p.2.1) (fun p : I × D j =>
          Φ (clip (p.2.1 + (p.1.1 * factor q ε p.2.1) • (p.2.1 - q)))) ∘
          Homeomorph.prodSumDistrib := by
      ext ⟨t, z | z⟩
      · exact ite_eq_left z.2
      · exact key t z
    rw [this]
    refine Continuous.comp (Continuous.sumElim (by fun_prop) (by fun_prop)) (Homeomorph.continuous _)
  refine ⟨⟨fun x => R (1, g x), by fun_prop⟩, ⟨⟨⟨⟨fun s => R (s.1, g s.2), by fun_prop⟩,
    fun x => ?_, fun x => rfl⟩, ?_⟩⟩, fun x => ?_⟩
  · by_cases h : g x ∈ Z
    · simp [R, h]
    · simp [R, h, (at'.co_spec h).2]
  · intro t x hx
    have hx : g x ∈ Z := hx
    simp [R, hx]
  · change R (1, g x) ∈ Z
    by_cases h : g x ∈ Z
    · simp [R, h]
    · have n := factor_norm hε (at'.co_spec h).1.le (far x h)
      simp only [R, h, ite_false]
      refine at'.border _ ?_
      rw [clip_of_le] <;> simp [n]

/-- Step 4: a map of `D^i` can be moved off a cell of dimension `j > i`, with the points over `Z` fixed. -/
theorem one_cell (hij : i < j) (g : C(D i, W)) :
    ∃ g₁ : C(D i, W), g.HomotopicRel g₁ {x | g x ∈ Z} ∧ ∀ x, g₁ x ∈ Z := by
  -- the compact set `M` and the polynomial map
  let M' : Set (D i) := {x | g x ∉ Z ∧ ‖at'.co (g x)‖ ≤ 3 / 4}
  have cM' : IsClosed M' := (at'.closed_small (r := 3 / 4) (by norm_num)).preimage g.continuous
  let M : Set (E i) := Subtype.val '' M'
  have cM : IsCompact M := cM'.isCompact.image continuous_subtypeVal
  have hMD : ∀ x : M, x.1 ∈ closedBall (0 : E i) 1 := by rintro ⟨_, x, _, rfl⟩; exact x.2
  have hMM : ∀ x : M, (⟨x.1, hMD x⟩ : D i) ∈ M' := by rintro ⟨_, x, hx, rfl⟩; exact hx
  obtain ⟨p, dp, hp⟩ := polynomial_near M cM ⟨fun x => at'.co (g ⟨x.1, hMD x⟩),
    at'.co_continuousOn.comp_continuous (by fun_prop) fun x => (hMM x).1⟩
    (show (0:ℝ) < 1 / 8 by norm_num)
  obtain ⟨g₁, h₁, near⟩ := at'.first g ⟨p, dp.continuous⟩
    fun x h h' => hp ⟨x.1, x, ⟨h, h'⟩, rfl⟩
  -- a point that is not in the image
  have dense : Dense (range p)ᶜ :=
    dp.dense_compl_range_of_finrank_lt_finrank (by simpa using hij)
  obtain ⟨q, hq, hqp⟩ := dense.inter_open_nonempty (ball (0 : E j) (1 / 4)) isOpen_ball
    ⟨0, by simp⟩
  have ho : IsOpen (ball (0 : E j) (1 / 4) ∩ (p '' closedBall 0 1)ᶜ) :=
    isOpen_ball.inter ((isCompact_closedBall _ _).image dp.continuous).isClosed.isOpen_compl
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho q ⟨hq, fun h => hqp (image_subset_range _ _ h)⟩
  have hq4 : ‖q‖ < 1 / 4 := by simpa using hq
  obtain ⟨g₂, h₂, hZ⟩ := at'.second g₁ q (by linarith) hε fun x hx => by
    by_contra h
    push Not at h
    have := hb (show at'.co (g₁ x) ∈ ball q ε by rwa [mem_ball, dist_eq_norm])
    exact this.2 ⟨x.1, x.2, (near x hx (by simpa using this.1)).symm⟩
  refine ⟨g₂, h₁.trans ?_, hZ⟩
  obtain ⟨H⟩ := h₂
  refine ⟨⟨H.toHomotopy, fun t x hx => H.prop' t x ?_⟩⟩
  have : g x = g₁ x := h₁.fst_eq_snd hx
  change g₁ x ∈ Z
  rw [← this]; exact hx
end Attach
end
end Arche.Lessons.Cells.OneCell
