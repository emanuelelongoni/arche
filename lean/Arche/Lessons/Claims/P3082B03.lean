import Mathlib

/-!
Certificates for claims of the inquiry `basis` (batch P3082B03).
-/

namespace Arche.Lessons.Claims.P3082B03

open Matrix

/-- `only-the-trace`: a conjugation invariant linear function on the real `n × n` matrices,
`n ≥ 1`, is a multiple of the trace, and the trace is conjugation invariant. -/
theorem only_the_trace (n : ℕ) (hn : 1 ≤ n) :
    (∀ t : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ,
      (∀ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P → ∀ A, t (P⁻¹ * A * P) = t A) →
      ∃ k : ℝ, ∀ A, t A = k * A.trace) ∧
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P → ∀ A, (P⁻¹ * A * P).trace = A.trace) := by
  constructor
  · intro t ht
    have key : ∀ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P → ∀ X, t (X * P) = t (P * X) := by
      intro P hP X
      have h := ht P hP (P * X)
      rwa [← Matrix.mul_assoc P⁻¹, Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP),
        Matrix.one_mul] at h
    have off : ∀ i j : Fin n, i ≠ j → t (Matrix.single i j 1) = 0 := by
      intro i j hij
      set d : Fin n → ℝ := Function.update (fun _ => (1 : ℝ)) i 2 with hd
      have hD : IsUnit (Matrix.diagonal d) := by
        rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
        intro x
        rw [isUnit_iff_ne_zero, hd, Function.update_apply]
        split <;> norm_num
      have h1 : Matrix.diagonal d * Matrix.single i j (1 : ℝ) = (2 : ℝ) • Matrix.single i j 1 := by
        ext a b
        rw [Matrix.diagonal_mul, Matrix.smul_apply]
        by_cases ha : i = a
        · subst ha
          simp [hd]
        · simp [ha]
      have h2 : Matrix.single i j (1 : ℝ) * Matrix.diagonal d = Matrix.single i j 1 := by
        ext a b
        rw [Matrix.mul_diagonal]
        by_cases hb : j = b
        · subst hb
          simp [hd, hij.symm]
        · simp [hb]
      have h := key _ hD (Matrix.single i j 1)
      rw [h1, h2, map_smul, smul_eq_mul] at h
      linarith
    have diag : ∀ i j : Fin n, t (Matrix.single i i 1) = t (Matrix.single j j 1) := by
      intro i j
      set S : Matrix (Fin n) (Fin n) ℝ := (Equiv.swap i j).permMatrix ℝ with hS
      have hSS : S * S = 1 := by
        rw [hS, ← Matrix.permMatrix_mul, Equiv.swap_mul_self, Matrix.permMatrix_one]
      have hSu : IsUnit S := IsUnit.of_mul_eq_one S hSS
      have h1 : S * Matrix.single i j (1 : ℝ) = Matrix.single j j 1 := by
        ext a b
        rw [hS, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]
        simp only [Matrix.submatrix_apply, id_eq, Matrix.single_apply]
        have : i = Equiv.swap i j a ↔ j = a := by
          constructor
          · intro h
            have := congrArg (Equiv.swap i j) h
            simp at this
            exact this
          · rintro rfl; simp
        simp only [this]
      have h2 : Matrix.single i j (1 : ℝ) * S = Matrix.single i i 1 := by
        ext a b
        rw [hS, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]
        simp only [Matrix.submatrix_apply, id_eq, Matrix.single_apply, Equiv.symm_swap]
        have : j = Equiv.swap i j b ↔ i = b := by
          constructor
          · intro h
            have := congrArg (Equiv.swap i j) h
            simpa using this
          · rintro rfl; simp
        simp only [this]
      have h := key S hSu (Matrix.single i j 1)
      rw [h1, h2] at h
      exact h
    refine ⟨t (Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1), fun A => ?_⟩
    set k := t (Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1) with hk
    conv_lhs => rw [Matrix.matrix_eq_sum_single A]
    rw [map_sum, Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : ∀ j : Fin n, Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : ℝ) := by
      intro j; rw [Matrix.smul_single]; simp
    rw [map_sum, Finset.sum_eq_single i]
    · rw [hs, map_smul, diag i ⟨0, hn⟩, ← hk, smul_eq_mul, Matrix.diag_apply, mul_comm]
    · intro j _ hj
      rw [hs, map_smul, off i j hj.symm, smul_zero]
    · simp
  · intro P hP A
    rw [Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP),
      Matrix.one_mul]

/-- `no-product`: a bilinear form on a real vector space that is invariant under all
invertible linear maps is zero. -/
theorem no_product (V : Type*) [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h : ∀ g : V ≃ₗ[ℝ] V, ∀ v w, B (g v) (g w) = B v w) : B = 0 := by
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  have h2 := h (LinearEquiv.smulOfUnit (Units.mk0 (2 : ℝ) two_ne_zero)) v w
  have e : ∀ x : V, LinearEquiv.smulOfUnit (R := ℝ) (M := V) (Units.mk0 (2 : ℝ) two_ne_zero) x
      = (2 : ℝ) • x := fun x => rfl
  rw [e, e] at h2
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h2
  simp only [LinearMap.zero_apply]
  linarith

/-- The function `x ↦ |x - a|` as a continuous function. -/
def corner (a : ℝ) : C(ℝ, ℝ) := ⟨fun x => |x - a|, by fun_prop⟩

lemma corner_independent : LinearIndependent ℝ corner := by
  rw [linearIndependent_iff']
  intro s c hc a ha
  have hsmall : ∃ h : ℝ, 0 < h ∧ ∀ b ∈ s, b ≠ a → h ≤ |b - a| := by
    have : ∀ u : Finset ℝ, ∃ h : ℝ, 0 < h ∧ ∀ b ∈ u, b ≠ a → h ≤ |b - a| := by
      intro u
      induction u using Finset.induction with
      | empty => exact ⟨1, one_pos, by simp⟩
      | insert x u _ ih =>
        obtain ⟨h, h0, hh⟩ := ih
        by_cases hx : x = a
        · refine ⟨h, h0, fun b hb hba => ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact absurd hx hba
          · exact hh b hb hba
        · refine ⟨min h |x - a|, lt_min h0 (abs_pos.mpr (sub_ne_zero.mpr hx)), fun b hb hba => ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact min_le_right _ _
          · exact le_trans (min_le_left _ _) (hh b hb hba)
    exact this s
  obtain ⟨h, h0, hh⟩ := hsmall
  have ev : ∀ x : ℝ, ∑ b ∈ s, c b * |x - b| = 0 := by
    intro x
    have := congrArg (fun f : C(ℝ, ℝ) => f x) hc
    simpa [corner] using this
  have second : ∑ b ∈ s, c b * (|a + h - b| + |a - h - b| - 2 * |a - b|) = 0 := by
    have : ∑ b ∈ s, c b * (|a + h - b| + |a - h - b| - 2 * |a - b|)
        = (∑ b ∈ s, c b * |a + h - b|) + (∑ b ∈ s, c b * |a - h - b|)
          - 2 * ∑ b ∈ s, c b * |a - b| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [this, ev, ev, ev]
    ring
  rw [Finset.sum_eq_single a] at second
  · have e1 : a + h - a = h := by ring
    have e2 : a - h - a = -h := by ring
    rw [e1, e2, sub_self, abs_zero, abs_neg, abs_of_pos h0] at second
    have : c a * (2 * h) = 0 := by linear_combination second
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · linarith
  · intro b hb hba
    have hd := hh b hb hba
    have : |a + h - b| + |a - h - b| - 2 * |a - b| = 0 := by
      rcases le_total b a with hle | hle
      · rw [abs_of_nonpos (by linarith : b - a ≤ 0)] at hd
        rw [abs_of_nonneg (by linarith : 0 ≤ a + h - b), abs_of_nonneg (by linarith : 0 ≤ a - h - b),
          abs_of_nonneg (by linarith : 0 ≤ a - b)]
        ring
      · rw [abs_of_nonneg (by linarith : 0 ≤ b - a)] at hd
        rw [abs_of_nonpos (by linarith : a + h - b ≤ 0), abs_of_nonpos (by linarith : a - h - b ≤ 0),
          abs_of_nonpos (by linarith : a - b ≤ 0)]
        ring
    rw [this, mul_zero]
  · exact fun hna => absurd ha hna

/-- `no-listed-basis`: the functions `|x - a|` are linearly independent, and the continuous
real functions on the line have no countable basis. -/
theorem no_listed_basis :
    LinearIndependent ℝ (fun a : ℝ => (⟨fun x => |x - a|, by fun_prop⟩ : C(ℝ, ℝ))) ∧
    ∀ (ι : Type) [Countable ι], IsEmpty (Module.Basis ι ℝ C(ℝ, ℝ)) := by
  refine ⟨corner_independent, fun ι _ => ⟨fun b => ?_⟩⟩
  have h1 := corner_independent.cardinal_lift_le_rank
  rw [← b.mk_eq_rank] at h1
  have h2 : Cardinal.mk ι ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have h3 : Cardinal.lift.{0} (Cardinal.mk ℝ) ≤ Cardinal.aleph0 := by
    refine le_trans h1 ?_
    simp
  rw [Cardinal.lift_id, Cardinal.mk_real] at h3
  exact absurd h3 (not_le.mpr Cardinal.aleph0_lt_continuum)

/-- `wiring`: every function on `{0,1}^n` is in exactly one way a combination of the products
of different coordinates, and the coefficients of the parity function are as stated. -/
theorem wiring (n : ℕ) (_hn : 1 ≤ n) :
    (∀ f : (Fin n → Fin 2) → ℝ, ∃! c : Finset (Fin n) → ℝ,
      ∀ x, f x = ∑ S, c S * ∏ i ∈ S, ((x i).val : ℝ)) ∧
    (∀ x : Fin n → Fin 2,
      (if Odd (Finset.univ.filter fun i => x i = 1).card then (1 : ℝ) else 0)
        = ∑ S : Finset (Fin n),
            (if S = ∅ then 0 else (-2 : ℝ) ^ (S.card - 1)) * ∏ i ∈ S, ((x i).val : ℝ)) := by
  constructor
  · intro f
    let L : (Finset (Fin n) → ℝ) →ₗ[ℝ] ((Fin n → Fin 2) → ℝ) :=
      { toFun := fun c x => ∑ S, c S * ∏ i ∈ S, ((x i).val : ℝ)
        map_add' := fun c d => by
          funext x
          simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          funext x
          simp [Finset.mul_sum, mul_assoc] }
    have inj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      funext T
      induction T using Finset.strongInduction with
      | H T ih =>
        have h := congrFun hc (fun i => if i ∈ T then 1 else 0)
        have h' : ∑ S, c S * ∏ i ∈ S, (((if i ∈ T then (1 : Fin 2) else 0)).val : ℝ) = 0 := h
        rw [Finset.sum_eq_single T] at h'
        · rw [Finset.prod_eq_one (fun i hi => by simp [hi]), mul_one] at h'
          simpa using h'
        · intro S _ hS
          by_cases hsub : S ⊆ T
          · rw [ih S (lt_of_le_of_ne hsub hS)]
            simp
          · obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp hsub
            rw [Finset.prod_eq_zero hiS (by simp [hiT]), mul_zero]
        · simp
    have dim : Module.finrank ℝ (Finset (Fin n) → ℝ)
        = Module.finrank ℝ ((Fin n → Fin 2) → ℝ) := by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_finset, Fintype.card_fun, Fintype.card_fin 2]
    have surj : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
    obtain ⟨c, hc⟩ := surj f
    refine ⟨c, fun x => (congrFun hc x).symm, fun d hd => ?_⟩
    apply inj
    rw [hc]
    funext x
    exact (hd x).symm
  · intro x
    have val : ∀ i, ((x i).val : ℝ) = if x i = 1 then 1 else 0 := by
      intro i
      have : ∀ y : Fin 2, (y.val : ℝ) = if y = 1 then 1 else 0 := by
        intro y
        fin_cases y <;> simp
      exact this _
    have prodsum : ∑ S : Finset (Fin n), ∏ i ∈ S, (-2 * ((x i).val : ℝ))
        = (-1) ^ (Finset.univ.filter fun i => x i = 1).card := by
      rw [← Finset.powerset_univ, ← Finset.prod_one_add]
      rw [← Finset.prod_const, Finset.prod_filter]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [val]
      split <;> norm_num
    have term : ∀ S : Finset (Fin n),
        (if S = ∅ then 0 else (-2 : ℝ) ^ (S.card - 1)) * ∏ i ∈ S, ((x i).val : ℝ)
          = (-1/2) * (∏ i ∈ S, (-2 * ((x i).val : ℝ))) + (if S = ∅ then 1/2 else 0) := by
      intro S
      by_cases hS : S = ∅
      · subst hS; norm_num
      · have hc : 0 < S.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hS)
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
        rw [ite_eq_right hS, ite_eq_right hS, Finset.prod_mul_distrib, Finset.prod_const, hm,
          Nat.succ_sub_one, pow_succ]
        ring
    simp only [term]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, prodsum, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    split
    · rename_i h
      rw [h.neg_one_pow]; norm_num
    · rename_i h
      rw [(Nat.not_odd_iff_even.mp h).neg_one_pow]; norm_num

/-- `one-step-too-far`: a polynomial of degree at most `d` with `p k = 3 ^ k` for `k ≤ d`
has `p (d+1) = 3 ^ (d+1) - 2 ^ (d+1)`. -/
theorem one_step_too_far (d : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ d)
    (h : ∀ k : ℕ, k ≤ d → p.eval (k : ℝ) = 3 ^ k) :
    p.eval ((d : ℝ) + 1) = 3 ^ (d + 1) - 2 ^ (d + 1) := by
  have h0 : (fwdDiff (1 : ℝ))^[d + 1] p.eval = 0 :=
    Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le hp)
  have h1 := congrFun h0 0
  rw [fwdDiff_iter_eq_sum_shift] at h1
  have h2 : ∑ k ∈ Finset.range (d + 1 + 1),
      (-1 : ℝ) ^ (d + 1 - k) * ((d + 1).choose k : ℝ) * p.eval (k : ℝ) = 0 := by
    have : (0 : ℝ) = ∑ k ∈ Finset.range (d + 1 + 1),
        (-1 : ℝ) ^ (d + 1 - k) * ((d + 1).choose k : ℝ) * p.eval (k : ℝ) := by
      rw [show (0 : ℝ) = (0 : ℝ → ℝ) 0 from rfl, ← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [zsmul_eq_mul]
    exact this.symm
  have h3 : ∑ k ∈ Finset.range (d + 1 + 1),
      (-1 : ℝ) ^ (d + 1 - k) * ((d + 1).choose k : ℝ) * (3 : ℝ) ^ k = 2 ^ (d + 1) := by
    have := add_pow (3 : ℝ) (-1) (d + 1)
    norm_num at this
    rw [this]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_range_succ] at h2 h3
  have h4 : ∑ k ∈ Finset.range (d + 1),
      (-1 : ℝ) ^ (d + 1 - k) * ((d + 1).choose k : ℝ) * p.eval (k : ℝ)
      = ∑ k ∈ Finset.range (d + 1),
      (-1 : ℝ) ^ (d + 1 - k) * ((d + 1).choose k : ℝ) * (3 : ℝ) ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [h4] at h2
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_mul] at h2 h3
  push_cast at h2
  linarith

/-- `tame-or-wild`: an additive function on the reals is linear or has a dense graph. -/
theorem tame_or_wild (f : ℝ → ℝ) (hf : ∀ x y, f (x + y) = f x + f y) :
    (∃ c : ℝ, ∀ x, f x = c * x) ∨ Dense (Set.range fun x => (x, f x)) := by
  let F : ℝ →+ ℝ := AddMonoidHom.mk' f hf
  have hF : ∀ x, F x = f x := fun _ => rfl
  have hq : ∀ (r : ℚ) (x : ℝ), f ((r : ℝ) * x) = (r : ℝ) * f x := by
    intro r x
    have := map_rat_smul F r x
    simpa [Rat.smul_def, hF] using this
  have h0 : f 0 = 0 := by rw [← hF, map_zero]
  by_cases h : ∀ u v : ℝ, u ≠ 0 → v ≠ 0 → f u * v = f v * u
  · left
    refine ⟨f 1, fun x => ?_⟩
    by_cases hx : x = 0
    · rw [hx, h0, mul_zero]
    · have := h x 1 hx one_ne_zero
      simpa using this
  · right
    push Not at h
    obtain ⟨u, v, _, _, huv⟩ := h
    have hD : u * f v - v * f u ≠ 0 := by
      intro e
      apply huv
      linear_combination -e
    let T : ℝ × ℝ → ℝ × ℝ := fun z => (z.1 * u + z.2 * v, z.1 * f u + z.2 * f v)
    have hT : Continuous T := by fun_prop
    have hsurj : Function.Surjective T := by
      intro y
      refine ⟨((y.1 * f v - v * y.2) / (u * f v - v * f u),
        (u * y.2 - y.1 * f u) / (u * f v - v * f u)), ?_⟩
      apply Prod.ext
      · show _ / _ * u + _ / _ * v = y.1
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
        ring
      · show _ / _ * f u + _ / _ * f v = y.2
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
        ring
    have hQ : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have hcomp : DenseRange (T ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
      hsurj.denseRange.comp hQ hT
    refine Dense.mono ?_ hcomp
    rintro _ ⟨⟨r, s⟩, rfl⟩
    refine ⟨(r : ℝ) * u + (s : ℝ) * v, ?_⟩
    show (_, f _) = (_, _)
    rw [hf, hq, hq]
    rfl

/-- The signed area of the parallelogram on `a`, `b` in the plane `ℂ`. -/
def area (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- The places reached from `v`, `w` with whole numbers of steps. -/
def grid (v w : ℂ) : Set ℂ := {z | ∃ m n : ℤ, z = m * v + n * w}

lemma area_comb (v w : ℂ) (k l m n : ℤ) :
    area (k * v + l * w) (m * v + n * w) = ((k * n - l * m : ℤ) : ℝ) * area v w := by
  simp [area]
  ring

lemma area_sq (a b : ℂ) :
    area a b ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.inner]
  simp [area, Complex.normSq_apply]
  ring

lemma area_same_grid (v w a b : ℂ) (hA : area v w ≠ 0) (h : grid a b = grid v w) :
    |area a b| = |area v w| := by
  have ha : a ∈ grid v w := h ▸ ⟨1, 0, by simp⟩
  have hb : b ∈ grid v w := h ▸ ⟨0, 1, by simp⟩
  have hv : v ∈ grid a b := h.symm ▸ ⟨1, 0, by simp⟩
  have hw : w ∈ grid a b := h.symm ▸ ⟨0, 1, by simp⟩
  obtain ⟨k, l, hk⟩ := ha
  obtain ⟨m, n, hm⟩ := hb
  obtain ⟨p, q, hp⟩ := hv
  obtain ⟨s, t, hs⟩ := hw
  have e1 : area a b = ((k * n - l * m : ℤ) : ℝ) * area v w := by
    rw [hk, hm, area_comb]
  have e2 : area v w = ((p * t - q * s : ℤ) : ℝ) * area a b := by
    conv_lhs => rw [hp, hs]
    rw [area_comb]
  have e3 : (((p * t - q * s) * (k * n - l * m) : ℤ) : ℝ) * area v w = 1 * area v w := by
    rw [one_mul]
    conv_rhs => rw [e2, e1]
    push_cast
    ring
  have e4 : (p * t - q * s) * (k * n - l * m) = 1 := by
    have := mul_right_cancel₀ hA e3
    exact_mod_cast this
  have e5 : |k * n - l * m| = 1 :=
    Int.isUnit_iff_abs_eq.mp (IsUnit.of_mul_eq_one_right _ e4)
  rw [e1, abs_mul, ← Int.cast_abs, e5, Int.cast_one, one_mul]

lemma reduced_basis (v w : ℂ) (hA : area v w ≠ 0) :
    ∃ a b : ℂ, grid a b = grid v w ∧ |area a b| = |area v w| ∧ a ∈ grid v w ∧ a ≠ 0 ∧
      (∀ z ∈ grid v w, z ≠ 0 → ‖a‖ ≤ ‖z‖) ∧ ‖a‖ ≤ ‖b‖ ∧ 2 * |inner ℝ a b| ≤ ‖a‖ ^ 2 := by
  classical
  have hv : v ≠ 0 := by
    intro h; apply hA; simp [area, h]
  let S : Set (ℤ × ℤ) := {p | p ≠ 0 ∧ ‖(p.1 : ℂ) * v + p.2 * w‖ ≤ ‖v‖}
  have det_le : ∀ x y : ℂ, |area x y| ≤ ‖x‖ * ‖y‖ := by
    intro x y
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [area_sq, mul_pow]
    nlinarith [sq_nonneg (inner ℝ x y)]
  have bound : ∀ (x : ℝ) (m : ℤ), |(m : ℝ) * area v w| ≤ x → |m| ≤ ⌈x / |area v w|⌉ := by
    intro x m hm
    have h1 : |(m : ℝ)| ≤ x / |area v w| := by
      rw [le_div_iff₀ (abs_pos.mpr hA), ← abs_mul]; exact hm
    have h2 := h1.trans (Int.le_ceil _)
    rw [← Int.cast_abs] at h2
    exact_mod_cast h2
  have fin : S.Finite := by
    refine Set.Finite.subset ((Set.finite_Icc (-⌈‖v‖ * ‖w‖ / |area v w|⌉)
      ⌈‖v‖ * ‖w‖ / |area v w|⌉).prod (Set.finite_Icc (-⌈‖v‖ * ‖v‖ / |area v w|⌉)
      ⌈‖v‖ * ‖v‖ / |area v w|⌉)) ?_
    rintro ⟨m, n⟩ ⟨_, hz⟩
    simp only at hz
    refine ⟨abs_le.mp (bound _ m ?_), abs_le.mp (bound _ n ?_)⟩
    · have e : area ((m : ℂ) * v + n * w) w = (m : ℝ) * area v w := by
        simp [area]; ring
      rw [← e]
      exact (det_le _ _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
    · have e : area v ((m : ℂ) * v + n * w) = (n : ℝ) * area v w := by
        simp [area]; ring
      rw [← e]
      exact (det_le _ _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  have ne : S.Nonempty := ⟨(1, 0), by simp [S]⟩
  obtain ⟨⟨p, q⟩, ⟨hpq, hpqv⟩, hmin⟩ := Set.exists_min_image S
    (fun p => ‖(p.1 : ℂ) * v + p.2 * w‖) fin ne
  simp only at hmin hpqv
  set a : ℂ := (p : ℂ) * v + q * w with ha
  have nz : ∀ m n : ℤ, ¬(m = 0 ∧ n = 0) → (m : ℂ) * v + n * w ≠ 0 := by
    intro m n hmn e
    apply hmn
    have h1 : (m : ℝ) * area v w = 0 := by
      have : area ((m : ℂ) * v + n * w) w = (m : ℝ) * area v w := by
        simp [area]; ring
      rw [e] at this
      simpa [area] using this.symm
    have h2 : (n : ℝ) * area v w = 0 := by
      have : area v ((m : ℂ) * v + n * w) = (n : ℝ) * area v w := by
        simp [area]; ring
      rw [e] at this
      simpa [area] using this.symm
    exact ⟨by exact_mod_cast (mul_eq_zero.mp h1).resolve_right hA,
      by exact_mod_cast (mul_eq_zero.mp h2).resolve_right hA⟩
  have hpq' : ¬(p = 0 ∧ q = 0) := by
    rintro ⟨h1, h2⟩; exact hpq (by simp [h1, h2])
  have ha0 : a ≠ 0 := nz p q hpq'
  have shortest : ∀ z ∈ grid v w, z ≠ 0 → ‖a‖ ≤ ‖z‖ := by
    rintro z ⟨m, n, rfl⟩ hz
    by_cases hle : ‖(m : ℂ) * v + n * w‖ ≤ ‖v‖
    · refine hmin (m, n) ⟨?_, hle⟩
      intro e
      simp only [Prod.mk_eq_zero] at e
      exact hz (by simp [e.1, e.2])
    · exact hpqv.trans (le_of_lt (not_le.mp hle))
  have cop : IsCoprime p q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hg : Int.gcd p q ≠ 0 := by
      rw [Ne, Int.gcd_eq_zero_iff]; exact hpq'
    obtain ⟨p', hp'⟩ := Int.gcd_dvd_left p q
    obtain ⟨q', hq'⟩ := Int.gcd_dvd_right p q
    set g := Int.gcd p q with hgdef
    have e : a = ((g : ℤ) : ℂ) * ((p' : ℂ) * v + q' * w) := by
      rw [ha, hp', hq']; push_cast; ring
    have hz : (p' : ℂ) * v + q' * w ≠ 0 := by
      intro h; apply ha0; rw [e, h, mul_zero]
    have h1 := shortest _ ⟨p', q', rfl⟩ hz
    have h2 : ‖a‖ = (g : ℝ) * ‖(p' : ℂ) * v + q' * w‖ := by
      rw [e, norm_mul]; simp
    rw [h2] at h1
    have h3 : (g : ℝ) ≤ 1 := by
      have := norm_pos_iff.mpr hz
      nlinarith
    have h4 : g ≤ 1 := by exact_mod_cast h3
    omega
  obtain ⟨x, y, hxy⟩ := cop
  -- `b0 = -y v + x w` completes `a` to a basis; then shorten it by a multiple of `a`
  set k : ℤ := round (inner ℝ a (((-y : ℤ) : ℂ) * v + (x : ℂ) * w) / ‖a‖ ^ 2) with hk
  set b : ℂ := ((-y : ℤ) : ℂ) * v + (x : ℂ) * w - (k : ℂ) * a with hb
  have hxyC : (x : ℂ) * p + y * q = 1 := by exact_mod_cast hxy
  have hb' : b = ((-y - k * p : ℤ) : ℂ) * v + ((x - k * q : ℤ) : ℂ) * w := by
    rw [hb, ha]; push_cast; ring
  have hgrid : grid a b = grid v w := by
    ext z
    constructor
    · rintro ⟨m, n, rfl⟩
      refine ⟨m * p + n * (-y - k * p), m * q + n * (x - k * q), ?_⟩
      rw [hb', ha]; push_cast; ring
    · rintro ⟨m, n, rfl⟩
      have ev : v = ((x - k * q : ℤ) : ℂ) * a - (q : ℂ) * b := by
        rw [hb', ha]; push_cast; linear_combination (-v) * hxyC
      have ew : w = (p : ℂ) * b - ((-y - k * p : ℤ) : ℂ) * a := by
        rw [hb', ha]; push_cast; linear_combination (-w) * hxyC
      refine ⟨m * (x - k * q) - n * (-y - k * p), -m * q + n * p, ?_⟩
      conv_lhs => rw [ev, ew]
      push_cast; ring
  have harea := area_same_grid v w a b hA hgrid
  have hb0 : b ≠ 0 := by
    intro h
    apply hA
    rw [h] at harea
    have : area a 0 = 0 := by simp [area]
    rw [this, abs_zero] at harea
    exact abs_eq_zero.mp harea.symm
  have hbmem : b ∈ grid v w := hgrid ▸ ⟨0, 1, by simp⟩
  have hapos : 0 < ‖a‖ ^ 2 := by
    have := norm_pos_iff.mpr ha0; positivity
  refine ⟨a, b, hgrid, harea, ⟨p, q, ha⟩, ha0, shortest, shortest b hbmem hb0, ?_⟩
  set t := inner ℝ a (((-y : ℤ) : ℂ) * v + (x : ℂ) * w) with ht
  have hin : inner ℝ a b = t - (k : ℝ) * ‖a‖ ^ 2 := by
    rw [hb, inner_sub_right, ← ht]
    have : (k : ℂ) * a = (k : ℝ) • a := by
      rw [Complex.real_smul]; norm_num
    rw [this, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hr : |t / ‖a‖ ^ 2 - k| ≤ 1 / 2 := abs_sub_round _
  have : inner ℝ a b = (t / ‖a‖ ^ 2 - k) * ‖a‖ ^ 2 := by
    rw [hin, sub_mul, div_mul_cancel₀ _ hapos.ne']
  rw [this, abs_mul, abs_of_pos hapos]
  nlinarith

/-- `coins-on-a-grid`: the density of equal coins at the places of a grid is at most
`π / (2√3)`, with equality exactly for the hexagonal grid with touching coins. -/
theorem coins_on_a_grid (v w : ℂ) (hind : LinearIndependent ℝ ![v, w]) (r : ℝ) (hr : 0 < r)
    (hsep : ∀ P ∈ grid v w, ∀ Q ∈ grid v w, P ≠ Q → 2 * r ≤ dist P Q) :
    Real.pi * r ^ 2 / |area v w| ≤ Real.pi / (2 * Real.sqrt 3) ∧
    (Real.pi * r ^ 2 / |area v w| = Real.pi / (2 * Real.sqrt 3) ↔
      IsLeast {l : ℝ | ∃ z ∈ grid v w, z ≠ 0 ∧ ‖z‖ = l} (2 * r) ∧
      ∃ a b : ℂ, grid a b = grid v w ∧ LinearIndependent ℝ ![a, b] ∧
        ‖a‖ = 2 * r ∧ ‖b‖ = 2 * r ∧ InnerProductGeometry.angle a b = Real.pi / 3) := by
  have hA : area v w ≠ 0 := by
    intro h
    have h' : v.re * w.im = v.im * w.re := by unfold area at h; linarith
    rw [LinearIndependent.pair_iff] at hind
    have hv : v ≠ 0 := by
      intro hv
      have := (hind 1 0 (by simp [hv])).1
      exact one_ne_zero this
    have h1 := hind w.re (-v.re) (by
      apply Complex.ext <;> simp [Complex.real_smul]
      · ring
      · linear_combination -h')
    have h2 := hind w.im (-v.im) (by
      apply Complex.ext <;> simp [Complex.real_smul]
      · linear_combination h'
      · ring)
    apply hv
    apply Complex.ext
    · simpa using h1.2
    · simpa using h2.2
  have hF : 0 < |area v w| := abs_pos.mpr hA
  have s3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have s3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have zero_mem : (0 : ℂ) ∈ grid v w := ⟨0, 0, by simp⟩
  have far : ∀ z ∈ grid v w, z ≠ 0 → 2 * r ≤ ‖z‖ := by
    intro z hz hz0
    simpa [dist_zero_right] using hsep z hz 0 zero_mem hz0
  obtain ⟨a, b, hgrid, harea, hamem, ha0, short, hab, hinner⟩ := reduced_basis v w hA
  have h2a : 2 * r ≤ ‖a‖ := far a hamem ha0
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hsq : area v w ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 := by
    rw [← area_sq, ← sq_abs, ← harea, sq_abs]
  have hin2 : 4 * (inner ℝ a b) ^ 2 ≤ (‖a‖ ^ 2) ^ 2 := by
    have := mul_self_le_mul_self (by positivity) hinner
    nlinarith [sq_abs (inner ℝ a b)]
  have hb2 : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ hapos.le hab 2
  have hlow : 3 / 4 * (‖a‖ ^ 2) ^ 2 ≤ area v w ^ 2 := by
    rw [hsq]; nlinarith [mul_le_mul_of_nonneg_left hb2 (sq_nonneg ‖a‖)]
  have h4 : 4 * r ^ 2 ≤ ‖a‖ ^ 2 := by nlinarith [pow_le_pow_left₀ (by positivity) h2a 2]
  have hFlow : 2 * Real.sqrt 3 * r ^ 2 ≤ |area v w| := by
    refine (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) two_ne_zero).mp ?_
    rw [sq_abs]
    have h5 : (4 * r ^ 2) ^ 2 ≤ (‖a‖ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    have e : (2 * Real.sqrt 3 * r ^ 2) ^ 2 = 3 / 4 * (4 * r ^ 2) ^ 2 := by
      rw [mul_pow, mul_pow, s3sq]; ring
    rw [e]; linarith
  have main : Real.pi * r ^ 2 / |area v w| ≤ Real.pi / (2 * Real.sqrt 3) := by
    rw [div_le_div_iff₀ hF (by positivity)]
    have := mul_le_mul_of_nonneg_left hFlow Real.pi_pos.le
    linarith
  have eqiff : Real.pi * r ^ 2 / |area v w| = Real.pi / (2 * Real.sqrt 3) ↔
      |area v w| = 2 * Real.sqrt 3 * r ^ 2 := by
    rw [div_eq_div_iff hF.ne' (by positivity)]
    constructor
    · intro h
      exact mul_left_cancel₀ Real.pi_ne_zero (by linear_combination -h)
    · intro h
      rw [h]; ring
  refine ⟨main, eqiff.trans ⟨fun heq => ?_, ?_⟩⟩
  · have hF2 : area v w ^ 2 = 3 / 4 * (4 * r ^ 2) ^ 2 := by
      rw [← sq_abs, heq, mul_pow, mul_pow, s3sq]; ring
    have h6 : ‖a‖ ^ 2 = 4 * r ^ 2 := by
      have h7 : (‖a‖ ^ 2) ^ 2 ≤ (4 * r ^ 2) ^ 2 := by linarith
      have h8 := (pow_le_pow_iff_left₀ (sq_nonneg ‖a‖) (by positivity) two_ne_zero).mp h7
      linarith
    have haeq : ‖a‖ = 2 * r := by
      have : ‖a‖ ^ 2 = (2 * r) ^ 2 := by rw [h6]; ring
      exact (pow_left_inj₀ hapos.le (by positivity) two_ne_zero).mp this
    have hb6 : ‖b‖ ^ 2 = ‖a‖ ^ 2 := by
      have h9 : ‖a‖ ^ 2 * ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 * ‖a‖ ^ 2 := by
        have : area v w ^ 2 = 3 / 4 * (‖a‖ ^ 2) ^ 2 := by rw [hF2, h6]
        rw [hsq] at this
        nlinarith
      have := le_of_mul_le_mul_left h9 (by positivity)
      linarith
    have hbeq : ‖b‖ = 2 * r := by
      rw [← haeq]
      exact (pow_left_inj₀ (norm_nonneg _) hapos.le two_ne_zero).mp hb6
    have hin3 : (inner ℝ a b) ^ 2 = (2 * r ^ 2) ^ 2 := by
      have := hsq
      rw [hF2, hb6, h6] at this
      linear_combination this
    have indep : ∀ c : ℂ, ‖c‖ = 2 * r → inner ℝ a c = 2 * r ^ 2 → grid a c = grid v w →
        ∃ a b : ℂ, grid a b = grid v w ∧ LinearIndependent ℝ ![a, b] ∧
          ‖a‖ = 2 * r ∧ ‖b‖ = 2 * r ∧ InnerProductGeometry.angle a b = Real.pi / 3 := by
      intro c hc hic hg
      refine ⟨a, c, hg, ?_, haeq, hc, ?_⟩
      · have hac : area a c ≠ 0 := by
          have h1 := area_same_grid v w a c hA hg
          intro h0
          rw [h0, abs_zero] at h1
          exact hF.ne h1
        rw [LinearIndependent.pair_iff]
        intro s t hst
        have re := congrArg Complex.re hst
        have im := congrArg Complex.im hst
        simp [Complex.real_smul] at re im
        have e1 : s * area a c = 0 := by
          unfold area; linear_combination c.im * re - c.re * im
        have e2 : t * area a c = 0 := by
          unfold area; linear_combination a.re * im - a.im * re
        exact ⟨(mul_eq_zero.mp e1).resolve_right hac, (mul_eq_zero.mp e2).resolve_right hac⟩
      · have h1 := InnerProductGeometry.cos_angle_mul_norm_mul_norm a c
        rw [haeq, hc, hic] at h1
        have h2 : Real.cos (InnerProductGeometry.angle a c) = Real.cos (Real.pi / 3) := by
          rw [Real.cos_pi_div_three]
          have : (Real.cos (InnerProductGeometry.angle a c) - 1 / 2) * (4 * r ^ 2) = 0 := by
            linear_combination h1
          have := (mul_eq_zero.mp this).resolve_right (by positivity)
          linarith
        exact Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,
          InnerProductGeometry.angle_le_pi _ _⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ h2
    refine ⟨⟨⟨a, hamem, ha0, haeq⟩, ?_⟩, ?_⟩
    · rintro l ⟨z, hz, hz0, rfl⟩
      exact far z hz hz0
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hin3 with h | h
      · exact indep b hbeq h hgrid
      · refine indep (-b) (by rw [norm_neg, hbeq]) (by rw [inner_neg_right, h, neg_neg]) ?_
        rw [← hgrid]
        ext z
        constructor
        · rintro ⟨m, n, rfl⟩
          exact ⟨m, -n, by push_cast; ring⟩
        · rintro ⟨m, n, rfl⟩
          exact ⟨m, -n, by push_cast; ring⟩
  · rintro ⟨_, a', b', hg, _, ha', hb', hang⟩
    have h1 := InnerProductGeometry.cos_angle_mul_norm_mul_norm a' b'
    rw [hang, Real.cos_pi_div_three, ha', hb'] at h1
    have h2 := area_sq a' b'
    rw [← h1, ha', hb', ← sq_abs, area_same_grid v w a' b' hA hg] at h2
    have h3 : |area v w| ^ 2 = (2 * Real.sqrt 3 * r ^ 2) ^ 2 := by
      rw [h2]; ring_nf; rw [s3sq]; ring
    exact (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).mp h3

end Arche.Lessons.Claims.P3082B03
