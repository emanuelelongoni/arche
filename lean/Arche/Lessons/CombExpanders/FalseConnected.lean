import Arche.Lessons.CombExpanders.Shared

/-! Long odd cycles have gaps that tend to `0` (comb.expanders.false-connected). -/

open Finset
namespace Arche.Lessons.CombExpanders.FalseConnected
set_option linter.unusedSectionVars false

/-- The cycle with `N` vertices: the edge `true` at `x` leads to `x + 1`, the edge `false` to
`x - 1`. -/
def cycle (N : ℕ) : LGraph (ZMod N) Bool where
  rho p := (if p.2 then p.1 + 1 else p.1 - 1, !p.2)
  inv p := by rcases p with ⟨x, _ | _⟩ <;> simp

/-- The claim that is refuted: a positive gap for each graph gives a family of expanders. -/
def Claim : Prop :=
  ∀ (I : Type) [Fintype I], 2 ≤ Fintype.card I →
    ∀ (V : ℕ → Type) [∀ n, Fintype (V n)] [∀ n, Nontrivial (V n)] (G : ∀ n, LGraph (V n) I),
      Filter.Tendsto (fun n => Fintype.card (V n)) Filter.atTop Filter.atTop →
      (∀ n, (G n).lam < 1) → IsExpanderFamily (fun n => Fintype.card (V n)) fun n => (G n).lam

variable (n : ℕ)

/-- The angle `2πk/(2n+1)`. -/
noncomputable def θ (k : ℕ) : ℝ := 2 * Real.pi * k / ((2 * n + 1 : ℕ) : ℝ)

/-- `cos (2πkx/(2n+1))` as a function on the cycle, and the same with the sine. -/
noncomputable def co (k : ℕ) (x : ZMod (2 * n + 1)) : ℝ := Real.cos (θ n k * x.val)
noncomputable def si (k : ℕ) (x : ZMod (2 * n + 1)) : ℝ := Real.sin (θ n k * x.val)

/-- Both are the parts of `ζ ^ (k x)`. -/
lemma wave (k : ℕ) (x : ZMod (2 * n + 1)) :
    ζ (x * (k : ZMod (2 * n + 1))) = (co n k x : ℂ) + si n k x * Complex.I := by
  have : x * (k : ZMod (2 * n + 1)) = (((x.val * k : ℕ) : ℤ) : ZMod (2 * n + 1)) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [this, ζ_int, zpow_natCast, ← Complex.exp_natCast_mul, co, si, Complex.ofReal_cos,
    Complex.ofReal_sin, ← Complex.exp_mul_I]
  congr 1
  simp only [θ]; push_cast; ring

lemma co_eq (k : ℕ) (x : ZMod (2 * n + 1)) : co n k x = (ζ (x * (k : ZMod (2 * n + 1)))).re := by
  rw [wave]; simp
lemma si_eq (k : ℕ) (x : ZMod (2 * n + 1)) : si n k x = (ζ (x * (k : ZMod (2 * n + 1)))).im := by
  rw [wave]; simp

lemma ζ_one (k : ℕ) : ζ ((k : ZMod (2 * n + 1))) =
    (Real.cos (θ n k) : ℂ) + Real.sin (θ n k) * Complex.I := by
  have : (k : ZMod (2 * n + 1)) = ((k : ℤ) : ZMod (2 * n + 1)) := by simp
  rw [this, ζ_int, zpow_natCast, ← Complex.exp_natCast_mul, Complex.ofReal_cos, Complex.ofReal_sin,
    ← Complex.exp_mul_I]
  congr 1
  simp only [θ]; push_cast; ring

/-- The addition theorem: `(f(x-1) + f(x+1))/2 = cos(2πk/(2n+1)) f(x)` for the cosine and the
sine. -/
lemma eigen (k : ℕ) : (cycle (2 * n + 1)).M (co n k) = Real.cos (θ n k) • co n k ∧
    (cycle (2 * n + 1)).M (si n k) = Real.cos (θ n k) • si n k := by
  have plus (x : ZMod (2 * n + 1)) : ζ ((x + 1) * (k : ZMod (2 * n + 1))) =
      ζ (x * (k : ZMod (2 * n + 1))) * ζ (k : ZMod (2 * n + 1)) := by
    rw [← ζ_add]; ring_nf
  have minus (x : ZMod (2 * n + 1)) : ζ ((x - 1) * (k : ZMod (2 * n + 1))) =
      ζ (x * (k : ZMod (2 * n + 1))) * star (ζ (k : ZMod (2 * n + 1))) := by
    rw [ζ_star, ← ζ_add]; ring_nf
  constructor <;> ext x <;>
    simp [LGraph.M, cycle, co_eq, si_eq, plus, minus, ζ_one, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im] <;> ring

/-- A real function that is orthogonal to all cosines and sines with `k ≤ n` is `0`. -/
lemma total {f : ZMod (2 * n + 1) → ℝ} (hc : ∀ k ≤ n, dot f (co n k) = 0)
    (hs : ∀ k ≤ n, dot f (si n k) = 0) : f = 0 := by
  have all (c : ZMod (2 * n + 1)) : ∑ x, (f x : ℂ) * star (ζ (x * c)) = 0 := by
    have small (k : ℕ) (hk : k ≤ n) :
        ∑ x, (f x : ℂ) * star (ζ (x * (k : ZMod (2 * n + 1)))) = 0 := by
      have a : (∑ x, (f x : ℂ) * co n k x) = 0 := by exact_mod_cast hc k hk
      have b : (∑ x, (f x : ℂ) * si n k x) = 0 := by exact_mod_cast hs k hk
      have : ∀ x, (f x : ℂ) * star (ζ (x * (k : ZMod (2 * n + 1)))) =
          (f x : ℂ) * co n k x - Complex.I * ((f x : ℂ) * si n k x) := by
        intro x; rw [wave]; simp; ring
      simp only [this, sum_sub_distrib, ← mul_sum, a, b, mul_zero, sub_zero]
    rcases le_or_gt c.val n with h | h
    · simpa using small c.val h
    · -- `c = -k` with `k = 2n + 1 - c.val ≤ n`
      have lt := c.val_lt
      have e : c = -((2 * n + 1 - c.val : ℕ) : ZMod (2 * n + 1)) := by
        rw [Nat.cast_sub lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
      have := congrArg star (small (2 * n + 1 - c.val) (by omega))
      rw [star_sum, star_zero] at this
      generalize 2 * n + 1 - c.val = m at e this
      rw [← this]
      refine sum_congr rfl fun x _ => ?_
      rw [star_mul', star_star, ζ_star, e, mul_neg, neg_neg]
      simp
  have orth (c d : ZMod (2 * n + 1)) : ∑ x, ζ (x * c) * star (ζ (x * d)) =
      if c - d = 0 then ((2 * n + 1 : ℕ) : ℂ) else 0 := by
    rw [← ζ_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [ζ_star, ← ζ_add]; ring_nf
  have := (complete (fun c x : ZMod (2 * n + 1) => ζ (x * c)) rfl
    (fun c => by rw [orth, sub_self, ite_eq_left rfl]; exact_mod_cast (2 * n).succ_ne_zero)
    (fun c d h => by rw [orth, ite_eq_right (sub_ne_zero.2 h)])).2 (fun x => (f x : ℂ)) all
  ext x
  simpa using congrFun this x

/-- An eigenvalue of `M` with an eigenvector `f` is one of the cosines, and `f` is not orthogonal
to the corresponding wave. -/
lemma spectrum {f : ZMod (2 * n + 1) → ℝ} {μ : ℝ} (hf : f ≠ 0)
    (e : (cycle (2 * n + 1)).M f = μ • f) :
    ∃ k ≤ n, μ = Real.cos (θ n k) ∧ (dot f (co n k) ≠ 0 ∨ dot f (si n k) ≠ 0) := by
  by_contra! h
  refine hf (total n (fun k hk => ?_) fun k hk => ?_) <;> by_contra ne
  · have s := M_symm (cycle (2 * n + 1)) f (co n k)
    rw [e, (eigen n k).1, dot_smul_left, dot_smul_right] at s
    exact ne (h k hk (mul_right_cancel₀ ne s)).1
  · have s := M_symm (cycle (2 * n + 1)) f (si n k)
    rw [e, (eigen n k).2, dot_smul_left, dot_smul_right] at s
    exact ne (h k hk (mul_right_cancel₀ ne s)).2

lemma θ_bound {k : ℕ} (hk : k ≤ n) : 0 ≤ θ n k ∧ θ n k < Real.pi := by
  have : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  refine ⟨by unfold θ; positivity, ?_⟩
  rw [θ, div_lt_iff₀ this]
  have : (k : ℝ) ≤ n := by exact_mod_cast hk
  push_cast
  nlinarith [Real.pi_pos]

/-- The cosines and sines span all functions. -/
lemma span : Submodule.span ℝ ((co n '' {k | k ≤ n}) ∪ (si n '' {k | k ≤ n})) = ⊤ := by
  by_contra ne
  obtain ⟨φ, h0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ne)
  have form (g : ZMod (2 * n + 1) → ℝ) : φ g = dot (fun x => φ (Pi.single x 1)) g := by
    conv_lhs => rw [← (Pi.basisFun ℝ (ZMod (2 * n + 1))).sum_repr g, map_sum]
    simp [dot, mul_comm]
  have z := total n (f := fun x => φ (Pi.single x 1))
    (fun k hk => by rw [← form]; exact hφ (Submodule.subset_span (Or.inl ⟨k, hk, rfl⟩)))
    (fun k hk => by rw [← form]; exact hφ (Submodule.subset_span (Or.inr ⟨k, hk, rfl⟩)))
  exact h0 (LinearMap.ext fun g => by rw [form, z]; simp [dot])

lemma co_ne (k : ℕ) : co n k ≠ 0 := fun h => by simpa [co] using congrFun h 0

/-- The gap of the odd cycle is positive. -/
lemma lam_lt (hn : 1 ≤ n) : (cycle (2 * n + 1)).lam < 1 := by
  have : Fact (1 < 2 * n + 1) := ⟨by omega⟩
  obtain ⟨⟨μ, f, h0, hf, e, h⟩, -⟩ := lam_eigen (cycle (2 * n + 1))
  obtain ⟨k, hk, rfl, ne⟩ := spectrum n hf e
  have hb := θ_bound n hk
  -- the constants are excluded, because the sum of `f` is `0`
  have k0 : k ≠ 0 := by
    rintro rfl
    have a : dot f (co n 0) = 0 := by simpa [dot, co, θ] using h0
    have b : dot f (si n 0) = 0 := by simp [dot, si, θ]
    exact ne.elim (· a) (· b)
  have pos : 0 < θ n k := by
    have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero k0
    unfold θ; positivity
  rw [← h, abs_lt]
  constructor
  · rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hb.1, hb.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hb.2
  · rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hb.1, hb.2.le⟩ pos

/-- But `λ ≥ cos (2π/(2n+1))`. -/
lemma le_lam (hn : 1 ≤ n) : Real.cos (2 * Real.pi / (2 * n + 1)) ≤ (cycle (2 * n + 1)).lam := by
  have : Fact (1 < 2 * n + 1) := ⟨by omega⟩
  have e1 : θ n 1 = 2 * Real.pi / (2 * n + 1) := by simp [θ]
  rw [← e1]
  refine (le_abs_self _).trans ((lam_eigen (cycle (2 * n + 1))).2 _ (co n 1) ?_ (co_ne n 1)
    (eigen n 1).1)
  -- eigenvectors for different eigenvalues are orthogonal; here one of them is constant
  have s := M_sum (cycle (2 * n + 1)) (co n 1)
  rw [(eigen n 1).1] at s
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at s
  have hb := θ_bound n hn
  have pos : 0 < θ n 1 := by rw [e1]; positivity
  have lt : Real.cos (θ n 1) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hb.1, hb.2.le⟩ pos
  by_contra ne
  exact lt.ne (mul_right_cancel₀ ne (by rw [s, one_mul]))

lemma limit : Filter.Tendsto (fun n : ℕ => Real.cos (2 * Real.pi / (2 * n + 1))) Filter.atTop
    (nhds 1) := by
  have : Filter.Tendsto (fun n : ℕ => 2 * Real.pi / (2 * (n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.div_atTop tendsto_const_nhds ?_
    exact Filter.tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have := (Real.continuous_cos.tendsto 0).comp this
  rw [Real.cos_zero] at this
  exact this

/-- comb.expanders.false-connected.witness -/
theorem witness :
    -- the eigenvectors, and that they span all functions
    (∀ n k, (cycle (2 * n + 1)).M (co n k) = Real.cos (2 * Real.pi * k / (2 * n + 1)) • co n k ∧
      (cycle (2 * n + 1)).M (si n k) = Real.cos (2 * Real.pi * k / (2 * n + 1)) • si n k) ∧
    (∀ n, Submodule.span ℝ ((co n '' {k | k ≤ n}) ∪ (si n '' {k | k ≤ n})) = ⊤) ∧
    -- the eigenvalues are the cosines
    (∀ n (μ : ℝ), (∃ f ≠ 0, (cycle (2 * n + 1)).M f = μ • f) ↔
      ∃ k ≤ n, μ = Real.cos (2 * Real.pi * k / (2 * n + 1))) ∧
    (∀ n, 1 ≤ n → (cycle (2 * n + 1)).lam < 1 ∧
      Real.cos (2 * Real.pi / (2 * n + 1)) ≤ (cycle (2 * n + 1)).lam) ∧
    Filter.Tendsto (fun n : ℕ => Real.cos (2 * Real.pi / (2 * n + 1))) Filter.atTop (nhds 1) ∧
    ¬ Claim := by
  have hθ (n k : ℕ) : θ n k = 2 * Real.pi * k / (2 * n + 1) := by simp [θ]
  refine ⟨fun n k => by rw [← hθ]; exact eigen n k, span, fun n μ => ⟨?_, ?_⟩,
    fun n hn => ⟨lam_lt n hn, le_lam n hn⟩, limit, fun claim => ?_⟩
  · rintro ⟨f, hf, e⟩
    obtain ⟨k, hk, h, -⟩ := spectrum n hf e
    exact ⟨k, hk, by rw [← hθ, h]⟩
  · rintro ⟨k, -, rfl⟩
    exact ⟨co n k, co_ne n k, by rw [← hθ]; exact (eigen n k).1⟩
  · have (n : ℕ) : Fact (1 < 2 * (n + 1) + 1) := ⟨by omega⟩
    obtain ⟨-, c, hc, h⟩ := claim Bool (by simp) (fun n => ZMod (2 * (n + 1) + 1))
      (fun n => cycle (2 * (n + 1) + 1)) (by
        simp only [ZMod.card]
        exact Filter.tendsto_atTop_mono (fun n => by omega : ∀ n, n ≤ 2 * (n + 1) + 1)
          Filter.tendsto_id) fun n => lam_lt (n + 1) (by omega)
    refine hc.not_ge (le_of_tendsto (limit.comp (Filter.tendsto_add_atTop_nat 1)) ?_)
    exact Filter.Eventually.of_forall fun n => (le_lam (n + 1) (by omega)).trans (h n)

end Arche.Lessons.CombExpanders.FalseConnected
