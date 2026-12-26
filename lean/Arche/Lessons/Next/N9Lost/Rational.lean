import Arche.Lessons.Next.N9Lost.FlatEquations
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Real solutions and rational ones

Certificate for `x.mod.lost.rational.solution`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Lost.Rational

open Matrix

/-! ### Step 1: cyclic groups -/

/-- The equation `n y = 0` has only the solution `0` in `ℤ`, but `1` solves it in `ℤ/n`. -/
theorem cyclic (n : ℕ) (hn : 1 ≤ n) : Module.Flat ℤ (ZMod n) ↔ n = 1 := by
  constructor
  · intro hflat
    have hc := ((FlatEquations.flat_equations ℤ (ZMod n)).out 1 3).mp hflat
    obtain ⟨q, s, z, hs, hz⟩ := hc 1 le_rfl (fun _ => (n : ℤ)) (fun _ => 1) (by simp)
    have h0 : ∀ l, s l 0 = 0 := fun l => by
      have := hs l
      simp only [Fin.sum_univ_one] at this
      exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast (by omega : n ≠ 0))
    have h1 : (1 : ZMod n) = 0 := by simpa [h0] using hz 0
    have : ((1 : ℕ) : ZMod n) = 0 := by simpa using h1
    exact Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 n).mp this)
  · rintro rfl
    have : Subsingleton (ZMod 1) := inferInstanceAs (Subsingleton (Fin 1))
    infer_instance

/-- In every structure of a module over `ℤ/n` on `ℤ/2` the class of `k` multiplies by `k`. -/
theorem smul_eq {n : ℕ} [NeZero n] [Module (ZMod n) (ZMod 2)] (c : ZMod n) (z : ZMod 2) :
    c • z = (c.val : ZMod 2) * z := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

/-- Over `ℤ/4` the solutions of `2y = 0` in the ring kill `ℤ/2`. -/
theorem over_four (_ : Module (ZMod 4) (ZMod 2)) : ¬ Module.Flat (ZMod 4) (ZMod 2) := by
  intro hflat
  have hc := ((FlatEquations.flat_equations (ZMod 4) (ZMod 2)).out 1 3).mp hflat
  obtain ⟨q, s, z, hs, hz⟩ := hc 1 le_rfl (fun _ => 2) (fun _ => 1)
    (by rw [Fin.sum_univ_one, smul_eq]; decide)
  have hring : ∀ c : ZMod 4, 2 * c = 0 → (c = 0 ∨ c = 2) ∧ (c.val : ZMod 2) = 0 := by decide
  have h0 : ∀ l, s l 0 • z l = 0 := fun l => by
    rw [smul_eq, (hring _ (by simpa using hs l)).2, zero_mul]
  have h1 : (1 : ZMod 2) = 0 := by simpa [h0] using hz 0
  exact absurd h1 (by decide)

/-- Over `ℤ/6` the module `ℤ/2` is a direct summand of the ring, by `1 ↦ 3` and reduction. -/
theorem over_six (_ : Module (ZMod 6) (ZMod 2)) : Module.Flat (ZMod 6) (ZMod 2) := by
  let i : ZMod 2 →ₗ[ZMod 6] ZMod 6 :=
    { toFun := fun z => 3 * (z.val : ZMod 6)
      map_add' := by decide
      map_smul' := fun c z => by
        rw [smul_eq, RingHom.id_apply, smul_eq_mul]
        revert c z
        decide }
  let r : ZMod 6 →ₗ[ZMod 6] ZMod 2 :=
    { toFun := fun x => (x.val : ZMod 2)
      map_add' := by decide
      map_smul' := fun c x => by
        rw [smul_eq, RingHom.id_apply, smul_eq_mul]
        revert c x
        decide }
  refine Module.Flat.of_retract i r (LinearMap.ext fun z => ?_)
  change ((3 * (z.val : ZMod 6)).val : ZMod 2) = z
  revert z
  decide

/-! ### Step 2: real combinations -/

/-- Every real solution is a combination of integer solutions with real coefficients. -/
theorem real_combination {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (y : Fin n → ℝ)
    (hy : ∀ j, ∑ i, (A j i : ℝ) * y i = 0) :
    ∃ (q : ℕ) (s : Fin q → Fin n → ℤ) (z : Fin q → ℝ),
      (∀ l, A *ᵥ s l = 0) ∧ ∀ i, y i = ∑ l, (s l i : ℝ) * z l := by
  have : Module.Flat ℤ ℝ := inferInstance
  obtain ⟨q, s, z, hs, hz⟩ := FlatEquations.of_flat A y
    (funext fun j => by simpa [FlatEquations.act, zsmul_eq_mul] using hy j)
  exact ⟨q, s, z, hs, fun i => by simpa [zsmul_eq_mul] using hz i⟩

/-! ### Step 3: positive entries -/

/-- Real coefficients may be replaced by rational ones so close that all entries stay positive. -/
theorem rational_coefficients {n q : ℕ} (s : Fin q → Fin n → ℤ) (z : Fin q → ℝ)
    (hz : ∀ i, 0 < ∑ l, (s l i : ℝ) * z l) :
    ∃ w : Fin q → ℚ, ∀ i, 0 < ∑ l, (s l i : ℚ) * w l := by
  have hopen : IsOpen {x : Fin q → ℝ | ∀ i, 0 < ∑ l, (s l i : ℝ) * x l} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
  have hdense : DenseRange fun w : Fin q → ℚ => fun l => (w l : ℝ) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨w, hw⟩ := hdense.exists_mem_open hopen ⟨z, hz⟩
  refine ⟨w, fun i => ?_⟩
  have h : (0 : ℝ) < ∑ l, (s l i : ℝ) * (w l : ℝ) := hw i
  exact_mod_cast h

/-- A real solution with positive entries gives one with entries that are positive whole numbers. -/
theorem positive {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (y : Fin n → ℝ)
    (hy : ∀ j, ∑ i, (A j i : ℝ) * y i = 0) (hpos : ∀ i, 0 < y i) :
    ∃ x : Fin n → ℤ, (∀ i, 0 < x i) ∧ A *ᵥ x = 0 := by
  obtain ⟨q, s, z, hs, hz⟩ := real_combination A y hy
  obtain ⟨w, hw⟩ := rational_coefficients s z fun i => hz i ▸ hpos i
  -- a common denominator `d` of the coefficients: `d w_l = u_l`
  let d : ℕ := ∏ l, (w l).den
  have hd : 0 < d := Finset.prod_pos fun l _ => (w l).den_pos
  have hu : ∀ l, ∃ u : ℤ, (u : ℚ) = d * w l := fun l => by
    obtain ⟨k, hk⟩ : (w l).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
    refine ⟨k * (w l).num, ?_⟩
    have := Rat.den_mul_eq_num (w l)
    rw [hk]
    push_cast
    rw [← this]
    ring
  choose u hu using hu
  refine ⟨∑ l, u l • s l, fun i => ?_, ?_⟩
  · have h1 : (((∑ l, u l • s l) i : ℤ) : ℚ) = d * ∑ l, (s l i : ℚ) * w l := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, hu,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have h2 : (0 : ℚ) < ((∑ l, u l • s l) i : ℤ) := by
      rw [h1]
      exact mul_pos (by exact_mod_cast hd) (hw i)
    exact_mod_cast h2
  · rw [Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [Matrix.mulVec_smul, hs l, smul_zero]

/-- `x.mod.lost.rational.solution`.  (a) `ℤ/n` with `n ≥ 1` is flat over `ℤ` only for `n = 1`;
`ℤ/2` is not flat over `ℤ/4` and is flat over `ℤ/6`, for the only module structures there are.
(b) Every real solution of `A y = 0` with an integer matrix `A` is a combination of integer
solutions with real coefficients.  (c) If there is a real solution with positive entries, there is
one whose entries are positive whole numbers. -/
theorem rational :
    ((∀ n : ℕ, 1 ≤ n → (Module.Flat ℤ (ZMod n) ↔ n = 1)) ∧
      (Nonempty (Module (ZMod 4) (ZMod 2)) ∧
        ∀ _ : Module (ZMod 4) (ZMod 2), ¬ Module.Flat (ZMod 4) (ZMod 2)) ∧
      (Nonempty (Module (ZMod 6) (ZMod 2)) ∧
        ∀ _ : Module (ZMod 6) (ZMod 2), Module.Flat (ZMod 6) (ZMod 2))) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (y : Fin n → ℝ),
      (∀ j, ∑ i, (A j i : ℝ) * y i = 0) →
        ∃ (q : ℕ) (s : Fin q → Fin n → ℤ) (z : Fin q → ℝ),
          (∀ l, A *ᵥ s l = 0) ∧ ∀ i, y i = ∑ l, (s l i : ℝ) * z l) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
      (∃ y : Fin n → ℝ, (∀ j, ∑ i, (A j i : ℝ) * y i = 0) ∧ ∀ i, 0 < y i) →
        ∃ x : Fin n → ℤ, (∀ i, 0 < x i) ∧ A *ᵥ x = 0) :=
  ⟨⟨cyclic,
    ⟨⟨Module.compHom _ (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2))⟩, over_four⟩,
    ⟨⟨Module.compHom _ (ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2))⟩, over_six⟩⟩,
    fun _ _ => real_combination, fun _ _ A ⟨y, hy, hpos⟩ => positive A y hy hpos⟩

end Arche.Lessons.Next.N9Lost.Rational
