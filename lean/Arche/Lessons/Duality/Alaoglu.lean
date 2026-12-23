import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Tactic
import Arche.Lessons.Contractions.ArzelaAscoli

/-! The theorem of Banach and Alaoglu for a real normed space.

The dual space with the weak-star topology is `WeakDual ℝ X`. Its topology is given by the
seminorms `f ↦ |f x|`, by `WeakDual.withSeminorms`. -/

namespace Arche.Lessons.Duality.Alaoglu

open Set Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The product `Y` of the intervals `[-‖x‖, ‖x‖]`. -/
def box (X : Type*) [NormedAddCommGroup X] : Set (X → ℝ) := univ.pi fun x => Icc (-‖x‖) ‖x‖

/-- The linear functions among all functions on `X`. -/
def linear (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Set (X → ℝ) :=
  {f | (∀ x y, f (x + y) = f x + f y) ∧ ∀ (t : ℝ) (x : X), f (t • x) = t * f x}

omit [NormedSpace ℝ X] in
theorem mem_box {f : X → ℝ} : f ∈ box X ↔ ∀ x, |f x| ≤ ‖x‖ := by
  simp only [box, mem_univ_pi, mem_Icc, abs_le]

/-- A linear function in the product is a point of the dual ball. -/
theorem exists_of_linear {f : X → ℝ} (hb : ∀ x, |f x| ≤ ‖x‖) (hl : f ∈ linear X) :
    ∃ F : X →L[ℝ] ℝ, ‖F‖ ≤ 1 ∧ ∀ x, F x = f x := by
  let L : X →ₗ[ℝ] ℝ := { toFun := f, map_add' := hl.1, map_smul' := hl.2 }
  have hL : ∀ x, ‖L x‖ ≤ 1 * ‖x‖ := fun x => by rw [one_mul]; exact hb x
  exact ⟨L.mkContinuous 1 hL, L.mkContinuous_norm_le zero_le_one hL, fun _ => rfl⟩

/-- Every point of the dual ball satisfies `|f x| ≤ ‖x‖`. -/
theorem abs_apply_le {f : X →L[ℝ] ℝ} (hf : ‖f‖ ≤ 1) (x : X) : |f x| ≤ ‖x‖ := by
  simpa using f.le_of_opNorm_le hf x

/-- Step 1, part (a): the dual ball is a closed subset of the product. -/
theorem compact : IsCompact {f : WeakDual ℝ X | ‖WeakDual.toStrongDual f‖ ≤ 1} := by
  -- the weak-star topology is the one inherited from the product
  have ind : IsInducing fun (f : WeakDual ℝ X) (x : X) => f x := ⟨rfl⟩
  rw [ind.isCompact_iff]
  have image : (fun (f : WeakDual ℝ X) (x : X) => f x) ''
      {f | ‖WeakDual.toStrongDual f‖ ≤ 1} = box X ∩ linear X := by
    ext g
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨mem_box.2 fun x => abs_apply_le (f := WeakDual.toStrongDual f) hf x,
        fun x y => map_add f x y, fun t x => map_smul f t x⟩
    · rintro ⟨hb, hl⟩
      obtain ⟨F, hF, e⟩ := exists_of_linear (mem_box.1 hb) hl
      exact ⟨StrongDual.toWeakDual F, hF, funext e⟩
  rw [image]
  have compactBox : IsCompact (box X) := isCompact_univ_pi fun x => isCompact_Icc
  -- each condition of linearity concerns finitely many coordinates
  have closedLinear : IsClosed (linear X) := by
    have : linear X = (⋂ (x : X) (y : X), {f | f (x + y) = f x + f y}) ∩
        ⋂ (t : ℝ) (x : X), {f | f (t • x) = t * f x} := by
      ext f
      simp [linear]
    rw [this]
    refine (isClosed_iInter fun x => isClosed_iInter fun y => ?_).inter
      (isClosed_iInter fun t => isClosed_iInter fun x => ?_)
    · exact isClosed_eq (continuous_apply _) (by fun_prop)
    · exact isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply _))
  exact compactBox.inter_right closedLinear

/-- Step 2, part (b): a diagonal choice on a dense sequence, then Cauchy sequences. -/
theorem subsequence [TopologicalSpace.SeparableSpace X] (g : ℕ → X →L[ℝ] ℝ)
    (hg : ∀ n, ‖g n‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (f : X →L[ℝ] ℝ), StrictMono φ ∧ ‖f‖ ≤ 1 ∧
      ∀ x, Tendsto (fun k => g (φ k) x) atTop (𝓝 (f x)) := by
  let d := TopologicalSpace.denseSeq X
  -- the diagonal choice, for the values divided by `‖x‖ + 1`
  obtain ⟨φ, hφ, lim⟩ := Contractions.ArzelaAscoli.diagonal
    (fun n (x : X) => g n x / (‖x‖ + 1)) d (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    (fun n x => by
      have h := abs_apply_le (hg n) x
      have h0 := norm_nonneg x
      rw [mem_Icc, ← abs_le, abs_div, abs_of_pos (by positivity : 0 < ‖x‖ + 1),
        div_le_one (by positivity)]
      linarith)
  have conv (i : ℕ) : CauchySeq fun k => g (φ k) (d i) := by
    obtain ⟨v, hv⟩ := lim i
    have := hv.mul_const (‖d i‖ + 1)
    refine (this.congr fun k => ?_).cauchySeq
    exact div_mul_cancel₀ _ (by positivity)
  -- at every point the values form a Cauchy sequence
  have cauchy (x : X) : CauchySeq fun k => g (φ k) x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt x
      (show 0 < ε / 4 by positivity)
    rw [dist_eq_norm] at hi
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (conv i) (ε / 2) (by positivity)
    refine ⟨N, fun k hk l hl => ?_⟩
    have near (n : ℕ) : |g n x - g n (d i)| ≤ ε / 4 := by
      rw [← map_sub]
      exact (abs_apply_le (hg n) _).trans hi.le
    have h1 := abs_le.1 (near (φ k))
    have h2 := abs_le.1 (near (φ l))
    have h3 := hN k hk l hl
    rw [Real.dist_eq] at h3 ⊢
    have h3 := abs_lt.1 h3
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  -- the limit is linear and bounded by `‖x‖`
  choose f hf using fun x => cauchySeq_tendsto_of_complete (cauchy x)
  have hl : f ∈ linear X := by
    refine ⟨fun x y => ?_, fun t x => ?_⟩
    · refine tendsto_nhds_unique (hf (x + y)) (((hf x).add (hf y)).congr fun k => ?_)
      rw [map_add]
    · refine tendsto_nhds_unique (hf (t • x)) (((hf x).const_mul t).congr fun k => ?_)
      rw [map_smul, smul_eq_mul]
  have hb (x : X) : |f x| ≤ ‖x‖ :=
    le_of_tendsto (hf x).abs (Eventually.of_forall fun k => abs_apply_le (hg _) x)
  obtain ⟨F, hF, e⟩ := exists_of_linear hb hl
  exact ⟨φ, F, hφ, hF, fun x => by rw [e x]; exact hf x⟩

/-- `ana.duality.alaoglu.proof`. The dual ball is compact in the weak-star topology, and if `X`
has a countable dense subset, every sequence in it has a subsequence that converges at each point
to an element of the ball. -/
theorem alaoglu (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsCompact {f : WeakDual ℝ X | ‖WeakDual.toStrongDual f‖ ≤ 1} ∧
    ((∃ D : Set X, D.Countable ∧ Dense D) → ∀ g : ℕ → X →L[ℝ] ℝ, (∀ n, ‖g n‖ ≤ 1) →
      ∃ (φ : ℕ → ℕ) (f : X →L[ℝ] ℝ), StrictMono φ ∧ ‖f‖ ≤ 1 ∧
        ∀ x, Tendsto (fun k => g (φ k) x) atTop (𝓝 (f x))) :=
  ⟨compact, fun h g hg =>
    have : TopologicalSpace.SeparableSpace X := ⟨h⟩
    subsequence g hg⟩

end Arche.Lessons.Duality.Alaoglu
