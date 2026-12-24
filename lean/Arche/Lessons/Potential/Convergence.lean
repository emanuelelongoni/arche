import Arche.Lessons.Pde.Harnack

/-!
# Increasing sequences of harmonic functions (Harnack)

The conventions are those of `Arche.Lessons.Pde`: the space is `E n`, and `Harm U u` says that
`u` is twice continuously differentiable near each point of `U` with Laplace operator zero there.
-/

open MeasureTheory Metric Set Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Potential.Convergence
open Arche.Lessons.Pde Arche.Lessons.Pde.MeanValue
variable {n : ℕ} {U : Set (E n)} {h : ℕ → E n → ℝ}

/-- Case (a): the sequence tends to infinity at every point, uniformly on compact sets. -/
def Grows (U : Set (E n)) (h : ℕ → E n → ℝ) : Prop :=
  (∀ x ∈ U, Tendsto (fun k => h k x) atTop atTop) ∧
  ∀ A, IsCompact A → A ⊆ U → ∀ M : ℝ, ∃ k₀, ∀ k ≥ k₀, ∀ x ∈ A, M ≤ h k x

/-- Case (b): the sequence has a finite limit at every point, uniformly on compact sets,
and the limit is harmonic. -/
def Converges (U : Set (E n)) (h : ℕ → E n → ℝ) : Prop :=
  ∃ l : E n → ℝ, (∀ x ∈ U, Tendsto (fun k => h k x) atTop (𝓝 (l x))) ∧
    (∀ A, IsCompact A → A ⊆ U → TendstoUniformlyOn h l atTop A) ∧ Harm U l

lemma harmCont {u : E n → ℝ} (hu : Harm U u) : ContinuousOn u U :=
  fun x hx => (hu x hx).1.continuousAt.continuousWithinAt

/-- The integrals over a ball converge if the functions converge uniformly on the closed ball. -/
lemma ballLimit {l : E n → ℝ} {x : E n} {t : ℝ} (ch : ∀ k, ContinuousOn (h k) (closedBall x t))
    (cl : ContinuousOn l (closedBall x t)) (u : TendstoUniformlyOn h l atTop (closedBall x t)) :
    Tendsto (fun k => ∫ y in ball x t, h k y) atTop (𝓝 (∫ y in ball x t, l y)) := by
  have int {f : E n → ℝ} (cf : ContinuousOn f (closedBall x t)) : IntegrableOn f (ball x t) :=
    (cf.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [Metric.tendsto_atTop]
  intro ε pe
  let V := volume.real (ball x t)
  have pV : 0 ≤ V := measureReal_nonneg
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp u (ε / (V + 1)) (by positivity))
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, ← integral_sub (int (ch k)) (int cl)]
  have b := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := ball x t)
    (f := fun y => h k y - l y) (C := ε / (V + 1)) measure_ball_lt_top (fun y hy => by
      have := hN k hk y (ball_subset_closedBall hy)
      rw [dist_comm, Real.dist_eq] at this
      exact this.le)
  refine (Real.norm_eq_abs _ ▸ b).trans_lt ?_
  change ε / (V + 1) * V < ε
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- The averages pass to a locally uniform limit, so the limit is harmonic. -/
lemma limitHarmonic (hn : 2 ≤ n) (op : IsOpen U) (hh : ∀ k, Harm U (h k)) {l : E n → ℝ}
    (unif : ∀ A, IsCompact A → A ⊆ U → TendstoUniformlyOn h l atTop A) : Harm U l := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have cl : ContinuousOn l U :=
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact op).mpr
      fun A sub k => unif A k sub).continuousOn (Frequently.of_forall fun k => harmCont (hh k))
  refine ((meanValue op).2 cl fun x t pt sub => ?_).2
  have lim := ballLimit (fun k => (harmCont (hh k)).mono sub) (cl.mono sub)
    (unif _ (isCompact_closedBall _ _) sub)
  have val : Tendsto (fun k => ∫ y in ball x t, h k y) atTop
      (𝓝 (t ^ n * (volume.real (B n) * l x))) := by
    simp_rw [fun k => ((meanValue op).1 (hh k)).1 x t pt sub]
    have hx := (unif _ (isCompact_closedBall x t) sub).tendsto_at (mem_closedBall_self pt.le)
    exact (hx.const_mul _).const_mul _
  exact tendsto_nhds_unique lim val

/-- Harnack's constant for the compact set together with the chosen point, applied to the
nonnegative harmonic differences. -/
lemma control (hn : 2 ≤ n) (op : IsOpen U) (con : IsConnected U) (hh : ∀ k, Harm U (h k))
    (mono : ∀ k, ∀ x ∈ U, h k x ≤ h (k + 1) x) {x₀ : E n} (h₀ : x₀ ∈ U)
    {A : Set (E n)} (ka : IsCompact A) (sub : A ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ k l, k ≤ l → ∀ x ∈ A,
      h l x - h k x ≤ C * (h l x₀ - h k x₀) ∧ h l x₀ - h k x₀ ≤ C * (h l x - h k x) := by
  have inc (x) (hx : x ∈ U) : Monotone fun k => h k x := monotone_nat_of_le_succ (mono · x hx)
  obtain ⟨C, hC⟩ := Harnack.compact hn op con (ka.insert x₀) (insert_subset h₀ sub)
  refine ⟨max C 1, by positivity, fun k l kl x hx => ?_⟩
  have nn : ∀ z ∈ U, 0 ≤ (h l - h k) z := fun z hz => sub_nonneg.mpr (inc z hz kl)
  have hd := Maximum.harmSub (hh l) (hh k) op
  constructor
  · exact (hC x (mem_insert_of_mem _ hx) x₀ (mem_insert _ _) _ hd nn).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (nn _ h₀))
  · exact (hC x₀ (mem_insert _ _) x (mem_insert_of_mem _ hx) _ hd nn).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (nn _ (sub hx)))

/-- ana.potential.convergence.proof, Step 1. Boundedness at one point gives case (b). -/
theorem bounded (hn : 2 ≤ n) (op : IsOpen U) (con : IsConnected U) (hh : ∀ k, Harm U (h k))
    (mono : ∀ k, ∀ x ∈ U, h k x ≤ h (k + 1) x) {x₀ : E n} (h₀ : x₀ ∈ U)
    (bd : BddAbove (range fun k => h k x₀)) : Converges U h := by
  have inc (x) (hx : x ∈ U) : Monotone fun k => h k x := monotone_nat_of_le_succ (mono · x hx)
  let l := fun x => ⨆ k, h k x
  have l₀ : Tendsto (fun k => h k x₀) atTop (𝓝 (l x₀)) := tendsto_atTop_ciSup (inc _ h₀) bd
  have point (x) (hx : x ∈ U) : Tendsto (fun k => h k x) atTop (𝓝 (l x)) := by
    refine tendsto_atTop_ciSup (inc x hx) ?_
    obtain ⟨C, pC, hC⟩ := control hn op con hh mono h₀ isCompact_singleton
      (singleton_subset_iff.mpr hx)
    obtain ⟨M, hM⟩ := bd
    refine ⟨h 0 x + C * (M - h 0 x₀), ?_⟩
    rintro _ ⟨k, rfl⟩
    have a := (hC 0 k (Nat.zero_le _) x rfl).1
    have b := mul_le_mul_of_nonneg_left (sub_le_sub_right (hM ⟨k, rfl⟩) (h 0 x₀)) pC.le
    dsimp only at b ⊢
    linarith
  have unif (A) (ka : IsCompact A) (sub : A ⊆ U) : TendstoUniformlyOn h l atTop A := by
    obtain ⟨C, pC, hC⟩ := control hn op con hh mono h₀ ka sub
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε pe
    have small : Tendsto (fun k => C * (l x₀ - h k x₀)) atTop (𝓝 0) := by
      simpa using (l₀.const_sub (l x₀)).const_mul C
    filter_upwards [small.eventually (gt_mem_nhds pe)] with k hk x hx
    have up : l x - h k x ≤ C * (l x₀ - h k x₀) :=
      le_of_tendsto_of_tendsto ((point x (sub hx)).sub_const _) ((l₀.sub_const _).const_mul C)
        (eventually_atTop.mpr ⟨k, fun m hm => (hC k m hm x hx).1⟩)
    have low : 0 ≤ l x - h k x := sub_nonneg.mpr
      ((inc x (sub hx)).ge_of_tendsto (point x (sub hx)) k)
    rw [Real.dist_eq, abs_of_nonneg low]
    exact up.trans_lt hk
  exact ⟨l, point, unif, limitHarmonic hn op hh unif⟩

/-- ana.potential.convergence.proof, Step 2. Growth at one point gives case (a). -/
theorem unbounded (hn : 2 ≤ n) (op : IsOpen U) (con : IsConnected U) (hh : ∀ k, Harm U (h k))
    (mono : ∀ k, ∀ x ∈ U, h k x ≤ h (k + 1) x) {x₀ : E n} (h₀ : x₀ ∈ U)
    (bd : ¬ BddAbove (range fun k => h k x₀)) : Grows U h := by
  have l₀ : Tendsto (fun k => h k x₀) atTop atTop :=
    tendsto_atTop_atTop_of_monotone' (monotone_nat_of_le_succ (mono · x₀ h₀)) bd
  have unif (A) (ka : IsCompact A) (sub : A ⊆ U) (M : ℝ) :
      ∃ k₀, ∀ k ≥ k₀, ∀ x ∈ A, M ≤ h k x := by
    obtain ⟨C, pC, hC⟩ := control hn op con hh mono h₀ ka sub
    obtain ⟨m, hm⟩ := ka.exists_bound_of_continuousOn ((harmCont (hh 0)).mono sub)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (l₀.eventually_ge_atTop (h 0 x₀ + C * (M + m)))
    refine ⟨N, fun k hk x hx => ?_⟩
    have a := (hC 0 k (Nat.zero_le _) x hx).2
    have b := hN k hk
    have c : M + m ≤ h k x - h 0 x := le_of_mul_le_mul_left (by linarith) pC
    have d := (abs_le.mp (hm x hx)).1
    linarith
  refine ⟨fun x hx => tendsto_atTop.mpr fun M => ?_, unif⟩
  obtain ⟨N, hN⟩ := unif {x} isCompact_singleton (singleton_subset_iff.mpr hx) M
  exact eventually_atTop.mpr ⟨N, fun k hk => hN k hk x rfl⟩

/-- ana.potential.convergence.proof. Exactly one of the two cases holds, and boundedness at a
single point decides for case (b). -/
theorem increasing (hn : 2 ≤ n) (op : IsOpen U) (con : IsConnected U)
    (hh : ∀ k, Harm U (h k)) (mono : ∀ k, ∀ x ∈ U, h k x ≤ h (k + 1) x) :
    ((Grows U h ∧ ¬ Converges U h) ∨ (Converges U h ∧ ¬ Grows U h)) ∧
    ∀ x₀ ∈ U, BddAbove (range fun k => h k x₀) → Converges U h := by
  obtain ⟨x₀, h₀⟩ := con.nonempty
  have excl : ¬ (Grows U h ∧ Converges U h) := fun ⟨a, l, b, _⟩ =>
    not_tendsto_nhds_of_tendsto_atTop (a.1 x₀ h₀) _ (b x₀ h₀)
  refine ⟨?_, fun x hx => bounded hn op con hh mono hx⟩
  by_cases bd : BddAbove (range fun k => h k x₀)
  · have c := bounded hn op con hh mono h₀ bd
    exact Or.inr ⟨c, fun g => excl ⟨g, c⟩⟩
  · have g := unbounded hn op con hh mono h₀ bd
    exact Or.inl ⟨g, fun c => excl ⟨g, c⟩⟩

end Arche.Lessons.Potential.Convergence
