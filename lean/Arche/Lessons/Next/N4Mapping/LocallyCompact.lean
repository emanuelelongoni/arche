import Arche.Lessons.CompactSpaces.RieszBall
import Arche.Lessons.CompactSpaces.ThreeForms
import Arche.Lessons.Next.N4Mapping.Wishes

/-!
A metric space `X` has a topology on `C(X, ℝ)` that lets exactly the films pass if and only if each
point has a compact neighbourhood. The spaces `ℚ` and every normed space of infinite dimension have
none.
-/

namespace Arche.Lessons.Next.N4Mapping.LocallyCompact
set_option linter.dupNamespace false
open Set Filter Topology OnePoint
open Arche.Lessons.CompactSpaces
open Arche.Lessons.Next.N4Mapping.OneTopology Arche.Lessons.Next.N4Mapping.Wishes

universe u w

/-- The topology lets every film pass and only films (parameter spaces in the universe `w`). -/
def Right {X : Type u} [TopologicalSpace X] (T : TopologicalSpace C(X, ℝ)) : Prop :=
  EveryFilm.{u, 0, w} T ∧ OnlyFilms.{u, 0, w} T

section Tents
variable {X : Type u} [MetricSpace X]

/-- The sequence `x` has no convergent subsequence. -/
def Escapes (x : ℕ → X) : Prop :=
  ∀ (a : X) (φ : ℕ → ℕ), StrictMono φ → ¬ Tendsto (x ∘ φ) atTop (𝓝 a)

/-- The tents: `max(0, 2 - (n+1) d(y, x_n))` for the parameter `n`, and `0` for the parameter `∞`. -/
noncomputable def tent (x : ℕ → X) (z : OnePoint ℕ) (y : X) : ℝ :=
  z.elim 0 fun n => max 0 (2 - ((n : ℝ) + 1) * dist y (x n))

/-- From some index on, an escaping sequence stays away from a given point. -/
theorem stays_away {x : ℕ → X} (hx : Escapes x) (a : X) :
    ∃ ε > 0, ∃ N : ℕ, ∀ n ≥ N, 2 * ε ≤ dist a (x n) := by
  by_contra hno
  push Not at hno
  have hc : MapClusterPt a atTop x := by
    rw [mapClusterPt_iff_frequently]
    intro s hs
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hs
    refine frequently_atTop.2 fun N => ?_
    obtain ⟨n, hn, h⟩ := hno (r / 2) (half_pos hr) N
    exact ⟨n, hn, hrs (by rw [Metric.mem_ball, dist_comm]; linarith)⟩
  obtain ⟨φ, hφ, h⟩ := MapClusterPt.tendsto_subseq hc
  exact hx a φ hφ h

/-- Step 1: the tents over an escaping sequence form a film with the parameters `0, 1, 2, …, ∞`. -/
theorem tent_film {x : ℕ → X} (hx : Escapes x) :
    Continuous fun p : X × OnePoint ℕ => tent x p.2 p.1 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, z⟩
  induction z with
  | coe n =>
    -- `{n}` is open among the parameters, and the tent `f_n` is continuous
    have hopen : IsOpen {p : X × OnePoint ℕ | p.2 = (n : OnePoint ℕ)} := by
      have h : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
        rw [isOpen_iff_of_notMem (by simp)]
        exact isOpen_discrete _
      exact h.preimage continuous_snd
    have hf : Continuous fun p : X × OnePoint ℕ =>
        max 0 (2 - ((n : ℝ) + 1) * dist p.1 (x n)) := by fun_prop
    refine hf.continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds rfl]
    rintro ⟨y, z⟩ (rfl : z = _)
    rfl
  | infty =>
    obtain ⟨ε, hε, N, hN⟩ := stays_away hx a
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    have hW : IsOpen {z : OnePoint ℕ | ∀ n : ℕ, z = n → max N M ≤ n} := by
      rw [isOpen_iff_of_mem' (by simp)]
      refine ⟨(finite_lt_nat (max N M)).subset (fun n hn => ?_) |>.isCompact, isOpen_discrete _⟩
      by_contra h
      refine hn fun m hm => ?_
      rw [← OnePoint.coe_injective hm]
      exact not_lt.1 h
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds a hε) (hW.mem_nhds (by simp))]
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    have hy : dist y a < ε := hy
    induction z with
    | infty => rfl
    | coe n =>
      have hn : max N M ≤ n := hz n rfl
      have hd : ε < dist y (x n) := by
        have h1 := hN n ((le_max_left _ _).trans hn)
        have h2 := dist_triangle_left a (x n) y
        linarith
      have hMn : (M : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
      have h2 : 2 < (n : ℝ) * ε := (div_lt_iff₀ hε).1 (hM.trans_le hMn)
      have h3 : (n : ℝ) * ε ≤ ((n : ℝ) + 1) * dist y (x n) :=
        mul_le_mul (by linarith) hd.le hε.le (by positivity)
      exact (max_eq_left (by linarith)).symm

/-- A closed subset without a compact topology contains a sequence that escapes. -/
theorem exists_escaping {B : Set X} (hB : IsClosed B) (hc : ¬ IsCompact B) :
    ∃ x : ℕ → X, (∀ n, x n ∈ B) ∧ Escapes x := by
  have hs : ¬ ThreeForms.Sequential B := fun hs => hc <| isCompact_iff_compactSpace.2 <|
    (ThreeForms.cycle B).2.2 ((ThreeForms.cycle B).2.1 hs)
  unfold ThreeForms.Sequential at hs
  push Not at hs
  obtain ⟨x, hx⟩ := hs
  refine ⟨fun n => x n, fun n => (x n).2, fun a φ hφ h => ?_⟩
  have ha : a ∈ B := hB.mem_of_tendsto h (Eventually.of_forall fun n => (x (φ n)).2)
  exact hx ⟨a, ha⟩ φ hφ (tendsto_subtype_rng.2 h)

/-- Step 2: if some point has no compact neighbourhood, no topology on `C(X, ℝ)` lets every film pass
and only films. -/
theorem no_topology {x₀ : X} (h₀ : ¬ ∃ C ∈ 𝓝 x₀, IsCompact C) (T : TopologicalSpace C(X, ℝ)) :
    ¬ Right.{u, u} T := by
  rintro ⟨hE, hO⟩
  have he : EvaluationContinuous T := evaluation_of_only hO
  -- the open sets `U` and `W` are chosen before the tents
  have hopen := (@continuous_def _ _ (@instTopologicalSpaceProd _ _ _ T) _ _).1 he
    (Metric.ball 0 1) Metric.isOpen_ball
  obtain ⟨U, W, hU, hW, hxU, h0W, hUW⟩ := (@isOpen_prod_iff _ _ _ T _).1 hopen x₀ 0 (by simp)
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hxU)
  obtain ⟨x, hxB, hx⟩ := exists_escaping (Metric.isClosed_closedBall (x := x₀) (ε := r))
    fun hc => h₀ ⟨_, Metric.closedBall_mem_nhds x₀ hr, hc⟩
  -- the film of the tents, with the parameter space lifted to the universe of `X`
  let g : C(X × ULift.{u} (OnePoint ℕ), ℝ) := ⟨fun p => tent x p.2.down p.1,
    (tent_film hx).comp (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))⟩
  have ha : Continuous[_, T] fun z : OnePoint ℕ => picture g ⟨z⟩ :=
    @Continuous.comp _ _ _ _ _ T _ _ (hE _ g) continuous_uliftUp
  have hWo : IsOpen ((fun z : OnePoint ℕ => picture g ⟨z⟩) ⁻¹' W) :=
    (@continuous_def _ _ _ T _).1 ha W hW
  have hinf : ∞ ∈ (fun z : OnePoint ℕ => picture g ⟨z⟩) ⁻¹' W := by
    have : picture g ⟨∞⟩ = 0 := rfl
    change picture g ⟨∞⟩ ∈ W
    rwa [this]
  -- the parameters outside `W` are finitely many
  have hfin := ((isOpen_iff_of_mem' hinf).1 hWo).1.finite_of_discrete
  obtain ⟨n, hn⟩ := hfin.infinite_compl.nonempty
  rw [compl_compl] at hn
  have hlt : (picture g ⟨(n : OnePoint ℕ)⟩) (x n) ∈ Metric.ball (0 : ℝ) 1 :=
    hUW (show (x n, picture g ⟨(n : OnePoint ℕ)⟩) ∈ U ×ˢ W from ⟨hrU (hxB n), hn⟩)
  have h2 : (picture g ⟨(n : OnePoint ℕ)⟩) (x n) = 2 := by
    change max 0 (2 - ((n : ℝ) + 1) * dist (x n) (x n)) = 2
    simp
  rw [h2] at hlt
  norm_num at hlt

/-- Step 3: if each point has a compact neighbourhood, the compact-open topology is right. -/
theorem wishes_right (h : ∀ x : X, ∃ C ∈ 𝓝 x, IsCompact C) : Right.{u, w} (wishes X ℝ) :=
  ⟨every_film, only_films h⟩

/-- A compact neighbourhood contains a compact closed ball. -/
theorem compact_ball {x₀ : X} (h : ∃ C ∈ 𝓝 x₀, IsCompact C) :
    ∃ r > 0, IsCompact (Metric.closedBall x₀ r) := by
  obtain ⟨C, hC, hc⟩ := h
  obtain ⟨r, hr, hrC⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hC
  exact ⟨r, hr, hc.of_isClosed_subset Metric.isClosed_closedBall hrC⟩

end Tents

/-- Step 4 for `ℚ`: every closed ball contains a sequence that tends to an irrational number. -/
theorem rat_no_compact (q : ℚ) : ¬ ∃ C ∈ 𝓝 q, IsCompact C := by
  intro h
  obtain ⟨r, hr, hc⟩ := compact_ball h
  obtain ⟨y, hy, hqy, hyr⟩ := exists_irrational_btwn (show (q : ℝ) < q + r by linarith)
  -- rational numbers `s n > y` in the ball with `s n → y`
  have hlt (n : ℕ) : y < min ((q : ℝ) + r) (y + 1 / ((n : ℝ) + 1)) :=
    lt_min hyr (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
  choose s hs₁ hs₂ using fun n => exists_rat_btwn (hlt n)
  have hlim : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 y) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => (hs₁ n).le) fun n => ((hs₂ n).trans_le (min_le_right _ _)).le
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hball (n) : s n ∈ Metric.closedBall q r := by
    rw [Metric.mem_closedBall, Rat.dist_eq, abs_le]
    have := (hs₂ n).trans_le (min_le_left _ _)
    constructor <;> linarith [hs₁ n]
  have : CompactSpace (Metric.closedBall q r) := isCompact_iff_compactSpace.1 hc
  obtain ⟨a, φ, hφ, ha⟩ := (ThreeForms.cycle (Metric.closedBall q r)).1 this
    fun n => ⟨s n, hball n⟩
  have h1 : Tendsto (fun n => (s (φ n) : ℝ)) atTop (𝓝 ((a : ℚ) : ℝ)) :=
    (Rat.continuous_coe_real.tendsto _).comp ((continuous_subtypeVal.tendsto a).comp ha)
  exact hy ⟨a, tendsto_nhds_unique h1 (hlim.comp hφ.tendsto_atTop)⟩

/-- Step 4 for a normed space: a compact closed ball around any point gives a compact unit ball, by the
homeomorphism `x ↦ x₀ + r x`. -/
theorem normed_no_compact {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : ¬ FiniteDimensional ℝ E) (x₀ : E) : ¬ ∃ C ∈ 𝓝 x₀, IsCompact C := by
  intro h
  obtain ⟨r, hr, hc⟩ := compact_ball h
  let e : E ≃ₜ E := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft x₀)
  have he : e '' Metric.closedBall 0 1 = Metric.closedBall x₀ r := by
    ext y
    rw [← e.apply_symm_apply y, e.injective.mem_set_image]
    generalize e.symm y = z
    have : e z = x₀ + r • z := rfl
    rw [this, mem_closedBall_iff_norm, mem_closedBall_iff_norm, sub_zero, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_iff_le_one_right hr).symm
  exact hE ((RieszBall.parts E).2.2 (e.isCompact_image.1 (he ▸ hc)))

/-- `top.mapping.locally-compact`, certifies `top.mapping.locally-compact.proof`. (a) For a metric
space `X` there is a topology on `C(X, ℝ)` that lets every film pass and only films, if and only if
each point of `X` has a compact neighbourhood; then one topology does it for the parameter spaces of
every universe `w`. (b) There is none for `X = ℚ`. (c) There is none for a real normed space of
infinite dimension. -/
theorem locally_compact :
    (∀ (X : Type u) [MetricSpace X],
      ((∃ T : TopologicalSpace C(X, ℝ), Right.{u, u} T) ↔ ∀ x : X, ∃ C ∈ 𝓝 x, IsCompact C) ∧
      ((∀ x : X, ∃ C ∈ 𝓝 x, IsCompact C) → Right.{u, w} (wishes X ℝ))) ∧
    (¬ ∃ T : TopologicalSpace C(ℚ, ℝ), Right.{0, 0} T) ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E], ¬ FiniteDimensional ℝ E →
      ¬ ∃ T : TopologicalSpace C(E, ℝ), Right.{u, u} T := by
  refine ⟨fun X _ => ⟨⟨fun ⟨T, hT⟩ x => ?_, fun h => ⟨_, wishes_right h⟩⟩, wishes_right⟩, ?_, ?_⟩
  · by_contra hx
    exact no_topology hx T hT
  · rintro ⟨T, hT⟩
    exact no_topology (rat_no_compact 0) T hT
  · rintro E _ _ hE ⟨T, hT⟩
    exact no_topology (normed_no_compact hE 0) T hT

end Arche.Lessons.Next.N4Mapping.LocallyCompact
