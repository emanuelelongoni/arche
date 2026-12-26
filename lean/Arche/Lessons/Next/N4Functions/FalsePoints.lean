import Arche.Lessons.Metrisation.CompletelyRegular
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! The line on which `ℝ` without the fractions `1/n` is open: functions tell its points apart, but
it is not a part of a cube. -/

open Set Topology Filter

namespace Arche.Lessons.Next.N4Functions.FalsePoints

open Arche.Lessons.Metrisation.CompletelyRegular (CR)

universe u

/-- The fractions `1, 1/2, 1/3, …`. -/
noncomputable def K : Set ℝ := range fun n : ℕ => 1 / ((n : ℝ) + 1)

/-- The intervals `(a,b)` and the sets `(a,b) \ K`. -/
def Pieces : Set (Set ℝ) := {S | ∃ a b : ℝ, S = Ioo a b ∨ S = Ioo a b \ K}

/-- The intersection of two pieces is a piece. -/
theorem pieces_inter {S T : Set ℝ} (hS : S ∈ Pieces) (hT : T ∈ Pieces) : S ∩ T ∈ Pieces := by
  obtain ⟨a, b, hS⟩ := hS
  obtain ⟨c, e, hT⟩ := hT
  refine ⟨max a c, min b e, ?_⟩
  rw [show Ioo (max a c) (min b e) = Ioo a b ∩ Ioo c e from Ioo_inter_Ioo.symm]
  rcases hS with rfl | rfl <;> rcases hT with rfl | rfl
  · exact Or.inl rfl
  · right; ext x; simp only [mem_inter_iff, Set.mem_sdiff]; tauto
  · right; ext x; simp only [mem_inter_iff, Set.mem_sdiff]; tauto
  · right; ext x; simp only [mem_inter_iff, Set.mem_sdiff]; tauto

/-- The set `ℝ` with the new topology. -/
def Line : Type := ℝ

/-- A set is a union of pieces if each of its points has a piece around it inside the set. -/
theorem union_iff {U : Set ℝ} :
    (∃ F ⊆ Pieces, U = ⋃₀ F) ↔ ∀ x ∈ U, ∃ S ∈ Pieces, x ∈ S ∧ S ⊆ U := by
  constructor
  · rintro ⟨F, hF, rfl⟩ x ⟨S, hS, hx⟩
    exact ⟨S, hF hS, hx, subset_sUnion_of_mem hS⟩
  · intro h
    refine ⟨{S | S ∈ Pieces ∧ S ⊆ U}, fun S hS => hS.1, Subset.antisymm (fun x hx => ?_)
      (sUnion_subset fun S hS => hS.2)⟩
    obtain ⟨S, hS, xS, sub⟩ := h x hx
    exact ⟨S, ⟨hS, sub⟩, xS⟩

/-- The open sets are the unions of intervals `(a,b)` and of sets `(a,b) \ K`. -/
instance : TopologicalSpace Line where
  IsOpen U := ∃ F ⊆ Pieces, U = ⋃₀ F
  isOpen_univ := union_iff.mpr fun x _ =>
    ⟨Ioo (x - 1) (x + 1), ⟨_, _, Or.inl rfl⟩, by constructor <;> linarith, subset_univ _⟩
  isOpen_inter U V hU hV := union_iff.mpr fun x hx => by
    obtain ⟨S, hS, xS, sS⟩ := union_iff.mp hU x hx.1
    obtain ⟨T, hT, xT, sT⟩ := union_iff.mp hV x hx.2
    exact ⟨S ∩ T, pieces_inter hS hT, ⟨xS, xT⟩, inter_subset_inter sS sT⟩
  isOpen_sUnion C hC := union_iff.mpr fun x hx => by
    obtain ⟨U, hU, xU⟩ := hx
    obtain ⟨S, hS, xS, sS⟩ := union_iff.mp (hC U hU) x xU
    exact ⟨S, hS, xS, sS.trans (subset_sUnion_of_mem hU)⟩

/-- A real number as a point of the new space. -/
def pt (x : ℝ) : Line := x

/-- A point of the new space as a real number. -/
def val (x : Line) : ℝ := x

theorem isOpen_iff {U : Set Line} :
    IsOpen U ↔ ∀ x ∈ U, ∃ S ∈ Pieces, x ∈ S ∧ S ⊆ U := union_iff

/-- The topology contains all usual open sets: the map `val` to the usual line is continuous. -/
theorem val_continuous : Continuous val := by
  refine ⟨fun U hU => isOpen_iff.mpr fun x hx => ?_⟩
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp hU (val x) hx
  rw [Real.ball_eq_Ioo] at sub
  exact ⟨_, ⟨_, _, Or.inl rfl⟩, ⟨sub_lt_self (val x) hr, lt_add_of_pos_right (val x) hr⟩, sub⟩

/-- The function `x ↦ min(1,|x-p|)`. -/
noncomputable def away (p : ℝ) : C(Line, unitInterval) where
  toFun x := ⟨min 1 |val x - p|, le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩
  continuous_toFun :=
    (continuous_const.min (val_continuous.sub continuous_const).abs).subtype_mk _

/-- These functions tell any two points apart. -/
theorem tells_apart (x y : Line) (ne : x ≠ y) : ∃ f : C(Line, unitInterval), f x ≠ f y := by
  refine ⟨away (val x), fun h => ?_⟩
  have h' : min 1 |val x - val x| = min 1 |val y - val x| := congrArg Subtype.val h
  rw [sub_self, abs_zero, min_eq_right zero_le_one] at h'
  have pos : 0 < min 1 |val y - val x| :=
    lt_min one_pos (abs_pos.mpr (sub_ne_zero.mpr fun e => ne (show x = y from e.symm)))
  exact pos.ne h'

theorem zero_not_mem : (0 : ℝ) ∉ K := by
  rintro ⟨n, hn⟩
  exact (Nat.one_div_pos_of_nat (α := ℝ) (n := n)).ne' hn

/-- `K` is closed: its complement is the union of the sets `(-n,n) \ K`. -/
theorem K_closed : IsClosed (val ⁻¹' K) := by
  refine isOpen_compl_iff.mp ⟨range fun n : ℕ => Ioo (-(n : ℝ)) n \ K, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨_, _, Or.inr rfl⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt |val x|
      exact ⟨_, ⟨n, rfl⟩, abs_lt.mp hn, hx⟩
    · rintro ⟨_, ⟨n, rfl⟩, hx⟩
      exact hx.2

/-- The sequence `1, 1/2, 1/3, …` in the new space. -/
noncomputable def seq (n : ℕ) : Line := pt (1 / ((n : ℝ) + 1))

/-- The sequence does not converge to `0` in the new space. -/
theorem seq_not : ¬Tendsto seq atTop (𝓝 (pt 0)) := by
  intro h
  have mem : (val ⁻¹' K)ᶜ ∈ 𝓝 (pt 0) := K_closed.isOpen_compl.mem_nhds zero_not_mem
  obtain ⟨n, hn⟩ := (h.eventually mem).exists
  exact hn ⟨n, rfl⟩

/-- An open set that contains `0` contains some `(-ε,ε) \ K`. -/
theorem around_zero {U : Set Line} (hU : IsOpen U) (h : pt 0 ∈ U) :
    ∃ ε > 0, ∀ y : ℝ, |y| < ε → y ∉ K → pt y ∈ U := by
  obtain ⟨S, ⟨a, b, hS⟩, h0, sub⟩ := isOpen_iff.mp hU _ h
  have hab : a < 0 ∧ 0 < b := by
    rcases hS with rfl | rfl
    · exact h0
    · exact h0.1
  refine ⟨min (-a) b, lt_min (neg_pos.mpr hab.1) hab.2, fun y hy hK => sub ?_⟩
  obtain ⟨h1, h2⟩ := abs_lt.mp hy
  have hy' : y ∈ Ioo a b := ⟨by linarith [min_le_left (-a) b], h2.trans_le (min_le_right _ _)⟩
  rcases hS with rfl | rfl
  · exact hy'
  · exact ⟨hy', hK⟩

/-- An open set that contains a point of `K` contains a whole interval around it. -/
theorem around_K {U : Set Line} (hU : IsOpen U) {k : ℝ} (hk : k ∈ K) (h : pt k ∈ U) :
    ∃ a b, a < k ∧ k < b ∧ ∀ y ∈ Ioo a b, pt y ∈ U := by
  obtain ⟨S, ⟨a, b, hS⟩, hx, sub⟩ := isOpen_iff.mp hU _ h
  rcases hS with rfl | rfl
  · exact ⟨a, b, hx.1, hx.2, fun y hy => sub hy⟩
  · exact absurd hk hx.2

/-- Every interval contains points outside `K`, since `K` is countable. -/
theorem outside {a b : ℝ} (h : a < b) : ∃ y ∈ Ioo a b, y ∉ K := by
  by_contra! all
  exact (Cardinal.Real.Ioo_countable_iff.not.mpr (not_le.mpr h)) ((countable_range _).mono all)

/-- The estimate at `0`: for a continuous `f` and `r > 0` there is `ε > 0` with
`|f(y) - f(0)| < r` whenever `|y| < ε`, whether `y` is in `K` or not. -/
theorem near_zero {f : Line → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ y : ℝ, |y| < ε → |f (pt y) - f (pt 0)| < r := by
  have near (p : Line) : IsOpen {y | |f y - f p| < r / 2} :=
    isOpen_lt (hf.sub continuous_const).abs continuous_const
  have self (p : Line) : p ∈ {y | |f y - f p| < r / 2} := by
    change |f p - f p| < r / 2
    rw [sub_self, abs_zero]; exact half_pos hr
  obtain ⟨ε, hε, h0⟩ := around_zero (near (pt 0)) (self _)
  refine ⟨ε, hε, fun k hk => ?_⟩
  by_cases hkK : k ∈ K
  swap
  · exact (h0 k hk hkK).trans (half_lt_self hr)
  have hpos : 0 < k := by
    obtain ⟨n, rfl⟩ := hkK
    exact Nat.one_div_pos_of_nat
  have hlt : k < ε := (le_abs_self k).trans_lt hk
  obtain ⟨a, b, ha, hb, h1⟩ := around_K (near (pt k)) hkK (self _)
  obtain ⟨y, hy, hyK⟩ := outside (max_lt (lt_min hb hlt |>.trans_le' ha.le) (lt_min
    (hpos.trans hb) hε) : max a 0 < min b ε)
  have y0 : 0 < y := (le_max_right a 0).trans_lt hy.1
  have e0 : |f (pt y) - f (pt 0)| < r / 2 :=
    h0 y (by rw [abs_of_pos y0]; exact hy.2.trans_le (min_le_right _ _)) hyK
  have e1 : |f (pt y) - f (pt k)| < r / 2 :=
    h1 y ⟨(le_max_left a 0).trans_lt hy.1, hy.2.trans_le (min_le_left _ _)⟩
  have := abs_sub_le (f (pt k)) (f (pt y)) (f (pt 0))
  rw [abs_sub_comm (f (pt k)) (f (pt y))] at this
  linarith

/-- No function sees this: a continuous `f` has `f(1/n) → f(0)`. -/
theorem function_limit {f : Line → ℝ} (hf : Continuous f) :
    Tendsto (fun n => f (seq n)) atTop (𝓝 (f (pt 0))) := by
  refine Metric.tendsto_atTop.mpr fun r hr => ?_
  obtain ⟨ε, hε, h⟩ := near_zero hf hr
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => ?_⟩
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  rw [Real.dist_eq]
  exact h _ (by rw [abs_of_pos hpos]; exact (Nat.one_div_le_one_div hn).trans_lt hN)

/-- Some interval around `p ≠ 0` contains no point of `K` except perhaps `p` itself. -/
theorem isolated {p : ℝ} (hp : p ≠ 0) :
    ∃ a b, a < p ∧ p < b ∧ ∀ y ∈ Ioo a b, y ∈ K → y = p := by
  rcases hp.lt_or_gt with neg | pos
  · refine ⟨p - 1, 0, by linarith, neg, fun y hy hK => ?_⟩
    obtain ⟨n, rfl⟩ := hK
    exact absurd hy.2 (not_lt.mpr Nat.one_div_pos_of_nat.le)
  · -- only finitely many fractions are larger than `p / 2`
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos pos)
    let F : Set ℝ := (fun n : ℕ => 1 / ((n : ℝ) + 1)) '' Iio N \ {p}
    have fin : F.Finite := ((finite_Iio N).image _).sdiff
    have nhds : Fᶜ ∩ Ioi (p / 2) ∈ 𝓝 p :=
      inter_mem (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
        (Ioi_mem_nhds (half_lt_self pos))
    obtain ⟨a, b, hab, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp nhds
    refine ⟨a, b, hab.1, hab.2, fun y hy hK => ?_⟩
    obtain ⟨n, rfl⟩ := hK
    by_contra ne
    refine (sub hy).1 ⟨⟨n, ?_, rfl⟩, ne⟩
    by_contra hn
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := Nat.one_div_le_one_div (not_lt.mp hn)
    have h2 : p / 2 < 1 / ((n : ℝ) + 1) := (sub hy).2
    linarith

/-- An open set that contains `p ≠ 0` contains an interval around `p`. -/
theorem around_other {U : Set Line} (hU : IsOpen U) {p : ℝ} (hp : p ≠ 0) (h : pt p ∈ U) :
    ∃ a b, a < p ∧ p < b ∧ ∀ y ∈ Ioo a b, pt y ∈ U := by
  obtain ⟨S, ⟨a, b, hS⟩, hx, sub⟩ := isOpen_iff.mp hU _ h
  rcases hS with rfl | rfl
  · exact ⟨a, b, hx.1, hx.2, fun y hy => sub hy⟩
  · obtain ⟨c, e, hc, he, only⟩ := isolated hp
    refine ⟨max a c, min b e, max_lt hx.1.1 hc, lt_min hx.1.2 he, fun y hy => sub ⟨?_, ?_⟩⟩
    · exact ⟨(le_max_left a c).trans_lt hy.1, hy.2.trans_le (min_le_left b e)⟩
    · intro hK
      have eq : y = p :=
        only y ⟨(le_max_right a c).trans_lt hy.1, hy.2.trans_le (min_le_right b e)⟩ hK
      exact hx.2 (eq ▸ hK)

/-- The functions are the old ones: a real function is continuous for the new topology if and only
if it is continuous in the usual sense. -/
theorem old_functions (f : Line → ℝ) : Continuous f ↔ Continuous fun x : ℝ => f (pt x) := by
  constructor
  · intro hf
    refine continuous_iff_continuousAt.mpr fun p => Metric.tendsto_nhds.mpr fun r hr => ?_
    by_cases hp : p = 0
    · subst hp
      obtain ⟨ε, hε, h⟩ := near_zero hf hr
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with y hy
      rw [Real.dist_eq]
      exact h y (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hy)
    · obtain ⟨a, b, ha, hb, h⟩ := around_other (Metric.isOpen_ball.preimage hf) hp
        (Metric.mem_ball_self hr : f (pt p) ∈ Metric.ball (f (pt p)) r)
      filter_upwards [Ioo_mem_nhds ha hb] with y hy
      exact h y hy
  · intro hf
    exact hf.comp val_continuous

/-- No cube contains the space: the sequence would converge in each coordinate, hence in the cube,
hence in the space. -/
theorem no_cube (I : Type u) (e : Line → I → unitInterval) : ¬IsEmbedding e := by
  intro he
  refine seq_not (he.isInducing.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr fun i => ?_))
  exact tendsto_subtype_rng.mpr (function_limit
    (continuous_subtypeVal.comp ((continuous_apply i).comp he.continuous)))

/-- What fails: a continuous function that is `0` on `K` is `0` at `0` too. -/
theorem zero_at_zero {f : Line → ℝ} (hf : Continuous f) (h : ∀ k ∈ K, f (pt k) = 0) :
    f (pt 0) = 0 := by
  refine tendsto_nhds_unique (function_limit hf) ?_
  rw [show (fun n => f (seq n)) = fun _ => 0 from funext fun n => h _ ⟨n, rfl⟩]
  exact tendsto_const_nhds

/-- The space is a Hausdorff space. -/
theorem hausdorff : T2Space Line :=
  T2Space.of_injective_continuous (f := val) (fun _ _ h => h) val_continuous

/-- The space is not completely regular: `K` and the point `0` cannot be told apart. -/
theorem not_regular : ¬CR Line := by
  intro h
  obtain ⟨f, f1, f0⟩ := h.func _ K_closed (pt 0) zero_not_mem
  have := zero_at_zero (continuous_subtypeVal.comp f.continuous) fun k hk => by
    change (f (pt k) : ℝ) = 0
    rw [f0 (pt k) hk]; rfl
  change (f (pt 0) : ℝ) = 0 at this
  rw [f1] at this
  exact one_ne_zero this

/-- Certifies `top.functions.false-points-enough.witness`. In the space `Line` functions to `[0,1]`
tell any two points apart, and it embeds in no cube. The sequence `1/n` does not converge to `0`,
although `f(1/n) → f(0)` for every continuous real function `f`. A real function is continuous for
the new topology if and only if it is continuous in the usual sense. The set `K` is closed, but a
continuous function that is `0` on `K` is `0` at `0`; the space is a Hausdorff space that is not
completely regular. So the claim is false. -/
theorem false_points_enough :
    ((∀ x y : Line, x ≠ y → ∃ f : C(Line, unitInterval), f x ≠ f y) ∧
      ∀ (I : Type u) (e : Line → I → unitInterval), ¬IsEmbedding e) ∧
    (¬Tendsto seq atTop (𝓝 (pt 0)) ∧
      ∀ f : Line → ℝ, Continuous f → Tendsto (fun n => f (seq n)) atTop (𝓝 (f (pt 0)))) ∧
    (∀ f : Line → ℝ, Continuous f ↔ Continuous fun x : ℝ => f (pt x)) ∧
    (IsClosed (val ⁻¹' K) ∧
      ∀ f : Line → ℝ, Continuous f → (∀ k ∈ K, f (pt k) = 0) → f (pt 0) = 0) ∧
    (T2Space Line ∧ ¬CR Line) ∧
    ¬∀ (X : Type) [TopologicalSpace X],
      (∀ x y : X, x ≠ y → ∃ f : C(X, unitInterval), f x ≠ f y) →
        ∃ (I : Type u) (e : X → I → unitInterval), IsEmbedding e :=
  ⟨⟨tells_apart, no_cube⟩, ⟨seq_not, fun _ => function_limit⟩, old_functions,
    ⟨K_closed, fun _ => zero_at_zero⟩, ⟨hausdorff, not_regular⟩, fun claim => by
      obtain ⟨I, e, he⟩ := claim Line tells_apart
      exact no_cube I e he⟩

end Arche.Lessons.Next.N4Functions.FalsePoints
