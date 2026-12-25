import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.OneAndAll

/-!
Certificates for the drills of `library/drills/dev.lin.spaces.solutions.one-and-all.yaml`.

A list `a 0, a 1, a 2, …` is a function on `ℕ`. Where a drill says "numbers", the theorem speaks of
every field of characteristic zero, so of the rational, the real and the complex numbers, or of the
real numbers where their order is used.
-/

/-! ### One, and then all -/

/-- Drill `dev.lin.spaces.solutions.one-and-all/stand-still`. The constant list `c, c, c, …` obeys
`a (n + 1) = 3 * a n - 10` exactly for `c = 5`. For every list with this rule the distance from `5` is
multiplied by `3` in each step, and so is `3 ^ n` times the first one after `n` steps. The list that
begins with `6` has `a 4 = 86`; it is `6, 8, 14, 32, 86`, and there is such a list. -/
theorem stand_still (K : Type*) [Field K] [CharZero K] :
    (∀ c : K, (∀ n : ℕ, (fun _ => c : ℕ → K) (n + 1) = 3 * (fun _ => c : ℕ → K) n - 10) ↔ c = 5) ∧
    (∀ a : ℕ → K, (∀ n, a (n + 1) = 3 * a n - 10) →
      (∀ n, a (n + 1) - 5 = 3 * (a n - 5)) ∧ (∀ n, a n = 5 + 3 ^ n * (a 0 - 5))) ∧
    (∀ a : ℕ → K, (∀ n, a (n + 1) = 3 * a n - 10) → a 0 = 6 →
      a 1 = 8 ∧ a 2 = 14 ∧ a 3 = 32 ∧ a 4 = 86) ∧
    (∃ a : ℕ → K, (∀ n, a (n + 1) = 3 * a n - 10) ∧ a 0 = 6) := by
  refine ⟨fun c => ⟨fun h => ?_, ?_⟩, fun a h => ⟨fun n => ?_, fun n => ?_⟩, fun a h h0 => ?_,
    fun n => 5 + 3 ^ n, fun n => ?_, ?_⟩
  · have h0 : c = 3 * c - 10 := h 0
    have h2 : (2 : K) * (c - 5) = 0 := by linear_combination -h0
    rcases mul_eq_zero.1 h2 with h2 | h2
    · exact absurd h2 two_ne_zero
    · exact sub_eq_zero.1 h2
  · rintro rfl n
    norm_num
  · rw [h n]
    ring
  · induction n with
    | zero => ring
    | succ n ih =>
      rw [h n, ih]
      ring
  · have h1 : a 1 = 8 := by rw [h 0, h0]; norm_num
    have h2 : a 2 = 14 := by rw [h 1, h1]; norm_num
    have h3 : a 3 = 32 := by rw [h 2, h2]; norm_num
    have h4 : a 4 = 86 := by rw [h 3, h3]; norm_num
    exact ⟨h1, h2, h3, h4⟩
  · ring
  · norm_num

/-- The space `ℝ³`, with its usual distance. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- `S` is the set of all solutions of `T v = b`, for some linear map `T : ℝ³ → ℝ³` and some `b`. -/
def IsSolutionSet (S : Set Space) : Prop :=
  ∃ (T : Space →ₗ[ℝ] Space) (b : Space), S = {v | T v = b}

/-- A plane in `ℝ³`: a shifted copy of a subspace of dimension two. -/
def IsPlane (S : Set Space) : Prop :=
  ∃ (W : Submodule ℝ Space) (p : Space), Module.finrank ℝ W = 2 ∧ S = (fun w => p + w) '' (W : Set Space)

/-- Every shifted copy of a subspace is the set of solutions of some equation. -/
theorem shifted_isSolutionSet (W : Submodule ℝ Space) (p : Space) :
    IsSolutionSet ((fun w => p + w) '' (W : Set Space)) := by
  obtain ⟨T, hT⟩ : ∃ T : Space →ₗ[ℝ] Space, LinearMap.ker T = W := by
    obtain ⟨W', h⟩ := W.exists_isCompl
    refine ⟨W'.subtype ∘ₗ Submodule.projectionOnto W' W h.symm, ?_⟩
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (Submodule.ker_subtype _),
      Submodule.ker_projectionOnto]
  refine ⟨T, T p, ?_⟩
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    have : T w = 0 := by rwa [← LinearMap.mem_ker, hT]
    simp [this]
  · intro hv
    refine ⟨v - p, ?_, by simp⟩
    rw [← hT]
    change T (v - p) = 0
    rw [map_sub, show T v = T p from hv, sub_self]

/-- With two solutions `v` and `v'` all `v + r (v' - v)` are solutions. -/
theorem line_of_solutions {T : Space →ₗ[ℝ] Space} {b v v' : Space} (h : T v = b) (h' : T v' = b)
    (r : ℝ) : T (v + r • (v' - v)) = b := by
  simp [h, h']

/-- No sphere contains the whole line through two different points. -/
theorem line_leaves_sphere (c : Space) (R : ℝ) {p q : Space} (hpq : p ≠ q) :
    ¬ ∀ r : ℝ, p + r • (q - p) ∈ Metric.sphere c R := by
  intro h
  have hd : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq.symm)
  have h0 : ‖p - c‖ = R := by simpa [dist_eq_norm] using h 0
  have h1 := h ((2 * R + 1) / ‖q - p‖)
  rw [mem_sphere_iff_norm] at h1
  have hR : 0 ≤ R := h0 ▸ norm_nonneg _
  have e : ‖((2 * R + 1) / ‖q - p‖) • (q - p)‖ = 2 * R + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd.ne']
  have t := norm_sub_le (p + ((2 * R + 1) / ‖q - p‖) • (q - p) - c) (p - c)
  rw [show p + ((2 * R + 1) / ‖q - p‖) • (q - p) - c - (p - c) =
    ((2 * R + 1) / ‖q - p‖) • (q - p) by abel, e, h1, h0] at t
  linarith

/-- Drill `dev.lin.spaces.solutions.one-and-all/possible-shapes`. For linear maps `T : ℝ³ → ℝ³` the
empty set, every plane (so also every one that does not pass through `0`, and there are such planes) and
every single point are the set of all solutions of some equation `T v = b`. No set with exactly two
points is one, and no sphere of radius `1`, wherever its centre lies. The reasons of the explanation: the
set of solutions is empty or a shifted copy of the kernel; with two solutions `v` and `v'` every
`v + r (v' - v)` is one; and a sphere does not contain the whole line through two of its points. -/
theorem possible_shapes :
    IsSolutionSet ∅ ∧
    ((∀ S, IsPlane S → IsSolutionSet S) ∧ ∃ S, IsPlane S ∧ (0 : Space) ∉ S) ∧
    (∀ S : Set Space, S.ncard = 2 → ¬ IsSolutionSet S) ∧
    (∀ p : Space, IsSolutionSet {p}) ∧
    (∀ c : Space, ¬ IsSolutionSet (Metric.sphere c 1)) ∧
    (∀ (T : Space →ₗ[ℝ] Space) (b : Space), {v | T v = b} = ∅ ∨
      ∃ v₀, {v | T v = b} = (fun k => v₀ + k) '' (LinearMap.ker T : Set Space)) ∧
    (∀ (T : Space →ₗ[ℝ] Space) (b v v' : Space), T v = b → T v' = b →
      ∀ r : ℝ, T (v + r • (v' - v)) = b) ∧
    (∀ (c : Space) (R : ℝ) (p q : Space), p ∈ Metric.sphere c R → q ∈ Metric.sphere c R → p ≠ q →
      ¬ ∀ r : ℝ, p + r • (q - p) ∈ Metric.sphere c R) := by
  have e0 : ‖(EuclideanSpace.single 0 1 : Space)‖ = 1 := by simp
  have e0' : (EuclideanSpace.single 0 1 : Space) ≠ 0 := by
    intro h
    rw [h, norm_zero] at e0
    exact zero_ne_one e0
  refine ⟨⟨0, EuclideanSpace.single 0 1, ?_⟩, ⟨?_, ?_⟩, ?_, fun p => ?_, ?_, ?_,
    fun T b v v' h h' r => line_of_solutions h h' r,
    fun c R p q _ _ hpq => line_leaves_sphere c R hpq⟩
  · ext v
    simpa using fun h => e0' h.symm
  · rintro _ ⟨W, p, -, rfl⟩
    exact shifted_isSolutionSet W p
  · have hf : Module.finrank ℝ ((ℝ ∙ (EuclideanSpace.single 0 1 : Space))ᗮ : Submodule ℝ Space) = 2 := by
      have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (EuclideanSpace.single 0 1 : Space))
      rw [finrank_span_singleton e0', finrank_euclideanSpace_fin] at h
      exact Nat.add_left_cancel (n := 1) (h : 1 + _ = 1 + 2)
    refine ⟨_, ⟨_, EuclideanSpace.single 0 1, hf, rfl⟩, ?_⟩
    rintro ⟨w, hw, h⟩
    have h1 := (Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw)
    have h2 : w = -EuclideanSpace.single 0 1 := (neg_eq_of_add_eq_zero_right h).symm
    rw [h2, inner_neg_right, real_inner_self_eq_norm_sq, e0] at h1
    norm_num at h1
  · rintro S hS ⟨T, b, rfl⟩
    obtain ⟨x, y, hxy, h⟩ := Set.ncard_eq_two.1 hS
    have hx : T x = b := h.superset (by simp)
    have hy : T y = b := h.superset (by simp)
    have h2 : x + (2 : ℝ) • (y - x) ∈ ({x, y} : Set Space) := h.subset (line_of_solutions hx hy 2)
    have hd : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
    rcases h2 with h2 | h2
    · rw [add_eq_left, smul_eq_zero] at h2
      exact h2.elim two_ne_zero hd
    · apply hd
      have h3 : x + (2 : ℝ) • (y - x) = y := h2
      calc y - x = x + (2 : ℝ) • (y - x) - y := by rw [two_smul]; abel
        _ = 0 := by rw [h3, sub_self]
  · simpa using shifted_isSolutionSet ⊥ p
  · rintro c ⟨T, b, h⟩
    have h1 : c + EuclideanSpace.single 0 1 ∈ Metric.sphere c 1 := by simp
    have h2 : c - EuclideanSpace.single 0 1 ∈ Metric.sphere c 1 := by simp [mem_sphere_iff_norm]
    refine line_leaves_sphere c 1 (p := c + EuclideanSpace.single 0 1)
      (q := c - EuclideanSpace.single 0 1) (fun e => e0' ?_) fun r => ?_
    · rw [sub_eq_add_neg] at e
      have e' : (2 : ℝ) • (EuclideanSpace.single 0 1 : Space) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [add_left_cancel e]
        exact neg_add_cancel _
      exact (smul_eq_zero.1 e').resolve_left two_ne_zero
    · exact h.superset (line_of_solutions (h.subset h1) (h.subset h2) r)
  · intro T b
    rcases Set.eq_empty_or_nonempty {v | T v = b} with h | ⟨v₀, h₀⟩
    · exact Or.inl h
    · refine Or.inr ⟨v₀, ?_⟩
      have h₀' : T v₀ = b := h₀
      ext v
      constructor
      · intro hv
        refine ⟨v - v₀, ?_, by simp⟩
        change T (v - v₀) = 0
        rw [map_sub, show T v = b from hv, h₀', sub_self]
      · rintro ⟨k, hk, rfl⟩
        change T (v₀ + k) = b
        rw [map_add, h₀', show T k = 0 from hk, add_zero]

/-! ### In other places -/

/-- Drill `dev.lin.spaces.solutions.one-and-all/fifteen-remainders`. Among the remainders by `15` exactly
`3` satisfy `6x = 0`, exactly `3` satisfy `6x = 9` and none satisfies `6x = 10`. The solutions are
`0, 5, 10` and `4, 9, 14`. The same is said once more with the numbers `0, …, 14` and the remainder of
`6x`. For every right side there are three solutions or none, and the remainder of `6x` is always
divisible by `3`, while `10` is not. -/
theorem fifteen_remainders :
    (Finset.univ.filter fun x : ZMod 15 => 6 * x = 0).card = 3 ∧
    (Finset.univ.filter fun x : ZMod 15 => 6 * x = 9).card = 3 ∧
    (Finset.univ.filter fun x : ZMod 15 => 6 * x = 10).card = 0 ∧
    ((Finset.range 15).filter fun x => 6 * x % 15 = 0) = {0, 5, 10} ∧
    ((Finset.range 15).filter fun x => 6 * x % 15 = 9) = {4, 9, 14} ∧
    ((Finset.range 15).filter fun x => 6 * x % 15 = 10) = ∅ ∧
    (∀ b : ZMod 15, (∃ x, 6 * x = b) → (Finset.univ.filter fun x : ZMod 15 => 6 * x = b).card = 3) ∧
    (∀ x : ℕ, 3 ∣ 6 * x % 15) ∧ ¬ 3 ∣ 10 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun x => by omega, by decide⟩

/-- The real numbers except `0` and `1`. -/
def Domain : Set ℝ := {x | x ≠ 0 ∧ x ≠ 1}

/-- The function `f`, defined on the real numbers except `0` and `1`, has the derivative `d` at the point
`x`. It is said with the function on all real numbers that is `0` at the two missing places;
`hasDeriv_iff` shows that any other values there give the same. -/
def HasDeriv (f : Domain → ℝ) (d : ℝ) (x : Domain) : Prop :=
  HasDerivAt (Function.extend Subtype.val f 0) d x

theorem domain_open : IsOpen Domain :=
  isOpen_ne.inter isOpen_ne

theorem hasDeriv_iff (f : Domain → ℝ) (F : ℝ → ℝ) (h : ∀ x : Domain, F x = f x) (d : ℝ) (x : Domain) :
    HasDeriv f d x ↔ HasDerivAt F d x := by
  apply Filter.EventuallyEq.hasDerivAt_iff
  filter_upwards [domain_open.mem_nhds x.2] with y hy
  exact (Subtype.val_injective.extend_apply f 0 ⟨y, hy⟩).trans (h ⟨y, hy⟩).symm

/-- The function on the real numbers except `0` and `1` that is `c 0` below `0`, `c 1` between `0` and `1`
and `c 2` above `1`. -/
noncomputable def pieces (c : Fin 3 → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then c 0 else if x < 1 then c 1 else c 2

theorem pieces_deriv (c : Fin 3 → ℝ) (x : Domain) : HasDerivAt (pieces c) 0 x := by
  obtain ⟨x, h0, h1⟩ := x
  change HasDerivAt (pieces c) 0 x
  rcases lt_or_gt_of_ne h0 with h0 | h0
  · refine (hasDerivAt_const x (c 0)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds h0] with y hy
    simp [pieces, show y < 0 from hy]
  · rcases lt_or_gt_of_ne h1 with h1 | h1
    · refine (hasDerivAt_const x (c 1)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨h0, h1⟩] with y hy
      simp [pieces, not_lt.2 hy.1.le, hy.2]
    · refine (hasDerivAt_const x (c 2)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Set.Ioi 1 from h1)] with y hy
      have hy' : 1 < y := hy
      simp [pieces, not_lt.2 hy'.le, not_lt.2 (zero_lt_one.trans hy').le]

/-- The functions on the real numbers except `0` and `1` that have there the derivative `0`: the kernel of
taking the derivative. -/
def Flat : Submodule ℝ (Domain → ℝ) where
  carrier := {f | ∀ x, HasDeriv f 0 x}
  zero_mem' x := (hasDeriv_iff 0 (fun _ => 0) (fun _ => rfl) 0 x).2 (hasDerivAt_const _ _)
  add_mem' {f g} hf hg x := by
    refine (hasDeriv_iff (f + g) (Function.extend Subtype.val f 0 + Function.extend Subtype.val g 0)
      (fun y => ?_) 0 x).2 ?_
    · simp
    · simpa using (hf x).add (hg x)
  smul_mem' r f hf x := by
    refine (hasDeriv_iff (r • f) (r • Function.extend Subtype.val f 0) (fun y => ?_) 0 x).2 ?_
    · simp
    · simpa using (hf x).const_smul r

/-- A function with the derivative `0` is constant on each open piece without gaps on which it is
defined. -/
theorem flat_const {f : Domain → ℝ} (hf : f ∈ Flat) {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    (hsub : s ⊆ Domain) (x y : Domain) (hx : (x : ℝ) ∈ s) (hy : (y : ℝ) ∈ s) : f x = f y := by
  have h := hs.is_const_of_deriv_eq_zero hc (f := Function.extend Subtype.val f 0)
    (fun z hz => (hf ⟨z, hsub hz⟩).differentiableAt.differentiableWithinAt)
    (fun z hz => (hf ⟨z, hsub hz⟩).deriv) hx hy
  simpa [Subtype.val_injective.extend_apply] using h

/-- The three constants give all functions with the derivative `0`, each one once. -/
noncomputable def piecesEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] Flat :=
  LinearEquiv.ofBijective
    { toFun := fun c => ⟨fun x => pieces c x, fun x =>
        (hasDeriv_iff _ (pieces c) (fun _ => rfl) 0 x).2 (pieces_deriv c x)⟩
      map_add' := fun c d => by
        ext x
        change pieces (c + d) x = pieces c x + pieces d x
        unfold pieces
        split_ifs <;> rfl
      map_smul' := fun r c => by
        ext x
        change pieces (r • c) x = r * pieces c x
        unfold pieces
        split_ifs <;> rfl } <| by
    constructor
    · intro c d h
      have h' : ∀ x : Domain, pieces c x = pieces d x := fun x =>
        congrFun (congrArg Subtype.val h) x
      have h0 := h' ⟨-1, by norm_num, by norm_num⟩
      have h1 := h' ⟨1 / 2, by norm_num, by norm_num⟩
      have h2 := h' ⟨2, by norm_num, by norm_num⟩
      norm_num [pieces] at h0 h1 h2
      ext i
      fin_cases i <;> assumption
    · rintro ⟨f, hf⟩
      refine ⟨![f ⟨-1, by norm_num, by norm_num⟩, f ⟨1 / 2, by norm_num, by norm_num⟩,
        f ⟨2, by norm_num, by norm_num⟩], ?_⟩
      ext x
      change pieces _ x = f x
      obtain ⟨x, h0, h1⟩ := x
      rcases lt_or_gt_of_ne h0 with h0' | h0'
      · simp only [pieces, h0', ite_true]
        exact flat_const hf isOpen_Iio isPreconnected_Iio
          (fun z hz => ⟨ne_of_lt hz, ne_of_lt (lt_trans hz one_pos)⟩) _ _
          (show (-1 : ℝ) < 0 by norm_num) h0'
      · rcases lt_or_gt_of_ne h1 with h1' | h1'
        · simp only [pieces, not_lt.2 h0'.le, h1', ite_true, ite_false]
          exact flat_const hf isOpen_Ioo isPreconnected_Ioo
            (fun z hz => ⟨ne_of_gt hz.1, ne_of_lt hz.2⟩) _ _
            (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by constructor <;> norm_num) ⟨h0', h1'⟩
        · simp only [pieces, not_lt.2 h0'.le, not_lt.2 h1'.le, ite_false]
          exact flat_const hf (s := Set.Ioi 1) isOpen_Ioi isPreconnected_Ioi
            (fun z hz => ⟨ne_of_gt (lt_trans one_pos hz), ne_of_gt hz⟩) _ _
            (show (1 : ℝ) < 2 by norm_num) h1'

/-- Drill `dev.lin.spaces.solutions.one-and-all/three-pieces`. The functions `f` that are defined for all
real numbers except `0` and `1` and have there the derivative `2x` are exactly the functions `x² + c 0`
below `0`, `x² + c 1` between `0` and `1`, `x² + c 2` above `1`, and each choice of the three constants
gives another function. They are `x²` plus the functions with the derivative `0`; these form a space of
dimension `3`, so it is described by `n` independent constants for `n = 3` only. A function with the
derivative `0` is constant on each of the three pieces, and the three pieces make up the whole set. -/
theorem three_pieces :
    (∀ f : Domain → ℝ, (∀ x : Domain, HasDeriv f (2 * x) x) ↔
      ∃! c : Fin 3 → ℝ, ∀ x : Domain, f x = (x : ℝ) ^ 2 +
        if (x : ℝ) < 0 then c 0 else if (x : ℝ) < 1 then c 1 else c 2) ∧
    (∀ f : Domain → ℝ, (∀ x : Domain, HasDeriv f (2 * x) x) ↔ ∃ k ∈ Flat, f = (fun x : Domain => (x : ℝ) ^ 2) + k) ∧
    (∀ n : ℕ, Nonempty ((Fin n → ℝ) ≃ₗ[ℝ] Flat) ↔ n = 3) ∧
    Domain = Set.Iio 0 ∪ Set.Ioo 0 1 ∪ Set.Ioi 1 ∧
    (∀ f ∈ Flat, ∀ s ∈ ({Set.Iio 0, Set.Ioo 0 1, Set.Ioi 1} : Set (Set ℝ)),
      ∀ x y : Domain, (x : ℝ) ∈ s → (y : ℝ) ∈ s → f x = f y) := by
  have dom : Domain = Set.Iio 0 ∪ Set.Ioo 0 1 ∪ Set.Ioi 1 := by
    ext x
    simp only [Domain, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨h0, h1⟩
      rcases lt_or_gt_of_ne h0 with h0 | h0
      · exact Or.inl (Or.inl h0)
      · rcases lt_or_gt_of_ne h1 with h1 | h1
        · exact Or.inl (Or.inr ⟨h0, h1⟩)
        · exact Or.inr h1
    · rintro ((h | h) | h)
      · exact ⟨h.ne, (h.trans one_pos).ne⟩
      · exact ⟨h.1.ne', h.2.ne⟩
      · exact ⟨(one_pos.trans h).ne', h.ne'⟩
  have shift : ∀ f : Domain → ℝ,
      (∀ x : Domain, HasDeriv f (2 * x) x) ↔ ∃ k ∈ Flat, f = (fun x : Domain => (x : ℝ) ^ 2) + k := by
    intro f
    have sq : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := fun x => by
      simpa using hasDerivAt_pow 2 x
    constructor
    · intro h
      refine ⟨f - fun x : Domain => (x : ℝ) ^ 2, fun x => ?_, by simp⟩
      refine (hasDeriv_iff _ (Function.extend Subtype.val f 0 - fun y : ℝ => y ^ 2)
        (fun y => ?_) 0 x).2 ?_
      · simp
      · simpa using (h x).sub (sq x)
    · rintro ⟨k, hk, rfl⟩ x
      refine (hasDeriv_iff _ ((fun y : ℝ => y ^ 2) + Function.extend Subtype.val k 0)
        (fun y => ?_) _ x).2 ?_
      · simp
      · simpa using (sq x).add (hk x)
  refine ⟨fun f => ?_, shift, fun n => ⟨?_, ?_⟩, dom, ?_⟩
  · rw [shift f]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨c, hc⟩ := piecesEquiv.surjective ⟨k, hk⟩
      have hc' : ∀ x : Domain, pieces c x = k x := fun x => congrFun (congrArg Subtype.val hc) x
      refine ⟨c, fun x => ?_, fun d hd => ?_⟩
      · change (x : ℝ) ^ 2 + k x = (x : ℝ) ^ 2 + pieces c x
        rw [hc']
      · apply piecesEquiv.injective
        rw [hc]
        ext x
        exact (add_left_cancel (hd x)).symm
    · rintro ⟨c, hc, -⟩
      exact ⟨_, (piecesEquiv c).2, funext hc⟩
  · rintro ⟨e⟩
    simpa using (e.trans piecesEquiv.symm).finrank_eq
  · rintro rfl
    exact ⟨piecesEquiv⟩
  · intro f hf s hs x y hx hy
    have hsub : s ⊆ Domain := by
      rw [dom]
      rcases hs with rfl | rfl | rfl
      · exact fun z hz => Or.inl (Or.inl hz)
      · exact fun z hz => Or.inl (Or.inr hz)
      · exact fun z hz => Or.inr hz
    rcases hs with rfl | rfl | rfl
    · exact flat_const hf isOpen_Iio isPreconnected_Iio hsub x y hx hy
    · exact flat_const hf isOpen_Ioo isPreconnected_Ioo hsub x y hx hy
    · exact flat_const hf isOpen_Ioi isPreconnected_Ioi hsub x y hx hy

/-! ### What may be combined? -/

/-- Drill `dev.lin.spaces.solutions.one-and-all/combine-solutions`. Let `T` be a linear map between any
vector spaces over the rational numbers, `b ≠ 0`, and `T v = b = T w`. Then `(v + w) / 2` and `2v - w`
solve the same equation, and `v + w`, `v - w` and `3v` never do: their right sides are `2b`, `0` and
`3b`. In general `r v + s w` has the right side `(r + s) b`, and solves the equation exactly when
`r + s = 1`. The hypotheses can be met, also with `v ≠ w`. -/
theorem combine_solutions :
    (∀ (V Y : Type*) [AddCommGroup V] [Module ℚ V] [AddCommGroup Y] [Module ℚ Y] (T : V →ₗ[ℚ] Y)
      (b : Y) (v w : V), b ≠ 0 → T v = b → T w = b →
      T (v + w) ≠ b ∧ T ((1 / 2 : ℚ) • (v + w)) = b ∧ T ((2 : ℚ) • v - w) = b ∧ T (v - w) ≠ b ∧
        T ((3 : ℚ) • v) ≠ b ∧
      T (v + w) = (2 : ℚ) • b ∧ T (v - w) = 0 ∧ T ((3 : ℚ) • v) = (3 : ℚ) • b ∧
      (∀ r s : ℚ, T (r • v + s • w) = (r + s) • b) ∧
      (∀ r s : ℚ, T (r • v + s • w) = b ↔ r + s = 1)) ∧
    (∃ (T : ℚ × ℚ →ₗ[ℚ] ℚ) (b : ℚ) (v w : ℚ × ℚ), b ≠ 0 ∧ v ≠ w ∧ T v = b ∧ T w = b) := by
  refine ⟨?_, LinearMap.fst ℚ ℚ ℚ, 1, (1, 0), (1, 1), one_ne_zero, by simp, rfl, rfl⟩
  intro V Y _ _ _ _ T b v w hb hv hw
  have gen : ∀ r s : ℚ, T (r • v + s • w) = (r + s) • b := fun r s => by
    rw [map_add, map_smul, map_smul, hv, hw, add_smul]
  have iff : ∀ r s : ℚ, T (r • v + s • w) = b ↔ r + s = 1 := fun r s => by
    rw [gen]
    constructor
    · intro h
      have : (r + s - 1) • b = 0 := by rw [sub_smul, h, one_smul, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hb)
    · intro h
      rw [h, one_smul]
  have e1 : v + w = (1 : ℚ) • v + (1 : ℚ) • w := by simp
  have e2 : (1 / 2 : ℚ) • (v + w) = (1 / 2 : ℚ) • v + (1 / 2 : ℚ) • w := smul_add _ _ _
  have e3 : (2 : ℚ) • v - w = (2 : ℚ) • v + (-1 : ℚ) • w := by simp [sub_eq_add_neg]
  have e4 : v - w = (1 : ℚ) • v + (-1 : ℚ) • w := by simp [sub_eq_add_neg]
  have e5 : (3 : ℚ) • v = (3 : ℚ) • v + (0 : ℚ) • w := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, gen, iff⟩
  · rw [e1, Ne, iff]; norm_num
  · rw [e2, iff]; norm_num
  · rw [e3, iff]; norm_num
  · rw [e4, Ne, iff]; norm_num
  · rw [e5, Ne, iff]; norm_num
  · rw [e1, gen]; norm_num
  · rw [e4, gen]; norm_num
  · rw [map_smul, hv]

/-- Drill `dev.lin.spaces.solutions.one-and-all/growing-catch`. The list `p n + q` obeys
`a (n + 1) = 2 * a n + n` exactly for `p = -1` and `q = -1`. The lists with this rule are exactly the
lists `-n - 1 + c * 2 ^ n`. The one that begins with `0` has `c = 1` and `a 5 = 26`; it is
`0, 0, 1, 4, 11, 26`, and there is such a list. -/
theorem growing_catch (K : Type*) [Field K] [CharZero K] :
    (∀ p q : K, (∀ n : ℕ, p * ((n + 1 : ℕ) : K) + q = 2 * (p * n + q) + n) ↔ p = -1 ∧ q = -1) ∧
    (∀ a : ℕ → K, (∀ n : ℕ, a (n + 1) = 2 * a n + n) ↔ ∃ c : K, ∀ n : ℕ, a n = -n - 1 + c * 2 ^ n) ∧
    (∀ a : ℕ → K, (∀ n : ℕ, a (n + 1) = 2 * a n + n) → a 0 = 0 →
      (∀ n : ℕ, a n = -n - 1 + 1 * 2 ^ n) ∧
      a 1 = 0 ∧ a 2 = 1 ∧ a 3 = 4 ∧ a 4 = 11 ∧ a 5 = 26) ∧
    (∃ a : ℕ → K, (∀ n : ℕ, a (n + 1) = 2 * a n + n) ∧ a 0 = 0) := by
  have all : ∀ a : ℕ → K, (∀ n : ℕ, a (n + 1) = 2 * a n + n) →
      ∀ n : ℕ, a n = -n - 1 + (a 0 + 1) * 2 ^ n := by
    intro a h n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [h n, ih]
      push_cast
      ring
  have back : ∀ c : K, ∀ n : ℕ,
      (-((n + 1 : ℕ) : K) - 1 + c * 2 ^ (n + 1)) = 2 * (-(n : K) - 1 + c * 2 ^ n) + n := by
    intro c n
    push_cast
    ring
  refine ⟨fun p q => ⟨fun h => ?_, ?_⟩, fun a => ⟨fun h => ⟨_, all a h⟩, ?_⟩, fun a h h0 => ?_,
    fun n => -n - 1 + 1 * 2 ^ n, back 1, by simp⟩
  · have h0 := h 0
    have h1 := h 1
    push_cast at h0 h1
    have hp : p = -1 := by linear_combination h0 - h1
    exact ⟨hp, by linear_combination hp - h0⟩
  · rintro ⟨rfl, rfl⟩ n
    push_cast
    ring
  · rintro ⟨c, hc⟩ n
    rw [hc, hc, back]
  · have h' : ∀ n : ℕ, a n = -n - 1 + 1 * 2 ^ n := fun n => by rw [all a h n, h0, zero_add]
    refine ⟨h', ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h'] <;> norm_num

/-! ### Is anything lost? -/

/-- Leave out the first term of a list. -/
def leaveOut {K : Type*} (a : ℕ → K) : ℕ → K := fun n => a (n + 1)

/-- Put a `0` in front of a list. -/
def putZero {K : Type*} [Zero K] (a : ℕ → K) : ℕ → K
  | 0 => 0
  | n + 1 => a n

/-- At each place `n` write `a (n + 1) - 2 * a n`. -/
def lessTwice (a : ℕ → ℚ) : ℕ → ℚ := fun n => a (n + 1) - 2 * a n

/-- At each place `n` write `(n + 1) * a n`. -/
def timesPlace (a : ℕ → ℚ) : ℕ → ℚ := fun n => (n + 1) * a n

/-- At each place `n` write `a 0 + a 1 + … + a n`. -/
def sums (a : ℕ → ℚ) : ℕ → ℚ := fun n => ∑ i ∈ Finset.range (n + 1), a i

/-- A linear map sends different vectors to different vectors if only `0` is sent to `0`. -/
theorem injective_of_zero {f : (ℕ → ℚ) → ℕ → ℚ} (hf : IsLinearMap ℚ f) (h : ∀ a, f a = 0 → a = 0) :
    Function.Injective f := fun a b e =>
  sub_eq_zero.1 (h _ (by rw [hf.map_sub, e, sub_self]))

/-- The list `1, 0, 0, …`. -/
def first {K : Type*} [Zero K] [One K] : ℕ → K
  | 0 => 1
  | _ + 1 => 0

/-- Drill `dev.lin.spaces.solutions.one-and-all/maps-of-lists`. For lists of rational numbers the maps
"put a `0` in front", "write `(n + 1) a n`" and "write `a 0 + … + a n`" send different lists to different
lists, and "leave out the first term" and "write `a (n + 1) - 2 a n`" do not. All five are linear; the
first sends `1, 0, 0, …` to the zero list, the third sends `1, 2, 4, …` there, and for the other three
only the zero list goes to the zero list. -/
theorem maps_of_lists :
    ¬ Function.Injective (leaveOut (K := ℚ)) ∧ Function.Injective (putZero (K := ℚ)) ∧
    ¬ Function.Injective lessTwice ∧ Function.Injective timesPlace ∧ Function.Injective sums ∧
    (IsLinearMap ℚ (leaveOut (K := ℚ)) ∧ IsLinearMap ℚ (putZero (K := ℚ)) ∧ IsLinearMap ℚ lessTwice ∧
      IsLinearMap ℚ timesPlace ∧ IsLinearMap ℚ sums) ∧
    (leaveOut (first : ℕ → ℚ) = 0 ∧ (first : ℕ → ℚ) ≠ 0) ∧
    (lessTwice (fun n => 2 ^ n) = 0 ∧ (fun n => 2 ^ n : ℕ → ℚ) ≠ 0) ∧
    (∀ a : ℕ → ℚ, putZero a = 0 → a = 0) ∧ (∀ a, timesPlace a = 0 → a = 0) ∧
    (∀ a, sums a = 0 → a = 0) := by
  have l1 : IsLinearMap ℚ (leaveOut (K := ℚ)) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have l2 : IsLinearMap ℚ (putZero (K := ℚ)) := by
    constructor
    · intro a b
      ext n
      cases n <;> simp [putZero]
    · intro r a
      ext n
      cases n <;> simp [putZero]
  have l3 : IsLinearMap ℚ lessTwice := by
    constructor
    · intro a b
      ext n
      simp only [lessTwice, Pi.add_apply]
      ring
    · intro r a
      ext n
      simp only [lessTwice, Pi.smul_apply, smul_eq_mul]
      ring
  have l4 : IsLinearMap ℚ timesPlace := by
    constructor
    · intro a b
      ext n
      simp only [timesPlace, Pi.add_apply]
      ring
    · intro r a
      ext n
      simp only [timesPlace, Pi.smul_apply, smul_eq_mul]
      ring
  have l5 : IsLinearMap ℚ sums := by
    constructor
    · intro a b
      ext n
      simp [sums, Finset.sum_add_distrib]
    · intro r a
      ext n
      simp [sums, Finset.mul_sum]
  have z1 : leaveOut (first : ℕ → ℚ) = 0 := rfl
  have n1 : (first : ℕ → ℚ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have z3 : lessTwice (fun n => 2 ^ n) = 0 := by
    ext n
    simp only [lessTwice, Pi.zero_apply]
    ring
  have n3 : (fun n => 2 ^ n : ℕ → ℚ) ≠ 0 := fun h => by simpa using congrFun h 0
  have k2 : ∀ a : ℕ → ℚ, putZero a = 0 → a = 0 := fun a h => funext fun n => congrFun h (n + 1)
  have k4 : ∀ a, timesPlace a = 0 → a = 0 := fun a h => funext fun n =>
    (mul_eq_zero.1 (congrFun h n)).resolve_left (by positivity)
  have k5 : ∀ a, sums a = 0 → a = 0 := by
    intro a h
    ext n
    cases n with
    | zero => simpa [sums] using congrFun h 0
    | succ n =>
      have h1 : ∑ i ∈ Finset.range (n + 1), a i = 0 := congrFun h n
      have h2 : ∑ i ∈ Finset.range (n + 1 + 1), a i = 0 := congrFun h (n + 1)
      rw [Finset.sum_range_succ, h1, zero_add] at h2
      exact h2
  exact ⟨fun h => n1 (h (z1.trans l1.map_zero.symm)), injective_of_zero l2 k2,
    fun h => n3 (h (z3.trans l3.map_zero.symm)), injective_of_zero l4 k4, injective_of_zero l5 k5,
    ⟨l1, l2, l3, l4, l5⟩, ⟨z1, n1⟩, ⟨z3, n3⟩, k2, k4, k5⟩

/-! ### Calculating with maps -/

/-- Drill `dev.lin.spaces.solutions.one-and-all/look-back-twice`. The list `1, l, l², …` obeys
`a (n + 2) = a (n + 1) + 6 * a n` exactly when `l² = l + 6`, that is `(l - 3) (l + 2) = 0`, and so exactly
for `3` and the smaller number `-2`. All lists `p * 3 ^ n + q * (-2) ^ n` obey it, and no others. The list
that starts with `2, 1` has `p = q = 1` only, and `a 5 = 211`; it is `2, 1, 13, 19, 97, 211`, and there is
such a list. -/
theorem look_back_twice :
    (∀ l : ℝ, (∀ n : ℕ, l ^ (n + 2) = l ^ (n + 1) + 6 * l ^ n) ↔ l = 3 ∨ l = -2) ∧ (-2 : ℝ) < 3 ∧
    (∀ l : ℝ, ((∀ n : ℕ, l ^ (n + 2) = l ^ (n + 1) + 6 * l ^ n) ↔ l ^ 2 = l + 6) ∧
      (l ^ 2 = l + 6 ↔ (l - 3) * (l + 2) = 0)) ∧
    (∀ a : ℕ → ℝ, (∀ n, a (n + 2) = a (n + 1) + 6 * a n) ↔
      ∃ p q : ℝ, ∀ n, a n = p * 3 ^ n + q * (-2) ^ n) ∧
    (∀ p q : ℝ, (p * 3 ^ 0 + q * (-2) ^ 0 = 2 ∧ p * 3 ^ 1 + q * (-2) ^ 1 = 1) ↔ p = 1 ∧ q = 1) ∧
    (∀ a : ℕ → ℝ, (∀ n, a (n + 2) = a (n + 1) + 6 * a n) → a 0 = 2 → a 1 = 1 →
      a 2 = 13 ∧ a 3 = 19 ∧ a 4 = 97 ∧ a 5 = 211) ∧
    (∃ a : ℕ → ℝ, (∀ n, a (n + 2) = a (n + 1) + 6 * a n) ∧ a 0 = 2 ∧ a 1 = 1) := by
  have h1 : ∀ l : ℝ, (∀ n : ℕ, l ^ (n + 2) = l ^ (n + 1) + 6 * l ^ n) ↔ l ^ 2 = l + 6 := by
    intro l
    constructor
    · intro h
      simpa using h 0
    · intro h n
      linear_combination l ^ n * h
  have h2 : ∀ l : ℝ, l ^ 2 = l + 6 ↔ (l - 3) * (l + 2) = 0 := fun l =>
    ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  have obey : ∀ p q : ℝ, ∀ n : ℕ, p * 3 ^ (n + 2) + q * (-2) ^ (n + 2) =
      p * 3 ^ (n + 1) + q * (-2) ^ (n + 1) + 6 * (p * 3 ^ n + q * (-2) ^ n) := fun p q n => by ring
  refine ⟨fun l => ?_, by norm_num, fun l => ⟨h1 l, h2 l⟩, fun a => ⟨fun h => ?_, ?_⟩, fun p q => ?_,
    fun a h h0 h1 => ?_, fun n => 1 * 3 ^ n + 1 * (-2) ^ n, obey 1 1, by norm_num, by norm_num⟩
  · rw [h1, h2, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  · refine ⟨(2 * a 0 + a 1) / 5, (3 * a 0 - a 1) / 5, fun n => ?_⟩
    induction n using Nat.twoStepInduction with
    | zero => ring
    | one => ring
    | more n ih0 ih1 =>
      rw [h n, ih0, ih1]
      ring
  · rintro ⟨p, q, hpq⟩ n
    rw [hpq, hpq, hpq, obey]
  · constructor
    · rintro ⟨e0, e1⟩
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      norm_num
  · have a2 : a 2 = 13 := by rw [h 0, h0, h1]; norm_num
    have a3 : a 3 = 19 := by rw [h 1, a2, h1]; norm_num
    have a4 : a 4 = 97 := by rw [h 2, a3, a2]; norm_num
    have a5 : a 5 = 211 := by rw [h 3, a4, a3]; norm_num
    exact ⟨a2, a3, a4, a5⟩

/-- Drill `dev.lin.spaces.solutions.one-and-all/there-and-back`. For the lists over any field let `R` put a
`0` in front and let `L` leave out the first term. Both are linear, and `L ∘ R` is not `R ∘ L`: first `R`
and then `L` gives every list back, and first `L` and then `R` replaces the first term by `0`. Neither map
is bijective: `L` sends `1, 0, 0, …` and the zero list to the same list, and `R` does not reach
`1, 0, 0, …`. -/
theorem there_and_back (K : Type*) [Field K] :
    (leaveOut (K := K) ∘ putZero ≠ putZero ∘ leaveOut) ∧
    (IsLinearMap K (leaveOut (K := K)) ∧ IsLinearMap K (putZero (K := K))) ∧
    (leaveOut (K := K) ∘ putZero = id) ∧
    (∀ a : ℕ → K, (putZero ∘ leaveOut) a = Function.update a 0 0) ∧
    ¬ Function.Bijective (leaveOut (K := K)) ∧ ¬ Function.Bijective (putZero (K := K)) ∧
    (leaveOut (first : ℕ → K) = leaveOut 0 ∧ (first : ℕ → K) ≠ 0) ∧
    (first : ℕ → K) ∉ Set.range putZero := by
  have n1 : (first : ℕ → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have miss : (first : ℕ → K) ∉ Set.range putZero := by
    rintro ⟨a, h⟩
    exact zero_ne_one (congrFun h 0)
  have same : leaveOut (first : ℕ → K) = leaveOut 0 := rfl
  refine ⟨fun h => ?_, ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun a b => ?_, fun r a => ?_⟩⟩, rfl,
    fun a => ?_, fun h => n1 (h.1 same), fun h => miss (h.2 _), ⟨same, n1⟩, miss⟩
  · exact one_ne_zero (congrFun (congrFun h (first : ℕ → K)) 0)
  · ext n
    cases n <;> simp [putZero]
  · ext n
    cases n <;> simp [putZero]
  · ext n
    cases n <;> simp [putZero, leaveOut]

end Arche.Drills.Items.OneAndAll
