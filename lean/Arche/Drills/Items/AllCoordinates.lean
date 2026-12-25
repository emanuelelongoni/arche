import Arche.Developments.AllCoordinates.Claim2
import Arche.Developments.AllCoordinates.Claim4
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.top.built.product-map.all-coordinates`. The endless
lists are the functions `ℕ+ → ℝ`: the entries have the numbers `1, 2, 3, …`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.AllCoordinates

open Set Topology Filter
open Arche.Lessons.First.W4Topology.Products
open Arche.Lessons.First.W4Topology.ProductFailures (hyperbola isClosed_hyperbola shadow
  not_isClosed_shadow)
open Arche.Developments.AllCoordinates.Claim2 (far_out)
open Arche.Developments.AllCoordinates.Claim4 (Goes goes_iff goes_of_eq wandering wandering_goes)

/-! ### Open sets of lists -/

/-- The set given by finitely many conditions. A condition `(n, a, b)` says that the entry number
`n` lies in the open interval from `a` to `b`. -/
def given (F : Finset (ℕ+ × ℝ × ℝ)) : Set (ℕ+ → ℝ) := {x | ∀ c ∈ F, x c.1 ∈ Ioo c.2.1 c.2.2}

/-- The definition of the drill: around each of its lists the set contains a set that is given by
finitely many conditions. -/
def IsOpenForLists (V : Set (ℕ+ → ℝ)) : Prop := ∀ x ∈ V, ∃ F, x ∈ given F ∧ given F ⊆ V

/-- These are the open sets of the product topology. -/
theorem isOpenForLists_iff (V : Set (ℕ+ → ℝ)) : IsOpenForLists V ↔ IsOpen V := by
  classical
  constructor
  · refine fun h => isOpen_iff_forall_mem_open.2 fun x hx => ?_
    obtain ⟨F, hxF, hF⟩ := h x hx
    refine ⟨given F, hF, ?_, hxF⟩
    have : given F = ⋂ c ∈ F, (fun x : ℕ+ → ℝ => x c.1) ⁻¹' Ioo c.2.1 c.2.2 := by
      ext y
      simp [given]
    rw [this]
    exact isOpen_biInter_finset fun c _ =>
      isOpen_Ioo.preimage (continuous_proj (X := fun _ : ℕ+ => ℝ) c.1)
  · intro hV x hx
    obtain ⟨_, ⟨U, hU, hfin, rfl⟩, hxU, hUV⟩ := isBase_boxes.2 V hV x hx
    choose r hr hrU using fun n => Metric.isOpen_iff.1 (hU n) (x n) (hxU n)
    refine ⟨hfin.toFinset.image fun n => (n, x n - r n, x n + r n), ?_, fun y hy => hUV fun n => ?_⟩
    · intro c hc
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hc
      exact ⟨by linarith [hr n], by linarith [hr n]⟩
    · by_cases hn : U n = univ
      · rw [hn]
        trivial
      · have h : y n ∈ Ioo (x n - r n) (x n + r n) :=
          hy (n, x n - r n, x n + r n) (Finset.mem_image.2 ⟨n, hfin.mem_toFinset.2 hn, rfl⟩)
        exact hrU n (by rwa [Real.ball_eq_Ioo])

/-- Around the list of zeros every open set contains a list with a `5` far out. -/
theorem five_far_out {V : Set (ℕ+ → ℝ)} (hV : IsOpenForLists V) (h0 : (fun _ => 0) ∈ V) (K : ℕ+) :
    ∃ x ∈ V, ∃ n > K, x n = 5 := by
  obtain ⟨n, hn, h⟩ := far_out ((isOpenForLists_iff V).1 hV) h0 K
  exact ⟨_, h 5, n, hn, Function.update_self _ _ _⟩

/-- Certifies `open-sets-of-lists`. The rule of the question describes the product topology. The
first, the third and the fourth set are open, the second and the last are not. Every open set around
the list of zeros contains lists with a `5` beyond each place. -/
theorem open_sets_of_lists :
    (∀ V, IsOpenForLists V ↔ IsOpen V) ∧
    IsOpenForLists {x | 0 < x 1 ∧ x 7 < 2} ∧
    ¬ IsOpenForLists {x | ∀ n, |x n| < 1} ∧
    IsOpenForLists {x | ∃ n : ℕ+, (n : ℝ) < x n} ∧
    IsOpenForLists {x | x 1 + x 2 < 1} ∧
    ¬ IsOpenForLists {x | ∀ n > 5, x n = 0} ∧
    ∀ V, IsOpenForLists V → (fun _ => 0) ∈ V → ∀ K : ℕ+, ∃ x ∈ V, ∃ n > K, x n = 5 := by
  have hp : ∀ n : ℕ+, Continuous fun x : ℕ+ → ℝ => x n := continuous_proj (X := fun _ : ℕ+ => ℝ)
  refine ⟨isOpenForLists_iff, ?_, fun h => ?_, ?_, ?_, fun h => ?_, fun V hV h0 => five_far_out hV h0⟩
  · have h1 : IsOpen {x : ℕ+ → ℝ | 0 < x 1} := isOpen_lt continuous_const (hp 1)
    have h7 : IsOpen {x : ℕ+ → ℝ | x 7 < 2} := isOpen_lt (hp 7) continuous_const
    exact (isOpenForLists_iff _).2 (h1.inter h7)
  · obtain ⟨x, hx, n, _, hn⟩ := five_far_out h (fun _ => by simp) 1
    have : |x n| < 1 := hx n
    rw [hn] at this
    norm_num at this
  · refine (isOpenForLists_iff _).2 ?_
    rw [ofPred_exists]
    exact isOpen_iUnion fun n => isOpen_lt continuous_const (hp n)
  · exact (isOpenForLists_iff _).2 (isOpen_lt ((hp 1).add (hp 2)) continuous_const)
  · obtain ⟨x, hx, n, h5, hn⟩ := five_far_out h (fun _ _ => rfl) 5
    have : x n = 0 := hx n h5
    rw [hn] at this
    norm_num at this

/-! ### Counting in a square -/

/-- The open sets of the space `S` with the points `0` and `1`. -/
def opensS : Finset (Finset (Fin 2)) := {∅, {1}, Finset.univ}

/-- The sets `U × V` with `U` and `V` open in `S`. -/
def rects : Finset (Finset (Fin 2 × Fin 2)) := (opensS ×ˢ opensS).image fun p => p.1 ×ˢ p.2

/-- The open sets of `S × S`: the unions of sets `U × V` with `U` and `V` open in `S`. -/
def IsOpenSq (W : Finset (Fin 2 × Fin 2)) : Prop := ∃ C ⊆ rects, W = C.biUnion id

theorem isOpenSq_iff (W : Finset (Fin 2 × Fin 2)) :
    IsOpenSq W ↔ ∀ p ∈ W, ∃ R ∈ rects, p ∈ R ∧ R ⊆ W := by
  constructor
  · rintro ⟨C, hC, rfl⟩ p hp
    obtain ⟨R, hR, hpR⟩ := Finset.mem_biUnion.1 hp
    exact ⟨R, hC hR, hpR, Finset.subset_biUnion_of_mem id hR⟩
  · intro h
    refine ⟨rects.filter (· ⊆ W), Finset.filter_subset _ _, Finset.Subset.antisymm ?_ ?_⟩
    · intro p hp
      obtain ⟨R, hR, hpR, hRW⟩ := h p hp
      exact Finset.mem_biUnion.2 ⟨R, Finset.mem_filter.2 ⟨hR, hRW⟩, hpR⟩
    · exact Finset.biUnion_subset.2 fun R hR => (Finset.mem_filter.1 hR).2

instance : DecidablePred IsOpenSq := fun W => decidable_of_iff _ (isOpenSq_iff W).symm

/-- Certifies `count-in-a-square`. Four sets `U × V` are not empty, there are six open sets, and
exactly one of them is not of the form `U × V`, the set of all pairs that contain a `1`. The open
sets are the four, the empty set and this one. -/
theorem count_in_a_square :
    (rects.filter (·.Nonempty)).card = 4 ∧
    (Finset.univ.filter IsOpenSq).card = 6 ∧
    (Finset.univ.filter fun W => IsOpenSq W ∧ W ∉ rects).card = 1 ∧
    (∀ W, IsOpenSq W ∧ W ∉ rects ↔ W = Finset.univ.filter fun p => p.1 = 1 ∨ p.2 = 1) ∧
    ∀ W, IsOpenSq W ↔ W ∈ rects.filter (·.Nonempty) ∨ W = ∅ ∨
      W = Finset.univ.filter fun p => p.1 = 1 ∨ p.2 = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ### Which lists converge -/

theorem goes_inv : Goes (fun n : ℕ+ => 1 / (n : ℝ)) 0 := by
  intro U hU h0
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 h0
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  refine ⟨N.succPNat, fun n hn => hrU ?_⟩
  have h : ((N.succPNat : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hn
  rw [Nat.succPNat_coe, Nat.cast_succ] at h
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.2 (Nat.cast_pos.2 n.pos))]
  exact (one_div_le_one_div_of_le (by positivity) h).trans_lt hN

/-- The sequence `-1, 1, -1, …` does not converge. -/
theorem not_goes_jump (y : ℝ) : ¬ Goes (fun n : ℕ+ => (-1 : ℝ) ^ (n : ℕ)) y := by
  intro h
  obtain ⟨N, hN⟩ := h (Ioo (y - 1) (y + 1)) isOpen_Ioo ⟨by linarith, by linarith⟩
  have h1 : (-1 : ℝ) ^ (N : ℕ) ∈ Ioo (y - 1) (y + 1) := hN N le_rfl
  have h2 : (-1 : ℝ) ^ ((N + 1 : ℕ+) : ℕ) ∈ Ioo (y - 1) (y + 1) :=
    hN (N + 1) (PNat.lt_add_right N 1).le
  rw [PNat.add_coe, PNat.one_coe, pow_succ] at h2
  rcases neg_one_pow_eq_or ℝ (N : ℕ) with e | e <;> rw [e] at h1 h2 <;>
    linarith [h1.1, h1.2, h2.1, h2.2]

/-- Certifies `which-lists-converge`. Lists converge if and only if each entry converges. The first,
second and fourth sequence converge to the list of zeros. The third converges to the list of ones and
not to the list of zeros. The last does not converge at all. -/
theorem which_lists_converge :
    (∀ (a : ℕ+ → ℕ+ → ℝ) (x : ℕ+ → ℝ), Goes a x ↔ ∀ k, Goes (fun n => a n k) (x k)) ∧
    Goes (fun n k : ℕ+ => if k = n then (n : ℝ) else 0) (fun _ => 0) ∧
    Goes (fun n k : ℕ+ => if (k : ℕ) ≤ n - 1 then (0 : ℝ) else 1) (fun _ => 0) ∧
    (Goes (fun n k : ℕ+ => if k ≤ n then (1 : ℝ) else 0) (fun _ => 1) ∧
      ¬ Goes (fun n k : ℕ+ => if k ≤ n then (1 : ℝ) else 0) (fun _ => 0)) ∧
    Goes (fun n _ : ℕ+ => 1 / (n : ℝ)) (fun _ => 0) ∧
    ∀ x, ¬ Goes (fun n k : ℕ+ => if k = 1 then (-1 : ℝ) ^ (n : ℕ) else 0) x := by
  refine ⟨goes_iff, wandering_goes _, (goes_iff _ _).2 fun k => goes_of_eq (k + 1) fun n hn => ?_,
    ⟨(goes_iff _ _).2 fun k => goes_of_eq k fun n hn => ite_eq_left hn, fun h => ?_⟩,
    (goes_iff _ _).2 fun _ => goes_inv, fun x h => ?_⟩
  · have h : (k : ℕ) + 1 ≤ n := (PNat.coe_le_coe _ _).2 hn
    exact ite_eq_left (by omega)
  · obtain ⟨N, hN⟩ := (goes_iff _ _).1 h 1 (Iio 1) isOpen_Iio (mem_Iio.2 one_pos)
    have : (if 1 ≤ N then (1 : ℝ) else 0) < 1 := hN N le_rfl
    rw [ite_eq_left one_le] at this
    exact lt_irrefl _ this
  · exact not_goes_jump _ ((goes_iff _ _).1 h 1)

/-! ### Continuous maps into the lists -/

/-- A function that is `1` from `c` on and `0` before jumps at `c`. -/
theorem jump (c : ℝ) : ¬ ContinuousAt (fun t : ℝ => if c ≤ t then (1 : ℝ) else 0) c := by
  intro h
  have h1 : Ioi (0 : ℝ) ∈ 𝓝 (if c ≤ c then (1 : ℝ) else 0) := by
    rw [ite_eq_left le_rfl]
    exact Ioi_mem_nhds one_pos
  have h2 : Ici c ∈ 𝓝 c := mem_of_superset (h h1) fun t ht => by
    by_contra hc
    have hc : ¬ c ≤ t := hc
    have ht : 0 < if c ≤ t then (1 : ℝ) else 0 := ht
    rw [ite_eq_right hc] at ht
    exact lt_irrefl _ ht
  rw [← mem_interior_iff_mem_nhds, interior_Ici] at h2
  exact lt_irrefl c h2

theorem jump' (c : ℝ) : ¬ ContinuousAt (fun t : ℝ => if t < c then (0 : ℝ) else 1) c := by
  have : (fun t : ℝ => if t < c then (0 : ℝ) else 1) = fun t => if c ≤ t then 1 else 0 := by
    funext t
    by_cases h : t < c
    · rw [ite_eq_left h, ite_eq_right h.not_ge]
    · rw [ite_eq_right h, ite_eq_left (not_lt.1 h)]
  rw [this]
  exact jump c

/-- Certifies `continuous-into-lists`. A map into the lists is continuous if and only if all its
entries are. The first, second and fourth map are continuous. The third and the last are not: the
entry number `n` jumps at `1/n`, and at `n`. -/
theorem continuous_into_lists :
    (∀ f : ℝ → ℕ+ → ℝ, Continuous f ↔ ∀ n, Continuous fun t => f t n) ∧
    Continuous (fun (t : ℝ) (n : ℕ+) => (n : ℝ) * t) ∧
    Continuous (fun (t : ℝ) (n : ℕ+) => t ^ (n : ℕ)) ∧
    (¬ Continuous (fun (t : ℝ) (n : ℕ+) => if t ≥ 1 / (n : ℝ) then (1 : ℝ) else 0) ∧
      ∀ n : ℕ+, ¬ ContinuousAt (fun t : ℝ => if t ≥ 1 / (n : ℝ) then (1 : ℝ) else 0) (1 / n)) ∧
    Continuous (fun (t : ℝ) (n : ℕ+) => Real.sin (n * t)) ∧
    ¬ Continuous (fun (t : ℝ) (n : ℕ+) => if t < n then (0 : ℝ) else 1) ∧
    ∀ n : ℕ+, ¬ ContinuousAt (fun t : ℝ => if t < n then (0 : ℝ) else 1) n := by
  have hc : ∀ f : ℝ → ℕ+ → ℝ, Continuous f ↔ ∀ n, Continuous fun t => f t n := continuous_iff
  refine ⟨hc, (hc _).2 fun n => continuous_const.mul continuous_id,
    (hc _).2 fun n => continuous_id.pow _,
    ⟨fun h => jump (1 / ((1 : ℕ+) : ℝ)) ((hc _).1 h 1).continuousAt, fun n => jump _⟩,
    (hc _).2 fun n => Real.continuous_sin.comp (continuous_const.mul continuous_id),
    fun h => jump' ((1 : ℕ+) : ℝ) ((hc _).1 h 1).continuousAt, fun n => jump' _⟩

/-! ### Values on lines -/

/-- The function `2xy / (x² + y²)`. The drill speaks of it only outside the origin. -/
noncomputable def f (x y : ℝ) : ℝ := 2 * x * y / (x ^ 2 + y ^ 2)

theorem sum_pos {x y : ℝ} (h : (x, y) ≠ (0, 0)) : 0 < x ^ 2 + y ^ 2 := by
  by_contra hn
  refine h (Prod.ext ?_ ?_)
  · exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg x, sq_nonneg y])
  · exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg x, sq_nonneg y])

theorem f_le_one {x y : ℝ} (h : (x, y) ≠ (0, 0)) : f x y ≤ 1 := by
  rw [f, div_le_one (sum_pos h)]
  nlinarith [sq_nonneg (x - y)]

theorem f_line (k : ℝ) {x : ℝ} (hx : x ≠ 0) : f x (k * x) = 2 * k / (1 + k ^ 2) := by
  have h1 : 1 + k ^ 2 ≠ 0 := by positivity
  have h2 : x ^ 2 + (k * x) ^ 2 ≠ 0 := by
    rw [show x ^ 2 + (k * x) ^ 2 = x ^ 2 * (1 + k ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero 2 hx) h1
  rw [f, div_eq_div_iff h2 h1]
  ring

/-- Certifies `values-on-lines`. On each line through the origin, without the origin, the function
has one value; for `y = kx` it is `2k/(1 + k²)`. The values on the three lines are `1`, `4/5` and
`-1`. The largest value at points other than the origin whose distance from it is less than `1/100`
is `1`, and nowhere is the value greater than `1`. -/
theorem values_on_lines :
    (∀ a b : ℝ, (a, b) ≠ (0, 0) → ∀ t ≠ 0, f (t * a) (t * b) = f a b) ∧
    (∀ k x : ℝ, x ≠ 0 → f x (k * x) = 2 * k / (1 + k ^ 2)) ∧
    (∀ x y : ℝ, (x, y) ≠ (0, 0) → y = x → f x y = 1) ∧
    (∀ x y : ℝ, (x, y) ≠ (0, 0) → y = 2 * x → f x y = 4 / 5) ∧
    (∀ x y : ℝ, (x, y) ≠ (0, 0) → y = -x → f x y = -1) ∧
    IsGreatest {v | ∃ x y : ℝ, (x, y) ≠ (0, 0) ∧ √(x ^ 2 + y ^ 2) < 1 / 100 ∧ v = f x y} 1 ∧
    ∀ x y : ℝ, (x, y) ≠ (0, 0) → f x y ≤ 1 := by
  have hx : ∀ {x k : ℝ}, (x, k * x) ≠ (0, 0) → x ≠ 0 := by
    rintro x k h rfl
    exact h (by rw [mul_zero])
  have line : ∀ k x y : ℝ, (x, y) ≠ (0, 0) → y = k * x → f x y = 2 * k / (1 + k ^ 2) := by
    rintro k x _ h rfl
    exact f_line k (hx h)
  refine ⟨fun a b h t ht => ?_, fun k x h => f_line k h, fun x y h e => ?_, fun x y h e => ?_,
    fun x y h e => ?_, ⟨⟨1 / 1000, 1 / 1000, ?_, ?_, ?_⟩, ?_⟩, fun x y h => f_le_one h⟩
  · unfold f
    rw [show 2 * (t * a) * (t * b) = t ^ 2 * (2 * a * b) by ring,
      show (t * a) ^ 2 + (t * b) ^ 2 = t ^ 2 * (a ^ 2 + b ^ 2) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 ht)]
  · rw [line 1 x y h (by rw [e, one_mul])]
    norm_num
  · rw [line 2 x y h e]
    norm_num
  · rw [line (-1) x y h (by rw [e, neg_one_mul])]
    norm_num
  · intro h
    have := (Prod.mk.inj h).1
    norm_num at this
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · norm_num [f]
  · rintro _ ⟨x, y, h, _, rfl⟩
    exact f_le_one h

/-! ### The shadow of a strip -/

/-- Certifies `shadow-of-a-strip`. The shadow of a closed set on which `|y| ≤ 1` is closed. The set
of all `(x, y)` with `xy = 1` is closed, its shadow consists of all `x ≠ 0`, and this is not
closed. -/
theorem shadow_of_a_strip :
    (∀ C : Set (ℝ × ℝ), IsClosed C → (∀ p ∈ C, |p.2| ≤ 1) → IsClosed {x | ∃ y, (x, y) ∈ C}) ∧
    IsClosed {p : ℝ × ℝ | p.1 * p.2 = 1} ∧
    {x : ℝ | ∃ y, (x, y) ∈ {p : ℝ × ℝ | p.1 * p.2 = 1}} = {x | x ≠ 0} ∧
    ¬ IsClosed {x : ℝ | x ≠ 0} := by
  refine ⟨fun C hC hb => ?_, isClosed_hyperbola, ?_, not_isClosed_shadow⟩
  · refine IsSeqClosed.isClosed fun x a hx ha => ?_
    choose y hy using hx
    -- some of the bounded numbers `y n` form a convergent sequence
    obtain ⟨b, _, φ, hφ, hb'⟩ := isCompact_Icc.tendsto_subseq fun n => abs_le.1 (hb _ (hy n))
    exact ⟨b, hC.mem_of_tendsto ((ha.comp hφ.tendsto_atTop).prodMk_nhds hb')
      (Eventually.of_forall fun n => hy (φ n))⟩
  · ext x
    constructor
    · rintro ⟨y, h⟩ rfl
      exact zero_ne_one ((zero_mul y).symm.trans h)
    · exact fun hx => ⟨1 / x, mul_one_div_cancel hx⟩

end Arche.Drills.Items.AllCoordinates
