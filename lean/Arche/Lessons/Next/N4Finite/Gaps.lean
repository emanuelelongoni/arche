import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-!
# A curve that fills a square, with straight walks across the gaps

Certificate for `top.compact.peano-curve.proof-by-straight-gaps`.  The digits are numbered from `0`,
so the digits of the first coordinate have the even numbers and those of the second the odd ones.
The extension over the gaps is the piecewise linear one; Tietze's theorem is not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N4Finite.Gaps

open Filter Topology Set Real

noncomputable section

/-- The space of all sequences of zeros and ones. -/
abbrev S : Type := ℕ → Fin 2

/-! ### Closeness in `S` -/

theorem agree_near (a : S) (n : ℕ) : ∀ᶠ b in 𝓝 a, ∀ i < n, b i = a i := by
  refine (Set.finite_Iio n).eventually_all.2 fun i _ => ?_
  exact (continuous_apply i).continuousAt ((isOpen_discrete {a i}).mem_nhds rfl)

/-- A function on `S` is continuous if agreement in many places gives values that are close. -/
theorem continuous_of_agree {F : S → ℝ} {r : ℝ} (h1 : r < 1) (m : ℕ → ℕ)
    (h : ∀ n a b, (∀ i < m n, a i = b i) → |F a - F b| ≤ r ^ n) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h1
  filter_upwards [agree_near a (m n)] with b hb
  exact (h n b a hb).trans_lt hn

/-! ### Step 1 -/

/-- The digit `2 a` in base three. -/
def dbl (i : Fin 2) : Fin 3 := if i = 0 then 0 else 2

theorem dbl_val (i : Fin 2) : ((dbl i : ℕ) : ℝ) = 2 * (i : ℕ) := by
  fin_cases i <;> simp [dbl]

/-- The time `c(a) = ∑ 2 aₙ 3⁻ⁿ`. -/
def c (a : S) : ℝ := ofDigits fun n => dbl (a n)

theorem c_eq (a : S) : c a = ∑' n, 2 * ((a n : ℕ) : ℝ) * ((3 : ℝ) ^ (n + 1))⁻¹ := by
  simp only [c, ofDigits, ofDigitsTerm, dbl_val]
  norm_num

theorem c_mem (a : S) : c a ∈ Icc (0 : ℝ) 1 := ⟨ofDigits_nonneg _, ofDigits_le_one _⟩

/-- If `a` and `b` agree in the first `n` places, then `|c(a) - c(b)| ≤ 3⁻ⁿ`. -/
theorem c_close (n : ℕ) (a b : S) (h : ∀ i < n, a i = b i) : |c a - c b| ≤ (3⁻¹ : ℝ) ^ n := by
  have := abs_ofDigits_sub_ofDigits_le (x := fun n => dbl (a n)) (y := fun n => dbl (b n))
    (n := n) fun i hi => by simp only [h i hi]
  simpa [c, inv_pow] using this

theorem c_continuous : Continuous c :=
  continuous_of_agree (by norm_num) id c_close

/-- If `a` and `b` differ first at the place `n` (the place `n + 1` of the prose), then
`|c(a) - c(b)| ≥ 2 · 3⁻⁽ⁿ⁺¹⁾ - 3⁻⁽ⁿ⁺¹⁾`. -/
theorem c_apart (n : ℕ) (a b : S) (h : ∀ i < n, a i = b i) (hn : a n ≠ b n) :
    2 * (3⁻¹ : ℝ) ^ (n + 1) - (3⁻¹ : ℝ) ^ (n + 1) ≤ |c a - c b| := by
  -- Change `b` at the place `n` only.
  let b' : S := Function.update b n (a n)
  have h1 : |c a - c b'| ≤ (3⁻¹ : ℝ) ^ (n + 1) := by
    refine c_close (n + 1) a b' fun i hi => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
    · simp [b', h'.ne, h i h']
    · simp [b']
  have h2 : |c b' - c b| = 2 * (3⁻¹ : ℝ) ^ (n + 1) := by
    have hs (s : S) := summable_ofDigitsTerm (digits := fun n => dbl (s n))
    have e : c b' - c b = (2 * ((a n : ℕ) : ℝ) - 2 * ((b n : ℕ) : ℝ)) * (3⁻¹ : ℝ) ^ (n + 1) := by
      unfold c ofDigits
      rw [← (hs b').tsum_sub (hs b), tsum_eq_single n]
      · simp only [ofDigitsTerm, dbl_val, b', Function.update_self]
        push_cast
        rw [inv_pow]
        ring
      · intro i hi
        simp [ofDigitsTerm, b', hi]
    have hd : |2 * ((a n : ℕ) : ℝ) - 2 * ((b n : ℕ) : ℝ)| = 2 := by
      revert hn
      generalize a n = i
      generalize b n = j
      fin_cases i <;> fin_cases j <;> simp
    rw [e, abs_mul, hd, abs_of_pos (by positivity)]
  have h3 := abs_sub_le (c b') (c a) (c b)
  rw [abs_sub_comm (c b') (c a)] at h3
  linarith

theorem c_injective : Function.Injective c := by
  intro a b hab
  by_contra hne
  have hex : ∃ n, a n ≠ b n := Function.ne_iff.1 hne
  classical
  have h := c_apart (Nat.find hex) a b (fun i hi => not_not.1 (Nat.find_min hex hi))
    (Nat.find_spec hex)
  rw [hab, sub_self, abs_zero] at h
  have : (0 : ℝ) < (3⁻¹ : ℝ) ^ (Nat.find hex + 1) := by positivity
  linarith

/-- The closed set of times. -/
def C : Set ℝ := range c

theorem C_isClosed : IsClosed C := (isCompact_range c_continuous).isClosed

theorem C_subset : C ⊆ Icc 0 1 := by
  rintro _ ⟨a, rfl⟩
  exact c_mem a

theorem zero_mem_C : (0 : ℝ) ∈ C := ⟨fun _ => 0, by simp [c_eq]⟩

theorem one_mem_C : (1 : ℝ) ∈ C := by
  refine ⟨fun _ => 1, ?_⟩
  have := ofDigits_const_last_eq_one' (b := 3) (by norm_num)
  unfold c
  convert this using 2
  funext _
  rfl

/-- Step 1. The map `c` is a homeomorphism from `S` to `C`: a continuous bijection from a compact
space to a Hausdorff space. -/
def cHomeo : S ≃ₜ C :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective c c_injective)
    (c_continuous.subtype_mk _)

theorem cHomeo_apply (a : S) : (cHomeo a : ℝ) = c a := rfl

/-! ### Step 2 -/

/-- The point whose coordinates have the shuffled digits of `a` in base two. -/
def h (a : S) : ℝ × ℝ := (ofDigits fun n => a (2 * n), ofDigits fun n => a (2 * n + 1))

theorem h_eq (a : S) : h a = (∑' n, ((a (2 * n) : ℕ) : ℝ) * ((2 : ℝ) ^ (n + 1))⁻¹,
    ∑' n, ((a (2 * n + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ (n + 1))⁻¹) := by
  simp [h, ofDigits, ofDigitsTerm]

/-- The square. -/
def Sq : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

theorem h_mem (a : S) : h a ∈ Sq :=
  ⟨⟨ofDigits_nonneg _, ofDigits_le_one _⟩, ⟨ofDigits_nonneg _, ofDigits_le_one _⟩⟩

/-- If `a` and `b` agree in the first `2n` places, both coordinates differ by at most `2⁻ⁿ`. -/
theorem h_continuous : Continuous h := by
  refine Continuous.prodMk ?_ ?_ <;>
  · refine continuous_of_agree (r := 2⁻¹) (by norm_num) (fun n => 2 * n)
      fun n a b hab => ?_
    refine (abs_ofDigits_sub_ofDigits_le (n := n) fun i hi => hab _ (by omega)).trans_eq ?_
    simp [inv_pow]

theorem h_surjective {p : ℝ × ℝ} (hp : p ∈ Sq) : ∃ a, h a = p := by
  obtain ⟨x, -, hx⟩ := ofDigits_SurjOn (b := 2) (by norm_num) hp.1
  obtain ⟨y, -, hy⟩ := ofDigits_SurjOn (b := 2) (by norm_num) hp.2
  -- The digits of the two coordinates can be prescribed independently.
  refine ⟨fun i => if i % 2 = 0 then x (i / 2) else y (i / 2), Prod.ext ?_ ?_⟩
  · rw [← hx]
    simp [h]
  · rw [← hy]
    have e (n : ℕ) : (2 * n + 1) / 2 = n := by omega
    simp [h, e]

/-! ### Step 3 -/

section Walk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points `u < x < v` are the ends of the gap of `K` in which `x` lies. -/
structure IsGap (K : Set ℝ) (u x v : ℝ) : Prop where
  left : u ∈ K
  right : v ∈ K
  lt_left : u < x
  lt_right : x < v
  empty : ∀ s ∈ K, s ≤ u ∨ v ≤ s

/-- The largest point of `K` below `x` and the smallest one above `x`. -/
theorem exists_gap {K : Set ℝ} (hK : IsClosed K) (h0 : (0 : ℝ) ∈ K) (h1 : (1 : ℝ) ∈ K) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hxK : x ∉ K) : ∃ u v, IsGap K u x v := by
  have hu := (hK.inter isClosed_Iic).csSup_mem ⟨0, h0, hx.1⟩ (bddAbove_Iic.mono inter_subset_right)
  have hv := (hK.inter isClosed_Ici).csInf_mem ⟨1, h1, hx.2⟩ (bddBelow_Ici.mono inter_subset_right)
  refine ⟨_, _, hu.1, hv.1, hu.2.lt_of_ne fun e => hxK (e ▸ hu.1),
    hv.2.lt_of_ne fun e => hxK (e ▸ hv.1), fun s hs => ?_⟩
  rcases le_total s x with hsx | hsx
  · exact .inl (le_csSup (bddAbove_Iic.mono inter_subset_right) ⟨hs, hsx⟩)
  · exact .inr (csInf_le (bddBelow_Ici.mono inter_subset_right) ⟨hs, hsx⟩)

theorem IsGap.notMem {K : Set ℝ} {u x v : ℝ} (g : IsGap K u x v) : x ∉ K := fun hx => by
  rcases g.empty x hx with h | h
  · exact h.not_gt g.lt_left
  · exact h.not_gt g.lt_right

/-- All points of the gap have the same ends. -/
theorem IsGap.move {K : Set ℝ} {u x v y : ℝ} (g : IsGap K u x v) (h1 : u < y) (h2 : y < v) :
    IsGap K u y v := ⟨g.left, g.right, h1, h2, g.empty⟩

theorem IsGap.unique {K : Set ℝ} {u x v u' v' : ℝ} (g : IsGap K u x v) (g' : IsGap K u' x v') :
    u = u' ∧ v = v' := by
  have := g.lt_left; have := g.lt_right; have := g'.lt_left; have := g'.lt_right
  constructor <;> apply le_antisymm
  · exact (g'.empty u g.left).resolve_right (by linarith)
  · exact (g.empty u' g'.left).resolve_right (by linarith)
  · exact (g.empty v' g'.right).resolve_left (by linarith)
  · exact (g'.empty v g.right).resolve_left (by linarith)

/-- The linear formula on the gap between `u` and `v`. -/
def line (g : ℝ → E) (u v x : ℝ) : E := g u + ((x - u) / (v - u)) • (g v - g u)

open Classical in
/-- The extension of `g` from `K`: straight across each gap. -/
def walk (K : Set ℝ) (g : ℝ → E) (x : ℝ) : E :=
  if x ∈ K then g x else line g (sSup (K ∩ Iic x)) (sInf (K ∩ Ici x)) x

theorem walk_of_mem {K : Set ℝ} (g : ℝ → E) {x : ℝ} (hx : x ∈ K) : walk K g x = g x := by
  simp [walk, hx]

/-- The walk is given by the linear formula on each gap. -/
theorem walk_of_gap {K : Set ℝ} (g : ℝ → E) {u x v : ℝ} (hg : IsGap K u x v) :
    walk K g x = line g u v x := by
  have hu : sSup (K ∩ Iic x) = u := by
    refine IsGreatest.csSup_eq ⟨⟨hg.left, hg.lt_left.le⟩, fun s hs => ?_⟩
    exact (hg.empty s hs.1).resolve_right fun h => absurd hg.lt_right (h.trans hs.2).not_gt
  have hv : sInf (K ∩ Ici x) = v := by
    refine IsLeast.csInf_eq ⟨⟨hg.right, hg.lt_right.le⟩, fun s hs => ?_⟩
    exact (hg.empty s hs.1).resolve_left fun h =>
      absurd hg.lt_left (le_trans (show x ≤ s from hs.2) h).not_gt
  simp only [walk, hg.notMem, hu, hv, ite_false]

/-- A point on the segment lies in every convex set that contains the two ends. -/
theorem line_mem {A : Set E} (hA : Convex ℝ A) (g : ℝ → E) {K : Set ℝ} {u x v : ℝ}
    (hg : IsGap K u x v) (hu : g u ∈ A) (hv : g v ∈ A) : line g u v x ∈ A := by
  have h1 := hg.lt_left
  have h2 := hg.lt_right
  refine hA.add_smul_sub_mem hu hv ⟨div_nonneg (by linarith) (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith

theorem line_continuous (g : ℝ → E) (u v : ℝ) : Continuous (line g u v) := by
  unfold line
  fun_prop

theorem line_left (g : ℝ → E) (u v : ℝ) : line g u v u = g u := by simp [line]

theorem line_right (g : ℝ → E) {u v : ℝ} (h : u < v) : line g u v v = g v := by
  simp [line, div_self (sub_pos.2 h).ne']

/-! ### Step 4 -/

variable {K : Set ℝ} {g : ℝ → E}

/-- The walk is continuous at each point outside `K`. -/
theorem walk_continuousAt_gap {u x v : ℝ} (hg : IsGap K u x v) : ContinuousAt (walk K g) x := by
  refine (line_continuous g u v).continuousAt.congr ?_
  filter_upwards [Ioo_mem_nhds hg.lt_left hg.lt_right] with y hy
  exact (walk_of_gap g (hg.move hy.1 hy.2)).symm

/-- Points to the right of `t ∈ K`. -/
theorem walk_right (hK : IsClosed K) (h0 : (0 : ℝ) ∈ K) (h1 : (1 : ℝ) ∈ K)
    (hc : ContinuousOn g K) {t : ℝ} (ht : t ∈ K) (ht0 : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x ∈ Icc (0 : ℝ) 1, t < x → x < t + η → dist (walk K g x) (g t) < ε := by
  by_cases hgap : ∃ δ > 0, t + δ ≤ 1 ∧ ∀ s ∈ K, s ∉ Ioo t (t + δ)
  · -- A gap begins at `t`.
    obtain ⟨δ, hδ, hδ1, hemp⟩ := hgap
    have hmid : t + δ / 2 ∉ K := fun hm => hemp _ hm ⟨by linarith, by linarith⟩
    obtain ⟨u, v, hg⟩ := exists_gap hK h0 h1 ⟨by linarith, by linarith⟩ hmid
    have hut : u = t := by
      refine le_antisymm (not_lt.1 fun h => hemp u hg.left ⟨h, ?_⟩) ?_
      · linarith [hg.lt_left]
      · exact (hg.empty t ht).resolve_right fun h => by linarith [hg.lt_right]
    subst hut
    obtain ⟨η, hη, hl⟩ := Metric.continuousAt_iff.1
      ((line_continuous g u v).continuousAt (x := u)) ε hε
    refine ⟨min η (v - u), lt_min hη (by linarith [hg.lt_left, hg.lt_right]),
      fun x _ hx1 hx2 => ?_⟩
    have a1 := min_le_left η (v - u)
    have a2 := min_le_right η (v - u)
    rw [walk_of_gap g (hg.move hx1 (by linarith))]
    have := hl (x := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rwa [line_left] at this
  · -- `t = 1`, or `K` has points to the right of `t` as close as one likes.
    push Not at hgap
    rcases le_or_gt 1 t with ht1 | ht1
    · exact ⟨1, one_pos, fun x hx h _ => absurd hx.2 (by linarith)⟩
    obtain ⟨δ, hδ, hcl⟩ := Metric.continuousOn_iff.1 hc t ht ε hε
    obtain ⟨t', ht'K, ht'1, ht'2⟩ := hgap (min δ (1 - t)) (lt_min hδ (by linarith))
      (by linarith [min_le_right δ (1 - t)])
    have near : ∀ s ∈ K, t ≤ s → s ≤ t' → g s ∈ Metric.ball (g t) ε := fun s hs h2 h3 =>
      hcl s hs (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_left δ (1 - t)])
    refine ⟨t' - t, by linarith, fun x hx hx1 hx2 => ?_⟩
    by_cases hxK : x ∈ K
    · rw [walk_of_mem g hxK]
      exact near x hxK hx1.le (by linarith)
    obtain ⟨u, v, hg⟩ := exists_gap hK h0 h1 hx hxK
    have htu : t ≤ u := (hg.empty t ht).resolve_right fun h => by linarith [hg.lt_right]
    have hvt : v ≤ t' := (hg.empty t' ht'K).resolve_left fun h => by linarith [hg.lt_left]
    rw [walk_of_gap g hg]
    exact line_mem (convex_ball _ _) g hg
      (near u hg.left htu (by linarith [hg.lt_left, hg.lt_right]))
      (near v hg.right (by linarith [hg.lt_left, hg.lt_right]) hvt)

/-- Points to the left of `t ∈ K`; the same argument. -/
theorem walk_left (hK : IsClosed K) (h0 : (0 : ℝ) ∈ K) (h1 : (1 : ℝ) ∈ K)
    (hc : ContinuousOn g K) {t : ℝ} (ht : t ∈ K) (ht1 : t ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x ∈ Icc (0 : ℝ) 1, x < t → t - η < x → dist (walk K g x) (g t) < ε := by
  by_cases hgap : ∃ δ > 0, 0 ≤ t - δ ∧ ∀ s ∈ K, s ∉ Ioo (t - δ) t
  · obtain ⟨δ, hδ, hδ0, hemp⟩ := hgap
    have hmid : t - δ / 2 ∉ K := fun hm => hemp _ hm ⟨by linarith, by linarith⟩
    obtain ⟨u, v, hg⟩ := exists_gap hK h0 h1 ⟨by linarith, by linarith⟩ hmid
    have hvt : v = t := by
      refine le_antisymm ?_ (not_lt.1 fun h => hemp v hg.right ⟨?_, h⟩)
      · exact (hg.empty t ht).resolve_left fun h => by linarith [hg.lt_left]
      · linarith [hg.lt_right]
    subst hvt
    have huv := hg.lt_left.trans hg.lt_right
    obtain ⟨η, hη, hl⟩ := Metric.continuousAt_iff.1
      ((line_continuous g u v).continuousAt (x := v)) ε hε
    refine ⟨min η (v - u), lt_min hη (by linarith), fun x _ hx1 hx2 => ?_⟩
    have a1 := min_le_left η (v - u)
    have a2 := min_le_right η (v - u)
    rw [walk_of_gap g (hg.move (by linarith) hx1)]
    have := hl (x := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rwa [line_right g huv] at this
  · push Not at hgap
    rcases le_or_gt t 0 with ht0 | ht0
    · exact ⟨1, one_pos, fun x hx h _ => absurd hx.1 (by linarith)⟩
    obtain ⟨δ, hδ, hcl⟩ := Metric.continuousOn_iff.1 hc t ht ε hε
    obtain ⟨t', ht'K, ht'1, ht'2⟩ := hgap (min δ t) (lt_min hδ ht0)
      (by linarith [min_le_right δ t])
    have near : ∀ s ∈ K, t' ≤ s → s ≤ t → g s ∈ Metric.ball (g t) ε := fun s hs h2 h3 =>
      hcl s hs (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_left δ t])
    refine ⟨t - t', by linarith, fun x hx hx1 hx2 => ?_⟩
    by_cases hxK : x ∈ K
    · rw [walk_of_mem g hxK]
      exact near x hxK (by linarith) hx1.le
    obtain ⟨u, v, hg⟩ := exists_gap hK h0 h1 hx hxK
    have htu : t' ≤ u := (hg.empty t' ht'K).resolve_right fun h => by linarith [hg.lt_right]
    have hvt : v ≤ t := (hg.empty t ht).resolve_left fun h => by linarith [hg.lt_left]
    rw [walk_of_gap g hg]
    exact line_mem (convex_ball _ _) g hg
      (near u hg.left htu (by linarith [hg.lt_left, hg.lt_right]))
      (near v hg.right (by linarith [hg.lt_left, hg.lt_right]) hvt)

/-- Step 4. The walk is continuous on the interval. -/
theorem walk_continuousOn (hK : IsClosed K) (h0 : (0 : ℝ) ∈ K) (h1 : (1 : ℝ) ∈ K)
    (hc : ContinuousOn g K) : ContinuousOn (walk K g) (Icc 0 1) := by
  intro t ht
  by_cases htK : t ∈ K
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨η, hη, hr⟩ := walk_right hK h0 h1 hc htK ht.1 hε
    obtain ⟨θ, hθ, hl⟩ := walk_left hK h0 h1 hc htK ht.2 hε
    refine ⟨min η θ, lt_min hη hθ, fun x hx hxt => ?_⟩
    rw [Real.dist_eq, abs_lt] at hxt
    have a1 := min_le_left η θ
    have a2 := min_le_right η θ
    rw [walk_of_mem g htK]
    rcases lt_trichotomy x t with h | rfl | h
    · exact hl x hx h (by linarith)
    · rwa [walk_of_mem g htK, dist_self]
    · exact hr x hx h (by linarith)
  · obtain ⟨u, v, hg⟩ := exists_gap hK h0 h1 ht htK
    exact (walk_continuousAt_gap hg).continuousWithinAt

end Walk

/-- The map `h ∘ c⁻¹`; only its values on `C` matter. -/
def g (x : ℝ) : ℝ × ℝ := h (Function.invFun c x)

theorem g_c (a : S) : g (c a) = h a := by
  rw [g, Function.leftInverse_invFun c_injective]

/-- `h ∘ c⁻¹` is continuous on `C`, since the inverse of the homeomorphism is. -/
theorem g_continuousOn : ContinuousOn g C := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert h_continuous.comp cHomeo.symm.continuous using 1
  funext x
  obtain ⟨a, rfl⟩ := cHomeo.surjective x
  simp [cHomeo_apply, g_c]

/-- Step 3. The walk stays in the square. -/
theorem walk_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : walk C g x ∈ Sq := by
  have hC : ∀ s ∈ C, g s ∈ Sq := by
    rintro _ ⟨a, rfl⟩
    rw [g_c]
    exact h_mem a
  by_cases hxC : x ∈ C
  · rw [walk_of_mem g hxC]
    exact hC x hxC
  obtain ⟨u, v, hg⟩ := exists_gap C_isClosed zero_mem_C one_mem_C hx hxC
  rw [walk_of_gap g hg]
  exact line_mem ((convex_Icc 0 1).prod (convex_Icc 0 1)) g hg (hC u hg.left) (hC v hg.right)

/-- `top.compact.peano-curve.proof-by-straight-gaps`.  There is a continuous surjective map from the
unit interval to the unit square. -/
theorem curve : ∃ f : unitInterval → unitInterval × unitInterval,
    Continuous f ∧ Function.Surjective f := by
  have hw : Continuous fun x : unitInterval => walk C g x :=
    (walk_continuousOn C_isClosed zero_mem_C one_mem_C g_continuousOn).comp_continuous
      continuous_subtypeVal fun x => x.2
  refine ⟨fun x => (⟨(walk C g x).1, (walk_mem x.2).1⟩, ⟨(walk C g x).2, (walk_mem x.2).2⟩),
    (hw.fst.subtype_mk _).prodMk (hw.snd.subtype_mk _), fun p => ?_⟩
  obtain ⟨a, ha⟩ := h_surjective (p := ((p.1 : ℝ), (p.2 : ℝ))) ⟨p.1.2, p.2.2⟩
  have e : walk C g (c a) = ((p.1 : ℝ), (p.2 : ℝ)) := by
    rw [walk_of_mem g (show c a ∈ C from ⟨a, rfl⟩), g_c, ha]
  exact ⟨⟨c a, c_mem a⟩, Prod.ext (Subtype.ext (congrArg Prod.fst e))
    (Subtype.ext (congrArg Prod.snd e))⟩

end

end Arche.Lessons.Next.N4Finite.Gaps
