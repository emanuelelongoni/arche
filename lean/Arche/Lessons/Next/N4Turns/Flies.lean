import Arche.Lessons.Next.N4Turns.HomotopyInvariance
import Arche.Lessons.Next.N4Turns.CircleIntegers
import Arche.Lessons.Loops.BorsukUlam
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

set_option autoImplicit false

/-! `x.top.turns.flies`: a string does not catch on flies. -/

noncomputable section

namespace Arche.Lessons.Next.N4Turns.Flies

open Set unitInterval
open Arche.Lessons.Topology.Cylinder Arche.Lessons.Loops HomotopyInvariance

/-- `ℝⁿ` with its usual length. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- `P` consists of `N` segments with the corners `u 0, …, u N`. On `[k/N, (k+1)/N]` it runs from
`u k` to `u (k+1)` at a constant speed. -/
def Polygon (P : I → E n) (N : ℕ) (u : ℕ → E n) : Prop :=
  0 < N ∧ ∀ k < N, ∀ s : I, (k : ℝ) / N ≤ s → (s : ℝ) ≤ (k + 1) / N →
    P s = (1 - ((N : ℝ) * s - k)) • u k + ((N : ℝ) * s - k) • u (k + 1)

/-! ### Step 1 -/

def clamp (t : ℝ) : ℝ := max 0 (min 1 t)

/-- The path with the given corners, as one continuous formula. -/
def chain (N : ℕ) (u : ℕ → E n) (s : ℝ) : E n :=
  u 0 + ∑ i ∈ Finset.range N, clamp (N * s - i) • (u (i + 1) - u i)

theorem continuous_chain (N : ℕ) (u : ℕ → E n) : Continuous (chain N u) := by
  unfold chain clamp; fun_prop

theorem sum_eq (u : ℕ → E n) (k m : ℕ) (x : ℝ) (h0 : (k : ℝ) ≤ x) (h1 : x ≤ k + 1) :
    u 0 + ∑ i ∈ Finset.range (k + 1 + m), clamp (x - i) • (u (i + 1) - u i) =
      (1 - (x - k)) • u k + (x - k) • u (k + 1) := by
  have early : ∑ i ∈ Finset.range k, clamp (x - i) • (u (i + 1) - u i) = u k - u 0 := by
    rw [← Finset.sum_range_sub]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : ((i : ℝ) + 1) ≤ k := by exact_mod_cast Finset.mem_range.1 hi
    rw [clamp, min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]
  have late : ∑ i ∈ Finset.range m, clamp (x - (k + 1 + i : ℕ)) •
      (u (k + 1 + i + 1) - u (k + 1 + i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have : (0 : ℝ) ≤ i := i.cast_nonneg
    rw [clamp, max_eq_left, zero_smul]
    refine (min_le_right _ _).trans ?_
    push_cast; linarith
  have mid : clamp (x - k) = x - k := by
    rw [clamp, min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [Finset.sum_range_add, Finset.sum_range_succ, early, late, mid]
  module

theorem chain_eq {N : ℕ} (u : ℕ → E n) {k : ℕ} (hk : k < N) {s : ℝ}
    (h0 : (k : ℝ) ≤ N * s) (h1 : N * s ≤ k + 1) :
    chain N u s = (1 - ((N : ℝ) * s - k)) • u k + ((N : ℝ) * s - k) • u (k + 1) := by
  have h := sum_eq u k (N - (k + 1)) (N * s) h0 h1
  rwa [Nat.add_sub_cancel' hk] at h

/-- Every moment lies in one of the intervals. -/
theorem interval {N : ℕ} (hN : 0 < N) (s : I) :
    ∃ k < N, (k : ℝ) / N ≤ s ∧ (s : ℝ) ≤ (k + 1) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rcases s.2.2.eq_or_lt with h | h
  · refine ⟨N - 1, by omega, ?_⟩
    have : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hN]; simp
    rw [this, h, div_le_one hN', le_div_iff₀ hN']
    constructor <;> linarith
  · have p : 0 ≤ (N : ℝ) * s := mul_nonneg hN'.le s.2.1
    refine ⟨⌊(N : ℝ) * s⌋₊, (Nat.floor_lt p).2 (by nlinarith), ?_, ?_⟩
    · rw [div_le_iff₀ hN', mul_comm (s : ℝ)]; exact Nat.floor_le p
    · rw [le_div_iff₀ hN', mul_comm (s : ℝ)]; exact (Nat.lt_floor_add_one _).le

theorem scaled {N : ℕ} (hN : 0 < N) {k : ℕ} {s : ℝ} (h0 : (k : ℝ) / N ≤ s)
    (h1 : s ≤ (k + 1) / N) : (k : ℝ) ≤ N * s ∧ N * s ≤ k + 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hN'] at h0
  rw [le_div_iff₀ hN'] at h1
  constructor <;> linarith

/-- The smallest distance of the points `A(s)` from the points of `F`. -/
theorem gap {F : Set (E n)} (hF : F.Finite) (A : I → E n) (cA : Continuous A)
    (hA : ∀ s, A s ∉ F) : ∃ δ > 0, ∀ s, ∀ f ∈ F, δ ≤ dist f (A s) := by
  rcases F.eq_empty_or_nonempty with rfl | ne
  · exact ⟨1, one_pos, by simp⟩
  · have c : Continuous fun z : I × E n => dist z.2 (A z.1) :=
      continuous_snd.dist (cA.comp continuous_fst)
    obtain ⟨⟨s, f⟩, hsf, h⟩ := ((isCompact_univ (X := I)).prod hF.isCompact).exists_isMinOn
      (univ_nonempty.prod ne) c.continuousOn
    refine ⟨dist f (A s), dist_pos.2 fun e => hA s (e ▸ hsf.2), fun s' f' hf' => ?_⟩
    exact isMinOn_iff.1 h (s', f') ⟨trivial, hf'⟩

/-- Step 1: every loop in `U` is homotopic in `U` to a polygon. -/
theorem partA {F : Set (E n)} (hF : F.Finite) {a : (Fᶜ : Set (E n))} (α : Path a a) :
    ∃ P : Path a a, α.Homotopic P ∧ ∃ N u, Polygon (fun s => (P s : E n)) N u := by
  let A (s : I) : E n := α s
  have cA : Continuous A := continuous_subtypeVal.comp α.continuous
  -- the smallest distance of the loop from `F`
  obtain ⟨δ, hd, hδ⟩ := gap hF A cA fun s => (α s).2
  -- uniform continuity
  obtain ⟨η, he, hη⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous cA) δ hd
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt he
  let N := M + 1
  have hN : 0 < N := M.succ_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have near (s s' : I) (h : |(s : ℝ) - s'| ≤ 1 / N) : dist (A s) (A s') < δ :=
    hη (h.trans_lt (by simpa [N] using hM))
  let u (k : ℕ) : E n := A (projIcc 0 1 zero_le_one ((k : ℝ) / N))
  -- on each interval both corners lie in the ball around `α(s)`, and so does `P(s)`
  have inBall (s : I) : chain N u s ∈ Metric.ball (A s) δ := by
    obtain ⟨k, hk, h0, h1⟩ := interval hN s
    obtain ⟨g0, g1⟩ := scaled hN h0 h1
    have hk' : ((k : ℝ) + 1) ≤ N := by exact_mod_cast hk
    have width : ((k : ℝ) + 1) / N = k / N + 1 / N := add_div _ _ _
    have m0 : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
      rw [div_le_one hN']; linarith⟩
    have m1 : ((k + 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
      rw [div_le_one hN']; exact_mod_cast hk⟩
    have b0 : u k ∈ Metric.ball (A s) δ := by
      refine near _ _ ?_
      rw [projIcc_of_mem _ m0, abs_le]
      constructor <;> dsimp only <;> linarith
    have b1 : u (k + 1) ∈ Metric.ball (A s) δ := by
      refine near _ _ ?_
      rw [projIcc_of_mem _ m1, abs_le]
      push_cast
      constructor <;> linarith
    rw [chain_eq u hk g0 g1]
    exact convex_ball _ _ b0 b1 (by linarith) (by linarith) (by ring)
  -- the segment from `α(s)` to `P(s)` lies in the ball, which contains no point of `F`
  have avoid (t s : I) : (1 - (t : ℝ)) • A s + (t : ℝ) • chain N u s ∈ Fᶜ := by
    intro hf
    have h := convex_ball (A s) δ (Metric.mem_ball_self hd) (inBall s)
      (sub_nonneg.2 t.2.2) t.2.1 (by ring)
    exact absurd (Metric.mem_ball.1 h) (not_lt.2 (hδ s _ hf))
  have c0 : chain N u 0 = a := by
    rw [chain_eq u hN (by simp) (by simp)]
    simp [u, A]
  have c1 : chain N u 1 = a := by
    have := chain_eq u (N := N) (k := M) (s := 1) (by omega) (by simp [N]) (by simp [N])
    rw [this]
    have e1 : ((N : ℝ) * 1 - M) = 1 := by simp [N]
    have e2 : ((M + 1 : ℕ) : ℝ) / N = 1 := div_self hN'.ne'
    rw [e1]
    simp only [u]
    rw [e2]
    simp [A]
  have inU (s : I) : chain N u s ∈ Fᶜ := by simpa using avoid 1 s
  let P : Path a a := ⟨⟨fun s => ⟨chain N u s, inU s⟩, ((continuous_chain N u).comp
    continuous_subtypeVal).subtype_mk _⟩, Subtype.ext c0, Subtype.ext c1⟩
  refine ⟨P, ⟨{ toFun := fun z => ⟨_, avoid z.1 z.2⟩
                continuous_toFun := ?_
                map_zero_left := fun s => Subtype.ext (by simp [A])
                map_one_left := fun s => Subtype.ext (by simp [P])
                prop' := ?_ }⟩, N, u, hN, fun k hk s h0 h1 => ?_⟩
  · refine Continuous.subtype_mk ?_ _
    have := continuous_chain N u
    fun_prop
  · rintro t s (rfl | rfl) <;> refine Subtype.ext ?_
    · simp [A, c0, ← add_smul]
    · simp [A, c1, ← add_smul]
  · exact chain_eq u hk (scaled hN h0 h1).1 (scaled hN h0 h1).2

/-! ### Step 2 -/

/-- The curve of all points `(t, t², …, tⁿ)`. -/
def curve (n : ℕ) (t : ℝ) : E n := WithLp.toLp 2 fun i : Fin n => t ^ (i.val + 1)

/-- A function `c₀ + c₁x₁ + … + cₙxₙ` that is not `0` has only finitely many zeros on the curve. -/
theorem finite_zeros (φ : E n →ₗ[ℝ] ℝ) (c : ℝ) (hφ : φ ≠ 0) :
    {t | φ (curve n t) = c}.Finite := by
  let e (i : Fin n) : E n := EuclideanSpace.single i 1
  have expand (x : E n) : φ x = ∑ i, x i * φ (e i) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x]
    simp [e]
  let p : Polynomial ℝ := ∑ i : Fin n, Polynomial.monomial (i.val + 1) (φ (e i)) - Polynomial.C c
  have hp : p ≠ 0 := by
    intro h
    refine hφ (LinearMap.ext fun x => ?_)
    rw [expand, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrArg (fun q : Polynomial ℝ => q.coeff (i.val + 1)) h
    simp only [p, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_succ,
      Polynomial.coeff_zero, sub_zero] at this
    rw [Finset.sum_eq_single i (fun j _ hj => Polynomial.coeff_monomial_of_ne _ fun h =>
      hj (Fin.ext (Nat.succ_injective h).symm)) (by simp), Polynomial.coeff_monomial_same] at this
    rw [this, mul_zero]
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun t ht => ?_
  change φ (curve n t) = c at ht
  rw [expand] at ht
  simp only [mem_ofPred_eq, Polynomial.IsRoot.def, p, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  rw [sub_eq_zero, ← ht]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The points of the triangle with the corners `q`, `u`, `v`. -/
abbrev triangle (q u v : E n) : Set (E n) := convexHull ℝ {q, u, v}

/-- If `f` lies in the triangle but not on the side from `u` to `v`, then `q` lies in the smallest
plane, line or point that contains `f`, `u` and `v`. -/
theorem in_plane {f q u v : E n} (h : f ∈ triangle q u v) (hf : f ∉ segment ℝ u v) :
    q - f ∈ Submodule.span ℝ ({u - f, v - f} : Set (E n)) := by
  rw [triangle, convexHull_insert (by simp), convexHull_pair, mem_convexJoin] at h
  obtain ⟨_, rfl, y, hy, l, m, hl, hm, hlm, rfl⟩ := h
  have pos : l ≠ 0 := by
    rintro rfl
    rw [zero_add] at hlm
    subst hlm
    simp only [zero_smul, one_smul, zero_add] at hf
    exact hf hy
  obtain ⟨a, b, -, -, hab, rfl⟩ := hy
  rename_i q
  rw [Submodule.mem_span_pair]
  refine ⟨-(m * a) / l, -(m * b) / l, ?_⟩
  obtain rfl : b = 1 - a := by linarith
  obtain rfl : m = 1 - l := by linarith
  have : l • l⁻¹ • (1 : ℝ) = 1 := by simp [pos]
  apply smul_right_injective _ pos
  simp only [smul_add, smul_smul, mul_div_cancel₀ _ pos]
  module

/-- Step 2 for a finite family of segments from `u i` to `v i` that contain no point of `F`. -/
theorem choose_point (hn : 3 ≤ n) {F : Set (E n)} (hF : F.Finite) (N : ℕ) (u v : ℕ → E n)
    (h : ∀ k < N, ∀ f ∈ F, f ∉ segment ℝ (u k) (v k)) :
    ∃ q, ∀ k < N, ∀ f ∈ F, f ∉ triangle q (u k) (v k) := by
  have bad (k : ℕ) (f : E n) :
      {t | curve n t - f ∈ Submodule.span ℝ ({u k - f, v k - f} : Set (E n))}.Finite := by
    set W := Submodule.span ℝ ({u k - f, v k - f} : Set (E n))
    have dim : Module.finrank ℝ W ≤ 2 := by
      apply (finrank_span_le_ncard _ (Set.toFinite _)).trans
      simpa using ncard_insert_le (u k - f) {v k - f}
    have lt : W < ⊤ := lt_top_iff_ne_top.2 fun e => by
      rw [e, finrank_top, finrank_euclideanSpace_fin] at dim
      omega
    obtain ⟨φ, hφ, le⟩ := W.exists_le_ker_of_lt_top lt
    refine (finite_zeros φ (φ f) hφ).subset fun t ht => ?_
    have := le ht
    rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
  have all : (⋃ k ∈ Finset.range N, ⋃ f ∈ F,
      {t | curve n t - f ∈ Submodule.span ℝ ({u k - f, v k - f} : Set (E n))}).Finite :=
    (Finset.range N).finite_toSet.biUnion fun k _ => hF.biUnion fun f _ => bad k f
  obtain ⟨t, ht⟩ := all.exists_notMem
  refine ⟨curve n t, fun k hk f hf hin => ht ?_⟩
  simp only [mem_iUnion]
  exact ⟨k, Finset.mem_range.2 hk, f, hf, in_plane hin (h k hk f hf)⟩

/-- The segments of a polygon in `U` contain no point of `F`. -/
theorem sides {F : Set (E n)} {P : I → E n} {N : ℕ} {u : ℕ → E n} (hP : Polygon P N u)
    (hU : ∀ s, P s ∈ Fᶜ) : ∀ k < N, ∀ f ∈ F, f ∉ segment ℝ (u k) (u (k + 1)) := by
  rintro k hk f hf ⟨a, b, ha, hb, hab, rfl⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hP.1
  have hk' : ((k : ℝ) + 1) ≤ N := by exact_mod_cast hk
  let s : I := ⟨(k + b) / N, by positivity, by rw [div_le_one hN']; linarith⟩
  have e : (N : ℝ) * s - k = b := by simp only [s]; field_simp; ring
  have := hP.2 k hk s (by simp only [s]; gcongr; linarith) (by simp only [s]; gcongr; linarith)
  rw [e, show 1 - b = a by linarith] at this
  exact hU s (this ▸ hf)

/-- Step 2: the point `q` for a polygon in `U`. -/
theorem partB (hn : 3 ≤ n) {F : Set (E n)} (hF : F.Finite) {P : I → E n} {N : ℕ} {u : ℕ → E n}
    (hP : Polygon P N u) (hU : ∀ s, P s ∈ Fᶜ) :
    ∃ q, ∀ k < N, ∀ f ∈ F, f ∉ triangle q (u k) (u (k + 1)) :=
  choose_point hn hF N u (fun k => u (k + 1)) (sides hP hU)

/-! ### Step 3 -/

/-- The loop `s ↦ e(s)` in the circle. -/
def once : Path (1 : Circle) 1 := ⟨⟨Degree.lap, Degree.clap⟩, Degree.lap0, Degree.lap1⟩

/-- A loop in a space, as a map of the circle. If this map is homotopic to a constant map, then the
loop is homotopic to a constant loop. -/
theorem contract {X : Type} [TopologicalSpace X] {a : X} (P : Path a a) (f : C(Circle, X))
    (hf : ∀ s, f (Degree.lap s) = P s) (q : X)
    (H : Deformation f (ContinuousMap.const Circle q)) : P.Homotopic (Path.refl a) := by
  -- the class of `P` is sent to the neutral element by an isomorphism
  have h := moves H 1 (cls once)
  have h1 : FundamentalGroup.map (ContinuousMap.const Circle q) 1 (cls once) = 1 := rfl
  rw [h1] at h
  have h2 : FundamentalGroup.map f 1 (cls once) = 1 :=
    (BasePoint.transport (track H 1)).injective (h.symm.trans (map_one _).symm)
  have h3 : (once.map f.continuous).Homotopic (Path.refl (f 1)) := cls_eq.1 h2
  have base : a = f 1 := by
    have := hf 0
    rw [Degree.lap0, P.source] at this
    exact this.symm
  obtain ⟨K⟩ := h3
  refine ⟨{ toFun := K
            continuous_toFun := K.continuous
            map_zero_left := fun s => (K.apply_zero s).trans (hf s)
            map_one_left := fun s => (K.apply_one s).trans base.symm
            prop' := ?_ }⟩
  rintro t s (rfl | rfl)
  · exact (K.source t).trans (base.symm.trans P.source.symm)
  · exact (K.target t).trans (base.symm.trans P.target.symm)

/-- The segments from the points of a side to `q` lie in the triangle. -/
theorem in_triangle {q u v : E n} {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 - t) • (a • u + b • v) + t • q ∈ triangle q u v := by
  have c := convex_convexHull ℝ ({q, u, v} : Set (E n))
  have m : ∀ x ∈ ({q, u, v} : Set (E n)), x ∈ triangle q u v := fun _ h => subset_convexHull ℝ _ h
  exact c (c (m u (by simp)) (m v (by simp)) ha hb hab) (m q (by simp)) (sub_nonneg.2 h1) h0
    (by ring)

theorem polygon_contracts (hn : 3 ≤ n) {F : Set (E n)} (hF : F.Finite)
    {a : (Fᶜ : Set (E n))} (P : Path a a) {N : ℕ} {u : ℕ → E n}
    (hP : Polygon (fun s => (P s : E n)) N u) : P.Homotopic (Path.refl a) := by
  obtain ⟨q, hq⟩ := partB hn hF hP fun s => (P s).2
  obtain ⟨f, hf⟩ := Degree.descend Degree.lap Degree.clap Degree.onto P P.continuous
    (Degree.ends _ (P.target.trans P.source.symm))
  have stay (z : Circle) (t : I) : (1 - (t : ℝ)) • (f z : E n) + (t : ℝ) • q ∈ Fᶜ := by
    obtain ⟨s, rfl⟩ := Degree.onto z
    obtain ⟨k, hk, h0, h1⟩ := interval hP.1 s
    obtain ⟨g0, g1⟩ := scaled hP.1 h0 h1
    have h := hP.2 k hk s h0 h1
    dsimp only at h
    rw [hf, h]
    exact fun h => hq k hk _ h (in_triangle (by linarith) (by linarith) (by ring) t.2.1 t.2.2)
  have hqU : q ∈ Fᶜ := by simpa using stay 1 1
  refine contract P f hf ⟨q, hqU⟩ ⟨⟨fun z => ⟨_, stay z.1 z.2⟩, ?_⟩, fun z => ?_, fun z => ?_⟩
  · exact Continuous.subtype_mk (by fun_prop) _
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)

/-- Step 3: `U` is simply connected. For the path from `u` to `v` over `q` the point `q` of the
curve lies on none of the lines through a point of `F` and one of the points `u`, `v`. This is Step 2
for the two segments that consist of `u` alone and of `v` alone. -/
theorem partC (hn : 3 ≤ n) {F : Set (E n)} (hF : F.Finite) : Simply (Fᶜ : Set (E n)) := by
  constructor
  · intro x y
    let w (k : ℕ) : E n := if k = 0 then x else y
    have hw (k : ℕ) : w k ∈ Fᶜ := by
      dsimp only [w]; split_ifs
      · exact x.2
      · exact y.2
    obtain ⟨q, hq⟩ := choose_point hn hF 2 w w (fun k _ f hf h => by
      rw [segment_same, mem_singleton_iff] at h
      exact hw k (h ▸ hf))
    have stay (k : ℕ) (hk : k < 2) (t : I) : (1 - (t : ℝ)) • w k + (t : ℝ) • q ∈ Fᶜ := fun h =>
      hq k hk _ h (by
        simpa using in_triangle (q := q) (u := w k) (v := w k) zero_le_one le_rfl (add_zero 1)
          t.2.1 t.2.2)
    have hqU : q ∈ Fᶜ := by simpa using stay 0 two_pos 1
    have go (k : ℕ) (hk : k < 2) : Joined (⟨w k, hw k⟩ : (Fᶜ : Set (E n))) ⟨q, hqU⟩ :=
      ⟨⟨⟨fun t => ⟨_, stay k hk t⟩, Continuous.subtype_mk (by fun_prop) _⟩,
        Subtype.ext (by simp), Subtype.ext (by simp)⟩⟩
    exact (go 0 two_pos).trans (go 1 one_lt_two).symm
  · refine fun b => ⟨fun x y => ?_⟩
    have one (x : FundamentalGroup (Fᶜ : Set (E n)) b) : x = cls (Path.refl b) := by
      obtain ⟨α, rfl⟩ := cls_surjective x
      obtain ⟨P, h, N, u, hP⟩ := partA hF α
      exact cls_eq.2 (h.trans (polygon_contracts hn hF P hP))
    rw [one x, one y]

/-! ### The plane without `0` -/

/-- The loop `s ↦ e(s)` in the plane without `0`. -/
def ring : C(I, ({0}ᶜ : Set (E 2))) :=
  ⟨fun s => ⟨WithLp.toLp 2 ![(Lifting.e s : ℂ).re, (Lifting.e s : ℂ).im], by
    intro h
    apply (Lifting.e s).coe_ne_zero
    have h := (WithLp.toLp_eq_zero (p := 2)).1 (mem_singleton_iff.1 h)
    exact Complex.ext (congrFun h 0) (congrFun h 1)⟩, by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop⟩

/-- The direction of a point of the plane. -/
def direction : C(({0}ᶜ : Set (E 2)), Circle) :=
  ⟨fun x => BorsukUlam.direction ⟨x.1 0, x.1 1⟩ (fun h => x.2 (by
    ext i; fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h)), by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    have hc : Continuous fun x : ({0}ᶜ : Set (E 2)) => (⟨x.1 0, x.1 1⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        ((h0.prodMk h1).comp continuous_subtypeVal)
    refine Continuous.subtype_mk (hc.div (by fun_prop) fun x h => ?_) _
    have h := norm_eq_zero.1 (Complex.ofReal_eq_zero.1 h)
    apply x.2
    ext i; fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h⟩

theorem direction_ring (s : I) : direction (ring s) = Lifting.e s := by
  apply Subtype.ext
  change (Lifting.e s : ℂ) / (‖(Lifting.e s : ℂ)‖ : ℂ) = _
  rw [Circle.norm_coe]; simp

/-- For `n = 2` the loop `s ↦ e(s)` around `0` cannot be contracted. -/
theorem plane {a : ({0}ᶜ : Set (E 2))} (α : Path a a) (hα : ∀ s, α s = ring s) :
    ¬ α.Homotopic (Path.refl a) := by
  intro h
  have h := CircleIntegers.step1 _ _ (h.map direction)
  have d1 := CircleIntegers.deg_eq (α.map direction.continuous) (a := fun s => (s : ℝ))
    (by fun_prop) (fun s => ((congrArg direction (hα s)).trans (direction_ring s)).symm)
  have d0 := CircleIntegers.deg_eq ((Path.refl a).map direction.continuous)
    (a := fun _ => Lifting.ell (direction a)) (by fun_prop) (fun s => Lifting.sectionE _)
  rw [h, ← d0] at d1
  norm_num at d1

/-- For `n = 2` there may be no point `q`: here is a triangle around `0`. -/
theorem no_point : ∃ u : ℕ → E 2, u 3 = u 0 ∧ (∀ k < 3, (0 : E 2) ∉ segment ℝ (u k) (u (k + 1))) ∧
    ∀ q, ∃ k < 3, (0 : E 2) ∈ triangle q (u k) (u (k + 1)) := by
  let A : E 2 := !₂[1, 0]
  let B : E 2 := !₂[0, 1]
  let C : E 2 := !₂[-1, -1]
  let u (k : ℕ) : E 2 := if k % 3 = 0 then A else if k % 3 = 1 then B else C
  refine ⟨u, rfl, ?_, fun q => ?_⟩
  · rintro k hk ⟨a, b, ha, hb, hab, h⟩
    have h0 := congrArg (fun x : E 2 => x 0) h
    have h1 := congrArg (fun x : E 2 => x 1) h
    interval_cases k <;> simp [u, A, B, C] at h0 h1 <;> linarith
  · -- `0` is a mean of `q`, `x`, `y` if `q + a x + b y = 0` with `a, b ≥ 0`
    have mean (x y : E 2) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : q + (a • x + b • y) = 0) :
        (0 : E 2) ∈ triangle q x y := by
      have c := (convex_convexHull ℝ ({q, x, y} : Set (E 2))).sum_mem (t := Finset.univ)
        (w := ![1 / (1 + a + b), a / (1 + a + b), b / (1 + a + b)]) (z := ![q, x, y])
        (by intro i _; fin_cases i <;> simp <;> positivity)
        (by simp [Fin.sum_univ_three]; field_simp)
        (by intro i _; fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
      convert c using 1
      simp only [Fin.sum_univ_three, Matrix.cons_val]
      have : (1 / (1 + a + b)) • (q + (a • x + b • y)) = 0 := by rw [h, smul_zero]
      rw [← this]
      simp only [smul_add, smul_smul, add_assoc]
      congr 2 <;> ring_nf
    by_cases h : q 0 ≤ 0 ∧ q 1 ≤ 0
    · refine ⟨0, by norm_num, mean _ _ (-q 0) (-q 1) (by linarith) (by linarith) ?_⟩
      ext i; fin_cases i <;> simp [u, A, B]
    · rcases le_total (q 0) (q 1) with h' | h'
      · have : 0 < q 1 := by by_contra! k; exact h ⟨h'.trans k, k⟩
        refine ⟨2, by norm_num, mean _ _ (q 1) (q 1 - q 0) this.le (by linarith) ?_⟩
        ext i; fin_cases i <;> simp [u, A, C]; ring
      · have : 0 < q 0 := by by_contra! k; exact h ⟨k, h'.trans k⟩
        refine ⟨1, by norm_num, mean _ _ (q 0 - q 1) (q 0) (by linarith) this.le ?_⟩
        ext i; fin_cases i <;> simp [u, B, C]; ring

/-- Certifies `x.top.turns.flies.solution`, parts (a), (b) and (c), and what happens for `n = 2`. -/
theorem flies :
    (∀ n, 3 ≤ n → ∀ F : Set (EuclideanSpace ℝ (Fin n)), F.Finite →
      -- (a)
      (∀ (a : (Fᶜ : Set (E n))) (α : Path a a),
        ∃ P : Path a a, α.Homotopic P ∧ ∃ N u, Polygon (fun s => (P s : E n)) N u) ∧
      -- (b)
      (∀ (a : (Fᶜ : Set (E n))) (P : Path a a) (N : ℕ) (u : ℕ → E n),
        Polygon (fun s => (P s : E n)) N u →
          ∃ q, ∀ k < N, ∀ f ∈ F, f ∉ convexHull ℝ {q, u k, u (k + 1)}) ∧
      -- (c)
      Simply (Fᶜ : Set (E n))) ∧
    -- for `n = 2` and `F = {0}` there may be no `q`, and the loop `e` cannot be contracted
    (∃ u : ℕ → E 2, u 3 = u 0 ∧ (∀ k < 3, (0 : E 2) ∉ segment ℝ (u k) (u (k + 1))) ∧
      ∀ q, ∃ k < 3, (0 : E 2) ∈ convexHull ℝ {q, u k, u (k + 1)}) ∧
    ∃ (a : ({0}ᶜ : Set (E 2))) (α : Path a a),
      (∀ s : I, (α s : E 2) =
        !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)]) ∧
      ¬ α.Homotopic (Path.refl a) := by
  refine ⟨fun n hn F hF => ⟨fun a α => partA hF α,
    fun a P N u hP => partB hn hF hP fun s => (P s).2, partC hn hF⟩, no_point, ring 0,
    ⟨ring, rfl, ?_⟩, fun s => ?_, plane _ fun _ => rfl⟩
  · apply Subtype.ext; simp [ring]
  · change (ring s : E 2) = _
    have h : 2 * Real.pi * (s : ℝ) = s * (2 * Real.pi) := mul_comm _ _
    rw [h, ← Complex.exp_ofReal_mul_I_re, ← Complex.exp_ofReal_mul_I_im]
    rfl

end Arche.Lessons.Next.N4Turns.Flies

