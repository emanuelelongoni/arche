import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! Steps 1 and 2 of top.surfaces.van-kampen.proof: values of paths in a group.

`Val X G` is a rule that gives each path in `X` a value in the group `G`, such that homotopic paths have
the same value and the value of `γγ'` is the product. If such rules are given on the parts of an open cover
and agree on the paths that lie in two parts, then there is exactly one rule on `X` that extends them
(`glue`, `ext_cover`). A path is divided into `N` equal parts, each of which lies in one part of the cover,
and a homotopy into `N²` small squares. Two divisions have the common refinement with `NM` parts. -/

open Set unitInterval
namespace Arche.Lessons.SurfaceWords.PathValues

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]

/-- Values of paths: homotopic paths have the same value, and `γγ'` has the value `v(γ)v(γ')`. -/
structure Val (X G : Type*) [TopologicalSpace X] [Group G] where
  val : ∀ {y z : X}, Path y z → G
  homotopic : ∀ {y z : X} {p q : Path y z}, p.Homotopic q → val p = val q
  trans : ∀ {y z w : X} (p : Path y z) (q : Path z w), val (p.trans q) = val p * val q

namespace Val

lemma congr (Φ : Val X G) {y z y' z' : X} {p : Path y z} {q : Path y' z'} (h : ∀ t, p t = q t) :
    Φ.val p = Φ.val q := by
  obtain rfl : y = y' := by rw [← p.source, h, q.source]
  obtain rfl : z = z' := by rw [← p.target, h, q.target]
  rw [Path.ext (funext h)]

lemma refl (Φ : Val X G) (y : X) : Φ.val (Path.refl y) = 1 := by
  have := Φ.trans (Path.refl y) (Path.refl y)
  rwa [Path.refl_trans_refl, left_eq_mul] at this

lemma const (Φ : Val X G) {y z : X} (p : Path y z) (w : X) (h : ∀ t, p t = w) : Φ.val p = 1 := by
  rw [Φ.congr (q := Path.refl w) h, Φ.refl]

lemma symm (Φ : Val X G) {y z : X} (p : Path y z) : Φ.val p.symm = (Φ.val p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← Φ.trans, ← Φ.refl z]
  exact Φ.homotopic ⟨(Path.Homotopy.reflSymmTrans p).symm⟩

/-- Values of the paths in `Y` by a continuous map to `X`. -/
def comap (Φ : Val X G) (f : C(Y, X)) : Val Y G where
  val p := Φ.val (p.map f.continuous)
  homotopic h := Φ.homotopic (h.map f)
  trans p q := by rw [Path.map_trans, Φ.trans]

lemma ext {Φ Ψ : Val X G} (h : ∀ {y z : X} (p : Path y z), Φ.val p = Ψ.val p) : Φ = Ψ := by
  cases Φ; cases Ψ; congr; funext y z p; exact h p

end Val

/-- A path that lies in `U`, as a path of the subspace. -/
def into {U : Set X} (f : C(I, X)) (h : ∀ t, f t ∈ U) : Path (⟨f 0, h 0⟩ : U) ⟨f 1, h 1⟩ where
  toFun t := ⟨f t, h t⟩
  source' := rfl
  target' := rfl

section Cover
variable {ι : Type*} {U : ι → Set X} (Φ : ∀ i, Val (U i) G)

/-- The rules agree on the paths that lie in two parts. -/
def Agree : Prop := ∀ i j (f : C(I, X)) (hi : ∀ t, f t ∈ U i) (hj : ∀ t, f t ∈ U j),
  (Φ i).val (into f hi) = (Φ j).val (into f hj)

open Classical in
/-- The value of a path that lies in one part. -/
noncomputable def loc (f : C(I, X)) : G :=
  if h : ∃ i, ∀ t, f t ∈ U i then (Φ h.choose).val (into f h.choose_spec) else 1

variable {Φ}

lemma loc_eq (ag : Agree Φ) {f : C(I, X)} {i : ι} (h : ∀ t, f t ∈ U i) :
    loc Φ f = (Φ i).val (into f h) := by
  have e : ∃ i, ∀ t, f t ∈ U i := ⟨i, h⟩
  rw [loc, dite_eq_left e]; exact ag _ _ _ _ _

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]

/-- The image of the segment from `a` to `b`. -/
def seg (τ : C(E, X)) (a b : E) : C(I, X) := ⟨fun t => τ (a + (t : ℝ) • (b - a)), by fun_prop⟩

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma line_mem {S : Set E} (cv : Convex ℝ S) {a b : E} (ha : a ∈ S) (hb : b ∈ S) (t : I) :
    a + (t : ℝ) • (b - a) ∈ S := by
  have := cv ha hb (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
  convert this using 1; module

/-- In a convex set that is mapped into one part, the way over `b` has the same value as the direct way. -/
lemma tri (ag : Agree Φ) (τ : C(E, X)) {S : Set E} (cv : Convex ℝ S) {i : ι} (hS : ∀ e ∈ S, τ e ∈ U i)
    {a b c : E} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    loc Φ (seg τ a b) * loc Φ (seg τ b c) = loc Φ (seg τ a c) := by
  have mem {a b : E} (ha : a ∈ S) (hb : b ∈ S) (t : I) : seg τ a b t ∈ U i := hS _ (line_mem cv ha hb t)
  let F : C(S, U i) := ⟨fun e => ⟨τ e, hS e e.2⟩, by fun_prop⟩
  let l {a b : E} (ha : a ∈ S) (hb : b ∈ S) : Path (⟨a, ha⟩ : S) ⟨b, hb⟩ :=
    ⟨⟨fun t => ⟨_, line_mem cv ha hb t⟩, by fun_prop⟩, by simp, by simp⟩
  have key {a b : E} (ha : a ∈ S) (hb : b ∈ S) :
      loc Φ (seg τ a b) = (Φ i).val ((l ha hb).map F.continuous) := by
    rw [loc_eq ag (mem ha hb)]; exact (Φ i).congr fun t => rfl
  rw [key ha hb, key hb hc, key ha hc, ← (Φ i).trans, ← Path.map_trans]
  have := cv.contractibleSpace ⟨a, ha⟩
  exact (Φ i).homotopic ((SimplyConnectedSpace.paths_homotopic _ _).map F)

/-- The product of the values along the points `p 0, …, p n`. -/
noncomputable def cut (Φ : ∀ i, Val (U i) G) (τ : C(E, X)) (p : ℕ → E) (n : ℕ) : G :=
  ((List.range n).map fun i => loc Φ (seg τ (p i) (p (i + 1)))).prod

lemma cut_zero (τ : C(E, X)) (p : ℕ → E) : cut Φ τ p 0 = 1 := rfl

lemma cut_succ (τ : C(E, X)) (p : ℕ → E) (n : ℕ) :
    cut Φ τ p (n + 1) = cut Φ τ p n * loc Φ (seg τ (p n) (p (n + 1))) := by
  simp [cut, List.range_succ]

lemma cut_add (τ : C(E, X)) (p : ℕ → E) (n m : ℕ) :
    cut Φ τ p (n + m) = cut Φ τ p n * cut Φ τ (fun i => p (n + i)) m := by
  induction m with
  | zero => simp [cut_zero]
  | succ m ih => rw [← add_assoc, cut_succ, cut_succ, ih, mul_assoc]; rfl

/-- Within one part all divisions give the same value. -/
lemma cut_part (ag : Agree Φ) (τ : C(E, X)) {S : Set E} (cv : Convex ℝ S) {i : ι}
    (hS : ∀ e ∈ S, τ e ∈ U i) (p : ℕ → E) (n : ℕ) (hp : ∀ j ≤ n, p j ∈ S) :
    cut Φ τ p n = loc Φ (seg τ (p 0) (p n)) := by
  induction n with
  | zero =>
    have := tri ag τ cv hS (hp 0 le_rfl) (hp 0 le_rfl) (hp 0 le_rfl)
    rw [mul_eq_right] at this
    rw [cut_zero, this]
  | succ n ih =>
    rw [cut_succ, ih fun j hj => hp j (by omega)]
    exact tri ag τ cv hS (hp 0 (by omega)) (hp n (by omega)) (hp _ le_rfl)

/-- A finer division gives the same product. -/
lemma cut_finer (ag : Agree Φ) (τ : C(E, X)) (p : ℕ → E) (N m : ℕ)
    (h : ∀ i < N, ∃ (k : ι) (S : Set E), Convex ℝ S ∧ (∀ e ∈ S, τ e ∈ U k) ∧ ∀ j ≤ m, p (i * m + j) ∈ S) :
    cut Φ τ p (N * m) = cut Φ τ (fun i => p (i * m)) N := by
  induction N with
  | zero => simp [cut_zero]
  | succ N ih =>
    obtain ⟨k, S, cv, hS, hp⟩ := h N (by omega)
    rw [Nat.succ_mul, cut_add, ih fun i hi => h i (by omega), cut_succ, cut_part ag τ cv hS _ m hp]
    simp only [Nat.succ_mul, add_zero]

/-- Each of the `N` equal parts of the unit interval is mapped into one part of the cover. -/
def Fine (U : ι → Set X) (τ : C(ℝ, X)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ i < N, ∃ k, ∀ t ∈ Icc (i / N : ℝ) ((i + 1) / N), τ t ∈ U k

/-- The value from the division into `N` equal parts. -/
noncomputable def value (Φ : ∀ i, Val (U i) G) (τ : C(ℝ, X)) (N : ℕ) : G :=
  cut Φ τ (fun i => (i / N : ℝ)) N

lemma sub_mem {N m i j : ℕ} (hN : 0 < N) (hm : 0 < m) (hj : j ≤ m) :
    (((i * m + j : ℕ) : ℝ) / ((N * m : ℕ) : ℝ)) ∈ Icc (i / N : ℝ) ((i + 1) / N) := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  have : (0 : ℝ) < m := by exact_mod_cast hm
  have : (j : ℝ) ≤ m := by exact_mod_cast hj
  push_cast
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (Nat.cast_nonneg (α := ℝ) N)]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) N)]

lemma Fine.mul {τ : C(ℝ, X)} {N m : ℕ} (h : Fine U τ N) (hm : 0 < m) : Fine U τ (N * m) := by
  refine ⟨Nat.mul_pos h.1 hm, fun i hi => ?_⟩
  obtain ⟨k, hk⟩ := h.2 (i / m) (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
  refine ⟨k, fun t ht => hk t ?_⟩
  have e : i / m * m + i % m = i := Nat.div_add_mod' i m
  have l := Nat.mod_lt i hm
  have a := sub_mem (i := i / m) (j := i % m) h.1 hm l.le
  have b := sub_mem (i := i / m) (j := i % m + 1) h.1 hm l
  rw [e] at a
  rw [← add_assoc, e] at b
  exact ⟨a.1.trans ht.1, (by exact_mod_cast ht.2 : t ≤ _).trans b.2⟩

lemma value_finer (ag : Agree Φ) {τ : C(ℝ, X)} {N m : ℕ} (h : Fine U τ N) (hm : 0 < m) :
    value Φ τ (N * m) = value Φ τ N := by
  unfold value
  rw [cut_finer ag τ _ N m]
  · congr 1; funext i
    have : (m : ℝ) ≠ 0 := by positivity
    push_cast; rw [mul_div_mul_right _ _ this]
  · intro i hi
    obtain ⟨k, hk⟩ := h.2 i hi
    exact ⟨k, _, convex_Icc _ _, hk, fun j hj => sub_mem h.1 hm hj⟩

/-- Two divisions have a common refinement. -/
lemma value_eq (ag : Agree Φ) {τ : C(ℝ, X)} {N M : ℕ} (h : Fine U τ N) (k : Fine U τ M) :
    value Φ τ N = value Φ τ M := by
  rw [← value_finer ag h k.1, ← value_finer ag k h.1, mul_comm]

/-- The unit square can be divided into small squares that are mapped into one part each. -/
lemma exists_squares (o : ∀ i, IsOpen (U i)) (all : ∀ x, ∃ i, x ∈ U i) (τ : C(ℝ × ℝ, X)) :
    ∃ N : ℕ, 0 < N ∧ ∀ i < N, ∀ j < N, ∃ k, ∀ s ∈ Icc (i / N : ℝ) ((i + 1) / N),
      ∀ t ∈ Icc (j / N : ℝ) ((j + 1) / N), τ (s, t) ∈ U k := by
  obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (fun i => (o i).preimage τ.continuous)
    fun e _ => mem_iUnion.mpr (all (τ e))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt δ0
  have n0 : (0 : ℝ) < n + 1 := by positivity
  have e : 1 / ((n : ℝ) + 1) = 1 / ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
  have mem {i : ℕ} (hi : i < n + 1) : (i / (n + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]; exact_mod_cast hi.le
  have near {i : ℕ} {s : ℝ} (hs : s ∈ Icc (i / (n + 1 : ℕ) : ℝ) ((i + 1) / (n + 1 : ℕ))) :
      dist s (i / (n + 1 : ℕ)) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
    have := hs.2; rw [add_div] at this
    linarith [e ▸ hn]
  refine ⟨n + 1, by omega, fun i hi j hj => ?_⟩
  obtain ⟨k, hk⟩ := hδ (i / (n + 1 : ℕ), j / (n + 1 : ℕ)) ⟨mem hi, mem hj⟩
  exact ⟨k, fun s hs t ht => hk (max_lt (near hs) (near ht))⟩

lemma exists_fine (o : ∀ i, IsOpen (U i)) (all : ∀ x, ∃ i, x ∈ U i) (τ : C(ℝ, X)) :
    ∃ N, Fine U τ N := by
  obtain ⟨N, h0, h⟩ := exists_squares o all (τ.comp ⟨Prod.snd, continuous_snd⟩)
  refine ⟨N, h0, fun i hi => ?_⟩
  obtain ⟨k, hk⟩ := h 0 h0 i hi
  exact ⟨k, hk _ (left_mem_Icc.mpr (by gcongr; linarith))⟩

lemma loc_const (ag : Agree Φ) (all : ∀ x, ∃ i, x ∈ U i) (f : C(I, X)) (w : X) (h : ∀ t, f t = w) :
    loc Φ f = 1 := by
  obtain ⟨i, hi⟩ := all w
  rw [loc_eq ag fun t => (h t).symm ▸ hi]
  exact (Φ i).const _ ⟨w, hi⟩ fun t => Subtype.ext (h t)

/-- Step 2: homotopic paths have the same value. The square is passed row by row. -/
lemma value_homotopic (ag : Agree Φ) (all : ∀ x, ∃ i, x ∈ U i) (τ : C(ℝ × ℝ, X)) {N : ℕ}
    (h0 : 0 < N) (h : ∀ i < N, ∀ j < N, ∃ k, ∀ s ∈ Icc (i / N : ℝ) ((i + 1) / N),
      ∀ t ∈ Icc (j / N : ℝ) ((j + 1) / N), τ (s, t) ∈ U k)
    {y z : X} (hy : ∀ s ∈ Icc (0 : ℝ) 1, τ (s, 0) = y) (hz : ∀ s ∈ Icc (0 : ℝ) 1, τ (s, 1) = z) :
    cut Φ τ (fun j => ((0 : ℝ), (j / N : ℝ))) N = cut Φ τ (fun j => ((1 : ℝ), (j / N : ℝ))) N := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast h0
  let v (i j : ℕ) := loc Φ (seg τ ((i / N : ℝ), (j / N : ℝ)) (((i + 1 : ℕ) / N : ℝ), (j / N : ℝ)))
  let row (i n : ℕ) := cut Φ τ (fun j => ((i / N : ℝ), (j / N : ℝ))) n
  have unit {i : ℕ} (hi : i < N) (t : I) :
      (i / N : ℝ) + (t : ℝ) * (((i + 1 : ℕ) : ℝ) / N - i / N) ∈ Icc (0 : ℝ) 1 := by
    have a : (i / N : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
      rw [div_le_one N0]; exact_mod_cast hi.le⟩
    have b : (((i + 1 : ℕ) : ℝ) / N) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
      rw [div_le_one N0]; exact_mod_cast hi⟩
    exact line_mem (convex_Icc (0 : ℝ) 1) a b t
  have v0 {i : ℕ} (hi : i < N) : v i 0 = 1 := by
    refine loc_const ag all _ y fun t => ?_
    refine Eq.trans ?_ (hy _ (unit hi t))
    simp [seg]
  have v1 {i : ℕ} (hi : i < N) : v i N = 1 := by
    refine loc_const ag all _ z fun t => ?_
    refine Eq.trans ?_ (hz _ (unit hi t))
    simp [seg, h0.ne']
  -- one small square after the other
  have square {i : ℕ} (hi : i < N) : ∀ n ≤ N, row i n * v i n = v i 0 * row (i + 1) n := by
    intro n hn
    induction n with
    | zero => simp [row, cut_zero]
    | succ n ih =>
      obtain ⟨k, hk⟩ := h i hi n (by omega)
      let S : Set (ℝ × ℝ) := Icc (i / N : ℝ) ((i + 1) / N) ×ˢ Icc (n / N : ℝ) ((n + 1) / N)
      have cv : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
      have l (i : ℕ) : (i / N : ℝ) ∈ Icc (i / N : ℝ) ((i + 1) / N) :=
        left_mem_Icc.mpr (by gcongr; linarith)
      have r (i : ℕ) : (((i + 1 : ℕ) : ℝ) / N) ∈ Icc (i / N : ℝ) ((i + 1) / N) := by
        push_cast; exact right_mem_Icc.mpr (by gcongr; linarith)
      have hS : ∀ e ∈ S, τ e ∈ U k := fun e he => hk _ he.1 _ he.2
      have t1 := tri ag τ cv hS (a := (_, _)) (b := (_, _)) (c := (_, _)) ⟨l i, l n⟩ ⟨l i, r n⟩ ⟨r i, r n⟩
      have t2 := tri ag τ cv hS (a := (_, _)) (b := (_, _)) (c := (_, _)) ⟨l i, l n⟩ ⟨r i, l n⟩ ⟨r i, r n⟩
      have ih := ih (by omega)
      change cut Φ τ _ (n + 1) * _ = _ * cut Φ τ _ (n + 1)
      rw [cut_succ, cut_succ, mul_assoc]
      refine (congrArg (_ * ·) (t1.trans t2.symm)).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      exact congrArg (· * _) ih
  have rows : ∀ i ≤ N, row 0 N = row i N := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have := square (i := i) (by omega) N le_rfl
      rw [v0 (by omega), v1 (by omega), mul_one, one_mul] at this
      rw [ih (by omega), this]
  have := rows N le_rfl
  simpa [row, h0.ne'] using this

/-- Steps 1 and 2: the rules on the parts of an open cover come from a rule on the whole space. -/
theorem glue (o : ∀ i, IsOpen (U i)) (all : ∀ x, ∃ i, x ∈ U i) (ag : Agree Φ) :
    ∃ Ψ : Val X G, ∀ i (f : C(I, X)) (h : ∀ t, f t ∈ U i),
      Ψ.val (⟨f, rfl, rfl⟩ : Path (f 0) (f 1)) = (Φ i).val (into f h) := by
  choose N hN using exists_fine (X := X) o all
  have key {y z : X} (p : Path y z) {M : ℕ} (h : Fine U p.extend M) :
      value Φ p.extend (N p.extend) = value Φ p.extend M := value_eq ag (hN _) h
  refine ⟨⟨fun p => value Φ p.extend (N p.extend), ?_, ?_⟩, ?_⟩
  · rintro y z p q ⟨H⟩
    let τ : C(ℝ × ℝ, X) := ⟨fun e => H (projIcc 0 1 zero_le_one e.1, projIcc 0 1 zero_le_one e.2),
      by fun_prop⟩
    obtain ⟨M, M0, h⟩ := exists_squares o all τ
    have M' : (0 : ℝ) < M := by exact_mod_cast M0
    have e0 (t : ℝ) : τ (0, t) = p.extend t := by simp [τ, Path.extend, IccExtend]
    have e1 (t : ℝ) : τ (1, t) = q.extend t := by simp [τ, Path.extend, IccExtend]
    have k0 : Fine U p.extend M := ⟨M0, fun j hj => by
      obtain ⟨k, hk⟩ := h 0 M0 j hj
      exact ⟨k, fun t ht => e0 t ▸ hk 0 (by simp) t ht⟩⟩
    have k1 : Fine U q.extend M := ⟨M0, fun j hj => by
      obtain ⟨k, hk⟩ := h (M - 1) (by omega) j hj
      refine ⟨k, fun t ht => e1 t ▸ hk 1 ?_ t ht⟩
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel, div_self M'.ne', mem_Icc]
      exact ⟨by rw [div_le_one M']; linarith, le_rfl⟩⟩
    have := value_homotopic ag all τ M0 h (y := y) (z := z) (fun s hs => by simp [τ])
      (fun s hs => by simp [τ])
    change value Φ _ _ = value Φ _ _
    rw [key p k0, key q k1]
    convert this using 1
    · unfold value cut; congr 1
      refine List.map_congr_left fun i _ => congrArg _ (ContinuousMap.ext fun t => ?_)
      refine (e0 _).symm.trans ?_
      simp [seg]
    · unfold value cut; congr 1
      refine List.map_congr_left fun i _ => congrArg _ (ContinuousMap.ext fun t => ?_)
      refine (e1 _).symm.trans ?_
      simp [seg]
  · intro y z w p q
    obtain ⟨M, hM⟩ : ∃ M, M = N p.extend * N q.extend := ⟨_, rfl⟩
    have hp : Fine U p.extend M := hM ▸ (hN _).mul (hN _).1
    have hq : Fine U q.extend M := by rw [hM, mul_comm]; exact (hN _).mul (hN _).1
    have M' : (0 : ℝ) < M := by exact_mod_cast hp.1
    have l (t : ℝ) (ht : t ≤ 1 / 2) : (p.trans q).extend t = p.extend (2 * t) :=
      Path.extend_trans_of_le_half _ _ ht
    have r (t : ℝ) (ht : 1 / 2 ≤ t) : (p.trans q).extend t = q.extend (2 * t - 1) :=
      Path.extend_trans_of_half_le _ _ ht
    have two (i : ℕ) : 2 * ((i : ℝ) / ((M + M : ℕ) : ℝ)) = i / M := by push_cast; field_simp; ring
    have half {i : ℕ} (hi : i ≤ M) : (i : ℝ) / ((M + M : ℕ) : ℝ) ≤ 1 / 2 := by
      have := two i; have : (i / M : ℝ) ≤ 1 := by rw [div_le_one M']; exact_mod_cast hi
      linarith
    have half' {i : ℕ} (hi : M ≤ i) : 1 / 2 ≤ (i : ℝ) / ((M + M : ℕ) : ℝ) := by
      have := two i; have : (1 : ℝ) ≤ i / M := by rw [one_le_div M']; exact_mod_cast hi
      linarith
    have two' (i : ℕ) : 2 * (((M + i : ℕ) : ℝ) / ((M + M : ℕ) : ℝ)) - 1 = i / M := by
      rw [two]; push_cast; field_simp; ring
    have fine : Fine U (p.trans q).extend (M + M) := by
      refine ⟨by have := hp.1; omega, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i M with c | c
      · obtain ⟨k, hk⟩ := hp.2 i c
        refine ⟨k, fun t ht => ?_⟩
        have a := half (i := i + 1) c
        have b := two (i + 1)
        push_cast at ht a b
        rw [l t (ht.2.trans a)]
        exact hk _ ⟨by have := two i; push_cast at this; linarith [ht.1], by linarith [ht.2]⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le c
        obtain ⟨k, hk⟩ := hq.2 j (by omega)
        refine ⟨k, fun t ht => ?_⟩
        rw [r t ((half' c).trans ht.1)]
        have b := two' (j + 1)
        have b' := two' j
        push_cast at ht b b'
        rw [show (M : ℝ) + j + 1 = M + (j + 1) by ring] at ht
        exact hk _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    change value Φ _ _ = value Φ _ _ * value Φ _ _
    rw [key _ fine, key p hp, key q hq]
    unfold value
    rw [cut_add]
    congr 1
    · unfold cut; congr 1
      refine List.map_congr_left fun i hi => congrArg _ (ContinuousMap.ext fun t => ?_)
      have hi := List.mem_range.mp hi
      refine (l _ (line_mem (convex_Iic (1 / 2 : ℝ)) (half hi.le) (half hi) t)).trans ?_
      refine congrArg p.extend ?_
      rw [smul_eq_mul, smul_eq_mul]
      beta_reduce
      rw [← two i, ← two (i + 1)]; ring
    · unfold cut; congr 1
      refine List.map_congr_left fun i hi => congrArg _ (ContinuousMap.ext fun t => ?_)
      refine (r _ (line_mem (convex_Ici (1 / 2 : ℝ)) (half' (Nat.le_add_right _ _))
        (half' (Nat.le_add_right _ _)) t)).trans ?_
      refine congrArg q.extend ?_
      rw [smul_eq_mul, smul_eq_mul]
      beta_reduce
      rw [← two' i, ← two' (i + 1)]; ring
  · intro i f h
    let p : Path (f 0) (f 1) := ⟨f, rfl, rfl⟩
    have fine : Fine U p.extend 1 := ⟨one_pos, fun _ _ => ⟨i, fun t _ => h _⟩⟩
    change value Φ p.extend _ = _
    rw [key p fine, value, cut_succ, cut_zero, one_mul]
    have e : seg p.extend (((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) (((0 + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = f := by
      refine ContinuousMap.ext fun t => ?_
      change p.extend _ = f t
      simp only [Nat.cast_zero, Nat.cast_one, zero_add, div_one, sub_zero, smul_eq_mul, mul_one]
      exact p.extend_apply t.2
    rw [e, loc_eq ag h]

/-- The rule is determined by its values on the paths that lie in one part. -/
theorem ext_cover (o : ∀ i, IsOpen (U i)) (all : ∀ x, ∃ i, x ∈ U i) {Ψ Ψ' : Val X G}
    (h : ∀ i (f : C(I, X)), (∀ t, f t ∈ U i) →
      Ψ.val (⟨f, rfl, rfl⟩ : Path (f 0) (f 1)) = Ψ'.val (⟨f, rfl, rfl⟩ : Path (f 0) (f 1))) : Ψ = Ψ' := by
  refine Val.ext fun {y z} p => ?_
  obtain ⟨N, h0, hN⟩ := exists_fine o all p.extend
  -- the value is the product of the values of the small pieces
  have key (Ψ : Val X G) (n : ℕ) : Ψ.val (⟨seg p.extend (0 / N : ℝ) (n / N : ℝ), rfl, rfl⟩ : Path _ _) =
      ((List.range n).map fun i : ℕ => Ψ.val (⟨seg p.extend (i / N : ℝ) ((i + 1 : ℕ) / N : ℝ), rfl, rfl⟩ :
        Path (seg p.extend (i / N : ℝ) ((i + 1 : ℕ) / N : ℝ) 0) _)).prod := by
    let U' : Unit → Set X := fun _ => univ
    let Φ' : ∀ i, Val (U' i) G := fun _ => Ψ.comap ⟨Subtype.val, continuous_subtypeVal⟩
    have ag : Agree Φ' := fun _ _ _ _ _ => rfl
    have e (f : C(I, X)) : loc Φ' f = Ψ.val (⟨f, rfl, rfl⟩ : Path (f 0) (f 1)) := by
      rw [loc_eq ag (i := ()) fun _ => mem_univ _]; exact Ψ.congr fun t => rfl
    have := cut_part ag p.extend convex_univ (i := ()) (fun _ _ => mem_univ _) (fun i => (i / N : ℝ)) n
      fun _ _ => mem_univ _
    simp only [cut, e, Nat.cast_zero] at this
    exact this.symm
  have full (Ψ : Val X G) : Ψ.val p =
      Ψ.val (⟨seg p.extend (0 / N : ℝ) (N / N : ℝ), rfl, rfl⟩ : Path _ _) := by
    refine Ψ.congr fun t => ?_
    change p t = p.extend _
    rw [div_self (by positivity), zero_div, zero_add, sub_zero, smul_eq_mul, mul_one, p.extend_apply t.2]
  rw [full, full, key, key]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  obtain ⟨k, hk⟩ := hN i (List.mem_range.mp hi)
  refine h k _ fun t => hk _ (line_mem (convex_Icc _ _) (left_mem_Icc.mpr ?_) ?_ t)
  · gcongr; linarith
  · push_cast; exact right_mem_Icc.mpr (by gcongr; linarith)

end Cover
end Arche.Lessons.SurfaceWords.PathValues
