import Arche.Lessons.TopologicalCombinatorics.Shared
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-! comb.topological.gale.proof: points on a curve with alternating signs. -/

noncomputable section
open Set Metric Polynomial Filter Topology
open scoped RealInnerProductSpace
namespace Arche.Lessons.TopologicalCombinatorics.Gale
open Shared

/-- A set of places on a circle of `n` places without two neighbours. The places `1, …, n` of
the prose are `0, …, n - 1` here. -/
def Stable {n : ℕ} (A : Finset (Fin n)) : Prop :=
  (∀ i ∈ A, ∀ j ∈ A, i.val + 1 ≠ j.val) ∧ ¬∃ i ∈ A, ∃ j ∈ A, i.val = 0 ∧ j.val + 1 = n

variable {d : ℕ}

/-- The point `(-1)^i (1, t, …, t^d)` for `t = t_i`. -/
def w (d : ℕ) (t : ℕ → ℝ) (i : ℕ) : EuclideanSpace ℝ (Fin (d+1)) :=
  WithLp.toLp 2 fun j => (-1)^(i+1) * t i ^ j.val

lemma w_ne (t : ℕ → ℝ) (i : ℕ) : w d t i ≠ 0 := by
  intro h
  have := congrArg (fun y : EuclideanSpace ℝ (Fin (d+1)) => y 0) h
  simp [w] at this

/-- The points `v_i` on the sphere. -/
def v (d : ℕ) (t : ℕ → ℝ) (i : ℕ) : S d :=
  ⟨‖w d t i‖⁻¹ • w d t i, by simp [norm_smul, w_ne]⟩

/-- Few of the `t_i` are zeros of a polynomial of small degree. -/
lemma fewZeros {t : ℕ → ℝ} (mt : StrictMono t) {p : ℝ[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ d)
    (Z : Finset ℕ) (hZ : ∀ i ∈ Z, p.eval (t i) = 0) : Z.card ≤ d := by
  classical
  rw [← Finset.card_image_of_injective Z mt.injective]
  refine le_trans (Finset.card_le_card ?_) ((p.roots.toFinset_card_le.trans p.card_roots').trans hd)
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  rw [Multiset.mem_toFinset, mem_roots hp]
  exact hZ i hi

/-- Step 1. A polynomial without zeros among the `t_i` that is positive with the sign of `i`
only at points in the open half of `x`. -/
lemma step1 {t : ℕ → ℝ} (mt : StrictMono t) {n : ℕ} (hn : 0 < n)
    {x : EuclideanSpace ℝ (Fin (d+1))} (hx : x ≠ 0) :
    ∃ p : ℝ[X], p ≠ 0 ∧ p.natDegree ≤ d ∧ (∀ i < n, p.eval (t i) ≠ 0) ∧
      ∀ i < n, 0 < (-1)^(i+1) * p.eval (t i) → 0 < ⟪x, (v d t i).val⟫ := by
  classical
  let p₀ : ℝ[X] := ∑ j : Fin (d+1), C (x j) * X ^ j.val
  have inner (i) : ⟪x, w d t i⟫ = (-1)^(i+1) * p₀.eval (t i) := by
    simp only [p₀, w, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, PiLp.inner_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp; ring
  have half (i) (h : 0 < (-1)^(i+1) * p₀.eval (t i)) : 0 < ⟪x, (v d t i).val⟫ := by
    simp only [v, inner_smul_right, inner]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (w_ne t i))) h
  have ne₀ : p₀ ≠ 0 := by
    intro h
    apply hx
    ext j
    have := congrArg (fun q : ℝ[X] => q.coeff j.val) h
    simpa [p₀, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using this
  have deg₀ : p₀.natDegree ≤ d := natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.2)
  let Z := (Finset.range n).filter fun i => p₀.eval (t i) = 0
  have cZ : Z.card ≤ d := fewZeros mt ne₀ deg₀ Z fun i hi => (Finset.mem_filter.mp hi).2
  let q := Lagrange.interpolate Z t fun i => -(-1)^(i+1)
  have qZ (i) (hi : i ∈ Z) : q.eval (t i) = -(-1)^(i+1) :=
    Lagrange.eval_interpolate_at_node _ mt.injective.injOn hi
  have degq : q.natDegree ≤ d := by
    refine natDegree_le_of_degree_le ((Lagrange.degree_interpolate_lt _ mt.injective.injOn).le.trans ?_)
    exact_mod_cast cZ
  have sq (i : ℕ) : ((-1:ℝ)^(i+1)) * (-1)^(i+1) = 1 := by
    rw [← mul_pow]; norm_num
  have small : ∀ i ∈ Finset.range n, ∀ᶠ ε in 𝓝[>] (0:ℝ), p₀.eval (t i) + ε * q.eval (t i) ≠ 0 ∧
      (0 < (-1)^(i+1) * (p₀.eval (t i) + ε * q.eval (t i)) → 0 < (-1)^(i+1) * p₀.eval (t i)) := by
    intro i hi
    by_cases h : p₀.eval (t i) = 0
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε : 0 < ε := hε
      have val : (-1)^(i+1) * (p₀.eval (t i) + ε * q.eval (t i)) = -ε := by
        rw [h, qZ i (Finset.mem_filter.mpr ⟨hi,h⟩)]
        linear_combination (-ε) * sq i
      refine ⟨fun e => ?_, fun a => ?_⟩
      · rw [e] at val; linarith
      · rw [val] at a; linarith
    · have c : Tendsto (fun ε : ℝ => p₀.eval (t i) + ε * q.eval (t i)) (𝓝[>] 0)
          (𝓝 (p₀.eval (t i))) := by
        have : Continuous fun ε : ℝ => p₀.eval (t i) + ε * q.eval (t i) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have ne : (-1)^(i+1) * p₀.eval (t i) ≠ 0 := mul_ne_zero (by simp) h
      rcases lt_or_gt_of_ne ne with l|g
      · filter_upwards [c.eventually_ne h,
          (c.const_mul ((-1)^(i+1))).eventually_lt_const l] with ε a b
        exact ⟨a, fun h => absurd h b.not_gt⟩
      · filter_upwards [c.eventually_ne h] with ε a
        exact ⟨a, fun _ => g⟩
  obtain ⟨ε,hε⟩ := ((Finset.eventually_all _).mpr small).exists
  have ev (i) : (p₀ + C ε * q).eval (t i) = p₀.eval (t i) + ε * q.eval (t i) := by simp
  refine ⟨p₀ + C ε * q, ?_, ?_, ?_, ?_⟩
  · intro h
    apply (hε 0 (Finset.mem_range.mpr hn)).1
    rw [← ev, h, eval_zero]
  · exact natDegree_add_le_of_degree_le deg₀ ((natDegree_C_mul_le _ _).trans degq)
  · intro i hi
    rw [ev]; exact (hε i (Finset.mem_range.mpr hi)).1
  · intro i hi h
    rw [ev] at h
    exact half i ((hε i (Finset.mem_range.mpr hi)).2 h)

/-- Step 2. The signs of `(-1)^i p(t_i)` stay the same at most `d` times, so they change at
least `n - 1 - d` times. -/
lemma step2 {t : ℕ → ℝ} (mt : StrictMono t) {m : ℕ} {p : ℝ[X]} (hp : p ≠ 0)
    (hd : p.natDegree ≤ d) (nz : ∀ i < m+1, p.eval (t i) ≠ 0) (s : ℕ → Prop) [DecidablePred s]
    (hs : ∀ i, s i ↔ 0 < (-1)^(i+1) * p.eval (t i)) :
    m ≤ ((Finset.range m).filter fun i => ¬(s i ↔ s (i+1))).card + d := by
  classical
  let E := (Finset.range m).filter fun i => s i ↔ s (i+1)
  have root (i) (hi : i ∈ E) : ∃ z ∈ Ioo (t i) (t (i+1)), p.eval z = 0 := by
    obtain ⟨im,same⟩ := Finset.mem_filter.mp hi
    have im := Finset.mem_range.mp im
    have a := nz i (by omega)
    have b := nz (i+1) (by omega)
    rw [hs, hs, pow_succ _ (i+1)] at same
    have le := (mt (Nat.lt_succ_self i)).le
    have c : ContinuousOn (fun z => p.eval z) (Icc (t i) (t (i+1))) := p.continuous.continuousOn
    rcases neg_one_pow_eq_or ℝ (i+1) with e|e <;> rw [e] at same <;>
      rcases lt_or_gt_of_ne a with a|a <;> rcases lt_or_gt_of_ne b with b|b
    all_goals first
      | exact intermediate_value_Ioo le c ⟨a,b⟩
      | exact intermediate_value_Ioo' le c ⟨b,a⟩
      | (exfalso; have := same.mp (by linarith); linarith)
      | (exfalso; have := same.mpr (by linarith); linarith)
  choose! z hz using root
  have inj : Set.InjOn z E := by
    have key {i j} (hi : i ∈ E) (hj : j ∈ E) (l : i < j) : z i < z j :=
      ((hz i hi).1.2.trans_le (mt.monotone l)).trans (hz j hj).1.1
    intro i hi j hj e
    rcases lt_trichotomy i j with l|l|l
    · exact absurd e (key hi hj l).ne
    · exact l
    · exact absurd e (key hj hi l).ne'
  have few : E.card ≤ d := by
    rw [← Finset.card_image_of_injOn inj]
    refine le_trans (Finset.card_le_card ?_)
      ((p.roots.toFinset_card_le.trans p.card_roots').trans hd)
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    rw [Multiset.mem_toFinset, mem_roots hp]
    exact (hz i hi).2
  have := Finset.card_filter_add_card_filter_not (s := Finset.range m) fun i => s i ↔ s (i+1)
  rw [Finset.card_range] at this
  change E.card + _ = m at this
  omega

/-- Step 3. If the signs change at least `2k - 1` times, choose the last places of `k` blocks
with the sign `1`, without the last block if the first block has the sign `1` too. -/
lemma step3 {m k : ℕ} (s : ℕ → Prop) [DecidablePred s]
    (h : 2*k ≤ ((Finset.range m).filter fun i => ¬(s i ↔ s (i+1))).card + 1) :
    ∃ A ⊆ Finset.range (m+1), A.card = k ∧ (∀ i ∈ A, s i) ∧ (∀ i ∈ A, i+1 ∉ A) ∧
      ¬(0 ∈ A ∧ m ∈ A) := by
  classical
  -- the last places of the positive blocks and of the negative blocks before the last block
  let P := (Finset.range m).filter fun i => s i ∧ ¬s (i+1)
  let N := (Finset.range m).filter fun i => ¬s i ∧ s (i+1)
  have total : ((Finset.range m).filter fun i => ¬(s i ↔ s (i+1))).card = P.card + N.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [P, N, Finset.mem_filter, Finset.mem_union]
      tauto
    · refine Finset.disjoint_left.mpr fun i a b => ?_
      exact (Finset.mem_filter.mp b).2.1 (Finset.mem_filter.mp a).2.1
  -- the blocks alternate
  have alternate : (N.card : ℤ) - P.card = (if s m then 1 else 0) - (if s 0 then 1 else 0) := by
    rw [← Finset.sum_range_sub (fun i => if s i then (1:ℤ) else 0) m]
    simp only [P, N, Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases a : s i <;> by_cases b : s (i+1) <;> simp [a,b]
  have mP {i} (hi : i ∈ P) : i < m ∧ s i ∧ ¬s (i+1) := by simpa [P] using hi
  rw [total] at h
  by_cases c : s m ∧ ¬s 0
  · have big : k ≤ (insert m P).card := by
      rw [Finset.card_insert_of_notMem fun a => (mP a).1.false]
      simp only [c, ite_true, ite_false] at alternate
      omega
    obtain ⟨A,sub,card⟩ := Finset.exists_subset_card_eq big
    have mA {i} (hi : i ∈ A) : i = m ∨ i ∈ P := Finset.mem_insert.mp (sub hi)
    have sA (i) (hi : i ∈ A) : s i := by
      rcases mA hi with rfl|a
      · exact c.1
      · exact (mP a).2.1
    refine ⟨A, fun i hi => ?_, card, sA, fun i hi hj => ?_, fun a => c.2 (sA 0 a.1)⟩
    · rcases mA hi with rfl|a
      · simp
      · exact Finset.mem_range.mpr ((mP a).1.trans (Nat.lt_succ_self m))
    · rcases mA hi with rfl|a
      · rcases mA hj with e|b
        · omega
        · have := (mP b).1; omega
      · exact (mP a).2.2 (sA _ hj)
  · have big : k ≤ P.card := by
      by_cases a : s m <;> by_cases b : s 0 <;> simp [a,b] at alternate c <;> omega
    obtain ⟨A,sub,card⟩ := Finset.exists_subset_card_eq big
    exact ⟨A, fun i hi => Finset.mem_range.mpr ((mP (sub hi)).1.trans (Nat.lt_succ_self m)), card,
      fun i hi => (mP (sub hi)).2.1, fun i hi hj => (mP (sub hi)).2.2 (mP (sub hj)).2.1,
      fun a => (mP (sub a.2)).1.false⟩

/-- comb.topological.gale.proof for all parameters `t_1 < … < t_n`. -/
theorem onCurve {t : ℕ → ℝ} (mt : StrictMono t) {k n : ℕ} (hk : 1 ≤ k) (hn : n = 2*k+d) (x : S d) :
    ∃ A : Finset (Fin n), Stable A ∧ A.card = k ∧ ∀ i ∈ A, 0 < ⟪x.val, (v d t i).val⟫ := by
  classical
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have x0 : x.val ≠ 0 := ne_zero_of_mem_unit_sphere x
  obtain ⟨p,hp,deg,nz,pos⟩ := step1 mt (Nat.succ_pos m) x0
  let s : ℕ → Prop := fun i => 0 < (-1)^(i+1) * p.eval (t i)
  have changes := step2 mt hp deg nz s fun _ => Iff.rfl
  obtain ⟨A,sub,card,sA,next,ends⟩ := step3 (k := k) (m := m) s (by omega)
  have lt (i) (hi : i ∈ A) : i < m+1 := Finset.mem_range.mp (sub hi)
  refine ⟨A.attachFin lt, ⟨?_,?_⟩, by rw [Finset.card_attachFin, card], ?_⟩
  · intro i hi j hj e
    rw [Finset.mem_attachFin] at hi hj
    exact next i hi (e ▸ hj)
  · rintro ⟨i,hi,j,hj,e,e'⟩
    rw [Finset.mem_attachFin] at hi hj
    refine ends ⟨e ▸ hi, ?_⟩
    rwa [← Nat.succ_injective e']
  · intro i hi
    rw [Finset.mem_attachFin] at hi
    exact pos i (lt i hi) (sA i hi)

/-- comb.topological.gale.proof: there are `n = 2k + d` points on the sphere of dimension `d`
such that each open half contains the points of a stable set with `k` elements. -/
theorem gale {k n : ℕ} (hk : 1 ≤ k) (hn : n = 2*k+d) : ∃ v : Fin n → S d, ∀ x : S d,
    ∃ A : Finset (Fin n), Stable A ∧ A.card = k ∧ ∀ i ∈ A, 0 < ⟪x.val, (v i).val⟫ :=
  ⟨fun i => v d (fun i => (i:ℝ)) i, onCurve Nat.strictMono_cast hk hn⟩

end Arche.Lessons.TopologicalCombinatorics.Gale
