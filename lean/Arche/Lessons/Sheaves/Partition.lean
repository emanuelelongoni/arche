import Arche.Lessons.Sheaves.Shared
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.RCLike.Basic

/-! Certificate for `top.sheaves.partition.proof`: continuous functions have no Čech cohomology in
positive degrees over a metric space. -/

namespace Arche.Lessons.Sheaves.Partition
open TopologicalSpace Topology

variable {X : Type} [MetricSpace X] {m : ℕ} {U : Fin m → Opens X}

open Classical in
/-- `a_k(x) = min(1, d(x, X \ U_k))`, with `a_k = 1` if `U_k = X`. -/
noncomputable def a (U : Fin m → Opens X) (k : Fin m) (x : X) : ℝ :=
  if U k = ⊤ then 1 else min 1 (Metric.infDist x (U k : Set X)ᶜ)

lemma a_continuous (k : Fin m) : Continuous (a U k) := by
  unfold a
  split_ifs
  · exact continuous_const
  · exact continuous_const.min (Metric.continuous_infDist_pt _)

lemma a_nonneg (k : Fin m) (x : X) : 0 ≤ a U k x := by
  unfold a
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one Metric.infDist_nonneg

lemma a_pos {k : Fin m} {x : X} (hx : x ∈ U k) : 0 < a U k x := by
  unfold a
  split_ifs with h
  · exact zero_lt_one
  · refine lt_min zero_lt_one ?_
    have hne : ((U k : Set X)ᶜ).Nonempty := by
      rw [Set.nonempty_compl]
      exact fun h' => h (Opens.ext h')
    exact ((U k).2.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h' => h' hx

lemma a_zero {k : Fin m} {x : X} (hx : x ∉ U k) : a U k x = 0 := by
  have h : U k ≠ ⊤ := fun h => hx (h ▸ Opens.mem_top x)
  rw [a, ite_eq_right h, Metric.infDist_zero_of_mem (show x ∈ (U k : Set X)ᶜ from hx)]
  simp

/-- Step 1: there are continuous `χ_k : X → [0,1]` with the sum `1` such that `χ_k` is `0` on a
neighbourhood of every point outside `U_k`. -/
lemma exists_weights (hU : ⨆ k, U k = ⊤) : ∃ χ : Fin m → X → ℝ,
    (∀ k, Continuous (χ k)) ∧ (∀ k x, 0 ≤ χ k x ∧ χ k x ≤ 1) ∧ (∀ x, ∑ k, χ k x = 1) ∧
    ∀ k x, x ∉ U k → ∃ V : Opens X, x ∈ V ∧ ∀ y ∈ V, χ k y = 0 := by
  have cov : ∀ x, ∃ k, x ∈ U k := fun x => Opens.mem_iSup.1 (hU ▸ Opens.mem_top x)
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ => 0, fun _ => continuous_const, fun _ x => hX.elim x, fun x => hX.elim x,
      fun _ x => hX.elim x⟩
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨(cov x₀).choose, Finset.mem_univ _⟩
  let M : X → ℝ := fun x => Finset.univ.sup' hne fun k => a U k x
  have Mc : Continuous M := Continuous.finset_sup'_apply hne fun k _ => a_continuous k
  have Mpos : ∀ x, 0 < M x := fun x => by
    obtain ⟨k, hk⟩ := cov x
    exact (a_pos hk).trans_le (Finset.le_sup' (fun k => a U k x) (Finset.mem_univ k))
  let b : Fin m → X → ℝ := fun k x => max 0 (a U k x - 1 / 2 * M x)
  have bc : ∀ k, Continuous (b k) := fun k =>
    continuous_const.max ((a_continuous k).sub (continuous_const.mul Mc))
  have b0 : ∀ k x, 0 ≤ b k x := fun k x => le_max_left _ _
  have bpos : ∀ x, 0 < ∑ k, b k x := fun x => by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' hne fun k => a U k x
    refine Finset.sum_pos' (fun k _ => b0 k x) ⟨k, Finset.mem_univ k, ?_⟩
    have h1 : M x = a U k x := hk
    have h2 := Mpos x
    exact lt_max_of_lt_right (by rw [← h1]; linarith)
  refine ⟨fun k x => b k x / ∑ l, b l x, fun k => (bc k).div
    (continuous_finsetSum _ fun l _ => bc l) fun x => (bpos x).ne', fun k x =>
      ⟨div_nonneg (b0 k x) (bpos x).le, (div_le_one (bpos x)).2
        (Finset.single_le_sum (fun l _ => b0 l x) (Finset.mem_univ k))⟩, fun x => ?_, ?_⟩
  · rw [← Finset.sum_div, div_self (bpos x).ne']
  · intro k x hx
    -- `a_k(x) = 0 < a(x)/2`, and this inequality holds near `x`
    refine ⟨⟨{y | a U k y < 1 / 2 * M y},
      isOpen_lt (a_continuous k) (continuous_const.mul Mc)⟩, ?_, fun y hy => ?_⟩
    · change a U k x < 1 / 2 * M x
      rw [a_zero hx]
      have := Mpos x
      linarith
    · have hy' : a U k y < 1 / 2 * M y := hy
      have : b k y = 0 := max_eq_left (by linarith)
      change b k y / _ = 0
      rw [this, zero_div]

section Average
variable {ι A : Type*} [AddCommGroup A] {n : ℕ}

/-- The term of an alternating sum in which the first index is left out, and the other terms. -/
lemma altSum_cons (φ : (Fin (n + 1) → ι) → A) (k : ι) (i : Fin (n + 1) → ι) :
    altSum φ (Fin.cons k i) = φ i - altSum (fun j => φ (Fin.cons k j)) i := by
  rw [altSum, Fin.sum_univ_succ, altSum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp [Fin.removeNth_zero]
  · refine Finset.sum_congr rfl fun l _ => ?_
    have : l.succ.removeNth (Fin.cons k i : Fin (n + 2) → ι) = Fin.cons k (l.removeNth i) := by
      funext t
      refine Fin.cases ?_ (fun t => ?_) t
      · simp [Fin.removeNth]
      · simp [Fin.removeNth, Fin.succ_succAbove_succ]
    rw [this, Fin.val_succ, pow_succ]
    simp

lemma alt_cons {φ : (Fin (n + 1) → ι) → A} (h : Alt φ) (k : ι) :
    Alt fun j : Fin n → ι => φ (Fin.cons k j) := by
  constructor
  · intro i a b hab
    have := h.1 (Fin.cons k i) a.succ b.succ (by simpa using hab)
    rw [← this]
    refine congrArg φ ?_
    funext t
    refine Fin.cases ?_ (fun t => ?_) t
    · rw [Function.comp, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm
        (Fin.succ_ne_zero b).symm]; rfl
    · simp [(Fin.succ_injective n).swap_apply]
  · intro i a b hab e
    exact h.2 _ a.succ b.succ (by simpa using hab) (by simpa using e)

end Average

variable {𝕜 : Type} [RCLike 𝕜]

lemma mem_inter_cons {n : ℕ} {k : Fin m} {i : Fin n → Fin m} {x : X} :
    x ∈ inter U (Fin.cons k i : Fin (n + 1) → Fin m) ↔ x ∈ U k ∧ x ∈ inter U i := by
  simp only [mem_inter, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]

/-- `χ_k f_{k i_1 … i_n}`, extended by `0`, is continuous on `U_{i_1 … i_n}`. -/
lemma term_continuous {n : ℕ} {χ : X → ℝ} (hc : Continuous χ) {k : Fin m}
    (h0 : ∀ x, x ∉ U k → ∃ V : Opens X, x ∈ V ∧ ∀ y ∈ V, χ y = 0)
    (f : C (continuousSheaf X 𝕜) U (n + 1)) (i : Fin (n + 1) → Fin m) :
    (fun x : inter U i => (χ x : 𝕜) * val f.1 x.1 (Fin.cons k i)) ∈
      (continuousCondition X 𝕜).good (inter U i) := by
  refine (continuousCondition X 𝕜).loc fun x hx => ?_
  by_cases hk : x ∈ U k
  · refine ⟨inter U (Fin.cons k i : Fin (n + 2) → Fin m), mem_inter_cons.2 ⟨hk, hx⟩,
      fun y hy => (mem_inter_cons.1 hy).2, ?_⟩
    have hf : Continuous (f.1 (Fin.cons k i)).1 := (f.1 (Fin.cons k i)).2
    have h : Continuous fun y : inter U (Fin.cons k i : Fin (n + 2) → Fin m) =>
        (χ y : 𝕜) * (f.1 (Fin.cons k i)).1 y :=
      (RCLike.continuous_ofReal.comp (hc.comp continuous_subtypeVal)).mul hf
    refine (continuous_congr fun y => ?_).2 h
    rw [val_of_mem f.1 y.2]
  · obtain ⟨V, hV, h⟩ := h0 x hk
    refine ⟨V ⊓ inter U i, ⟨hV, hx⟩, inf_le_right, ?_⟩
    refine (continuous_congr fun y => ?_).2 (continuous_const (y := (0 : 𝕜)))
    rw [h y.1 y.2.1]
    simp

/-- Step 2: every cocycle of degree `n + 1` is `δ g` with the average
`g_{i_1 …} = ∑_k χ_k f_{k i_1 …}`. -/
lemma cocycle_is_coboundary (hU : ⨆ k, U k = ⊤) {n : ℕ} (f : C (continuousSheaf X 𝕜) U (n + 1))
    (hf : δ (continuousSheaf X 𝕜) U (n + 1) f = 0) :
    ∃ g : C (continuousSheaf X 𝕜) U n, δ (continuousSheaf X 𝕜) U n g = f := by
  obtain ⟨χ, hc, -, h1, h0⟩ := exists_weights hU
  let g : ∀ i : Fin (n + 1) → Fin m, (continuousSheaf X 𝕜).sec (inter U i) := fun i =>
    ∑ k, ⟨_, term_continuous (hc k) (h0 k) f i⟩
  have hg : ∀ (x : X) (i : Fin (n + 1) → Fin m), x ∈ inter U i →
      val g x i = ∑ k, (χ k x : 𝕜) * val f.1 x (Fin.cons k i) := by
    intro x i hx
    rw [val_of_mem g hx]
    let ev : (continuousSheaf X 𝕜).sec (inter U i) →+ 𝕜 :=
      AddMonoidHom.mk' (fun g => g.1 ⟨x, hx⟩) fun _ _ => rfl
    exact map_sum ev _ _
  have hfx := (mem_C_iff_val f.1).1 f.2
  have hgC : g ∈ C (continuousSheaf X 𝕜) U n := by
    refine (mem_C_iff_val g).2 fun x => ⟨fun i p q hpq => ?_, fun i p q hpq e => ?_⟩
    · by_cases hx : x ∈ inter U i
      · rw [hg x i hx, hg x _ ((mem_inter_comp _).2 hx), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_neg]
        exact congrArg _ ((alt_cons (hfx x) k).1 i p q hpq)
      · rw [val_of_notMem g hx, val_of_notMem g fun h' => hx ((mem_inter_comp _).1 h'), neg_zero]
    · by_cases hx : x ∈ inter U i
      · rw [hg x i hx]
        refine Finset.sum_eq_zero fun k _ => ?_
        exact (congrArg _ ((alt_cons (hfx x) k).2 i p q hpq e)).trans (mul_zero _)
      · exact val_of_notMem g hx
  refine ⟨⟨g, hgC⟩, Subtype.ext (funext fun i => Subtype.ext (funext fun x => ?_))⟩
  -- `δ f = 0` for the indices `k, i_0, …, i_n` at the point `x`
  have key : ∀ k, (χ k x.1 : 𝕜) * val f.1 x.1 i =
      (χ k x.1 : 𝕜) * altSum (fun j => val f.1 x.1 (Fin.cons k j)) i := by
    intro k
    by_cases hk : x.1 ∈ U k
    · have hx : x.1 ∈ inter U (Fin.cons k i : Fin (n + 3) → Fin m) := mem_inter_cons.2 ⟨hk, x.2⟩
      have := δ_val f ⟨x.1, hx⟩
      rw [hf, altSum_cons] at this
      rw [sub_eq_zero.1 this.symm]
    · obtain ⟨V, hV, h⟩ := h0 k x.1 hk
      rw [h _ hV]; simp
  have h1' : ∑ k, (χ k x.1 : 𝕜) = 1 := by rw [← RCLike.ofReal_sum, h1]; simp
  calc ((δ (continuousSheaf X 𝕜) U n ⟨g, hgC⟩).1 i).1 x
      = altSum (val g x.1) i := δ_val ⟨g, hgC⟩ x
    _ = ∑ l : Fin (n + 2), (-1 : ℤ) ^ (l : ℕ) •
          ∑ k, (χ k x.1 : 𝕜) * val f.1 x.1 (Fin.cons k (l.removeNth i)) :=
        Finset.sum_congr rfl fun l _ => by rw [hg _ _ (inter_removeNth_le U i l x.2)]
    _ = ∑ k, (χ k x.1 : 𝕜) * altSum (fun j => val f.1 x.1 (Fin.cons k j)) i := by
        simp only [altSum, Finset.smul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
          (mul_smul_comm _ _ _).symm
    _ = ∑ k, (χ k x.1 : 𝕜) * val f.1 x.1 i := Finset.sum_congr rfl fun k _ => (key k).symm
    _ = (f.1 i).1 x := by rw [← Finset.sum_mul, h1', one_mul, val_of_mem f.1 x.2]

/-- Certifies `top.sheaves.partition.proof`: for a metric space `X`, a finite open cover and the sheaf
of continuous functions to `𝕜 = ℝ` or `ℂ` the groups `Ȟ^n` vanish for all `n ≥ 1`. -/
theorem certify (hU : ⨆ k, U k = ⊤) (n : ℕ) (hn : 1 ≤ n) (c : H (continuousSheaf X 𝕜) U n) :
    c = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction c using QuotientAddGroup.induction_on with
  | H f => exact (QuotientAddGroup.eq_zero_iff _).2 (cocycle_is_coboundary hU f.1 f.2)

end Arche.Lessons.Sheaves.Partition
