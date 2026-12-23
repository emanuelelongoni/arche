import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic

/-! Coupling from the past. The maps φ₁, φ₂, … of the text are `φ 0, φ 1, …`,
independent and identically distributed on an arbitrary probability space. -/

namespace Arche.Lessons.Mixing.FromThePast
open MeasureTheory ProbabilityTheory Finset

variable {S : Type} {Ω : Type}

/-- `run f a k = f a ∘ f (a+1) ∘ ⋯ ∘ f (a+k-1)`: the map with the largest index acts first. -/
def run (f : ℕ → S → S) : ℕ → ℕ → S → S
  | _, 0 => id
  | a, k + 1 => f a ∘ run f (a + 1) k

def Const (g : S → S) : Prop := ∃ c, ∀ x, g x = c

lemma run_add (f : ℕ → S → S) (a k l : ℕ) :
    run f a (k + l) = run f a k ∘ run f (a + k) l := by
  induction k generalizing a with
  | zero => simp [run]
  | succ k ih =>
    rw [show k + 1 + l = (k + l) + 1 by ring, run, run, ih, Function.comp_assoc,
      show a + 1 + k = a + (k + 1) by ring]

lemma run_congr (f g : ℕ → S → S) (a k : ℕ) (h : ∀ i, a ≤ i → i < a + k → f i = g i) :
    run f a k = run g a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [run, run, h a le_rfl (by omega), ih (a + 1) fun i _ _ => h i (by omega) (by omega)]

/-- The composition `Φ_k = φ₁ ∘ ⋯ ∘ φ_k`. -/
def Phi (φ : ℕ → Ω → S → S) (k : ℕ) (ω : Ω) : S → S := run (fun i => φ i ω) 0 k

/-- The least `k ≥ 1` with `Φ_k` constant, `⊤` if there is none. -/
noncomputable def K (φ : ℕ → Ω → S → S) (ω : Ω) : ℕ∞ :=
  sInf {n | ∃ k : ℕ, n = k ∧ 1 ≤ k ∧ Const (Phi φ k ω)}

/-- The value of `Φ_K`, read at an arbitrary point (junk if `K = ⊤`). -/
noncomputable def Y [Nonempty S] (φ : ℕ → Ω → S → S) (ω : Ω) : S :=
  Phi φ (K φ ω).toNat ω (Classical.arbitrary S)

/-- Step 1. -/
lemma stays (φ : ℕ → Ω → S → S) (ω : Ω) {k l : ℕ} (h : k ≤ l) {c : S}
    (hc : ∀ x, Phi φ k ω x = c) (x : S) : Phi φ l ω x = c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Phi, run_add]
  exact hc _

lemma K_mem (φ : ℕ → Ω → S → S) (ω : Ω) (h : K φ ω ≠ ⊤) :
    ∃ k : ℕ, K φ ω = k ∧ 1 ≤ k ∧ Const (Phi φ k ω) := by
  have ne : {n : ℕ∞ | ∃ k : ℕ, n = k ∧ 1 ≤ k ∧ Const (Phi φ k ω)}.Nonempty := by
    by_contra e
    rw [Set.not_nonempty_iff_eq_empty] at e
    exact h (by rw [K, e, sInf_empty])
  exact csInf_mem ne

lemma K_le (φ : ℕ → Ω → S → S) (ω : Ω) {k : ℕ} (hk : 1 ≤ k) (h : Const (Phi φ k ω)) :
    K φ ω ≤ k := sInf_le ⟨k, rfl, hk, h⟩

/-- If `K ≤ k`, then `Φ_k` has the constant value `Y`. -/
lemma eq_Y [Nonempty S] (φ : ℕ → Ω → S → S) (ω : Ω) {k : ℕ} (h : K φ ω ≤ k) (x : S) :
    Phi φ k ω x = Y φ ω := by
  obtain ⟨m, e, _, c, hc⟩ := K_mem φ ω (ne_top_of_le_ne_top (ENat.natCast_ne_top k) h)
  have hm : m ≤ k := by rw [e] at h; exact_mod_cast h
  rw [stays φ ω hm hc, Y, e, ENat.toNat_natCast, hc]

variable [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace Ω] {μ : Measure Ω} {φ : ℕ → Ω → S → S}

lemma measurable_run (hm : ∀ i, Measurable (φ i)) (a k : ℕ) :
    Measurable fun ω => run (fun i => φ i ω) a k := by
  induction k generalizing a with
  | zero => exact measurable_const
  | succ k ih =>
    exact (Measurable.of_discrete (f := fun q : (S → S) × (S → S) => q.1 ∘ q.2)).comp
      ((hm a).prodMk (ih (a + 1)))

/-- Blocks of maps with disjoint indices are independent. -/
lemma indep_run (hm : ∀ i, Measurable (φ i)) (hi : iIndepFun φ μ) (a k l : ℕ) :
    IndepFun (fun ω => run (fun i => φ i ω) a k) (fun ω => run (fun i => φ i ω) (a + k) l) μ := by
  have h := hi.indepFun_finset (Finset.Ico a (a + k)) (Finset.Ico (a + k) (a + k + l))
    (Finset.disjoint_left.mpr fun i h h' => by simp at h h'; omega) hm
  let G (T : Finset ℕ) (b n : ℕ) (g : T → S → S) : S → S :=
    run (fun i => if h : i ∈ T then g ⟨i, h⟩ else id) b n
  have hG := h.comp (φ := G _ a k) (ψ := G _ (a + k) l) Measurable.of_discrete Measurable.of_discrete
  convert hG using 1 <;> funext ω <;>
    exact run_congr _ _ _ _ fun i h h' => by simp [h, h']

omit [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
lemma indep_real {A : Type} [MeasurableSpace A] {f g : Ω → A} (h : IndepFun f g μ)
    {s t : Set A} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    μ.real (f ⁻¹' s ∩ g ⁻¹' t) = μ.real (f ⁻¹' s) * μ.real (g ⁻¹' t) := by
  simp only [measureReal_def, h.measure_inter_preimage_eq_mul s t hs ht, ENNReal.toReal_mul]

/-- The distribution of a block does not depend on its place. -/
lemma law_run [IsProbabilityMeasure μ] (hm : ∀ i, Measurable (φ i)) (hi : iIndepFun φ μ)
    (hd : ∀ i, IdentDistrib (φ i) (φ 0) μ μ) (a b k : ℕ) :
    IdentDistrib (fun ω => run (fun i => φ i ω) a k) (fun ω => run (fun i => φ i ω) b k) μ μ := by
  induction k generalizing a b with
  | zero => exact IdentDistrib.refl measurable_const.aemeasurable
  | succ k ih =>
    have ia := indep_run hm hi a 1 k
    have ib := indep_run hm hi b 1 k
    have pair : IdentDistrib
        (fun ω => (run (fun i => φ i ω) a 1, run (fun i => φ i ω) (a + 1) k))
        (fun ω => (run (fun i => φ i ω) b 1, run (fun i => φ i ω) (b + 1) k)) μ μ := by
      have ma := measurable_run hm (φ := φ)
      refine ⟨((ma a 1).prodMk (ma _ k)).aemeasurable, ((ma b 1).prodMk (ma _ k)).aemeasurable, ?_⟩
      rw [(indepFun_iff_map_prod_eq_prod_map_map (ma a 1).aemeasurable (ma _ k).aemeasurable).mp ia,
        (indepFun_iff_map_prod_eq_prod_map_map (ma b 1).aemeasurable (ma _ k).aemeasurable).mp ib,
        (ih (a + 1) (b + 1)).map_eq]
      congr 1
      exact ((hd a).trans (hd b).symm).map_eq
    exact pair.comp
      (u := fun q : (S → S) × (S → S) => q.1 ∘ q.2) Measurable.of_discrete

/-- Step 2, for one more block. -/
lemma tail_succ [IsProbabilityMeasure μ] (hm : ∀ i, Measurable (φ i)) (hi : iIndepFun φ μ)
    (hd : ∀ i, IdentDistrib (φ i) (φ 0) μ μ) (m n : ℕ) :
    μ.real {ω | ¬ Const (Phi φ (n + m) ω)} ≤
      μ.real {ω | ¬ Const (Phi φ n ω)} * μ.real {ω | ¬ Const (Phi φ m ω)} := by
  have h := indep_real (indep_run hm hi 0 n m)
    (s := {g | ¬ Const g}) (t := {g | ¬ Const g}) .of_discrete .of_discrete
  have e := (law_run hm hi hd (0 + n) 0 m).measure_mem_eq (s := {g | ¬ Const g}) .of_discrete
  have e' : μ.real ((fun ω => run (fun i => φ i ω) (0 + n) m) ⁻¹' {g | ¬ Const g}) =
      μ.real {ω | ¬ Const (Phi φ m ω)} := congrArg ENNReal.toReal e
  rw [e'] at h
  refine le_trans (measureReal_mono ?_) h.le
  intro ω hω
  constructor
  · rintro ⟨c, hc⟩
    exact hω ⟨c, stays φ ω (Nat.le_add_right n m) hc⟩
  · rintro ⟨c, hc⟩
    refine hω ⟨run (fun i => φ i ω) 0 n c, fun x => ?_⟩
    rw [Phi, run_add]
    exact congrArg _ (hc x)

lemma blocks [IsProbabilityMeasure μ] (hm : ∀ i, Measurable (φ i)) (hi : iIndepFun φ μ)
    (hd : ∀ i, IdentDistrib (φ i) (φ 0) μ μ) (m j : ℕ) :
    μ.real {ω | ¬ Const (Phi φ (j * m) ω)} ≤ (1 - μ.real {ω | Const (Phi φ m ω)}) ^ j := by
  have c : μ.real {ω | ¬ Const (Phi φ m ω)} = 1 - μ.real {ω | Const (Phi φ m ω)} :=
    probReal_compl_eq_one_sub (s := {ω | Const (Phi φ m ω)})
      (measurable_run hm 0 m (MeasurableSet.of_discrete (s := {g | Const g})))
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, pow_succ, ← c]
    rw [← c] at ih
    exact (tail_succ hm hi hd m (j * m)).trans
      (mul_le_mul_of_nonneg_right ih measureReal_nonneg)

/-- Step 3: a stationary input gives a stationary output. The input `X` is independent of the
maps, so `P(Φ_k(X) = y) = ∑ x, π x * P(Φ_k(x) = y)`. -/
lemma stationary [IsProbabilityMeasure μ] (hm : ∀ i, Measurable (φ i)) (hi : iIndepFun φ μ)
    (hd : ∀ i, IdentDistrib (φ i) (φ 0) μ μ) (P : S → S → ℝ)
    (hP : ∀ x y, μ.real {ω | φ 0 ω x = y} = P x y) (p : S → ℝ)
    (st : ∀ y, ∑ x, p x * P x y = p y) (a k : ℕ) (y : S) :
    ∑ x, p x * μ.real {ω | run (fun i => φ i ω) a k x = y} = p y := by
  classical
  induction k generalizing a y with
  | zero =>
    have e (x : S) : μ.real {ω | run (fun i => φ i ω) a 0 x = y} = if x = y then 1 else 0 := by
      by_cases h : x = y <;> simp [run, h]
    simp [e]
  | succ k ih =>
    have split (x : S) : μ.real {ω | run (fun i => φ i ω) a (k + 1) x = y} =
        ∑ z, μ.real {ω | run (fun i => φ i ω) (a + 1) k x = z} * P z y := by
      have part : {ω | run (fun i => φ i ω) a (k + 1) x = y} = ⋃ z ∈ (univ : Finset S),
          ({ω | φ a ω z = y} ∩ {ω | run (fun i => φ i ω) (a + 1) k x = z}) := by
        ext ω; simp [run]
      rw [part, measureReal_biUnion_finset]
      · refine sum_congr rfl fun z _ => ?_
        have h := indep_real (indep_run hm hi a 1 k)
          (s := {g | g z = y}) (t := {g | g x = z}) .of_discrete .of_discrete
        have e : μ.real {ω | φ a ω z = y} = P z y := by
          rw [← hP]
          exact congrArg ENNReal.toReal
            ((hd a).measure_mem_eq (s := {g | g z = y}) .of_discrete)
        rw [mul_comm, ← e]
        exact h
      · intro z _ z' _ ne
        refine Set.disjoint_left.mpr fun ω h h' => ne ?_
        exact h.2.symm.trans h'.2
      · intro z _
        exact (hm a (MeasurableSet.of_discrete (s := {g | g z = y}))).inter
          (measurable_run hm (a + 1) k (MeasurableSet.of_discrete (s := {g | g x = z})))
    simp_rw [split, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, ih]
    exact st y

lemma measurable_K_le (hm : ∀ i, Measurable (φ i)) (k : ℕ) : MeasurableSet {ω | K φ ω ≤ k} := by
  have e : {ω | K φ ω ≤ k} = ⋃ i ∈ Finset.Icc 1 k, {ω | Const (Phi φ i ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    constructor
    · intro h
      obtain ⟨i, e, a, b⟩ := K_mem φ ω (ne_top_of_le_ne_top (ENat.natCast_ne_top k) h)
      exact ⟨i, ⟨a, by rw [e] at h; exact_mod_cast h⟩, b⟩
    · rintro ⟨i, ⟨a, b⟩, c⟩
      exact (K_le φ ω a c).trans (by exact_mod_cast b)
  rw [e]
  exact Finset.measurableSet_biUnion _ fun i _ =>
    measurable_run hm 0 i (MeasurableSet.of_discrete (s := {g | Const g}))

/-- prob.mixing.from-the-past.proof -/
theorem from_the_past [Nonempty S] [IsProbabilityMeasure μ]
    (hm : ∀ i, Measurable (φ i)) (hi : iIndepFun φ μ)
    (hd : ∀ i, IdentDistrib (φ i) (φ 0) μ μ)
    (P : S → S → ℝ) (hP : ∀ x y, μ.real {ω | φ 0 ω x = y} = P x y)
    (p : S → ℝ) (p0 : ∀ x, 0 ≤ p x) (p1 : ∑ x, p x = 1) (st : ∀ y, ∑ x, p x * P x y = p y)
    (m : ℕ) (hm1 : 1 ≤ m) (δ : ℝ) (hδ : μ.real {ω | Const (Phi φ m ω)} = δ) (pos : 0 < δ) :
    (∀ j : ℕ, μ.real {ω | ((j * m : ℕ) : ℕ∞) < K φ ω} ≤ (1 - δ) ^ j) ∧
    μ {ω | K φ ω = ⊤} = 0 ∧
    (∀ k : ℕ, 1 ≤ k → ∀ y,
      |μ.real {ω | K φ ω ≤ k ∧ Y φ ω = y} - p y| ≤ μ.real {ω | (k : ℕ∞) < K φ ω}) ∧
    ∀ y, μ.real {ω | Y φ ω = y} = p y := by
  have A (j : ℕ) : μ.real {ω | ((j * m : ℕ) : ℕ∞) < K φ ω} ≤ (1 - δ) ^ j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    refine le_trans (measureReal_mono ?_) (hδ ▸ blocks hm hi hd m j)
    intro ω hω h
    exact absurd (K_le φ ω (Nat.mul_pos hj hm1) h) (not_le.mpr hω)
  have δ1 : δ ≤ 1 := hδ ▸ measureReal_le_one
  have lim : Filter.Tendsto (fun j : ℕ => (1 - δ) ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have fin : μ.real {ω | K φ ω = ⊤} = 0 := by
    refine le_antisymm (ge_of_tendsto' lim fun j => ?_) measureReal_nonneg
    refine le_trans (measureReal_mono ?_) (A j)
    intro ω (h : K φ ω = ⊤)
    change _ < K φ ω
    rw [h]
    exact ENat.natCast_lt_top _
  have B (k : ℕ) (y : S) :
      |μ.real {ω | K φ ω ≤ k ∧ Y φ ω = y} - p y| ≤ μ.real {ω | (k : ℕ∞) < K φ ω} := by
    -- `P(K ≤ k, Y = y) + P(K > k, Φ_k(x) = y) = P(Φ_k(x) = y)` for each input `x`
    have dec (x : S) : μ.real {ω | Phi φ k ω x = y} =
        μ.real {ω | K φ ω ≤ k ∧ Y φ ω = y} +
          μ.real {ω | (k : ℕ∞) < K φ ω ∧ Phi φ k ω x = y} := by
      rw [← measureReal_inter_add_sdiff (s := {ω | Phi φ k ω x = y}) (measurable_K_le hm k)]
      congr 2 <;> ext ω <;> constructor
      · rintro ⟨a, b⟩; exact ⟨b, (eq_Y φ ω b x).symm.trans a⟩
      · rintro ⟨a, b⟩; exact ⟨(eq_Y φ ω a x).trans b, a⟩
      · rintro ⟨a, b⟩; exact ⟨not_le.mp b, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, not_le.mpr a⟩
    have s : ∑ x, p x * μ.real {ω | Phi φ k ω x = y} = p y :=
      stationary hm hi hd P hP p st 0 k y
    simp_rw [dec, mul_add, sum_add_distrib, ← sum_mul, p1, one_mul] at s
    have lo : 0 ≤ ∑ x, p x * μ.real {ω | (k : ℕ∞) < K φ ω ∧ Phi φ k ω x = y} :=
      sum_nonneg fun x _ => mul_nonneg (p0 x) measureReal_nonneg
    have up : ∑ x, p x * μ.real {ω | (k : ℕ∞) < K φ ω ∧ Phi φ k ω x = y} ≤
        μ.real {ω | (k : ℕ∞) < K φ ω} := by
      calc _ ≤ ∑ x, p x * μ.real {ω | (k : ℕ∞) < K φ ω} :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun ω h => h.1)) (p0 x)
        _ = _ := by rw [← sum_mul, p1, one_mul]
    rw [abs_le]
    constructor <;> linarith
  refine ⟨A, (measureReal_eq_zero_iff).mp fin, fun k _ => B k, fun y => ?_⟩
  -- let `k = j m` tend to infinity
  have near (j : ℕ) : |μ.real {ω | Y φ ω = y} - p y| ≤ 2 * (1 - δ) ^ j := by
    have b := (B (j * m) y).trans (A j)
    have c : |μ.real {ω | Y φ ω = y} - μ.real {ω | K φ ω ≤ (j * m : ℕ) ∧ Y φ ω = y}| ≤
        (1 - δ) ^ j := by
      have lo : μ.real {ω | K φ ω ≤ (j * m : ℕ) ∧ Y φ ω = y} ≤ μ.real {ω | Y φ ω = y} :=
        measureReal_mono (Set.ofPred_subset_ofPred.mpr fun ω h => h.2)
      have up : μ.real {ω | Y φ ω = y} ≤ μ.real {ω | K φ ω ≤ (j * m : ℕ) ∧ Y φ ω = y} +
          μ.real {ω | ((j * m : ℕ) : ℕ∞) < K φ ω} := by
        refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
        intro ω h
        rcases le_or_gt (K φ ω) (j * m : ℕ) with a | a
        · exact Or.inl ⟨a, h⟩
        · exact Or.inr a
      have := A j
      rw [abs_le]
      constructor <;> linarith
    have := abs_sub_le (μ.real {ω | Y φ ω = y}) (μ.real {ω | K φ ω ≤ (j * m : ℕ) ∧ Y φ ω = y}) (p y)
    linarith
  have z : |μ.real {ω | Y φ ω = y} - p y| ≤ 0 :=
    ge_of_tendsto' (by simpa using lim.const_mul 2) near
  exact sub_eq_zero.mp (abs_nonpos_iff.mp z)

end Arche.Lessons.Mixing.FromThePast
