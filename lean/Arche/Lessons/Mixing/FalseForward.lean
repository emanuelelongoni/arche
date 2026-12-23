import Arche.Lessons.Mixing.FromThePast
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecificLimits.Basic

/-! Coalescence in the forward order. The states 1, 2 of the text are `0, 1 : Fin 2`. -/

namespace Arche.Lessons.Mixing.FalseForward
open MeasureTheory ProbabilityTheory Finset FromThePast

/-- The composition `φ_k ∘ ⋯ ∘ φ₁`, in which `φ_k` acts last. -/
def fwd {S Ω : Type} (φ : ℕ → Ω → S → S) : ℕ → Ω → S → S
  | 0, _ => id
  | k + 1, ω => φ k ω ∘ fwd φ k ω

/-- The least `k ≥ 1` with `φ_k ∘ ⋯ ∘ φ₁` constant. -/
noncomputable def L {S Ω : Type} (φ : ℕ → Ω → S → S) (ω : Ω) : ℕ∞ :=
  sInf {n | ∃ k : ℕ, n = k ∧ 1 ≤ k ∧ Const (fwd φ k ω)}

/-- The value of the forward composition at the time `L`. -/
noncomputable def Z {S Ω : Type} [Nonempty S] (φ : ℕ → Ω → S → S) (ω : Ω) : S :=
  fwd φ (L φ ω).toNat ω (Classical.arbitrary S)

/-- `p` is a stationary distribution of `P`. -/
def Stat {S : Type} [Fintype S] (P : S → S → ℝ) (p : S → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ ∀ y, ∑ x, p x * P x y = p y

/-- The claim of prob.mixing.false-forward. -/
def Claim : Prop :=
  ∀ (S Ω : Type) [Fintype S] [Nonempty S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : ℕ → Ω → S → S)
    (P : S → S → ℝ) (p : S → ℝ),
    (∀ q, Stat P q ↔ q = p) → (∀ i, Measurable (φ i)) → iIndepFun φ μ →
    (∀ i, IdentDistrib (φ i) (φ 0) μ μ) → (∀ x y, μ.real {ω | φ 0 ω x = y} = P x y) →
    μ {ω | L φ ω = ⊤} = 0 → ∀ y, μ.real {ω | Z φ ω = y} = p y

def a : Fin 2 → Fin 2 := fun _ => 0
def b : Fin 2 → Fin 2 := ![1, 0]

lemma a_ne_b : a ≠ b := by decide
lemma b_b : b ∘ b = id := by decide
lemma b_not : ¬ Const b := by unfold Const; decide
lemma id_not : ¬ Const (id : Fin 2 → Fin 2) := by unfold Const; decide

/-- The matrix of the witness. -/
noncomputable def P : Fin 2 → Fin 2 → ℝ := ![![1/2, 1/2], ![1, 0]]
noncomputable def p : Fin 2 → ℝ := ![2/3, 1/3]

/-- Step 1: the only stationary distribution. -/
lemma stat (q : Fin 2 → ℝ) : Stat P q ↔ q = p := by
  constructor
  · rintro ⟨_, s, e⟩
    have e1 := e 1
    simp [Fin.sum_univ_two, P] at s e1
    funext i
    fin_cases i <;> simp [p] <;> linarith
  · rintro rfl
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · fin_cases i <;> norm_num [p]
    · simp [p, Fin.sum_univ_two]; norm_num
    · fin_cases i <;> simp [p, P, Fin.sum_univ_two] <;> norm_num

section
variable {Ω : Type} {φ : ℕ → Ω → Fin 2 → Fin 2}

/-- The map `a` occurs for the first time as `φ_{n+1}`. -/
def First (φ : ℕ → Ω → Fin 2 → Fin 2) (n : ℕ) : Set Ω := {ω | (∀ i < n, φ i ω = b) ∧ φ n ω = a}

/-- The powers of `b`. -/
def pow (k : ℕ) : Fin 2 → Fin 2 := if Even k then id else b

lemma pow_not (k : ℕ) : ¬ Const (pow k) := by
  unfold pow; split_ifs
  · exact id_not
  · exact b_not

lemma pow_succ (k : ℕ) : b ∘ pow k = pow (k + 1) := by
  by_cases h : Even k <;> simp [pow, h, Nat.even_add_one, b_b]

lemma fwd_pow {ω : Ω} {k : ℕ} (h : ∀ i < k, φ i ω = b) : fwd φ k ω = pow k := by
  induction k with
  | zero => simp [fwd, pow]
  | succ k ih => rw [fwd, h k (by omega), ih fun i hi => h i (by omega), pow_succ]

lemma run_pow {f : ℕ → Fin 2 → Fin 2} {c k : ℕ} (h : ∀ i, c ≤ i → i < c + k → f i = b) :
    run f c k = pow k := by
  induction k generalizing c with
  | zero => simp [run, pow]
  | succ k ih =>
    rw [run, h c le_rfl (by omega), ih fun i h1 h2 => h i (by omega) (by omega), pow_succ]

lemma least {n : ℕ} {Q : ℕ → Prop} (h : Q (n + 1)) (l : ∀ k ≤ n, ¬ Q k) :
    sInf {m : ℕ∞ | ∃ k : ℕ, m = k ∧ 1 ≤ k ∧ Q k} = (n + 1 : ℕ) := by
  apply le_antisymm
  · exact sInf_le (show _ ∈ {m : ℕ∞ | ∃ k : ℕ, m = k ∧ 1 ≤ k ∧ Q k} from
      ⟨n + 1, rfl, by omega, h⟩)
  apply le_sInf
  rintro _ ⟨k, rfl, -, hk⟩
  by_contra c
  exact l k (by have : k < n + 1 := by exact_mod_cast not_le.mp c
                omega) hk

/-- Step 2: `L` is the first place of `a`, and the value is 1. -/
lemma fwd_value {n : ℕ} {ω : Ω} (h : ω ∈ First φ n) : L φ ω = (n + 1 : ℕ) ∧ Z φ ω = 0 := by
  have e : L φ ω = (n + 1 : ℕ) := by
    refine least (Q := fun k => Const (fwd φ k ω)) ⟨0, fun x => ?_⟩ fun k hk => ?_
    · rw [fwd, h.2]; rfl
    · rw [fwd_pow fun i hi => h.1 i (by omega)]; exact pow_not k
  refine ⟨e, ?_⟩
  rw [Z, e, ENat.toNat_natCast, fwd, h.2]; rfl

/-- Step 3: `K` is the first place of `a`, and the value is that of `b^(K-1) ∘ a`. -/
lemma past_value {n : ℕ} {ω : Ω} (h : ω ∈ First φ n) :
    K φ ω = (n + 1 : ℕ) ∧ Y φ ω = pow n 0 := by
  have v : Phi φ (n + 1) ω = pow n ∘ a := by
    rw [Phi, run_add, run_pow fun i _ hi => h.1 i (by omega)]
    simp only [run, zero_add, h.2, Function.comp_id]
  have e : K φ ω = (n + 1 : ℕ) := by
    refine least (Q := fun k => Const (Phi φ k ω)) ⟨pow n 0, fun x => ?_⟩ fun k hk => ?_
    · rw [v]; rfl
    · rw [Phi, run_pow fun i _ hi => h.1 i (by omega)]; exact pow_not k
  refine ⟨e, ?_⟩
  rw [Y, e, ENat.toNat_natCast, v]; rfl

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma all_b (hi : iIndepFun φ μ) (hb : ∀ i, μ.real {ω | φ i ω = b} = 1 / 2) (n : ℕ) :
    μ.real {ω | ∀ i < n, φ i ω = b} = (1 / 2) ^ n := by
  have h := hi.measure_inter_preimage_eq_mul (range n) (sets := fun _ => {b})
    fun _ _ => .of_discrete
  have e : {ω | ∀ i < n, φ i ω = b} = ⋂ i ∈ range n, φ i ⁻¹' {b} := by ext; simp
  rw [measureReal_def, e, h, ENNReal.toReal_prod]
  exact (prod_congr rfl fun i _ => hb i).trans (by simp)

omit [IsProbabilityMeasure μ] in
lemma first_prob (hi : iIndepFun φ μ) (ha : ∀ i, μ.real {ω | φ i ω = a} = 1 / 2)
    (hb : ∀ i, μ.real {ω | φ i ω = b} = 1 / 2) (n : ℕ) :
    μ.real (First φ n) = (1 / 2) ^ (n + 1) := by
  have h := hi.measure_inter_preimage_eq_mul (range (n + 1))
    (sets := fun i => if i < n then {b} else {a}) fun _ _ => .of_discrete
  have e : First φ n = ⋂ i ∈ range (n + 1), φ i ⁻¹' (if i < n then {b} else {a}) := by
    ext ω
    simp only [First, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨h, h'⟩ i hi
      by_cases c : i < n
      · simp [c, h i c]
      · simp [show i = n by omega, h']
    · intro h
      exact ⟨fun i hi => by simpa [hi] using h i (by omega), by simpa using h n (by omega)⟩
  rw [measureReal_def, e, h, ENNReal.toReal_prod, prod_range_succ]
  have s : ∏ i ∈ range n, (μ (φ i ⁻¹' (if i < n then {b} else {a}))).toReal = (1 / 2) ^ n := by
    rw [prod_congr rfl (g := fun _ => (1 / 2 : ℝ)) fun i hi => ?_]
    · simp
    · rw [ite_eq_left (Finset.mem_range.mp hi)]; exact hb i
  rw [s, ite_eq_right (lt_irrefl n), _root_.pow_succ]
  exact congrArg _ (ha n)

/-- With probability 1 the map `a` occurs. -/
lemma occurs (hm : ∀ i, Measurable (φ i)) (hi : iIndepFun φ μ)
    (ha : ∀ i, μ.real {ω | φ i ω = a} = 1 / 2)
    (hb : ∀ i, μ.real {ω | φ i ω = b} = 1 / 2) : ∀ᵐ ω ∂μ, ∃ n, ω ∈ First φ n := by
  have two : ∀ᵐ ω ∂μ, ∀ i, φ i ω = a ∨ φ i ω = b := by
    rw [ae_all_iff]
    intro i
    have ms (g) : MeasurableSet {ω | φ i ω = g} := hm i (.of_discrete (s := {g}))
    refine (measureReal_eq_zero_iff).mp
      ((probReal_compl_eq_one_sub (s := {ω | φ i ω = a} ∪ {ω | φ i ω = b})
        ((ms a).union (ms b))).trans ?_)
    rw [measureReal_union ?_ (ms b), ha, hb]
    · norm_num
    exact Set.disjoint_left.mpr fun ω (h : _ = a) (h' : _ = b) => a_ne_b (h.symm.trans h')
  have never : μ {ω | ∀ i, φ i ω = b} = 0 := by
    rw [← measureReal_eq_zero_iff]
    refine le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) fun n => ?_) measureReal_nonneg
    rw [← all_b hi hb n]
    exact measureReal_mono (Set.ofPred_subset_ofPred.mpr fun ω h i _ => h i)
  have nn : ∀ᵐ ω ∂μ, ¬ ∀ i, φ i ω = b := by rw [ae_iff]; simpa using never
  filter_upwards [two, nn] with ω h1 h2
  push Not at h2
  classical
  refine ⟨Nat.find h2, fun i hi => ?_, (h1 _).resolve_right (Nat.find_spec h2)⟩
  exact not_not.mp (Nat.find_min h2 hi)

/-- The two values on every probability space that carries the independent maps. -/
theorem values (hm : ∀ i, Measurable (φ i)) (hi : iIndepFun φ μ)
    (ha : ∀ i, μ.real {ω | φ i ω = a} = 1 / 2)
    (hb : ∀ i, μ.real {ω | φ i ω = b} = 1 / 2) :
    (μ {ω | L φ ω = ⊤} = 0 ∧ μ.real {ω | Z φ ω = 0} = 1 ∧ μ.real {ω | Z φ ω = 1} = 0) ∧
    (μ {ω | K φ ω = ⊤} = 0 ∧ μ.real {ω | Y φ ω = 0} = 2 / 3 ∧
      μ.real {ω | Y φ ω = 1} = 1 / 3) := by
  have oc := occurs hm hi ha hb
  have L0 : ∀ᵐ ω ∂μ, L φ ω ≠ ⊤ := by
    filter_upwards [oc] with ω ⟨n, h⟩
    rw [(fwd_value h).1]; exact ENat.natCast_ne_top _
  have K0 : ∀ᵐ ω ∂μ, K φ ω ≠ ⊤ := by
    filter_upwards [oc] with ω ⟨n, h⟩
    rw [(past_value h).1]; exact ENat.natCast_ne_top _
  have Z0 : ∀ᵐ ω ∂μ, Z φ ω = 0 := by
    filter_upwards [oc] with ω ⟨n, h⟩
    exact (fwd_value h).2
  have mF (n : ℕ) : MeasurableSet (First φ n) := by
    have e : First φ n = (⋂ i ∈ range n, φ i ⁻¹' {b}) ∩ φ n ⁻¹' {a} := by ext; simp [First]
    rw [e]
    exact (Finset.measurableSet_biInter _ fun i _ => hm i .of_discrete).inter (hm n .of_discrete)
  have dF : Pairwise (Function.onFun Disjoint (First φ)) := by
    intro m n ne
    refine Set.disjoint_left.mpr fun ω h h' => ?_
    rcases lt_or_gt_of_ne ne with l | l
    · exact a_ne_b (h.2.symm.trans (h'.1 m l))
    · exact a_ne_b (h'.2.symm.trans (h.1 n l))
  -- the value is 1 exactly if `K = n + 1` is odd
  have parity (c : ℕ) (hc : c < 2) (v : Fin 2) (hv : ∀ n, pow n 0 = v ↔ n % 2 = c) :
      μ.real {ω | Y φ ω = v} = (1 / 2) ^ (c + 1) * (4 / 3) := by
    have e : {ω | Y φ ω = v} =ᵐ[μ] ⋃ m : ℕ, First φ (2 * m + c) := by
      filter_upwards [oc] with ω ⟨n, h⟩
      refine ⟨fun (h' : Y φ ω = v) => ?_, fun h' => ?_⟩
      · rw [(past_value h).2, hv] at h'
        exact Set.mem_iUnion.mpr ⟨n / 2, by rwa [← h', Nat.div_add_mod]⟩
      · obtain ⟨m, h'⟩ := Set.mem_iUnion.mp h'
        exact (past_value h').2.trans ((hv _).mpr (by omega))
    have s : HasSum (fun m : ℕ => (1 / 2 : ℝ) ^ (2 * m + c + 1)) ((1 / 2) ^ (c + 1) * (4 / 3)) := by
      have g := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
        ((1 / 2 : ℝ) ^ (c + 1))
      convert g using 1
      · funext m
        rw [show 2 * m + c + 1 = (c + 1) + 2 * m by ring, pow_add, pow_mul]; norm_num
      · norm_num
    rw [measureReal_congr e, measureReal_def, measure_iUnion
      (fun m n ne => by
        have h := dF (show 2 * m + c ≠ 2 * n + c by omega)
        exact h) fun m => mF _]
    have t (m : ℕ) : μ (First φ (2 * m + c)) = ENNReal.ofReal ((1 / 2) ^ (2 * m + c + 1)) := by
      rw [← first_prob hi ha hb, ofReal_measureReal]
    simp_rw [t]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) s.summable, s.tsum_eq,
      ENNReal.toReal_ofReal (by positivity)]
  refine ⟨⟨by simpa [ae_iff] using L0, ?_, ?_⟩, by simpa [ae_iff] using K0, ?_, ?_⟩
  · rw [← probReal_univ (μ := μ)]
    exact measureReal_congr (Z0.mono fun ω h => ⟨fun _ => trivial, fun _ => h⟩)
  · rw [measureReal_eq_zero_iff]
    refine measure_mono_null (Set.ofPred_subset_ofPred.mpr fun ω h => ?_) Z0
    intro (h' : Z φ ω = 0)
    exact absurd (h.symm.trans h') (by decide)
  · rw [parity 0 (by norm_num) 0 fun n => ?_]
    · norm_num
    · rcases Nat.even_or_odd n with h | h
      · simp [pow, h, Nat.even_iff.mp h]
      · simp [pow, Nat.not_even_iff_odd.mpr h, Nat.odd_iff.mp h, b]
  · rw [parity 1 (by norm_num) 1 fun n => ?_]
    · norm_num
    · rcases Nat.even_or_odd n with h | h
      · simp [pow, h, Nat.even_iff.mp h]
      · simp [pow, Nat.not_even_iff_odd.mpr h, Nat.odd_iff.mp h, b]

end

/-- One random map: `a` or `b`, each with probability `1/2`. -/
noncomputable def coin : Measure (Fin 2 → Fin 2) :=
  (2⁻¹ : ENNReal) • Measure.dirac a + (2⁻¹ : ENNReal) • Measure.dirac b

instance : IsProbabilityMeasure coin := ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

lemma coin_real (s : Set (Fin 2 → Fin 2)) [DecidablePred (· ∈ s)] :
    coin.real s = (if a ∈ s then 1 / 2 else 0) + if b ∈ s then 1 / 2 else 0 := by
  by_cases h : a ∈ s <;> by_cases h' : b ∈ s <;>
    simp [coin, measureReal_def, h, h', ENNReal.inv_two_add_inv_two]
  norm_num

/-- prob.mixing.false-forward.witness. The random maps exist, with the matrix `P`, whose only
stationary distribution is `p = (2/3, 1/3)`; the forward value is almost surely the state 1; the
value from the past has the distribution `p`. So the claim is false. -/
theorem witness :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (φ : ℕ → Ω → Fin 2 → Fin 2), (∀ i, Measurable (φ i)) ∧ iIndepFun φ μ ∧
      (∀ i, IdentDistrib (φ i) (φ 0) μ μ) ∧
      (∀ x y, μ.real {ω | φ 0 ω x = y} = P x y) ∧ (∀ q, Stat P q ↔ q = p) ∧
      μ {ω | L φ ω = ⊤} = 0 ∧ μ.real {ω | Z φ ω = 0} = 1 ∧ μ.real {ω | Z φ ω = 1} = 0 ∧
      μ {ω | K φ ω = ⊤} = 0 ∧ ∀ y, μ.real {ω | Y φ ω = y} = p y) ∧ ¬ Claim := by
  let μ := Measure.infinitePi fun _ : ℕ => coin
  let φ : ℕ → (ℕ → Fin 2 → Fin 2) → Fin 2 → Fin 2 := fun i ω => ω i
  have hm (i) : Measurable (φ i) := measurable_pi_apply i
  have hi : iIndepFun φ μ := iIndepFun_infinitePi (X := fun _ ω => ω) fun _ => measurable_id
  have law (i) : μ.map (φ i) = coin := Measure.infinitePi_map_eval _ i
  have hd (i) : IdentDistrib (φ i) (φ 0) μ μ :=
    ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (law i).trans (law 0).symm⟩
  have pr (i) (s : Set (Fin 2 → Fin 2)) : μ.real (φ i ⁻¹' s) = coin.real s := by
    rw [measureReal_def, ← Measure.map_apply (hm i) .of_discrete, law]; rfl
  have ha (i) : μ.real {ω | φ i ω = a} = 1 / 2 :=
    (pr i {a}).trans (by simp [coin_real, a_ne_b.symm])
  have hb (i) : μ.real {ω | φ i ω = b} = 1 / 2 :=
    (pr i {b}).trans (by simp [coin_real, a_ne_b])
  have hP (x y) : μ.real {ω | φ 0 ω x = y} = P x y := by
    refine (pr 0 {g | g x = y}).trans ?_
    rw [coin_real]
    fin_cases x <;> fin_cases y <;> norm_num [a, b, P]
  obtain ⟨⟨l, z0, z1⟩, k, y0, y1⟩ := values hm hi ha hb
  refine ⟨⟨_, _, μ, inferInstance, φ, hm, hi, hd, hP, stat, l, z0, z1, k, fun y => ?_⟩, fun c => ?_⟩
  · fin_cases y
    · exact y0
    · exact y1
  · have := c _ _ μ φ P p stat hm hi hd hP l 1
    rw [z1] at this
    norm_num [p] at this

end Arche.Lessons.Mixing.FalseForward
