import Arche.Lessons.Martingales.SharedDraws

/-! The law of the sizes of a family that starts with `k` members, for the proof
`prob.martingales.families.proof`. Everything about "the descendants of the children are independent
copies of the process" is proved here: `branch` is the form in which Steps 1 and 4 use it. -/

open MeasureTheory ProbabilityTheory Filter Finset
open Arche.Lessons.Martingales.SharedDraws
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Martingales.FamiliesLaw

/-- `g (n, i)` is the number of children of the member `i` of the generation `n`. -/
abbrev Grid := ℕ × ℕ → ℕ

/-- The sizes of the generations, if the generation `0` has `k` members. -/
def size (k : ℕ) (g : Grid) : ℕ → ℕ
  | 0 => k
  | n + 1 => ∑ i ∈ range (size k g n), g (n, i)

/-- The sizes without the generation `0`. -/
def shift (x : ℕ → ℕ) : ℕ → ℕ := fun n => x (n + 1)

/-- The table of children without the generation `0`. -/
def later (g : Grid) : Grid := fun j => g (j.1 + 1, j.2)

/-- The generations after the first are those of a family that starts with the children. -/
lemma size_later (k : ℕ) (g : Grid) :
    shift (size k g) = size (∑ i ∈ range k, g (0, i)) (later g) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    change ∑ i ∈ range (shift (size k g) n), g (n + 1, i) = _
    rw [ih]
    rfl

lemma measurable_select {Ω β : Type*} {m : MeasurableSpace Ω} [MeasurableSpace β] {N : Ω → ℕ}
    (hN : Measurable N) {f : ℕ → Ω → β} (hf : ∀ k, Measurable (f k)) :
    Measurable fun ω => f (N ω) ω := by
  intro s hs
  have : (fun ω => f (N ω) ω) ⁻¹' s = ⋃ k, N ⁻¹' {k} ∩ f k ⁻¹' s := by ext; simp
  rw [this]
  exact MeasurableSet.iUnion fun k => (hN (measurableSet_singleton k)).inter (hf k hs)

lemma size_measurable (k : ℕ) : Measurable (size k) := by
  refine measurable_pi_iff.mpr fun n => ?_
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact measurable_select ih (f := fun m g => ∑ i ∈ range m, g (n, i)) fun m => by fun_prop

lemma shift_measurable : Measurable shift := by unfold shift; fun_prop
lemma later_measurable : Measurable later := by unfold later; fun_prop

variable (π : Measure ℕ) [IsProbabilityMeasure π]

/-- The law of the sum of `k` independent variables with the law `π`. -/
def κ : ℕ → Measure ℕ
  | 0 => Measure.dirac 0
  | k + 1 => κ k ∗ π

instance (k : ℕ) : IsProbabilityMeasure (κ π k) := by
  induction k with
  | zero => unfold κ; infer_instance
  | succ k ih => unfold κ; infer_instance

lemma κ_one : κ π 1 = π := Measure.dirac_zero_conv π

lemma κ_add (k l : ℕ) : κ π k ∗ κ π l = κ π (k + l) := by
  induction l with
  | zero => exact Measure.conv_dirac_zero _
  | succ l ih =>
    change κ π k ∗ (κ π l ∗ π) = κ π (k + l) ∗ π
    rw [← ih, Measure.conv_assoc]

/-- `κ k` is the law of a sum of `k` independent variables. -/
lemma κ_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℕ} (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (hl : ∀ i, μ.map (X i) = π)
    (k : ℕ) : μ.map (fun ω => ∑ i ∈ range k, X i ω) = κ π k := by
  induction k with
  | zero => simp [κ, Measure.map_const]
  | succ k ih =>
    have ind := hi.indepFun_finsetSum_of_notMem hm (s := range k) (i := k) (by simp)
    have e : (∑ i ∈ range k, X i) = fun ω => ∑ i ∈ range k, X i ω := by ext; simp
    rw [e] at ind
    have := ind.map_add_eq_map_conv_map (Finset.measurable_sum _ fun i _ => hm i) (hm k)
    rw [ih, hl] at this
    simp_rw [sum_range_succ]
    exact this

/-- The law of the table: all entries are independent with the law `π`. -/
def table : Measure Grid := Measure.infinitePi fun _ => π

instance : IsProbabilityMeasure (table π) := by unfold table; infer_instance

lemma table_indep : iIndepFun (fun (j : ℕ × ℕ) (g : Grid) => g j) (table π) :=
  iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id

lemma table_law (j : ℕ × ℕ) : (table π).map (fun g => g j) = π := Measure.infinitePi_map_eval _ j

/-- The law of the sizes of a family that starts with `k` members. -/
def Q (k : ℕ) : Measure (ℕ → ℕ) := (table π).map (size k)

instance (k : ℕ) : IsProbabilityMeasure (Q π k) :=
  (Measure.isProbabilityMeasure_map_iff (size_measurable k).aemeasurable).mpr inferInstance

/-- Independent variables with the law `π` have the law of the table. -/
lemma table_unique {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ × ℕ → Ω → ℕ} (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X μ)
    (hl : ∀ j, μ.map (X j) = π) : μ.map (fun ω j => X j ω) = table π := by
  rw [hi.map_fun_eq_infinitePi_map hm]
  simp_rw [hl]
  rfl

lemma later_law : (table π).map later = table π :=
  table_unique π (X := fun (j : ℕ × ℕ) (g : Grid) => g (j.1 + 1, j.2)) (fun j => by fun_prop)
    ((table_indep π).precomp (g := fun j : ℕ × ℕ => (j.1 + 1, j.2)) fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2)
    fun j => table_law π _

lemma start_measurable (k : ℕ) : MeasurableSet {x : ℕ → ℕ | x 0 = k} :=
  measurable_pi_apply (X := fun _ : ℕ => ℕ) 0 (measurableSet_singleton k)

lemma start (k : ℕ) : ∀ᵐ x ∂(Q π k), x 0 = k := by
  refine (ae_map_iff (size_measurable k).aemeasurable (start_measurable k)).mpr
    (ae_of_all _ fun _ => rfl)

/-- The first generation: with the probability `κ k {c}` it has `c` members, and what follows is a
family that starts with `c` members. -/
lemma first_step (k : ℕ) : (Q π k).map shift = Measure.sum fun c => κ π k {c} • Q π c := by
  ext E hE
  let C (g : Grid) : ℕ := ∑ i ∈ range k, g (0, i)
  have hC : Measurable C := by fun_prop
  have law (c : ℕ) : table π (C ⁻¹' {c}) = κ π k {c} := by
    rw [← κ_sum π (X := fun (i : ℕ) (g : Grid) => g (0, i)) (fun i => by fun_prop)
      ((table_indep π).precomp (g := fun i : ℕ => (0, i)) fun a b h => by simpa using h)
      (fun i => table_law π _) k, Measure.map_apply hC (measurableSet_singleton c)]
  have ind (c : ℕ) : table π (C ⁻¹' {c} ∩ later ⁻¹' (size c ⁻¹' E)) =
      table π (C ⁻¹' {c}) * table π (later ⁻¹' (size c ⁻¹' E)) := by
    have := indep_draws (ξ := fun (j : ℕ × ℕ) (g : Grid) => g j) (fun j => by fun_prop)
      (table_indep π) (S := {j | j.1 = 0}) (T := {j | 0 < j.1})
      (Set.disjoint_left.mpr fun j a b => by simp at a b; omega)
    refine (Indep_iff _ _ _).mp this _ _ ?_ ?_
    · exact (Finset.measurable_sum (range k) fun i _ => draw_measurable
        (ξ := fun (j : ℕ × ℕ) (g : Grid) => g j) (S := {j | j.1 = 0}) (i := (0, i)) rfl)
        (measurableSet_singleton c)
    · refine (@measurable_pi_iff _ _ _ (draws (fun (j : ℕ × ℕ) (g : Grid) => g j) {j | 0 < j.1})
        _ later).mpr (fun j => ?_) (size_measurable c hE)
      exact draw_measurable (ξ := fun (j : ℕ × ℕ) (g : Grid) => g j) (S := {j | 0 < j.1})
        (i := (j.1 + 1, j.2)) (Nat.succ_pos _)
  rw [Measure.map_apply shift_measurable hE, Q,
    Measure.map_apply (size_measurable k) (shift_measurable hE), Measure.sum_apply _ hE]
  have split : size k ⁻¹' (shift ⁻¹' E) = ⋃ c, C ⁻¹' {c} ∩ later ⁻¹' (size c ⁻¹' E) := by
    ext g
    simp [size_later, C]
  rw [split, measure_iUnion]
  · refine tsum_congr fun c => ?_
    rw [ind, law, ← Measure.map_apply later_measurable (size_measurable c hE), later_law,
      smul_apply, Q, Measure.map_apply (size_measurable c) hE, smul_eq_mul]
  · intro a b h
    exact Set.disjoint_left.mpr fun g x y => h (x.1.symm.trans y.1)
  · exact fun c => (hC (measurableSet_singleton c)).inter (later_measurable (size_measurable c hE))

/-- The sizes `s 0, …, s n` at the beginning. -/
def cyl (n : ℕ) (s : ℕ → ℕ) : Set (ℕ → ℕ) := {x | ∀ i ≤ n, x i = s i}

lemma cyl_measurable (n : ℕ) (s : ℕ → ℕ) : MeasurableSet (cyl n s) := by
  have : cyl n s = ⋂ i ∈ Set.Iic n, (fun x : ℕ → ℕ => x i) ⁻¹' {s i} := by ext; simp [cyl]
  rw [this]
  exact MeasurableSet.biInter (Set.to_countable _) fun i _ =>
    (measurable_pi_apply i) (measurableSet_singleton _)

lemma cyl_succ {n : ℕ} {s x : ℕ → ℕ} (h : x 0 = s 0) :
    x ∈ cyl (n + 1) s ↔ shift x ∈ cyl n (shift s) := by
  constructor
  · exact fun a i hi => a (i + 1) (by omega)
  · intro a i hi
    cases i with
    | zero => exact h
    | succ i => exact a i (by omega)

/-- Two families side by side: the sums of the sizes are those of one family. -/
lemma sum_cyl (n : ℕ) : ∀ (k l : ℕ) (s : ℕ → ℕ),
    (Q π k ∗ Q π l) (cyl n s) = Q π (k + l) (cyl n s) := by
  have edge (m : ℕ) (k l : ℕ) (s : ℕ → ℕ) (h : k + l ≠ s 0) :
      (Q π k ∗ Q π l) (cyl m s) = 0 ∧ Q π (k + l) (cyl m s) = 0 := by
    constructor
    · rw [Measure.conv, Measure.map_apply (by fun_prop) (cyl_measurable m s)]
      refine measure_mono_null ?_ (ae_iff.mp ((Measure.quasiMeasurePreserving_fst.ae (start π k)).and
        (Measure.quasiMeasurePreserving_snd.ae (start π l))))
      intro z hz hc
      have := hz 0 (Nat.zero_le m)
      simp only [Pi.add_apply, hc.1, hc.2] at this
      exact h this
    · refine measure_mono_null ?_ (ae_iff.mp (start π (k + l)))
      intro z hz hc
      exact h (hc.symm.trans (hz 0 (Nat.zero_le m)))
  induction n with
  | zero =>
    intro k l s
    by_cases h : k + l = s 0
    · have full (ν : Measure (ℕ → ℕ)) [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x 0 = k + l) :
          ν (cyl 0 s) = 1 := by
        refine (prob_compl_eq_zero_iff (cyl_measurable 0 s)).mp
          (measure_mono_null (t := {x | ¬ x 0 = k + l}) (fun x hx hc => hx fun i hi => ?_)
            (ae_iff.mp hν))
        rw [Nat.le_zero.mp hi, hc, h]
      rw [full (Q π (k + l)) (start π _), full]
      refine (ae_map_iff (by fun_prop) (start_measurable (k + l))).mpr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (start π k),
        Measure.quasiMeasurePreserving_snd.ae (start π l)] with z a b
      simp [a, b]
    · rw [(edge 0 k l s h).1, (edge 0 k l s h).2]
  | succ n ih =>
    intro k l s
    by_cases h : k + l = s 0
    · have hs := shift_measurable
      have hc := cyl_measurable n (shift s)
      have left : (Q π k ∗ Q π l) (cyl (n + 1) s) =
          ((Q π k).map shift ∗ (Q π l).map shift) (cyl n (shift s)) := by
        rw [Measure.conv, Measure.conv, Measure.map_prod_map _ _ hs hs,
          Measure.map_apply (by fun_prop) (cyl_measurable _ s),
          Measure.map_map (by fun_prop) (hs.prodMap hs),
          Measure.map_apply ((by fun_prop : Measurable fun z : (ℕ → ℕ) × (ℕ → ℕ) => z.1 + z.2).comp
            (hs.prodMap hs)) hc]
        refine measure_congr ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (start π k),
          Measure.quasiMeasurePreserving_snd.ae (start π l)] with z a b
        exact cyl_succ (s := s) (x := z.1 + z.2) (by simp [a, b, h])
      have right : Q π (k + l) (cyl (n + 1) s) = (Q π (k + l)).map shift (cyl n (shift s)) := by
        rw [Measure.map_apply hs hc]
        refine measure_congr ?_
        filter_upwards [start π (k + l)] with z a
        exact cyl_succ (a.trans h)
      rw [left, right, first_step, first_step, first_step, Measure.sum_apply _ hc, Measure.conv,
        Measure.prod_sum, Measure.map_sum (by fun_prop), Measure.sum_apply _ hc]
      -- both sides are the mean of `Q e` over `e` with the law `κ (k + l)`
      have term (c d : ℕ) : (((κ π k {c} • Q π c).prod (κ π l {d} • Q π d)).map
          fun z => z.1 + z.2) (cyl n (shift s)) =
          κ π k {c} * (κ π l {d} * Q π (c + d) (cyl n (shift s))) := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.map_smul _ (by fun_prop),
          Measure.map_smul _ (by fun_prop), smul_apply, smul_apply,
          smul_eq_mul, smul_eq_mul, ← ih c d]
        rfl
      simp_rw [term, smul_apply, smul_eq_mul]
      rw [tsum_prod (f := fun c d => κ π k {c} * (κ π l {d} * Q π (c + d) (cyl n (shift s))))]
      have := Measure.lintegral_conv (μ := κ π k) (ν := κ π l)
        (measurable_from_top (f := fun e => Q π e (cyl n (shift s))))
      rw [κ_add, lintegral_countable', lintegral_countable'] at this
      simp_rw [lintegral_countable'] at this
      simp_rw [mul_comm (κ π (k + l) {_}), this, ENNReal.tsum_mul_left, mul_comm (κ π k {_})]
      refine tsum_congr fun c => ?_
      congr 1
      exact tsum_congr fun d => mul_comm _ _
    · rw [(edge _ k l s h).1, (edge _ k l s h).2]

lemma sum_law (k l : ℕ) : Q π k ∗ Q π l = Q π (k + l) := by
  have gen : (inferInstance : MeasurableSpace (ℕ → ℕ)) =
      MeasurableSpace.generateFrom {A | ∃ n s, A = cyl n s} := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      rintro _ ⟨B, _, rfl⟩
      have : (fun x : ℕ → ℕ => x i) ⁻¹' B =
          ⋃ h : {h : Fin (i + 1) → ℕ // h (Fin.last i) ∈ B},
            cyl i fun j => if e : j < i + 1 then h.1 ⟨j, e⟩ else 0 := by
        ext x
        simp only [Set.mem_preimage, Set.mem_iUnion, cyl, Set.mem_ofPred]
        constructor
        · intro hx
          exact ⟨⟨fun j => x j, hx⟩, fun j hj => by simp [Nat.lt_succ_of_le hj]⟩
        · rintro ⟨h, hx⟩
          have := hx i le_rfl
          simp only [Nat.lt_succ_self, dite_true] at this
          rw [this]
          exact h.2
      rw [this]
      exact MeasurableSet.iUnion fun h => MeasurableSpace.measurableSet_generateFrom ⟨_, _, rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨n, s, rfl⟩
      exact cyl_measurable n s
  refine ext_of_generate_finite _ gen ?_ ?_ (by simp)
  · rintro _ ⟨n, s, rfl⟩ _ ⟨m, t, rfl⟩ ⟨x, hx, hy⟩
    refine ⟨max n m, x, ?_⟩
    ext y
    constructor
    · rintro ⟨a, b⟩ i hi
      rcases le_max_iff.mp hi with h | h
      · rw [a i h, hx i h]
      · rw [b i h, hy i h]
    · intro a
      exact ⟨fun i hi => (a i (hi.trans (le_max_left _ _))).trans (hx i hi),
        fun i hi => (a i (hi.trans (le_max_right _ _))).trans (hy i hi)⟩
  · rintro _ ⟨n, s, rfl⟩
    exact sum_cyl π n k l s

/-- An event that holds for a family exactly if it holds for the families of all children: its
probability `u` satisfies `P(E for the generations 1, 2, …) = ∑ p_c u^c`. -/
lemma branch {E : Set (ℕ → ℕ)} (hE : MeasurableSet E) (h0 : 0 ∈ E)
    (hadd : ∀ x y, x + y ∈ E ↔ x ∈ E ∧ y ∈ E) :
    Q π 1 (shift ⁻¹' E) = ∑' c, π {c} * Q π 1 E ^ c := by
  have none : Q π 0 E = 1 := by
    have : size 0 = fun _ => 0 := by
      funext g n
      induction n with
      | zero => rfl
      | succ n ih => simp [size, ih]
    rw [Q, this, Measure.map_const]
    simp [h0]
  have pow (c : ℕ) : Q π c E = Q π 1 E ^ c := by
    induction c with
    | zero => rw [none, pow_zero]
    | succ c ih =>
      rw [← sum_law, Measure.conv, Measure.map_apply (by fun_prop) hE, pow_succ, ← ih,
        ← Measure.prod_prod]
      congr 1
      ext z
      exact hadd _ _
  rw [← Measure.map_apply shift_measurable hE, first_step, Measure.sum_apply _ hE]
  refine tsum_congr fun c => ?_
  rw [smul_apply, smul_eq_mul, κ_one, pow]

end Arche.Lessons.Martingales.FamiliesLaw
