import Mathlib
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
namespace Arche.Lessons.MeasureTheory.Digits

noncomputable section
local notation "I" => Ico (0:ℝ) 1
local notation "P" => (volume.restrict I : Measure ℝ)
local instance : IsProbabilityMeasure P := ⟨by simp⟩

def first (x : ℝ) := ⌊10*x⌋₊
def shift (x : ℝ) := 10*x - first x
def digit : ℕ → ℝ → ℕ
  | 0 => first
  | n+1 => digit n ∘ shift

private lemma mf : Measurable first := (measurable_const.mul measurable_id).nat_floor
private lemma ms : Measurable shift := (measurable_const.mul measurable_id).sub (measurable_of_countable (fun n : ℕ => (n:ℝ)) |>.comp mf)
private lemma md (n) : Measurable (digit n) := by
  induction n with
  | zero => exact mf
  | succ n ih => exact ih.comp ms

private lemma piece (j : ℕ) (hj : j < 10) (B : Set ℝ) (hb : MeasurableSet B) :
    P (first ⁻¹' {j} ∩ shift ⁻¹' B) = ENNReal.ofReal (1/10) * P B := by
  rw [Measure.restrict_apply ((mf (measurableSet_singleton j)).inter (ms hb)),
    Measure.restrict_apply hb]
  have e : (first ⁻¹' {j} ∩ shift ⁻¹' B) ∩ I =
      (fun x : ℝ => 10*x) ⁻¹' ((fun y : ℝ => y + (-(j:ℝ))) ⁻¹' (B ∩ I)) := by
    ext x
    change (first x = j ∧ shift x ∈ B) ∧ x ∈ I ↔
      10*x + -(j:ℝ) ∈ B ∧ 10*x + -(j:ℝ) ∈ I
    rw [← sub_eq_add_neg]
    constructor
    · rintro ⟨⟨h,k⟩,hx⟩
      unfold shift at k
      rw [h] at k
      obtain ⟨lo,up⟩ := (Nat.floor_eq_iff (by linarith [hx.1] : 0 ≤ 10*x)).mp h
      exact ⟨k,by linarith,by linarith⟩
    · rintro ⟨k,l,u⟩
      have j0 : (0:ℝ) ≤ j := by positivity
      have j1 : (j:ℝ)+1 ≤ 10 := by exact_mod_cast hj
      have h : first x = j := (Nat.floor_eq_iff (by linarith : 0 ≤ 10*x)).mpr
        ⟨by linarith,by linarith⟩
      exact ⟨⟨h,by simpa [shift,h] using k⟩,by linarith,by linarith⟩
  rw [e,Real.volume_preimage_mul_left (by norm_num),
    (measurePreserving_add_right volume _).measure_preimage
      (hb.inter measurableSet_Ico).nullMeasurableSet]
  norm_num

private lemma splitFirst (D : Set ℕ) (B : Set ℝ) (hb : MeasurableSet B) :
    P (first ⁻¹' D ∩ shift ⁻¹' B) = P (first ⁻¹' D) * P B := by
  classical
  let s := (Finset.range 10).filter (· ∈ D)
  have calcP (U : Set ℝ) (hu : MeasurableSet U) :
      P (first ⁻¹' D ∩ shift ⁻¹' U) = (∑ _j ∈ s, ENNReal.ofReal (1/10)) * P U := by
    let V := fun j : ℕ => first ⁻¹' {j} ∩ shift ⁻¹' U
    have mv (j) : MeasurableSet (V j) := (mf (measurableSet_singleton _)).inter (ms hu)
    have dis : (↑s : Set ℕ).PairwiseDisjoint V := by
      intro i _ j _ ne
      exact disjoint_left.mpr fun x h k => ne ((show first x = i from h.1).symm.trans k.1)
    have e : first ⁻¹' D ∩ shift ⁻¹' U =ᵐ[P] ⋃ j ∈ s, V j := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with x hx
      have lt : first x < 10 := (Nat.floor_lt (by linarith [hx.1] : 0 ≤ 10*x)).mpr
        (by norm_num; linarith [hx.2])
      simp [V,s,lt]
    rw [measure_congr e,measure_biUnion_finset dis (fun i _ => mv i),Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj =>
      piece j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) U hu
  have e := calcP univ MeasurableSet.univ
  simp only [preimage_univ, inter_univ, measure_univ,mul_one] at e
  rw [calcP B hb,e]

private lemma block (n : ℕ) (D : ℕ → Set ℕ) :
    P (⋂ i ∈ Finset.range n, digit i ⁻¹' D i) =
      ∏ i ∈ Finset.range n, P (first ⁻¹' D i) := by
  induction n generalizing D with
  | zero => simp
  | succ n ih =>
    let B := ⋂ i ∈ Finset.range n, digit i ⁻¹' D (i+1)
    have mb : MeasurableSet B := .iInter fun i => .iInter fun _ =>
      md i (Set.to_countable _).measurableSet
    have e : (⋂ i ∈ Finset.range (n+1), digit i ⁻¹' D i) =
        first ⁻¹' D 0 ∩ shift ⁻¹' B := by
      ext x
      simp only [B,mem_iInter,Finset.mem_range,mem_preimage,mem_inter_iff]
      constructor
      · exact fun h => ⟨h 0 (by omega),fun i hi => h (i+1) (by omega)⟩
      · rintro ⟨h,k⟩ (_|i) hi
        · exact h
        · exact k i (by omega)
    rw [e,splitFirst _ _ mb,Finset.prod_range_succ',mul_comm,ih (fun i => D (i+1))]

private lemma joint (s : Finset ℕ) (D : ℕ → Set ℕ) :
    P (⋂ i ∈ s, digit i ⁻¹' D i) = ∏ i ∈ s, P (first ⁻¹' D i) := by
  let r := Finset.range (s.sup id + 1)
  have sub : s ⊆ r := fun i hi => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  let E := fun i => if i ∈ s then D i else univ
  have e : (⋂ i ∈ s, digit i ⁻¹' D i) = ⋂ i ∈ r, digit i ⁻¹' E i := by
    ext x
    simp only [mem_iInter,mem_preimage]
    exact ⟨fun h i _ => by by_cases a : i ∈ s <;> simp [E,a,h],
      fun h i a => by simpa [E,a] using h i (sub a)⟩
  rw [e,block]
  apply Finset.prod_subset sub
    (f := fun i => P (first ⁻¹' E i)) (by intro i hi h; simp [E,h]) |>.symm.trans
  exact Finset.prod_congr rfl fun i hi => by simp [E,hi]


private lemma law (n : ℕ) (D : Set ℕ) : P (digit n ⁻¹' D) = P (first ⁻¹' D) := by
  simpa using joint {n} (fun _ => D)

/-- x.ana.measure.digits.solution, independence and uniform marginals. -/
theorem uniform :
    iIndepFun digit P ∧ ∀ n j : ℕ, j < 10 → P (digit n ⁻¹' {j}) = ENNReal.ofReal (1/10) := by
  constructor
  · apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro s D _
    rw [joint]
    exact Finset.prod_congr rfl fun i _ => (law i _).symm
  · intro n j hj
    rw [law]
    simpa using piece j hj univ MeasurableSet.univ

/-- x.ana.measure.digits.solution, simultaneous almost sure frequencies. -/
theorem frequencies :
    ∀ᵐ x ∂P, ∀ j : Fin 10, Tendsto (fun n : ℕ =>
      (((Finset.range n).filter fun i => digit i x = j.val).card : ℝ) / n)
      atTop (𝓝 (1/10)) := by
  rw [ae_all_iff]
  intro j
  let u := fun k : ℕ => if k = j.val then (1:ℝ) else 0
  have mu : Measurable u := measurable_of_countable _
  let X := fun i => u ∘ digit i
  have iid : iIndepFun X P := uniform.1.comp (fun _ => u) (fun _ => mu)
  have same (i) : IdentDistrib (digit i) (digit 0) P P := by
    refine ⟨(md i).aemeasurable,(md 0).aemeasurable,?_⟩
    ext D hD
    rw [Measure.map_apply (md i) hD,Measure.map_apply (md 0) hD,law,law]
  let A := fun i => digit i ⁻¹' {j.val}
  have ma (i) : MeasurableSet (A i) := md i (measurableSet_singleton _)
  have ind (i) : X i = (A i).indicator (fun _ => (1:ℝ)) := by
    ext x; simp [X,A,u,indicator]
  have int (i) : Integrable (X i) P := by
    rw [ind]; exact (integrable_const _).indicator (ma i)
  have mean (i) : (∫ x, X i x ∂P) = 1/10 := by
    rw [ind,show (fun _ : ℝ => (1:ℝ)) = 1 from rfl,integral_indicator_one (ma i),Measure.real,uniform.2 i j.val j.isLt,
      ENNReal.toReal_ofReal (by norm_num)]
  have fourth (i) : (∫ x, X i x ^ 4 ∂P) ≤ 1 := by
    have e (x) : X i x ^ 4 = X i x := by simp [X,u]
    simp_rw [e,mean]; norm_num
  have sl := strong_law_ae_real X (int 0) (fun _ _ h => iid.indepFun h)
    (fun i => (same i).comp mu)
  rw [mean] at sl
  filter_upwards [sl] with x hx
  simpa [X,u,← Finset.sum_filter] using hx

/-- x.ana.measure.digits.solution, the half-open interval for a full prefix. -/
theorem cylinder (n : ℕ) (j : ℕ → Fin 10) :
    ∃ a : ℝ, 0 ≤ a ∧ a + 1/10^n ≤ 1 ∧
      {x ∈ I | ∀ i < n, digit i x = (j i).val} = Ico a (a + 1/10^n) := by
  induction n generalizing j with
  | zero => exact ⟨0,by simp,by simp,by simp; rfl⟩
  | succ n ih =>
    obtain ⟨a,ha,up,eq⟩ := ih (fun i => j (i+1))
    let k := (j 0).val
    have kn : (0:ℝ) ≤ k := by positivity
    have ku : (k:ℝ)+1 ≤ 10 := by exact_mod_cast (j 0).isLt
    refine ⟨(k+a)/10,by positivity,?_,?_⟩
    · rw [pow_succ,← div_div]; linarith
    have split (x : ℝ) :
        (∀ i < n+1, digit i x = (j i).val) ↔
        first x = k ∧ ∀ i < n, digit i (shift x) = (j (i+1)).val := by
      constructor
      · exact fun h => ⟨h 0 (by omega),fun i hi => h (i+1) (by omega)⟩
      · rintro ⟨h,t⟩ (_|i) hi
        · exact h
        · exact t i (by omega)
    ext x
    have tail := Set.ext_iff.mp eq (shift x)
    change (shift x ∈ I ∧ ∀ i < n, digit i (shift x) = (j (i+1)).val) ↔
      a ≤ shift x ∧ shift x < a + 1/10^n at tail
    rw [mem_ofPred_eq,split,mem_Ico,pow_succ,← div_div]
    constructor
    · rintro ⟨hx,h,t⟩
      have e := (Nat.floor_eq_iff (by linarith [hx.1] : 0 ≤ 10*x)).mp h
      have y : shift x ∈ I := by
        unfold shift; rw [h]; exact ⟨by linarith [e.1],by linarith [e.2]⟩
      have b := tail.mp ⟨y,t⟩
      unfold shift at b
      rw [h] at b
      constructor <;> linarith [b.1,b.2]
    · rintro ⟨l,u⟩
      have h : first x = k := (Nat.floor_eq_iff (by linarith : 0 ≤ 10*x)).mpr
        ⟨by linarith, by linarith⟩
      refine ⟨⟨by linarith,by linarith⟩,h,(tail.mpr ?_).2⟩
      unfold shift; rw [h]; constructor <;> linarith
