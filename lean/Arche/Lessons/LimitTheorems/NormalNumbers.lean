import Mathlib
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.LimitTheorems.NormalNumbers

def μ : Measure ℝ := volume.restrict (Set.Ico 0 1)
instance : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ico]⟩
variable {b : ℕ} [NeZero b]

def digit (b : ℕ) [NeZero b] (i : ℕ) (x : ℝ) := Real.digits x b i

lemma md (i : ℕ) : Measurable (digit b i) := by
  exact (measurable_of_countable (Fin.ofNat b)).comp
    (show Measurable (fun x : ℝ => ⌊x * b ^ (i+1)⌋₊) by fun_prop)

def initialDigits (b : ℕ) [NeZero b] (n : ℕ) (x : ℝ) (i : Fin n) := digit b i x

lemma mp (n : ℕ) : Measurable (initialDigits b n) := Measurable.of_eval fun i => md i

lemma cell (n : ℕ) (w : Fin n → Fin b) :
    μ (initialDigits b n ⁻¹' {w}) ≤ 1 / (b:ℝ≥0∞)^n := by
  let A := (initialDigits b n ⁻¹' {w}) ∩ Set.Ico (0:ℝ) 1
  unfold μ
  rw [Measure.restrict_apply ((mp n) (measurableSet_singleton w))]
  change volume A ≤ _
  by_cases ha : A.Nonempty
  · obtain ⟨x,hx⟩ := ha
    let u : ℝ := ⌊(b:ℝ)^n*x⌋₊
    have hb : 0 < (b:ℝ)^n := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)) _
    have sub : A ⊆ Set.Ico (u / b^n) ((u+1)/b^n) := by
      intro y hy
      have e : initialDigits b n x = initialDigits b n y := (show initialDigits b n x = w from hx.1).trans
        (show initialDigits b n y = w from hy.1).symm
      have hf : u = (⌊(b:ℝ)^n*y⌋₊ : ℝ) := by
        unfold u
        rw [← Real.ofDigits_digits_sum_eq (b := b) hx.2, ← Real.ofDigits_digits_sum_eq (b := b) hy.2]
        congr 1
        apply sum_congr rfl
        intro i hi
        have h : Real.digits x b i = Real.digits y b i :=
          congrFun e ⟨i,mem_range.mp hi⟩
        simp [Real.ofDigitsTerm,h]
      rw [Set.mem_Ico,div_le_iff₀ hb,lt_div_iff₀ hb,hf,mul_comm y]
      exact ⟨Nat.floor_le (mul_nonneg hb.le hy.2.1),Nat.lt_floor_add_one _⟩
    apply (measure_mono sub).trans
    rw [Real.volume_Ico, ← sub_div, add_sub_cancel_left, ENNReal.ofReal_div_of_pos hb]
    simp
  · simp [Set.not_nonempty_iff_eq_empty.mp ha]

def U (b : ℕ) := uniformOn (Set.univ : Set (Fin b))
instance : IsProbabilityMeasure (U b) := by unfold U; infer_instance

lemma joint (n : ℕ) : μ.map (initialDigits b n) = Measure.pi (fun _ : Fin n => U b) := by
  have : IsProbabilityMeasure (μ.map (initialDigits b n)) := ⟨by rw [Measure.map_apply (mp n) MeasurableSet.univ]; simp⟩
  apply Measure.eq_of_le_of_isProbabilityMeasure
  apply Measure.le_iff.mpr
  intro s _
  have e (ν : Measure (Fin n → Fin b)) : ν s = ∑' w : s, ν {w.val} :=
    (tsum_measure_preimage_singleton (f := id) (μ := ν) (Set.to_countable s)
      (fun _ _ => measurableSet_singleton _)).symm
  rw [e,e (Measure.pi _)]
  apply tsum_le_tsum
  intro w
  simp only [Measure.map_apply (mp n) (measurableSet_singleton _),
    Measure.pi_singleton,U,uniformOn_univ, Measure.count_singleton,Fintype.card_fin,
    prod_const,card_univ,one_div]
  simpa only [one_div,ENNReal.inv_pow] using cell n w.val


lemma single (i : ℕ) : μ.map (digit b i) = U b := by
  let j : Fin (i+1) := ⟨i,by omega⟩
  have h : MeasurePreserving (initialDigits b (i+1)) μ (Measure.pi (fun _ => U b)) :=
    ⟨mp _,joint _⟩
  exact ((measurePreserving_eval _ j).comp h).map_eq

lemma independent : iIndepFun (digit b) μ := by
  apply iIndepFun_iff_finset.mpr
  intro s
  let n := s.sup id + 1
  let g : s → Fin n := fun i => ⟨i, Nat.lt_succ_of_le (le_sup (f := id) i.property)⟩
  have hg : Function.Injective g := fun i j h => Subtype.ext (congrArg Fin.val h)
  have hi : iIndepFun (fun i : Fin n => digit b i) μ := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (md _).aemeasurable)).mpr
    simp_rw [single]
    exact joint n
  exact hi.precomp (g := g) hg

variable {m : ℕ}
def block (w : Fin m → Fin b) (k : ℕ) :=
  {x : ℝ | (fun i : Fin m => digit b (k+i) x) = w}

lemma mb (w : Fin m → Fin b) (k : ℕ) : MeasurableSet (block w k) :=
  (Measurable.of_eval (f := fun x (i : Fin m) => digit b (k+i) x) (fun i : Fin m => md (b := b) (k+i))) (measurableSet_singleton w)

lemma prob (w : Fin m → Fin b) (k : ℕ) : μ.real (block w k) = 1/(b:ℝ)^m := by
  have hi := (independent (b := b)).precomp
    (g := fun i : Fin m => k+i) (fun _ _ h => Fin.ext (Nat.add_left_cancel h))
  have he := hi.map_fun_eq_pi_map (fun _ => (md _).aemeasurable)
  simp_rw [single] at he
  have eq := congrArg (fun ν : Measure (Fin m → Fin b) => ν {w}) he
  simp only [Measure.map_apply (Measurable.of_eval (f := fun x (i : Fin m) => digit b (k+i) x) (fun i : Fin m => md (b := b) (k+i)))
    (measurableSet_singleton w), Measure.pi_singleton,U,uniformOn_univ, Measure.count_singleton,
    Fintype.card_fin,prod_const,card_univ] at eq
  unfold Measure.real
  exact (congrArg ENNReal.toReal eq).trans (by simp)


def Y (w : Fin m → Fin b) (k : ℕ) := (block w k).indicator (fun _ => (1:ℝ))

lemma apart (w : Fin m → Fin b) {j k : ℕ} (h : j+m ≤ k) :
    IndepFun (Y w j) (Y w k) μ := by
  let S := fun n => Ico n (n+m)
  have dis : Disjoint (S j) (S k) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_Ico.mp hx).2.not_ge (h.trans (mem_Ico.mp hy).1)
  let get := fun (n : ℕ) (i : Fin m) => (⟨n+i,mem_Ico.mpr ⟨by omega,by omega⟩⟩ : S n)
  let read := fun (n : ℕ) (u : S n → Fin b) => if (fun i => u (get n i)) = w then (1:ℝ) else 0
  have he (n) : Y w n = read n ∘ (fun x (i : S n) => digit b i x) := by
    funext x
    simp [read,get,Y,block,Set.indicator]
    split <;> simp_all
  rw [he j, he k]
  exact ((independent (b := b)).indepFun_finset _ _ dis md).comp
    (measurable_of_countable _) (measurable_of_countable _)

lemma residue (w : Fin m → Fin b) (r : ℕ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ range n, Y w (i*m+r) x) / n)
      atTop (𝓝 (1/(b:ℝ)^m)) := by
  have idd (j k) : IdentDistrib (Y w j) (Y w k) μ μ := by
    have hj := hasLaw_indicator_bernoulliMeasure (1:ℝ) ((mb w j).nullMeasurableSet (μ := μ))
    have hk := hasLaw_indicator_bernoulliMeasure (1:ℝ) ((mb w k).nullMeasurableSet (μ := μ))
    simp only [prob] at hj hk
    exact hj.identDistrib hk
  have hi : Pairwise (fun i j : ℕ => IndepFun (Y w (i*m+r)) (Y w (j*m+r)) μ) := by
    intro i j h
    rcases lt_or_gt_of_ne h with h | h
    · exact apart w (by nlinarith [Nat.mul_le_mul_right m h])
    · exact (apart w (by nlinarith [Nat.mul_le_mul_right m h])).symm
  have hl := strong_law_ae_real (μ := μ) (fun i => Y w (i*m+r))
    ((integrable_const _).indicator (mb _ _)) hi (fun _ => idd _ _)
  have he (k) : (∫ x, Y w k x ∂μ) = 1/(b:ℝ)^m := by
    unfold Y
    rw [integral_indicator (mb w k), setIntegral_const, prob, smul_eq_mul, mul_one]
  simpa only [he] using hl

lemma groupSum (f : ℕ → ℝ) (q : ℕ) :
    ∑ i ∈ range (q*m), f i = ∑ r ∈ range m, ∑ i ∈ range q, f (i*m+r) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp_rw [sum_range_succ (n := q),sum_add_distrib]

lemma combine {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hm : 0 < m) {p : ℝ}
    (hr : ∀ r : ℕ, Tendsto (fun n : ℕ => (∑ i ∈ range n, f (i*m+r)) / n)
      atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, f i) / n) atTop (𝓝 p) := by
  let S := fun n => ∑ i ∈ range n, f i
  have sm : Monotone S := fun _ _ h =>
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr h) (fun i _ _ => hf i)
  have grouped : Tendsto (fun q : ℕ => S (q*m) / q) atTop (𝓝 (m*p)) := by
    simpa only [S,groupSum,sum_div,sum_const,card_range,nsmul_eq_mul] using
      (tendsto_finsetSum (range m) fun r _ => hr r)
  have div : Tendsto (fun n : ℕ => n/m) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k*m)] with n hn
    exact (Nat.le_div_iff_mul_le hm).mpr hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have weight : Tendsto (fun n : ℕ => ((n/m:ℕ):ℝ) / n) atTop (𝓝 (1/(m:ℝ))) := by
    have hh := ((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_mod_div_atTop_nhds_zero_nat hm)).div_const (m:ℝ)
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have he : (↑(n%m) : ℝ) + m * (↑(n/m:ℕ) : ℝ) = n := by exact_mod_cast Nat.mod_add_div n m
    field_simp
    linarith
  have aux (q : ℕ → ℕ) (hq : Tendsto q atTop atTop)
      (hw : Tendsto (fun n : ℕ => (q n : ℝ)/n) atTop (𝓝 (1/(m:ℝ)))) :
      Tendsto (fun n : ℕ => S (q n*m) / n) atTop (𝓝 p) := by
    have hl := (grouped.comp hq).mul hw
    rw [show (m:ℝ)*p*(1/m) = p by field_simp] at hl
    apply hl.congr'
    filter_upwards [hq.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Function.comp_apply]
    have hq' : (0:ℝ) < q n := by exact_mod_cast hn
    rw [← mul_div_assoc, div_mul_cancel₀ _ hq'.ne']
  have lo := aux _ div weight
  have up := aux (fun n => n/m+1) (tendsto_atTop_mono (fun _ => Nat.le_succ _) div)
    (by simpa [add_div] using weight.add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo up
    (fun n => div_le_div_of_nonneg_right (sm (Nat.div_mul_le_self n m)) (by positivity))
    (fun n => div_le_div_of_nonneg_right (sm (Nat.lt_mul_div_succ n hm |>.le.trans_eq
      (Nat.mul_comm _ _))) (by positivity))

/-- prob.limits.normal-numbers.proof. Positions start at zero and the sum counts occurrences. -/
theorem normal :
    ∀ᵐ x ∂μ, ∀ b : ℕ, ∀ hb : 2 ≤ b, ∀ m : ℕ, 1 ≤ m →
      letI : NeZero b := ⟨by omega⟩
      ∀ w : Fin m → Fin b, Tendsto (fun n : ℕ => (∑ i ∈ range n, Y w i x) / n)
        atTop (𝓝 (1/(b:ℝ)^m)) := by
  simp only [ae_all_iff, eventually_imp_distrib_left]
  intro b hb m hm w
  let _ : NeZero b := ⟨by omega⟩
  filter_upwards [ae_all_iff.mpr (residue w)] with x hx
  exact combine (fun i => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hm hx

end Arche.Lessons.LimitTheorems.NormalNumbers