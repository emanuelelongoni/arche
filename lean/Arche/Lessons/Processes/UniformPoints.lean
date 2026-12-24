import Arche.Lessons.Processes.ArrivalDensity
import Arche.Lessons.Processes.Jumps
import Arche.Lessons.Processes.Multinomial
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.ConditionalProbability

/-!
The arrival times until `t`, under the condition that there are `n` of them, lie like `n`
independent uniform points of `[0, t]` that have been put in order, by the comparison of volumes
through the `n!` orders of the coordinates. The multinomial formula then gives the increments.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
namespace Arche.Lessons.Processes.UniformPoints
open Shared Poisson ArrivalDensity
noncomputable section

variable {r : ℝ≥0} {n : ℕ} {t : ℝ}

/-! ### Step 2: uniform points -/

/-- The coordinates in increasing order. -/
def sorted (v : Fin n → ℝ) : Fin n → ℝ := v ∘ Tuple.sort v

lemma sorted_mem {A : Set (Fin n → ℝ)} (sub : ∀ s ∈ A, Monotone s) (v : Fin n → ℝ) :
    sorted v ∈ A ↔ ∃ σ : Equiv.Perm (Fin n), v ∘ σ ∈ A :=
  ⟨fun h => ⟨_, h⟩, fun ⟨σ, h⟩ => by
    rwa [sorted, ← Tuple.comp_sort_eq_comp_iff_monotone.mpr (sub _ h)]⟩

lemma measurable_perm (σ : Equiv.Perm (Fin n)) : Measurable fun v : Fin n → ℝ => v ∘ σ :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)

lemma measurable_sorted : Measurable (sorted : (Fin n → ℝ) → Fin n → ℝ) := by
  intro A hA
  have mono : MeasurableSet {s : Fin n → ℝ | Monotone s} := by
    have : {s : Fin n → ℝ | Monotone s} = ⋂ i, ⋂ j, ⋂ _ : i ≤ j, {s | s i ≤ s j} := by
      ext s; simp [Monotone]
    rw [this]
    exact .iInter fun i => .iInter fun j => .iInter fun _ =>
      measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  have : sorted ⁻¹' A = ⋃ σ : Equiv.Perm (Fin n), (fun v => v ∘ σ) ⁻¹' (A ∩ {s | Monotone s}) := by
    ext v
    have := sorted_mem (A := A ∩ {s | Monotone s}) (fun _ h => h.2) v
    have m : Monotone (sorted v) := Tuple.monotone_sort v
    simp only [mem_inter_iff, mem_ofPred_eq, m, and_true] at this
    simpa using this
  rw [this]
  exact .iUnion fun σ => measurable_perm σ (hA.inter mono)

/-- The `n!` orders of the coordinates divide the cube into parts of the same volume. -/
lemma sorted_volume {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) (sub : A ⊆ ordered n t) :
    volume {v : Fin n → ℝ | sorted v ∈ A} = n.factorial * volume A := by
  have e : {v : Fin n → ℝ | sorted v ∈ A} = ⋃ σ : Equiv.Perm (Fin n), (fun v => v ∘ σ) ⁻¹' A := by
    ext v; simpa using sorted_mem (fun s h => (sub h).1.monotone) v
  have vol (σ : Equiv.Perm (Fin n)) : volume ((fun v : Fin n → ℝ => v ∘ σ) ⁻¹' A) = volume A := by
    have := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ.symm
    rw [← this.measure_preimage hA.nullMeasurableSet]
    congr 1
    ext v
    have : MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm v = v ∘ σ := by
      funext i
      have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) σ.symm v (σ i)
      simpa using this
    simp [this]
  rw [e, measure_iUnion _ fun σ => measurable_perm σ hA, tsum_fintype]
  · simp [vol, Fintype.card_perm]
  · intro σ τ hne
    refine Set.disjoint_left.mpr fun v h₁ h₂ => hne ?_
    have a := (sub h₁).1
    have b := (sub h₂).1
    have eq : v ∘ σ = v ∘ τ := (Tuple.comp_sort_eq_comp_iff_monotone.mpr a.monotone).trans
      (Tuple.comp_sort_eq_comp_iff_monotone.mpr b.monotone).symm
    have inj : Function.Injective v := by
      intro i j hij
      have := a.injective (a₁ := σ.symm i) (a₂ := σ.symm j) (by simpa using hij)
      exact σ.symm.injective this
    exact Equiv.ext fun i => inj (congrFun eq i)

/-- The uniform distribution on `[0, t]`, and `n` independent uniform points. -/
def unif (t : ℝ) : Measure ℝ := volume[|Icc 0 t]

def points (n : ℕ) (t : ℝ) : Measure (Fin n → ℝ) := Measure.pi fun _ => unif t

lemma prob_unif (ht : 0 < t) : IsProbabilityMeasure (unif t) :=
  cond_isProbabilityMeasure_of_finite (by simp [ht]) (by simp)

lemma points_apply (ht : 0 < t) (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) :
    points n t B = ENNReal.ofReal ((t ^ n)⁻¹) * volume (B ∩ univ.pi fun _ => Icc 0 t) := by
  have := prob_unif ht
  have e : points n t = ENNReal.ofReal ((t ^ n)⁻¹) •
      (volume : Measure (Fin n → ℝ)).restrict (univ.pi fun _ => Icc 0 t) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [smul_apply, volume_pi, Measure.restrict_pi_pi, Measure.pi_pi, smul_eq_mul]
    simp only [unif, cond_apply measurableSet_Icc, Real.volume_Icc, sub_zero, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← inv_pow, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos ht]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [Measure.restrict_apply (hs i), inter_comm]
  rw [e, smul_apply, Measure.restrict_apply hB, smul_eq_mul]

/-- Almost surely the points are different from each other and from `0`. -/
lemma sorted_ordered (ht : 0 < t) : ∀ᵐ v ∂points n t, sorted v ∈ ordered n t := by
  have := prob_unif ht
  have cube : ∀ᵐ v ∂points n t, v ∈ univ.pi fun _ : Fin n => Icc (0 : ℝ) t := by
    have m : MeasurableSet (univ.pi fun _ : Fin n => Icc (0 : ℝ) t) := .univ_pi fun _ => measurableSet_Icc
    rw [ae_iff, show {v | ¬ v ∈ univ.pi fun _ : Fin n => Icc (0 : ℝ) t} =
      (univ.pi fun _ : Fin n => Icc (0 : ℝ) t)ᶜ from rfl, points_apply ht _ m.compl]
    simp
  have null (S : Submodule ℝ (Fin n → ℝ)) (hS : S ≠ ⊤) : ∀ᵐ v ∂points n t, v ∉ S := by
    have m : MeasurableSet (S : Set (Fin n → ℝ)) := S.isClosed_of_finiteDimensional.measurableSet
    rw [ae_iff]
    simp only [not_not]
    change points n t (S : Set (Fin n → ℝ)) = 0
    rw [points_apply ht _ m, measure_mono_null inter_subset_left (Measure.addHaar_submodule _ S hS),
      mul_zero]
  have ne0 : ∀ᵐ v ∂points n t, ∀ i, v i ≠ 0 := ae_all_iff.mpr fun i => by
    filter_upwards [null (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i))
      fun h => by
        have : (Pi.single i 1 : Fin n → ℝ) ∈ LinearMap.ker
          (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) := h ▸ Submodule.mem_top
        simp at this] with v hv
    simpa using hv
  have dif : ∀ᵐ v ∂points n t, ∀ i j, i ≠ j → v i ≠ v j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    filter_upwards [null (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)) fun h => by
        have : (Pi.single i 1 : Fin n → ℝ) ∈ LinearMap.ker
          (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i -
            LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) := h ▸ Submodule.mem_top
        simp [Ne.symm hij] at this] with v hv _
    simpa [sub_eq_zero] using hv
  filter_upwards [cube, ne0, dif] with v h₁ h₂ h₃
  have inj : Function.Injective v := fun i j h => by_contra fun e => h₃ i j e h
  exact ⟨(Tuple.monotone_sort v).strictMono_of_injective (inj.comp (Equiv.injective _)),
    fun i => ⟨lt_of_le_of_ne (h₁ _ trivial).1 (h₂ _).symm, (h₁ _ trivial).2⟩⟩

/-- **Step 2.** `N_t = n` has the Poisson probability, and under this condition `(S₁, …, Sₙ)` is
distributed like `n` independent uniform points of `[0, t]` in increasing order. -/
theorem uniform_points (hr : 0 < r) (ht : 0 < t) {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) :
    seqLaw r {x | count x t = n ∧ times n x ∈ B} =
      ENNReal.ofReal (Real.exp (-(r * t)) * (r * t) ^ n / n.factorial) *
        points n t {v | sorted v ∈ B} := by
  have mo : MeasurableSet (ordered n t) := by
    have : ordered n t = (⋂ i, ⋂ j, ⋂ _ : i < j, {s | s i < s j}) ∩ ⋂ i, {s | s i ∈ Ioc 0 t} := by
      ext s; simp [ordered, StrictMono]
    rw [this]
    exact (MeasurableSet.iInter fun i => .iInter fun j => .iInter fun _ =>
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).inter
        (.iInter fun i => measurable_pi_apply i measurableSet_Ioc)
  have a : seqLaw r {x | count x t = n ∧ times n x ∈ B} =
      seqLaw r {x | count x t = n ∧ times n x ∈ B ∩ ordered n t} := by
    refine measure_congr ?_
    filter_upwards [good_seq hr] with x h
    refine and_congr_right fun e => ⟨fun b => ⟨b, fun i j hij => ?_, fun i => ⟨?_, ?_⟩⟩, fun b => b.1⟩
    · exact h.strictMono (Nat.add_lt_add_right (Fin.lt_def.mp hij) 1)
    · simpa [times] using h.strictMono (Nat.succ_pos (i : ℕ))
    · exact (le_count h ht.le _).mp (by rw [e]; exact i.2)
  have b : points n t {v | sorted v ∈ B} = points n t {v | sorted v ∈ B ∩ ordered n t} := by
    refine measure_congr ?_
    filter_upwards [sorted_ordered ht] with v h
    exact ⟨fun b => ⟨b, h⟩, fun b => b.1⟩
  have c : {v : Fin n → ℝ | sorted v ∈ B ∩ ordered n t} ∩ univ.pi (fun _ => Icc 0 t) =
      {v | sorted v ∈ B ∩ ordered n t} := by
    refine inter_eq_left.mpr fun v hv i _ => ?_
    have := hv.2.2 ((Tuple.sort v).symm i)
    simp only [sorted, Function.comp, Equiv.apply_symm_apply] at this
    exact ⟨this.1.le, this.2⟩
  have d := points_apply ht {v | sorted v ∈ B ∩ ordered n t} (measurable_sorted (hB.inter mo))
  rw [a, b, volume_formula hr ht.le (hB.inter mo) inter_subset_right, d, c, sorted_volume (hB.inter mo)
      inter_subset_right, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have := ht.ne'
  field_simp
  rw [mul_pow]

/-! ### Step 3: the increments -/

/-- If `N_τ = n`, then the increment over `(a, b]` is the number of the first `n` arrivals there. -/
lemma increment_eq {x : ℕ → ℝ} (h : Good x) {a b τ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ τ)
    (hn : count x τ = n) : count x b - count x a = {i : Fin n | times n x i ∈ Ioc a b}.ncard := by
  have hb' := ha.trans hab
  have le : count x b ≤ n := hn ▸ count_mono h hb' hb
  rw [← Set.ncard_image_of_injective _ Fin.val_injective]
  have : Fin.val '' {i : Fin n | times n x i ∈ Ioc a b} =
      (Finset.Ico (count x a) (count x b) : Set ℕ) := by
    have p (i : ℕ) : arrival x (i + 1) ∈ Ioc a b ↔ count x a ≤ i ∧ i < count x b := by
      rw [mem_Ioc, ← not_le, ← le_count h ha, ← le_count h hb', not_le, Nat.lt_succ_iff,
        Nat.succ_le_iff]
    ext i
    simp only [mem_image, mem_ofPred_eq, times, p, Finset.coe_Ico, mem_Ico]
    exact ⟨fun ⟨j, h, e⟩ => e ▸ h, fun h => ⟨⟨i, h.2.trans_le le⟩, h, rfl⟩⟩
  rw [this, Set.ncard_coe_finset, Nat.card_Ico]

/-- The probability of an interval under the uniform distribution. -/
lemma unif_Ioc (ht : 0 < t) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ t) :
    unif t (Ioc a b) = ENNReal.ofReal ((b - a) / t) := by
  have sub : Ioc a b ⊆ Icc 0 t := fun x hx => ⟨ha.trans hx.1.le, hx.2.trans hb⟩
  rw [unif, cond_apply measurableSet_Icc, inter_eq_right.mpr sub, Real.volume_Icc, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_inv_of_pos ht, ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]

/-- The lengths of the intervals add up. -/
lemma sum_lengths : ∀ (m : ℕ) (t : Fin (m + 1) → ℝ),
    ∑ j : Fin m, (t j.succ - t j.castSucc) = t (Fin.last m) - t 0
  | 0, t => by simp
  | m + 1, t => by
    have := sum_lengths m fun j => t j.castSucc
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.succ_last]
    rw [this]; simp

/-- **Step 3**, part (a) for the sequence of waiting times on its own space, by the multinomial
formula. -/
theorem increments_seq (hr : 0 < r) : Increments (seqLaw r) r fun t x => count x t := by
  have := prob_seq hr
  intro m t t0 ht
  refine indep_of_values (fun j => (measurable_count _).sub (measurable_count _)) _ fun k => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have pos : (0 : ℝ) < t (Fin.last m) := by
    rw [NNReal.coe_pos, ← t0]; exact ht (Fin.lt_def.mpr hm)
  set τ : ℝ := (t (Fin.last m) : ℝ) with hτ
  have := prob_unif pos
  let C (j : Fin m) : Set ℝ := Ioc (t j.castSucc : ℝ) (t j.succ)
  have mono (j : Fin m) : (t j.castSucc : ℝ) ≤ t j.succ := ht.monotone Fin.castSucc_lt_succ.le
  have top (j : Fin (m + 1)) : (t j : ℝ) ≤ τ := ht.monotone (Fin.le_last j)
  set n := ∑ j, k j with hn
  let B : Set (Fin n → ℝ) := {s | ∀ j, {i | s i ∈ C j}.ncard = k j}
  have mB : MeasurableSet B := by
    have : B = ⋂ j, {s | {i | s i ∈ C j}.ncard = k j} := by ext s; simp [B]
    rw [this]
    exact .iInter fun j => Multinomial.measurable_number (fun i => measurable_pi_apply i)
      measurableSet_Ioc (measurableSet_singleton _)
  -- the increments say how many of the arrivals lie in each interval
  have e : seqLaw r {x | ∀ j : Fin m, count x (t j.succ) - count x (t j.castSucc) = k j} =
      seqLaw r {x | count x τ = n ∧ times n x ∈ B} := by
    refine measure_congr ?_
    filter_upwards [good_seq hr] with x h
    have inc (N : ℕ) (hN : count x τ = N) (j : Fin m) :=
      increment_eq h (t j.castSucc).coe_nonneg (mono j) (top _) hN
    constructor
    · intro hk
      have hk : ∀ j : Fin m, count x (t j.succ) - count x (t j.castSucc) = k j := hk
      have : count x τ = n := by
        have s := Jumps.sum_increments (f := fun u => count x u) (by simpa using count_zero h)
          (fun u v huv => count_mono h u.coe_nonneg huv) t0 ht (Fin.last m)
        simpa only [hk, Fin.castSucc_lt_last, ite_true] using s
      exact ⟨this, fun j => (inc n this j).symm.trans (hk j)⟩
    · rintro ⟨h₁, h₂⟩ j
      exact (inc n h₁ j).trans (h₂ j)
  have s : {v : Fin n → ℝ | sorted v ∈ B} = B := by
    ext v
    exact forall_congr' fun j => by rw [sorted, Multinomial.number_perm]
  have dis : Pairwise fun i j => Disjoint (C i) (C j) := by
    have key {i j : Fin m} (hij : i < j) : Disjoint (C i) (C j) :=
      Set.disjoint_left.mpr fun y h₁ h₂ => absurd (h₁.2.trans (NNReal.coe_le_coe.mpr
        (ht.monotone (show i.succ ≤ j.castSucc from Fin.le_def.mpr (Fin.lt_def.mp hij))))) (not_le.mpr h₂.1)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key h
    · exact (key h).symm
  have mult : points n τ B = _ := Multinomial.cells (P := points n τ) (X := fun i v => v i)
    (fun i => measurable_pi_apply i) (iIndepFun_pi (X := fun _ y => y) fun _ => aemeasurable_id)
    (C := C) (fun _ => measurableSet_Ioc) dis
    (q := fun j => ENNReal.ofReal ((t j.succ - t j.castSucc) / τ)) (fun i j =>
      ((measurePreserving_eval (fun _ : Fin n => unif τ) i).measure_preimage
        measurableSet_Ioc.nullMeasurableSet).trans
          (unif_Ioc pos (NNReal.coe_nonneg _) (top _))) k
    (by simp [hn])
  have l0 (j : Fin m) : (0 : ℝ) ≤ t j.succ - t j.castSucc := sub_nonneg.mpr (mono j)
  refine e.trans ?_
  rw [uniform_points hr pos mB, s, mult]
  -- the product of the two formulas
  simp only [poissonMeasure_singleton]
  rw [← ENNReal.ofReal_natCast, Multinomial.multinomial_real, ← hn,
    ← ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity,
    Finset.prod_congr rfl fun j _ => (ENNReal.ofReal_pow (div_nonneg (l0 j) pos.le) (k j)).symm,
    ← ENNReal.ofReal_prod_of_nonneg fun j _ => pow_nonneg (div_nonneg (l0 j) pos.le) _,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have c (j : Fin m) : ((r * (t j.succ - t j.castSucc) : ℝ≥0) : ℝ) =
      r * ((t j.succ : ℝ) - t j.castSucc) := by
    rw [NNReal.coe_mul, NNReal.coe_sub (mono j)]
  have exps : Real.exp (-(r * τ)) = ∏ j : Fin m, Real.exp (-(r * ((t j.succ : ℝ) - t j.castSucc))) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum,
      sum_lengths m fun j => (t j : ℝ), t0]
    simp [τ]
  have pw (y : ℝ) : y ^ n = ∏ j, y ^ k j := by rw [hn, Finset.prod_pow_eq_pow_sum]
  simp only [c, Finset.prod_div_distrib, Finset.prod_mul_distrib, div_pow, mul_pow]
  rw [exps, pw, pw]
  have := pos.ne'
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  have : ∏ j, τ ^ k j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ pos.ne'
  field_simp

/-- **`prob.processes.increments`**, proved by uniform points in an interval
(`prob.processes.increments.proof-by-uniform-points`).
(a) A Poisson process with the rate `r > 0` has independent increments with Poisson distributions.
(b) Conversely, a process with this property and with increasing paths that are continuous from the
right and start at `0` is a Poisson process with the rate `r`: it counts the arrivals after
independent exponential waiting times; and almost surely all its jumps have the height `1`. -/
theorem increments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (hr : 0 < r) :
    (∀ N : ℝ≥0 → Ω → ℕ, IsPoisson P r N → Increments P r N) ∧
    ∀ M : ℝ≥0 → Ω → ℕ, Increments P r M → (∀ t, Measurable (M t)) →
      (∀ᵐ ω ∂P, Jumps.Path fun t => M t ω) →
      IsPoisson P r M ∧ ∀ᵐ ω ∂P, ∀ t, 0 < t → ∀ᶠ s in 𝓝[<] t, M t ω ≤ M s ω + 1 :=
  ⟨fun _ hN => increments_of_seq hr (increments_seq hr) hN,
    fun _ hM mm paths => Jumps.converse hr (increments_seq hr) hM mm paths⟩

end
end Arche.Lessons.Processes.UniformPoints
