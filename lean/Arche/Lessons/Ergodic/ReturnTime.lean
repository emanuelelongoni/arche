import Mathlib
import Arche.Lessons.Ergodic.Birkhoff

open MeasureTheory Filter Topology Finset
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Ergodic.ReturnTime
open Birkhoff
open Classical

variable {X : Type*} (T : X → X) (A : Set X)

def hit (x : X) (n : ℕ) := x ∈ A ∧ 0 < n ∧ T^[n] x ∈ A

lemma existsGap (x : X) : ∃ n, hit T A x n ∨ (n = 0 ∧ ¬∃ k, hit T A x k) := by
  by_cases h : ∃ k, hit T A x k
  · obtain ⟨k,hk⟩ := h
    exact ⟨k,Or.inl hk⟩
  exact ⟨0,Or.inr ⟨rfl,h⟩⟩

def gap (x : X) := Nat.find (existsGap T A x)
def g (x : X) : ℝ := gap T A x

lemma outside {x : X} (hx : x ∉ A) : g T A x = 0 := by
  have e : gap T A x = 0 := Nat.eq_zero_of_le_zero
    (Nat.find_min' (existsGap T A x) (Or.inr ⟨rfl,by rintro ⟨k,hk⟩; exact hx hk.1⟩))
  simp [g,e]

lemma first {x : X} {n : ℕ} (h : hit T A x n) :
    hit T A x (gap T A x) ∧ gap T A x ≤ n := by
  exact ⟨(Nat.find_spec (existsGap T A x)).resolve_right (fun k => k.2 ⟨n,h⟩),
    Nat.find_min' (existsGap T A x) (Or.inl h)⟩

lemma telescope {n : ℕ} {x : X} (hx : x ∈ A) (hn : T^[n] x ∈ A) :
    birkhoffSum T (g T A) n x = (n : ℝ) := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hz : n = 0
    · simp [hz]
    obtain ⟨⟨_,hp,hr⟩,hle⟩ := first T A (x := x) (n := n) ⟨hx,Nat.pos_of_ne_zero hz,hn⟩
    let r := gap T A x
    have e : birkhoffSum T (g T A) r x = (r : ℝ) := by
      unfold birkhoffSum
      rw [sum_eq_single_of_mem 0 (mem_range.mpr hp)]
      · simp [g,r]
      intro i hi hne
      apply outside
      intro h
      exact (mem_range.mp hi).not_ge (first T A (x := x) (n := i)
        ⟨hx,Nat.pos_of_ne_zero hne,h⟩).2
    have eq : n-r+r = n := Nat.sub_add_cancel hle
    have t := ih (n-r) (by unfold r; omega) hr (by rwa [← Function.iterate_add_apply,eq])
    rw [← eq, add_comm, birkhoffSum_add_right_apply, e, t]
    push_cast
    ring

variable [MeasurableSpace X] {T A} {μ : Measure X} [IsProbabilityMeasure μ]

lemma meas (ht : Measurable T) (ha : MeasurableSet A) : Measurable (g T A) := by
  have m (k) : MeasurableSet {x | hit T A x k} := by
    unfold hit
    exact ha.inter ((MeasurableSet.const _).inter (ha.preimage (ht.iterate k)))
  have h : Measurable (gap T A) := by
    apply measurable_find (existsGap T A)
    intro k
    have no : MeasurableSet ({x | ∃ k, hit T A x k}ᶜ) := by
      rw [Set.ofPred_exists]
      exact (MeasurableSet.iUnion m).compl
    exact (m k).union ((MeasurableSet.const _).inter no)
  exact (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp h

variable (ht : MeasurePreserving T μ μ) (ha : MeasurableSet A) (hp : 0 < μ A)
    (erg : ∀ U : Set X, MeasurableSet U → T ⁻¹' U = U → μ U = 0 ∨ μ U = 1)

include ht ha hp erg in
private lemma along {f : X → ℝ} (hf : Integrable f μ) :
    ∃ x, Tendsto (mean T f x) atTop (𝓝 (∫ y, f y ∂μ)) ∧
      ∃ᶠ n in atTop, mean T (g T A) x n = 1 := by
  obtain ⟨l,hl,_,_,_,_,he⟩ := birkhoff ht hf
  obtain ⟨x,hx,h1,h2,h3⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne'
    (ae_restrict_of_ae (hl.and ((he erg).and
      (ht.conservative.ae_mem_imp_frequently_image_mem ha.nullMeasurableSet))))
  refine ⟨x,by rwa [← h2],?_⟩
  apply ((h3 hx).and_eventually (eventually_gt_atTop 0)).mono
  rintro n ⟨hn,hpos⟩
  rw [mean, telescope T A hx hn, div_self (by positivity)]

include ht ha hp erg in
private lemma finite : Integrable (g T A) μ := by
  let f (n : ℕ) (x : X) := min (g T A x) (n : ℝ)
  have mg := meas ht.measurable ha
  have nn (n x) : 0 ≤ f n x := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have mf (n) : Measurable (f n) := mg.min measurable_const
  have bound (n) : (∫⁻ x, ENNReal.ofReal (f n x) ∂μ) ≤ 1 := by
    have ig : Integrable (f n) μ := (integrable_const (n:ℝ)).mono'
      (mf n).aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (nn n x)]
        exact min_le_right _ _)
    obtain ⟨x,hx,h⟩ := along ht ha hp erg ig
    have le : (∫ y, f n y ∂μ) ≤ 1 := by
      apply le_of_tendsto_of_frequently hx
      apply h.mono
      intro k hk
      rw [← hk, mean, mean]
      exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => min_le_left _ _)
        (Nat.cast_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal ig (Eventually.of_forall (nn n))]
    simpa using ENNReal.ofReal_le_ofReal le
  refine ⟨mg.aestronglyMeasurable,?_⟩
  have e (x) : ‖g T A x‖ₑ = ⨆ n, ENNReal.ofReal (f n x) := by
    rw [← ofReal_norm,Real.norm_of_nonneg (show 0 ≤ g T A x from Nat.cast_nonneg _)]
    apply le_antisymm
    · exact le_iSup_of_le (gap T A x) (by simp [f,g])
    exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  unfold HasFiniteIntegral
  simp_rw [e]
  rw [lintegral_iSup (f := fun n x => ENNReal.ofReal (f n x))
    (fun n => (mf n).ennreal_ofReal) (fun n m h x =>
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr h)))]
  exact lt_of_le_of_lt (iSup_le bound) ENNReal.one_lt_top

include ht ha hp erg in
/-- x.ana.ergodic.return-time.solution. The gap vanishes off A and at
nonreturning points. The latter form a null subset of A by recurrence. -/
theorem returnTime :
    (∀ᵐ x ∂μ, x ∈ A → IsLeast {n : ℕ | 0 < n ∧ T^[n] x ∈ A} (gap T A x)) ∧
    Integrable (g T A) μ ∧ (∫ x in A, g T A x ∂μ) = 1 ∧
    (∫ x in A, g T A x ∂μ) / μ.real A = 1 / μ.real A ∧
    ∀ᵐ x ∂μ, Tendsto (mean T (g T A) x) atTop (𝓝 1) := by
  have ig := finite ht ha hp erg
  obtain ⟨x,hx,h⟩ := along ht ha hp erg ig
  have e : (∫ y, g T A y ∂μ) = 1 :=
    isClosed_singleton.mem_of_frequently_of_tendsto h hx
  have a : (∫ y in A, g T A y ∂μ) = 1 := by
    rw [← integral_indicator ha, show A.indicator (g T A) = g T A by
      ext y
      by_cases hy : y ∈ A <;> simp [hy, outside T A], e]
  refine ⟨?_,ig,a,by rw [a],?_⟩
  · filter_upwards [ht.conservative.ae_mem_imp_frequently_image_mem ha.nullMeasurableSet]
      with y hy
    intro hyA
    obtain ⟨n,hn,hny⟩ := frequently_atTop.mp (hy hyA) 1
    exact ⟨(first T A (x := y) (n := n) ⟨hyA,hn,hny⟩).1.2,
      fun k hk => (first T A (x := y) (n := k) ⟨hyA,hk⟩).2⟩
  obtain ⟨l,hl,_,_,_,_,he⟩ := birkhoff ht ig
  filter_upwards [hl,he erg] with y h1 h2
  rwa [← e, ← h2]

end Arche.Lessons.Ergodic.ReturnTime
