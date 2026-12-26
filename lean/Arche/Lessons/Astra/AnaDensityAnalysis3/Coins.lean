import Mathlib
import Arche.Lessons.Statistics.SharedB
import Arche.Lessons.Astra.AnaDensityAnalysis3.Asymptotic

open MeasureTheory ProbabilityTheory Filter Topology Set
open Arche.Lessons.Statistics.SharedB
noncomputable section
namespace Arche.Lessons.Astra.AnaDensityAnalysis3.Coins

abbrev Ω := ℕ → Fin 2
def toss (i : ℕ) (ω : Ω) := ω i
def start (n : ℕ) (ω : Ω) (i : Fin n) := ω i
def Coin (P : Measure Ω) (p : ℝ) :=
  iIndepFun toss P ∧ ∀ i, P.real (toss i ⁻¹' {1}) = p

def ratioAt (p : ℝ) {n : ℕ} (e : Fin n → Fin 2) :=
  (2:ℝ)^n * p^(ones e) * (1-p)^(n-ones e)

def L (p : ℝ) (n : ℕ) (ω : Ω) := ratioAt p (start n ω)

variable {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {p : ℝ}

lemma mt (i : ℕ) : Measurable (toss i) := measurable_pi_apply i
lemma ms (n : ℕ) : Measurable (start n) := Measurable.of_eval fun i => mt i

lemma single (h : Coin P p) (i : ℕ) (j : Fin 2) :
    P.real (toss i ⁻¹' {j}) = if j = 1 then p else 1-p := by
  fin_cases j
  · have eq : toss i ⁻¹' {0} = (toss i ⁻¹' {1})ᶜ := by
      ext ω
      change toss i ω = 0 ↔ ¬toss i ω = 1
      omega
    simpa using eq ▸ (probReal_compl_eq_one_sub (μ := P) (mt i (measurableSet_singleton 1))).trans
      (congrArg (fun x => 1-x) (h.2 i))
  · simpa using h.2 i

lemma word_prob (h : Coin P p) {n : ℕ} (e : Fin n → Fin 2) :
    P.real (word toss e) = p ^ ones e * (1-p)^(n-ones e) := by
  have iid : iIndepFun (fun i : Fin n => toss i) P := h.1.precomp Fin.val_injective
  have prod := iid.measure_inter_preimage_eq_mul Finset.univ (sets := fun i => {e i})
    (fun _ _ => measurableSet_singleton _)
  have eq : word toss e = ⋂ i ∈ Finset.univ, toss i ⁻¹' {e i} := by ext; simp [word]
  rw [eq,measureReal_def,prod,ENNReal.toReal_prod]
  simp only [← measureReal_def, single h]
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const,ones_eq_card,Finset.filter_not,
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _),Finset.card_univ,Fintype.card_fin]

lemma density (a : Coin P (1/2)) (b : Coin Q p) (n : ℕ) (B : Set (Fin n → Fin 2)) :
    (∫ ω in start n ⁻¹' B, L p n ω ∂P) = Q.real (start n ⁻¹' B) := by
  have m := ms n (Set.to_countable B).measurableSet
  have eq (g : (Fin n → Fin 2) → ℝ) :
      (start n ⁻¹' B).indicator (fun ω => g (start n ω)) = fun ω => B.indicator g (start n ω) := by
    ext ω; simp [Set.indicator]
  rw [← integral_indicator m,← integral_indicator_one (μ:=Q) m]
  unfold L
  rw [eq (ratioAt p),show (1 : Ω → ℝ) = fun ω => (fun _ : Fin n → Fin 2 => (1:ℝ)) (start n ω) by rfl,
    eq (fun _ => 1)]
  have sum (R : Measure Ω) [IsProbabilityMeasure R] (g : (Fin n → Fin 2) → ℝ) :
      (∫ ω, g (start n ω) ∂R) = ∑ e, R.real (word toss e) * g e := expand mt g
  rw [sum, sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ B
  · rw [indicator_of_mem he,indicator_of_mem he,word_prob a,word_prob b,ratioAt,
      show (1:ℝ)-1/2 = 1/2 by norm_num,← pow_add,Nat.add_sub_of_le (ones_le e)]
    ring_nf
  · simp [he]

def average (n : ℕ) (ω : Ω) : ℝ := (ones (start n ω) : ℝ) / n
def typical (p : ℝ) := {ω | Tendsto (fun n => average n ω) atTop (𝓝 p)}

lemma typical_meas (r : ℝ) : MeasurableSet (typical r) :=
  measurableSet_tendsto _ fun n =>
    ((measurable_of_countable (fun e : Fin n → Fin 2 => (ones e : ℝ))).comp (ms n)).div_const _

lemma law (h : Coin P p) : ∀ᵐ ω ∂P, Tendsto (fun n => average n ω) atTop (𝓝 p) := by
  let V := fun j : Fin 2 => ((j:ℕ):ℝ)
  let Y := fun i => V ∘ toss i
  have mv : Measurable V := measurable_of_countable _
  have iid : iIndepFun Y P := h.1.comp (fun _ => V) (fun _ => mv)
  have same (i) : IdentDistrib (toss i) (toss 0) P P := by
    refine ⟨(mt i).aemeasurable,(mt 0).aemeasurable,Measure.ext_of_singleton fun j => ?_⟩
    rw [Measure.map_apply (mt _) (measurableSet_singleton _),Measure.map_apply (mt _) (measurableSet_singleton _)]
    exact measureReal_eq_measureReal_iff.mp ((single h i j).trans (single h 0 j).symm)
  have ind : Y 0 = (toss 0 ⁻¹' {1}).indicator (1 : Ω → ℝ) := by
    funext ω
    change V (toss 0 ω) = if toss 0 ω ∈ ({1} : Set (Fin 2)) then (1:ℝ) else 0
    fin_cases toss 0 ω <;> simp [V]
  have int : Integrable (Y 0) P := by
    rw [ind]; exact (integrable_const _).indicator (mt _ (measurableSet_singleton _))
  have mean : (∫ ω,Y 0 ω ∂P) = p := by
    rw [ind,integral_indicator_one (mt _ (measurableSet_singleton _)),h.2]
  have sl := strong_law_ae_real Y int (fun _ _ hij => iid.indepFun hij) (fun i => (same i).comp mv)
  rw [mean] at sl
  filter_upwards [sl] with ω hw
  refine hw.congr fun n => ?_
  simp [average,ones,start,Fin.sum_univ_eq_sum_range,Y,V,toss]
