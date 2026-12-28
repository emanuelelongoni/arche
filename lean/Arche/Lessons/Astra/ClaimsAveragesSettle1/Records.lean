import Mathlib

namespace Arche.Lessons.Astra.ClaimsAveragesSettle1.Records

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ}

def record (X : ℕ → Ω → ℝ) (n : ℕ) := {ω | ∀ i < n, X i ω < X n ω}

private def win (n j : ℕ) := {x : ℕ → ℝ | ∀ i ≤ n, i ≠ j → x i < x j}

private lemma measurable_win (n j : ℕ) : MeasurableSet (win n j) := by
  simp only [win, setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

private lemma swap_win (x : ℕ → ℝ) {n j k l : ℕ} (hj : j ≤ n) (hk : n ≤ k) :
    (fun i => x (Equiv.swap n j i)) ∈ win k l ↔ x ∈ win k (Equiv.swap n j l) := by
  have le (i : ℕ) (hi : i ≤ k) : Equiv.swap n j i ≤ k := by
    rw [Equiv.swap_apply_def]; split_ifs <;> omega
  constructor
  · intro h i hi hne
    have hh := h (Equiv.swap n j i) (le i hi) (mt Equiv.swap_apply_eq_iff.mp hne)
    rwa [Equiv.swap_apply_self] at hh
  · intro h i hi hne
    exact h _ (le i hi) ((Equiv.swap n j).injective.ne hne)

private lemma swap_later (x : ℕ → ℝ) {n j : ℕ} (hj : j ≤ n)
    {s : Finset ℕ} (hs : ∀ k ∈ s, n < k) :
    (fun i => x (Equiv.swap n j i)) ∈ (⋂ k ∈ s, win k k) ↔ x ∈ (⋂ k ∈ s, win k k) := by
  simp only [mem_iInter]
  refine forall_congr' fun k => forall_congr' fun h => ?_
  have hk := hs k h
  rw [swap_win x hj hk.le, Equiv.swap_apply_of_ne_of_ne (by omega : k ≠ n) (by omega : k ≠ j)]

private def sample (X : ℕ → Ω → ℝ) (ω : Ω) (i : ℕ) := X i ω

private lemma exchange (hi : iIndepFun X P) {μ : Measure ℝ} (hd : ∀ i, HasLaw (X i) μ P)
    {n j : ℕ} (hj : j ≤ n) {s : Finset ℕ} (hs : ∀ k ∈ s, n < k) :
    P (sample X ⁻¹' (win n j ∩ ⋂ k ∈ s, win k k)) =
    P (sample X ⁻¹' (win n n ∩ ⋂ k ∈ s, win k k)) := by
  let e := Equiv.swap n j
  have id (i : ℕ) : IdentDistrib (X (e i)) (X i) P P :=
    ⟨(hd _).aemeasurable, (hd _).aemeasurable, (hd _).map_eq.trans (hd _).map_eq.symm⟩
  have law := IdentDistrib.pi id (hi.precomp e.injective) hi
  have hm : MeasurableSet (win n n ∩ ⋂ k ∈ s, win k k) :=
    (measurable_win _ _).inter (MeasurableSet.biInter s.countable_toSet fun k _ => measurable_win k k)
  refine Eq.trans ?_ (law.measure_mem_eq hm)
  congr 1
  ext ω
  change sample X ω ∈ win n j ∩ _ ↔ (fun i => sample X ω (Equiv.swap n j i)) ∈ win n n ∩ _
  rw [mem_inter_iff, mem_inter_iff, swap_win _ hj le_rfl, Equiv.swap_apply_left, swap_later _ hj hs]

private lemma distinct (hi : iIndepFun X P) {μ : Measure ℝ} [IsFiniteMeasure μ]
    [NullSingletonClass μ] (hd : ∀ i, HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, Function.Injective (sample X ω) := by
  have hh (i j : ℕ) : ∀ᵐ ω ∂P, X i ω = X j ω → i = j := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    have he : ∀ᵐ ω ∂P, X j ω ≠ X i ω := by
      apply ae_of_ae_map (p := fun z : ℝ × ℝ => z.2 ≠ z.1)
        ((hd i).aemeasurable.prodMk (hd j).aemeasurable)
      rw [(hi.indepFun h).map_prod_eq_prod_map_map (hd i).aemeasurable (hd j).aemeasurable,
        (hd i).map_eq, (hd j).map_eq]
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_fst).compl).mpr
        (Eventually.of_forall fun x => μ.ae_ne x)
    exact he.mono fun _ ne eq => (ne eq.symm).elim
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hh i))] with ω hw
  exact fun {i j} => hw i j
