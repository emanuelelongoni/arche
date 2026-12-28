import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand2.Fortune
open MeasureTheory ProbabilityTheory Finset
noncomputable section

abbrev Ω := ℕ → Bool
def fair : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
def rival : unitInterval := ⟨3/4, by constructor <;> norm_num⟩
def biased : unitInterval := ⟨1/4, by constructor <;> norm_num⟩

/-- Independent coin tosses, true for heads. -/
def law (p : unitInterval) : Measure Ω :=
  Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false p)

instance (p : unitInterval) : IsProbabilityMeasure (law p) := by
  unfold law
  infer_instance

def mass (p : unitInterval) (b : Bool) : ℝ := if b then p.val else 1 - p.val
def factor (q : unitInterval) (b : Bool) := mass q b / mass fair b
def R (q : unitInterval) (n : ℕ) (ω : Ω) := ∏ i ∈ range n, factor q (ω i)
def beginning (n : ℕ) (ω : Ω) := {y : Ω | ∀ i < n, y i = ω i}

lemma cylinder (p : unitInterval) (n : ℕ) (ω : Ω) :
    (law p).real (beginning n ω) = ∏ i ∈ range n, mass p (ω i) := by
  have eq : beginning n ω = Set.pi (↑(range n) : Set ℕ) (fun i => {ω i}) := by
    ext y
    simp [beginning, Set.pi]
  rw [eq, measureReal_def, law, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _),
    ENNReal.toReal_prod]
  apply prod_congr rfl
  intro i _
  cases ω i
  · exact bernoulliMeasure_real_apply_singleton_right p (by decide : true ≠ false)
  · exact bernoulliMeasure_real_apply_singleton_left p (by decide : true ≠ false)

lemma likelihood (q : unitInterval) (n : ℕ) (ω : Ω) :
    (law q).real (beginning n ω) = R q n ω * (law fair).real (beginning n ω) := by
  rw [cylinder, cylinder, R, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  exact (div_mul_cancel₀ _ (show mass fair (ω i) ≠ 0 by cases ω i <;> norm_num [mass,fair])).symm

lemma consistent (q : unitInterval) (n : ℕ) (ω y : Ω) (h : y ∈ beginning n ω) :
    R q n y = R q n ω := by
  exact prod_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

def hit (q : unitInterval) (n k : ℕ) (ω : Ω) :=
  {y ∈ beginning n ω | ∃ i ≤ k, 10 ≤ R q (n+i) y}

/-- On each subtree, ten times the fair mass of paths that hit by
the deadline is bounded by the rival's mass of the full subtree. -/
lemma finiteBound (q : unitInterval) (k n : ℕ) (ω : Ω) :
    10 * (law fair).real (hit q n k ω) ≤ (law q).real (beginning n ω) := by
  induction k generalizing n ω
  all_goals
    by_cases h : 10 ≤ R q n ω
    · rw [likelihood]
      exact mul_le_mul h (measureReal_mono (fun _ hy => hy.1)) measureReal_nonneg
        (le_trans (by norm_num) h)
  ·
    have e : hit q n 0 ω = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro y ⟨hy,i,hi,hr⟩
      rw [show i = 0 by omega, add_zero, consistent q n ω y hy] at hr
      exact h hr
    rw [e, measureReal_empty, mul_zero]
    exact measureReal_nonneg
  · rename_i k ih
    let w (b : Bool) := Function.update ω n b
    have sub : hit q n (k+1) ω ⊆ hit q (n+1) k (w true) ∪ hit q (n+1) k (w false) := by
      rintro y ⟨hy, i, hi, hr⟩
      cases i with
      | zero =>
        rw [add_zero, consistent q n ω y hy] at hr
        exact (h hr).elim
      | succ i =>
        have m : y ∈ hit q (n+1) k (w (y n)) := by
          refine ⟨?_, i, by omega, ?_⟩
          · intro j hj
            by_cases e : j = n
            · simp [w,e]
            · simp [w,e,hy j (by omega)]
          · rwa [show n+1+i = n+i.succ by omega]
        cases e : y n
        · exact Or.inr (e ▸ m)
        · exact Or.inl (e ▸ m)
    have step (b : Bool) :
        (law q).real (beginning (n+1) (w b)) = (law q).real (beginning n ω) * mass q b := by
      rw [cylinder, cylinder, prod_range_succ]
      congr 1
      · exact prod_congr rfl fun j hj => by simp [w,(mem_range.mp hj).ne]
      · simp [w]
    have a := (measureReal_mono (μ := law fair) sub).trans (measureReal_union_le _ _)
    have b := add_le_add (ih (n+1) (w true)) (ih (n+1) (w false))
    rw [step, step, ← mul_add, ← mul_add, show mass q true + mass q false = 1 by simp [mass], mul_one] at b
    linarith

theorem ever (q : unitInterval) :
    (law fair) {ω | ∃ n, 10 ≤ R q n ω} ≤ ENNReal.ofReal (1/10) := by
  let z : Ω := fun _ => false
  let E (k : ℕ) := hit q 0 k z
  have mono : Monotone E := by
    intro k l h ω
    rintro ⟨hy,i,hi,hr⟩
    exact ⟨hy,i,hi.trans h,hr⟩
  have e : {ω | ∃ n, 10 ≤ R q n ω} = ⋃ k, E k := by
    ext ω
    simp [E,hit,beginning]
    exact ⟨fun ⟨i,h⟩ => ⟨i,i,le_rfl,h⟩, fun ⟨_,i,_,h⟩ => ⟨i,h⟩⟩
  rw [e, mono.measure_iUnion]
  apply iSup_le
  intro k
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  have h := finiteBound q k 0 z
  rw [cylinder, prod_range_zero] at h
  change (law fair).real (hit q 0 k z) ≤ _
  linarith

lemma run (b : Bool) (n : ℕ) (ω : Ω) (h : ω ∈ beginning n (fun _ => b)) :
    R rival n ω = (factor rival b)^n := by
  rw [consistent rival n _ ω h]
  simp [R]

theorem watch_the_fortune :
    (∀ q : unitInterval, (law fair) {ω | ∃ n, 10 ≤ R q n ω} ≤ ENNReal.ofReal (1/10)) ∧
    (∀ ω, R rival 0 ω = 1) ∧
    (∀ n ω, R rival (n+1) ω = R rival n ω * (if ω n then 3/2 else 1/2)) ∧
    (∀ ω ∈ beginning 5 (fun _ => true), R rival 5 ω = 243/32 ∧ R rival 5 ω < 10) ∧
    (∀ ω ∈ beginning 6 (fun _ => true), R rival 6 ω = 729/64 ∧ 10 < R rival 6 ω) ∧
    biased ≠ fair ∧ biased ≠ rival ∧
    ∀ n : ℕ, 0 < (law biased).real {ω | ∀ i, 1 ≤ i → i ≤ n → R rival i ω < 1} := by
  have heads : factor rival true = 3/2 := by norm_num [factor, mass, rival, fair]
  have tails : factor rival false = 1/2 := by norm_num [factor, mass, rival, fair]
  refine ⟨ever, fun ω => by simp [R], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n ω
    rw [R, prod_range_succ, R]
    cases ω n <;> simp [heads,tails]
  · intro ω h
    rw [run true 5 ω h, heads]
    norm_num
  · intro ω h
    rw [run true 6 ω h, heads]
    norm_num
  · intro e
    norm_num [biased, fair] at e
  · intro e
    norm_num [biased, rival] at e
  · intro n
    apply lt_of_lt_of_le _ (measureReal_mono (s₁ := beginning n (fun _ => false)) ?_)
    · rw [cylinder]
      apply prod_pos
      intro i _
      norm_num [biased,mass]
    · intro ω h i hi le
      rw [run false i ω (fun j hj => h j (hj.trans_le le)), tails]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

end
end Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand2.Fortune
