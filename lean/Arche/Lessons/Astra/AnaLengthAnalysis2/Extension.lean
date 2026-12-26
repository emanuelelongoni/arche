import Mathlib

open MeasureTheory MeasurableSpace Set
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.AnaLengthAnalysis2.Extension

def interval (a b : EReal) : Set ℚ := {q | a ≤ ((q:ℝ):EReal) ∧ ((q:ℝ):EReal) < b}

/-- Finite unions, including the empty union. -/
inductive Simple : Set ℚ → Prop where
  | empty : Simple ∅
  | basic {a b : EReal} (h : a < b) : Simple (interval a b)
  | join {s t : Set ℚ} : Simple s → Simple t → Simple (s ∪ t)

lemma basic (a b : EReal) : Simple (interval a b) := by
  by_cases h : a < b
  · exact .basic h
  · have e : interval a b = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hx =>
      h (lt_of_le_of_lt hx.1 hx.2)
    rw [e]; exact .empty

lemma inter_basic {t} (a b : EReal) (ht : Simple t) : Simple (interval a b ∩ t) := by
  induction ht with
  | empty => rw [inter_empty]; exact .empty
  | @basic c d h =>
    have e : interval a b ∩ interval c d = interval (max a c) (min b d) := by
      ext q; simp only [interval,mem_inter_iff,mem_ofPred_eq,max_le_iff,lt_min_iff]; tauto
    rw [e]; exact basic _ _
  | join _ _ i j => rw [inter_union_distrib_left]; exact .join i j

lemma inter_simple {s t} (hs : Simple s) (ht : Simple t) : Simple (s ∩ t) := by
  induction hs with
  | empty => rw [empty_inter]; exact .empty
  | basic _ => exact inter_basic _ _ ht
  | join _ _ i j => rw [union_inter_distrib_right]; exact .join i j

lemma algebra : IsSetAlgebra {s | Simple s} := by
  refine ⟨Simple.empty,?_,fun _ _ h k => Simple.join h k⟩
  intro s hs
  change Simple s at hs
  change Simple sᶜ
  induction hs with
  | empty =>
    have e : (∅ : Set ℚ)ᶜ = interval ⊥ ⊤ := by ext q; simp [interval]
    rw [e]; exact basic _ _
  | @basic a b _ =>
    have e : (interval a b)ᶜ = interval ⊥ a ∪ interval b ⊤ := by
      ext q
      simp only [interval,mem_compl_iff,mem_union,mem_ofPred_eq,bot_le,EReal.coe_lt_top,
        true_and,and_true,not_and_or,not_le,not_lt]
    rw [e]; exact .join (basic _ _) (basic _ _)
  | join _ _ i j => rw [compl_union]; exact inter_simple i j

lemma large {s} (hs : Simple s) : s = ∅ ∨ s.Infinite := by
  induction hs with
  | empty => exact Or.inl rfl
  | @basic a b h =>
    obtain ⟨u,hu,hu'⟩ := EReal.exists_rat_btwn_of_lt h
    obtain ⟨v,hv,hv'⟩ := EReal.exists_rat_btwn_of_lt hu'
    have lt : u < v := by exact_mod_cast EReal.coe_lt_coe_iff.mp hv
    right
    refine (Ioo_infinite lt).mono fun q hq => ?_
    exact ⟨(hu.trans (EReal.coe_lt_coe_iff.mpr (by exact_mod_cast hq.1))).le,
      (EReal.coe_lt_coe_iff.mpr (by exact_mod_cast hq.2)).trans hv'⟩
  | join _ _ i j =>
    rcases i with rfl|i
    · simpa using j
    · exact Or.inr (i.mono subset_union_left)

def narrow (q : ℚ) (n : ℕ) := interval (q:ℝ) (((q:ℝ)+1/(n+1):ℝ):EReal)

lemma point (q : ℚ) : {q} = ⋂ n, narrow q n := by
  ext r
  simp only [narrow,interval,mem_singleton_iff,mem_iInter,mem_ofPred_eq,EReal.coe_le_coe_iff,EReal.coe_lt_coe_iff]
  constructor
  · rintro rfl n
    exact ⟨by simp,lt_add_of_pos_right _ (by positivity)⟩
  · intro h
    have le : q ≤ r := by exact_mod_cast (h 0).1
    by_contra e
    have lt : (q:ℝ) < r := by exact_mod_cast lt_of_le_of_ne le (Ne.symm e)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr lt)
    linarith [(h n).2]

theorem uniqueness {X : Type*} [m : MeasurableSpace X] {A : Set (Set X)}
    (alg : IsSetAlgebra A) (gen : m = generateFrom A) (μ ν : Measure X)
    (agree : ∀ s ∈ A, μ s = ν s) (B : ℕ → Set X) (cover : ⋃ n, B n = univ)
    (simple : ∀ n, B n ∈ A) (finite : ∀ n, μ (B n) < ∞) : μ = ν :=
  Measure.ext_of_generateFrom_of_iUnion A B gen
    (fun _ hs _ ht _ => alg.inter_mem hs ht) cover simple (fun n => (finite n).ne) agree

local instance : MeasurableSpace ℚ := generateFrom {s | Simple s}

lemma single (q : ℚ) : MeasurableSet ({q} : Set ℚ) := by
  rw [point q]
  exact MeasurableSet.iInter fun n => measurableSet_generateFrom (basic _ _)

local instance : MeasurableSingletonClass ℚ := ⟨single⟩

theorem witness :
    (∀ {X : Type*} [m : MeasurableSpace X] {A : Set (Set X)}, IsSetAlgebra A → m = generateFrom A →
      ∀ μ ν : Measure X, (∀ s ∈ A, μ s = ν s) → ∀ B : ℕ → Set X, (⋃ n, B n) = univ →
      (∀ n, B n ∈ A) → (∀ n, μ (B n) < ∞) → μ = ν) ∧
    IsSetAlgebra {s | Simple s} ∧
    ((inferInstance : MeasurableSpace ℚ) = generateFrom {s | Simple s}) ∧
    (∀ s : Set ℚ, MeasurableSet s) ∧
    ∃ μ ν : Measure ℚ, μ = Measure.count ∧ ν = (2 : ℝ≥0∞) • μ ∧
      (∀ s, Simple s → μ s = ν s) ∧ μ ≠ ν ∧
      (∀ q : ℚ, {q} = ⋂ n, narrow q n ∧ MeasurableSet ({q} : Set ℚ) ∧
        ¬ Simple {q} ∧ μ {q} = 1 ∧ ν {q} = 2) ∧
      (∃ B : ℕ → Set ℚ, (⋃ n, B n) = univ ∧
        ∀ n, ¬ Simple (B n) ∧ μ (B n) < ∞ ∧ ν (B n) < ∞) := by
  let μ : Measure ℚ := Measure.count
  let ν := (2 : ℝ≥0∞) • μ
  have values (q : ℚ) : μ {q} = 1 ∧ ν {q} = 2 := by simp [μ,ν]
  have no (q : ℚ) : ¬ Simple {q} := fun h =>
    (large h).elim (singleton_nonempty q).ne_empty (fun hi => hi (finite_singleton q))
  refine ⟨fun {_} _ {_} => uniqueness,algebra,rfl,fun s => (Set.to_countable s).measurableSet,μ,ν,rfl,rfl,?_,?_,
    fun q => ⟨point q,single q,no q,values q⟩,?_⟩
  · intro s hs
    rcases large hs with rfl|h
    · simp
    · simp [ν,μ,Measure.count_apply_infinite h]
  · intro eq
    have := (values 0).1
    rw [eq,(values 0).2] at this
    norm_num at this
  · obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
    refine ⟨fun n => {q n},?_,fun n => ⟨no _,?_⟩⟩
    · ext x; simp [hq x]
    · rw [(values _).1,(values _).2]; simp

end Arche.Lessons.Astra.AnaLengthAnalysis2.Extension
