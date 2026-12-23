import Arche.Lessons.Probabilistic.Shared
import Arche.Lessons.Probabilistic.ResamplingTrees
import Mathlib.Probability.Independence.InfinitePi

set_option linter.unusedSectionVars false

noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Arche.Lessons.Probabilistic.Resampling
open Shared ResamplingTrees

variable {ι E : Type} [Fintype E] [LinearOrder E] {Z : ι → Type}
  (v : E → Finset ι) (bad : E → Set (∀ z, Z z))

/-! ### Step 2: the probability of a tree -/

/-- The label of the root occurs in the tree `τ` that belongs to some time. -/
def Occurs (A : E) (τ : Finset (List E)) (ω : Table Z) : Prop :=
  ∃ t, taken v bad ω t = some A ∧ τ = history v A (fun s => (taken v bad ω s).getD A) t

/-- The condition of the vertex `w`: the event of its label happens for the values whose places in
the lists are given by the numbers of deeper vertices. -/
def Checks (A : E) (τ : Finset (List E)) (w : List E) (ω : Table Z) : Prop :=
  current ω (deeper v A τ w) ∈ bad (label A w)

lemma counters_eq (ω : Table Z) (A : E) (t : ℕ) (ht : taken v bad ω t ≠ none) :
    ∀ s ≤ t, counters v bad ω s = before v (fun s => (taken v bad ω s).getD A) s := by
  intro s
  induction s with
  | zero => intro _; funext z; simp [counters, before]
  | succ s ih =>
    intro hs
    have ih := ih (by omega)
    have some_ : ∃ B, taken v bad ω s = some B := by
      by_contra h
      have : taken v bad ω s = none := by
        cases e : taken v bad ω s with
        | none => rfl
        | some B => exact absurd ⟨B, e⟩ h
      have := stays v bad ω s this (t - s)
      rw [Nat.add_sub_cancel' (by omega)] at this
      exact ht this
    obtain ⟨B, hB⟩ := some_
    funext z
    rw [before_succ, ← ih]
    have hB' : first bad (current ω (counters v bad ω s)) = some B := hB
    simp [counters, hB', hB]

/-- If the tree occurs, all its conditions hold. -/
lemma occurs_checks (dep : ∀ A σ σ', (∀ z ∈ v A, σ z = σ' z) → (σ ∈ bad A ↔ σ' ∈ bad A))
    (A : E) (τ : Finset (List E)) (ω : Table Z) (h : Occurs v bad A τ ω) :
    IsTree v A τ ∧ Proper v A τ ∧ ∀ w ∈ τ, Checks v bad A τ w ω := by
  obtain ⟨t, ht, rfl⟩ := h
  set c : ℕ → E := fun s => (taken v bad ω s).getD A with hc
  refine ⟨grow_tree v A c t t, grow_proper v A c t t, fun w hw => ?_⟩
  obtain ⟨s, hs, hl, h⟩ := grow_times v A c t (by simp [hc, ht]) t le_rfl w hw
  have hn : taken v bad ω t ≠ none := by simp [ht]
  have hsn : ∃ B, taken v bad ω s = some B := by
    cases e : taken v bad ω s with
    | none =>
      have := stays v bad ω s e (t - s)
      rw [Nat.add_sub_cancel' hs] at this
      exact absurd this hn
    | some B => exact ⟨B, rfl⟩
  obtain ⟨B, hB⟩ := hsn
  have hBl : label A w = B := by rw [hl]; simp [hc, hB]
  have happens : current ω (counters v bad ω s) ∈ bad B := first_some bad hB
  unfold Checks
  rw [hBl] at h ⊢
  refine (dep B _ _ fun z hz => ?_).mp happens
  have e := h z hz
  rw [Nat.sub_self] at e
  have : counters v bad ω s z = deeper v A (history v A c t) w z := by
    rw [counters_eq v bad ω A t hn s hs, e]
    simp [before, history]
  exact congrArg (fun n => (show Z z from ω (z, n))) this

variable [Fintype ι] [∀ z, Fintype (Z z)] [∀ z, MeasurableSpace (Z z)]
  [∀ z, MeasurableSingletonClass (Z z)]
  (μ : ∀ z, Measure (Z z)) [∀ z, IsProbabilityMeasure (μ z)]

/-- The law of the prepared lists: all values are independent, and those in the list of `z` have
the law of the variable `z`. -/
def lists : Measure (Table Z) := Measure.infinitePi fun p : ι × ℕ => μ p.1

instance : IsProbabilityMeasure (lists μ) := by unfold lists; infer_instance

/-- The probability of the event `A`. -/
def P (A : E) : ℝ≥0∞ := Measure.pi μ (bad A)

lemma current_measurable (r : ι → ℕ) : Measurable fun ω : Table Z => current ω r :=
  measurable_pi_iff.mpr fun z => measurable_pi_apply (z, r z)

/-- For fixed places in the lists the values have the law of the variables. -/
lemma current_law (r : ι → ℕ) : (lists μ).map (fun ω => current ω r) = Measure.pi μ := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (current_measurable r) (MeasurableSet.univ_pi hs)]
  let e : ι ↪ ι × ℕ := ⟨fun z => (z, r z), fun a b h => congrArg Prod.fst h⟩
  have : (fun ω : Table Z => current ω r) ⁻¹' Set.univ.pi s =
      Set.pi (univ.map e) fun p : ι × ℕ => s p.1 := by
    ext ω; simp only [current, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, coe_map,
      Set.mem_image, coe_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]; exact Iff.rfl
  rw [this, lists, Measure.infinitePi_pi _ fun p _ => hs p.1, prod_map]
  rfl

lemma checks_measure (A : E) (τ : Finset (List E)) (w : List E) :
    lists μ {ω | Checks v bad A τ w ω} = P bad μ (label A w) := by
  rw [P, ← current_law μ (deeper v A τ w),
    Measure.map_apply (current_measurable _) (Set.toFinite _).measurableSet]
  rfl

/-- The places in the lists that the vertex `w` uses. -/
def used (A : E) (τ : Finset (List E)) (w : List E) : Finset (ι × ℕ) :=
  (v (label A w)).image fun z => (z, deeper v A τ w z)

omit [Fintype ι] in
/-- For different vertices the places in the lists are different. -/
lemma used_disjoint (A : E) (τ : Finset (List E)) (hτ : Proper v A τ) :
    Set.PairwiseDisjoint Set.univ fun w : τ => used v A τ w.1 := by
  have key (w u : τ) (h : w ≠ u) (z : ι) (hw : z ∈ v (label A w.1)) (hu : z ∈ v (label A u.1))
      (lt : w.1.length < u.1.length) : deeper v A τ u.1 z < deeper v A τ w.1 z := by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p => ?_, fun e => ?_⟩)
    · simp only [mem_filter]; rintro ⟨a, b, c⟩; exact ⟨a, by omega, c⟩
    · have : u.1 ∈ τ.filter fun p => w.1.length < p.length ∧ z ∈ v (label A p) := by
        simp [lt, hu]
      rw [← e] at this
      simp at this
  intro w _ u _ h
  rw [Function.onFun, disjoint_left]
  intro p hp hq
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
  obtain ⟨z', hz', e⟩ := mem_image.mp hq
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  rcases lt_or_gt_of_ne (hτ w.1 w.2 u.1 u.2 (fun h' => h (Subtype.ext h')) z' hz hz') with l | l
  · have := key w u h z' hz hz' l; omega
  · have := key u w h.symm z' hz' hz l; omega

/-- Conditions on disjoint finite sets of places in the lists are independent. -/
lemma blocks (S T : Finset (ι × ℕ)) (hST : Disjoint S T) (X Y : Set (Table Z))
    (hX : ∀ ω ω', (∀ p ∈ S, ω p = ω' p) → ω ∈ X → ω' ∈ X)
    (hY : ∀ ω ω', (∀ p ∈ T, ω p = ω' p) → ω ∈ Y → ω' ∈ Y) :
    lists μ (X ∩ Y) = lists μ X * lists μ Y := by
  have coordinates : iIndepFun (fun (p : ι × ℕ) (ω : Table Z) => ω p) (lists μ) :=
    iIndepFun_infinitePi (P := fun p : ι × ℕ => μ p.1) (X := fun _ x => x)
      fun _ => measurable_id
  have two := coordinates.indepFun_finset S T hST fun p => measurable_pi_apply p
  have pre (U : Finset (ι × ℕ)) (X : Set (Table Z))
      (hX : ∀ ω ω', (∀ p ∈ U, ω p = ω' p) → ω ∈ X → ω' ∈ X) :
      (fun (ω : Table Z) (p : U) => ω p.1) ⁻¹' ((fun (ω : Table Z) (p : U) => ω p.1) '' X) = X := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro ω ⟨ω', c, e⟩
    exact hX ω' ω (fun p hp => congrFun e ⟨p, hp⟩) c
  have := two.measure_inter_preimage_eq_mul ((fun (ω : Table Z) (p : S) => ω p.1) '' X)
    ((fun (ω : Table Z) (p : T) => ω p.1) '' Y)
    (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
  rwa [pre S X hX, pre T Y hY] at this

/-- The conditions of the different vertices are independent. -/
lemma checks_independent
    (dep : ∀ A σ σ', (∀ z ∈ v A, σ z = σ' z) → (σ ∈ bad A ↔ σ' ∈ bad A))
    (A : E) (τ : Finset (List E)) (hτ : Proper v A τ) :
    lists μ {ω | ∀ w ∈ τ, Checks v bad A τ w ω} = ∏ w ∈ τ, P bad μ (label A w) := by
  have disj := used_disjoint v A τ hτ
  -- the vertices are added one after another
  have all (W : Finset τ) : lists μ {ω | ∀ w ∈ W, Checks v bad A τ w.1 ω} =
      ∏ w ∈ W, P bad μ (label A w.1) := by
    induction W using Finset.induction_on with
    | empty => simp
    | @insert w W hw ih =>
      have use (u : τ) (ω ω' : Table Z) (e : ∀ p ∈ used v A τ u.1, ω p = ω' p)
          (c : Checks v bad A τ u.1 ω) : Checks v bad A τ u.1 ω' :=
        (dep _ _ _ fun z hz => e (z, deeper v A τ u.1 z) (mem_image_of_mem _ hz)).mp c
      have := blocks μ (used v A τ w.1) (W.biUnion fun u => used v A τ u.1)
        ((disjoint_biUnion_right _ _ _).mpr fun u hu =>
          disj (Set.mem_univ w) (Set.mem_univ u) (by rintro rfl; exact hw hu))
        {ω | Checks v bad A τ w.1 ω} {ω | ∀ u ∈ W, Checks v bad A τ u.1 ω}
        (fun ω ω' e c => use w ω ω' e c)
        (fun ω ω' e c u hu => use u ω ω' (fun p hp => e p (mem_biUnion.mpr ⟨u, hu, hp⟩)) (c u hu))
      rw [checks_measure, ih] at this
      rw [prod_insert hw, ← this]
      congr 1
      ext ω; simp
  rw [← prod_coe_sort τ fun w => P bad μ (label A w), ← all univ]
  congr 1
  ext ω; simp

/-- Step 2. A given tree occurs with a probability of at most the product of the probabilities of
its labels. -/
lemma step2 (dep : ∀ A σ σ', (∀ z ∈ v A, σ z = σ' z) → (σ ∈ bad A ↔ σ' ∈ bad A))
    (A : E) (τ : Finset (List E)) :
    lists μ {ω | Occurs v bad A τ ω} ≤ ∏ w ∈ τ, P bad μ (label A w) := by
  by_cases hτ : Proper v A τ
  · rw [← checks_independent v bad μ dep A τ hτ]
    exact measure_mono fun ω h => (occurs_checks v bad dep A τ ω h).2.2
  · have : {ω : Table Z | Occurs v bad A τ ω} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h => hτ (occurs_checks v bad dep A τ ω h).2.1
    simp [this]

/-! ### The prepared lists describe the procedure

The successive values form the chain in which the values of the variables of the first event that
happens are chosen anew, independently of everything before. -/

/-- The probability of passing from the values `σ` to the values `σ'` in one step. -/
def move (σ σ' : ∀ z, Z z) : ℝ≥0∞ :=
  match first bad σ with
  | none => if σ' = σ then 1 else 0
  | some A => if ∀ z ∉ v A, σ' z = σ z then ∏ z ∈ v A, μ z {σ' z} else 0

/-- The numbers of new choices, if the values at the times `0, 1, …` are `σ 0, σ 1, …`. -/
def choices (σ : ℕ → ∀ z, Z z) : ℕ → ι → ℕ
  | 0 => 0
  | t + 1 => fun z => choices σ t z + if ∃ A, first bad (σ t) = some A ∧ z ∈ v A then 1 else 0

omit [Fintype ι] [∀ z, Fintype (Z z)] [∀ z, MeasurableSpace (Z z)]
  [∀ z, MeasurableSingletonClass (Z z)] in
lemma place (ω : Table Z) (z : ι) {a b : ℕ} (h : a = b) :
    (show Z z from ω (z, a)) = ω (z, b) := by subst h; rfl

lemma path_eq (σ : ℕ → ∀ z, Z z) (t : ℕ) :
    {ω : Table Z | ∀ s ≤ t, current ω (counters v bad ω s) = σ s} =
      {ω | ∀ s ≤ t, current ω (choices v bad σ s) = σ s} := by
  ext ω
  have (h : (∀ s ≤ t, current ω (counters v bad ω s) = σ s) ∨
      ∀ s ≤ t, current ω (choices v bad σ s) = σ s) :
      ∀ s ≤ t, counters v bad ω s = choices v bad σ s := by
    intro s
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs
      have ih := ih (by omega)
      have now : current ω (counters v bad ω s) = σ s := by
        rcases h with h | h
        · exact h s (by omega)
        · rw [ih]; exact h s (by omega)
      funext z
      simp only [counters, choices, now]
      rw [ih]
  exact ⟨fun h s hs => this (Or.inl h) s hs ▸ h s hs,
    fun h s hs => (this (Or.inr h) s hs).symm ▸ h s hs⟩

lemma choices_mono (σ : ℕ → ∀ z, Z z) (z : ι) : Monotone fun t => choices v bad σ t z :=
  monotone_nat_of_le_succ fun t => by simp [choices]

/-- The law of the successive values: the first ones are chosen by the laws of the variables, and
each step has the probability `move`. -/
theorem chain_law (σ : ℕ → ∀ z, Z z) (t : ℕ) :
    lists μ {ω | ∀ s ≤ t, current ω (counters v bad ω s) = σ s} =
      (∏ z, μ z {σ 0 z}) * ∏ s ∈ range t, move v bad μ (σ s) (σ (s + 1)) := by
  rw [path_eq]
  induction t with
  | zero =>
    have : {ω : Table Z | ∀ s ≤ 0, current ω (choices v bad σ s) = σ s} =
        (fun ω => current ω (choices v bad σ 0)) ⁻¹' {σ 0} := by ext ω; simp
    rw [this, ← Measure.map_apply (current_measurable _) (measurableSet_singleton _),
      current_law, ← Set.univ_pi_singleton, Measure.pi_pi]
    simp
  | succ t ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih]
    have split : {ω : Table Z | ∀ s ≤ t + 1, current ω (choices v bad σ s) = σ s} =
        {ω | ∀ s ≤ t, current ω (choices v bad σ s) = σ s} ∩
          {ω | current ω (choices v bad σ (t + 1)) = σ (t + 1)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun h => ⟨fun s hs => h s (by omega), h _ le_rfl⟩, fun h s hs => by
        rcases Nat.le_succ_iff.mp hs with hs | rfl
        · exact h.1 s hs
        · exact h.2⟩
    rw [split]
    cases hA : first bad (σ t) with
    | none =>
      have same : choices v bad σ (t + 1) = choices v bad σ t := by
        funext z; simp [choices, hA]
      simp only [move, hA, same]
      split_ifs with e
      · rw [mul_one, e]
        congr 1
        exact Set.inter_eq_left.mpr fun ω h => h t le_rfl
      · rw [mul_zero]
        convert measure_empty (μ := lists μ)
        refine Set.eq_empty_of_forall_notMem fun ω h => e ?_
        exact h.2.symm.trans (h.1 t le_rfl)
    | some A =>
      have old z (hz : z ∉ v A) : choices v bad σ (t + 1) z = choices v bad σ t z := by
        simp [choices, hA, hz]
      have new z (hz : z ∈ v A) : choices v bad σ (t + 1) z = choices v bad σ t z + 1 := by
        simp [choices, hA, hz]
      simp only [move, hA]
      split_ifs with e
      · -- the places in the lists that are used up to now, and the new ones
        let S : Finset (ι × ℕ) := univ.biUnion fun z =>
          (range (choices v bad σ t z + 1)).image fun k => (z, k)
        let N : Finset (ι × ℕ) := (v A).image fun z => (z, choices v bad σ t z + 1)
        have memS z k (h : k ≤ choices v bad σ t z) : (z, k) ∈ S :=
          mem_biUnion.mpr ⟨z, mem_univ _, mem_image_of_mem _ (mem_range.mpr (by omega))⟩
        have disj : Disjoint S N := by
          rw [disjoint_left]
          intro p hp hq
          obtain ⟨z, _, hp⟩ := mem_biUnion.mp hp
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hp
          obtain ⟨z', _, e⟩ := mem_image.mp hq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          have := mem_range.mp hk
          omega
        let Y : Set (Table Z) := Set.pi N fun p => {σ (t + 1) p.1}
        have cut : {ω : Table Z | ∀ s ≤ t, current ω (choices v bad σ s) = σ s} ∩
            {ω | current ω (choices v bad σ (t + 1)) = σ (t + 1)} =
            {ω | ∀ s ≤ t, current ω (choices v bad σ s) = σ s} ∩ Y := by
          ext ω
          refine and_congr_right fun h => ⟨fun h' p hp => ?_, fun h' => funext fun z => ?_⟩
          · obtain ⟨z, hz, rfl⟩ := mem_image.mp (mem_coe.mp hp)
            exact (place ω z (new z hz)).symm.trans (congrFun h' z)
          · by_cases hz : z ∈ v A
            · exact (place ω z (new z hz)).trans
                (h' (z, choices v bad σ t z + 1) (mem_coe.mpr (mem_image_of_mem _ hz)))
            · exact (place ω z (old z hz)).trans ((congrFun (h t le_rfl) z).trans (e z hz).symm)
        rw [cut, blocks μ S N disj _ Y]
        · congr 1
          change Measure.infinitePi (fun p : ι × ℕ => μ p.1) (Set.pi N _) = _
          rw [Measure.infinitePi_pi _ fun p _ => measurableSet_singleton _,
            prod_image fun a _ b _ h => (Prod.mk.inj h).1]
        · intro ω ω' h h' s hs
          rw [← h' s hs]
          funext z
          exact (h _ (memS z _ (choices_mono v bad σ z hs))).symm
        · intro ω ω' h h' p hp
          rw [← h p (mem_coe.mp hp)]
          exact h' p hp
      · rw [mul_zero]
        convert measure_empty (μ := lists μ)
        refine Set.eq_empty_of_forall_notMem fun ω h => e fun z hz => ?_
        exact (congrFun h.2 z).symm.trans
          ((place ω z (old z hz)).trans (congrFun (h.1 t le_rfl) z))

/-! ### Step 3: the sum over all trees -/

omit [Fintype ι] [LinearOrder E] in
/-- The children that the vertices of `τ` may have. -/
def children (A : E) (τ : Finset (List E)) : Finset (List E) :=
  τ.biUnion fun u => (Dplus v (label A u)).image fun C => C :: u

omit [Fintype ι] in
lemma children_prod (A : E) (τ : Finset (List E)) (f : E → ℝ) :
    ∏ w ∈ children v A τ, f (label A w) = ∏ u ∈ τ, ∏ C ∈ Dplus v (label A u), f C := by
  rw [children, prod_biUnion]
  · refine prod_congr rfl fun u _ => ?_
    rw [prod_image fun a _ b _ h => (List.cons.inj h).1]
    rfl
  · intro u _ u' _ h
    rw [Function.onFun, disjoint_left]
    intro w hw hw'
    obtain ⟨C, _, rfl⟩ := mem_image.mp hw
    obtain ⟨C', _, e⟩ := mem_image.mp hw'
    exact h (List.cons.inj e).2.symm

omit [Fintype ι] in
lemma tree_nonempty {A : E} {τ : Finset (List E)} (h : IsTree v A τ) {w : List E} (hw : w ∈ τ) :
    w ≠ [] := by
  rcases h.child w hw with rfl | ⟨C, u, _, rfl, _⟩ <;> simp

omit [Fintype ι] in
lemma inner_subset {A : E} {τ : Finset (List E)} (h : IsTree v A τ) :
    τ.erase [A] ⊆ children v A τ := by
  intro w hw
  obtain ⟨h1, h2⟩ := mem_erase.mp hw
  rcases h.child w h2 with e | ⟨C, u, hu, rfl, hC⟩
  · exact absurd e h1
  · exact mem_biUnion.mpr ⟨u, hu, mem_image_of_mem _ hC⟩

omit [Fintype ι] in
lemma root_not_child {A : E} {τ : Finset (List E)} (h : IsTree v A τ) :
    [A] ∉ children v A τ := by
  intro hw
  obtain ⟨u, hu, hw⟩ := mem_biUnion.mp hw
  obtain ⟨C, _, e⟩ := mem_image.mp hw
  exact tree_nonempty v h hu (List.cons.inj e).2

omit [Fintype ι] in
/-- The random tree is `τ` if the children in `τ` are present and the other possible children of
its vertices are not. This determines `τ`. -/
lemma tree_subset {A : E} {τ τ' : Finset (List E)} (h : IsTree v A τ) (h' : IsTree v A τ')
    (R : Finset (List E)) (h1 : τ.erase [A] ⊆ R) (h2 : Disjoint (children v A τ' \ τ') R) :
    τ ⊆ τ' := by
  intro w
  induction w with
  | nil => intro hw; exact absurd rfl (tree_nonempty v h hw)
  | cons C u ih =>
    intro hw
    rcases h.child _ hw with e | ⟨C', u', hu, e, hC⟩
    · rw [e]; exact h'.root
    · obtain ⟨rfl, rfl⟩ := List.cons.inj e
      by_contra hn
      have hc : C :: u ∈ children v A τ' :=
        mem_biUnion.mpr ⟨u, ih hu, mem_image_of_mem _ hC⟩
      have hne : C :: u ≠ [A] := by
        intro e; exact tree_nonempty v h hu (List.cons.inj e).2
      exact disjoint_left.mp h2 (mem_sdiff.mpr ⟨hc, hn⟩) (h1 (mem_erase.mpr ⟨hne, hw⟩))

omit [Fintype ι] in
/-- The probability with which the random tree is `τ`, as in the prose. -/
lemma tree_weight (x : E → ℝ) (x0 : ∀ B, 0 < x B) (x1 : ∀ B, x B < 1) {A : E}
    {τ : Finset (List E)} (h : IsTree v A τ) :
    (∏ w ∈ τ.erase [A], x (label A w)) * ∏ w ∈ children v A τ \ τ, (1 - x (label A w)) =
      (1 - x A) / x A *
        ∏ w ∈ τ, (x (label A w) * ∏ C ∈ D v (label A w), (1 - x C)) := by
  have hroot : label A [A] = A := rfl
  have e1 : x A * ∏ w ∈ τ.erase [A], x (label A w) = ∏ w ∈ τ, x (label A w) := by
    rw [← mul_prod_erase τ (fun w => x (label A w)) h.root, hroot]
  have e2 : (1 - x A) * ∏ w ∈ τ.erase [A], (1 - x (label A w)) =
      ∏ w ∈ τ, (1 - x (label A w)) := by
    rw [← mul_prod_erase τ (fun w => 1 - x (label A w)) h.root, hroot]
  have sd : children v A τ \ τ = children v A τ \ τ.erase [A] := by
    ext w
    simp only [mem_sdiff, mem_erase, not_and]
    refine and_congr_right fun hw => ⟨fun h _ => h, fun h' => h' ?_⟩
    rintro rfl; exact root_not_child v h hw
  have e3 : (∏ w ∈ children v A τ \ τ, (1 - x (label A w))) *
      ∏ w ∈ τ.erase [A], (1 - x (label A w)) =
      ∏ u ∈ τ, ((1 - x (label A u)) * ∏ C ∈ D v (label A u), (1 - x C)) := by
    rw [sd, prod_sdiff (inner_subset v h), children_prod v A τ fun C => 1 - x C]
    refine prod_congr rfl fun u _ => ?_
    rw [Dplus_eq, prod_insert (by simp [D])]
  have pos : 0 < ∏ w ∈ τ.erase [A], (1 - x (label A w)) :=
    prod_pos fun w _ => sub_pos.mpr (x1 _)
  rw [prod_mul_distrib, ← e2] at e3
  have e4 : ∏ w ∈ children v A τ \ τ, (1 - x (label A w)) =
      (1 - x A) * ∏ u ∈ τ, ∏ C ∈ D v (label A u), (1 - x C) := by
    refine mul_right_cancel₀ pos.ne' ?_
    rw [e3]; ring
  rw [e4, prod_mul_distrib, ← e1]
  have := (x0 A).ne'
  field_simp

omit [Fintype ι] in
/-- The probabilities of finitely many trees have a sum of at most `1`. The random tree is formed
inside a finite set `U` of vertices that contains the trees and all possible children. -/
lemma tree_total (x : E → ℝ) (x0 : ∀ B, 0 < x B) (x1 : ∀ B, x B < 1) (A : E)
    (T : Finset (Finset (List E))) (hT : ∀ τ ∈ T, IsTree v A τ) :
    ∑ τ ∈ T, (∏ w ∈ τ.erase [A], x (label A w)) *
      ∏ w ∈ children v A τ \ τ, (1 - x (label A w)) ≤ 1 := by
  let U : Finset (List E) := T.biUnion fun τ => τ ∪ children v A τ
  let p : U → ℝ := fun w => x (label A w.1)
  let up (S : Finset (List E)) : Finset U := S.subtype (· ∈ U)
  have prodUp (S : Finset (List E)) (hS : S ⊆ U) (f : List E → ℝ) :
      ∏ w ∈ up S, f w.1 = ∏ w ∈ S, f w := prod_subtype_of_mem f fun w hw => hS hw
  have inU τ (hτ : τ ∈ T) : τ.erase [A] ⊆ U ∧ children v A τ \ τ ⊆ U := by
    have s : τ ∪ children v A τ ⊆ U := subset_biUnion_of_mem (fun τ => τ ∪ children v A τ) hτ
    exact ⟨(erase_subset _ _).trans (subset_union_left.trans s),
      sdiff_subset.trans (subset_union_right.trans s)⟩
  let is (τ : Finset (List E)) (R : Finset U) : Prop :=
    up (τ.erase [A]) ⊆ R ∧ Disjoint (up (children v A τ \ τ)) R
  have each : ∀ τ ∈ T, (∏ w ∈ τ.erase [A], x (label A w)) *
      ∏ w ∈ children v A τ \ τ, (1 - x (label A w)) = prob p (is τ) := by
    intro τ hτ
    have disj : Disjoint (up (τ.erase [A])) (up (children v A τ \ τ)) := by
      rw [disjoint_left]
      intro w h1 h2
      exact (mem_sdiff.mp (mem_subtype.mp h2)).2 (mem_of_mem_erase (mem_subtype.mp h1))
    rw [cylinder p _ _ disj, ← prodUp _ (inU τ hτ).1 fun w => x (label A w),
      ← prodUp _ (inU τ hτ).2 fun w => 1 - x (label A w)]
  rw [sum_congr rfl each, ← mean_card p T is]
  refine (mean_mono (fun w => (x0 _).le) (fun w => (x1 _).le) (g := fun _ => 1) fun R => ?_).trans
    (mean_const p 1).le
  -- at most one of the trees arises
  have one : (T.filter fun τ => is τ R).card ≤ 1 := by
    have sub {τ τ'} (hτ : τ ∈ T) (hτ' : τ' ∈ T) (h : is τ R) (h' : is τ' R) : τ ⊆ τ' := by
      refine tree_subset v (hT τ hτ) (hT τ' hτ') (R.map (Function.Embedding.subtype _)) ?_ ?_
      · intro w hw
        exact mem_map.mpr ⟨⟨w, (inU τ hτ).1 hw⟩, h.1 (mem_subtype.mpr hw), rfl⟩
      · rw [disjoint_left]
        intro w hw hR
        obtain ⟨u, hu, rfl⟩ := mem_map.mp hR
        exact disjoint_left.mp h'.2 (mem_subtype.mpr hw) hu
    refine card_le_one.mpr fun τ h τ' h' => ?_
    obtain ⟨h1, h2⟩ := mem_filter.mp h
    obtain ⟨h1', h2'⟩ := mem_filter.mp h'
    exact Subset.antisymm (sub h1 h1' h2 h2') (sub h1' h1 h2' h2)
  exact_mod_cast one

/-- Step 3. The sum over all finite trees with the root label `A`. -/
lemma step3 (x : E → ℝ) (x0 : ∀ B, 0 < x B) (x1 : ∀ B, x B < 1)
    (hx : ∀ B, P bad μ B ≤ ENNReal.ofReal (x B * ∏ C ∈ D v B, (1 - x C))) (A : E) :
    ∑' τ : {τ : Finset (List E) // IsTree v A τ}, ∏ w ∈ τ.1, P bad μ (label A w) ≤
      ENNReal.ofReal (x A / (1 - x A)) := by
  have pos B : 0 ≤ x B * ∏ C ∈ D v B, (1 - x C) :=
    mul_nonneg (x0 B).le (prod_nonneg fun C _ => sub_nonneg.mpr (x1 C).le)
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  have bound : ∑ τ ∈ T, ∏ w ∈ τ.1, P bad μ (label A w) ≤
      ENNReal.ofReal (∑ τ ∈ T, ∏ w ∈ τ.1,
        (x (label A w) * ∏ C ∈ D v (label A w), (1 - x C))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun τ _ => prod_nonneg fun w _ => pos _]
    refine sum_le_sum fun τ _ => ?_
    rw [ENNReal.ofReal_prod_of_nonneg fun w _ => pos _]
    exact prod_le_prod fun w _ => hx _
  refine bound.trans (ENNReal.ofReal_le_ofReal ?_)
  have total := tree_total v x x0 x1 A (T.map (Function.Embedding.subtype _)) (by
    intro τ hτ
    obtain ⟨σ, _, rfl⟩ := mem_map.mp hτ
    exact σ.2)
  rw [sum_map] at total
  have e : ∀ τ ∈ T, (∏ w ∈ (Function.Embedding.subtype (IsTree v A) τ).erase [A],
      x (label A w)) * ∏ w ∈ children v A (Function.Embedding.subtype (IsTree v A) τ) \
        (Function.Embedding.subtype (IsTree v A) τ), (1 - x (label A w)) =
      (1 - x A) / x A * ∏ w ∈ τ.1, (x (label A w) * ∏ C ∈ D v (label A w), (1 - x C)) :=
    fun τ _ => tree_weight v x x0 x1 τ.2
  rw [sum_congr rfl e, ← mul_sum] at total
  have a := x0 A
  have b := sub_pos.mpr (x1 A)
  rw [le_div_iff₀ b]
  rw [div_mul_eq_mul_div, div_le_one a] at total
  linarith

/-! ### Step 4: the conclusion -/

lemma counters_measurable (t : ℕ) : Measurable fun ω : Table Z => counters v bad ω t := by
  have now : Measurable fun q : (ι → ℕ) × Table Z => current q.2 q.1 :=
    measurable_from_prod_countable_right fun c => current_measurable c
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have next : Measurable fun q : (∀ z, Z z) × (ι → ℕ) => fun z => q.2 z +
        if ∃ A, first bad q.1 = some A ∧ z ∈ v A then 1 else 0 := measurable_of_countable _
    exact next.comp ((now.comp (ih.prodMk measurable_id)).prodMk ih)

lemma taken_measurable (t : ℕ) (o : Option E) :
    MeasurableSet {ω : Table Z | taken v bad ω t = o} := by
  have now : Measurable fun q : (ι → ℕ) × Table Z => current q.2 q.1 :=
    measurable_from_prod_countable_right fun c => current_measurable c
  have := now.comp ((counters_measurable v bad t).prodMk measurable_id)
  exact this (Set.toFinite {σ : ∀ z, Z z | first bad σ = o}).measurableSet

/-- The number of times at which `A` is taken. -/
def times (A : E) (ω : Table Z) : ℝ≥0∞ := ∑' t, if taken v bad ω t = some A then 1 else 0

lemma times_measurable (A : E) : Measurable (times v bad (Z := Z) A) :=
by
  unfold times
  simp_rw [tsum_eq_iSup_sum]
  exact Measurable.iSup fun T => Finset.measurable_sum _ fun t _ =>
    Measurable.ite (taken_measurable v bad t _) measurable_const measurable_const

/-- The lists for which `τ` has the property of step 1 and all its conditions hold. -/
def possible (A : E) (τ : Finset (List E)) : Set (Table Z) :=
  {ω | Proper v A τ ∧ ∀ w ∈ τ, Checks v bad A τ w ω}

omit [Fintype ι] [∀ z, Fintype (Z z)] [∀ z, MeasurableSpace (Z z)]
  [∀ z, MeasurableSingletonClass (Z z)] in
/-- The number of times is at most the number of trees that occur, by the first step. -/
lemma times_le (dep : ∀ A σ σ', (∀ z ∈ v A, σ z = σ' z) → (σ ∈ bad A ↔ σ' ∈ bad A))
    (A : E) (ω : Table Z) :
    times v bad A ω ≤ ∑' τ : {τ : Finset (List E) // IsTree v A τ},
      if ω ∈ possible v bad A τ.1 then 1 else 0 := by
  set c : ℕ → E := fun s => (taken v bad ω s).getD A with hc
  let S := {t // taken v bad ω t = some A}
  let tree : S → {τ : Finset (List E) // IsTree v A τ} := fun t =>
    ⟨history v A c t.1, grow_tree v A c t.1 t.1⟩
  have inj : Function.Injective tree := by
    intro s t h
    have e : history v A c s.1 = history v A c t.1 := congrArg Subtype.val h
    have cs : c s.1 = A := by simp [hc, s.2]
    have ct : c t.1 = A := by simp [hc, t.2]
    rcases lt_trichotomy s.1 t.1 with l | l | l
    · exact absurd e (step1 v A c _ _ l cs)
    · exact Subtype.ext l
    · exact absurd e.symm (step1 v A c _ _ l ct)
  have lhs : times v bad A ω = ∑' _t : S, (1 : ℝ≥0∞) := by
    refine Eq.trans ?_ (tsum_subtype {t | taken v bad ω t = some A} fun _ => (1 : ℝ≥0∞)).symm
    refine tsum_congr fun t => ?_
    simp [Set.indicator]
  rw [lhs]
  refine le_trans (tsum_le_tsum fun t => ?_) (tsum_comp_le_tsum_of_injective inj _)
  rw [ite_eq_left (show ω ∈ possible v bad A (tree t).1 from
    (occurs_checks v bad dep A _ ω ⟨t.1, t.2, rfl⟩).2)]

/-- comb.probabilistic.resampling.proof. The mean number of times at which `A` is taken, and the
end of the procedure with probability `1`, when no event happens. -/
theorem resampling (dep : ∀ A σ σ', (∀ z ∈ v A, σ z = σ' z) → (σ ∈ bad A ↔ σ' ∈ bad A))
    (x : E → ℝ) (x0 : ∀ A, 0 < x A) (x1 : ∀ A, x A < 1)
    (hx : ∀ A, (Measure.pi μ).real (bad A) ≤ x A * ∏ B ∈ D v A, (1 - x B)) :
    (∀ A, Measurable (times v bad (Z := Z) A) ∧
      ∫⁻ ω, times v bad A ω ∂lists μ ≤ ENNReal.ofReal (x A / (1 - x A))) ∧
    ∀ᵐ ω ∂lists μ, ∃ t, (∀ s, taken v bad ω (t + s) = none) ∧
      ∀ A, current ω (counters v bad ω t) ∉ bad A := by
  have hx' A : P bad μ A ≤ ENNReal.ofReal (x A * ∏ B ∈ D v A, (1 - x B)) := by
    rw [P, ← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi μ) (bad A))]
    exact ENNReal.ofReal_le_ofReal (hx A)
  have mean A : ∫⁻ ω, times v bad A ω ∂lists μ ≤ ENNReal.ofReal (x A / (1 - x A)) := by
    have meas (τ : Finset (List E)) : MeasurableSet (possible v bad (Z := Z) A τ) := by
      have : possible v bad (Z := Z) A τ = {_ω | Proper v A τ} ∩
          ⋂ w ∈ τ, (fun ω => current ω (deeper v A τ w)) ⁻¹' bad (label A w) := by
        ext ω; simp [possible, Checks]
      rw [this]
      exact (MeasurableSet.const _).inter (Finset.measurableSet_biInter _ fun w _ =>
        current_measurable _ (Set.toFinite _).measurableSet)
    calc ∫⁻ ω, times v bad A ω ∂lists μ
        ≤ ∫⁻ ω, ∑' τ : {τ : Finset (List E) // IsTree v A τ},
            (if ω ∈ possible v bad A τ.1 then (1 : ℝ≥0∞) else 0) ∂lists μ :=
          lintegral_mono fun ω => times_le v bad dep A ω
      _ = ∑' τ : {τ : Finset (List E) // IsTree v A τ}, lists μ (possible v bad A τ.1) := by
          rw [lintegral_tsum (f := fun (τ : {τ : Finset (List E) // IsTree v A τ}) ω =>
            if ω ∈ possible v bad A τ.1 then (1 : ℝ≥0∞) else 0) fun τ =>
            (Measurable.ite (meas τ.1) measurable_const measurable_const).aemeasurable]
          refine tsum_congr fun τ => ?_
          rw [← lintegral_indicator_one (meas τ.1)]
          refine lintegral_congr fun ω => ?_
          simp [Set.indicator]
      _ ≤ ∑' τ : {τ : Finset (List E) // IsTree v A τ}, ∏ w ∈ τ.1, P bad μ (label A w) := by
          refine tsum_le_tsum fun τ => ?_
          by_cases hτ : Proper v A τ.1
          · rw [← checks_independent v bad μ dep A τ.1 hτ]
            exact measure_mono fun ω h => h.2
          · have : possible v bad (Z := Z) A τ.1 = ∅ :=
              Set.eq_empty_of_forall_notMem fun ω h => hτ h.1
            simp [this]
      _ ≤ _ := step3 v bad μ x x0 x1 hx' A
  refine ⟨fun A => ⟨times_measurable v bad A, mean A⟩, ?_⟩
  have finite : ∀ᵐ ω ∂lists μ, ∀ A, times v bad A ω < ⊤ :=
    ae_all_iff.mpr fun A => ae_lt_top (times_measurable v bad A)
      ((mean A).trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [finite] with ω hω
  have stop : ∃ t, taken v bad ω t = none := by
    by_contra h
    push Not at h
    have all : ∑ A, times v bad A ω = ⊤ := by
      unfold times
      rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
      have : ∀ t, ∑ A, (if taken v bad ω t = some A then (1 : ℝ≥0∞) else 0) = 1 := by
        intro t
        obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.mp (h t)
        simp [hB]
      simp [this]
    exact (ENNReal.sum_lt_top.mpr fun A _ => hω A).ne all
  obtain ⟨t, ht⟩ := stop
  exact ⟨t, stays v bad ω t ht, first_none bad ht⟩

end Arche.Lessons.Probabilistic.Resampling
