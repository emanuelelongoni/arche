import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

/-! Certificates for the claims on the page of `top.limits.continuity`. -/

set_option autoImplicit false

open Filter Topology

namespace Arche.Drills.Claims.ContinuousMaps

/-- The rules for the open sets, in the words of the page: the empty set and the whole set are open,
every union of open sets is open, and so is the intersection of finitely many. -/
def IsTopology {X : Type*} (O : Set (Set X)) : Prop :=
  ∅ ∈ O ∧ Set.univ ∈ O ∧ (∀ F ⊆ O, ⋃₀ F ∈ O) ∧ ∀ F ⊆ O, F.Finite → ⋂₀ F ∈ O

/-- Continuity for given families of open sets: the inverse image of every open set is open. -/
def ContinuousFor {X Y : Type*} (OX : Set (Set X)) (OY : Set (Set Y)) (f : X → Y) : Prop :=
  ∀ V ∈ OY, f ⁻¹' V ∈ OX

/-- `U` leaves room around `x`: finitely many tolerances that contain `x` have an intersection that
lies in `U`. No tolerances at all have the intersection `X`. -/
def LeavesRoom {X : Type*} (T : Set (Set X)) (U : Set X) (x : X) : Prop :=
  ∃ F : Set (Set X), F.Finite ∧ F ⊆ T ∧ (∀ A ∈ F, x ∈ A) ∧ ⋂₀ F ⊆ U

/-- For finite intersections it is enough to look at the whole set and at two sets. -/
theorem finite_inter {X : Type*} {O : Set (Set X)} (h1 : Set.univ ∈ O)
    (h2 : ∀ A ∈ O, ∀ B ∈ O, A ∩ B ∈ O) : ∀ F ⊆ O, F.Finite → ⋂₀ F ∈ O := by
  intro F hF hfin
  induction F, hfin using Set.Finite.induction_on with
  | empty => simpa using h1
  | @insert a s _ _ ih =>
    rw [Set.sInter_insert]
    exact h2 _ (hF (Set.mem_insert _ _)) _ (ih fun x hx => hF (Set.mem_insert_of_mem _ hx))

/-- For finite unions it is enough to look at the empty set and at two sets. -/
theorem finite_union {X : Type*} {O : Set (Set X)} (h1 : ∅ ∈ O)
    (h2 : ∀ A ∈ O, ∀ B ∈ O, A ∪ B ∈ O) : ∀ F ⊆ O, F.Finite → ⋃₀ F ∈ O := by
  intro F hF hfin
  induction F, hfin using Set.Finite.induction_on with
  | empty => simpa using h1
  | @insert a s _ _ ih =>
    rw [Set.sUnion_insert]
    exact h2 _ (hF (Set.mem_insert _ _)) _ (ih fun x hx => hF (Set.mem_insert_of_mem _ hx))

/-- The rules above are those of Mathlib: a family of sets obeys them exactly when it consists of
the open sets of a topology in the sense of Mathlib. -/
theorem isTopology_iff {X : Type*} (O : Set (Set X)) :
    IsTopology O ↔ ∃ t : TopologicalSpace X, O = {U | IsOpen[t] U} := by
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    refine ⟨⟨fun U => U ∈ O, h1, fun A B hA hB => ?_, fun F hF => h2 F hF⟩, rfl⟩
    have := h3 {A, B} (by rintro _ (rfl | rfl) <;> assumption) (by simp)
    simpa using this
  · rintro ⟨t, rfl⟩
    exact ⟨isOpen_empty, isOpen_univ, fun F hF => isOpen_sUnion hF,
      fun F hF hfin => hfin.isOpen_sInter hF⟩

/-- `top.limits.continuity#tolerances`: for any family `T` of subsets of `X` the sets that leave room
around each of their points form a topology, and every topology arises in this way from a family. -/
theorem tolerances {X : Type*} :
    (∀ T : Set (Set X), IsTopology {U | ∀ x ∈ U, LeavesRoom T U x}) ∧
    ∀ O : Set (Set X), IsTopology O →
      ∃ T : Set (Set X), O = {U | ∀ x ∈ U, LeavesRoom T U x} := by
  constructor
  · intro T
    have hu : Set.univ ∈ {U | ∀ x ∈ U, LeavesRoom T U x} := fun x _ =>
      ⟨∅, Set.finite_empty, Set.empty_subset _, by simp, Set.subset_univ _⟩
    refine ⟨fun x hx => hx.elim, hu, ?_, finite_inter hu ?_⟩
    · rintro F hF x ⟨U, hU, hx⟩
      obtain ⟨G, h1, h2, h3, h4⟩ := hF hU x hx
      exact ⟨G, h1, h2, h3, h4.trans (Set.subset_sUnion_of_mem hU)⟩
    · rintro U hU V hV x ⟨hxU, hxV⟩
      obtain ⟨G, h1, h2, h3, h4⟩ := hU x hxU
      obtain ⟨H, k1, k2, k3, k4⟩ := hV x hxV
      refine ⟨G ∪ H, h1.union k1, Set.union_subset h2 k2, ?_, ?_⟩
      · rintro A (hA | hA)
        exacts [h3 A hA, k3 A hA]
      · rw [Set.sInter_union]
        exact Set.inter_subset_inter h4 k4
  · rintro O ⟨_, _, h2, h3⟩
    refine ⟨O, Set.Subset.antisymm (fun U hU x hx => ⟨{U}, Set.finite_singleton U, by simpa using hU,
      by simpa using hx, by simp⟩) fun U hU => ?_⟩
    have e : U = ⋃₀ {W | W ∈ O ∧ W ⊆ U} := by
      refine Set.Subset.antisymm (fun x hx => ?_) (Set.sUnion_subset fun W hW => hW.2)
      obtain ⟨F, f1, f2, f3, f4⟩ := hU x hx
      exact ⟨⋂₀ F, ⟨h3 F f2 f1, f4⟩, f3⟩
    rw [e]
    exact h2 _ fun W hW => hW.1

/-- `top.limits.continuity#taps`: the numbers between 37 and 40 form an open set and `{38}` is not
open. If `f` is below 37 to the left of `p` and is 38 at `p`, the positions with a value between 37
and 40 contain `p` and do not form an open set. For a continuous `f` they form an open set. -/
theorem taps :
    IsOpen {t : ℝ | 37 < t ∧ t < 40} ∧ ¬ IsOpen ({38} : Set ℝ) ∧
    (∀ (f : ℝ → ℝ) (p : ℝ), (∀ x < p, f x < 37) → f p = 38 →
      p ∈ f ⁻¹' {t | 37 < t ∧ t < 40} ∧ ¬ IsOpen (f ⁻¹' {t | 37 < t ∧ t < 40})) ∧
    ∀ f : ℝ → ℝ, Continuous f → IsOpen (f ⁻¹' {t | 37 < t ∧ t < 40}) := by
  have o : IsOpen {t : ℝ | 37 < t ∧ t < 40} := isOpen_Ioo
  refine ⟨o, not_isOpen_singleton _, fun f p h hp => ?_, fun f hf => o.preimage hf⟩
  have hm : p ∈ f ⁻¹' {t | 37 < t ∧ t < 40} := by
    constructor <;> rw [hp] <;> norm_num
  refine ⟨hm, fun ho => ?_⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho p hm
  have h1 : p - r / 2 ∈ Metric.ball p r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  exact absurd (hb h1).1 (not_lt.mpr (h _ (by linarith)).le)

/-- The subsets of `{0, 1}` other than `{0}`. -/
def twoPointOpens : Set (Set (Fin 2)) := {S | S ≠ {0}}

/-- `top.limits.continuity#alarm`: the subsets of `{0, 1}` other than `{0}` are `∅`, `{1}` and
`{0, 1}`. With these as open sets the alarm that rings for `x > 80` is continuous and the alarm that
rings for `x ≥ 80` is not. With every subset open neither is. -/
theorem alarm :
    twoPointOpens = {∅, {1}, {0, 1}} ∧
    ContinuousFor {U : Set ℝ | IsOpen U} twoPointOpens (fun x => if x > 80 then 1 else 0) ∧
    ¬ ContinuousFor {U : Set ℝ | IsOpen U} twoPointOpens (fun x => if x ≥ 80 then 1 else 0) ∧
    ¬ ContinuousFor {U : Set ℝ | IsOpen U} Set.univ
      (fun x => if x > 80 then (1 : Fin 2) else 0) ∧
    ¬ ContinuousFor {U : Set ℝ | IsOpen U} Set.univ
      (fun x => if x ≥ 80 then (1 : Fin 2) else 0) := by
  have e : twoPointOpens = {∅, {1}, {0, 1}} := by
    ext S
    simp only [twoPointOpens, Set.mem_ofPred_eq, ne_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.ext_iff, Fin.forall_fin_two]
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;> simp [h0, h1]
  have one : ({1} : Set (Fin 2)) ∈ twoPointOpens := by rw [e]; simp
  have ici : ¬ IsOpen ((fun x : ℝ => if x ≥ 80 then (1 : Fin 2) else 0) ⁻¹' {1}) := by
    have : (fun x : ℝ => if x ≥ 80 then (1 : Fin 2) else 0) ⁻¹' {1} = Set.Ici 80 := by
      ext x; by_cases h : 80 ≤ x <;> simp [h]
    rw [this]
    intro h
    have := h.interior_eq
    rw [interior_Ici] at this
    exact Set.self_notMem_Ioi (this ▸ Set.self_mem_Ici : (80 : ℝ) ∈ Set.Ioi 80)
  refine ⟨e, ?_, fun h => ici (h {1} one), fun h => ?_, fun h => ici (h {1} trivial)⟩
  · intro V hV
    rw [e] at hV
    change @IsOpen ℝ _ _
    rcases hV with rfl | rfl | rfl
    · exact isOpen_empty
    · convert (isOpen_Ioi : IsOpen (Set.Ioi (80 : ℝ))) using 1
      ext x; by_cases h : 80 < x <;> simp [h]
    · convert (isOpen_univ : IsOpen (Set.univ : Set ℝ)) using 1
      ext x; by_cases h : 80 < x <;> simp [h]
  · have h0 : IsOpen ((fun x : ℝ => if x > 80 then (1 : Fin 2) else 0) ⁻¹' {0}) := h {0} trivial
    have : (fun x : ℝ => if x > 80 then (1 : Fin 2) else 0) ⁻¹' {0} = Set.Iic 80 := by
      ext x; by_cases h : 80 < x <;> simp [h, not_le.mpr, not_lt.mp]
    rw [this] at h0
    have := h0.interior_eq
    rw [interior_Iic] at this
    exact Set.self_notMem_Iio (this ▸ Set.self_mem_Iic : (80 : ℝ) ∈ Set.Iio 80)

/-- The open sets of strings, in the words of the page: for each string in the set some finite
beginning already guarantees that one is in it. -/
def stringOpens : Set (Set (ℕ → Bool)) :=
  {S | ∀ s ∈ S, ∃ n : ℕ, ∀ t : ℕ → Bool, (∀ i < n, t i = s i) → t ∈ S}

/-- These are the open sets of the product topology. -/
theorem mem_stringOpens (S : Set (ℕ → Bool)) : S ∈ stringOpens ↔ IsOpen S := by
  constructor
  · intro h
    rw [isOpen_iff_forall_mem_open]
    intro s hs
    obtain ⟨n, hn⟩ := h s hs
    refine ⟨⋂ i ∈ Set.Iio n, {t | t i = s i}, fun t ht => hn t (by simpa using ht), ?_, by simp⟩
    exact (Set.finite_Iio n).isOpen_biInter fun i _ =>
      show IsOpen ((fun t : ℕ → Bool => t i) ⁻¹' {s i}) from
        (isOpen_discrete _).preimage (continuous_apply i)
  · intro h s hs
    obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.mp h s hs
    refine ⟨I.sup id + 1, fun t ht => hI fun i hi => ?_⟩
    rw [ht i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]
    exact (hu i hi).2

/-- The sets that contain with each `x` all larger elements. -/
def upperOpens (P : Type*) [PartialOrder P] : Set (Set P) :=
  {U | ∀ x ∈ U, ∀ y, x ≤ y → y ∈ U}

/-- `top.limits.continuity#table`, the five rows of the first table: real numbers, strings, ordered
sets, sets with every subset open, and the space of two points. -/
theorem table :
    ((∀ S : Set ℝ, IsOpen S ↔ ∀ x ∈ S, ∃ r > 0, ∀ y, |y - x| < r → y ∈ S) ∧
      ∀ f : ℝ → ℝ, Continuous f ↔
        ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, |y - x| < δ → |f y - f x| < ε) ∧
    (IsTopology stringOpens ∧ (∀ S, S ∈ stringOpens ↔ IsOpen S) ∧
      ∀ f : (ℕ → Bool) → ℤ, ContinuousFor stringOpens Set.univ f ↔
        ∀ s, ∃ n : ℕ, ∀ t, (∀ i < n, t i = s i) → f t = f s) ∧
    (∀ (P Q : Type*) [PartialOrder P] [PartialOrder Q], IsTopology (upperOpens P) ∧
      ∀ f : P → Q, ContinuousFor (upperOpens P) (upperOpens Q) f ↔
        ∀ x y, x ≤ y → f x ≤ f y) ∧
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y], (∀ U : Set X, IsOpen U) →
      ∀ f : X → Y, Continuous f) ∧
    (IsTopology twoPointOpens ∧ ∀ (X : Type*) [TopologicalSpace X],
      Set.BijOn (fun f : X → Fin 2 => f ⁻¹' {1})
        {f | ContinuousFor {U | IsOpen U} twoPointOpens f} {U | IsOpen U}) := by
  refine ⟨⟨fun S => ?_, fun f => ?_⟩, ⟨?_, mem_stringOpens, fun f => ⟨fun h s => ?_, ?_⟩⟩, ?_,
    fun X Y _ _ h f => ⟨fun _ _ => h _⟩, ?_, ?_⟩
  · simp only [Metric.isOpen_iff, Set.subset_def, Metric.mem_ball, Real.dist_eq]
  · simp only [Metric.continuous_iff, Real.dist_eq]
  · exact (isTopology_iff _).mpr ⟨inferInstance, Set.ext mem_stringOpens⟩
  · exact h {f s} trivial s rfl
  · intro h V _ s hs
    obtain ⟨n, hn⟩ := h s
    exact ⟨n, fun t ht => by rw [Set.mem_preimage, hn t ht]; exact hs⟩
  · intro P Q _ _
    refine ⟨⟨fun x hx => hx.elim, fun _ _ _ _ => trivial, ?_, ?_⟩, fun f => ⟨?_, ?_⟩⟩
    · rintro F hF x ⟨U, hU, hx⟩ y hy
      exact ⟨U, hU, hF hU x hx y hy⟩
    · intro F hF _ x hx y hy U hU
      exact hF hU x (hx U hU) y hy
    · intro h x y hxy
      exact h {q | f x ≤ q} (fun a ha b hb => le_trans ha hb) x (le_refl (f x)) y hxy
    · intro h V hV x hx y hy
      exact hV _ hx _ (h x y hy)
  · have two : ∀ S : Set (Fin 2), S ∈ twoPointOpens ↔ (0 ∈ S → 1 ∈ S) := by
      intro S
      constructor
      · intro h h0
        by_contra h1
        refine h (Set.ext fun i => ?_)
        fin_cases i <;> simp [h0, h1]
      · rintro h rfl
        simpa using h rfl
    refine ⟨by simp [two], by simp [two], fun F hF => ?_, fun F hF _ => ?_⟩
    · rw [two]
      rintro ⟨S, hS, h0⟩
      exact ⟨S, hS, (two S).mp (hF hS) h0⟩
    · rw [two]
      exact fun h S hS => (two S).mp (hF hS) (h S hS)
  · intro X _
    have ne : ∀ i : Fin 2, i ≠ 1 ↔ i = 0 := by decide
    refine ⟨fun f hf => hf {1} (fun h => ?_), fun f _ g _ h => ?_, fun U hU => ?_⟩
    · have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ rfl
      simp at this
    · funext x
      have hx : f x = 1 ↔ g x = 1 := Set.ext_iff.mp h x
      by_cases h1 : f x = 1
      · rw [h1, hx.mp h1]
      · rw [(ne _).mp h1, (ne _).mp fun k => h1 (hx.mpr k)]
    · classical
      refine ⟨fun x => if x ∈ U then 1 else 0, fun V hV => ?_, by ext x; simp⟩
      change IsOpen _
      by_cases h1 : (1 : Fin 2) ∈ V
      · by_cases h0 : (0 : Fin 2) ∈ V
        · convert isOpen_univ (X := X)
          ext x; by_cases hx : x ∈ U <;> simp [hx, h0, h1]
        · convert (show IsOpen U from hU)
          ext x; by_cases hx : x ∈ U <;> simp [hx, h0, h1]
      · by_cases h0 : (0 : Fin 2) ∈ V
        · refine (hV (Set.ext fun i => ?_)).elim
          fin_cases i <;> simp [h0, h1]
        · convert isOpen_empty (X := X)
          ext x; by_cases hx : x ∈ U <;> simp [hx, h0, h1]

/-- `top.limits.continuity#move`: the inverse image under a composition, compositions of continuous
maps, the three sets given by a condition, inverse images and the operations on sets, and the
two failures of images. -/
theorem move :
    (∀ (X Y Z : Type*) (f : X → Y) (g : Y → Z) (W : Set Z),
      (g ∘ f) ⁻¹' W = f ⁻¹' (g ⁻¹' W)) ∧
    (∀ (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (f : X → Y) (g : Y → Z), Continuous f → Continuous g → Continuous (g ∘ f)) ∧
    IsOpen {p : ℝ × ℝ | p.1 * p.2 > 1} ∧
    (∀ n : ℕ, IsOpen {A : Matrix (Fin n) (Fin n) ℝ | A.det ≠ 0}) ∧
    (∀ (X : Type*) [TopologicalSpace X] (f : X → ℝ), Continuous f → IsClosed {x | f x = 0}) ∧
    (∀ (X Y : Type*) (f : X → Y),
      (∀ V W : Set Y, f ⁻¹' (V ∩ W) = f ⁻¹' V ∩ f ⁻¹' W ∧ f ⁻¹' (V ∪ W) = f ⁻¹' V ∪ f ⁻¹' W) ∧
      (∀ F : Set (Set Y), f ⁻¹' (⋂₀ F) = ⋂ V ∈ F, f ⁻¹' V ∧ f ⁻¹' (⋃₀ F) = ⋃ V ∈ F, f ⁻¹' V) ∧
      ∀ V : Set Y, f ⁻¹' Vᶜ = (f ⁻¹' V)ᶜ) ∧
    (∃ (f : ℝ → ℝ) (A B : Set ℝ), A.Nonempty ∧ B.Nonempty ∧ A ∩ B = ∅ ∧ f '' A = f '' B) ∧
    ∀ c : ℝ, ∃ U : Set ℝ, IsOpen U ∧ ¬ IsOpen ((fun _ : ℝ => c) '' U) := by
  refine ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ f g hf hg => hg.comp hf,
    isOpen_lt continuous_const (continuous_fst.mul continuous_snd),
    fun n => isOpen_ne_fun (Continuous.matrix_det continuous_id) continuous_const,
    fun X _ f hf => isClosed_eq hf continuous_const,
    fun X Y f => ⟨fun V W => ⟨rfl, rfl⟩,
      fun F => ⟨Set.preimage_sInter, Set.preimage_sUnion⟩, fun V => rfl⟩,
    ⟨fun _ => 0, {0}, {1}, by simp, by simp, by simp, by simp⟩,
    fun c => ⟨Set.univ, isOpen_univ, ?_⟩⟩
  rw [Set.image_univ, Set.range_const]
  exact not_isOpen_singleton c

/-- The topology on `ℝ` whose open sets are the empty set and the sets with a countable complement. -/
@[instance_reducible]
def countableComplement : TopologicalSpace ℝ where
  IsOpen U := U = ∅ ∨ Uᶜ.Countable
  isOpen_univ := Or.inr (by simp)
  isOpen_inter := by
    rintro A B (rfl | hA) (rfl | hB)
    · simp
    · simp
    · simp
    · exact Or.inr (by rw [Set.compl_inter]; exact hA.union hB)
  isOpen_sUnion := by
    intro F hF
    by_cases h : ∃ U ∈ F, U ≠ ∅
    · obtain ⟨U, hU, hne⟩ := h
      exact Or.inr (((hF U hU).resolve_left hne).mono
        (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hU)))
    · push Not at h
      exact Or.inl (Set.sUnion_eq_empty.mpr h)

/-- `top.limits.continuity#rivals`: what the second table says about the changed definitions. -/
theorem rivals :
    (⋂ (n : ℕ) (_ : 1 ≤ n), Set.Ioo (-(1 / n : ℝ)) (1 / n)) = {0} ∧
    (∀ O : Set (Set ℝ), IsTopology O → (∀ U, IsOpen U → U ∈ O) → (∀ F ⊆ O, ⋂₀ F ∈ O) →
      ∀ U, U ∈ O) ∧
    (∃ O : Set (Set ℝ), ∅ ∈ O ∧ Set.univ ∈ O ∧ (∀ F ⊆ O, F.Finite → ⋃₀ F ∈ O) ∧
      (∀ F ⊆ O, F.Finite → ⋂₀ F ∈ O) ∧
      ∃ U : Set ℝ, (∀ x ∈ U, ∃ V ∈ O, x ∈ V ∧ V ⊆ U) ∧ U ∉ O) ∧
    (∀ c : ℝ, Continuous (fun _ : ℝ => c) ∧
      ∃ U : Set ℝ, IsOpen U ∧ ¬ IsOpen ((fun _ : ℝ => c) '' U)) ∧
    ((∀ S : Set (Fin 2), IsOpen S) ∧ ∀ f : ℝ → Fin 2, (∀ x < 0, f x = 0) → (∀ x ≥ 0, f x = 1) →
      (∀ U, IsOpen U → IsOpen (f '' U)) ∧ ¬ Continuous f) ∧
    (∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y] (f : X → Y), Continuous f ↔
      ∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) → Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) ∧
    ∃ (X : Type) (_ : TopologicalSpace X),
      (∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) → ∃ N, ∀ n ≥ N, u n = x) ∧
      (∃ U : Set X, ¬ IsOpen U) ∧
      ∃ (Y : Type) (_ : TopologicalSpace Y) (f : X → Y),
        (∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) →
          Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) ∧ ¬ Continuous f := by
  refine ⟨?_, ?_, ?_, fun c => ⟨continuous_const, Set.univ, isOpen_univ, by
      rw [Set.image_univ, Set.range_const]; exact not_isOpen_singleton c⟩,
    ⟨fun S => isOpen_discrete S, fun f h0 h1 => ⟨fun U _ => isOpen_discrete _, fun hc => ?_⟩⟩,
    fun X Y _ _ f => ⟨fun h u x hu => (h.tendsto x).comp hu,
      fun h => continuous_iff_seqContinuous.mpr fun u x hu => h u x hu⟩, ?_⟩
  · ext x
    simp only [Set.mem_iInter, Set.mem_Ioo, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hx)
      have := abs_lt.mpr (h (n + 1) (by omega))
      push_cast at this
      linarith
    · rintro rfl n hn
      have : (0 : ℝ) < 1 / n := by positivity
      constructor <;> linarith
  · intro O _ h1 h2 U
    have e : U = ⋂₀ ((fun y => ({y}ᶜ : Set ℝ)) '' Uᶜ) := by
      ext x
      simp only [Set.sInter_image, Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun hx y hy hxy => hy (hxy ▸ hx), fun h => by_contra fun hx => h x hx rfl⟩
    rw [e]
    refine h2 _ ?_
    rintro _ ⟨y, _, rfl⟩
    exact h1 _ isOpen_compl_singleton
  · have h0 : (∅ : Set ℝ) ∈ {S : Set ℝ | IsOpen S ∧ (BddAbove S ∨ S = Set.univ)} :=
      ⟨isOpen_empty, Or.inl bddAbove_empty⟩
    have h1 : Set.univ ∈ {S : Set ℝ | IsOpen S ∧ (BddAbove S ∨ S = Set.univ)} :=
      ⟨isOpen_univ, Or.inr rfl⟩
    refine ⟨{S | IsOpen S ∧ (BddAbove S ∨ S = Set.univ)}, h0, h1, finite_union h0 ?_,
      finite_inter h1 ?_, Set.Ioi 0, fun x hx => ⟨Set.Ioo 0 (x + 1), ⟨isOpen_Ioo, Or.inl bddAbove_Ioo⟩,
        ⟨hx, by linarith⟩, fun y hy => hy.1⟩, ?_⟩
    · rintro A ⟨hA, hA' | rfl⟩ B ⟨hB, hB' | rfl⟩
      · exact ⟨hA.union hB, Or.inl (hA'.union hB')⟩
      all_goals simp
    · rintro A ⟨hA, hA' | rfl⟩ B ⟨hB, hB'⟩
      · exact ⟨hA.inter hB, Or.inl (hA'.mono Set.inter_subset_left)⟩
      · simpa using ⟨hB, hB'⟩
    · rintro ⟨_, h | h⟩
      · exact not_bddAbove_Ioi 0 h
      · have : (0 : ℝ) ∈ Set.Ioi (0 : ℝ) := h ▸ trivial
        exact lt_irrefl (0 : ℝ) this
  · have ho := (isOpen_discrete ({1} : Set (Fin 2))).preimage hc
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho 0 (h1 0 le_rfl)
    have hm : -(r / 2) ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    have k : f (-(r / 2)) = 1 := hb hm
    rw [h0 _ (by linarith)] at k
    exact absurd k (by decide)
  · have key : ∀ (u : ℕ → ℝ) (x : ℝ), Tendsto u atTop (@nhds ℝ countableComplement x) →
        ∃ N, ∀ n ≥ N, u n = x := by
      intro u x hu
      have hV : @IsOpen ℝ countableComplement (Set.range u \ {x})ᶜ :=
        Or.inr (by rw [compl_compl]; exact (Set.countable_range u).mono Set.sdiff_subset)
      have := hu.eventually (@IsOpen.mem_nhds ℝ countableComplement x _ hV (by simp))
      obtain ⟨N, hN⟩ := eventually_atTop.mp this
      exact ⟨N, fun n hn => by_contra fun h => hN n hn ⟨⟨n, rfl⟩, h⟩⟩
    have hz : ¬ @IsOpen ℝ countableComplement {0} := by
      rintro (h | h)
      · exact (Set.singleton_nonempty (0 : ℝ)).ne_empty h
      · refine Cardinal.not_countable_real ?_
        rw [← Set.union_compl_self ({0} : Set ℝ)]
        exact (Set.countable_singleton _).union h
    refine ⟨ℝ, countableComplement, key, ⟨{0}, hz⟩, ℝ, ⊥, id, fun u x hu => ?_, fun h => ?_⟩
    · obtain ⟨N, hN⟩ := key u x hu
      refine Tendsto.congr' (f₁ := fun _ => x)
        (eventually_atTop.mpr ⟨N, fun n hn => (hN n hn).symm⟩) ?_
      exact @tendsto_const_nhds ℝ ⊥ ℕ x atTop
    · exact hz (@Continuous.isOpen_preimage ℝ ℝ countableComplement ⊥ id h {0} trivial)

/-- `top.limits.continuity#neighbours`: continuity by closed sets, the squares of the numbers between
-1 and 1, and the identity of `ℝ` between the topology with every subset open and the usual one. -/
theorem neighbours :
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f ↔ ∀ C : Set Y, IsOpen Cᶜ → IsOpen (f ⁻¹' C)ᶜ) ∧
    ((fun x : ℝ => x ^ 2) '' {x | -1 < x ∧ x < 1} = {y | 0 ≤ y ∧ y < 1} ∧
      ¬ IsOpen {y : ℝ | 0 ≤ y ∧ y < 1}) ∧
    ContinuousFor Set.univ {U : Set ℝ | IsOpen U} id ∧
    ¬ ContinuousFor {U : Set ℝ | IsOpen U} Set.univ id := by
  refine ⟨fun X Y _ _ f => ⟨fun h C hC => hC.preimage h, fun h => ⟨fun V hV => ?_⟩⟩, ⟨?_, ?_⟩,
    fun _ _ => trivial, fun h => not_isOpen_singleton (0 : ℝ) (h {0} trivial)⟩
  · have := h Vᶜ (by rwa [compl_compl])
    rwa [Set.preimage_compl, compl_compl] at this
  · ext y
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨sq_nonneg x, by dsimp only; nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨√y, ⟨by linarith [Real.sqrt_nonneg y], (Real.sqrt_lt' one_pos).mpr (by simpa)⟩,
        Real.sq_sqrt h1⟩
  · intro ho
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho 0 ⟨le_rfl, one_pos⟩
    have hm : -(r / 2) ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    linarith [(hb hm).1]

/-- `top.limits.continuity#problems`: a continuous map from `ℝ` to a set of two points with every
subset open is constant; the points where `f < g` form an open set, the union of the sets where
`f < c < g`; and the three sets of strings (`true` is the sign 1). Here a set is closed if its
complement is open. -/
theorem problems :
    (∀ f : ℝ → Bool, ContinuousFor {U | IsOpen U} Set.univ f → ∀ x y, f x = f y) ∧
    (∀ (X : Type*) [TopologicalSpace X] (f g : X → ℝ), Continuous f → Continuous g →
      IsOpen {x | f x < g x} ∧ {x | f x < g x} = ⋃ c : ℝ, {x | f x < c ∧ c < g x}) ∧
    (({s | ∃ i, s i = true} ∈ stringOpens ∧ {s | ∃ i, s i = true}ᶜ ∉ stringOpens) ∧
      ({s | ∀ i, s i = false}ᶜ ∈ stringOpens ∧ {s | ∀ i, s i = false} ∉ stringOpens) ∧
      ({s | {i | s i = true}.Infinite} ∉ stringOpens ∧
        {s | {i | s i = true}.Infinite}ᶜ ∉ stringOpens)) := by
  have a : {s : ℕ → Bool | ∃ i, s i = true} ∈ stringOpens := by
    rintro s ⟨i, hi⟩
    exact ⟨i + 1, fun t ht => ⟨i, by rw [ht i (by omega), hi]⟩⟩
  have b : {s : ℕ → Bool | ∀ i, s i = false} ∉ stringOpens := by
    intro h
    obtain ⟨n, hn⟩ := h (fun _ => false) fun _ => rfl
    have := hn (fun i => decide (n ≤ i)) (fun i hi => by simpa using hi) n
    simp at this
  have e : {s : ℕ → Bool | ∃ i, s i = true}ᶜ = {s | ∀ i, s i = false} := by ext s; simp
  refine ⟨fun f hf x y => ?_, fun X _ f g hf hg => ⟨isOpen_lt hf hg, ?_⟩, ⟨a, e ▸ b⟩,
    ⟨by rw [← e, compl_compl]; exact a, b⟩, fun h => ?_, fun h => ?_⟩
  · have hc : Continuous f := ⟨fun V _ => hf V trivial⟩
    exact hc.isConst_of_preconnectedSpace x y
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨exists_between, fun ⟨c, h1, h2⟩ => h1.trans h2⟩
  · obtain ⟨n, hn⟩ := h (fun _ => true) (by simpa using Set.infinite_univ)
    refine hn (fun i => decide (i < n)) (fun i hi => by simpa using hi) ?_
    simpa using Set.finite_lt_nat n
  · obtain ⟨n, hn⟩ := h (fun _ => false) (by simp)
    refine hn (fun i => decide (n ≤ i)) (fun i hi => by simpa using hi) ?_
    simpa [Set.Ici] using Set.Ici_infinite n

end Arche.Drills.Claims.ContinuousMaps
