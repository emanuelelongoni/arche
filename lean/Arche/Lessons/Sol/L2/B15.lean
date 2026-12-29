import Mathlib

/-!
Certificates for worked solutions on closure operators and equivalence relations.
-/

namespace Arche.Lessons.Sol.L2.B15

open Equiv
open scoped commutatorElement Pointwise

universe u v

/-! ### Closure operators, exercise 16 -/

/-- Closed sets `∅`, `P`, everything. -/
noncomputable def threeClosed {X : Type*} (P : Set X) : ClosureOperator (Set X) := by
  classical
  refine ClosureOperator.mk' (fun A => if A = ∅ then ∅ else if A ⊆ P then P else Set.univ)
    ?_ ?_ ?_
  · intro A B h
    show (if A = ∅ then (∅ : Set X) else if A ⊆ P then P else Set.univ) ≤
      (if B = ∅ then (∅ : Set X) else if B ⊆ P then P else Set.univ)
    by_cases hA : A = ∅
    · rw [ite_eq_left hA]; exact Set.empty_subset _
    have hB : B ≠ ∅ := fun hB => hA (Set.subset_empty_iff.1 (hB ▸ h))
    rw [ite_eq_right hA, ite_eq_right hB]
    by_cases hBP : B ⊆ P
    · rw [ite_eq_left hBP, ite_eq_left (Set.Subset.trans h hBP)]
    · rw [ite_eq_right hBP]; exact Set.subset_univ _
  · intro A
    show A ⊆ (if A = ∅ then (∅ : Set X) else if A ⊆ P then P else Set.univ)
    split_ifs with h1 h2
    · rw [h1]
    · exact h2
    · exact Set.subset_univ _
  · intro A
    set f : Set X → Set X := fun A => if A = ∅ then ∅ else if A ⊆ P then P else Set.univ with hf
    show f (f A) ≤ f A
    by_cases h1 : A = ∅
    · have : f A = ∅ := by simp [hf, h1]
      rw [this]; simp [hf]
    by_cases h2 : A ⊆ P
    · have e : f A = P := by simp only [hf, ite_eq_right h1, ite_eq_left h2]
      have hP : P ≠ ∅ := fun h => h1 (Set.subset_empty_iff.1 (h ▸ h2))
      have e' : f P = P := by simp only [hf, ite_eq_right hP, ite_eq_left (Set.Subset.refl P)]
      rw [e, e']
    · have e : f A = Set.univ := by simp only [hf, ite_eq_right h1, ite_eq_right h2]
      rw [e]; exact Set.subset_univ _

open Classical in
lemma threeClosed_apply {X : Type*} (P A : Set X) :
    threeClosed P A = if A = ∅ then ∅ else if A ⊆ P then P else Set.univ := rfl

lemma threeClosed_fixed {X : Type*} (P A : Set X) :
    threeClosed P A = A ↔ A = ∅ ∨ A = P ∨ A = Set.univ := by
  classical
  rw [threeClosed_apply]
  constructor
  · intro h
    split_ifs at h with h1 h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  · rintro (rfl | rfl | rfl)
    · simp
    · split_ifs with h1 h2
      · exact h1.symm
      · rfl
      · exact absurd (Set.Subset.refl _) h2
    · split_ifs with h1 h2
      · exact h1.symm
      · exact Set.Subset.antisymm (Set.subset_univ _) h2
      · rfl

/-- Union of the conjugates of the members of a set of permutations. -/
def conjUnion (A : Set (Perm (Fin 3))) : Set (Perm (Fin 3)) :=
  {x | ∃ g, ∃ a ∈ A, x = g * a * g⁻¹}

def genSet (A : Set (Perm (Fin 3))) : Set (Perm (Fin 3)) := Subgroup.closure A

lemma composite_not_closure :
    (∃ c₁ c₂ : ClosureOperator (Set (Perm (Fin 3))),
      ∀ d : ClosureOperator (Set (Perm (Fin 3))), ⇑d ≠ ⇑c₂ ∘ ⇑c₁) := by
  let c₁ : ClosureOperator (Set (Perm (Fin 3))) :=
    ClosureOperator.mk' genSet (fun A B h => Subgroup.closure_mono h)
      (fun A => Subgroup.subset_closure)
      (fun A => by
        show (Subgroup.closure (Subgroup.closure A : Set (Perm (Fin 3))) : Set (Perm (Fin 3)))
          ⊆ Subgroup.closure A
        rw [Subgroup.closure_eq])
  let c₂ : ClosureOperator (Set (Perm (Fin 3))) :=
    ClosureOperator.mk' conjUnion
      (fun A B h x ⟨g, a, ha, e⟩ => ⟨g, a, h ha, e⟩)
      (fun A x hx => ⟨1, x, hx, by group⟩)
      (fun A x ⟨h, y, ⟨g, a, ha, ey⟩, e⟩ => ⟨h * g, a, ha, by rw [e, ey]; group⟩)
  refine ⟨c₁, c₂, fun d hd => ?_⟩
  set t : Perm (Fin 3) := swap 0 1 with ht
  have key : d (d {t}) = d {t} := d.idempotent _
  rw [hd] at key
  change conjUnion (genSet (conjUnion (genSet {t}))) = conjUnion (genSet {t}) at key
  have hz : (Subgroup.closure ({t} : Set (Perm (Fin 3))) : Set (Perm (Fin 3))) = {1, t} := by
    apply Set.Subset.antisymm
    · let H : Subgroup (Perm (Fin 3)) :=
        { carrier := {1, t}
          one_mem' := Or.inl rfl
          mul_mem' := by
            have h2 : t * t = 1 := by rw [ht]; decide
            rintro a b (rfl | rfl) (rfl | rfl) <;> simp [h2]
          inv_mem' := by
            have h2 : t⁻¹ = t := by rw [ht]; decide
            rintro a (rfl | rfl) <;> simp [h2] }
      exact (Subgroup.closure_le H).2 (by rintro x rfl; exact Or.inr rfl)
    · rintro x (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.subset_closure rfl
  have hmem : ∀ s : Perm (Fin 3), (∃ g, s = g * t * g⁻¹) → s ∈ conjUnion (genSet {t}) := by
    rintro s ⟨g, hg⟩
    exact ⟨g, t, Subgroup.subset_closure rfl, hg⟩
  have h02 : swap (0 : Fin 3) 2 ∈ conjUnion (genSet {t}) :=
    hmem _ (by rw [ht]; decide)
  have h01 : t ∈ conjUnion (genSet {t}) := hmem _ ⟨1, by group⟩
  have h3 : t * swap (0 : Fin 3) 2 ∈
      conjUnion (genSet (conjUnion (genSet {t}))) :=
    ⟨1, _, mul_mem (Subgroup.subset_closure h01) (Subgroup.subset_closure h02), by group⟩
  rw [key] at h3
  obtain ⟨g, a, ha, e⟩ := h3
  change a ∈ (Subgroup.closure ({t} : Set (Perm (Fin 3))) : Set (Perm (Fin 3))) at ha
  rw [hz] at ha
  have : ∀ g : Perm (Fin 3), swap (0 : Fin 3) 1 * swap 0 2 ≠ g * 1 * g⁻¹ ∧
      swap (0 : Fin 3) 1 * swap 0 2 ≠ g * swap 0 1 * g⁻¹ := by decide
  rcases ha with rfl | rfl
  · exact (this g).1 e
  · exact (this g).2 e

/-- `x.grp.order.closure-operator.16.solution` -/
theorem closure_true_or_false :
    -- (a) false
    (∃ c₁ c₂ : ClosureOperator (Set (Perm (Fin 3))),
      ∀ d : ClosureOperator (Set (Perm (Fin 3))), ⇑d ≠ ⇑c₂ ∘ ⇑c₁) ∧
    -- (b) true, with the description of the closed sets
    (∀ (X : Type u) (c₁ c₂ : ClosureOperator (Set X)),
      ∃ d : ClosureOperator (Set X), (∀ A, d A = c₁ A ∩ c₂ A) ∧
        ∀ A, d A = A ↔ ∃ C₁ C₂, c₁ C₁ = C₁ ∧ c₂ C₂ = C₂ ∧ A = C₁ ∩ C₂) ∧
    -- (c) false, on four points
    (∃ c₁ c₂ : ClosureOperator (Set (Fin 4)),
      (∀ A, c₁ A = A ↔ A = ∅ ∨ A = {0, 1} ∨ A = Set.univ) ∧
      (∀ A, c₂ A = A ↔ A = ∅ ∨ A = {1, 2} ∨ A = Set.univ) ∧
      c₁ {1} ∪ c₂ {1} = {0, 1, 2} ∧
      c₁ {0, 1, 2} ∪ c₂ {0, 1, 2} = Set.univ ∧
      ∀ d : ClosureOperator (Set (Fin 4)), ⇑d ≠ fun A => c₁ A ∪ c₂ A) ∧
    -- (d) false, on one point
    (∃ d : Set (Fin 1) → Set (Fin 1), Monotone d ∧ (∀ A, d (d A) = d A) ∧
      ¬ Set.univ ⊆ d Set.univ ∧ ∀ c : ClosureOperator (Set (Fin 1)), ⇑c ≠ d) := by
  refine ⟨composite_not_closure, ?_, ?_, ?_⟩
  · intro X c₁ c₂
    let d : ClosureOperator (Set X) :=
      ClosureOperator.mk' (fun A => c₁ A ∩ c₂ A)
        (fun A B h => Set.inter_subset_inter (c₁.monotone h) (c₂.monotone h))
        (fun A => Set.subset_inter (c₁.le_closure A) (c₂.le_closure A))
        (fun A => by
          refine Set.inter_subset_inter ?_ ?_
          · exact le_trans (c₁.monotone Set.inter_subset_left) (le_of_eq (c₁.idempotent A))
          · exact le_trans (c₂.monotone Set.inter_subset_right) (le_of_eq (c₂.idempotent A)))
    refine ⟨d, fun A => rfl, fun A => ?_⟩
    change c₁ A ∩ c₂ A = A ↔ _
    constructor
    · intro h
      exact ⟨c₁ A, c₂ A, c₁.idempotent A, c₂.idempotent A, h.symm⟩
    · rintro ⟨C₁, C₂, h1, h2, rfl⟩
      apply Set.Subset.antisymm
      · refine Set.inter_subset_inter ?_ ?_
        · exact le_trans (c₁.monotone Set.inter_subset_left) (le_of_eq h1)
        · exact le_trans (c₂.monotone Set.inter_subset_right) (le_of_eq h2)
      · exact Set.subset_inter (c₁.le_closure _) (c₂.le_closure _)
  · have e1 : threeClosed ({0, 1} : Set (Fin 4)) {1} = {0, 1} := by
      classical
      rw [threeClosed_apply, ite_eq_right (Set.singleton_nonempty _).ne_empty, ite_eq_left (by simp)]
    have e2 : threeClosed ({1, 2} : Set (Fin 4)) {1} = {1, 2} := by
      classical
      rw [threeClosed_apply, ite_eq_right (Set.singleton_nonempty _).ne_empty, ite_eq_left (by simp)]
    have hne : ({0, 1, 2} : Set (Fin 4)) ≠ ∅ := Set.insert_nonempty _ _ |>.ne_empty
    have e3 : threeClosed ({0, 1} : Set (Fin 4)) {0, 1, 2} = Set.univ := by
      classical
      rw [threeClosed_apply, ite_eq_right hne, ite_eq_right]
      intro h
      have : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := h (by simp)
      simp at this
    have e4 : threeClosed ({1, 2} : Set (Fin 4)) {0, 1, 2} = Set.univ := by
      classical
      rw [threeClosed_apply, ite_eq_right hne, ite_eq_right]
      intro h
      have : (0 : Fin 4) ∈ ({1, 2} : Set (Fin 4)) := h (by simp)
      simp at this
    have u1 : ({0, 1} : Set (Fin 4)) ∪ {1, 2} = {0, 1, 2} := by
      ext x; fin_cases x <;> simp
    refine ⟨threeClosed {0, 1}, threeClosed {1, 2}, threeClosed_fixed _, threeClosed_fixed _,
      by rw [e1, e2, u1], by rw [e3, e4, Set.union_self], fun d hd => ?_⟩
    have key := d.idempotent {1}
    simp only [hd, e1, e2, u1, e3, e4, Set.union_self] at key
    have : (3 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4)) := key ▸ Set.mem_univ _
    simp at this
  · refine ⟨fun _ => ∅, fun _ _ _ => le_refl _, fun _ => rfl, fun h => h (Set.mem_univ 0), ?_⟩
    intro c hc
    have := c.le_closure Set.univ (Set.mem_univ (0 : Fin 1))
    rw [hc] at this
    exact this

/-! ### Exercise 17 -/

lemma interior_of_supClosed {L : Type*} [CompleteLattice L] (P : L → Prop)
    (hP : ∀ s : Set L, (∀ x ∈ s, P x) → P (sSup s)) :
    let i : L → L := fun H => sSup {K | P K ∧ K ≤ H}
    Monotone i ∧ (∀ H, i H ≤ H) ∧ (∀ H, i (i H) = i H) ∧ (∀ H, P (i H)) ∧
      (∀ H K, P K → K ≤ H → K ≤ i H) ∧ (∀ H, i H = H ↔ P H) := by
  intro i
  have h1 : Monotone i := fun a b h => sSup_le_sSup fun K hK => ⟨hK.1, hK.2.trans h⟩
  have h2 : ∀ H, i H ≤ H := fun H => sSup_le fun K hK => hK.2
  have h4 : ∀ H, P (i H) := fun H => hP _ fun K hK => hK.1
  have h5 : ∀ H K, P K → K ≤ H → K ≤ i H := fun H K hK h => le_sSup ⟨hK, h⟩
  refine ⟨h1, h2, fun H => le_antisymm (h2 _) (h5 _ _ (h4 H) le_rfl), h4, h5, fun H => ?_⟩
  exact ⟨fun h => h ▸ h4 H, fun h => le_antisymm (h2 H) (h5 H H h le_rfl)⟩

lemma join_normal {G : Type u} [Group G] {ι : Sort v} (K : ι → Subgroup G)
    (h : ∀ i, (K i).Normal) : (⨆ i, K i).Normal := by
  refine ⟨fun n hn g => ?_⟩
  have : (⨆ i, K i) ≤ (⨆ i, K i).comap (MulAut.conj g).toMonoidHom := by
    refine iSup_le fun i x hx => ?_
    exact le_iSup K i ((h i).conj_mem x hx g)
  exact this hn

lemma join_char {G : Type u} [Group G] {ι : Sort v} (K : ι → Subgroup G)
    (h : ∀ i, (K i).Characteristic) : (⨆ i, K i).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  intro φ
  rw [Subgroup.map_iSup]
  exact iSup_congr fun i => Subgroup.characteristic_iff_map_eq.1 (h i) φ

lemma join_perfect {G : Type u} [Group G] {ι : Sort v} (K : ι → Subgroup G)
    (h : ∀ i, ⁅K i, K i⁆ = K i) : ⁅⨆ i, K i, ⨆ i, K i⁆ = ⨆ i, K i := by
  refine le_antisymm (Subgroup.commutator_le.2 fun a ha b hb => ?_) (iSup_le fun i => ?_)
  · exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  · calc K i = ⁅K i, K i⁆ := (h i).symm
      _ ≤ _ := Subgroup.commutator_mono (le_iSup K i) (le_iSup K i)

lemma sSup_of_join {G : Type u} [Group G] (P : Subgroup G → Prop)
    (h : ∀ (ι : Type u) (K : ι → Subgroup G), (∀ i, P (K i)) → P (⨆ i, K i))
    (s : Set (Subgroup G)) (hs : ∀ x ∈ s, P x) : P (sSup s) := by
  rw [sSup_eq_iSup']
  exact h s (fun x => x.1) fun x => hs _ x.2

def V4 : Subgroup (Perm (Fin 4)) where
  carrier := {g | g * g = 1 ∧ Perm.sign g = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have : ∀ a b : Perm (Fin 4), a * a = 1 → Perm.sign a = 1 → b * b = 1 → Perm.sign b = 1 →
        (a * b) * (a * b) = 1 := by decide +kernel
    exact ⟨this a b ha.1 ha.2 hb.1 hb.2, by rw [map_mul, ha.2, hb.2, mul_one]⟩
  inv_mem' {a} ha := by
    refine ⟨?_, by rw [map_inv, ha.2, inv_one]⟩
    rw [← mul_inv_rev, ha.1, inv_one]

set_option synthInstance.maxSize 4000 in
lemma S4_derived :
    ⁅(⊤ : Subgroup (Perm (Fin 4))), ⊤⁆ = alternatingGroup (Fin 4) ∧
    ⁅alternatingGroup (Fin 4), alternatingGroup (Fin 4)⁆ = V4 ∧
    ⁅V4, V4⁆ = ⊥ := by
  have m : ∀ g : Perm (Fin 4), g ∈ alternatingGroup (Fin 4) ↔ Perm.sign g = 1 :=
    fun g => Perm.mem_alternatingGroup
  have mv : ∀ g : Perm (Fin 4), g ∈ V4 ↔ g * g = 1 ∧ Perm.sign g = 1 := fun g => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · refine Subgroup.commutator_le.2 fun a _ b _ => (m _).2 ?_
      rw [commutatorElement_def]
      simp [mul_comm, mul_left_comm]
    · intro g hg
      have : ∀ g : Perm (Fin 4), Perm.sign g = 1 → ∃ a b : Perm (Fin 4), a * b * a⁻¹ * b⁻¹ = g := by
        decide +kernel
      obtain ⟨a, b, e⟩ := this g ((m g).1 hg)
      rw [← e]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  · apply le_antisymm
    · refine Subgroup.commutator_le.2 fun a ha b hb => (mv _).2 ?_
      have : ∀ a b : Perm (Fin 4), Perm.sign a = 1 → Perm.sign b = 1 →
          (a * b * a⁻¹ * b⁻¹) * (a * b * a⁻¹ * b⁻¹) = 1 ∧ Perm.sign (a * b * a⁻¹ * b⁻¹) = 1 := by
        decide +kernel
      exact this a b ((m a).1 ha) ((m b).1 hb)
    · intro g hg
      have : ∀ g : Perm (Fin 4), g * g = 1 → Perm.sign g = 1 → ∃ a b : Perm (Fin 4),
          Perm.sign a = 1 ∧ Perm.sign b = 1 ∧ a * b * a⁻¹ * b⁻¹ = g := by decide +kernel
      obtain ⟨a, b, ha, hb, e⟩ := this g ((mv g).1 hg).1 ((mv g).1 hg).2
      rw [← e]
      exact Subgroup.commutator_mem_commutator ((m a).2 ha) ((m b).2 hb)
  · rw [eq_bot_iff]
    refine Subgroup.commutator_le.2 fun a ha b hb => Subgroup.mem_bot.2 ?_
    have : ∀ a b : Perm (Fin 4), a * a = 1 → Perm.sign a = 1 → b * b = 1 → Perm.sign b = 1 →
        a * b * a⁻¹ * b⁻¹ = 1 := by decide +kernel
    exact this a b ha.1 ha.2 hb.1 hb.2

/-- `x.grp.order.closure-operator.17.solution` -/
theorem largest_subgroups :
    -- (a) joins
    (∀ (G : Type u) [Group G] (ι : Sort v) (K : ι → Subgroup G),
      ((∀ i, (K i).Normal) → (⨆ i, K i).Normal) ∧
      ((∀ i, (K i).Characteristic) → (⨆ i, K i).Characteristic) ∧
      ((∀ i, ⁅K i, K i⁆ = K i) → ⁅⨆ i, K i, ⨆ i, K i⁆ = ⨆ i, K i)) ∧
    -- (b) a join-closed family of subgroups gives an interior operator
    (∀ (G : Type u) [Group G] (P : Subgroup G → Prop),
      (P = Subgroup.Normal ∨ P = Subgroup.Characteristic ∨ P = fun K => ⁅K, K⁆ = K) →
      let i : Subgroup G → Subgroup G := fun H => sSup {K | P K ∧ K ≤ H}
      Monotone i ∧ (∀ H, i H ≤ H) ∧ (∀ H, i (i H) = i H) ∧ (∀ H, P (i H)) ∧
        (∀ H K, P K → K ≤ H → K ≤ i H) ∧ (∀ H, i H = H ↔ P H)) ∧
    (∀ (L : Type u) [CompleteLattice L] (O : Set L), (∀ s ⊆ O, sSup s ∈ O) →
      let i : L → L := fun H => sSup {K | K ∈ O ∧ K ≤ H}
      Monotone i ∧ (∀ H, i H ≤ H) ∧ (∀ H, i (i H) = i H) ∧ (∀ H, i H = H ↔ H ∈ O)) ∧
    (∀ (G : Type u) [Group G] (H : Subgroup G),
      sSup {K : Subgroup G | K.Normal ∧ K ≤ H} = H.normalCore) ∧
    -- (c) the derived series of S4, and the largest perfect subgroups
    (⁅(⊤ : Subgroup (Perm (Fin 4))), ⊤⁆ = alternatingGroup (Fin 4) ∧
      ⁅alternatingGroup (Fin 4), alternatingGroup (Fin 4)⁆ = V4 ∧ ⁅V4, V4⁆ = ⊥) ∧
    (∀ P : Subgroup (Perm (Fin 4)), ⁅P, P⁆ = P → P = ⊥) ∧
    ⁅(⊤ : Subgroup ↥(alternatingGroup (Fin 5))), (⊤ : Subgroup ↥(alternatingGroup (Fin 5)))⁆ = ⊤ := by
  refine ⟨?_, ?_, ?_, ?_, S4_derived, ?_, ?_⟩
  · intro G _ ι K
    exact ⟨join_normal K, join_char K, join_perfect K⟩
  · intro G _ P hP
    have hj : ∀ (ι : Type u) (K : ι → Subgroup G), (∀ i, P (K i)) → P (⨆ i, K i) := by
      intro ι K h
      rcases hP with rfl | rfl | rfl
      · exact join_normal K h
      · exact join_char K h
      · exact join_perfect K h
    exact interior_of_supClosed P (sSup_of_join P hj)
  · intro L _ O hO
    obtain ⟨h1, h2, h3, _, _, h6⟩ := interior_of_supClosed (fun x => x ∈ O) (fun s hs => hO s hs)
    exact ⟨h1, h2, h3, h6⟩
  · intro G _ H
    apply le_antisymm
    · refine sSup_le fun K hK => ?_
      have := hK.1
      exact Subgroup.normal_le_normalCore.2 hK.2
    · exact le_sSup ⟨H.normalCore_normal, H.normalCore_le⟩
  · intro P hP
    obtain ⟨h1, h2, h3⟩ := S4_derived
    have a : P ≤ alternatingGroup (Fin 4) := by
      rw [← h1, ← hP]; exact Subgroup.commutator_mono le_top le_top
    have b : P ≤ V4 := by
      rw [← h2, ← hP]; exact Subgroup.commutator_mono a a
    rw [eq_bot_iff, ← h3, ← hP]
    exact Subgroup.commutator_mono b b
  · have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])
    have hn : (⁅(⊤ : Subgroup ↥(alternatingGroup (Fin 5))),
        (⊤ : Subgroup ↥(alternatingGroup (Fin 5)))⁆).Normal := inferInstance
    refine hn.eq_bot_or_eq_top.resolve_left fun h => ?_
    have hc : ∃ a b : alternatingGroup (Fin 5), a * b ≠ b * a := by decide +kernel
    obtain ⟨a, b, hab⟩ := hc
    apply hab
    have : ⁅a, b⁆ ∈ (⊥ : Subgroup (alternatingGroup (Fin 5))) :=
      h ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    exact commutatorElement_eq_one_iff_mul_comm.1 (Subgroup.mem_bot.1 this)

/-! ### Exercise 18 -/

instance signAct : MulAction (Perm (Fin 3)) ℤˣ := MulAction.compHom ℤˣ Perm.sign

lemma fix_empty (G : Type*) [Group G] (Y : Type*) [MulAction G Y] :
    fixingSubgroup G (∅ : Set Y) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [mem_fixingSubgroup_iff]
  intro y hy
  exact absurd hy (Set.notMem_empty y)

lemma natural_closed (H : Subgroup (Perm (Fin 3))) :
    (∃ B : Set (Fin 3), H = fixingSubgroup (Perm (Fin 3)) B) ↔
      H = ⊤ ∨ (∃ a : Fin 3, H = MulAction.stabilizer (Perm (Fin 3)) a) ∨ H = ⊥ := by
  have two : ∀ (a b : Fin 3), a ≠ b → ∀ g : Perm (Fin 3), g a = a → g b = b → g = 1 := by
    decide
  have single : ∀ a : Fin 3,
      fixingSubgroup (Perm (Fin 3)) {a} = MulAction.stabilizer (Perm (Fin 3)) a := by
    intro a
    ext g
    simp [mem_fixingSubgroup_iff]
  have pair : ∀ (B : Set (Fin 3)) (a b : Fin 3), a ∈ B → b ∈ B → a ≠ b →
      fixingSubgroup (Perm (Fin 3)) B = ⊥ := by
    intro B a b ha hb hab
    rw [eq_bot_iff]
    intro g hg
    rw [mem_fixingSubgroup_iff] at hg
    exact Subgroup.mem_bot.2 (two a b hab g (hg a ha) (hg b hb))
  constructor
  · rintro ⟨B, rfl⟩
    rcases B.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact Or.inl (fix_empty _ _)
    by_cases h : ∃ b ∈ B, a ≠ b
    · obtain ⟨b, hb, hab⟩ := h
      exact Or.inr (Or.inr (pair B a b ha hb hab))
    · have : B = {a} := by
        ext x
        constructor
        · intro hx
          by_contra hne
          exact h ⟨x, hx, fun e => hne e.symm⟩
        · rintro rfl; exact ha
      rw [this]
      exact Or.inr (Or.inl ⟨a, single a⟩)
  · rintro (rfl | ⟨a, rfl⟩ | rfl)
    · exact ⟨∅, (fix_empty _ _).symm⟩
    · exact ⟨{a}, (single a).symm⟩
    · exact ⟨{0, 1}, (pair _ 0 1 (by simp) (by simp) (by decide)).symm⟩

set_option synthInstance.maxSize 4000 in
lemma five_points (S : Finset (Perm (Fin 3))) :
    (1 : Perm (Fin 3)) ∈ S → (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → ∀ g : Perm (Fin 3),
      (∀ y : Fin 3 ⊕ ℤˣ, (∀ h ∈ S, h • y = y) → g • y = y) → g ∈ S := by
  revert S
  decide +kernel

/-- `x.grp.order.closure-operator.18.solution` -/
theorem closed_stabilisers :
    -- the natural action of S3
    ((∀ H : Subgroup (Perm (Fin 3)), (∃ B : Set (Fin 3), H = fixingSubgroup (Perm (Fin 3)) B) ↔
        H = ⊤ ∨ (∃ a : Fin 3, H = MulAction.stabilizer (Perm (Fin 3)) a) ∨ H = ⊥) ∧
      (∀ a : Fin 3, Nat.card (MulAction.stabilizer (Perm (Fin 3)) a) = 2) ∧
      Function.Injective (fun a : Fin 3 => MulAction.stabilizer (Perm (Fin 3)) a) ∧
      (¬ ∃ B : Set (Fin 3), alternatingGroup (Fin 3) = fixingSubgroup (Perm (Fin 3)) B) ∧
      (∀ y : Fin 3, ¬ ∀ g ∈ alternatingGroup (Fin 3), g y = y)) ∧
    -- the action on {1,2,3,+,-}: every subgroup is closed
    ((∀ (g : Perm (Fin 3)) (i : Fin 3), g • (Sum.inl i : Fin 3 ⊕ ℤˣ) = Sum.inl (g i)) ∧
      (∀ (g : Perm (Fin 3)) (u : ℤˣ),
        g • (Sum.inr u : Fin 3 ⊕ ℤˣ) = Sum.inr (Perm.sign g * u)) ∧
      MulAction.stabilizer (Perm (Fin 3)) (Sum.inr 1 : Fin 3 ⊕ ℤˣ) = alternatingGroup (Fin 3) ∧
      ∀ H : Subgroup (Perm (Fin 3)), ∃ B : Set (Fin 3 ⊕ ℤˣ),
        H = fixingSubgroup (Perm (Fin 3)) B) ∧
    -- left multiplication: only the whole group and the trivial subgroup
    (∀ (G : Type u) [Group G],
      (∀ y : G, MulAction.stabilizer G y = ⊥) ∧
      (∀ B : Set G, B.Nonempty → fixingSubgroup G B = ⊥) ∧
      fixingSubgroup G (∅ : Set G) = ⊤ ∧
      ∀ H : Subgroup G, (∃ B : Set G, H = fixingSubgroup G B) ↔ H = ⊤ ∨ H = ⊥) ∧
    -- in general
    (∀ (G : Type u) [Group G] (Y : Type v) [MulAction G Y],
      (∀ B : Set Y, fixingSubgroup G B = ⨅ y ∈ B, MulAction.stabilizer G y) ∧
      (∀ H : Subgroup G, (∃ B : Set Y, H = fixingSubgroup G B) ↔
        H = fixingSubgroup G {y : Y | ∀ h ∈ H, h • y = y}) ∧
      fixingSubgroup G (Set.univ : Set Y) = (MulAction.toPermHom G Y).ker ∧
      (∀ B : Set Y, fixingSubgroup G (Set.univ : Set Y) ≤ fixingSubgroup G B) ∧
      ((∃ B : Set Y, (⊥ : Subgroup G) = fixingSubgroup G B) ↔ FaithfulSMul G Y) ∧
      ((∀ (g : G) (y : Y), g • y = y) → ∀ B : Set Y, fixingSubgroup G B = ⊤) ∧
      fixingSubgroup G (∅ : Set Y) = ⊤ ∧
      (∀ (ι : Sort u) (B : ι → Set Y), ∃ C : Set Y,
        (⨅ i, fixingSubgroup G (B i)) = fixingSubgroup G C) ∧
      (∀ (g : G) (B : Set Y), fixingSubgroup G ((fun y => g • y) '' B) =
        (fixingSubgroup G B).map (MulAut.conj g).toMonoidHom)) ∧
    (∀ (G : Type u) [Group G],
      (∀ H : Subgroup G, MulAction.stabilizer G ((1 : G) : G ⧸ H) = H) ∧
      ∀ H : Subgroup G, ∃ B : Set (Σ K : Subgroup G, G ⧸ K), H = fixingSubgroup G B) := by
  have hstab : ∀ (G : Type u) [Group G] (y : G), MulAction.stabilizer G y = ⊥ := by
    intro G _ y
    rw [eq_bot_iff]
    intro g hg
    rw [MulAction.mem_stabilizer_iff, smul_eq_mul, mul_eq_right] at hg
    exact Subgroup.mem_bot.2 hg
  refine ⟨⟨natural_closed, ?_, ?_, ?_, ?_⟩, ⟨fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a
    rw [Nat.card_eq_fintype_card]
    revert a
    decide
  · intro a b h
    have : ∀ a b : Fin 3, (∀ g : Perm (Fin 3), g a = a ↔ g b = b) → a = b := by decide
    exact this a b fun g => by
      have := SetLike.ext_iff.1 h g
      simpa using this
  · rintro ⟨B, hB⟩
    have hc : (swap (0 : Fin 3) 1 * swap 1 2) ∈ alternatingGroup (Fin 3) := by
      rw [Perm.mem_alternatingGroup]; decide
    have ht : (swap (0 : Fin 3) 1) ∉ alternatingGroup (Fin 3) := by
      rw [Perm.mem_alternatingGroup]; decide
    apply ht
    rw [hB, mem_fixingSubgroup_iff]
    intro y hy
    have := (mem_fixingSubgroup_iff _).1 (hB ▸ hc) y hy
    have nf : ∀ y : Fin 3, (swap (0 : Fin 3) 1 * swap 1 2 : Perm (Fin 3)) y ≠ y := by decide
    exact absurd this (nf y)
  · intro y h
    have hc : (swap (0 : Fin 3) 1 * swap 1 2) ∈ alternatingGroup (Fin 3) := by
      rw [Perm.mem_alternatingGroup]; decide
    have nf : ∀ y : Fin 3, (swap (0 : Fin 3) 1 * swap 1 2 : Perm (Fin 3)) y ≠ y := by decide
    exact nf y (h _ hc)
  · ext g
    rw [MulAction.mem_stabilizer_iff, Perm.mem_alternatingGroup]
    change (Sum.inr (Perm.sign g * 1) : Fin 3 ⊕ ℤˣ) = Sum.inr 1 ↔ _
    rw [mul_one, Sum.inr.injEq]
  · intro H
    classical
    refine ⟨{y | ∀ h ∈ H, h • y = y}, le_antisymm ?_ ?_⟩
    · intro g hg
      rw [mem_fixingSubgroup_iff]
      exact fun y hy => hy g hg
    · intro g hg
      rw [mem_fixingSubgroup_iff] at hg
      have := five_points (Finset.univ.filter (· ∈ H)) (by simp [one_mem])
        (fun a ha b hb => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
          exact mul_mem ha hb) g
        (fun y hy => hg y fun h hh => hy h (by simpa using hh))
      simpa using this
  · intro G _
    have hne : ∀ B : Set G, B.Nonempty → fixingSubgroup G B = ⊥ := by
      rintro B ⟨y, hy⟩
      rw [eq_bot_iff, ← hstab G y]
      intro g hg
      exact (mem_fixingSubgroup_iff _).1 hg y hy
    refine ⟨hstab G, hne, fix_empty _ _, fun H => ⟨?_, ?_⟩⟩
    · rintro ⟨B, rfl⟩
      rcases B.eq_empty_or_nonempty with rfl | h
      · exact Or.inl (fix_empty _ _)
      · exact Or.inr (hne B h)
    · rintro (rfl | rfl)
      · exact ⟨∅, (fix_empty _ _).symm⟩
      · exact ⟨{1}, (hne _ (Set.singleton_nonempty 1)).symm⟩
  · intro G _ Y _
    have hinf : ∀ B : Set Y, fixingSubgroup G B = ⨅ y ∈ B, MulAction.stabilizer G y := by
      intro B
      ext g
      simp [mem_fixingSubgroup_iff, Subgroup.mem_iInf]
    have anti : ∀ {B C : Set Y}, B ⊆ C → fixingSubgroup G C ≤ fixingSubgroup G B := by
      intro B C h g hg
      rw [mem_fixingSubgroup_iff] at hg ⊢
      exact fun y hy => hg y (h hy)
    have hker : fixingSubgroup G (Set.univ : Set Y) = (MulAction.toPermHom G Y).ker := by
      ext g
      rw [mem_fixingSubgroup_iff, MonoidHom.mem_ker, Equiv.ext_iff]
      simp
    refine ⟨hinf, ?_, hker, fun B => anti (Set.subset_univ B), ?_, ?_, fix_empty _ _, ?_, ?_⟩
    · intro H
      constructor
      · rintro ⟨B, rfl⟩
        apply le_antisymm
        · intro g hg
          rw [mem_fixingSubgroup_iff]
          exact fun y hy => hy g hg
        · refine anti fun y hy h hh => ?_
          exact (mem_fixingSubgroup_iff _).1 hh y hy
      · intro h
        exact ⟨_, h⟩
    · constructor
      · rintro ⟨B, hB⟩
        refine ⟨fun {a b} h => ?_⟩
        have : a⁻¹ * b ∈ fixingSubgroup G B := by
          rw [mem_fixingSubgroup_iff]
          intro y _
          rw [mul_smul, ← h y, inv_smul_smul]
        rw [← hB, Subgroup.mem_bot] at this
        exact inv_mul_eq_one.1 this
      · intro h
        refine ⟨Set.univ, le_antisymm bot_le fun g hg => Subgroup.mem_bot.2 ?_⟩
        rw [mem_fixingSubgroup_iff] at hg
        exact h.eq_of_smul_eq_smul fun y => by rw [hg y (Set.mem_univ y), one_smul]
    · intro h B
      rw [eq_top_iff]
      intro g _
      rw [mem_fixingSubgroup_iff]
      exact fun y _ => h g y
    · intro ι B
      refine ⟨⋃ i, B i, ?_⟩
      ext g
      simp only [Subgroup.mem_iInf, mem_fixingSubgroup_iff, Set.mem_iUnion]
      exact ⟨fun h y ⟨i, hy⟩ => h i y hy, fun h i y hy => h y ⟨i, hy⟩⟩
    · intro g B
      ext x
      rw [Subgroup.mem_map_equiv, mem_fixingSubgroup_iff, mem_fixingSubgroup_iff,
        Set.forall_mem_image]
      refine forall_congr' fun y => imp_congr_right fun _ => ?_
      rw [MulAut.conj_symm_apply, mul_smul, mul_smul, inv_smul_eq_iff]
  · intro G _
    have hq : ∀ H : Subgroup G, MulAction.stabilizer G ((1 : G) : G ⧸ H) = H :=
      fun H => MulAction.stabilizer_quotient H
    refine ⟨hq, fun H => ⟨{⟨H, ((1 : G) : G ⧸ H)⟩}, ?_⟩⟩
    have : ∀ g : G, g ∈ fixingSubgroup G
        ({⟨H, ((1 : G) : G ⧸ H)⟩} : Set (Σ K : Subgroup G, G ⧸ K)) ↔
        g • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
      intro g
      rw [mem_fixingSubgroup_iff]
      constructor
      · intro h
        have := h _ rfl
        rw [Sigma.smul_mk] at this
        exact eq_of_heq (Sigma.mk.inj this).2
      · rintro h y rfl
        rw [Sigma.smul_mk, h]
    ext g
    rw [this, ← MulAction.mem_stabilizer_iff, hq]

/-! ### Exercise 19 -/

/-- `x.grp.order.closure-operator.19.solution` -/
theorem generated_families :
    (∀ U : Set (Fin 3),
      (TopologicalSpace.generateFrom ({{0, 1}, {1, 2}} : Set (Set (Fin 3)))).IsOpen U ↔
        U = ∅ ∨ U = {1} ∨ U = {0, 1} ∨ U = {1, 2} ∨ U = Set.univ) ∧
    (∀ U : Set (Fin 3),
      @MeasurableSet (Fin 3) (MeasurableSpace.generateFrom ({{0, 1}, {1, 2}} : Set (Set (Fin 3)))) U) := by
  have i1 : ({0, 1} : Set (Fin 3)) ∩ {1, 2} = {1} := by
    ext x; fin_cases x <;> simp
  constructor
  · intro U
    constructor
    · intro h
      have key : U.Nonempty → (1 : Fin 3) ∈ U := by
        change TopologicalSpace.GenerateOpen _ U at h
        induction h with
        | basic s hs =>
          rcases hs with rfl | rfl <;> simp
        | univ => simp
        | inter s t _ _ hs ht =>
          rintro ⟨x, hx⟩
          exact ⟨hs ⟨x, hx.1⟩, ht ⟨x, hx.2⟩⟩
        | sUnion S _ ih =>
          rintro ⟨x, s, hs, hx⟩
          exact ⟨s, hs, ih s hs ⟨x, hx⟩⟩
      rcases U.eq_empty_or_nonempty with h0 | hne
      · exact Or.inl h0
      have h1 := key hne
      right
      by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h2 : (2 : Fin 3) ∈ U
      · right; right; right
        ext x; fin_cases x <;> simp [h0, h1, h2]
      · right; left
        ext x; fin_cases x <;> simp [h0, h1, h2]
      · right; right; left
        ext x; fin_cases x <;> simp [h0, h1, h2]
      · left
        ext x; fin_cases x <;> simp [h0, h1, h2]
    · intro h
      change TopologicalSpace.GenerateOpen _ U
      have a : TopologicalSpace.GenerateOpen ({{0, 1}, {1, 2}} : Set (Set (Fin 3))) {0, 1} :=
        .basic _ (by simp)
      have b : TopologicalSpace.GenerateOpen ({{0, 1}, {1, 2}} : Set (Set (Fin 3))) {1, 2} :=
        .basic _ (by simp)
      rcases h with rfl | rfl | rfl | rfl | rfl
      · have : TopologicalSpace.GenerateOpen ({{0, 1}, {1, 2}} : Set (Set (Fin 3))) (⋃₀ ∅) :=
          .sUnion ∅ (by simp)
        simpa using this
      · have := TopologicalSpace.GenerateOpen.inter _ _ a b
        rwa [i1] at this
      · exact a
      · exact b
      · exact .univ
  · intro U
    let m := MeasurableSpace.generateFrom ({{0, 1}, {1, 2}} : Set (Set (Fin 3)))
    have a : @MeasurableSet _ m {0, 1} := MeasurableSpace.measurableSet_generateFrom (by simp)
    have b : @MeasurableSet _ m {1, 2} := MeasurableSpace.measurableSet_generateFrom (by simp)
    have c2 : @MeasurableSet _ m {2} := by
      have : ({0, 1} : Set (Fin 3))ᶜ = {2} := by ext x; fin_cases x <;> simp
      exact this ▸ a.compl
    have c0 : @MeasurableSet _ m {0} := by
      have : ({1, 2} : Set (Fin 3))ᶜ = {0} := by ext x; fin_cases x <;> simp
      exact this ▸ b.compl
    have c1 : @MeasurableSet _ m {1} := by
      have : (({0} : Set (Fin 3)) ∪ {2})ᶜ = {1} := by ext x; fin_cases x <;> simp
      exact this ▸ (c0.union c2).compl
    have s : ∀ x : Fin 3, @MeasurableSet _ m {x} := by
      intro x; fin_cases x
      exacts [c0, c1, c2]
    have : U = ⋃ x ∈ U, {x} := by simp
    rw [this]
    exact MeasurableSet.biUnion (Set.toFinite U).countable fun x _ => s x

/-! ### Exercise 20 -/

def ruleStep (B : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  B ∪ {x | ∃ a ∈ B, ∃ b ∈ B, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) • a + t • b}

lemma mem_rule {B : Set (ℝ × ℝ)} {a b x : ℝ × ℝ} (ha : a ∈ B) (hb : b ∈ B)
    (h : x ∈ segment ℝ a b) : x ∈ ruleStep B := by
  rw [segment_eq_image] at h
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := h
  exact Or.inr ⟨a, ha, b, hb, t, h0, h1, rfl⟩

lemma rule_subset {B C : Set (ℝ × ℝ)} (hC : Convex ℝ C) (h : B ⊆ C) : ruleStep B ⊆ C := by
  rintro x (hx | ⟨a, ha, b, hb, t, h0, h1, rfl⟩)
  · exact h hx
  · exact hC (h ha) (h hb) (by linarith) h0 (by ring)

/-- `x.grp.order.closure-operator.20.solution` -/
theorem triangle_stages :
    let p : ℝ × ℝ := (0, 0)
    let q : ℝ × ℝ := (3, 0)
    let r : ℝ × ℝ := (0, 3)
    let A1 := ruleStep {p, q, r}
    let A2 := ruleStep A1
    A1 = segment ℝ p q ∪ segment ℝ q r ∪ segment ℝ r p ∧
    ((1, 1) : ℝ × ℝ) ∉ A1 ∧ ((1, 1) : ℝ × ℝ) ∈ A2 ∧
    ((1, 1) : ℝ × ℝ) = (1 / 3 : ℝ) • (p + q + r) ∧
    A2 = convexHull ℝ {p, q, r} := by
  intro p q r A1 A2
  have hp : p ∈ ({p, q, r} : Set (ℝ × ℝ)) := by simp
  have hq : q ∈ ({p, q, r} : Set (ℝ × ℝ)) := by simp
  have hr : r ∈ ({p, q, r} : Set (ℝ × ℝ)) := by simp
  have e1 : A1 = segment ℝ p q ∪ segment ℝ q r ∪ segment ℝ r p := by
    apply Set.Subset.antisymm
    · have v : ∀ x ∈ ({p, q, r} : Set (ℝ × ℝ)),
          x ∈ segment ℝ p q ∪ segment ℝ q r ∪ segment ℝ r p := by
        rintro x (rfl | rfl | rfl)
        · exact Or.inl (Or.inl (left_mem_segment _ _ _))
        · exact Or.inl (Or.inl (right_mem_segment _ _ _))
        · exact Or.inl (Or.inr (right_mem_segment _ _ _))
      rintro x (hx | ⟨a, ha, b, hb, t, h0, h1, rfl⟩)
      · exact v x hx
      have hx : (1 - t) • a + t • b ∈ segment ℝ a b :=
        ⟨1 - t, t, by linarith, h0, by ring, rfl⟩
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · rw [segment_same] at hx; rw [Set.mem_singleton_iff.1 hx]; exact v _ hp
      · exact Or.inl (Or.inl hx)
      · rw [segment_symm] at hx; exact Or.inr hx
      · rw [segment_symm] at hx; exact Or.inl (Or.inl hx)
      · rw [segment_same] at hx; rw [Set.mem_singleton_iff.1 hx]; exact v _ hq
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
      · rw [segment_symm] at hx; exact Or.inl (Or.inr hx)
      · rw [segment_same] at hx; rw [Set.mem_singleton_iff.1 hx]; exact v _ hr
    · rintro x ((h | h) | h)
      · exact mem_rule hp hq h
      · exact mem_rule hq hr h
      · exact mem_rule hr hp h
  have n1 : ((1, 1) : ℝ × ℝ) ∉ A1 := by
    rw [e1]
    rintro ((h | h) | h) <;> obtain ⟨a, b, _, _, hab, e⟩ := h <;>
      simp [p, q, r, Prod.ext_iff] at e
    linarith [e.1, e.2]
  have e2 : A2 = convexHull ℝ {p, q, r} := by
    apply Set.Subset.antisymm
    · exact rule_subset (convex_convexHull _ _)
        (rule_subset (convex_convexHull _ _) (subset_convexHull _ _))
    · intro x hx
      rw [convexHull_insert ⟨q, by simp⟩, convexHull_pair] at hx
      obtain ⟨a, ha, y, hy, h⟩ := mem_convexJoin.1 hx
      rw [Set.mem_singleton_iff] at ha
      subst ha
      exact mem_rule (Or.inl hp) (mem_rule hq hr hy) h
  refine ⟨e1, n1, ?_, ?_, e2⟩
  · have m : ((3 / 2, 0) : ℝ × ℝ) ∈ A1 := by
      refine mem_rule hp hq ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext <;> norm_num [p, q]
    refine mem_rule m (Or.inl hr) ⟨2 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> norm_num [r]
  · ext <;> norm_num [p, q, r]

/-! ### Equivalence relations, exercise 1 -/

/-- `x.grp.order.equivalence-and-partition.01.solution` -/
theorem ten_relations :
    -- (a)
    Equivalence (fun x y : ℤ => Even (x - y)) ∧
    -- (b)
    ((∀ x : ℤ, |x - x| ≤ 1) ∧ (∀ x y : ℤ, |x - y| ≤ 1 → |y - x| ≤ 1) ∧
      |(0 : ℤ) - 1| ≤ 1 ∧ |(1 : ℤ) - 2| ≤ 1 ∧ ¬ |(0 : ℤ) - 2| ≤ 1) ∧
    -- (c)
    ((∀ x : ℤ, x ≤ x) ∧ (∀ x y z : ℤ, x ≤ y → y ≤ z → x ≤ z) ∧ (0 : ℤ) ≤ 1 ∧ ¬ (1 : ℤ) ≤ 0) ∧
    -- (d)
    ((∀ x y : ℤ, x * y > 0 → y * x > 0) ∧ (∀ x y z : ℤ, x * y > 0 → y * z > 0 → x * z > 0) ∧
      ¬ (0 : ℤ) * 0 > 0) ∧
    -- (e)
    (∀ (G : Type u) [Group G], (∀ x : G, x * x = x * x) ∧ (∀ x y : G, x * y = y * x → y * x = x * y) ∧
      ((∀ x y z : G, x * y = y * x → y * z = z * y → x * z = z * x) ↔ ∀ x y : G, x * y = y * x)) ∧
    (∀ a b : Perm (Fin 3), a = swap 0 1 → b = swap 0 2 →
      a * 1 = 1 * a ∧ 1 * b = b * 1 ∧ a * b ≠ b * a) ∧
    -- (f)
    (∀ (G : Type u) [Group G], Equivalence (fun x y : G => orderOf x = orderOf y)) ∧
    -- (g)
    (∀ (G : Type u) [Group G] [Nontrivial G],
      (∀ x : G, ∃ n : ℤ, x = x ^ n) ∧
      (∀ x y z : G, (∃ n : ℤ, y = x ^ n) → (∃ n : ℤ, z = y ^ n) → ∃ n : ℤ, z = x ^ n) ∧
      ∀ x : G, x ≠ 1 → (∃ n : ℤ, (1 : G) = x ^ n) ∧ ¬ ∃ n : ℤ, x = (1 : G) ^ n) ∧
    -- (h)
    (∀ (G : Type u) [Group G],
      Equivalence (fun H K : Subgroup G => ∃ g : G, K = H.map (MulAut.conj g).toMonoidHom)) ∧
    -- (i)
    (∀ (G : Type u) [Group G], Equivalence (fun H K : Subgroup G => Nonempty (H ≃* K))) ∧
    -- (j)
    (∀ (G : Type u) [Group G] [Nontrivial G], (∀ H : Subgroup G, H ≤ H) ∧
      (∀ H K L : Subgroup G, H ≤ K → K ≤ L → H ≤ L) ∧
      (⊥ : Subgroup G) ≤ ⊤ ∧ ¬ (⊤ : Subgroup G) ≤ ⊥) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x => by simp, fun {x y} h => ?_, fun {x y z} h1 h2 => ?_⟩
    · rw [← neg_sub]; exact h.neg
    · have := h1.add h2
      rwa [sub_add_sub_cancel] at this
  · exact ⟨fun x => by simp, fun x y h => by rwa [abs_sub_comm], by decide, by decide, by decide⟩
  · exact ⟨fun x => le_refl x, fun _ _ _ => le_trans, by decide, by decide⟩
  · refine ⟨fun x y h => by rwa [mul_comm], fun x y z h1 h2 => ?_, by decide⟩
    have hy : y * y > 0 := by
      have : y ≠ 0 := by rintro rfl; simp at h1
      exact mul_self_pos.2 this
    have h : (x * z) * (y * y) > 0 := by
      have := mul_pos h1 h2
      linarith [show (x * y) * (y * z) = (x * z) * (y * y) by ring]
    exact pos_of_mul_pos_left h hy.le
  · intro G _
    refine ⟨fun _ => rfl, fun _ _ h => h.symm, fun h x y => ?_, fun h x _ z _ _ => h x z⟩
    exact h x 1 y (by simp) (by simp)
  · rintro a b rfl rfl
    exact ⟨by simp, by simp, by decide⟩
  · intro G _
    exact ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  · intro G _ _
    refine ⟨fun x => ⟨1, (zpow_one x).symm⟩, ?_, fun x hx => ⟨⟨0, (zpow_zero x).symm⟩, ?_⟩⟩
    · rintro x y z ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a * b, (zpow_mul x a b).symm⟩
    · rintro ⟨n, hn⟩
      rw [one_zpow] at hn
      exact hx hn
  · intro G _
    have comp : ∀ (H : Subgroup G) (g k : G),
        (H.map (MulAut.conj g).toMonoidHom).map (MulAut.conj k).toMonoidHom =
          H.map (MulAut.conj (k * g)).toMonoidHom := by
      intro H g k
      rw [Subgroup.map_map, map_mul]
      rfl
    have one : ∀ H : Subgroup G, H.map (MulAut.conj (1 : G)).toMonoidHom = H := by
      intro H
      rw [map_one]
      exact Subgroup.map_id H
    refine ⟨fun H => ⟨1, (one H).symm⟩, ?_, ?_⟩
    · rintro H K ⟨g, rfl⟩
      exact ⟨g⁻¹, by rw [comp, inv_mul_cancel, one]⟩
    · rintro H K L ⟨g, rfl⟩ ⟨k, rfl⟩
      exact ⟨k * g, comp H g k⟩
  · intro G _
    exact ⟨fun H => ⟨MulEquiv.refl H⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩
  · intro G _ _
    refine ⟨fun H => le_refl H, fun _ _ _ => le_trans, bot_le, fun h => ?_⟩
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    exact hx (Subgroup.mem_bot.1 (h (Subgroup.mem_top x)))

/-! ### Exercise 2 -/

open DihedralGroup in
/-- The permutation of the corners given by an element of the dihedral group of order 8. -/
def d4Perm : DihedralGroup 4 →* Perm (Fin 4) where
  toFun
    | r i => finRotate 4 ^ i.val
    | sr i => swap 1 3 * finRotate 4 ^ i.val
  map_one' := by decide
  map_mul' := by decide +kernel

section
open DihedralGroup QuaternionGroup

lemma d4_order (x : DihedralGroup 4) :
    orderOf x = if x = r 0 then 1 else if x = r 1 ∨ x = r 3 then 4 else 2 := by
  have h : ∀ (x : DihedralGroup 4) (n : ℕ), n = (if x = r 0 then 1 else if x = r 1 ∨ x = r 3 then 4 else 2) →
      0 < n ∧ x ^ n = 1 ∧ ∀ m < n, 0 < m → x ^ m ≠ 1 := by
    intro x n hn
    subst hn
    revert x
    decide
  obtain ⟨h0, h1, h2⟩ := h x _ rfl
  exact (orderOf_eq_iff h0).2 ⟨h1, h2⟩

lemma q8_order (x : QuaternionGroup 2) :
    orderOf x = if x = a 0 then 1 else if x = a 2 then 2 else 4 := by
  have h : ∀ (x : QuaternionGroup 2) (n : ℕ), n = (if x = a 0 then 1 else if x = a 2 then 2 else 4) →
      0 < n ∧ x ^ n = 1 ∧ ∀ m < n, 0 < m → x ^ m ≠ 1 := by
    intro x n hn
    subst hn
    revert x
    decide
  obtain ⟨h0, h1, h2⟩ := h x _ rfl
  exact (orderOf_eq_iff h0).2 ⟨h1, h2⟩

/-- `x.grp.order.equivalence-and-partition.02.solution` -/
theorem classes_d4_q8 :
    -- the model of D4
    (Function.Injective d4Perm ∧ d4Perm (r 1) = finRotate 4 ∧ d4Perm (sr 0) = swap 1 3) ∧
    -- the names in Q8
    ((a 1 : QuaternionGroup 2) ^ 2 = a 2 ∧ (xa 0 : QuaternionGroup 2) ^ 2 = a 2 ∧
      (xa 3 : QuaternionGroup 2) ^ 2 = a 2 ∧ (a 1 * xa 0 * xa 3 : QuaternionGroup 2) = a 2 ∧
      (a 1 * xa 0 : QuaternionGroup 2) = xa 3) ∧
    -- (a) conjugacy classes
    (∀ x y : DihedralGroup 4, IsConj x y ↔
      (x = r 0 ∧ y = r 0) ∨ (x = r 2 ∧ y = r 2) ∨
      ((x = r 1 ∨ x = r 3) ∧ (y = r 1 ∨ y = r 3)) ∨
      ((x = sr 0 ∨ x = sr 2) ∧ (y = sr 0 ∨ y = sr 2)) ∨
      ((x = sr 1 ∨ x = sr 3) ∧ (y = sr 1 ∨ y = sr 3))) ∧
    (∀ x y : QuaternionGroup 2, IsConj x y ↔
      (x = a 0 ∧ y = a 0) ∨ (x = a 2 ∧ y = a 2) ∨
      ((x = a 1 ∨ x = a 3) ∧ (y = a 1 ∨ y = a 3)) ∨
      ((x = xa 0 ∨ x = xa 2) ∧ (y = xa 0 ∨ y = xa 2)) ∨
      ((x = xa 3 ∨ x = xa 1) ∧ (y = xa 3 ∨ y = xa 1))) ∧
    -- (b) classes of equal order
    (∀ x y : DihedralGroup 4, orderOf x = orderOf y ↔
      (x = r 0 ∧ y = r 0) ∨ ((x = r 1 ∨ x = r 3) ∧ (y = r 1 ∨ y = r 3)) ∨
      ((x = r 2 ∨ x = sr 0 ∨ x = sr 1 ∨ x = sr 2 ∨ x = sr 3) ∧
        (y = r 2 ∨ y = sr 0 ∨ y = sr 1 ∨ y = sr 2 ∨ y = sr 3))) ∧
    (∀ x y : QuaternionGroup 2, orderOf x = orderOf y ↔
      (x = a 0 ∧ y = a 0) ∨ (x = a 2 ∧ y = a 2) ∨
      ((x = a 1 ∨ x = a 3 ∨ x = xa 0 ∨ x = xa 2 ∨ x = xa 3 ∨ x = xa 1) ∧
        (y = a 1 ∨ y = a 3 ∨ y = xa 0 ∨ y = xa 2 ∨ y = xa 3 ∨ y = xa 1))) ∧
    -- (c) refinement in every group, strict in these two
    (∀ (G : Type u) [Group G], Equivalence (fun x y : G => IsConj x y) ∧
      Equivalence (fun x y : G => orderOf x = orderOf y) ∧
      ∀ x y : G, IsConj x y → orderOf x = orderOf y) ∧
    (∃ x y : DihedralGroup 4, orderOf x = orderOf y ∧ ¬ IsConj x y) ∧
    (∃ x y : QuaternionGroup 2, orderOf x = orderOf y ∧ ¬ IsConj x y) := by
  have cd : ∀ x y : DihedralGroup 4, IsConj x y ↔
      (x = r 0 ∧ y = r 0) ∨ (x = r 2 ∧ y = r 2) ∨
      ((x = r 1 ∨ x = r 3) ∧ (y = r 1 ∨ y = r 3)) ∨
      ((x = sr 0 ∨ x = sr 2) ∧ (y = sr 0 ∨ y = sr 2)) ∨
      ((x = sr 1 ∨ x = sr 3) ∧ (y = sr 1 ∨ y = sr 3)) := by
    intro x y
    rw [isConj_iff]
    revert x y
    decide +kernel
  have cq : ∀ x y : QuaternionGroup 2, IsConj x y ↔
      (x = a 0 ∧ y = a 0) ∨ (x = a 2 ∧ y = a 2) ∨
      ((x = a 1 ∨ x = a 3) ∧ (y = a 1 ∨ y = a 3)) ∨
      ((x = xa 0 ∨ x = xa 2) ∧ (y = xa 0 ∨ y = xa 2)) ∨
      ((x = xa 3 ∨ x = xa 1) ∧ (y = xa 3 ∨ y = xa 1)) := by
    intro x y
    rw [isConj_iff]
    revert x y
    decide +kernel
  have od : ∀ x y : DihedralGroup 4, orderOf x = orderOf y ↔
      (x = r 0 ∧ y = r 0) ∨ ((x = r 1 ∨ x = r 3) ∧ (y = r 1 ∨ y = r 3)) ∨
      ((x = r 2 ∨ x = sr 0 ∨ x = sr 1 ∨ x = sr 2 ∨ x = sr 3) ∧
        (y = r 2 ∨ y = sr 0 ∨ y = sr 1 ∨ y = sr 2 ∨ y = sr 3)) := by
    intro x y
    rw [d4_order, d4_order]
    revert x y
    decide +kernel
  have oq : ∀ x y : QuaternionGroup 2, orderOf x = orderOf y ↔
      (x = a 0 ∧ y = a 0) ∨ (x = a 2 ∧ y = a 2) ∨
      ((x = a 1 ∨ x = a 3 ∨ x = xa 0 ∨ x = xa 2 ∨ x = xa 3 ∨ x = xa 1) ∧
        (y = a 1 ∨ y = a 3 ∨ y = xa 0 ∨ y = xa 2 ∨ y = xa 3 ∨ y = xa 1)) := by
    intro x y
    rw [q8_order, q8_order]
    revert x y
    decide +kernel
  refine ⟨⟨by unfold Function.Injective; decide +kernel, by decide, by decide⟩,
    by decide, cd, cq, od, oq, ?_, ?_, ?_⟩
  · intro G _
    refine ⟨⟨IsConj.refl, IsConj.symm, IsConj.trans⟩, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩, ?_⟩
    intro x y h
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    rw [← hc]
    exact ((MulAut.conj c).orderOf_eq x).symm
  · refine ⟨r 2, sr 0, (od _ _).2 (by decide), fun h => ?_⟩
    exact absurd ((cd _ _).1 h) (by decide)
  · refine ⟨a 1, xa 0, (oq _ _).2 (by decide), fun h => ?_⟩
    exact absurd ((cq _ _).1 h) (by decide)

end

/-! ### Exercise 3 -/

/-- The partition of `C₃` into `{e}` and `{a, a²}`. -/
def blocks (x y : Multiplicative (ZMod 3)) : Prop := x = 1 ↔ y = 1

/-- `x.grp.order.equivalence-and-partition.03.solution` -/
theorem flawed_step :
    -- the witness: the claim and step (2) fail in C3
    (∀ a : Multiplicative (ZMod 3), a = Multiplicative.ofAdd 1 →
      Equivalence blocks ∧
      (∀ z, blocks 1 z ↔ z ∈ (⊥ : Subgroup (Multiplicative (ZMod 3)))) ∧
      orderOf a = 3 ∧ blocks a (a ^ 2) ∧ ¬ blocks (a⁻¹ * a) (a⁻¹ * a ^ 2) ∧
      ¬ ∃ g : Multiplicative (ZMod 3), ∀ y, blocks a y →
        y ∈ g • ((⊥ : Subgroup (Multiplicative (ZMod 3))) : Set (Multiplicative (ZMod 3)))) ∧
    -- steps (3) and (4) are correct in every group
    (∀ (G : Type u) [Group G] (s : G → G → Prop) (H : Subgroup G), (∀ z, s 1 z ↔ z ∈ H) →
      ∀ x y : G, s 1 (x⁻¹ * y) → y ∈ x • (H : Set G)) ∧
    -- with left compatibility the classes are the left cosets
    (∀ (G : Type u) [Group G] (s : G → G → Prop) (H : Subgroup G), Equivalence s →
      (∀ z, s 1 z ↔ z ∈ H) → (∀ g x y : G, s x y → s (g * x) (g * y)) →
      ∀ x : G, {y | s x y} = x • (H : Set G)) := by
  have step : ∀ (G : Type u) [Group G] (s : G → G → Prop) (H : Subgroup G), (∀ z, s 1 z ↔ z ∈ H) →
      ∀ x y : G, s 1 (x⁻¹ * y) → y ∈ x • (H : Set G) := by
    intro G _ s H hH x y h
    rw [mem_leftCoset_iff]
    exact (hH _).1 h
  refine ⟨?_, step, ?_⟩
  · rintro a rfl
    set a : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1 with ha
    have h1 : a ≠ 1 := by decide
    have h2 : a ^ 2 ≠ 1 := by decide
    have h12 : a ≠ a ^ 2 := by decide
    have hab : blocks a (a ^ 2) := ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    refine ⟨⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩, ?_, ?_, hab, ?_, ?_⟩
    · intro z
      rw [Subgroup.mem_bot]
      exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun _ => rfl⟩⟩
    · exact orderOf_eq_prime (by decide) h1
    · intro h
      have e : a⁻¹ * a ^ 2 = a := by rw [pow_two, inv_mul_cancel_left]
      rw [inv_mul_cancel, e] at h
      exact h1 (h.1 rfl)
    · rintro ⟨g, hg⟩
      have m : ∀ y : Multiplicative (ZMod 3),
          y ∈ g • ((⊥ : Subgroup (Multiplicative (ZMod 3))) : Set (Multiplicative (ZMod 3))) →
          g⁻¹ * y = 1 := by
        intro y hy
        rw [mem_leftCoset_iff] at hy
        exact Subgroup.mem_bot.1 hy
      have u := m a (hg a Iff.rfl)
      have v := m (a ^ 2) (hg _ hab)
      exact h12 (mul_left_cancel (u.trans v.symm))
  · intro G _ s H hs hH hc x
    ext y
    constructor
    · intro h
      have := hc x⁻¹ x y h
      rw [inv_mul_cancel] at this
      exact step G s H hH x y this
    · intro h
      rw [mem_leftCoset_iff] at h
      have := hc x 1 (x⁻¹ * y) ((hH _).2 h)
      rwa [mul_one, mul_inv_cancel_left] at this

end Arche.Lessons.Sol.L2.B15
