import Mathlib
import Arche.Lessons.CertFour.PermSmall.KleinFour

/-! The normal subgroups of `S₄` and of `A₄`: two proofs. -/

set_option autoImplicit false

namespace Arche.Lessons.CertFour.PermSmall.NormalS4

open Equiv Equiv.Perm Shared

/-- The two lists of normal subgroups, and that each is a chain without repetition. -/
def Claim : Prop :=
  (∀ N : Subgroup (Perm (Fin 4)), N.Normal ↔ N = ⊥ ∨ N = V ∨ N = A 4 ∨ N = ⊤) ∧
  (∀ N : Subgroup (A 4), N.Normal ↔ N = ⊥ ∨ N = VA ∨ N = ⊤) ∧
  (⊥ < V ∧ V < A 4 ∧ A 4 < ⊤) ∧ (⊥ < VA ∧ VA < ⊤)

theorem chainS : ⊥ < V ∧ V < A 4 ∧ A 4 < ⊤ := by
  refine ⟨bot_lt_iff_ne_bot.mpr fun h => ?_, lt_of_le_of_ne V_le fun h => ?_,
    lt_top_iff_ne_top.mpr fun h => ?_⟩
  · have := card_V
    rw [h, Subgroup.card_bot] at this
    omega
  · have := card_A4
    rw [← h, card_V] at this
    omega
  · have := card_A4
    rw [h, Subgroup.card_top, card_S4] at this
    omega

theorem chainA : ⊥ < VA ∧ VA < ⊤ := by
  refine ⟨bot_lt_iff_ne_bot.mpr fun h => ?_, lt_top_iff_ne_top.mpr fun h => ?_⟩
  · have := card_VA
    rw [h, Subgroup.card_bot] at this
    omega
  · have := card_VA
    rw [h, Subgroup.card_top, card_A4] at this
    omega

/-! ### Which types belong to `V` and to `A₄` -/

theorem types (g : Perm (Fin 4)) :
    g.cycleType ∈ ([0, {2, 2}, {3}, {2}, {4}] : List (Multiset ℕ)) := by
  revert g; decide +kernel

theorem mem_V_type (g : Perm (Fin 4)) : g ∈ V ↔ g.cycleType = 0 ∨ g.cycleType = {2, 2} := by
  rw [KleinFour.type_iff, cycleType_eq_zero]; exact mem_V

theorem mem_A_type (g : Perm (Fin 4)) :
    g ∈ A 4 ↔ g.cycleType = 0 ∨ g.cycleType = {2, 2} ∨ g.cycleType = {3} := by
  rw [mem_alternatingGroup]; revert g; decide +kernel

/-! ### Proof A: class sizes -/

/-- The table of `S₄`: sizes `1, 3, 8, 6, 6`. -/
theorem tableS4 : Table (cycleType : Perm (Fin 4) → Multiset ℕ)
    [(0, 1), ({2, 2}, 3), ({3}, 8), ({2}, 6), ({4}, 6)] :=
  table_of_blocks _ [0, {2, 2}, {3}, {2}, {4}] (fun m => [(m, countS 4 m)]) (by decide) types
    fun m hm => blockS 4 m (by revert m; decide)

/-- A subgroup that is a union of classes, here a set given by the type, is normal. -/
theorem normal_of_type {N : Subgroup (Perm (Fin 4))} {p : Multiset ℕ → Prop}
    (h : ∀ g, g ∈ N ↔ p g.cycleType) : N.Normal :=
  ⟨fun x hx g => by rw [h, cycleType_conj]; exact (h x).mp hx⟩

theorem normal_of_typeA {N : Subgroup (A 4)} {p : Multiset ℕ → Prop}
    (h : ∀ g, g ∈ N ↔ p (typeA g)) : N.Normal :=
  ⟨fun x hx g => by
    rw [h, show typeA (g * x * g⁻¹) = typeA x from cycleType_conj]; exact (h x).mp hx⟩

theorem sumsS (N : Subgroup (Perm (Fin 4))) (hN : N.Normal) :
    N = ⊥ ∨ N = V ∨ N = A 4 ∨ N = ⊤ := by
  classical
  obtain ⟨L, f, -, all, sum⟩ := normal_sum (τ := (cycleType : Perm (Fin 4) → Multiset ℕ))
    (T := [({2, 2}, 3), ({3}, 8), ({2}, 6), ({4}, 6)]) (by simpa using tableS4) (by simp)
  have sum := sum N
  have dvd := N.card_subgroup_dvd_card
  rw [card_S4] at dvd
  obtain ⟨C1, L1, h1, f1, rfl⟩ := List.forall₂_cons_right_iff.mp f
  obtain ⟨C2, L2, h2, f2, rfl⟩ := List.forall₂_cons_right_iff.mp f1
  obtain ⟨C3, L3, h3, f3, rfl⟩ := List.forall₂_cons_right_iff.mp f2
  obtain ⟨C4, L4, h4, f4, rfl⟩ := List.forall₂_cons_right_iff.mp f3
  obtain rfl := List.forall₂_nil_right_iff.mp f4
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1.2, h2.2, h3.2,
    h4.2] at sum
  -- an element is `e` or lies in one of the four classes; it is in `N` if its class is
  have cls (g : Perm (Fin 4)) : g = 1 ∨
      (g.cycleType = {2, 2} ∧ (g ∈ N ↔ C1.carrier ⊆ (N : Set _))) ∨
      (g.cycleType = {3} ∧ (g ∈ N ↔ C2.carrier ⊆ (N : Set _))) ∨
      (g.cycleType = {2} ∧ (g ∈ N ↔ C3.carrier ⊆ (N : Set _))) ∨
      (g.cycleType = {4} ∧ (g ∈ N ↔ C4.carrier ⊆ (N : Set _))) := by
    refine or_iff_not_imp_left.mpr fun ne => ?_
    have m := all g ne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨h1.1 g ConjClasses.mem_carrier_mk, class_subset.symm⟩
    · exact Or.inr (Or.inl ⟨h2.1 g ConjClasses.mem_carrier_mk, class_subset.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h3.1 g ConjClasses.mem_carrier_mk, class_subset.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h4.1 g ConjClasses.mem_carrier_mk, class_subset.symm⟩))
  clear all f f1 f2 f3 f4 h1 h2 h3 h4
  by_cases q1 : C1.carrier ⊆ (N : Set _) <;> by_cases q2 : C2.carrier ⊆ (N : Set _) <;>
    by_cases q3 : C3.carrier ⊆ (N : Set _) <;> by_cases q4 : C4.carrier ⊆ (N : Set _) <;>
    simp only [q1, q2, q3, q4, ite_true, ite_false, iff_true, iff_false] at sum cls <;>
    rw [sum] at dvd <;> try exact absurd dvd (by decide)
  · -- all four classes
    refine Or.inr (Or.inr (Or.inr ((Subgroup.eq_top_iff' N).mpr fun g => ?_)))
    rcases cls g with rfl | h | h | h | h
    exacts [N.one_mem, h.2, h.2, h.2, h.2]
  · -- `3 + 8`
    refine Or.inr (Or.inr (Or.inl (SetLike.ext fun g => ?_)))
    rw [mem_A_type]
    rcases cls g with rfl | h | h | h | h
    · simp [N.one_mem]
    all_goals simp [h.1, h.2]
  · -- `3`
    refine Or.inr (Or.inl (SetLike.ext fun g => ?_))
    rw [mem_V_type]
    rcases cls g with rfl | h | h | h | h
    · simp [N.one_mem]
    all_goals simp [h.1, h.2]
  · -- nothing
    refine Or.inl ((Subgroup.eq_bot_iff_forall N).mpr fun g hg => ?_)
    rcases cls g with rfl | h | h | h | h
    · rfl
    all_goals exact absurd hg h.2

theorem sumsA (N : Subgroup (A 4)) (hN : N.Normal) : N = ⊥ ∨ N = VA ∨ N = ⊤ := by
  classical
  obtain ⟨L, f, -, all, sum⟩ := normal_sum (τ := (typeA : A 4 → Multiset ℕ))
    (T := [({2, 2}, 3), ({3}, 4), ({3}, 4)]) (by simpa [typeA] using tableA4) (by simp [typeA])
  have sum := sum N
  have dvd := N.card_subgroup_dvd_card
  rw [card_A4] at dvd
  obtain ⟨C1, L1, h1, f1, rfl⟩ := List.forall₂_cons_right_iff.mp f
  obtain ⟨C2, L2, h2, f2, rfl⟩ := List.forall₂_cons_right_iff.mp f1
  obtain ⟨C3, L3, h3, f3, rfl⟩ := List.forall₂_cons_right_iff.mp f2
  obtain rfl := List.forall₂_nil_right_iff.mp f3
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1.2, h2.2, h3.2] at sum
  have cls (g : A 4) : g = 1 ∨
      (typeA g = {2, 2} ∧ (g ∈ N ↔ C1.carrier ⊆ (N : Set _))) ∨
      (typeA g = {3} ∧ (g ∈ N ↔ C2.carrier ⊆ (N : Set _))) ∨
      (typeA g = {3} ∧ (g ∈ N ↔ C3.carrier ⊆ (N : Set _))) := by
    refine or_iff_not_imp_left.mpr fun ne => ?_
    have m := all g ne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact Or.inl ⟨h1.1 g ConjClasses.mem_carrier_mk, class_subset.symm⟩
    · exact Or.inr (Or.inl ⟨h2.1 g ConjClasses.mem_carrier_mk, class_subset.symm⟩)
    · exact Or.inr (Or.inr ⟨h3.1 g ConjClasses.mem_carrier_mk, class_subset.symm⟩)
  clear all f f1 f2 f3 h1 h2 h3
  by_cases q1 : C1.carrier ⊆ (N : Set _) <;> by_cases q2 : C2.carrier ⊆ (N : Set _) <;>
    by_cases q3 : C3.carrier ⊆ (N : Set _) <;>
    simp only [q1, q2, q3, ite_true, ite_false, iff_true, iff_false] at sum cls <;>
    rw [sum] at dvd <;> try exact absurd dvd (by decide)
  · refine Or.inr (Or.inr ((Subgroup.eq_top_iff' N).mpr fun g => ?_))
    rcases cls g with rfl | h | h | h
    exacts [N.one_mem, h.2, h.2, h.2]
  · refine Or.inr (Or.inl (SetLike.ext fun g => ?_))
    rw [mem_VA, mem_V_type]
    rcases cls g with rfl | h | h | h
    · simp [N.one_mem]
    · exact ⟨fun _ => Or.inr h.1, fun _ => h.2⟩
    all_goals
      refine ⟨fun q => absurd q h.2, fun q => ?_⟩
      rw [show g.1.cycleType = {3} from h.1] at q
      exact absurd q (by decide)
  · refine Or.inl ((Subgroup.eq_bot_iff_forall N).mpr fun g hg => ?_)
    rcases cls g with rfl | h | h | h
    · rfl
    all_goals exact absurd hg h.2

/-- Certifies `grp.permutations.normal-subgroups-of-s4.proof-add-up-class-sizes`. -/
theorem byClassSizes : Claim := by
  refine ⟨fun N => ⟨sumsS N, ?_⟩, fun N => ⟨sumsA N, ?_⟩, chainS, chainA⟩
  · rintro (rfl | rfl | rfl | rfl)
    · exact normal_of_type (p := (· = 0)) fun g => by rw [Subgroup.mem_bot, cycleType_eq_zero]
    · exact normal_of_type (p := fun m => m = 0 ∨ m = {2, 2}) mem_V_type
    · exact normal_of_type (p := fun m => m = 0 ∨ m = {2, 2} ∨ m = {3}) mem_A_type
    · exact normal_of_type (p := fun _ => True) fun g => by simp
  · rintro (rfl | rfl | rfl)
    · exact normal_of_typeA (p := (· = 0)) fun g => by
        rw [Subgroup.mem_bot, typeA, cycleType_eq_zero, Subtype.ext_iff]; rfl
    · exact normal_of_typeA (p := fun m => m = 0 ∨ m = {2, 2}) fun g => mem_VA.trans (mem_V_type _)
    · exact normal_of_typeA (p := fun _ => True) fun g => by simp

/-! ### Proof B: what one element forces -/

/-- A normal subgroup of `S₄` contains, with one element, all elements of the same type. -/
theorem forced {N : Subgroup (Perm (Fin 4))} (hN : N.Normal) {x y : Perm (Fin 4)} (hx : x ∈ N)
    (h : y.cycleType = x.cycleType) : y ∈ N := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr h.symm)
  exact hN.conj_mem x hx g

/-- With one `3`-cycle a normal subgroup of `S₄` contains `A₄`. -/
theorem three_forces {N : Subgroup (Perm (Fin 4))} (hN : N.Normal) {x : Perm (Fin 4)}
    (hx : x ∈ N) (h : x.cycleType = {3}) : A 4 ≤ N := by
  change alternatingGroup (Fin 4) ≤ N
  rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
  exact fun y hy => forced hN hx (Eq.trans hy h.symm)

/-- With `N ⊆ V`, a normal subgroup contains all of `d₁, d₂, d₃` or none. -/
theorem forcesS (N : Subgroup (Perm (Fin 4))) (hN : N.Normal) :
    N = ⊥ ∨ N = V ∨ N = A 4 ∨ N = ⊤ := by
  by_cases h2 : ∃ x ∈ N, x.cycleType = {2}
  · -- a transposition: the transpositions generate `S₄`
    obtain ⟨x, hx, h⟩ := h2
    refine Or.inr (Or.inr (Or.inr (top_le_iff.mp ?_)))
    rw [← closure_isSwap, Subgroup.closure_le]
    exact fun y hy => forced hN hx ((isSwap_iff_cycleType.mp hy).trans h.symm)
  by_cases h4 : ∃ x ∈ N, x.cycleType = {4}
  · -- a `4`-cycle: `(1 2 3 4)(1 2 4 3) = (1 3 2)`
    obtain ⟨x, hx, h⟩ := h4
    refine Or.inr (Or.inr (Or.inr ?_))
    have a : (c[0, 1, 2, 3] : Perm (Fin 4)) ∈ N := forced hN hx (by rw [h]; decide +kernel)
    have b : (c[0, 1, 3, 2] : Perm (Fin 4)) ∈ N := forced hN hx (by rw [h]; decide +kernel)
    have prod : (c[0, 1, 2, 3] * c[0, 1, 3, 2] : Perm (Fin 4)) = c[0, 2, 1] := by decide
    have le : A 4 ≤ N := three_forces hN (prod ▸ N.mul_mem a b) (by decide +kernel)
    have d1 : 12 ∣ Nat.card N := card_A4 ▸ Subgroup.card_dvd_of_le le
    have d2 : Nat.card N ∣ 24 := card_S4 ▸ N.card_subgroup_dvd_card
    have ne : Nat.card N ≠ 12 := by
      intro q
      have e : A 4 = N := Subgroup.eq_of_le_of_card_ge le (by rw [q, card_A4])
      rw [← e, mem_alternatingGroup] at a
      exact absurd a (by decide)
    refine Subgroup.eq_top_of_card_eq N ?_
    rw [card_S4]
    obtain ⟨k, hk⟩ := d1
    have := Nat.le_of_dvd (by omega) d2
    have := Nat.card_pos (α := N)
    omega
  have even : N ≤ A 4 := by
    intro g hg
    rw [mem_A_type]
    have := types g
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h), absurd ⟨g, hg, h⟩ h2,
      absurd ⟨g, hg, h⟩ h4]
  by_cases h3 : ∃ x ∈ N, x.cycleType = {3}
  · obtain ⟨x, hx, h⟩ := h3
    exact Or.inr (Or.inr (Or.inl (le_antisymm even (three_forces hN hx h))))
  have sub : N ≤ V := by
    intro g hg
    rw [mem_V_type]
    rcases (mem_A_type g).mp (even hg) with h | h | h
    exacts [Or.inl h, Or.inr h, absurd ⟨g, hg, h⟩ h3]
  by_cases hd : ∃ x ∈ N, x ≠ 1
  · obtain ⟨x, hx, ne⟩ := hd
    have hx2 := ((mem_V_type x).mp (sub hx)).resolve_left (mt cycleType_eq_zero.mp ne)
    refine Or.inr (Or.inl (le_antisymm sub fun g hg => ?_))
    rcases (mem_V_type g).mp hg with h | h
    · rw [cycleType_eq_zero.mp h]; exact N.one_mem
    · exact forced hN hx (h.trans hx2.symm)
  · push Not at hd
    exact Or.inl ((Subgroup.eq_bot_iff_forall N).mpr hd)

/-- The `A₄`-class of a `3`-cycle `c` and the class of `c⁻¹` contain every `3`-cycle. -/
theorem three_classes : ∀ c x : A 4, typeA c = {3} → typeA x = {3} →
    ∃ g : A 4, g * c * g⁻¹ = x ∨ g * c⁻¹ * g⁻¹ = x := by decide +kernel

/-- `d₁, d₂, d₃` form one class of `A₄`. -/
theorem double_class : ∀ d x : A 4, typeA d = {2, 2} → typeA x = {2, 2} →
    ∃ g : A 4, g * d * g⁻¹ = x := by decide +kernel

theorem forcesA (N : Subgroup (A 4)) (hN : N.Normal) : N = ⊥ ∨ N = VA ∨ N = ⊤ := by
  have dbl {d : A 4} (hd : d ∈ N) (h : typeA d = {2, 2}) {x : A 4} (hx : typeA x = {2, 2}) :
      x ∈ N := by
    obtain ⟨g, rfl⟩ := double_class d x h hx
    exact hN.conj_mem d hd g
  by_cases h3 : ∃ c ∈ N, typeA c = {3}
  · obtain ⟨c, hc, h⟩ := h3
    refine Or.inr (Or.inr ?_)
    have all (x : A 4) (hx : typeA x = {3}) : x ∈ N := by
      obtain ⟨g, rfl | rfl⟩ := three_classes c x h hx
      · exact hN.conj_mem c hc g
      · exact hN.conj_mem _ (N.inv_mem hc) g
    -- the `3`-cycles generate `A₄`
    refine top_le_iff.mp ?_
    rw [← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
    exact fun x hx => all x hx
  have sub : N ≤ VA := by
    intro g hg
    rw [mem_VA, mem_V_type]
    rcases (mem_A_type g.1).mp g.2 with h | h | h
    exacts [Or.inl h, Or.inr h, absurd ⟨g, hg, h⟩ h3]
  by_cases hd : ∃ x ∈ N, x ≠ 1
  · obtain ⟨x, hx, ne⟩ := hd
    have hx2 := ((mem_V_type x.1).mp (sub hx)).resolve_left
      fun q => ne (Subtype.ext (cycleType_eq_zero.mp q))
    refine Or.inr (Or.inl (le_antisymm sub fun g hg => ?_))
    rcases (mem_V_type g.1).mp hg with h | h
    · rw [show g = 1 from Subtype.ext (cycleType_eq_zero.mp h)]; exact N.one_mem
    · exact dbl hx hx2 h
  · push Not at hd
    exact Or.inl ((Subgroup.eq_bot_iff_forall N).mpr hd)

/-- Certifies
`grp.permutations.normal-subgroups-of-s4.proof-what-a-normal-subgroup-is-forced-to-contain`. -/
theorem byForcedElements : Claim := by
  refine ⟨fun N => ⟨forcesS N, ?_⟩, fun N => ⟨forcesA N, ?_⟩, chainS, chainA⟩
  · rintro (rfl | rfl | rfl | rfl)
    · infer_instance
    · exact KleinFour.V_normal
    · exact alternatingGroup.normal
    · infer_instance
  · rintro (rfl | rfl | rfl)
    · infer_instance
    · exact Subgroup.normal_subgroupOf
    · infer_instance

end Arche.Lessons.CertFour.PermSmall.NormalS4
