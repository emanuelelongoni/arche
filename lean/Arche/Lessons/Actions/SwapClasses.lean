import Arche.Lessons.Cosets.ClassSize

/-! M051. Printed seats 1, 2, 3 have indices 0, 1, 2. -/
namespace Arche.SwapClasses

open Subgroup Arche.Lessons.Cosets.ClassSize

abbrev S := Equiv.Perm (Fin 3)
abbrev t : S := Equiv.swap 0 1
abbrev u : S := Equiv.swap 0 2
abbrev v : S := Equiv.swap 1 2
abbrev r : S := t * v

theorem directions : r 0 = 1 ∧ r 1 = 2 ∧ r 2 = 0 ∧
    r⁻¹ 0 = 2 ∧ r⁻¹ 1 = 0 ∧ r⁻¹ 2 = 1 := by decide

theorem six : Nat.card S = 6 := by rw [Nat.card_perm, Nat.card_fin]; decide

theorem key (g : S) : g = 1 ∨ g = t ∨ g = u ∨ g = v ∨ g = r ∨ g = r⁻¹ := by
  let labels : Finset S := {1, t, u, v, r, r⁻¹}
  have all := labels.eq_univ_of_card (by rw [← Nat.card_eq_fintype_card, six]; decide)
  have hits : g ∈ labels := by rw [all]; exact Finset.mem_univ _
  simpa only [labels, Finset.mem_insert, Finset.mem_singleton] using hits

theorem rename (g : S) :
    (g * t * g⁻¹) (g 0) = g 1 ∧ (g * t * g⁻¹) (g 1) = g 0 ∧
    (g * t * g⁻¹) (g 2) = g 2 := by
  simp [Equiv.Perm.mul_apply, t, Equiv.swap_apply_def]

theorem seat (g : S) :
    (g 2 = 2 ↔ g = 1 ∨ g = t) ∧ (g 2 = 1 ↔ g = v ∨ g = r⁻¹) ∧
    (g 2 = 0 ↔ g = u ∨ g = r) := by
  rcases key g with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem piles (g : S) :
    (g * t * g⁻¹ = t ↔ g = 1 ∨ g = t) ∧
    (g * t * g⁻¹ = u ↔ g = v ∨ g = r⁻¹) ∧
    (g * t * g⁻¹ = v ↔ g = u ∨ g = r) := by
  rw [← (seat g).1, ← (seat g).2.1, ← (seat g).2.2]
  have renameSwap : g * t * g⁻¹ = Equiv.swap (g 0) (g 1) := by
    ext i : 1
    obtain ⟨j, rfl⟩ := g.surjective i
    fin_cases j
    · exact (rename g).1.trans (Equiv.swap_apply_left _ _).symm
    · exact (rename g).2.1.trans (Equiv.swap_apply_right _ _).symm
    · exact (rename g).2.2.trans (Equiv.swap_apply_of_ne_of_ne
        (g.injective.ne (by decide : (2 : Fin 3) ≠ 0)) (g.injective.ne (by decide : (2 : Fin 3) ≠ 1))).symm
  rw [renameSwap]
  rcases key g with rfl | rfl | rfl | rfl | rfl | rfl <;> decide


variable {G : Type*} [Group G]

abbrev cl (a : G) := Set.range fun g : G => g * a * g⁻¹
abbrev C (a : G) := centralizer ({a} : Set G)

theorem fixes (g a : G) : g * a * g⁻¹ = a ↔ g ∈ C a := by
  rw [mem_centralizer_singleton_iff, commute_iff_eq, mul_inv_eq_iff_eq_mul]

theorem central : (C t : Set S) = {1, t} := by
  ext g
  exact (fixes g t).symm.trans (piles g).1

theorem two : Nat.card (C t) = 2 := by
  change (C t : Set S).ncard = 2
  rw [central]
  exact Set.ncard_pair (by decide)

theorem byAction : (C t : Set S) = {1, t} ∧ (C t).index = 3 ∧ Nat.card (cl t) = 3 := by
  obtain ⟨index, _, size, _⟩ := finiteClassSizeByOrbitStabiliser t
  rw [six, two] at size
  exact ⟨central, index.symm.trans size, size⟩

theorem partners : v * t = r⁻¹ ∧ u * t = r := by decide

theorem blocks :
    (fun c : S => v * c) '' (C t : Set S) = {v, r⁻¹} ∧
    (fun c : S => u * c) '' (C t : Set S) = {u, r} ∧
    (fun c : S => (1 : S) * c) '' (C t : Set S) = {1, t} := by
  rw [central]
  simp only [Set.image_insert_eq, Set.image_singleton, partners.1, partners.2,
    one_mul, mul_one, and_self]

theorem byCosets : (C t : Set S) = {1, t} ∧ (C t).index = 3 ∧ Nat.card (cl t) = 3 := by
  obtain ⟨index, _, size, _⟩ := finiteClassSizeByLagrange t
  rw [six, two] at size
  exact ⟨central, index.symm.trans size, size⟩

theorem sameRule (a : G) :
    (classSizeByOrbitStabiliser a).equivalence =
    (classSizeByCosetBijection a).equivalence := by
  apply Equiv.ext
  intro q
  induction q using Quotient.inductionOn with
  | _ g =>
    exact Subtype.ext (((classSizeByOrbitStabiliser a).representative g).trans
      ((classSizeByCosetBijection a).representative g).symm)



/-- Under any restriction, the point may still be outside the subgroup. -/
theorem filter (K : Subgroup G) (a : G) :
    {g : G | g ∈ K ∧ g * a * g⁻¹ = a} = (K : Set G) ∩ ↑(C a) := by
  ext g
  exact and_congr_right fun _ => fixes g a

abbrev H : Subgroup S := MulAction.stabilizer S (0 : Fin 3)

theorem allowed : (H : Set S) = {1, v} := by
  ext g
  change g 0 = 0 ↔ g = 1 ∨ g = v
  rcases key g with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem restricted : (H : Set S) = {1, v} ∧ t ∉ H ∧
    {g : S | g ∈ H ∧ g * t * g⁻¹ = t} = {1} ∧
    {x : S | ∃ g ∈ H, g * t * g⁻¹ = x} = {t, u} ∧
    v ∈ cl t ∧ v ∉ {x : S | ∃ g ∈ H, g * t * g⁻¹ = x} := by
  have outside : t ∉ H := by change t 0 ≠ 0; decide
  have fixed : {g : S | g ∈ H ∧ g * t * g⁻¹ = t} = {1} := by
    rw [filter, allowed, central]
    ext g
    change ((g = 1 ∨ g = v) ∧ (g = 1 ∨ g = t)) ↔ g = 1
    rcases key g with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have orbit : {x : S | ∃ g ∈ H, g * t * g⁻¹ = x} = {t, u} := by
    ext x
    change (∃ g ∈ (H : Set S), g * t * g⁻¹ = x) ↔ x ∈ ({t, u} : Set S)
    rw [allowed]
    simp [show v * t * Equiv.swap 1 2 = u from (piles v).2.1.mpr (Or.inl rfl), eq_comm]
  refine ⟨allowed, outside, fixed, orbit, ⟨u, (piles u).2.2.mpr (Or.inl rfl)⟩, ?_⟩
  rw [orbit]
  change ¬ (v = t ∨ v = u)
  decide



theorem swaps : cl t = {t, u, v} := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    change g * t * g⁻¹ = t ∨ g * t * g⁻¹ = u ∨ g * t * g⁻¹ = v
    rw [(piles g).1, (piles g).2.1, (piles g).2.2]
    rcases key g with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | hx)
    · exact ⟨1, (piles 1).1.mpr (Or.inl rfl)⟩
    · exact ⟨v, (piles v).2.1.mpr (Or.inl rfl)⟩
    · exact ⟨u, ((piles u).2.2.mpr (Or.inl rfl)).trans (Eq.symm hx)⟩

theorem alone : cl (1 : S) = {1} := by
  ext x
  simp [cl]

theorem roundTrips (g : S) :
    (g * r * g⁻¹ = r ↔ g = 1 ∨ g = r ∨ g = r⁻¹) ∧
    (g * r * g⁻¹ = r⁻¹ ↔ g = t ∨ g = u ∨ g = v) := by
  rcases key g with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem turns : cl r = {r, r⁻¹} := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    change g * r * g⁻¹ = r ∨ g * r * g⁻¹ = r⁻¹
    rw [(roundTrips g).1, (roundTrips g).2]
    rcases key g with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | hx)
    · exact ⟨1, by simp⟩
    · exact ⟨t, (by decide : t * r * t⁻¹ = r⁻¹).trans (Eq.symm hx)⟩

theorem sameClass {a b : G} (h : a ∈ cl b) : cl a = cl b := by
  ext x
  change (∃ g, g * a * g⁻¹ = x) ↔ ∃ g, g * b * g⁻¹ = x
  have ab := (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr h)).symm
  rw [← isConj_iff, ← isConj_iff, ← ConjClasses.mk_eq_mk_iff_isConj,
    ← ConjClasses.mk_eq_mk_iff_isConj, ab]

theorem allClasses (a : S) : cl a = cl (1 : S) ∨ cl a = cl r ∨ cl a = cl t := by
  rcases key a with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inr (sameClass (by rw [swaps]; simp)))
  · exact Or.inr (Or.inr (sameClass (by rw [swaps]; simp)))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl (sameClass (by rw [turns]; simp)))

theorem centre : (center S : Set S) = {1} := by
  ext a
  constructor
  · intro h
    have mem : a ∈ (C t : Set S) :=
      mem_centralizer_singleton_iff.mpr (mem_center_iff.mp h t).symm
    rw [central] at mem
    rcases mem with e | e
    · exact e
    · have eq := mem_center_iff.mp h v
      rw [show a = t from e] at eq
      exact False.elim ((by decide : v * t ≠ t * v) eq)
  · rintro (h : a = 1)
    rw [h]
    exact (center S).one_mem

theorem equation : cl (1 : S) = {1} ∧ cl r = {r, r⁻¹} ∧ cl t = {t, u, v} ∧
    (center S : Set S) = {1} ∧ (C r).index = 2 ∧ (C t).index = 3 ∧
    Nat.card S = Nat.card (center S) + (C r).index + (C t).index := by
  have count : (C r).index = 2 := by
    refine (finiteClassSizeByOrbitStabiliser r).1.symm.trans ?_
    change (cl r).ncard = 2
    rw [turns]
    exact Set.ncard_pair (by decide)
  have one : Nat.card (center S) = 1 := by
    change (center S : Set S).ncard = 1
    rw [centre, Set.ncard_singleton]
  refine ⟨alone, turns, swaps, centre, count, byAction.2.1, ?_⟩
  rw [six, one, count, byAction.2.1]


end Arche.SwapClasses
