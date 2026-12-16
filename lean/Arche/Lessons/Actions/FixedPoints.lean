import Mathlib.Data.Finite.Perm
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FinCases

/-! The three seats use indices 0, 1, 2. All actions are on the left. -/
namespace Arche.FixedPoints
open MulAction
open scoped Classical

abbrev S := Equiv.Perm (Fin 3)
abbrev H := stabilizer S (2 : Fin 3)
abbrev swap12 : S := Equiv.swap 0 1

/-- Keeping the last seat leaves two distinct choices on the first two seats. -/
theorem allowed : (H : Set S) = {1, swap12} := by
  ext g
  change g 2 = 2 ↔ g = 1 ∨ g = swap12
  constructor
  · intro h
    have choices : ∀ i j : Fin 3, i ≠ 2 → j ≠ 2 → i ≠ j →
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide
    have avoid (i : Fin 3) (hi : i ≠ 2) : g i ≠ 2 := fun e => hi (g.injective (e.trans h.symm))
    rcases choices (g 0) (g 1) (avoid 0 (by decide)) (avoid 1 (by decide))
      (g.injective.ne (by decide)) with ⟨a, b⟩ | ⟨a, b⟩
    · left
      apply Equiv.ext
      intro i
      fin_cases i
      exact a
      exact b
      exact h
    · right
      apply Equiv.ext
      intro i
      fin_cases i
      exact a
      exact b
      exact h
  · rintro (rfl | rfl) <;> rfl

theorem protect :
    Nat.card H = 2 ∧ orbit H (0 : Fin 3) = {0, 1} ∧ fixedPoints H (Fin 3) = {2} := by
  have move : swap12 ∈ H := rfl
  refine ⟨?_, ?_, ?_⟩
  · change Nat.card (H : Set S) = 2
    rw [allowed, Nat.card_coe_set_eq]
    exact Set.ncard_pair fun eq =>
      (by decide : (0 : Fin 3) ≠ 1) (congrArg (fun g : S => g 0) eq)
  · ext i
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      change g ∈ (H : Set S) at hg
      rw [allowed] at hg
      change g = 1 ∨ g = swap12 at hg
      rcases hg with rfl | rfl
      exact Or.inl rfl
      exact Or.inr rfl
    · rintro (rfl | h)
      · exact mem_orbit_self _
      · change i = 1 at h
        exact ⟨⟨swap12, move⟩, h.symm⟩
  · ext i
    constructor
    · intro fixed
      have h : swap12 i = i := fixed ⟨swap12, move⟩
      exact (by decide : ∀ j, swap12 j = j → j = 2) i h
    · intro h
      rw [Set.mem_singleton_iff] at h
      subst i
      exact fun g => g.property

theorem release :
    Nat.card S = 6 ∧ orbit S (0 : Fin 3) = Set.univ ∧ fixedPoints S (Fin 3) = ∅ := by
  refine ⟨by rw [Nat.card_perm, Nat.card_fin]; rfl, Set.eq_univ_of_forall ?_, ?_⟩
  · intro i
    by_cases same : 0 = i
    · exact ⟨1, same⟩
    · exact ⟨Equiv.swap 0 i, Equiv.swap_apply_left 0 i⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro i fixed
    obtain ⟨j, different⟩ := exists_ne i
    exact different ((Equiv.swap_apply_left i j).symm.trans (fixed (Equiv.swap i j)))

theorem oddOrbit : Nat.card (orbit S (0 : Fin 3)) = 3 ∧ 3 ∣ Nat.card S := by
  rw [release.2.1, Nat.card_univ, Nat.card_fin, release.1]
  exact ⟨rfl, by decide⟩

theorem evenFailure :
    2 ∣ Nat.card S ∧ ¬2 ∣ Nat.card (Fin 3) ∧ fixedPoints S (Fin 3) = ∅ := by
  rw [release.1, Nat.card_fin]
  exact ⟨by decide, by decide, release.2.2⟩

theorem shorten :
    Nat.card (Equiv.Perm (Fin 2)) = 2 ∧ Nat.card (Fin 2) = 2 ∧
    fixedPoints (Equiv.Perm (Fin 2)) (Fin 2) = ∅ := by
  rw [Nat.card_perm, Nat.card_fin]
  refine ⟨rfl, rfl, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro i fixed
  exact (by decide : ∀ j : Fin 2, Equiv.swap 0 1 j ≠ j) i (fixed (Equiv.swap 0 1))

section Count
variable (P X : Type*) [Group P] [MulAction P X] [Finite P] [Finite X]
  {p n : ℕ}

theorem sizeOneOrbit (hp : p.Prime) (order : Nat.card P = p^n) (x : X) :
    (∃ t ≤ n, Nat.card (orbit P x) = p^t) ∧
    (1 < Nat.card (orbit P x) → p ∣ Nat.card (orbit P x)) := by
  let _ := Fintype.ofFinite P
  let _ := Fintype.ofFinite X
  have asIndex : Nat.card (orbit P x) = (stabilizer P x).index :=
    Nat.card_congr (orbitEquivQuotientStabilizer P x)
  have product : Nat.card (orbit P x) * Nat.card (stabilizer P x) = p^n := by
    rw [← order]
    simp only [Nat.card_eq_fintype_card, card_orbit_mul_card_stabilizer_eq_card_group]
  rw [asIndex] at product
  have divides : Nat.card (orbit P x) ∣ p^n := asIndex.symm ▸
    (show (stabilizer P x).index ∣ p^n from ⟨Nat.card (stabilizer P x), product.symm⟩)
  obtain ⟨t, bound, size⟩ := (Nat.dvd_prime_pow hp).mp divides
  refine ⟨⟨t, bound, size⟩, ?_⟩
  rw [size]
  intro moving
  exact dvd_pow_self p (fun zero => by simp [zero] at moving)

local notation "Ω" => orbitRel.Quotient P X

omit [Finite P] [Finite X] in
/-- Count singleton orbits by their unique points. The partition formula is quoted. -/
theorem removeOnce [Fintype X] : Nat.card X = Nat.card (fixedPoints P X) +
    ∑ w : Ω with Nat.card w.orbit ≠ 1, Nat.card w.orbit := by
  have one (x : X) : Nat.card (orbit P x) = 1 ↔ x ∈ fixedPoints P X := by
    rw [Nat.card_eq_fintype_card, mem_fixedPoints_iff_card_orbit_eq_one]
  have singles : (∑ w : Ω with Nat.card w.orbit = 1, Nat.card w.orbit) =
      Nat.card (fixedPoints P X) := by
    rw [Nat.card_eq_fintype_card (α := ↥(fixedPoints P X)), ← Finset.card_univ, Finset.card_eq_sum_ones]
    symm
    refine Finset.sum_bij (fun x _ => ⟦x.val⟧) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (one x.val).mpr x.property⟩
    · intro x _ y _ same
      exact Subtype.ext (mem_fixedPoints'.mp y.property x.val (Quotient.exact same))
    · intro w hw
      obtain ⟨x, rfl⟩ := Quotient.exists_rep w
      exact ⟨⟨x, (one x).mp (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩
    · intro x _
      exact ((one x.val).mpr x.property).symm
  have partition := (Nat.card_congr (selfEquivSigmaOrbits' P X)).trans Nat.card_sigma
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun w : Ω => Nat.card w.orbit = 1),
    singles] at partition
  exact partition

theorem byOrbits (hp : p.Prime) (order : Nat.card P = p^n) :
    (∀ x : X, (∃ t ≤ n, Nat.card (orbit P x) = p^t) ∧
       (1 < Nat.card (orbit P x) → p ∣ Nat.card (orbit P x))) ∧
    Nat.card (fixedPoints P X) ≡ Nat.card X [MOD p] := by
  have sizes := sizeOneOrbit P X hp order
  refine ⟨sizes, ?_⟩
  let _ := Fintype.ofFinite X
  have total : p ∣ ∑ w : Ω with Nat.card w.orbit ≠ 1, Nat.card w.orbit := by
    refine Finset.dvd_sum fun w hw => ?_
    have moving := (Finset.mem_filter.mp hw).2
    obtain ⟨x, rfl⟩ := Quotient.exists_rep w
    have : Nonempty (orbit P x) := ⟨⟨x, mem_orbit_self _⟩⟩
    exact (sizes x).2 (lt_of_le_of_ne Nat.card_pos (Ne.symm moving))
  rw [removeOnce P X]
  simpa only [add_zero] using (total.modEq_zero_nat.add_left (Nat.card (fixedPoints P X))).symm

theorem guarantees (hp : p.Prime) (order : Nat.card P = p^n) :
    Nat.card X % p ≤ Nat.card (fixedPoints P X) ∧
    (¬p ∣ Nat.card X → (fixedPoints P X).Nonempty) ∧
    (p ∣ Nat.card X → (fixedPoints P X).Nonempty → p ≤ Nat.card (fixedPoints P X)) := by
  have count := (byOrbits P X hp order).2
  have bound : Nat.card X % p ≤ Nat.card (fixedPoints P X) :=
    (show Nat.card X % p = Nat.card (fixedPoints P X) % p from count.symm).le.trans (Nat.mod_le _ _)
  refine ⟨bound, ?_, ?_⟩
  · intro nonzero
    have pos : 0 < Nat.card X % p :=
      Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero nonzero)
    exact Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp (pos.trans_le bound)).1
  · intro zero known
    have multiple := Nat.modEq_zero_iff_dvd.mp (count.trans zero.modEq_zero_nat)
    have := known.to_subtype
    exact Nat.le_of_dvd Nat.card_pos multiple

end Count

/-- Compare zero residue on two seats with a known singleton under conjugation. -/
theorem centre (P : Type*) [Group P] [Finite P] {p n : ℕ} (hp : p.Prime)
    (order : Nat.card P = p^n) (positive : 0 < n) :
    p ∣ Nat.card (Subgroup.center P) ∧ p ≤ Nat.card (Subgroup.center P) ∧
    p - 1 ≤ ((Subgroup.center P : Set P) \ {1}).ncard := by
  have : Finite (ConjAct P) := Finite.of_equiv P ConjAct.toConjAct.toEquiv
  have actOrder : Nat.card (ConjAct P) = p^n :=
    (Nat.card_congr ConjAct.ofConjAct.toEquiv).trans order
  have identify : fixedPoints (ConjAct P) P = (Subgroup.center P : Set P) := by
    ext x
    simp [Subgroup.mem_center_iff, ConjAct.smul_def, mul_inv_eq_iff_eq_mul]
  have zero : p ∣ Nat.card P := order.symm ▸ dvd_pow_self p positive.ne'
  have count := (byOrbits (ConjAct P) P hp actOrder).2
  rw [identify] at count
  have divided : p ∣ Nat.card (Subgroup.center P) :=
    Nat.modEq_zero_iff_dvd.mp (count.trans zero.modEq_zero_nat)
  have known : (1 : P) ∈ (Subgroup.center P : Set P) := (Subgroup.center P).one_mem
  have lower := (guarantees (ConjAct P) P hp actOrder).2.2 zero
  rw [identify] at lower
  have bound : p ≤ Nat.card (Subgroup.center P) := lower ⟨1, known⟩
  refine ⟨divided, bound, ?_⟩
  rw [Set.ncard_sdiff_singleton_of_mem known]
  exact Nat.sub_le_sub_right bound 1

section Sylows
variable {G : Type*} [Group G] {p : ℕ}

/-- The given conjugation action restricted to S. Each point is a whole subgroup. -/
theorem conjugate (A R : Sylow p G) (s : A.toSubgroup) :
    ((s • R : Sylow p G) : Set G) = (fun r => (s : G) * r * (s : G)⁻¹) '' (R : Set G) :=
  rfl

theorem normalizerTest (A R : Sylow p G) :
    R ∈ fixedPoints A.toSubgroup (Sylow p G) ↔ A.toSubgroup ≤ Subgroup.normalizer R := by
  constructor
  · intro fixed s hs
    exact Sylow.smul_eq_iff_mem_normalizer.mp (fixed ⟨s, hs⟩)
  · intro inside s
    exact Sylow.smul_eq_iff_mem_normalizer.mpr (inside s.property)

/-- Part 1 of the quoted normaliser lemma, in its containment form. -/
theorem insideSylow (A R : Sylow p G) (inside : A.toSubgroup ≤ Subgroup.normalizer R) :
    A.toSubgroup ≤ R.toSubgroup := by
  rw [← inf_eq_left, ← A.isPGroup.inf_normalizer_sylow R, inf_eq_left.mpr inside]

theorem onlySelf (A : Sylow p G) :
    fixedPoints A.toSubgroup (Sylow p G) = {A} := by
  ext R
  rw [normalizerTest, Set.mem_singleton_iff]
  constructor
  · intro inside
    exact Sylow.ext (A.maximal_isPGroup.eq_of_ge R.isPGroup (insideSylow A R inside))
  · rintro rfl
    exact Subgroup.le_normalizer

theorem allMoves (A B : Sylow p G) (different : A ≠ B) :
    fixedPoints G (Sylow p G) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro R fixed
  have must (T : Sylow p G) : R = T := by
    have restricted : R ∈ fixedPoints T.toSubgroup (Sylow p G) :=
      fun t => fixed (t : G)
    rwa [onlySelf, Set.mem_singleton_iff] at restricted
  exact different ((must A).symm.trans (must B))

variable [Finite G]

theorem countSylows (hp : p.Prime) (A : Sylow p G) :
    fixedPoints A.toSubgroup (Sylow p G) = {A} ∧ Nat.card (Sylow p G) ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have single := onlySelf A
  obtain ⟨n, order⟩ := A.isPGroup.exists_card_eq
  have count := (byOrbits A.toSubgroup (Sylow p G) hp order).2.symm
  rw [single, Nat.card_coe_set_eq, Set.ncard_singleton] at count
  exact ⟨single, count⟩

theorem allSylows (hp : p.Prime) : Nat.card (Sylow p G) ≡ 1 [MOD p] := by
  obtain ⟨A⟩ := Sylow.nonempty (p := p) (G := G)
  exact (countSylows hp A).2

abbrev swap13 : S := Equiv.swap 0 2

theorem displaced (A : Sylow 2 S) (seat : A.toSubgroup = H) :
    swap13 * swap12 * swap13⁻¹ ∈ swap13 • A ∧
    (swap13 * swap12 * swap13⁻¹) (2 : Fin 3) = 1 := by
  have move : swap12 ∈ A.toSubgroup := by rw [seat]; rfl
  exact ⟨⟨swap12, move, rfl⟩, rfl⟩

theorem seatsAgain : ∃ A : Sylow 2 S,
    A.toSubgroup = H ∧ swap13 • A ≠ A ∧ fixedPoints A.toSubgroup (Sylow 2 S) = {A} ∧
    fixedPoints S (Sylow 2 S) = ∅ ∧ Nat.card (Sylow 2 S) ≡ 1 [MOD 2] := by
  have full : Nat.card H = 2 ^ (Nat.card S).factorization 2 := by
    rw [protect.1, release.1, show 6 = 2 * 3 from rfl, Nat.factorization_mul (by decide)
      (by decide), Finsupp.add_apply, Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 3), add_zero, pow_one]
  let A : Sylow 2 S := Sylow.ofCard H full
  have different : swap13 • A ≠ A := by
    obtain ⟨member, moves⟩ := displaced A rfl
    intro same
    rw [same] at member
    exact (by decide : (1 : Fin 3) ≠ 2) (moves.symm.trans member)
  obtain ⟨only, count⟩ := countSylows Nat.prime_two A
  exact ⟨A, rfl, different, only, allMoves _ _ different, count⟩

end Sylows

end Arche.FixedPoints
