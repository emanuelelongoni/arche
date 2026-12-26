import Mathlib.Algebra.Group.Ext
import Mathlib.GroupTheory.ClassEquation
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic

/-! Only finitely many finite groups have a given number of conjugacy classes. -/

namespace Arche.Lessons.Catalogue.Actions.FinitelyManyWithKClasses

open MulAction

/-- The solutions of `q = 1/m₁ + ⋯ + 1/m_k` in positive integers. -/
def solutions (k : ℕ) (q : ℚ) : Set (Fin k → ℕ) :=
  {m | (∀ i, 0 < m i) ∧ ∑ i, (1 : ℚ) / m i = q}

/-- The cited lemma on unit fractions. Some term is at least `q/k`, so its denominator is bounded;
remove it and use induction on the number of terms. -/
lemma solutions_finite (k : ℕ) : ∀ q : ℚ, 0 < q → (solutions k q).Finite := by
  induction k with
  | zero => exact fun q _ => Set.toFinite _
  | succ k ih =>
    intro q hq
    have all : ∀ q : ℚ, (solutions k q).Finite := by
      intro q
      rcases lt_or_ge 0 q with h | h
      · exact ih q h
      · rcases k with _ | k
        · exact Set.toFinite _
        · convert Set.finite_empty
          refine Set.eq_empty_of_forall_notMem fun m hm => ?_
          have : 0 < ∑ i, (1 : ℚ) / m i := Finset.sum_pos
            (fun i _ => one_div_pos.mpr (Nat.cast_pos.mpr (hm.1 i))) Finset.univ_nonempty
          rw [hm.2] at this
          exact absurd this (not_lt.mpr h)
    obtain ⟨N, hN⟩ := exists_nat_gt ((k + 1 : ℚ) / q)
    refine Set.Finite.subset (Set.finite_iUnion fun i : Fin (k + 1) =>
      (Set.finite_le_nat N).biUnion fun n _ =>
        (all (q - 1 / n)).image fun m => (Fin.insertNth i n m : Fin (k + 1) → ℕ)) ?_
    intro m hm
    have big : ∃ i, q / (k + 1) ≤ 1 / (m i : ℚ) := by
      by_contra! h
      have := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin (k + 1)))
        fun i _ => h i
      rw [hm.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      push_cast at this
      rw [mul_div_cancel₀ _ (by positivity)] at this
      exact lt_irrefl _ this
    obtain ⟨i, hi⟩ := big
    have pos : (0 : ℚ) < m i := Nat.cast_pos.mpr (hm.1 i)
    have bound : m i ≤ N := by
      have : (m i : ℚ) ≤ (k + 1) / q := by
        rw [div_le_div_iff₀ (by positivity) pos] at hi
        rw [le_div_iff₀ hq]
        linarith
      exact_mod_cast (this.trans_lt hN).le
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_biUnion bound ⟨fun j => m (i.succAbove j),
      ⟨fun j => hm.1 _, ?_⟩, ?_⟩⟩
    · have := hm.2
      rw [Fin.sum_univ_succAbove _ i] at this
      linarith
    · exact Fin.insertNth_self_removeNth i m

/-- The integers that occur as an entry of a solution of `1 = 1/m₁ + ⋯ + 1/m_k`. -/
def entries (k : ℕ) : Set ℕ := {n | ∃ m ∈ solutions k 1, ∃ i, m i = n}

/-- The number `M_k` of the lemma. -/
noncomputable def M (k : ℕ) : ℕ := sSup (entries k)

lemma entries_finite (k : ℕ) : (entries k).Finite := by
  refine Set.Finite.subset ((solutions_finite k 1 one_pos).biUnion fun m _ => Set.finite_range m) ?_
  rintro n ⟨m, hm, i, hi⟩
  exact Set.mem_biUnion hm ⟨i, hi⟩

/-- `M_k` is the largest integer that occurs. -/
lemma M_greatest (k : ℕ) (hk : 1 ≤ k) : IsGreatest (entries k) (M k) := by
  have ne : (entries k).Nonempty := by
    refine ⟨k, fun _ => k, ⟨fun _ => hk, ?_⟩, ⟨0, hk⟩, rfl⟩
    have : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [this]
  exact ⟨Nat.sSup_mem ne (entries_finite k).bddAbove, fun _ h => le_csSup (entries_finite k).bddAbove h⟩

section ClassEquation
variable (G : Type*) [Group G] [Finite G]

omit [Finite G] in
/-- A class has `|G| / |C_G(x)|` elements. -/
lemma class_size (x : G) :
    Nat.card (ConjClasses.mk x).carrier * Nat.card (Subgroup.centralizer {x}) = Nat.card G := by
  rw [Subgroup.nat_card_centralizer_nat_card_stabilizer, ← ConjAct.orbit_eq_carrier_conjClasses,
    ← Nat.card_prod, Nat.card_congr (orbitProdStabilizerEquivGroup (ConjAct G) x)]
  rfl

/-- The class equation divided by `|G|` is a solution with `|G|` as an entry. -/
lemma order_is_entry : Nat.card G ∈ entries (Nat.card (ConjClasses G)) := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (ConjClasses G)
  let e : Fin (Nat.card (ConjClasses G)) ≃ ConjClasses G := (Finite.equivFin _).symm
  let x : ConjClasses G → G := Quotient.out
  have hx (C : ConjClasses G) : ConjClasses.mk (x C) = C := Quotient.out_eq C
  let c : ConjClasses G → ℕ := fun C => Nat.card (Subgroup.centralizer {x C})
  have pos (C) : 0 < c C := Nat.card_pos
  have posG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have term (C : ConjClasses G) : (1 : ℚ) / c C = Nat.card C.carrier / Nat.card G := by
    have h := class_size G (x C)
    rw [hx] at h
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (pos C).ne') posG, one_mul]
    exact_mod_cast h.symm
  have sizes : ∑ C : ConjClasses G, Nat.card C.carrier = Nat.card G := by
    rw [← Group.sum_card_conj_classes_eq_card, finsum_eq_sum_of_fintype]
    rfl
  refine ⟨fun i => c (e i), ⟨fun i => pos _, ?_⟩, e.symm (ConjClasses.mk 1), ?_⟩
  · rw [Equiv.sum_comp e fun C => (1 : ℚ) / c C]
    simp_rw [term]
    rw [← Finset.sum_div, ← Nat.cast_sum, sizes, div_self posG]
  · have one : x (ConjClasses.mk 1) = 1 :=
      isConj_one_right.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hx _)).symm
    simp only [Equiv.apply_symm_apply, c, one]
    rw [Subgroup.centralizer_eq_top_iff_subset.mpr (by simp)]
    exact Subgroup.card_top

end ClassEquation

/-- A group law is determined by its multiplication table, so a finite set carries finitely many. -/
instance laws_finite (n : ℕ) : Finite (Group (Fin n)) :=
  Finite.of_injective (β := Fin n → Fin n → Fin n) (fun g => g.mul) fun _ _ h => Group.ext h

/-- The set `{0, …, n - 1}` with the group law `s.2`, where `n = s.1`. It has its own name so that
the product is that of `s.2` and never the multiplication of residues. -/
def Table (s : Σ n : ℕ, Group (Fin n)) : Type := Fin s.1

instance (s : Σ n : ℕ, Group (Fin n)) : Group (Table s) := s.2

instance (s : Σ n : ℕ, Group (Fin n)) : Finite (Table s) := inferInstanceAs (Finite (Fin s.1))

lemma classes_iso {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (ConjClasses G) = Nat.card (ConjClasses H) := by
  refine Nat.card_congr (Quotient.congr e.toEquiv fun a b => ?_)
  change IsConj a b ↔ IsConj (e a) (e b)
  rw [isConj_iff, isConj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨e c, by simp⟩
  · rintro ⟨c, hc⟩
    refine ⟨e.symm c, e.injective ?_⟩
    simpa using hc

/-- Atom: `grp.actions.finitely-many-groups-with-k-classes.proof-bounded-denominators`.
The groups with `k` classes are, up to isomorphism, the members of a finite set of group laws on
the sets `{0, …, n - 1}`. -/
theorem finitely_many (k : ℕ) (hk : 1 ≤ k) :
    IsGreatest {n | ∃ m : Fin k → ℕ, ((∀ i, 0 < m i) ∧ ∑ i, (1 : ℚ) / m i = 1) ∧ ∃ i, m i = n}
      (M k) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card (ConjClasses G) = k → Nat.card G ≤ M k) ∧
    {s : Σ n : ℕ, Group (Fin n) | Nat.card (ConjClasses (Table s)) = k}.Finite ∧
    ∀ (G : Type*) [Group G] [Finite G], Nat.card (ConjClasses G) = k →
      ∃ s : Σ n : ℕ, Group (Fin n), Nat.card (ConjClasses (Table s)) = k ∧
        Nonempty (G ≃* Table s) := by
  refine ⟨M_greatest k hk, ?_, ?_, ?_⟩
  · intro G _ _ h
    exact (M_greatest k hk).2 (h ▸ order_is_entry G)
  · refine Set.Finite.subset ((Set.finite_le_nat (M k)).biUnion fun n _ =>
      Set.finite_range fun g : Group (Fin n) => (⟨n, g⟩ : Σ n : ℕ, Group (Fin n))) ?_
    rintro ⟨n, g⟩ h
    refine Set.mem_biUnion ?_ ⟨g, rfl⟩
    have h : Nat.card (ConjClasses (Table ⟨n, g⟩)) = k := h
    have := (M_greatest k hk).2 (h ▸ order_is_entry (Table ⟨n, g⟩))
    rwa [show Nat.card (Table ⟨n, g⟩) = n from Nat.card_fin n] at this
  · intro G _ _ h
    let β : Fin (Nat.card G) ≃ G := (Finite.equivFin G).symm
    let s : Σ n : ℕ, Group (Fin n) := ⟨Nat.card G, β.group⟩
    let iso : Table s ≃* G := { β with map_mul' := fun i j => β.apply_symm_apply (β i * β j) }
    exact ⟨s, (classes_iso iso).trans h, ⟨iso.symm⟩⟩

end Arche.Lessons.Catalogue.Actions.FinitelyManyWithKClasses
