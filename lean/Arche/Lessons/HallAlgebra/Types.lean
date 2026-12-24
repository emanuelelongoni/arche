import Arche.Lessons.HallAlgebra.Shared
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

/-!
# The conjugate partition and the elements killed by a power of `p`

For a partition `κ` the number `c κ i` is the part `κ'_{i+1}` of the conjugate partition, that is,
the number of parts of `κ` that are at least `i + 1`, and `S κ i = κ'₁ + ⋯ + κ'_i`. The group
`M_κ[pⁱ]` has the order `p ^ S κ i`.
-/

namespace Arche.Lessons.HallAlgebra.Types

open Shared TauCeti TauCeti.FinAbPGroupClass

/-- `κ'_{i+1}`. -/
def c (κ : Par) (i : ℕ) : ℕ := κ.2.parts.countP (i < ·)

/-- `κ'₁ + ⋯ + κ'_i`. -/
def S (κ : Par) (i : ℕ) : ℕ := (κ.2.parts.map (min i)).sum

theorem S_zero (κ : Par) : S κ 0 = 0 := by simp [S]

theorem S_succ (κ : Par) (i : ℕ) : S κ (i + 1) = S κ i + c κ i := by
  unfold S c
  induction κ.2.parts using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons, Multiset.sum_cons,
      Multiset.countP_cons]
    split_ifs <;> omega

theorem S_eq_sum (κ : Par) (i : ℕ) : S κ i = ∑ j ∈ Finset.range i, c κ j := by
  induction i with
  | zero => exact S_zero κ
  | succ i ih => rw [S_succ, ih, Finset.sum_range_succ]

theorem S_le (κ : Par) (i : ℕ) : S κ i ≤ κ.1 := by
  conv_rhs => rw [← κ.2.parts_sum]
  unfold S
  induction κ.2.parts using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
    exact add_le_add (min_le_right _ _) ih

theorem S_top (κ : Par) {i : ℕ} (h : κ.1 ≤ i) : S κ i = κ.1 := by
  have h1 : κ.2.parts.map (min i) = κ.2.parts := by
    conv_rhs => rw [← Multiset.map_id κ.2.parts]
    refine Multiset.map_congr rfl fun a ha => min_eq_right (le_trans ?_ h)
    conv_rhs => rw [← κ.2.parts_sum]
    exact Multiset.single_le_sum (fun _ _ => Nat.zero_le _) a ha
  rw [S, h1, κ.2.parts_sum]

theorem c_top (κ : Par) {i : ℕ} (h : κ.1 ≤ i) : c κ i = 0 := by
  have := S_succ κ i
  rw [S_top κ h, S_top κ (h.trans (Nat.le_succ i))] at this
  omega

theorem c_anti (κ : Par) {i j : ℕ} (h : i ≤ j) : c κ j ≤ c κ i := by
  unfold c
  rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun a ha => lt_of_le_of_lt h ha)

/-- The numbers `S κ i` determine `κ`. -/
theorem S_inj {κ μ : Par} (h : ∀ i, S κ i = S μ i) : κ = μ := by
  refine sigmaPartition_ext (Multiset.ext.2 fun a => ?_)
  have hc (i : ℕ) : c κ i = c μ i := by
    have h1 := S_succ κ i
    have h2 := S_succ μ i
    rw [h, h] at h1
    omega
  have hcount (κ : Par) (a : ℕ) : c κ a = κ.2.parts.count (a + 1) + c κ (a + 1) := by
    unfold c
    induction κ.2.parts using Multiset.induction_on with
    | empty => simp
    | cons b s ih =>
      rw [Multiset.countP_cons, ih, Multiset.count_cons, Multiset.countP_cons]
      split_ifs <;> omega
  rcases a with - | a
  · have h0 (κ : Par) : κ.2.parts.count 0 = 0 :=
      Multiset.count_eq_zero.2 fun h => absurd (κ.2.parts_pos h) (lt_irrefl 0)
    rw [h0, h0]
  · have h1 := hcount κ a
    have h2 := hcount μ a
    rw [hc, hc] at h1
    omega

section Groups
variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [AddCommGroup G] [Finite G]

/-- The group `G[pⁱ]` of the elements killed by `pⁱ`. -/
def tor (p : ℕ) (G : Type*) [AddCommGroup G] (i : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom (p ^ i) : G →+ G).ker

omit hp [Finite G] in
theorem mem_tor {i : ℕ} {x : G} : x ∈ tor p G i ↔ p ^ i • x = 0 := Iff.rfl

/-- `|G[pⁱ]| = p ^ (κ'₁ + ⋯ + κ'_i)`. -/
theorem card_tor (hG : IsAddPGroup p G) (i : ℕ) : Nat.card (tor p G i) = p ^ S (ty p G) i := by
  obtain ⟨e⟩ := ty_equiv hG
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [S, ← card_torsionBy_pow]
  refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun x => ?_)
  change p ^ i • x = 0 ↔ ((p ^ i : ℕ) : ℤ) • e x = 0
  rw [natCast_zsmul, ← map_nsmul, map_eq_zero_iff e e.injective]

/-- `|pⁱG| = p ^ (|κ| - (κ'₁ + ⋯ + κ'_i))`, written without subtraction. -/
theorem card_range (hG : IsAddPGroup p G) (i : ℕ) :
    Nat.card (nsmulAddMonoidHom (p ^ i) : G →+ G).range * p ^ S (ty p G) i = p ^ (ty p G).1 := by
  rw [← card_tor hG, ← card_eq hG, mul_comm]
  exact AddSubgroup.card_ker_mul_card_range _

end Groups

/-- The partition `(1ʳ)`. -/
def elem (r : ℕ) : Par :=
  ⟨r, ⟨Multiset.replicate r 1, fun h => by rw [Multiset.eq_of_mem_replicate h]; exact one_pos,
    by simp⟩⟩

theorem elem_zero : elem 0 = 0 := eq_zero_iff.2 rfl

theorem S_elem (r i : ℕ) : S (elem r) i = r * min i 1 := by simp [S, elem]

/-- The groups of type `(1ʳ)` are the elementary abelian groups of order `pʳ`. -/
theorem ty_eq_elem_iff {p : ℕ} [hp : Fact p.Prime] {G : Type*} [AddCommGroup G] [Finite G]
    (hG : IsAddPGroup p G) (r : ℕ) :
    ty p G = elem r ↔ (∀ x : G, p • x = 0) ∧ Nat.card G = p ^ r := by
  constructor
  · intro h
    have h1 := card_eq hG
    have h2 := card_tor hG 1
    rw [h] at h1 h2
    rw [S_elem, min_self, mul_one] at h2
    refine ⟨fun x => ?_, h1⟩
    have h3 : tor p G 1 = ⊤ := AddSubgroup.eq_top_of_card_eq _ (h2.trans h1.symm)
    have h4 : x ∈ tor p G 1 := h3 ▸ AddSubgroup.mem_top x
    rwa [mem_tor, pow_one] at h4
  · rintro ⟨h1, h2⟩
    refine S_inj fun i => Nat.pow_right_injective hp.out.two_le ?_
    change p ^ _ = p ^ _
    rw [← card_tor hG, S_elem]
    rcases i with - | i
    · have : tor p G 0 = ⊥ := by
        ext x; rw [mem_tor, pow_zero, one_smul, AddSubgroup.mem_bot]
      rw [this]; simp
    · have : tor p G (i + 1) = ⊤ := by
        ext x
        rw [mem_tor, pow_succ, mul_smul, h1, smul_zero]
        simp
      rw [this, AddSubgroup.card_top, h2, min_eq_right (by omega), mul_one]

/-- The conjugate partition. -/
def conj (κ : Par) : Par := ⟨κ.1, κ.2.conjugate⟩

theorem conj_conj (κ : Par) : conj (conj κ) = κ := by
  unfold conj; rw [Nat.Partition.conjugate_conjugate]

/-- The parts of the conjugate partition are the numbers `κ'_i` that are not `0`. -/
theorem prod_conj {B : Type*} [CommMonoid B] (κ : Par) (f : ℕ → B) (hf : f 0 = 1) :
    ((conj κ).2.parts.map f).prod = ∏ i ∈ Finset.range κ.1, f (c κ i) := by
  let μ := YoungDiagram.ofPartition κ.2
  have hrow : (μ.rowLens : Multiset ℕ) = κ.2.parts := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
  have hc (i : ℕ) : μ.colLen i = c κ i := by
    have h1 : (μ.rowLens : Multiset ℕ) = (Multiset.range (μ.colLen 0)).map μ.rowLen := rfl
    rw [c, ← hrow, h1, Multiset.countP_map]
    have h2 : (Multiset.range (μ.colLen 0)).filter (fun j => i < μ.rowLen j) =
        Multiset.range (μ.colLen i) := by
      refine (Multiset.Nodup.ext ((Multiset.nodup_range _).filter _) (Multiset.nodup_range _)).2
        fun j => ?_
      rw [Multiset.mem_filter, Multiset.mem_range, Multiset.mem_range,
        ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
      exact ⟨fun h => h.2, fun h => ⟨h.trans_le (μ.colLen_anti 0 i (Nat.zero_le i)), h⟩⟩
    rw [h2, Multiset.card_range]
  have hparts : (conj κ).2.parts = (Multiset.range (μ.rowLen 0)).map (c κ) := by
    have h1 : (conj κ).2.parts = (Multiset.range (μ.transpose.colLen 0)).map μ.transpose.rowLen :=
      rfl
    rw [h1, YoungDiagram.colLen_transpose]
    exact Multiset.map_congr rfl fun i _ => by rw [YoungDiagram.rowLen_transpose, hc]
  have hz {i : ℕ} (h : μ.rowLen 0 ≤ i) : c κ i = 0 := by
    rw [← hc]
    by_contra h0
    have : (0, i) ∈ μ := YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero h0)
    exact absurd (YoungDiagram.mem_iff_lt_rowLen.1 this) (not_lt.2 h)
  rw [hparts, Multiset.map_map]
  change ∏ i ∈ Finset.range (μ.rowLen 0), f (c κ i) = _
  have key (a b : ℕ) (hab : ∀ i, a ≤ i → c κ i = 0) (hba : ∀ i, b ≤ i → c κ i = 0) :
      ∏ i ∈ Finset.range a, f (c κ i) = ∏ i ∈ Finset.range b, f (c κ i) := by
    rcases le_total a b with h | h
    · exact Finset.prod_subset (Finset.range_mono h) fun i _ hi => by
        rw [hab i (by simpa using hi), hf]
    · exact (Finset.prod_subset (Finset.range_mono h) fun i _ hi => by
        rw [hba i (by simpa using hi), hf]).symm
  exact key _ _ (fun i => hz) fun i => c_top κ

end Arche.Lessons.HallAlgebra.Types
