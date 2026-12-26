import Mathlib
import Arche.Lessons.Nilpotent.DihedralLowerSeries

namespace Arche.Lessons.Astra.NilpotentNormaliserCondition1.Chains
open Subgroup Group
open scoped Pointwise
variable {G : Type*} [Group G]

def Chain (H : Subgroup G) (n : ℕ) (K : ℕ → Subgroup G) : Prop :=
  Monotone K ∧ (∀ i, ((K i).subgroupOf (K (i+1))).Normal) ∧ K 0 = H ∧ K n = ⊤

def Defect (H : Subgroup G) (n : ℕ) : Prop :=
  IsLeast {d : ℕ | ∃ K, Chain H d K} n

def tower (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | i+1 => normalizer (tower H i)

def U (H : Subgroup G) (i : ℕ) := H ⊔ upperCentralSeries G i

def L (H : Subgroup G) (i : ℕ) :=
  H ⊔ (⊤ : Subgroup G).lowerCentralSeries (nilpotencyClass G - i)

lemma central {K N : Subgroup G} (h : ⁅K,⊤⁆ ≤ N) : K ≤ normalizer N :=
  le_normalizer_iff_commutator_le_right.mpr ((commutator_mono le_rfl le_top).trans h)

lemma climb (H : Subgroup G) (i : ℕ) : U H i ≤ tower H i := by
  induction i with
  | zero => simp [U,tower]
  | succ i ih =>
    rw [tower]
    exact sup_le ((le_sup_left.trans ih).trans le_normalizer)
      (central ((commutator_upperCentralSeries_top_le G i).trans (le_sup_right.trans ih)))

lemma up [IsNilpotent G] (H : Subgroup G) :
    Chain H (nilpotencyClass G) (U H) := by
  have mono : Monotone (U H) := fun _ _ h => sup_le_sup_left (upperCentralSeries_mono G h) _
  refine ⟨mono, fun i => ?_, by simp [U], by rw [U,upperCentralSeries_nilpotencyClass,sup_top_eq]⟩
  rw [normal_subgroupOf_iff_le_normalizer (mono i.le_succ)]
  exact sup_le (le_sup_left.trans le_normalizer)
    (central ((commutator_upperCentralSeries_top_le G i).trans le_sup_right))

theorem lower [IsNilpotent G] (H : Subgroup G) :
    Chain H (nilpotencyClass G) (L H) ∧
    (∀ i, (L H i : Set G) = H * (↑((⊤ : Subgroup G).lowerCentralSeries
      (nilpotencyClass G - i)) : Set G)) ∧ H.IsSubnormal := by
  have mono : Monotone (L H) := fun _ _ h =>
    sup_le_sup_left (lowerCentralSeries_antitone _ (Nat.sub_le_sub_left h _)) _
  have chain : Chain H (nilpotencyClass G) (L H) := by
    refine ⟨mono, fun i => ?_, by simp [L,lowerCentralSeries_nilpotencyClass], by simp [L]⟩
    rw [normal_subgroupOf_iff_le_normalizer (mono i.le_succ)]
    refine sup_le (le_sup_left.trans le_normalizer) (central ?_)
    rw [← lowerCentralSeries_succ]
    exact (lowerCentralSeries_antitone _ (by omega)).trans le_sup_right
  exact ⟨chain,fun _ => mul_normal _ _,IsSubnormal.isSubnormal_iff.mpr ⟨_,_,chain⟩⟩

def invol (x : G) (h : x * x = 1) : Subgroup G where
  carrier := {y | y = 1 ∨ y = x}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro a b (rfl|rfl) (rfl|rfl) <;> simp [h]
  inv_mem' := by rintro a (rfl|rfl) <;> simp [inv_eq_of_mul_eq_one_right h]

open DihedralGroup

-- In any chain from a reflection up to the whole dihedral group, each
-- downward step retains at least the square of each rotation above it.
theorem sharp (k : ℕ) (hk : 1 ≤ k) :
    IsNilpotent (DihedralGroup (2^k)) ∧ nilpotencyClass (DihedralGroup (2^k)) = k ∧
      ∃ H : Subgroup (DihedralGroup (2^k)), Defect H k := by
  obtain ⟨nil,cls⟩ := Arche.Lessons.Nilpotent.DihedralLowerSeries.class_dihedral hk
  let H := invol (sr (0 : ZMod (2^k))) (sr_mul_self _)
  refine ⟨nil,cls,H,⟨U H,cls ▸ up H⟩,?_⟩
  rintro n ⟨K,mono,norm,start,last⟩
  have sq (j : ℕ) (i : ZMod (2^k)) (mem : r i ∈ K (j+1)) : r (i+i) ∈ K j := by
    have hs : sr 0 ∈ K j := mono (Nat.zero_le j) (by rw [start]; exact Or.inr rfl)
    have hc := (normal_subgroupOf_iff (mono j.le_succ)).mp (norm j) _ _ hs mem
    have z := (K j).mul_mem hs hc
    simpa [sub_eq_add_neg] using (K j).inv_mem z
  have desc : ∀ i ≤ n, r ((2 : ZMod (2^k))^i) ∈ K (n-i) := by
    intro i
    induction i with
    | zero => intro _; rw [Nat.sub_zero,last]; trivial
    | succ i ih =>
      intro hi
      rw [pow_succ,mul_two]
      exact sq _ _ (by rw [show n-(i+1)+1 = n-i by omega]; exact ih (by omega))
  have z := desc n le_rfl
  rw [Nat.sub_self,start] at z
  have zero : (2 : ZMod (2^k))^n = 0 := by
    rcases z with z|z
    · rw [one_def] at z
      exact r.inj z
    · contradiction
  have dvd : 2^k ∣ 2^n := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact zero)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (by positivity) dvd)
