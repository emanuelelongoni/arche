import Arche.Lessons.Nilpotent.CommutatorSubgroupBasics
import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries

/-! `[γ_i, γ_j] ≤ γ_{i+j}`: the two proofs. The commutator of elements is
`rcomm a b = a⁻¹ b⁻¹ a b`, the conjugate is `cj a g = g⁻¹ a g`. -/

namespace Arche.Lessons.Nilpotent.CommutatorsOfSeriesTerms

open Subgroup CommutatorSubgroupBasics

/-- The lower central series numbered as in the prose, `γ₁ = G` and `γ_{i+1} = [γ_i, G]`
(the value at `0` is `G` and is not used). -/
def gamma (G : Type*) [Group G] (i : ℕ) : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries (i - 1)

variable {G : Type*} [Group G]

theorem gamma_one : gamma G 1 = ⊤ := rfl

theorem gamma_succ {i : ℕ} (hi : 1 ≤ i) : gamma G (i + 1) = ⁅gamma G i, (⊤ : Subgroup G)⁆ := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rfl

instance gamma_normal (i : ℕ) : (gamma G i).Normal := lowerCentralSeries_normal _ _

/-- grp.nilpotent.three-subgroups-lemma, for three subgroups and a normal subgroup `N`:
Mathlib's form with trivial commutators, applied in `G / N`. -/
theorem three_subgroups (H K L N : Subgroup G) [N.Normal] (h₁ : ⁅⁅K, L⁆, H⁆ ≤ N)
    (h₂ : ⁅⁅L, H⁆, K⁆ ≤ N) : ⁅⁅H, K⁆, L⁆ ≤ N := by
  have iff (A B C : Subgroup G) : ⁅⁅A, B⁆, C⁆ ≤ N ↔
      ⁅⁅A.map (QuotientGroup.mk' N), B.map (QuotientGroup.mk' N)⁆,
        C.map (QuotientGroup.mk' N)⁆ = ⊥ := by
    rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
  exact (iff H K L).mpr (commutator_commutator_eq_bot_of_rotate ((iff K L H).mp h₁)
    ((iff L H K).mp h₂))

/-- The form of the lemma for normal subgroups: `[H, K, L] ≤ [K, L, H] [L, H, K]`. -/
theorem three_normal_subgroups (H K L : Subgroup G) [H.Normal] [K.Normal] [L.Normal] :
    ⁅⁅H, K⁆, L⁆ ≤ ⁅⁅K, L⁆, H⁆ ⊔ ⁅⁅L, H⁆, K⁆ :=
  three_subgroups H K L _ le_sup_left le_sup_right

/-- grp.nilpotent.commutators-of-series-terms.proof-induct-with-three-subgroups.
Induction on `j`, for all `i` at once. -/
theorem inductWithThreeSubgroups (G : Type*) [Group G] (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ⁅gamma G i, gamma G j⁆ ≤ gamma G (i + j) := by
  induction j, hj using Nat.le_induction generalizing i with
  | base => exact (gamma_succ hi).ge
  | succ j hj ih =>
    have e : ⁅gamma G i, gamma G (j + 1)⁆ = ⁅⁅gamma G j, (⊤ : Subgroup G)⁆, gamma G i⁆ := by
      rw [commutator_symm, gamma_succ hj]
    rw [e]
    refine (three_normal_subgroups (gamma G j) ⊤ (gamma G i)).trans (sup_le ?_ ?_)
    · rw [commutator_symm ⊤, ← gamma_succ hi]
      exact (ih (i + 1) (by omega)).trans (le_of_eq (by congr 1; omega))
    · rw [← add_assoc, gamma_succ (i := i + j) (by omega)]
      exact mono (ih i hi) le_rfl

/-- The step of Proof B: for `b ∈ γ_j` the map `a ↦ [a, b] γ_{i+j+1}` on `γ_i` is a homomorphism
that takes the same value on `a` and on `a ^ g`, so it kills `[a, g]`. -/
theorem step {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (ih : ∀ j, 1 ≤ j → ⁅gamma G i, gamma G j⁆ ≤ gamma G (i + j)) {b : G} (hb : b ∈ gamma G j) :
    ∀ c ∈ gamma G (i + 1), rcomm c b ∈ gamma G (i + j + 1) := by
  let N := gamma G (i + j + 1)
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  have q_one {x : G} : q x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff x
  -- conjugating an element of `γ_{i+j}` does not change its coset, by (C4)
  have q_cj {x : G} (hx : x ∈ gamma G (i + j)) (g : G) : q (cj x g) = q x := by
    have : rcomm x g ∈ N := by
      change _ ∈ gamma G (i + j + 1)
      rw [gamma_succ (by omega)]
      exact comm_mem hx (mem_top g)
    rw [cj_eq, map_mul, q_one.mpr this, mul_one]
  have val {a : G} (ha : a ∈ gamma G i) : rcomm a b ∈ gamma G (i + j) := ih j hj (comm_mem ha hb)
  let φ : gamma G i →* G ⧸ N := MonoidHom.mk' (fun a => q (rcomm a b)) fun a a' => by
    change q (rcomm (a.1 * a'.1) b) = _
    rw [comm_mul_left, map_mul, q_cj (val a.2)]
  have cj_mem {a : G} (ha : a ∈ gamma G i) (g : G) : cj a g ∈ gamma G i := by
    simpa [cj] using (gamma_normal i).conj_mem a ha g⁻¹
  have const (a : gamma G i) (g : G) : φ ⟨cj a.1 g, cj_mem a.2 g⟩ = φ a := by
    change q (rcomm (cj a.1 g) b) = q (rcomm a.1 b)
    have t_mem : rcomm b g⁻¹ ∈ gamma G (j + 1) := by
      rw [gamma_succ hj]; exact comm_mem hb (mem_top _)
    have e₁ : rcomm (cj a.1 g) b = cj (rcomm a.1 (cj b g⁻¹)) g := by
      rw [cj_comm]; congr 1; simp [cj, mul_assoc]
    have e₂ : rcomm a.1 (cj b g⁻¹) = rcomm a.1 (rcomm b g⁻¹) * cj (rcomm a.1 b) (rcomm b g⁻¹) := by
      rw [cj_eq b, comm_mul_right]
    have small : rcomm a.1 (rcomm b g⁻¹) ∈ N := ih (j + 1) (by omega) (comm_mem a.2 t_mem)
    have mem : rcomm a.1 (cj b g⁻¹) ∈ gamma G (i + j) :=
      ih j hj (comm_mem a.2 (by simpa [cj] using (gamma_normal j).conj_mem b hb g))
    rw [e₁, q_cj mem, e₂, map_mul, q_one.mpr small, one_mul, q_cj (val a.2)]
  have ker : gamma G (i + 1) ≤ φ.ker.map (gamma G i).subtype := by
    rw [gamma_succ hi]
    refine commutator_le_iff.mpr fun a ha g _ => ?_
    refine ⟨⟨a, ha⟩⁻¹ * ⟨cj a g, cj_mem ha g⟩, ?_, by simp [cj_eq]⟩
    change φ _ = 1
    rw [map_mul, map_inv, const ⟨a, ha⟩ g, inv_mul_cancel]
  intro c hc
  obtain ⟨c, hc', rfl⟩ := ker hc
  exact q_one.mp hc'

/-- grp.nilpotent.commutators-of-series-terms.proof-commutator-map-constant-on-classes.
Induction on `i`, for all `j` at once, with the homomorphism `a ↦ [a, b] γ_{i+j+1}`. -/
theorem commutatorMapConstantOnClasses (G : Type*) [Group G] (i j : ℕ) (hi : 1 ≤ i)
    (hj : 1 ≤ j) : ⁅gamma G i, gamma G j⁆ ≤ gamma G (i + j) := by
  induction i, hi using Nat.le_induction generalizing j with
  | base => rw [gamma_one, commutator_symm, ← gamma_succ hj, add_comm]
  | succ i hi ih =>
    refine commutator_le_iff.mpr fun c hc b hb => ?_
    rw [show i + 1 + j = i + j + 1 by omega]
    exact step hi hj ih hb c hc

end Arche.Lessons.Nilpotent.CommutatorsOfSeriesTerms
