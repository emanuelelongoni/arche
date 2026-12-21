import Arche.Lessons.Cosets.SubgroupProducts

set_option autoImplicit false

open Pointwise

namespace Arche.Developments.ProductFormulaSize.Check08

/-!
Certificate for the check `dev.grp.cosets.product-formula.size.check-08`.

Three cases of subgroups `H`, `K` of a finite group `G` with only four numbers known.

1. If `|G| = 24`, `|H| = 8`, `|K| = 6`, `|H ∩ K| = 2`, then `HK = G`.
2. If `|G| = 24`, `|H| = 6`, `|K| = 6`, `|H ∩ K| = 2`, then `HK` is not a subgroup (it has
   18 elements and 18 does not divide 24).
3. In `D₄ = DihedralGroup 4` the subgroups `H = {1, s}`, `K₁ = {1, sr²}`, `K₂ = {1, sr}` all have
   order 2 and `H ∩ Kᵢ` trivial, yet `HK₁ = {1, s, sr², r²}` is a subgroup and
   `HK₂ = {1, s, sr, r}` is not. So `|G| = 8`, `|H| = |K| = 2`, `|H ∩ K| = 1` does not decide.
-/

section General

variable {G : Type} [Group G]

theorem case1 (H K : Subgroup G) (hG : Nat.card G = 24) (hH : Nat.card H = 8)
    (hK : Nat.card K = 6) (hI : Nat.card (H ⊓ K : Subgroup G) = 2) :
    (H : Set G) * (K : Set G) = Set.univ := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  exact (Arche.Lessons.Cosets.SubgroupProducts.factorisationIffCount H K).2 (by rw [hG, hH, hK, hI])

theorem case2 (H K : Subgroup G) (hG : Nat.card G = 24) (hH : Nat.card H = 6)
    (hK : Nat.card K = 6) (hI : Nat.card (H ⊓ K : Subgroup G) = 2) :
    ¬ ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Finite H := inferInstance
  have : Finite K := inferInstance
  have h := (Arche.Lessons.Cosets.SubgroupProducts.productCountByCosets H K).1
  rw [hH, hK, hI] at h
  have h18 : ((H : Set G) * (K : Set G)).ncard = 18 := by omega
  rintro ⟨L, hL⟩
  have hc : Nat.card L = 18 := by
    rw [← h18, ← hL, ← Nat.card_coe_set_eq]
    rfl
  have hd := Subgroup.card_subgroup_dvd_card L
  rw [hc, hG] at hd
  omega

end General

section Dihedral

abbrev D4 := DihedralGroup 4

/-- The subgroup `{1, sr a}`. -/
def pairGroup (a : ZMod 4) : Subgroup D4 where
  carrier := {x | x = 1 ∨ x = DihedralGroup.sr a}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl)
    · simp
    · simp
    · simp
    · left; simp [DihedralGroup.sr_mul_sr]
  inv_mem' := by
    rintro x (rfl | rfl)
    · simp
    · right; simp

def H : Subgroup D4 := pairGroup 0
def K₁ : Subgroup D4 := pairGroup 2
def K₂ : Subgroup D4 := pairGroup 1

theorem mem_pairGroup (a : ZMod 4) (x : D4) :
    x ∈ pairGroup a ↔ x = 1 ∨ x = DihedralGroup.sr a := Iff.rfl

theorem coe_pairGroup (a : ZMod 4) :
    (pairGroup a : Set D4) = {1, DihedralGroup.sr a} := by
  ext x; simp [mem_pairGroup]

theorem card_pairGroup (a : ZMod 4) : Nat.card (pairGroup a) = 2 := by
  have h : (1 : D4) ≠ DihedralGroup.sr a := by decide +revert
  have e : Nat.card (pairGroup a) = Nat.card ((pairGroup a : Subgroup D4) : Set D4) := rfl
  rw [e, coe_pairGroup, Nat.card_coe_set_eq, Set.ncard_pair h]

theorem card_inf (a b : ZMod 4) (hab : a ≠ b) : Nat.card (pairGroup a ⊓ pairGroup b : Subgroup D4) = 1 := by
  have : pairGroup a ⊓ pairGroup b = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, hy⟩
    replace hx := (mem_pairGroup a x).1 hx
    replace hy := (mem_pairGroup b x).1 hy
    rw [Subgroup.mem_bot]
    rcases hx with rfl | rfl
    · rfl
    · rcases hy with h | h
      · exact absurd h (by rw [DihedralGroup.one_def]; intro e; cases e)
      · exact absurd (DihedralGroup.sr.inj h) hab
  rw [this]
  exact Subgroup.card_bot

theorem prod1 : (H : Set D4) * (K₁ : Set D4) =
    {1, DihedralGroup.sr 0, DihedralGroup.sr 2, DihedralGroup.r 2} := by
  unfold H K₁
  rw [coe_pairGroup, coe_pairGroup]
  ext x
  simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by simp⟩
    · exact ⟨_, Or.inr rfl, 1, Or.inl rfl, by simp⟩
    · exact ⟨1, Or.inl rfl, _, Or.inr rfl, by simp⟩
    · exact ⟨_, Or.inr rfl, _, Or.inr rfl, by decide⟩

theorem prod2 : (H : Set D4) * (K₂ : Set D4) =
    {1, DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.r 1} := by
  unfold H K₂
  rw [coe_pairGroup, coe_pairGroup]
  ext x
  simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by simp⟩
    · exact ⟨_, Or.inr rfl, 1, Or.inl rfl, by simp⟩
    · exact ⟨1, Or.inl rfl, _, Or.inr rfl, by simp⟩
    · exact ⟨_, Or.inr rfl, _, Or.inr rfl, by decide⟩

/-- `{1, sr 0, sr 2, r 2}` as a subgroup. -/
def L₁ : Subgroup D4 where
  carrier := {1, DihedralGroup.sr 0, DihedralGroup.sr 2, DihedralGroup.r 2}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> decide

theorem exists1 : ∃ L : Subgroup D4, (L : Set D4) = (H : Set D4) * (K₁ : Set D4) :=
  ⟨L₁, by rw [prod1]; rfl⟩

theorem not_exists2 : ¬ ∃ L : Subgroup D4, (L : Set D4) = (H : Set D4) * (K₂ : Set D4) := by
  rintro ⟨L, hL⟩
  rw [prod2] at hL
  have h1 : DihedralGroup.r 1 ∈ L := by
    have : DihedralGroup.r 1 ∈ (L : Set D4) := by rw [hL]; simp
    exact this
  have h2 : DihedralGroup.r 1 * DihedralGroup.r 1 ∈ L := L.mul_mem h1 h1
  have : DihedralGroup.r 1 * DihedralGroup.r 1 ∈ (L : Set D4) := h2
  rw [hL] at this
  revert this
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

end Dihedral

theorem certificate :
    (∀ (G : Type) [Group G] (H K : Subgroup G), Nat.card G = 24 → Nat.card H = 8 →
        Nat.card K = 6 → Nat.card (H ⊓ K : Subgroup G) = 2 →
        (H : Set G) * (K : Set G) = Set.univ) ∧
    (∀ (G : Type) [Group G] (H K : Subgroup G), Nat.card G = 24 → Nat.card H = 6 →
        Nat.card K = 6 → Nat.card (H ⊓ K : Subgroup G) = 2 →
        ¬ ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G)) ∧
    (Nat.card (DihedralGroup 4) = 8 ∧
      Nat.card (H : Subgroup D4) = 2 ∧ Nat.card (K₁ : Subgroup D4) = 2 ∧
      Nat.card (K₂ : Subgroup D4) = 2 ∧
      Nat.card (H ⊓ K₁ : Subgroup D4) = 1 ∧ Nat.card (H ⊓ K₂ : Subgroup D4) = 1 ∧
      (∃ L : Subgroup (DihedralGroup 4), (L : Set (DihedralGroup 4)) =
        (H : Set (DihedralGroup 4)) * (K₁ : Set (DihedralGroup 4))) ∧
      ¬ (∃ L : Subgroup (DihedralGroup 4), (L : Set (DihedralGroup 4)) =
        (H : Set (DihedralGroup 4)) * (K₂ : Set (DihedralGroup 4))) ∧
      (H : Set D4) * (K₁ : Set D4) =
        {1, DihedralGroup.sr 0, DihedralGroup.sr 2, DihedralGroup.r 2} ∧
      (H : Set D4) * (K₂ : Set D4) =
        {1, DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.r 1}) :=
  ⟨fun G _ H K a b c d => case1 H K a b c d, fun G _ H K a b c d => case2 H K a b c d,
    by simpa using DihedralGroup.nat_card (n := 4),
    card_pairGroup 0, card_pairGroup 2, card_pairGroup 1,
    card_inf 0 2 (by decide), card_inf 0 1 (by decide),
    exists1, not_exists2, prod1, prod2⟩

end Arche.Developments.ProductFormulaSize.Check08
