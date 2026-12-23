import Arche.Lessons.PermutationGroups.SharedB
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The affine group over the field with two elements (`x.grp.permutation-groups.binary-cube`)
-/
namespace Arche.Lessons.PermutationGroups.BinaryCube
open MulAction SharedB Matrix

/-- The space `V = 𝔽₂^m`. -/
abbrev V (m : ℕ) := Fin m → ZMod 2

variable {m : ℕ}

/-- The group of all maps `v ↦ M v + b` with an invertible matrix `M`. -/
def Aff (m : ℕ) : Subgroup (Equiv.Perm (V m)) where
  carrier := {σ | ∃ (M : GL (Fin m) (ZMod 2)) (b : V m), ∀ v, σ v = M.1 *ᵥ v + b}
  one_mem' := ⟨1, 0, fun v => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨M, b, h⟩ ⟨M', b', h'⟩
    refine ⟨M * M', M.1 *ᵥ b' + b, fun v => ?_⟩
    rw [Equiv.Perm.mul_apply, h', h, mulVec_add, mulVec_mulVec, add_assoc]; rfl
  inv_mem' := by
    rintro σ ⟨M, b, h⟩
    refine ⟨M⁻¹, -(M⁻¹.1 *ᵥ b), fun v => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, h, mulVec_add, mulVec_neg, mulVec_mulVec, mulVec_mulVec,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec, one_mulVec]
    abel

lemma double (v : V m) : v + v = 0 := by
  ext i; exact CharTwo.add_self_eq_zero (v i)

lemma sub_add (v w : V m) : v - w = v + w := by
  rw [sub_eq_iff_eq_add, add_assoc, double, add_zero]

/-- Over `𝔽₂` two different nonzero vectors are linearly independent. -/
lemma independent {u v : V m} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    LinearIndependent (ZMod 2) ![u, v] := by
  have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [LinearIndependent.pair_iff]
  intro s t h
  rcases two s with rfl | rfl <;> rcases two t with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact absurd (by simpa using h) hv
  · exact absurd (by simpa using h) hu
  · rw [one_smul, one_smul, ← sub_add, sub_eq_zero] at h
    exact absurd h huv

/-- Two independent families are completed to bases, and some invertible matrix carries the first
to the second. -/
lemma exists_matrix {a b : Fin 2 → V m} (ha : LinearIndependent (ZMod 2) a)
    (hb : LinearIndependent (ZMod 2) b) : ∃ M : GL (Fin m) (ZMod 2), ∀ i, M.1 *ᵥ a i = b i := by
  classical
  let A := Module.Basis.sumExtend ha
  let B := Module.Basis.sumExtend hb
  have := Module.Finite.finite_basis A
  have := Module.Finite.finite_basis B
  have := Finite.sum_right (Fin 2) (β := Module.Basis.sumExtendIndex ha)
  have := Finite.sum_right (Fin 2) (β := Module.Basis.sumExtendIndex hb)
  have c : Nat.card (Module.Basis.sumExtendIndex ha) =
      Nat.card (Module.Basis.sumExtendIndex hb) := by
    have h := (Module.finrank_eq_nat_card_basis A).symm.trans (Module.finrank_eq_nat_card_basis B)
    rw [Nat.card_sum, Nat.card_sum] at h
    omega
  let e := A.equiv B (Equiv.sumCongr (Equiv.refl _) (Classical.choice (Finite.card_eq.mp c)))
  refine ⟨⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩,
    fun i => ?_⟩
  · rw [← LinearMap.toMatrix'_mul]
    exact (congrArg _ (LinearMap.ext fun v => e.apply_symm_apply v)).trans LinearMap.toMatrix'_one
  · rw [← LinearMap.toMatrix'_mul]
    exact (congrArg _ (LinearMap.ext fun v => e.symm_apply_apply v)).trans LinearMap.toMatrix'_one
  · change LinearMap.toMatrix' e.toLinearMap *ᵥ a i = b i
    rw [LinearMap.toMatrix'_mulVec]
    have hA : A (Sum.inl i) = a i := by
      simp only [A, Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.extend_apply_self]; rfl
    have hB : B (Sum.inl i) = b i := by
      simp only [B, Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.extend_apply_self]; rfl
    rw [← hA, ← hB]
    exact A.equiv_apply _ _ _

/-- The element `v ↦ M v + b`. -/
def mk (M : GL (Fin m) (ZMod 2)) (b : V m) : Aff m :=
  ⟨⟨fun v => M.1 *ᵥ v + b, fun v => M⁻¹.1 *ᵥ (v - b),
    fun v => by dsimp only; rw [add_sub_cancel_right, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mulVec],
    fun v => by dsimp only; rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec,
      sub_add_cancel]⟩, M, b, fun _ => rfl⟩

lemma mk_smul (M : GL (Fin m) (ZMod 2)) (b v : V m) : mk M b • v = M.1 *ᵥ v + b := rfl

/-- Step 1. -/
lemma step1 : IsMultiplyPretransitive (Aff m) (V m) 3 := by
  rw [lists_iff]
  intro x y hx hy
  have ind (z : Fin 3 → V m) (hz : z.Injective) :
      LinearIndependent (ZMod 2) ![z 1 - z 0, z 2 - z 0] :=
    independent (sub_ne_zero.mpr (hz.ne (by decide))) (sub_ne_zero.mpr (hz.ne (by decide)))
      (fun e => hz.ne (by decide : (1 : Fin 3) ≠ 2) (sub_left_injective e))
  obtain ⟨M, hM⟩ := exists_matrix (ind x hx) (ind y hy)
  have h1 : M.1 *ᵥ (x 1 - x 0) = y 1 - y 0 := hM 0
  have h2 : M.1 *ᵥ (x 2 - x 0) = y 2 - y 0 := hM 1
  -- the map `v ↦ M (v - x₀) + y₀`
  have form (v : V m) : mk M (y 0 - M.1 *ᵥ x 0) • v = M.1 *ᵥ (v - x 0) + y 0 := by
    rw [mk_smul, mulVec_sub]; abel
  refine ⟨mk M (y 0 - M.1 *ᵥ x 0), fun i => ?_⟩
  rw [form]
  fin_cases i
  · change M.1 *ᵥ (x 0 - x 0) + y 0 = y 0
    rw [sub_self, mulVec_zero, zero_add]
  · change M.1 *ᵥ (x 1 - x 0) + y 0 = y 1
    rw [h1, sub_add_cancel]
  · change M.1 *ᵥ (x 2 - x 0) + y 0 = y 2
    rw [h2, sub_add_cancel]

lemma card_V : Nat.card (V m) = 2 ^ m := by simp

/-- The sum of four images is the image of the sum under `M`, because `4 b = 0`. -/
lemma sum_four (g : Aff m) : ∃ M : GL (Fin m) (ZMod 2), ∀ a b c d : V m,
    g • a + g • b + g • c + g • d = M.1 *ᵥ (a + b + c + d) := by
  obtain ⟨σ, M, t, h⟩ := g
  refine ⟨M, fun a b c d => ?_⟩
  change σ a + σ b + σ c + σ d = _
  rw [h, h, h, h, mulVec_add, mulVec_add, mulVec_add]
  calc _ = M.1 *ᵥ a + M.1 *ᵥ b + M.1 *ᵥ c + M.1 *ᵥ d + ((t + t) + (t + t)) := by abel
    _ = _ := by rw [double, add_zero]

/-- Step 2. -/
lemma step2 (hm : 2 ≤ m) : IsMultiplyPretransitive (Aff m) (V m) 4 ↔ m = 2 := by
  constructor
  · intro h
    by_contra hne
    have big : 8 ≤ Nat.card (V m) := by
      rw [card_V]
      exact (by norm_num : 8 = 2 ^ 3).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    -- three different points
    obtain ⟨f⟩ : Nonempty (Fin 3 ↪ V m) := by
      rw [Function.Embedding.nonempty_iff_card_le, ← Nat.card_eq_fintype_card (α := V m),
        Fintype.card_fin]; omega
    obtain ⟨x, y, z, hxy, hxz, hyz⟩ : ∃ x y z : V m, x ≠ y ∧ x ≠ z ∧ y ≠ z :=
      ⟨f 0, f 1, f 2, f.injective.ne (by decide), f.injective.ne (by decide),
        f.injective.ne (by decide)⟩
    have sum : x + y + z + (x + y + z) = 0 := double _
    -- `w = x + y + z` is a fourth point
    have hxw : x ≠ x + y + z := fun e => hyz (by
      rw [add_assoc, left_eq_add, ← sub_add, sub_eq_zero] at e; exact e)
    have hyw : y ≠ x + y + z := fun e => hxz (by
      rw [add_comm x y, add_assoc, left_eq_add, ← sub_add, sub_eq_zero] at e; exact e)
    have hzw : z ≠ x + y + z := fun e => hxy (by
      rw [right_eq_add, ← sub_add, sub_eq_zero] at e; exact e)
    -- and there is a fifth one
    obtain ⟨w', hw'⟩ : ∃ w', w' ∉ ({x, y, z, x + y + z} : Finset (V m)) := by
      by_contra hall
      push Not at hall
      have h1 := Finset.card_le_card (fun v _ => hall v : Finset.univ ⊆ _)
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
      have := h1.trans Finset.card_le_four
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    obtain ⟨g, hg⟩ := lists_iff.mp h _ _ (injective_four hxy hxz hxw hyz hyw hzw)
      (injective_four hxy hxz (Ne.symm hw'.1) hyz (Ne.symm hw'.2.1) (Ne.symm hw'.2.2.1))
    have g0 : g • x = x := hg 0
    have g1 : g • y = y := hg 1
    have g2 : g • z = z := hg 2
    have g3 : g • (x + y + z) = w' := hg 3
    obtain ⟨M, hM⟩ := sum_four g
    have e := hM x y z (x + y + z)
    rw [sum, mulVec_zero, g0, g1, g2, g3, ← sub_add, sub_eq_zero] at e
    exact hw'.2.2.2 e.symm
  · rintro rfl
    have c4 : Nat.card (V 2) = 4 := by rw [card_V]; norm_num
    rw [lists_iff]
    intro x y hx hy
    -- the first three points go where they should
    obtain ⟨g, hg⟩ := lists_iff.mp (step1 (m := 2)) (fun i => x i.castSucc) (fun i => y i.castSucc)
      (hx.comp (Fin.castSucc_injective 3)) (hy.comp (Fin.castSucc_injective 3))
    refine ⟨g, fun i => ?_⟩
    induction i using Fin.lastCases with
    | cast i => exact hg i
    | last =>
      -- and the fourth goes to the remaining one
      have sur : Function.Surjective y :=
        ((Fintype.bijective_iff_injective_and_card y).mpr ⟨hy, by
          rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, c4]⟩).2
      obtain ⟨j, hj⟩ := sur (g • x (Fin.last 3))
      induction j using Fin.lastCases with
      | last => exact hj.symm
      | cast j =>
        rw [← hg j] at hj
        exact absurd (hx (MulAction.injective g hj)) (Fin.castSucc_lt_last j).ne

/-- The translations `v ↦ v + b`. -/
def T (m : ℕ) : Subgroup (Aff m) where
  carrier := {g | ∃ b : V m, ∀ v, g • v = v + b}
  one_mem' := ⟨0, fun v => by rw [one_smul, add_zero]⟩
  mul_mem' := by
    rintro g h ⟨b, hb⟩ ⟨c, hc⟩
    exact ⟨c + b, fun v => by rw [mul_smul, hc, hb, add_assoc]⟩
  inv_mem' := by
    rintro g ⟨b, hb⟩
    exact ⟨-b, fun v => by rw [inv_smul_eq_iff, hb, neg_add_cancel_right]⟩

/-- Step 3. The translations form a regular normal subgroup, an elementary abelian `2`-group. -/
lemma step3 : (T m).Normal ∧ Regular (T m) (V m) ∧ (∀ a b : T m, a * b = b * a) ∧
    ∀ a : T m, a ^ 2 = 1 := by
  have reg : Regular (T m) (V m) := by
    intro v w
    refine ⟨⟨mk 1 (w - v), w - v, fun u => by rw [mk_smul, Units.val_one, one_mulVec]⟩, ?_, ?_⟩
    · change mk 1 (w - v) • v = w
      rw [mk_smul, Units.val_one, one_mulVec, add_sub_cancel]
    · rintro ⟨g, b, hb⟩ (h : g • v = w)
      rw [hb] at h
      apply Subtype.ext
      apply Subtype.ext
      ext1 u
      change g • u = mk 1 (w - v) • u
      rw [hb, mk_smul, Units.val_one, one_mulVec, ← h, add_sub_cancel_left]
  have ext {a b : T m} (h : ∀ v : V m, a • v = b • v) : a = b :=
    (reg 0 (b • 0)).unique (h 0) rfl
  refine ⟨⟨?_⟩, reg, fun a b => ext fun v => ?_, fun a => ext fun v => ?_⟩
  · rintro n ⟨b, hb⟩ ⟨σ, M, c, hσ⟩
    refine ⟨M.1 *ᵥ b, fun v => ?_⟩
    obtain ⟨u, rfl⟩ := σ.surjective v
    rw [mul_smul, mul_smul]
    have e : (⟨σ, M, c, hσ⟩ : Aff m)⁻¹ • σ u = u := σ.symm_apply_apply u
    rw [e, hb]
    change σ (u + b) = σ u + _
    rw [hσ, hσ, mulVec_add]; abel
  · obtain ⟨a, s, hs⟩ := a
    obtain ⟨b, t, ht⟩ := b
    change (a * b) • v = (b * a) • v
    rw [mul_smul, mul_smul, hs, ht, ht, hs, add_right_comm]
  · obtain ⟨a, s, hs⟩ := a
    rw [one_smul, pow_two]
    change (a * a) • v = v
    rw [mul_smul, hs, hs, add_assoc, double, add_zero]

/-- `x.grp.permutation-groups.binary-cube.solution`, for every `m ≥ 2`. -/
theorem solution (hm : 2 ≤ m) :
    -- (a), with at least three points
    (3 ≤ Nat.card (V m) ∧ IsMultiplyPretransitive (Aff m) (V m) 3) ∧
    -- (b), with at least four points
    (4 ≤ Nat.card (V m) ∧ (IsMultiplyPretransitive (Aff m) (V m) 4 ↔ m = 2)) ∧
    -- (c)
    ((T m).Normal ∧ Regular (T m) (V m) ∧ (∀ a b : T m, a * b = b * a) ∧ (∀ a : T m, a ^ 2 = 1) ∧
      Nat.card (V m) = 2 ^ m) := by
  have four : 4 ≤ Nat.card (V m) := by
    rw [card_V]
    exact (by norm_num : 4 = 2 ^ 2).le.trans (Nat.pow_le_pow_right (by norm_num) hm)
  exact ⟨⟨by omega, step1⟩, ⟨four, step2 hm⟩, step3.1, step3.2.1, step3.2.2.1, step3.2.2.2, card_V⟩
end Arche.Lessons.PermutationGroups.BinaryCube
