import Arche.Lessons.Computation.AksExponents
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
Certificate for `nt.computation.aks-counting`: good exponents give `2 ^ s` different values of the
products of linear factors, and all these values are roots of one equation.
-/

namespace Arche.Lessons.Computation.AksCounting

open Polynomial AksExponents

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] {r : ℕ}

/-- The product `f_T` of the factors `X + a` with `a ∈ T`. -/
noncomputable def f (T : Finset (ZMod p)) : (ZMod p)[X] := ∏ a ∈ T, (X + C a)

/-- The set of the classes modulo `r` that contain an element of `H`. -/
def classes (r : ℕ) (H : Set ℕ) : Set (ZMod r) := (fun m : ℕ => (m : ZMod r)) '' H

/-- Step 1. Every `m ∈ H` is good for every product. -/
theorem step_one {m : ℕ} (hm : 1 ≤ m) {T : Finset (ZMod p)}
    (good : ∀ a ∈ T, Good K r m (X + C a)) : Good K r m (f T) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨hm, fun η _ => by simp [f]⟩
  | insert a T ha ih =>
    rw [f, Finset.prod_insert ha]
    exact good_product (good a (Finset.mem_insert_self _ _))
      (ih fun b hb => good b (Finset.mem_insert_of_mem hb))

/-- Two powers of an element of order `r ≥ 1` are equal exactly for congruent exponents. -/
lemma pow_eq_iff (hr : 1 ≤ r) {ζ : K} (hζ : orderOf ζ = r) (m m' : ℕ) :
    ζ ^ m = ζ ^ m' ↔ (m : ZMod r) = m' := by
  have ne : ζ ≠ 0 := by
    rintro rfl
    have h := pow_orderOf_eq_one (0 : K)
    rw [hζ, zero_pow (by omega)] at h
    exact zero_ne_one h
  have hu : orderOf (Units.mk0 ζ ne) = r := by rw [← orderOf_units, Units.val_mk0, hζ]
  rw [ZMod.natCast_eq_natCast_iff, ← hu, ← pow_eq_pow_iff_modEq, Units.ext_iff]
  simp

/-- Step 2. The elements `ζ ^ m` with `m ∈ H` are exactly `t` elements. -/
theorem step_two (hr : 1 ≤ r) {ζ : K} (hζ : orderOf ζ = r) (H : Set ℕ) :
    ((fun m : ℕ => ζ ^ m) '' H).ncard = (classes r H).ncard := by
  have : NeZero r := ⟨by omega⟩
  have factor : (fun m : ℕ => ζ ^ m) '' H = (fun c : ZMod r => ζ ^ c.val) '' classes r H := by
    rw [classes, Set.image_image]
    refine Set.image_congr fun m _ => ?_
    rw [pow_eq_iff hr hζ, ZMod.natCast_zmod_val]
  rw [factor]
  refine Set.ncard_image_of_injective _ fun c c' h => ?_
  simpa using (pow_eq_iff hr hζ _ _).1 h

/-- A nonzero polynomial of degree less than `t` does not vanish at all `ζ ^ m`, `m ∈ H`. -/
lemma few_roots (hr : 1 ≤ r) {ζ : K} (hζ : orderOf ζ = r) {H : Set ℕ} {g : (ZMod p)[X]}
    (hg : g ≠ 0) (deg : g.natDegree < (classes r H).ncard) :
    ¬ ∀ m ∈ H, aeval (ζ ^ m) g = 0 := by
  intro vanish
  have sub : (fun m : ℕ => ζ ^ m) '' H ⊆ g.rootSet K := by
    rintro _ ⟨m, hm, rfl⟩
    exact (mem_rootSet_of_ne hg).2 (vanish m hm)
  have h1 := Set.ncard_le_ncard sub (rootSet_finite g K)
  have h2 := ncard_rootSet_le g K
  rw [step_two hr hζ] at h1
  omega

lemma f_monic (T : Finset (ZMod p)) : (f T).Monic := monic_prod_of_monic _ _ fun a _ => monic_X_add_C a

lemma f_degree (T : Finset (ZMod p)) : (f T).natDegree = T.card := by
  rw [f, natDegree_prod_of_monic _ _ fun a _ => monic_X_add_C a]
  simp

/-- The roots of `f_T` in `ZMod p` are the elements `-a` with `a ∈ T`. -/
lemma f_root (T : Finset (ZMod p)) (a : ZMod p) : (f T).eval (-a) = 0 ↔ a ∈ T := by
  rw [f, eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨b, hb, h⟩
    simp only [eval_add, eval_X, eval_C] at h
    rwa [← neg_add_eq_zero.1 h] at hb
  · exact fun h => ⟨a, h, by simp⟩

lemma f_injective {T U : Finset (ZMod p)} (h : f T = f U) : T = U := by
  ext a
  rw [← f_root T, h, f_root]

section

variable {ζ : K} {H : Set ℕ} {A : Finset (ZMod p)}

/-- Step 3. Different subsets give different values. -/
theorem step_three (hr : 1 ≤ r) (hζ : orderOf ζ = r) (pos : ∀ m ∈ H, 1 ≤ m)
    (hs : A.card < (classes r H).ncard) (good : ∀ m ∈ H, ∀ a ∈ A, Good K r m (X + C a))
    {T U : Finset (ZMod p)} (hT : T ⊆ A) (hU : U ⊆ A) (hTU : T ≠ U) :
    aeval ζ (f T) ≠ aeval ζ (f U) := by
  intro heq
  have root : ζ ^ r = 1 := hζ ▸ pow_orderOf_eq_one ζ
  have deg : (f T - f U).natDegree < (classes r H).ncard := by
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_) <;> rw [f_degree]
    · exact (Finset.card_le_card hT).trans_lt hs
    · exact (Finset.card_le_card hU).trans_lt hs
  refine few_roots hr hζ (sub_ne_zero.2 fun h => hTU (f_injective h)) deg fun m hm => ?_
  rw [map_sub, ← (step_one (pos m hm) fun a ha => good m hm a (hT ha)).2 ζ root,
    ← (step_one (pos m hm) fun a ha => good m hm a (hU ha)).2 ζ root, heq, sub_self]

/-- Step 4. No value is `0`. -/
theorem step_four (hr : 1 ≤ r) (hζ : orderOf ζ = r) (pos : ∀ m ∈ H, 1 ≤ m)
    (hs : A.card < (classes r H).ncard) (good : ∀ m ∈ H, ∀ a ∈ A, Good K r m (X + C a))
    {T : Finset (ZMod p)} (hT : T ⊆ A) : aeval ζ (f T) ≠ 0 := by
  intro hzero
  have root : ζ ^ r = 1 := hζ ▸ pow_orderOf_eq_one ζ
  have deg : (f T).natDegree < (classes r H).ncard := by
    rw [f_degree]; exact (Finset.card_le_card hT).trans_lt hs
  refine few_roots hr hζ (f_monic T).ne_zero deg fun m hm => ?_
  rw [← (step_one (pos m hm) fun a ha => good m hm a (hT ha)).2 ζ root, hzero,
    zero_pow (by have := pos m hm; omega)]

/-- The number of the values is `2 ^ s`. -/
lemma values_card [DecidableEq K] (hr : 1 ≤ r) (hζ : orderOf ζ = r) (pos : ∀ m ∈ H, 1 ≤ m)
    (hs : A.card < (classes r H).ncard) (good : ∀ m ∈ H, ∀ a ∈ A, Good K r m (X + C a)) :
    (A.powerset.image fun T => aeval ζ (f T)).card = 2 ^ A.card := by
  rw [Finset.card_image_of_injOn, Finset.card_powerset]
  intro T hT U hU h
  by_contra hTU
  exact step_three hr hζ pos hs good (Finset.mem_powerset.1 hT) (Finset.mem_powerset.1 hU) hTU h

/-- Step 5. The equation that all values solve. -/
theorem step_five (hr : 1 ≤ r) (hζ : orderOf ζ = r) (pos : ∀ m ∈ H, 1 ≤ m)
    (hs : A.card < (classes r H).ncard) (good : ∀ m ∈ H, ∀ a ∈ A, Good K r m (X + C a))
    {m₁ m₂ : ℕ} (h₁ : m₁ ∈ H) (h₂ : m₂ ∈ H) (hlt : m₂ < m₁) (hmod : m₁ ≡ m₂ [MOD r]) :
    2 ^ A.card < m₁ := by
  classical
  have root : ζ ^ r = 1 := hζ ▸ pow_orderOf_eq_one ζ
  have powers : ζ ^ m₁ = ζ ^ m₂ :=
    (pow_eq_iff hr hζ _ _).2 ((ZMod.natCast_eq_natCast_iff _ _ _).2 hmod)
  have degree : (X ^ m₁ - X ^ m₂ : K[X]).natDegree = m₁ := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hlt]
  have nonzero : (X ^ m₁ - X ^ m₂ : K[X]) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at degree
    omega
  have new : (0 : K) ∉ A.powerset.image fun T => aeval ζ (f T) := by
    intro h
    obtain ⟨T, hT, h0⟩ := Finset.mem_image.1 h
    exact step_four hr hζ pos hs good (Finset.mem_powerset.1 hT) h0
  have sub : insert (0 : K) (A.powerset.image fun T => aeval ζ (f T)) ⊆
      (X ^ m₁ - X ^ m₂ : K[X]).roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots nonzero, IsRoot.def, eval_sub, eval_pow, eval_pow, eval_X]
    rcases Finset.mem_insert.1 hy with rfl | hy
    · have := pos m₂ h₂
      rw [zero_pow (by omega), zero_pow (by omega), sub_self]
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hy
      have hT := Finset.mem_powerset.1 hT
      rw [(step_one (pos _ h₁) fun a ha => good _ h₁ a (hT ha)).2 ζ root,
        (step_one (pos _ h₂) fun a ha => good _ h₂ a (hT ha)).2 ζ root, powers, sub_self]
  have count := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem new, values_card hr hζ pos hs good] at count
  have := (Multiset.toFinset_card_le _).trans (card_roots' (X ^ m₁ - X ^ m₂ : K[X]))
  omega

end

/-- `nt.computation.aks-counting.proof`: both parts. -/
theorem aks_counting (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra (ZMod p) K]
    (r : ℕ) (hr : 1 ≤ r) (ζ : K) (hζ : orderOf ζ = r) (H : Set ℕ) (pos : ∀ m ∈ H, 1 ≤ m)
    (A : Finset (ZMod p)) (hs : A.card < (classes r H).ncard)
    (good : ∀ m ∈ H, ∀ a ∈ A, Good K r m (X + C a)) :
    ((∀ T ⊆ A, ∀ U ⊆ A, T ≠ U → aeval ζ (f T) ≠ aeval ζ (f U)) ∧
      (∀ T ⊆ A, aeval ζ (f T) ≠ 0) ∧
      ((fun T => aeval ζ (f T)) '' {T | T ⊆ A}).ncard = 2 ^ A.card) ∧
    ∀ m₁ ∈ H, ∀ m₂ ∈ H, m₂ < m₁ → m₁ ≡ m₂ [MOD r] → 2 ^ A.card < m₁ := by
  classical
  refine ⟨⟨fun T hT U hU => step_three hr hζ pos hs good hT hU,
    fun T hT => step_four hr hζ pos hs good hT, ?_⟩,
    fun _ h₁ _ h₂ => step_five hr hζ pos hs good h₁ h₂⟩
  rw [← values_card hr hζ pos hs good, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp

end Arche.Lessons.Computation.AksCounting
