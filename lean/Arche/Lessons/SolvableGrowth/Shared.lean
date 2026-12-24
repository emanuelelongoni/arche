import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Schreier
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
Growth of groups: the elements of length at most `n`, polynomial and exponential growth, and
virtually nilpotent groups.
-/

namespace Arche.Lessons.SolvableGrowth.Shared

variable {G : Type*} [Group G]

/-- `x` or its inverse belongs to `S`. -/
def Letter (S : Set G) (x : G) : Prop := x ∈ S ∨ x⁻¹ ∈ S

lemma Letter.inv {S : Set G} {x : G} (h : Letter S x) : Letter S x⁻¹ :=
  h.elim (fun h => Or.inr (by rwa [inv_inv])) Or.inl

/-- The elements of length at most `n`: products of at most `n` elements that belong to `S` or
have their inverse in `S`. -/
def ball (S : Set G) (n : ℕ) : Set G :=
  {g | ∃ w : List G, (∀ x ∈ w, Letter S x) ∧ w.length ≤ n ∧ w.prod = g}

/-- `G` has polynomial growth with respect to `S`. -/
def Polynomial (S : Set G) : Prop :=
  ∃ C d : ℕ, ∀ n, 1 ≤ n → (ball S n).ncard ≤ C * n ^ d

/-- `G` has exponential growth with respect to `S`. -/
def Exponential (S : Set G) : Prop :=
  ∃ a : ℝ, 1 < a ∧ ∀ n, 1 ≤ n → a ^ n ≤ (ball S n).ncard

/-- A group is virtually nilpotent if it has a nilpotent subgroup of finite index. -/
def VirtuallyNilpotent (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

lemma ball_mono (S : Set G) {m n : ℕ} (h : m ≤ n) : ball S m ⊆ ball S n :=
  fun _ ⟨w, h1, h2, h3⟩ => ⟨w, h1, h2.trans h, h3⟩

lemma one_mem_ball (S : Set G) (n : ℕ) : 1 ∈ ball S n := ⟨[], by simp, by simp, rfl⟩

lemma letter_mem_ball {S : Set G} {x : G} (h : Letter S x) : x ∈ ball S 1 :=
  ⟨[x], by simpa using h, by simp, by simp⟩

lemma mul_mem_ball {S : Set G} {m n : ℕ} {x y : G} (hx : x ∈ ball S m) (hy : y ∈ ball S n) :
    x * y ∈ ball S (m + n) := by
  obtain ⟨u, h1, h2, rfl⟩ := hx
  obtain ⟨v, h3, h4, rfl⟩ := hy
  refine ⟨u ++ v, fun x hx => ?_, by rw [List.length_append]; omega, by simp⟩
  exact (List.mem_append.1 hx).elim (h1 x) (h3 x)

lemma inv_mem_ball {S : Set G} {n : ℕ} {x : G} (hx : x ∈ ball S n) : x⁻¹ ∈ ball S n := by
  obtain ⟨u, h1, h2, rfl⟩ := hx
  refine ⟨(u.map (·⁻¹)).reverse, fun x hx => ?_, by simpa using h2, (List.prod_inv_reverse u).symm⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
  exact (h1 y hy).inv

lemma ball_finite {S : Set G} (hS : S.Finite) (n : ℕ) : (ball S n).Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton (1 : G)).subset ?_
    rintro _ ⟨w, -, h, rfl⟩
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]; rfl
  | succ n ih =>
    have hL : {x | Letter S x}.Finite := hS.union (hS.preimage inv_injective.injOn)
    refine ((Set.finite_singleton (1 : G)).union (Set.Finite.mul hL ih)).subset ?_
    rintro _ ⟨w, h1, h2, rfl⟩
    cases w with
    | nil => exact Or.inl rfl
    | cons x w =>
      refine Or.inr ⟨x, h1 x (by simp), w.prod, ⟨w, fun y hy => h1 y (by simp [hy]), ?_, rfl⟩, ?_⟩
      · simpa using h2
      · simp

/-- Every element has a length, if `S` generates the group. -/
lemma exists_mem_ball {S : Set G} {x : G} (hx : x ∈ Subgroup.closure S) : ∃ n, x ∈ ball S n := by
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact ⟨1, letter_mem_ball (Or.inl hx)⟩
  | one => exact ⟨0, one_mem_ball _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨_, mul_mem_ball hm hn⟩
  | inv x _ hx => obtain ⟨n, hn⟩ := hx; exact ⟨n, inv_mem_ball hn⟩

lemma exists_list {S : Set G} {x : G} (hx : x ∈ Subgroup.closure S) :
    ∃ w : List G, (∀ y ∈ w, Letter S y) ∧ w.prod = x := by
  obtain ⟨n, w, h1, -, h2⟩ := exists_mem_ball hx
  exact ⟨w, h1, h2⟩

/-- Lengths for two sets differ at most by a constant factor. -/
lemma exists_factor {S T : Set G} (hT : T.Finite) (h : T ⊆ Subgroup.closure S) :
    ∃ K, 1 ≤ K ∧ ∀ n, ball T n ⊆ ball S (K * n) := by
  have h1 : ∀ x : G, ∃ n, x ∈ T → x ∈ ball S n := fun x => by
    by_cases hx : x ∈ T
    · obtain ⟨n, hn⟩ := exists_mem_ball (h hx); exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose k hk using h1
  obtain ⟨K, hK⟩ := (hT.image k).bddAbove
  refine ⟨K + 1, by omega, fun n => ?_⟩
  rintro _ ⟨w, h2, h3, rfl⟩
  have key : w.prod ∈ ball S ((K + 1) * w.length) := by
    clear h3
    induction w with
    | nil => exact one_mem_ball _ _
    | cons x w ih =>
      have hx : x ∈ ball S (K + 1) := by
        rcases h2 x (by simp) with h | h
        · exact ball_mono S ((hK ⟨x, h, rfl⟩).trans (by omega)) (hk x h)
        · have := inv_mem_ball (ball_mono S ((hK ⟨x⁻¹, h, rfl⟩).trans (Nat.le_succ K)) (hk _ h))
          rwa [inv_inv] at this
      have := mul_mem_ball hx (ih fun y hy => h2 y (by simp [hy]))
      rw [List.prod_cons, List.length_cons]
      exact ball_mono S (by ring_nf; omega) this
  exact ball_mono S (Nat.mul_le_mul_left _ h3) key

/-- It suffices to find exponentially many elements of length at most `K n`. -/
lemma exponential_of {S : Set G} (hS : S.Finite) {a : ℝ} (ha : 1 < a) {K : ℕ} (hK : 1 ≤ K)
    (h : ∀ n, 1 ≤ n → a ^ n ≤ (ball S (K * n)).ncard) : Exponential S := by
  have hmono {m n : ℕ} (h : m ≤ n) : ((ball S m).ncard : ℝ) ≤ (ball S n).ncard := by
    exact_mod_cast Set.ncard_le_ncard (ball_mono S h) (ball_finite hS n)
  -- the ball of radius 1 has two elements
  have h2 : (2 : ℝ) ≤ (ball S 1).ncard := by
    have h1 : 1 < (ball S (K * 1)).ncard := by
      have := h 1 le_rfl
      rw [pow_one] at this; exact_mod_cast ha.trans_le this
    obtain ⟨x, ⟨w, hw, -, hx⟩, hne⟩ := Set.exists_ne_of_one_lt_ncard h1 1
    have : ∃ y, Letter S y ∧ y ≠ 1 := by
      by_contra! hall
      apply hne
      rw [← hx]; exact List.prod_eq_one fun y hy => hall y (hw y hy)
    obtain ⟨y, hy, hy1⟩ := this
    have hsub : ({1, y} : Set G) ⊆ ball S 1 := by
      rintro _ (rfl | rfl)
      · exact one_mem_ball _ _
      · exact letter_mem_ball hy
    have := Set.ncard_le_ncard hsub (ball_finite hS 1)
    rw [Set.ncard_pair hy1.symm] at this
    exact_mod_cast this
  -- a root of `min a 2`
  have hm : 1 < min a 2 := lt_min ha one_lt_two
  set b : ℝ := (min a 2) ^ (((2 * K : ℕ) : ℝ)⁻¹) with hb
  have hbK : b ^ (2 * K) = min a 2 := Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have hb1 : 1 < b := Real.one_lt_rpow hm (by positivity)
  refine ⟨b, hb1, fun n hn => ?_⟩
  by_cases hnK : n < K
  · calc b ^ n ≤ b ^ (2 * K) := pow_le_pow_right₀ hb1.le (by omega)
      _ ≤ 2 := by rw [hbK]; exact min_le_right _ _
      _ ≤ (ball S 1).ncard := h2
      _ ≤ (ball S n).ncard := hmono hn
  · have hq : 1 ≤ n / K := (Nat.one_le_div_iff (by omega)).2 (not_lt.1 hnK)
    have h3 := Nat.div_add_mod n K
    have h4 := Nat.mod_lt n (show K > 0 by omega)
    have h5 : n ≤ 2 * K * (n / K) := by nlinarith
    calc b ^ n ≤ b ^ (2 * K * (n / K)) := pow_le_pow_right₀ hb1.le h5
      _ = (min a 2) ^ (n / K) := by rw [pow_mul, hbK]
      _ ≤ a ^ (n / K) := pow_le_pow_left₀ (by positivity) (min_le_left _ _) _
      _ ≤ (ball S (K * (n / K))).ncard := h _ hq
      _ ≤ (ball S n).ncard := hmono (by omega)

/-- Growth does not depend on the finite generating set. -/
lemma growth_indep {S T : Set G} (hS : S.Finite) (hT : T.Finite)
    (hS' : Subgroup.closure S = ⊤) :
    (Polynomial S → Polynomial T) ∧ (Exponential T → Exponential S) := by
  obtain ⟨K, hK, h⟩ := exists_factor (S := S) hT (by rw [hS']; exact fun _ _ => trivial)
  have hle (n : ℕ) := Set.ncard_le_ncard (h n) (ball_finite hS _)
  constructor
  · rintro ⟨C, d, hC⟩
    refine ⟨C * K ^ d, d, fun n hn => (hle n).trans ((hC _ (Nat.mul_pos hK hn)).trans ?_)⟩
    rw [mul_pow, mul_assoc]
  · rintro ⟨a, ha, hC⟩
    exact exponential_of hS ha hK fun n hn => (hC n hn).trans (by exact_mod_cast hle n)

/-! ### Virtually nilpotent groups -/

/-- Being virtually nilpotent passes to an isomorphic group. -/
lemma VirtuallyNilpotent.equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : VirtuallyNilpotent G) : VirtuallyNilpotent H := by
  obtain ⟨K, hK, hn⟩ := h
  refine ⟨K.map e.toMonoidHom, ⟨?_⟩, ?_⟩
  · rw [Subgroup.index_map_of_bijective e.bijective]; exact hK.index_ne_zero
  · exact Group.nilpotent_of_mulEquiv (e.subgroupMap K)

/-- A group with a virtually nilpotent subgroup of finite index is virtually nilpotent. -/
lemma VirtuallyNilpotent.of_finiteIndex {N : Subgroup G} (hN : N.FiniteIndex)
    (h : VirtuallyNilpotent N) : VirtuallyNilpotent G := by
  obtain ⟨K, hK, hn⟩ := h
  refine ⟨K.map N.subtype, ⟨?_⟩, ?_⟩
  · rw [Subgroup.index_map_subtype]; exact mul_ne_zero hK.index_ne_zero hN.index_ne_zero
  · exact Group.nilpotent_of_mulEquiv (K.equivMapOfInjective N.subtype N.subtype_injective)

end Arche.Lessons.SolvableGrowth.Shared
