import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Arche.Lessons.ExactSequences.LongExact

/-!
# The Koszul complex

A chain is a function on the sets `I ⊆ {1, …, n}` whose size satisfies a predicate `P`.
For `P c = (c = p)` this is the module `K_p`, the sum of copies of `M` indexed by the sets of size
`p`. For `P c = (c + 1 = p)` it is `K_{p-1}`, which is `0` for `p = 0`. So the three rows of the
long exact sequence need no separate treatment of the lowest degree.
-/

namespace Arche.Lessons.Homological.Koszul

open Function Finset

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Families of elements of `M`, indexed by the subsets of `Fin n` whose size satisfies `P`. -/
abbrev Chain (n : ℕ) (P : ℕ → Prop) (M : Type*) := {I : Finset (Fin n) // P I.card} → M

/-- The module `K_p`. -/
abbrev K (n p : ℕ) (M : Type*) := Chain n (fun c => c = p) M

/-- The sign `(-1)^{j-1}`, where `i` becomes the `j`-th element of `J ∪ {i}`. -/
def sign (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) (J : Finset (Fin n)) : R :=
  (-1) ^ (J.filter (· < i)).card

variable {n : ℕ}

/-- The boundary map in coordinates. -/
def d (x : Fin n → R) (P Q : ℕ → Prop) (h : ∀ c, Q c → P (c + 1)) :
    Chain n P M →ₗ[R] Chain n Q M where
  toFun c J := ∑ i, if hi : i ∈ J.1 then 0 else
    (sign R i J.1 * x i) • c ⟨insert i J.1, by rw [card_insert_of_notMem hi]; exact h _ J.2⟩
  map_add' a b := by
    ext J
    simp only [Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  map_smul' r a := by
    ext J
    simp only [Pi.smul_apply, smul_sum, RingHom.id_apply]
    refine sum_congr rfl fun i _ => ?_
    split_ifs
    · simp
    · exact smul_comm _ _ _

lemma d_apply (x : Fin n → R) (P Q : ℕ → Prop) (h : ∀ c, Q c → P (c + 1)) (c : Chain n P M)
    (J : {I : Finset (Fin n) // Q I.card}) :
    d x P Q h c J = ∑ i, if hi : i ∈ J.1 then 0 else
      (sign R i J.1 * x i) • c ⟨insert i J.1, by rw [card_insert_of_notMem hi]; exact h _ J.2⟩ :=
  rfl

/-- The boundary map `K_{p+1} → K_p`. -/
abbrev boundary (x : Fin n → R) (p : ℕ) (M : Type*) [AddCommGroup M] [Module R M] :
    K n (p + 1) M →ₗ[R] K n p M :=
  d x (fun c => c = p + 1) (fun c => c = p) (fun _ h => by rw [h])

/-- The element `m e_I`. -/
def e {P : ℕ → Prop} (m : M) (I : {I : Finset (Fin n) // P I.card}) : Chain n P M :=
  Pi.single I m

/-- The formula of the statement: `∂(m e_I)` is the sum of the `(-1)^{j-1} x_{i_j} m e_{I∖{i_j}}`.
Here `j - 1` is the number of elements of `I` below `i_j`. -/
theorem boundary_e (x : Fin n → R) (p : ℕ) (m : M) (I : {I : Finset (Fin n) // I.card = p + 1}) :
    boundary x p M (e m I) = ∑ i ∈ I.1.attach,
      e (((-1) ^ (I.1.filter (· < i.1)).card * x i.1) • m)
        ⟨I.1.erase i.1, by rw [card_erase_of_mem i.2, I.2]; rfl⟩ := by
  ext J
  rw [d_apply, Finset.sum_apply]
  have key : ∀ i : Fin n, (if hi : i ∈ J.1 then (0 : M) else (sign R i J.1 * x i) •
      (e m I : K n (p + 1) M) ⟨insert i J.1, by rw [card_insert_of_notMem hi, J.2]⟩) =
      if i ∈ I.1 ∧ J.1 = I.1.erase i then
        ((-1) ^ (I.1.filter (· < i)).card * x i) • m else 0 := by
    intro i
    by_cases hi : i ∈ J.1
    · rw [dite_eq_left hi, ite_eq_right]
      rintro ⟨-, h⟩
      rw [h] at hi
      simp at hi
    · rw [dite_eq_right hi]
      by_cases h : insert i J.1 = I.1
      · have hJ : J.1 = I.1.erase i := by rw [← h, erase_insert hi]
        rw [ite_eq_left ⟨by rw [← h]; exact mem_insert_self _ _, hJ⟩]
        have hs : sign R i J.1 = (-1) ^ (I.1.filter (· < i)).card := by
          rw [sign, ← h, filter_insert, ite_eq_right (lt_irrefl i)]
        rw [hs, e, Pi.single_apply, ite_eq_left (Subtype.ext h)]
      · rw [ite_eq_right, e, Pi.single_apply, ite_eq_right (fun q => h (congrArg Subtype.val q)), smul_zero]
        rintro ⟨hiI, hJ⟩
        exact h (by rw [hJ, insert_erase hiI])
  rw [sum_congr rfl fun i _ => key i]
  have : ∀ i : I.1, (e (((-1) ^ (I.1.filter (· < i.1)).card * x i.1) • m)
        ⟨I.1.erase i.1, by rw [card_erase_of_mem i.2, I.2]; rfl⟩ : K n p M) J =
      if i.1 ∈ I.1 ∧ J.1 = I.1.erase i.1 then
        ((-1) ^ (I.1.filter (· < i.1)).card * x i.1) • m else 0 := by
    intro i
    rw [e, Pi.single_apply]
    exact if_congr ⟨fun h => ⟨i.2, congrArg Subtype.val h⟩, fun h => Subtype.ext h.2⟩ rfl rfl
  rw [sum_congr rfl fun i _ => this i,
    sum_attach I.1 (fun i => if i ∈ I.1 ∧ J.1 = I.1.erase i then
        ((-1 : R) ^ (I.1.filter (· < i)).card * x i) • m else 0)]
  exact (sum_subset (subset_univ _) fun i _ hi => ite_eq_right fun h => hi h.1).symm

/-! ### Step 1. The complex -/

lemma sign_insert (i j : Fin n) (J : Finset (Fin n)) (hi : i ∉ J) :
    sign R j (insert i J) = (if i < j then -1 else 1) * sign R j J := by
  unfold sign
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hi]), pow_succ]; ring
  · rw [one_mul]

/-- Step 1. The two ways to remove two elements have opposite signs. -/
theorem d_d (x : Fin n → R) (P Q S : ℕ → Prop) (h : ∀ c, Q c → P (c + 1))
    (h' : ∀ c, S c → Q (c + 1)) (c : Chain n P M) : d x Q S h' (d x P Q h c) = 0 := by
  ext J
  let T : Fin n × Fin n → M := fun p =>
    if hp : p.1 ∉ J.1 ∧ p.2 ∉ insert p.1 J.1 then
      ((sign R p.1 J.1 * x p.1) * (sign R p.2 (insert p.1 J.1) * x p.2)) •
        c ⟨insert p.2 (insert p.1 J.1), by
          rw [card_insert_of_notMem hp.2, card_insert_of_notMem hp.1]; exact h _ (h' _ J.2)⟩
    else 0
  have expand : d x Q S h' (d x P Q h c) J = ∑ p : Fin n × Fin n, T p := by
    rw [d_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ J.1
    · rw [dite_eq_left hi]
      exact (sum_eq_zero fun j _ => dite_eq_right fun q => q.1 hi).symm
    · rw [dite_eq_right hi, d_apply, smul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ insert i J.1
      · rw [dite_eq_left hj, smul_zero]
        exact (show T (i, j) = 0 from dite_eq_right fun q => q.2 hj).symm
      · rw [dite_eq_right hj, smul_smul]
        have e₁ : T (i, j) = _ := dite_eq_left ⟨hi, hj⟩
        exact e₁.symm
  rw [expand]
  refine sum_involution (fun p _ => p.swap) ?_ ?_ (fun _ _ => mem_univ _) (fun _ _ => rfl)
  · rintro ⟨i, j⟩ -
    by_cases hp : i ∉ J.1 ∧ j ∉ insert i J.1
    · have hij : i ≠ j := by rintro rfl; exact hp.2 (mem_insert_self _ _)
      have hj : j ∉ J.1 := fun q => hp.2 (mem_insert_of_mem q)
      have hp' : j ∉ J.1 ∧ i ∉ insert j J.1 := ⟨hj, by simp [hij, hp.1]⟩
      have e₁ : T (i, j) = _ := dite_eq_left hp
      have e₂ : T (j, i) = _ := dite_eq_left hp'
      change T (i, j) + T (j, i) = 0
      rw [e₁, e₂]
      have same : (⟨insert i (insert j J.1), by
          rw [card_insert_of_notMem hp'.2, card_insert_of_notMem hp'.1]; exact h _ (h' _ J.2)⟩ :
          {I : Finset (Fin n) // P I.card}) = ⟨insert j (insert i J.1), by
          rw [card_insert_of_notMem hp.2, card_insert_of_notMem hp.1]; exact h _ (h' _ J.2)⟩ :=
        Subtype.ext (Finset.insert_comm _ _ _)
      simp only [same]
      rw [← add_smul, sign_insert i j _ hp.1, sign_insert j i _ hj]
      convert zero_smul R _ using 2
      rcases lt_or_gt_of_ne hij with q | q
      · rw [ite_eq_left q, ite_eq_right q.asymm]; ring
      · rw [ite_eq_right q.asymm, ite_eq_left q]; ring
    · have hp' : ¬ (j ∉ J.1 ∧ i ∉ insert j J.1) := by
        simp only [mem_insert, not_or, not_and, not_not] at hp ⊢
        tauto
      have e₁ : T (i, j) = 0 := dite_eq_right hp
      have e₂ : T (j, i) = 0 := dite_eq_right hp'
      change T (i, j) + T (j, i) = 0
      rw [e₁, e₂, add_zero]
  · rintro ⟨i, j⟩ - hT q
    obtain rfl : j = i := congrArg Prod.fst q
    exact hT (dite_eq_right fun q => q.2 (mem_insert_self _ _))

/-! ### Step 2. Two copies -/

/-- The set `J` without the last index, as a subset of `Fin (n + 1)`. -/
abbrev up (J : Finset (Fin n)) : Finset (Fin (n + 1)) := J.map Fin.castSuccEmb

/-- The part of `I` below the last index. -/
def down (I : Finset (Fin (n + 1))) : Finset (Fin n) := univ.filter fun i => i.castSucc ∈ I

lemma mem_up (i : Fin n) (J : Finset (Fin n)) : i.castSucc ∈ up J ↔ i ∈ J := by
  simp [up]

lemma last_up (J : Finset (Fin n)) : Fin.last n ∉ up J := by
  simp [up, (Fin.castSucc_lt_last _).ne]

lemma down_up (J : Finset (Fin n)) : down (up J) = J := by
  ext i; simp [down, up]

lemma down_insert (J : Finset (Fin n)) : down (insert (Fin.last n) (up J)) = J := by
  ext i; simp [down, up, (Fin.castSucc_lt_last _).ne]

lemma up_down {I : Finset (Fin (n + 1))} (h : Fin.last n ∉ I) : up (down I) = I := by
  ext i
  induction i using Fin.lastCases with
  | last => exact iff_of_false (last_up _) h
  | cast i => simp [down, up]

lemma insert_up_down {I : Finset (Fin (n + 1))} (h : Fin.last n ∈ I) :
    insert (Fin.last n) (up (down I)) = I := by
  ext i
  induction i using Fin.lastCases with
  | last => exact iff_of_true (mem_insert_self _ _) h
  | cast i => simp [down, up, (Fin.castSucc_lt_last _).ne]

lemma up_insert (i : Fin n) (J : Finset (Fin n)) : up (insert i J) = insert i.castSucc (up J) := by
  simp [up]

lemma card_insert_up (J : Finset (Fin n)) : (insert (Fin.last n) (up J)).card = J.card + 1 := by
  rw [card_insert_of_notMem (last_up J), card_map]

lemma card_down {I : Finset (Fin (n + 1))} (h : Fin.last n ∉ I) : (down I).card = I.card := by
  conv_rhs => rw [← up_down h, card_map]

lemma card_down_succ {I : Finset (Fin (n + 1))} (h : Fin.last n ∈ I) :
    (down I).card + 1 = I.card := by
  conv_rhs => rw [← insert_up_down h, card_insert_up]

/-- The coefficients at the sets without the last index. -/
def low (P : ℕ → Prop) : Chain (n + 1) P M →ₗ[R] Chain n P M where
  toFun c J := c ⟨up J.1, by rw [card_map]; exact J.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficients at the sets with the last index: the quotient map onto the second copy. -/
def high (P : ℕ → Prop) : Chain (n + 1) P M →ₗ[R] Chain n (fun c => P (c + 1)) M where
  toFun c J := c ⟨insert (Fin.last n) (up J.1), by rw [card_insert_up]; exact J.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The inclusion of the sums over the sets without the last index. -/
def incl (P : ℕ → Prop) : Chain n P M →ₗ[R] Chain (n + 1) P M where
  toFun a I := if h : Fin.last n ∈ I.1 then 0 else
    a ⟨down I.1, by rw [card_down h]; exact I.2⟩
  map_add' a b := by ext I; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r a := by ext I; simp only [Pi.smul_apply]; split_ifs <;> simp

/-- The sum of the `b_J e_{J ∪ {n}}`. -/
def lift (P : ℕ → Prop) (b : Chain n (fun c => P (c + 1)) M) : Chain (n + 1) P M := fun I =>
  if h : Fin.last n ∈ I.1 then
    b ⟨down I.1, by
      change P _; rw [card_down_succ h]; exact I.2⟩ else 0

lemma chain_ext {P : ℕ → Prop} {a b : Chain (n + 1) P M} (h₁ : low (R := R) P a = low (R := R) P b)
    (h₂ : high (R := R) P a = high (R := R) P b) : a = b := by
  ext I
  by_cases h : Fin.last n ∈ I.1
  · have := congrFun h₂ ⟨down I.1, by change P _; rw [card_down_succ h]; exact I.2⟩
    change a ⟨insert _ (up (down I.1)), _⟩ = b ⟨insert _ (up (down I.1)), _⟩ at this
    simpa only [insert_up_down h] using this
  · have := congrFun h₁ ⟨down I.1, by rw [card_down h]; exact I.2⟩
    change a ⟨up (down I.1), _⟩ = b ⟨up (down I.1), _⟩ at this
    simpa only [up_down h] using this

lemma low_incl (P : ℕ → Prop) (a : Chain n P M) : low (R := R) P (incl (R := R) P a) = a := by
  ext J
  refine (dite_eq_right (last_up J.1)).trans ?_
  congr 1
  exact Subtype.ext (down_up J.1)

lemma high_incl (P : ℕ → Prop) (a : Chain n P M) : high (R := R) P (incl (R := R) P a) = 0 := by
  ext J
  exact dite_eq_left (mem_insert_self _ _)

lemma low_lift (P : ℕ → Prop) (b : Chain n (fun c => P (c + 1)) M) :
    low (R := R) P (lift P b) = 0 := by
  ext J
  exact dite_eq_right (last_up J.1)

lemma high_lift (P : ℕ → Prop) (b : Chain n (fun c => P (c + 1)) M) :
    high (R := R) P (lift P b) = b := by
  ext J
  refine (dite_eq_left (mem_insert_self _ _)).trans ?_
  congr 1
  exact Subtype.ext (down_insert J.1)

/-- `0 → K' → K → K'[1] → 0` is exact in every degree. -/
lemma incl_injective (P : ℕ → Prop) :
    Injective (incl (R := R) (M := M) (n := n) P) := fun a b h => by
  rw [← low_incl (R := R) P a, h, low_incl]

lemma incl_high_exact (P : ℕ → Prop) :
    Exact (incl (R := R) (M := M) (n := n) P) (high (R := R) P) := by
  intro c
  constructor
  · intro h
    exact ⟨low (R := R) P c, chain_ext (low_incl P _) (by rw [high_incl, h])⟩
  · rintro ⟨a, rfl⟩
    exact high_incl P a

lemma high_surjective (P : ℕ → Prop) :
    Surjective (high (R := R) (M := M) (n := n) P) := 
  fun b => ⟨lift P b, high_lift P b⟩

lemma sign_up (i : Fin n) (J : Finset (Fin n)) : sign R i.castSucc (up J) = sign R i J := by
  unfold sign up
  rw [filter_map, card_map]
  rfl

lemma sign_insert_up (i : Fin n) (J : Finset (Fin n)) :
    sign R i.castSucc (insert (Fin.last n) (up J)) = sign R i J := by
  rw [← sign_up (R := R) i J]
  unfold sign
  rw [filter_insert, ite_eq_right (Fin.castSucc_lt_last i).asymm]

lemma sign_last (J : Finset (Fin n)) : sign R (Fin.last n) (up J) = (-1) ^ J.card := by
  unfold sign
  rw [filter_true_of_mem, card_map]
  intro i hi
  obtain ⟨j, -, rfl⟩ := mem_map.mp hi
  exact Fin.castSucc_lt_last j

/-- The boundary on the sets with the last index is the boundary of `K'`. -/
lemma high_d (x : Fin (n + 1) → R) (P Q : ℕ → Prop) (h : ∀ c, Q c → P (c + 1))
    (c : Chain (n + 1) P M) :
    high (R := R) Q (d x P Q h c) =
      d (fun i => x i.castSucc) _ _ (fun c q => h (c + 1) q) (high (R := R) P c) := by
  ext J
  change d x P Q h c ⟨insert (Fin.last n) (up J.1), _⟩ = _
  rw [d_apply, d_apply, Fin.sum_univ_castSucc, dite_eq_left (mem_insert_self _ _), add_zero]
  refine sum_congr rfl fun i _ => ?_
  have hi : i.castSucc ∈ insert (Fin.last n) (up J.1) ↔ i ∈ J.1 := by
    rw [mem_insert, mem_up, or_iff_right (Fin.castSucc_lt_last i).ne]
  by_cases h' : i ∈ J.1
  · rw [dite_eq_left (hi.mpr h'), dite_eq_left h']
  · rw [dite_eq_right (mt hi.mp h'), dite_eq_right h', sign_insert_up]
    change _ • c _ = _ • c _
    congr 2
    refine Subtype.ext ?_
    change insert _ (insert _ _) = insert _ (up (insert i J.1))
    rw [up_insert, Finset.insert_comm]

/-- On the sets without the last index there is one further term, from the removal of `n`. -/
lemma low_d (x : Fin (n + 1) → R) (P Q : ℕ → Prop) (h : ∀ c, Q c → P (c + 1))
    (c : Chain (n + 1) P M) (J : {I : Finset (Fin n) // Q I.card}) :
    low (R := R) Q (d x P Q h c) J =
      d (fun i => x i.castSucc) P Q h (low (R := R) P c) J +
        ((-1) ^ J.1.card * x (Fin.last n)) • high (R := R) P c ⟨J.1, h _ J.2⟩ := by
  change d x P Q h c ⟨up J.1, _⟩ = _
  rw [d_apply, d_apply, Fin.sum_univ_castSucc, dite_eq_right (last_up J.1), sign_last]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h' : i ∈ J.1
  · rw [dite_eq_left ((mem_up i J.1).mpr h'), dite_eq_left h']
  · rw [dite_eq_right (mt (mem_up i J.1).mp h'), dite_eq_right h', sign_up]
    change _ • c _ = _ • c _
    congr 2
    exact Subtype.ext (up_insert i J.1).symm

lemma incl_d (x : Fin (n + 1) → R) (P Q : ℕ → Prop) (h : ∀ c, Q c → P (c + 1))
    (a : Chain n P M) :
    d x P Q h (incl (R := R) P a) = incl (R := R) Q (d (fun i => x i.castSucc) P Q h a) := by
  apply chain_ext (R := R)
  · ext J
    rw [low_d, low_incl, low_incl, high_incl]
    simp
  · rw [high_d, high_incl, high_incl, map_zero]

/-- The connecting map before homology is taken: if `z` is a cycle of the second copy, then
`∂(∑ z_J e_{J ∪ {n}}) = (-1)^q x_n z`. -/
lemma d_lift (x : Fin (n + 1) → R) (P Q : ℕ → Prop) (h : ∀ c, Q c → P (c + 1))
    (z : Chain n (fun c => P (c + 1)) M)
    (hz : d (fun i => x i.castSucc) (fun c => P (c + 1)) (fun c => Q (c + 1))
      (fun c q => h (c + 1) q) z = 0) :
    d x P Q h (lift P z) = incl (R := R) Q
      (fun J => ((-1) ^ J.1.card * x (Fin.last n)) • z ⟨J.1, h _ J.2⟩) := by
  apply chain_ext (R := R)
  · ext J
    rw [low_d, low_incl, low_lift, high_lift, map_zero, Pi.zero_apply, zero_add]
  · rw [high_d, high_lift, high_incl, hz]

section LongSequence
open ExactSequences.LongExact

/-- Step 2. The long exact sequence at the degrees `p` and `p - 1`, where `P₀, …, P₃` describe the
degrees `p + 1, …, p - 2`. The second copy of `K'` has its sets one element smaller. The connecting
map is the multiplication by `(-1)^{p-1} x_n`. -/
theorem long_exact (x : Fin (n + 1) → R) (P₀ P₁ P₂ P₃ : ℕ → Prop)
    (h₁ : ∀ c, P₁ c → P₀ (c + 1)) (h₂ : ∀ c, P₂ c → P₁ (c + 1)) (h₃ : ∀ c, P₃ c → P₂ (c + 1)) :
    let y : Fin n → R := fun i => x i.castSucc
    ∃ (F : homology (d (M := M) y P₀ P₁ h₁) (d y P₁ P₂ h₂) →ₗ[R]
          homology (d (M := M) x P₀ P₁ h₁) (d x P₁ P₂ h₂))
      (G : homology (d (M := M) x P₀ P₁ h₁) (d x P₁ P₂ h₂) →ₗ[R]
          homology (d (M := M) y (fun c => P₀ (c + 1)) (fun c => P₁ (c + 1)) (fun c => h₁ (c + 1)))
            (d y (fun c => P₁ (c + 1)) (fun c => P₂ (c + 1)) (fun c => h₂ (c + 1))))
      (δ : homology (d (M := M) y (fun c => P₀ (c + 1)) (fun c => P₁ (c + 1))
            (fun c => h₁ (c + 1)))
            (d y (fun c => P₁ (c + 1)) (fun c => P₂ (c + 1)) (fun c => h₂ (c + 1))) →ₗ[R]
          homology (d (M := M) y P₁ P₂ h₂) (d y P₂ P₃ h₃))
      (F' : homology (d (M := M) y P₁ P₂ h₂) (d y P₂ P₃ h₃) →ₗ[R]
          homology (d (M := M) x P₁ P₂ h₂) (d x P₂ P₃ h₃)),
      Exact F G ∧ Exact G δ ∧ Exact δ F' ∧
      ∀ (z : LinearMap.ker (d (M := M) y (fun c => P₁ (c + 1)) (fun c => P₂ (c + 1))
            (fun c => h₂ (c + 1)))) (w : LinearMap.ker (d (M := M) y P₂ P₃ h₃)),
        (∀ J, w.1 J = ((-1) ^ J.1.card * x (Fin.last n)) • z.1 ⟨J.1, h₂ _ J.2⟩) →
        δ (Submodule.mkQ _ z) = Submodule.mkQ _ w := by
  intro y
  obtain ⟨F, G, δ, F', _, _, _, hδ, _, _, h₁', h₂', h₃', _⟩ := certificate
    (incl (R := R) (M := M) P₀) (high P₀) (incl P₁) (high P₁) (incl P₂) (high P₂)
    (incl P₃) (high P₃)
    (d y P₀ P₁ h₁) (d x P₀ P₁ h₁) (d y _ _ (fun c => h₁ (c + 1)))
    (d y P₁ P₂ h₂) (d x P₁ P₂ h₂) (d y _ _ (fun c => h₂ (c + 1)))
    (d y P₂ P₃ h₃) (d x P₂ P₃ h₃) (d y _ _ (fun c => h₃ (c + 1)))
    (incl_high_exact P₀) (high_surjective P₀) (incl_injective P₁) (incl_high_exact P₁)
    (high_surjective P₁) (incl_injective P₂) (incl_high_exact P₂) (high_surjective P₂)
    (incl_injective P₃) (incl_high_exact P₃)
    (incl_d x _ _ _) (fun c => (high_d x _ _ _ c).symm) (incl_d x _ _ _)
    (fun c => (high_d x _ _ _ c).symm)
    (incl_d x _ _ _) (fun c => (high_d x _ _ _ c).symm)
    (d_d _ _ _ _ _ _) (d_d _ _ _ _ _ _) (d_d _ _ _ _ _ _)
    (d_d _ _ _ _ _ _) (d_d _ _ _ _ _ _) (d_d _ _ _ _ _ _)
  refine ⟨F, G, δ, F', h₁', h₂', h₃', fun z w hw => ?_⟩
  refine hδ z (lift P₁ z.1) w (high_lift P₁ z.1) ?_
  rw [d_lift x P₁ P₂ h₂ z.1 z.2]
  exact congrArg _ (funext hw)

end LongSequence

/-! ### Step 3. Regular sequences -/

/-- The submodule `∑_{j ∈ s} x_j M`. -/
def part (x : Fin n → R) (M : Type*) [AddCommGroup M] [Module R M] (s : Finset (Fin n)) :
    Submodule R M :=
  LinearMap.range (∑ j ∈ s, (LinearMap.lsmul R M (x j)) ∘ₗ LinearMap.proj (φ := fun _ => M) j)

lemma mem_part {x : Fin n → R} {s : Finset (Fin n)} {v : M} :
    v ∈ part x M s ↔ ∃ m : Fin n → M, ∑ j ∈ s, x j • m j = v := by
  simp [part]

/-- The sequence `x₁, …, xₙ` is regular on `M`: for each `i` the multiplication by `x_i` is
injective on `M/(x₁M + ⋯ + x_{i-1}M)`. -/
def Regular (x : Fin n → R) (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∀ i, Injective fun m : M ⧸ part x M (univ.filter (· < i)) => x i • m

lemma regular_iff {x : Fin n → R} : Regular x M ↔
    ∀ i, ∀ m : M, x i • m ∈ part x M (univ.filter (· < i)) → m ∈ part x M (univ.filter (· < i)) := by
  refine forall_congr' fun i => ?_
  change Injective (LinearMap.lsmul R (M ⧸ part x M (univ.filter (· < i))) (x i)) ↔ _
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h m hm
    exact (Submodule.Quotient.mk_eq_zero _).mp
      (h (Submodule.Quotient.mk m) ((Submodule.Quotient.mk_eq_zero _).mpr hm))
  · intro h m
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    intro hm
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h m ((Submodule.Quotient.mk_eq_zero _).mp hm))

lemma part_castSucc (x : Fin (n + 1) → R) (s : Finset (Fin n)) :
    part x M (up s) = part (fun i => x i.castSucc) M s := by
  ext v
  rw [mem_part, mem_part]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨fun i => m i.castSucc, by rw [← hm, sum_map]; rfl⟩
  · rintro ⟨m, hm⟩
    refine ⟨Fin.snoc m 0, ?_⟩
    rw [← hm, sum_map]
    exact sum_congr rfl fun i _ => by simp

lemma below_castSucc (i : Fin n) :
    (univ.filter (· < i.castSucc) : Finset (Fin (n + 1))) = up (univ.filter (· < i)) := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [up, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last i).le]
  | cast j => simp [up]

lemma below_last : (univ.filter (· < Fin.last n) : Finset (Fin (n + 1))) = up univ := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [up, (Fin.castSucc_lt_last _).ne]
  | cast j => simp [up, Fin.castSucc_lt_last]

lemma Regular.init {x : Fin (n + 1) → R} (h : Regular x M) :
    Regular (fun i => x i.castSucc) M := by
  rw [regular_iff] at h ⊢
  intro i m
  have := h i.castSucc m
  rwa [below_castSucc, part_castSucc] at this

lemma Regular.last {x : Fin (n + 1) → R} (h : Regular x M) (m : M)
    (hm : x (Fin.last n) • m ∈ part (fun i => x i.castSucc) M univ) :
    m ∈ part (fun i => x i.castSucc) M univ := by
  have := regular_iff.mp h (Fin.last n) m
  rw [below_last, part_castSucc] at this
  exact this hm

/-- The boundaries in degree `0` are the elements of `x₁M + ⋯ + xₙM`. -/
lemma mem_range_zero (x : Fin n → R) (P Q : ℕ → Prop) (h : ∀ c, Q c → P (c + 1))
    (hQ : ∀ c, Q c → c = 0) (h0 : Q 0) (b : Chain n Q M) :
    b ∈ LinearMap.range (d x P Q h) ↔ b ⟨∅, h0⟩ ∈ part x M univ := by
  rw [mem_part]
  have val : ∀ c : Chain n P M, d x P Q h c ⟨∅, h0⟩ =
      ∑ i, x i • c ⟨{i}, by rw [card_singleton]; exact h 0 h0⟩ := by
    intro c
    rw [d_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [dite_eq_right (notMem_empty i)]
    have : sign R i (∅ : Finset (Fin n)) = 1 := by simp [sign]
    rw [this, one_mul]
    rfl
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, (val c).symm⟩
  · rintro ⟨m, hm⟩
    refine ⟨fun I => ∑ i ∈ I.1, m i, ?_⟩
    ext J
    obtain ⟨J, hJ⟩ := J
    obtain rfl := card_eq_zero.mp (hQ _ hJ)
    rw [val, ← hm]
    simp

section
open ExactSequences.LongExact

lemma exact_iff_homology {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] (a : A →ₗ[R] B) (b : B →ₗ[R] C)
    (ab : ∀ x, b (a x) = 0) : Exact a b ↔ Subsingleton (homology a b) := by
  rw [Submodule.Quotient.subsingleton_iff]
  constructor
  · intro h
    rw [eq_top_iff]
    exact fun z _ => (h z.1).mp z.2
  · intro h z
    refine ⟨fun hz => ?_, fun ⟨y, hy⟩ => hy ▸ ab y⟩
    exact (h ▸ Submodule.mem_top : (⟨z, hz⟩ : LinearMap.ker b) ∈ boundaries a b)

/-- Step 3. For a regular sequence the homology vanishes in all positive degrees. -/
theorem regular_exact : ∀ {n : ℕ} (x : Fin n → R), Regular x M →
    ∀ p, Exact (boundary x (p + 1) M) (boundary x p M) := by
  intro n
  induction n with
  | zero =>
    intro x _ p z
    have : IsEmpty {I : Finset (Fin 0) // I.card = p + 1} :=
      ⟨fun I => by have := I.2; rw [Finset.eq_empty_of_isEmpty I.1] at this; simp at this⟩
    exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => by
      rw [Subsingleton.elim z 0, map_zero]⟩
  | succ n ih =>
    intro x hx p
    let y : Fin n → R := fun i => x i.castSucc
    rw [exact_iff_homology _ _ (d_d x _ _ _ _ _)]
    obtain ⟨F, G, δ, F', FG, Gδ, -, rule⟩ := long_exact (M := M) x (fun c => c = p + 1 + 1)
      (fun c => c = p + 1) (fun c => c = p) (fun c => c + 1 = p) (fun _ h => by rw [h])
      (fun _ h => by rw [h]) (fun _ h => h)
    have first := (exact_iff_homology _ _ (d_d y _ _ _ _ _)).mp (ih y hx.init p)
    have inj : Injective δ := by
      cases p with
      | zero =>
        rw [injective_iff_map_eq_zero]
        intro z
        obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
        have none : IsEmpty {I : Finset (Fin n) // I.card + 1 = 0} := ⟨fun I => by cases I.2⟩
        intro hz
        rw [rule z ⟨fun J => ((-1) ^ J.1.card * x (Fin.last n)) • z.1 ⟨J.1, by rw [J.2]⟩,
          Subsingleton.elim _ _⟩ fun J => rfl] at hz
        have hz := (mem_range_zero y _ _ _ (fun _ h => h) rfl _).mp
          ((Submodule.Quotient.mk_eq_zero _).mp hz)
        change ((-1) ^ (∅ : Finset (Fin n)).card * x (Fin.last n)) • z.1 ⟨∅, _⟩ ∈ _ at hz
        have hs : (-1) ^ (∅ : Finset (Fin n)).card * x (Fin.last n) = x (Fin.last n) := by
          rw [card_empty, pow_zero, one_mul]
        rw [hs] at hz
        exact (Submodule.Quotient.mk_eq_zero _).mpr
          ((mem_range_zero y (fun c => c + 1 = 0 + 1 + 1) (fun c => c + 1 = 0 + 1) _
            (fun c h => by omega) rfl z.1).mpr (hx.last _ hz))
      | succ q =>
        have eq : ∀ r : ℕ, (fun c => c + 1 = r + 1) = (fun c => c = r) := fun r => by
          ext c; omega
        have second := (exact_iff_homology _ _ (d_d y _ _ _ _ _)).mp (ih y hx.init q)
        have second' : ∀ (A B C : ℕ → Prop) (h : ∀ c, B c → A (c + 1)) (h' : ∀ c, C c → B (c + 1)),
            A = (fun c => c = q + 1 + 1) → B = (fun c => c = q + 1) → C = (fun c => c = q) →
            Subsingleton (homology (d (M := M) y A B h) (d y B C h')) := by
          rintro _ _ _ h h' rfl rfl rfl
          exact second
        have := second' _ _ _ (fun c h => by omega) (fun c h => by omega)
          (eq (q + 1 + 1)) (eq (q + 1)) (eq q)
        exact fun a b _ => Subsingleton.elim a b
    refine ⟨fun a b => ?_⟩
    have zero : ∀ a : homology (boundary x (p + 1) M) (boundary x p M), a = 0 := by
      intro a
      have : G a = 0 := inj (by rw [Gδ.apply_apply_eq_zero, map_zero])
      obtain ⟨u, rfl⟩ := (FG a).mp this
      rw [Subsingleton.elim u 0, map_zero]
    rw [zero a, zero b]

end

/-! ### Polynomial rings -/

section Polynomials
open MvPolynomial
variable {k : Type*} [Field k]

/-- Set the variables with index in `s` equal to `0`. The image is the ring of polynomials in the
other variables. -/
noncomputable def kill (k : Type*) [Field k] (s : Finset (Fin n)) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  aeval fun j => if j ∈ s then 0 else X j

lemma sub_kill_mem (s : Finset (Fin n)) (f : MvPolynomial (Fin n) k) :
    f - kill k s f ∈ part (X : Fin n → MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k) s := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [kill, ← algebraMap_eq]
  | add f g hf hg =>
    rw [map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hf hg
  | mul_X f j hf =>
    have hj : X j - kill k s (X j) ∈
        part (X : Fin n → MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k) s := by
      by_cases h : j ∈ s
      · rw [mem_part]
        exact ⟨Pi.single j 1, by simp [kill, h, Pi.single_apply]⟩
      · simp [kill, h]
    have := Submodule.add_mem _ (Submodule.smul_mem _ (X j) hf)
      (Submodule.smul_mem _ (kill k s f) hj)
    convert this using 1
    rw [map_mul, smul_eq_mul, smul_eq_mul]
    ring

/-- `S/(x_j : j ∈ s)` is the ring of polynomials in the other variables. -/
lemma mem_part_iff (s : Finset (Fin n)) (f : MvPolynomial (Fin n) k) :
    f ∈ part (X : Fin n → MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k) s ↔ kill k s f = 0 := by
  constructor
  · rw [mem_part]
    rintro ⟨m, rfl⟩
    rw [map_sum]
    refine sum_eq_zero fun j hj => ?_
    rw [smul_eq_mul, map_mul]
    simp [kill, hj]
  · intro h
    simpa [h] using sub_kill_mem s f

/-- Step 3, last part. The variables form a regular sequence. -/
theorem variables_regular :
    Regular (X : Fin n → MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k) := by
  rw [regular_iff]
  intro i f hf
  rw [mem_part_iff] at hf ⊢
  rw [smul_eq_mul, map_mul] at hf
  have : kill k (univ.filter (· < i)) (X i) = X i := by simp [kill]
  rw [this] at hf
  exact (mul_eq_zero.mp hf).resolve_left (X_ne_zero i)

lemma part_variables : part (X : Fin n → MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k) univ =
    Ideal.span (Set.range X) := by
  ext f
  rw [mem_part, Ideal.mem_span_range_iff_exists_fun]
  simp only [smul_eq_mul, mul_comm]

/-- `k = S/(x₁, …, xₙ)`. -/
theorem residue_field :
    Nonempty ((MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) k)))
      ≃ₐ[k] k) := by
  let c : MvPolynomial (Fin n) k →ₐ[k] k := aeval fun _ => 0
  have hc : Surjective c := fun a => ⟨C a, by simp [c]⟩
  have hk : kill k (univ : Finset (Fin n)) = (Algebra.ofId k _).comp c := by
    ext j
    simp [kill, c]
  have ker : Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) k)) =
      RingHom.ker (c : MvPolynomial (Fin n) k →+* k) := by
    rw [← part_variables]
    ext f
    rw [mem_part_iff, hk, RingHom.mem_ker]
    exact map_eq_zero_iff _ (C_injective (Fin n) k)
  exact ⟨(Ideal.quotientEquivAlgOfEq k ker).trans (Ideal.quotientKerAlgEquivOfSurjective hc)⟩

end Polynomials

/-- The map `K_0 = M → M/(x₁M + ⋯ + xₙM)`. -/
def augmentation (x : Fin n → R) (M : Type*) [AddCommGroup M] [Module R M] :
    K n 0 M →ₗ[R] M ⧸ part x M univ :=
  (part x M univ).mkQ ∘ₗ LinearMap.proj (φ := fun _ => M) ⟨∅, card_empty⟩

lemma augmentation_surjective (x : Fin n → R) : Surjective (augmentation x M) := by
  intro m
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
  exact ⟨fun _ => m, rfl⟩

/-- `H_0 = M/(x₁M + ⋯ + xₙM)`, as an exact sequence. -/
lemma augmentation_exact (x : Fin n → R) : Exact (boundary x 0 M) (augmentation x M) := by
  intro b
  have := mem_range_zero x (fun c => c = 0 + 1) (fun c => c = 0) (fun _ h => by rw [h])
    (fun _ h => h) rfl b
  exact (Submodule.Quotient.mk_eq_zero _).trans this.symm

lemma finrank_K [Nontrivial R] (p : ℕ) : Module.finrank R (K n p R) = n.choose p := by
  rw [Module.finrank_pi, Fintype.card_finset_len, Fintype.card_fin]

/-- The modules `K_p` with `p > n` are zero. -/
lemma K_subsingleton (M : Type*) (p : ℕ) (hp : n < p) : Subsingleton (K n p M) := by
  have : IsEmpty {I : Finset (Fin n) // I.card = p} :=
    ⟨fun I => by have := card_finset_fin_le I.1; have := I.2; omega⟩
  infer_instance

/-- The augmentation `K_0 → S/(x₁, …, xₙ)` for the variables. -/
theorem residue_augmentation (k : Type*) [Field k] (n : ℕ) :
    ∃ ε : K n 0 (MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
        MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range (MvPolynomial.X (R := k))),
      Surjective ε ∧ Exact (boundary (R := MvPolynomial (Fin n) k) MvPolynomial.X 0
        (MvPolynomial (Fin n) k)) ε := by
  rw [← part_variables]
  exact ⟨augmentation MvPolynomial.X _, augmentation_surjective _, augmentation_exact _⟩

/-- mod.homological.koszul.proof. The boundary map has the formula of the statement, the modules
`K_p` with `p > n` are zero, `∂∂ = 0`, `H_0 = M/(x₁M + ⋯ + xₙM)`, for a regular sequence the
homology vanishes in all positive degrees, and for the variables of `S = k[x₁, …, xₙ]` this is a
resolution of `k = S/(x₁, …, xₙ)` by free modules of the ranks `n.choose p`. -/
theorem certificate {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] {n : ℕ}
    (x : Fin n → R) :
    ((∀ p (m : M) (I : {I : Finset (Fin n) // I.card = p + 1}),
        boundary x p M (e m I) = ∑ i ∈ I.1.attach,
          e (((-1) ^ (I.1.filter (· < i.1)).card * x i.1) • m)
            ⟨I.1.erase i.1, by rw [card_erase_of_mem i.2, I.2]; rfl⟩) ∧
      (∀ p, n < p → Subsingleton (K n p M)) ∧
      (∀ p c, boundary x p M (boundary x (p + 1) M c) = 0) ∧
      Nonempty ((K n 0 M ⧸ LinearMap.range (boundary x 0 M)) ≃ₗ[R] M ⧸ part x M univ) ∧
      (Regular x M → ∀ p, Exact (boundary x (p + 1) M) (boundary x p M))) ∧
    ∀ (k : Type*) [Field k] (n : ℕ),
      let S := MvPolynomial (Fin n) k
      let X : Fin n → S := MvPolynomial.X
      Regular X S ∧ Nonempty ((S ⧸ Ideal.span (Set.range X)) ≃ₐ[k] k) ∧
      (∃ ε : K n 0 S →ₗ[S] S ⧸ Ideal.span (Set.range X),
        Surjective ε ∧ Exact (boundary X 0 S) ε) ∧
      (∀ p, Exact (boundary X (p + 1) S) (boundary X p S)) ∧
      ∀ p, Module.Free S (K n p S) ∧ Module.finrank S (K n p S) = n.choose p := by
  refine ⟨⟨boundary_e x, K_subsingleton M, fun p c => d_d x _ _ _ _ _ c, ?_, regular_exact x⟩, ?_⟩
  · refine ⟨(Submodule.quotEquivOfEq _ _ ?_).trans
      ((augmentation x M).quotKerEquivOfSurjective (augmentation_surjective x))⟩
    exact (LinearMap.exact_iff.mp (augmentation_exact x)).symm
  · intro k _ n S X
    exact ⟨variables_regular, residue_field, residue_augmentation k n,
      regular_exact X variables_regular, fun p => ⟨inferInstance, finrank_K p⟩⟩

end Arche.Lessons.Homological.Koszul

