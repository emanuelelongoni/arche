import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Foundations.Subgroups

variable {G : Type*} [Group G]

-- grp.foundations.subgroup-identity.proof-idempotent-is-identity
theorem ambientIdentity (f : G) (h : f * f = f) : f = 1 :=
  mul_left_cancel (h.trans (mul_one f).symm)

theorem ambientInverse (f a b : G) (hf : f * f = f) (h : a * b = f) : b = a⁻¹ :=
  (inv_eq_of_mul_eq_one_right (h.trans (ambientIdentity f hf))).symm

-- grp.foundations.subgroup-tests.proof-tests-are-equivalent
def MulClosed (s : Set G) : Prop := ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s
def InvClosed (s : Set G) : Prop := ∀ a ∈ s, a⁻¹ ∈ s

theorem subgroupCriteria (s : Set G) :
    (∃ H : Subgroup G, (H : Set G) = s) ↔ 1 ∈ s ∧ MulClosed s ∧ InvClosed s := by
  constructor
  · rintro ⟨H, rfl⟩
    exact ⟨H.one_mem, fun a ha b hb => H.mul_mem ha hb, fun a ha => H.inv_mem ha⟩
  · rintro ⟨one, mul, inv⟩
    let H : Subgroup G :=
      { carrier := s
        one_mem' := one
        mul_mem' := by
          intro a b ha hb
          exact mul a ha b hb
        inv_mem' := by
          intro a ha
          exact inv a ha }
    exact ⟨H, rfl⟩

theorem subgroupNonemptyAlternative (s : Set G) :
    (∃ H : Subgroup G, (H : Set G) = s) ↔ s.Nonempty ∧ MulClosed s ∧ InvClosed s := by
  rw [subgroupCriteria]
  constructor
  · rintro ⟨one, mul, inv⟩
    exact ⟨⟨1, one⟩, mul, inv⟩
  · rintro ⟨⟨a, ha⟩, mul, inv⟩
    exact ⟨by simpa only [mul_inv_cancel] using mul a ha a⁻¹ (inv a ha), mul, inv⟩

theorem subgroupOneStep (s : Set G) :
    (∃ H : Subgroup G, (H : Set G) = s) ↔ s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, a * b⁻¹ ∈ s := by
  constructor
  · intro h
    obtain ⟨ne, mul, inv⟩ := (subgroupNonemptyAlternative s).mp h
    exact ⟨ne, fun a ha b hb => mul a ha b⁻¹ (inv b hb)⟩
  · rintro ⟨⟨a, ha⟩, closed⟩
    have one : 1 ∈ s := by simpa only [mul_inv_cancel] using closed a ha a ha
    have inv : InvClosed s := by
      intro b hb
      simpa only [one_mul] using closed 1 one b hb
    have mul : MulClosed s := by
      intro x hx y hy
      simpa only [inv_inv] using closed x hx y⁻¹ (inv y hy)
    exact (subgroupCriteria s).mpr ⟨one, mul, inv⟩

private theorem positivePowersLieIn (s : Set G) (hm : MulClosed s) (a : G) (ha : a ∈ s) (k : ℕ) :
    a ^ (k + 1) ∈ s := by
  induction k with
  | zero => simpa only [zero_add, pow_one] using ha
  | succ k ih => simpa only [pow_succ a (k + 1)] using hm _ ih _ ha

-- grp.foundations.finite-subgroup-test.proof-inverse-is-a-power
theorem subgroupByPositivePowers (s : Set G) (ne : s.Nonempty) (hm : MulClosed s)
    (periodic : ∀ a ∈ s, IsOfFinOrder a) : ∃ H : Subgroup G, (H : Set G) = s := by
  have inv : InvClosed s := by
    intro a ha
    have pos := orderOf_pos_iff.mpr (periodic a ha)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt pos)
    have hpow : a ^ (n + 1) = 1 := by change a ^ n.succ = 1; rw [← hn]; exact pow_orderOf_eq_one a
    cases n with
    | zero =>
      rw [pow_one] at hpow
      simpa only [hpow, inv_one] using ha
    | succ n =>
      have hInv : a ^ (n + 1) = a⁻¹ :=
        (inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hpow])).symm
      rw [← hInv]
      exact positivePowersLieIn s hm a ha n
  exact (subgroupNonemptyAlternative s).mpr ⟨ne, hm, inv⟩

theorem finiteSubsetByRepeat (s : Set G) (ne : s.Nonempty) (hm : MulClosed s) (hs : s.Finite) :
    ∃ H : Subgroup G, (H : Set G) = s := by
  classical
  apply subgroupByPositivePowers s ne hm
  intro a ha
  let := hs.fintype
  let p (i : Fin (Fintype.card s + 1)) : s := ⟨a ^ (i.val + 1),
    positivePowersLieIn s hm a ha i.val⟩
  have notInj : ¬ Function.Injective p := by
    intro hinj
    have := Fintype.card_le_of_injective p hinj
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨i, j, h, hne⟩ := Function.not_injective_iff.mp notInj
  have period (i j : Fin (Fintype.card s + 1)) (hij : i < j) (eq : p i = p j) :
      IsOfFinOrder a := by
    have he := congrArg Subtype.val eq
    change a ^ (i.val + 1) = a ^ (j.val + 1) at he
    have hl : i.val < j.val := hij
    have hp : a ^ (j.val - i.val) = 1 := by
      apply mul_left_cancel (a := a ^ (i.val + 1))
      rw [← pow_add, mul_one, show i.val + 1 + (j.val - i.val) = j.val + 1 by omega, he]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨j.val - i.val, by omega, hp⟩
  rcases lt_or_gt_of_ne hne with lt | gt
  · exact period i j lt h
  · exact period j i gt h.symm

-- grp.foundations.finite-subgroup-test.proof-translation-injective-on-subset
theorem finiteSubsetByTranslation (s : Set G) (ne : s.Nonempty) (hm : MulClosed s) (hs : s.Finite) :
    ∃ H : Subgroup G, (H : Set G) = s := by
  classical
  let := hs.fintype
  have onto (a : G) (ha : a ∈ s) (b : G) (hb : b ∈ s) : ∃ x ∈ s, a * x = b := by
    let l (x : s) : s := ⟨a * x.val, hm a ha x.val x.property⟩
    have inj : Function.Injective l := by
      intro x y he
      apply Subtype.ext
      exact mul_left_cancel (congrArg Subtype.val he)
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective inj ⟨b, hb⟩
    exact ⟨x.val, x.property, congrArg Subtype.val hx⟩
  obtain ⟨a, ha⟩ := ne
  obtain ⟨x, hx, eq⟩ := onto a ha a ha
  have h1 : 1 ∈ s := mul_left_cancel (eq.trans (mul_one a).symm) ▸ hx
  refine (subgroupCriteria s).mpr ⟨h1, hm, ?_⟩
  intro b hb
  obtain ⟨y, hy, hey⟩ := onto b hb 1 h1
  exact (inv_eq_of_mul_eq_one_right hey) ▸ hy

-- grp.foundations.powers-form-a-subgroup.proof-exponent-laws
theorem powersOneStep (a : G) : ∃ H : Subgroup G, (H : Set G) = Set.range (fun n : ℤ => a ^ n) := by
  apply (subgroupOneStep _).mpr
  refine ⟨⟨1, 0, zpow_zero a⟩, ?_⟩
  rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
  exact ⟨j - k, zpow_sub a j k⟩

theorem powersCommute (a : G) (j k : ℤ) : a ^ j * a ^ k = a ^ k * a ^ j := by
  rw [← zpow_add, ← zpow_add, add_comm]

theorem powersSmallest (a : G) (H : Subgroup G) (ha : a ∈ H) (n : ℤ) : a ^ n ∈ H := by
  have nonneg (n : ℕ) : a ^ n ∈ H := by
    induction n with
    | zero => simpa only [pow_zero] using H.one_mem
    | succ n ih => rw [pow_succ]; exact H.mul_mem ih ha
  cases n with
  | ofNat n =>
    change a ^ (n : ℤ) ∈ H
    rw [zpow_natCast]
    exact nonneg n
  | negSucc n =>
    rw [show (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    exact H.inv_mem (nonneg _)

-- grp.foundations.intersection-of-subgroups.proof-test-in-each-member
theorem subgroupIntersection {I : Type*} (H : I → Subgroup G) :
    ∃ D : Subgroup G, (D : Set G) = ⋂ i, (H i : Set G) := by
  apply (subgroupOneStep _).mpr
  refine ⟨⟨1, Set.mem_iInter.mpr fun i => (H i).one_mem⟩, ?_⟩
  intro a ha b hb
  apply Set.mem_iInter.mpr
  intro i
  exact (H i).mul_mem (Set.mem_iInter.mp ha i) ((H i).inv_mem (Set.mem_iInter.mp hb i))

-- grp.foundations.union-of-two-subgroups.proof-pick-one-from-each-difference
theorem subgroupUnionIff (H K : Subgroup G) :
    (∃ S : Subgroup G, (S : Set G) = (H : Set G) ∪ K) ↔ H ≤ K ∨ K ≤ H := by
  classical
  constructor
  · rintro ⟨S, hS⟩
    by_contra hn
    obtain ⟨h, hh, hnK⟩ : ∃ h ∈ H, h ∉ K := by
      have none : ¬ H ≤ K := fun he => hn (Or.inl he)
      by_contra noWitness
      apply none
      intro x hx
      by_contra nx
      exact noWitness ⟨x, hx, nx⟩
    obtain ⟨k, hk, hnH⟩ : ∃ k ∈ K, k ∉ H := by
      have none : ¬ K ≤ H := fun he => hn (Or.inr he)
      by_contra noWitness
      apply none
      intro x hx
      by_contra nx
      exact noWitness ⟨x, hx, nx⟩
    have hsH : h ∈ S := show h ∈ (S : Set G) by rw [hS]; exact Or.inl hh
    have hsK : k ∈ S := show k ∈ (S : Set G) by rw [hS]; exact Or.inr hk
    have hp : h * k ∈ ((H : Set G) ∪ K) := by rw [← hS]; exact S.mul_mem hsH hsK
    rcases hp with he | he
    · have test := H.mul_mem (H.inv_mem hh) he
      rw [inv_mul_cancel_left] at test
      exact hnH test
    · have test := K.mul_mem he (K.inv_mem hk)
      rw [mul_inv_cancel_right] at test
      exact hnK test
  · rintro (he | he)
    · exact ⟨K, (Set.union_eq_right.mpr he).symm⟩
    · exact ⟨H, (Set.union_eq_left.mpr he).symm⟩

-- grp.foundations.union-of-chain.proof-two-elements-in-one-member
theorem subgroupChainUnion {I : Type*} [Nonempty I] (H : I → Subgroup G)
    (chain : ∀ i j, H i ≤ H j ∨ H j ≤ H i) :
    ∃ S : Subgroup G, (S : Set G) = ⋃ i, (H i : Set G) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  apply (subgroupOneStep _).mpr
  refine ⟨⟨1, Set.mem_iUnion.mpr ⟨i, (H i).one_mem⟩⟩, ?_⟩
  intro a ha b hb
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hb
  rcases chain j k with small | small
  · exact Set.mem_iUnion.mpr ⟨k, (H k).mul_mem (small hj) ((H k).inv_mem hk)⟩
  · exact Set.mem_iUnion.mpr ⟨j, (H j).mul_mem hj ((H j).inv_mem (small hk))⟩

section Integers

private theorem intMultipleMem (H : AddSubgroup ℤ) (n : ℤ) (hn : n ∈ H) (k : ℤ) :
    n * k ∈ H := by
  have positive (k : ℕ) : n * (k : ℤ) ∈ H := by
    induction k with
    | zero => simpa only [Nat.cast_zero, mul_zero] using H.zero_mem
    | succ k ih =>
      rw [Nat.cast_succ, mul_add, mul_one]
      exact H.add_mem ih hn
  cases k with
  | ofNat k => exact positive k
  | negSucc k =>
    rw [show (Int.negSucc k : ℤ) = -((k + 1 : ℕ) : ℤ) by omega, mul_neg]
    exact H.neg_mem (positive _)

private theorem eqMultiplesZero (H : AddSubgroup ℤ) (h : ∀ x ∈ H, x = 0) :
    ∀ x : ℤ, x ∈ H ↔ (0 : ℤ) ∣ x :=
  fun x => ⟨fun hx => zero_dvd_iff.mpr (h x hx), fun hx => (zero_dvd_iff.mp hx).symm ▸ H.zero_mem⟩

-- grp.foundations.subgroups-of-z.proof-least-positive-element
theorem integerSubgroupByDivision (H : AddSubgroup ℤ) :
    ∃ n : ℕ, ∀ x : ℤ, x ∈ H ↔ (n : ℤ) ∣ x := by
  classical
  by_cases zero : ∀ x ∈ H, x = 0
  · exact ⟨0, eqMultiplesZero H zero⟩
  push Not at zero
  obtain ⟨y, hy, hy0⟩ := zero
  have somePositive : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ H := by
    rcases lt_or_gt_of_ne hy0 with neg | pos
    · refine ⟨(-y).toNat, by omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]
      exact H.neg_mem hy
    · refine ⟨y.toNat, by omega, ?_⟩
      rw [Int.toNat_of_nonneg pos.le]
      exact hy
  let n := Nat.find somePositive
  obtain ⟨nPos, hn⟩ := Nat.find_spec somePositive
  refine ⟨n, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    let r := x % (n : ℤ)
    have hn' : 0 < (n : ℤ) := by exact_mod_cast nPos
    have decomposition : (n : ℤ) * (x / (n : ℤ)) + r = x := Int.mul_ediv_add_emod _ _
    have hr : r ∈ H := by
      have he : r = x - (n : ℤ) * (x / (n : ℤ)) := by omega
      rw [he]
      exact H.sub_mem hx (intMultipleMem H n hn _)
    have lower : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hn')
    have upper : r < (n : ℤ) := Int.emod_lt_of_pos _ hn'
    have hz : r = 0 := by
      by_contra hne
      have least := Nat.find_min' somePositive (m := r.toNat)
        ⟨by omega, Int.toNat_of_nonneg lower ▸ hr⟩
      omega
    exact ⟨x / (n : ℤ), by omega⟩
  · rintro ⟨j, rfl⟩
    exact intMultipleMem H n hn j

private def listGcd : List ℤ → ℕ
  | [] => 0
  | m :: ms => Int.gcd m (listGcd ms : ℤ)

private theorem listGcdMem (H : AddSubgroup ℤ) (xs : List ℤ) (h : ∀ x ∈ xs, x ∈ H) :
    (listGcd xs : ℤ) ∈ H := by
  induction xs with
  | nil => exact H.zero_mem
  | cons m ms ih =>
    have hm := h m List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    change (Int.gcd m (listGcd ms : ℤ) : ℤ) ∈ H
    rw [Int.gcd_eq_gcd_ab]
    exact H.add_mem (intMultipleMem H m hm _) (intMultipleMem H _ ht _)

-- grp.foundations.subgroups-of-z.proof-gcd-of-the-members
theorem integerSubgroupByListGcd (H : AddSubgroup ℤ) :
    ∃ n : ℕ, ∀ x : ℤ, x ∈ H ↔ (n : ℤ) ∣ x := by
  classical
  by_cases zero : ∀ x ∈ H, x = 0
  · exact ⟨0, eqMultiplesZero H zero⟩
  push Not at zero
  obtain ⟨a, ha, ha0⟩ := zero
  let eligible (n : ℕ) := 0 < n ∧ ∃ xs : List ℤ, (∀ x ∈ xs, x ∈ H ∧ x ≠ 0) ∧ listGcd xs = n
  have candidate : ∃ n, eligible n := by
    refine ⟨a.natAbs, Int.natAbs_pos.mpr ha0, [a], ?_, ?_⟩
    · intro x hx
      rw [List.mem_singleton] at hx
      exact hx.symm ▸ ⟨ha, ha0⟩
    · change Int.gcd a 0 = a.natAbs
      exact Int.gcd_zero_right _
  let n := Nat.find candidate
  obtain ⟨pos, xs, hxs, hGcd⟩ := Nat.find_spec candidate
  have hn : (n : ℤ) ∈ H := by
    change listGcd xs = n at hGcd
    rw [← hGcd]
    exact listGcdMem H xs (fun x hx => (hxs x hx).1)
  refine ⟨n, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    by_cases hx0 : x = 0
    · simp [hx0]
    let d := listGcd (x :: xs)
    have hd : d = Int.gcd x (n : ℤ) := by change Int.gcd x (listGcd xs : ℤ) = _; rw [hGcd]
    have dPos : 0 < d := by rw [hd]; exact Int.gcd_pos_of_ne_zero_left _ hx0
    have selected : eligible d := by
      refine ⟨dPos, x :: xs, ?_, rfl⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hx, hx0⟩
      · exact hxs _ hy
    have le := Nat.find_min' candidate selected
    have dvd : d ∣ n := by rw [hd]; exact_mod_cast Int.gcd_dvd_right x (n : ℤ)
    have equal : d = n := le_antisymm (Nat.le_of_dvd pos dvd) le
    rw [← equal, hd]
    exact Int.gcd_dvd_left _ _
  · rintro ⟨k, rfl⟩
    exact intMultipleMem H n hn k

theorem integerGeneratorUnique (n m : ℕ)
    (h : ∀ x : ℤ, (n : ℤ) ∣ x ↔ (m : ℤ) ∣ x) : n = m := by
  have a : (n : ℤ) ∣ (m : ℤ) := (h m).mpr (dvd_refl _)
  have b : (m : ℤ) ∣ (n : ℤ) := (h n).mp (dvd_refl _)
  exact Nat.dvd_antisymm (by exact_mod_cast a) (by exact_mod_cast b)

end Integers

section Examples

-- grp.foundations.pair-evens-and-rotations
example (a b : ℤ) : (2 * a) - (2 * b) = 2 * (a - b) := by ring

open Equiv in
private def rotate : Perm (Fin 4) := swap 0 1 * swap 1 2 * swap 2 3
open Equiv in
private def reflect : Perm (Fin 4) := swap 1 3

example : (∀ x, (rotate ^ (4 : ℕ)) x = x) ∧ (∀ x, (reflect ^ (2 : ℕ)) x = x) ∧
    (∀ x, (reflect * rotate) x = (rotate⁻¹ * reflect) x) ∧
    (∀ x, (reflect * (rotate * reflect)) x = (rotate ^ (3 : ℕ)) x) := by decide

-- grp.foundations.eg-subgroups-of-numbers-and-matrices
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a / b := div_pos ha hb
example (a : ℝ) (ha : a < 0) : 0 < a * a := mul_pos_of_neg_of_neg ha ha

theorem rootsClosed {C : Type*} [CommGroup C] (n : ℕ) (x y : C)
    (hx : x ^ n = 1) (hy : y ^ n = 1) : (x * y⁻¹) ^ n = 1 := by
  rw [(Commute.all x y⁻¹).mul_pow, inv_pow, hx, hy, inv_one, mul_one]

-- grp.foundations.eg-subgroups-of-small-groups
example : (List.range 6).map (fun n => n • (1 : ZMod 6)) = [0,1,2,3,4,5] ∧
    (List.range 3).map (fun n => n • (2 : ZMod 6)) = [0,2,4] ∧
    (List.range 2).map (fun n => n • (3 : ZMod 6)) = [0,3] ∧
    (List.range 3).map (fun n => n • (4 : ZMod 6)) = [0,4,2] ∧
    (List.range 6).map (fun n => n • (5 : ZMod 6)) = [0,5,4,3,2,1] ∧
    (3 : ZMod 6) - 2 = 1 ∧ (3 : ZMod 6) - 4 = 5 := by decide

example : ((1, 0) : ZMod 2 × ZMod 2) + (0, 1) = (1, 1) ∧
    ((1, 0) : ZMod 2 × ZMod 2) + (1, 1) = (0, 1) ∧
    ((0, 1) : ZMod 2 × ZMod 2) + (1, 1) = (1, 0) := by decide

-- grp.foundations.eg-powers-of-a-sixth-root-of-unity
open Complex in
example :
    let w := Complex.exp (2 * (Real.pi : ℂ) * I / 6)
    w ^ (6 : ℕ) = 1 ∧ ∀ k : ℕ, 0 < k → k < 6 → w ^ k ≠ 1 := by
  have root := Complex.isPrimitiveRoot_exp 6 (by decide)
  refine ⟨root.pow_eq_one, ?_⟩
  intro k hk hlt h
  have dvd := root.dvd_of_pow_eq_one k h
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hk dvd)

-- grp.foundations.eg-finite-groups-of-matrices
open Matrix Complex in
example :
    let a : Matrix (Fin 2) (Fin 2) ℂ := !![I,0;0,-I]
    let b : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;-1,0]
    let c : Matrix (Fin 2) (Fin 2) ℂ := !![0,I;I,0]
    a * b = c ∧ b * a = -c ∧ a * a = -1 ∧ b * b = -1 ∧ c * c = -1 ∧
      b * c = a ∧ c * a = b := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← pow_two]

-- grp.foundations.eg-rotation-scaling-matrices
open Matrix in
private def complexMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;-b,a]

theorem complexMatrixProduct (a b c d : ℝ) :
    complexMatrix a b * complexMatrix c d = complexMatrix (a * c - b * d) (a * d + b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem complexMatrixInverse (a b : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0) :
    complexMatrix a b * complexMatrix (a / (a ^ 2 + b ^ 2)) (-b / (a ^ 2 + b ^ 2)) = 1 := by
  rw [complexMatrixProduct]
  have first : a * (a / (a ^ 2 + b ^ 2)) - b * (-b / (a ^ 2 + b ^ 2)) = 1 := by
    field_simp
    ring
  have second : a * (-b / (a ^ 2 + b ^ 2)) + b * (a / (a ^ 2 + b ^ 2)) = 0 := by
    field_simp
    ring
  rw [first, second]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [complexMatrix]

-- grp.foundations.eg-chain-of-roots-of-unity
theorem dyadicRootsNest {C : Type*} [Group C] (z : C) (k : ℕ)
    (h : z ^ (2 ^ k : ℕ) = 1) : z ^ (2 ^ (k + 1) : ℕ) = 1 := by
  rw [pow_succ 2, pow_mul, h, one_pow]

-- grp.foundations.false-closed-subset-is-subgroup
example : (∀ x y : ℤ, 0 < x → 0 < y → 0 < x + y) ∧
    ¬ (0 : ℤ) < 0 ∧ ¬ ∃ x : ℤ, 0 < x ∧ 1 + x = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    omega
  · omega
  · rintro ⟨x, hx, he⟩
    omega

-- grp.foundations.false-group-needs-ambient-identity
private def evenNonzeroTen : Finset (ZMod 10) := {2,4,6,8}

example : (∀ x y : ZMod 10, x ∈ evenNonzeroTen → y ∈ evenNonzeroTen → x * y ∈ evenNonzeroTen) ∧
    (∀ x : ZMod 10, x ∈ evenNonzeroTen → 6 * x = x ∧ ∃ y : ZMod 10, y ∈ evenNonzeroTen ∧ x * y = 6) ∧
    (1 : ZMod 10) ∉ evenNonzeroTen := by decide

-- grp.foundations.false-union-of-subgroups and grp.foundations.false-never-union-of-three
private def H1 : Finset (ZMod 2 × ZMod 2) := {(0,0), (1,0)}
private def H2 : Finset (ZMod 2 × ZMod 2) := {(0,0), (0,1)}
private def H3 : Finset (ZMod 2 × ZMod 2) := {(0,0), (1,1)}

example : ((1, 0) : ZMod 2 × ZMod 2) ∈ H1 ∧ ((0, 1) : ZMod 2 × ZMod 2) ∈ H2 ∧
    (((1, 0) + (0, 1)) : ZMod 2 × ZMod 2) ∉ H1 ∪ H2 ∧
    H1 ∪ H2 ∪ H3 = Finset.univ := by decide

end Examples

section Exercises

-- x.grp.foundations.subgroups.04
theorem multiplesIncludedIff (n m : ℤ) :
    (∀ x : ℤ, n ∣ x → m ∣ x) ↔ m ∣ n := by
  constructor
  · intro h
    exact h n (dvd_refl _)
  · intro h x hx
    exact dvd_trans h hx

-- x.grp.foundations.subgroups.05
theorem sumOfMultipleSets (n m x : ℤ) :
    (∃ a b : ℤ, n ∣ a ∧ m ∣ b ∧ a + b = x) ↔ (Int.gcd n m : ℤ) ∣ x := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact dvd_add (dvd_trans (Int.gcd_dvd_left ..) ha) (dvd_trans (Int.gcd_dvd_right ..) hb)
  · rintro ⟨k, rfl⟩
    refine ⟨n * (Int.gcdA n m * k), m * (Int.gcdB n m * k), ?_, ?_, ?_⟩
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · rw [Int.gcd_eq_gcd_ab]; ring

-- x.grp.foundations.subgroups.07, translation out of a subgroup
theorem outsideTimesInside (H : Subgroup G) (a b : G) (ha : a ∉ H) (hb : b ∈ H) : a * b ∉ H := by
  intro hp
  have he := H.mul_mem hp (H.inv_mem hb)
  rw [mul_inv_cancel_right] at he
  exact ha he

-- x.grp.foundations.subgroups.13
theorem conjugateSubsetIsSubgroup (H : Subgroup G) (g : G) :
    ∃ K : Subgroup G, (K : Set G) = (fun h => g * h * g⁻¹) '' (H : Set G) := by
  apply (subgroupOneStep _).mpr
  refine ⟨⟨1, 1, H.one_mem, by simp⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨a * b⁻¹, H.mul_mem ha (H.inv_mem hb), ?_⟩
  rw [mul_inv_rev, mul_inv_rev, inv_inv]
  simp only [mul_assoc, inv_mul_cancel_left]

end Exercises

end Arche.Lessons.Foundations.Subgroups
