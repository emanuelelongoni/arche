import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.PNat.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for the fixed drills of
`dev.grp.products.homs-from-sum-commuting-images.switches`. The places are the numbers `1, 2, 3, …`,
the type `ℕ+`. A sequence with its `i`-th entry in `G i` is an element of `∀ i, G i`, multiplied (or
added) place by place, and `Pi.mulSingle i g` is the sequence with `g` at the place `i` and the
identity everywhere else. -/

namespace Arche.Drills.Items.Switches

universe u v

/-- The sequences in which only finitely many entries differ from the identity, as a subgroup of the
group of all sequences. -/
@[to_additive /-- The sequences in which only finitely many entries differ from `0`, as a
subgroup of the group of all sequences. -/]
def finProd (G : ℕ+ → Type u) [∀ i, Group (G i)] : Subgroup (∀ i, G i) where
  carrier := {f | {i | f i ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' {f g} hf hg := (Set.Finite.union hf hg).subset fun i hi => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (by rw [Pi.mul_apply, h.1, h.2, one_mul])
  inv_mem' {f} hf := by simpa using hf

/-- The first place is `1`. -/
theorem one_le_place (i : ℕ+) : 1 ≤ i := i.pos

/-- Only finitely many places come up to `N`. -/
theorem small (N : ℕ+) : {i : ℕ+ | i ≤ N}.Finite :=
  (Set.finite_Icc 1 N).subset fun i hi => ⟨(one_le_place i), hi⟩

/-- Infinitely many places come from `N` on. -/
theorem large (N : ℕ+) : {i : ℕ+ | N ≤ i}.Infinite := fun h => by
  refine Set.infinite_univ (α := ℕ+) (((small N).union h).subset fun i _ => ?_)
  exact (le_total i N).imp id id

/-- There are infinitely many primes. -/
theorem primes : {i : ℕ+ | (i : ℕ).Prime}.Infinite := by
  intro hf
  obtain ⟨N, hN⟩ := hf.bddAbove
  obtain ⟨p, hp, h⟩ := Nat.exists_infinite_primes ((N : ℕ) + 1)
  have : (⟨p, h.pos⟩ : ℕ+) ≤ N := hN h
  have : p ≤ N := this
  omega

/-! ### Finitely many places -/

/-- Drill `finitely-many-entries`. Of the five sequences of integers the first, the third and the
fifth have only finitely many entries different from `0`, the second and the fourth have not. The
first has exactly a hundred such entries, the third has six, at the places `1, 2, 3, 4, 6, 12`, and
the last has none. In the second there is a one at infinitely many places, and in the fourth every
entry after the twelfth is `12`. -/
theorem finitely_many_entries :
    (fun i : ℕ+ => if i ≤ 100 then ((i : ℕ) : ℤ) else 0) ∈ finSum (fun _ => ℤ) ∧
    (fun i : ℕ+ => if (i : ℕ).Prime then (1 : ℤ) else 0) ∉ finSum (fun _ => ℤ) ∧
    (fun i : ℕ+ => if (i : ℕ) ∣ 12 then ((i : ℕ) : ℤ) else 0) ∈ finSum (fun _ => ℤ) ∧
    (fun i : ℕ+ => (12 : ℤ) % ((i : ℕ) : ℤ)) ∉ finSum (fun _ => ℤ) ∧
    (fun _ : ℕ+ => (0 : ℤ)) ∈ finSum (fun _ => ℤ) ∧
    {i : ℕ+ | (if i ≤ 100 then ((i : ℕ) : ℤ) else 0) ≠ 0}.ncard = 100 ∧
    {i : ℕ+ | (if (i : ℕ) ∣ 12 then ((i : ℕ) : ℤ) else 0) ≠ 0} = {1, 2, 3, 4, 6, 12} ∧
    {i : ℕ+ | (if (i : ℕ).Prime then (1 : ℤ) else 0) = 1}.Infinite ∧
    ∀ i : ℕ+, 12 < i → (12 : ℤ) % ((i : ℕ) : ℤ) = 12 := by
  have pos : ∀ i : ℕ+, ((i : ℕ) : ℤ) ≠ 0 := fun i => by exact_mod_cast i.ne_zero
  have s1 : {i : ℕ+ | (if i ≤ 100 then ((i : ℕ) : ℤ) else 0) ≠ 0} = Set.Icc 1 100 := by
    ext i
    simp
  have s3 : {i : ℕ+ | (if (i : ℕ) ∣ 12 then ((i : ℕ) : ℤ) else 0) ≠ 0} = {1, 2, 3, 4, 6, 12} := by
    ext i
    have : (i : ℕ) ∣ 12 ↔ i ∈ ({1, 2, 3, 4, 6, 12} : Set ℕ+) := by
      have e : ∀ n : ℕ+, i = n ↔ (i : ℕ) = n := fun n => PNat.coe_inj.symm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, e]
      have h : (i : ℕ) ∣ 12 ↔ (i : ℕ) ∈ Nat.divisors 12 := by simp
      rw [h, show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide]
      simp
    simp [← this]
  have s2 : {i : ℕ+ | (if (i : ℕ).Prime then (1 : ℤ) else 0) = 1}.Infinite := by
    refine primes.mono fun i hi => ?_
    have hi : (i : ℕ).Prime := hi
    simp [hi]
  have s4 : ∀ i : ℕ+, 12 < i → (12 : ℤ) % ((i : ℕ) : ℤ) = 12 := fun i hi =>
    Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast PNat.coe_lt_coe _ _ |>.2 hi)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, s3, s2, s4⟩
  · exact (Set.finite_Icc (1 : ℕ+) 100).subset s1.le
  · exact fun h => s2 (Set.Finite.subset h fun i hi => by
      have hi : (if (i : ℕ).Prime then (1 : ℤ) else 0) = 1 := hi
      change (if (i : ℕ).Prime then (1 : ℤ) else 0) ≠ 0
      rw [hi]; decide)
  · exact (Set.toFinite {1, 2, 3, 4, 6, 12}).subset s3.le
  · exact fun h => large 13 (Set.Finite.subset h fun i hi => by
      change (12 : ℤ) % ((i : ℕ) : ℤ) ≠ 0
      rw [s4 i (lt_of_lt_of_le (by decide) hi)]; decide)
  · exact zero_mem _
  · rw [s1, ← Finset.coe_Icc, Set.ncard_coe_finset, PNat.card_Icc]
    rfl

/-! ### Into the direct sum -/

/-- `α` sends every `k` to a sequence with only finitely many entries different from `0`. -/
def Lands {K : Type u} [AddGroup K] {G : ℕ+ → Type v} [∀ i, AddGroup (G i)]
    (α : ∀ i, K →+ G i) : Prop := ∀ k : K, {i | α i k ≠ 0}.Finite

/-- The rational numbers, where two count as the same if their difference is a whole number, are
`AddCircle (1 : ℚ)`. A fraction becomes `0` there exactly when it is a whole number. -/
theorem circle_zero (x : ℚ) : (x : AddCircle (1 : ℚ)) = 0 ↔ ∃ n : ℤ, (n : ℚ) = x := by
  refine (AddCircle.coe_eq_zero_iff (1 : ℚ)).trans (exists_congr fun n => ?_)
  rw [zsmul_one]

/-- Drill `landing-in-the-sum`. Each line is a family of homomorphisms. In the second, the third and
the fifth line every element `k` has only finitely many images different from `0`; in the first and
the fourth `k = 1` has infinitely many. A polynomial `f` has the coefficient `0` at `X ^ i` for `i`
greater than its degree. A rational number `x` with the denominator `n` has `i! x` whole for `i ≥ n`.
In the first line the images of `1` are `1 ≠ 0` for `i ≥ 2`, in the fourth they are `i ≠ 0`. In the
second and in the fifth line there is no place that serves all elements at once. -/
theorem landing_in_the_sum :
    ¬ Lands (fun i : ℕ+ => Int.castAddHom (ZMod i)) ∧
    Lands (fun i : ℕ+ => (Polynomial.lcoeff ℤ (i : ℕ)).toAddMonoidHom) ∧
    Lands (fun i : ℕ+ => if i ≤ 10 then AddMonoidHom.id ℤ else 0) ∧
    ¬ Lands (fun i : ℕ+ => AddMonoidHom.mulLeft ((i : ℕ) : ℤ)) ∧
    Lands (fun i : ℕ+ => nsmulAddMonoidHom (α := AddCircle (1 : ℚ)) (i : ℕ).factorial) ∧
    (∀ (f : Polynomial ℤ) (i : ℕ+), f.natDegree < i → f.coeff i = 0) ∧
    (∀ (x : ℚ) (i : ℕ+), x.den ≤ i → (∃ n : ℤ, (n : ℚ) = (i : ℕ).factorial * x) ∧
      (i : ℕ).factorial • (x : AddCircle (1 : ℚ)) = 0) ∧
    (∀ i : ℕ+, 2 ≤ i → ((1 : ℤ) : ZMod i) = 1 ∧ (1 : ZMod i) ≠ 0) ∧
    (∀ N : ℕ+, ∃ f : Polynomial ℤ, ∃ i : ℕ+, N < i ∧ f.coeff i ≠ 0) ∧
    ∀ N : ℕ+, ∃ x : AddCircle (1 : ℚ), ∃ i : ℕ+, N < i ∧ (i : ℕ).factorial • x ≠ 0 := by
  have one : ∀ i : ℕ+, 2 ≤ i → ((1 : ℤ) : ZMod i) = 1 ∧ (1 : ZMod i) ≠ 0 := fun i hi => by
    have : Fact (1 < (i : ℕ)) := ⟨PNat.coe_le_coe _ _ |>.2 hi⟩
    exact ⟨Int.cast_one, one_ne_zero⟩
  have poly : ∀ (f : Polynomial ℤ) (i : ℕ+), f.natDegree < i → f.coeff i = 0 :=
    fun f i h => Polynomial.coeff_eq_zero_of_natDegree_lt h
  have whole : ∀ (x : ℚ) (i : ℕ+), x.den ≤ i → (∃ n : ℤ, (n : ℚ) = (i : ℕ).factorial * x) ∧
      (i : ℕ).factorial • (x : AddCircle (1 : ℚ)) = 0 := fun x i h => by
    have w : ∃ n : ℤ, (n : ℚ) = (i : ℕ).factorial * x := by
      obtain ⟨t, ht⟩ := Nat.dvd_factorial x.den_pos h
      refine ⟨t * x.num, ?_⟩
      rw [ht]
      push_cast
      rw [mul_comm (x.den : ℚ), mul_assoc, Rat.den_mul_eq_num]
    refine ⟨w, ?_⟩
    rw [← AddCircle.coe_nsmul, circle_zero, nsmul_eq_mul]
    exact w
  refine ⟨fun h => ?_, fun f => ?_, fun k => ?_, fun h => ?_, fun x => ?_, poly, whole, one,
    fun N => ?_, fun N => ?_⟩
  · refine large 2 ((h 1).subset fun i hi => ?_)
    change ((1 : ℤ) : ZMod i) ≠ 0
    rw [(one i hi).1]; exact (one i hi).2
  · refine (small ⟨f.natDegree + 1, by omega⟩).subset fun i hi => ?_
    by_contra hn
    refine hi (poly f i ?_)
    have : f.natDegree + 1 < (i : ℕ) := not_le.1 hn
    omega
  · refine (small 10).subset fun i hi => ?_
    by_contra hn
    have hn : ¬ i ≤ 10 := hn
    exact hi (by simp [hn])
  · refine Set.infinite_univ (α := ℕ+) ((h 1).subset fun i _ => ?_)
    change ((i : ℕ) : ℤ) * 1 ≠ 0
    simp
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine (small ⟨x.den, x.den_pos⟩).subset fun i hi => ?_
    by_contra hn
    have h : x.den < (i : ℕ) := not_le.1 hn
    exact hi (whole x i h.le).2
  · exact ⟨Polynomial.X ^ ((N + 1 : ℕ+) : ℕ), N + 1, PNat.lt_add_right N 1, by
      rw [Polynomial.coeff_X_pow_self]; exact one_ne_zero⟩
  · refine ⟨((1 / ((N + 2 : ℕ+) : ℕ).factorial : ℚ) : AddCircle (1 : ℚ)), N + 1,
      PNat.lt_add_right N 1, ?_⟩
    rw [← AddCircle.coe_nsmul, ne_eq, circle_zero, nsmul_eq_mul]
    rintro ⟨n, hn⟩
    have e : ((N + 2 : ℕ+) : ℕ).factorial = ((N : ℕ) + 2) * ((N + 1 : ℕ+) : ℕ).factorial := by
      simp only [PNat.add_coe, PNat.val_ofNat]
      exact Nat.factorial_succ _
    have f0 : (((N + 1 : ℕ+) : ℕ).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have N0 : ((N : ℕ) : ℚ) + 2 ≠ 0 := by positivity
    rw [e] at hn
    push_cast at hn f0
    field_simp at hn
    have hz : n * (((N : ℕ) : ℤ) + 2) = 1 := by exact_mod_cast hn
    have := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right _ hz)
    omega

/-! ### Which families come from one map -/

section Join

variable {G : ℕ+ → Type u} [∀ i, Group (G i)] {K : Type v} [Group K]

/-- A sequence with at most one entry different from the identity lies in the direct sum. -/
theorem single_mem (i : ℕ+) (g : G i) : Pi.mulSingle i g ∈ finProd G :=
  (Set.finite_singleton i).subset fun j hj => by
    by_contra h
    exact hj (Pi.mulSingle_eq_of_ne h g)

/-- There is a homomorphism from the direct sum that agrees with every `φ i` on `G i`. -/
def Joins (φ : ∀ i, G i →* K) : Prop :=
  ∃ Φ : finProd G →* K, ∀ i (g : G i), Φ ⟨Pi.mulSingle i g, single_mem i g⟩ = φ i g

/-- For different places, the images commute with each other. -/
def ImagesCommute (φ : ∀ i, G i →* K) : Prop :=
  ∀ i j, i ≠ j → ∀ (x : G i) (y : G j), Commute (φ i x) (φ j y)

/-- The factors `φ i (f i)` commute with each other. -/
theorem pairwise (φ : ∀ i, G i →* K) (h : ImagesCommute φ) (s : Finset ℕ+) (f : ∀ i, G i) :
    (s : Set ℕ+).Pairwise (Function.onFun Commute fun i => φ i (f i)) :=
  fun _ _ _ _ ne => h _ _ ne _ _

/-- The product of the `φ i (f i)` over a finite set of places. -/
noncomputable def prodOver (φ : ∀ i, G i →* K) (h : ImagesCommute φ) (s : Finset ℕ+) (f : ∀ i, G i) : K :=
  s.noncommProd (fun i => φ i (f i)) (pairwise φ h s f)

/-- Places with the entry `e` may be added without changing the product. -/
theorem prodOver_mono (φ : ∀ i, G i →* K) (h : ImagesCommute φ) {s t : Finset ℕ+} (f : ∀ i, G i)
    (hst : s ⊆ t) (hs : ∀ i, f i ≠ 1 → i ∈ s) : prodOver φ h s f = prodOver φ h t f := by
  have key : ∀ r : Finset ℕ+, Disjoint s r → prodOver φ h (s ∪ r) f = prodOver φ h s f := fun r hr => by
    unfold prodOver
    rw [Finset.noncommProd_union_of_disjoint hr,
      Finset.noncommProd_eq_pow_card r _ _ 1 fun i hi => ?_, one_pow, mul_one]
    have : f i = 1 := by
      by_contra hne
      exact Finset.disjoint_left.1 hr (hs i hne) hi
    rw [this, map_one]
  have := key (t \ s) Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset hst] at this
  exact this.symm

/-- There is one homomorphism that agrees with all `φ i` exactly when the images for different places
commute. -/
theorem joins_iff (φ : ∀ i, G i →* K) : Joins φ ↔ ImagesCommute φ := by
  constructor
  · rintro ⟨Φ, hΦ⟩ i j ne x y
    rw [← hΦ, ← hΦ]
    refine Commute.map ?_ Φ
    exact Subtype.ext (Pi.mulSingle_commute ne x y)
  · intro h
    let S : finProd G → Finset ℕ+ := fun f => Set.Finite.toFinset f.2
    have hS : ∀ (f : finProd G) i, f.1 i ≠ 1 → i ∈ S f := fun f i hi =>
      (Set.Finite.mem_toFinset _).2 hi
    refine ⟨MonoidHom.mk' (fun f => prodOver φ h (S f) f.1) fun f g => ?_, fun i g => ?_⟩
    · let U := S f ∪ S g ∪ S (f * g)
      change prodOver φ h (S (f * g)) (f * g).1 = prodOver φ h (S f) f.1 * prodOver φ h (S g) g.1
      rw [prodOver_mono φ h (t := U) (f * g).1 (by grind) (hS _),
        prodOver_mono φ h (t := U) f.1 (by grind) (hS _),
        prodOver_mono φ h (t := U) g.1 (by grind) (hS _)]
      unfold prodOver
      rw [← Finset.noncommProd_mul_distrib _ _ _ _ fun _ _ _ _ ne => h _ _ ne _ _]
      exact Finset.noncommProd_congr rfl (fun i _ => map_mul (φ i) _ _) _
    · change prodOver φ h (S ⟨Pi.mulSingle i g, _⟩) (Pi.mulSingle i g) = φ i g
      rw [prodOver_mono φ h (t := {i}) (Pi.mulSingle i g) ?_ (hS ⟨Pi.mulSingle i g, _⟩)]
      · unfold prodOver
        rw [Finset.noncommProd_singleton, Pi.mulSingle_eq_same]
      · intro j hj
        rw [Finset.mem_singleton]
        by_contra hne
        exact (Set.Finite.mem_toFinset _).1 hj (Pi.mulSingle_eq_of_ne hne g)

end Join

/-- The permutations of three things. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- The group with two elements. -/
abbrev C2 := Multiplicative (ZMod 2)

/-- The homomorphism from the group with two elements that sends the generator to `s`, for a
permutation `s` with `s * s = e`. -/
def toS (s : S3) (hs : s * s = 1) : C2 →* S3 where
  toFun x := if x = 1 then 1 else s
  map_one' := rfl
  map_mul' x y := by
    have : ∀ s : S3, s * s = 1 → ∀ x y : C2, (if x * y = 1 then 1 else s) =
        (if x = 1 then 1 else s) * (if y = 1 then 1 else s) := by decide
    exact this s hs x y

/-- `(1 2)`, where the three things are called `0, 1, 2`. -/
abbrev s12 : S3 := Equiv.swap 0 1

/-- `(1 3)`. -/
abbrev s13 : S3 := Equiv.swap 0 2

/-- `(1 2 3)`. -/
abbrev c123 : S3 := finRotate 3

/-- Drill `families-that-join`. For all groups `G i` and `K`, a family of homomorphisms
`φ i : G i → K` comes from one homomorphism out of the direct sum exactly when the images for
different places commute. So the families of the first, the third and the fourth line do, and those of
the second and the fifth do not. For the first two lines the groups `G i` are any groups with two
elements, and such families exist. In the first line every image is `{e, (1 2)}`, in the third it lies
in the powers of `(1 2 3)`. `(1 2)` and `(1 3)` do not commute. -/
theorem families_that_join :
    (∀ (G : ℕ+ → Type u) [∀ i, Group (G i)] (K : Type v) [Group K] (φ : ∀ i, G i →* K),
      Joins φ ↔ ImagesCommute φ) ∧
    (∀ (G : ℕ+ → Type u) [∀ i, Group (G i)], (∀ i, Nat.card (G i) = 2) → ∀ φ : ∀ i, G i →* S3,
      ((∀ i g, g ≠ 1 → φ i g = s12) →
        Joins φ ∧ ∀ i, ((φ i).range : Set S3) = {1, s12}) ∧
      ((∀ g, g ≠ 1 → φ 1 g = s12) → (∀ g, g ≠ 1 → φ 2 g = s13) →
        (∀ i, i ≠ 1 → i ≠ 2 → ∀ g, φ i g = 1) → ¬ Joins φ)) ∧
    (∀ φ : ℕ+ → Multiplicative ℤ →* S3,
      (∀ i (k : ℤ), φ i (Multiplicative.ofAdd k) = c123 ^ ((i : ℕ) * k)) →
        Joins φ ∧ ∀ i, (φ i).range ≤ Subgroup.zpowers c123) ∧
    Joins (fun i : ℕ+ => if i = 1 then MonoidHom.id S3 else 1) ∧
    ¬ Joins (fun i : ℕ+ => if i = 1 ∨ i = 2 then MonoidHom.id S3 else 1) ∧
    ((∃ φ : ℕ+ → C2 →* S3, ∀ i g, g ≠ 1 → φ i g = s12) ∧
      (∃ φ : ℕ+ → C2 →* S3, (∀ g, g ≠ 1 → φ 1 g = s12) ∧ (∀ g, g ≠ 1 → φ 2 g = s13) ∧
        ∀ i, i ≠ 1 → i ≠ 2 → ∀ g, φ i g = 1) ∧
      ∃ φ : ℕ+ → Multiplicative ℤ →* S3,
        ∀ i (k : ℤ), φ i (Multiplicative.ofAdd k) = c123 ^ ((i : ℕ) * k)) ∧
    ¬ Commute s12 s13 := by
  have nc : ¬ Commute s12 s13 := by unfold Commute SemiconjBy; decide
  have h21 : (2 : ℕ+) ≠ 1 := by decide
  refine ⟨fun G _ K _ φ => joins_iff φ, fun G _ hG φ => ⟨fun h => ?_, fun h1 h2 _ => ?_⟩,
    fun φ h => ?_, ?_, ?_, ⟨⟨fun _ => toS s12 (by decide), ?_⟩,
      ⟨fun i => if i = 1 then toS s12 (by decide) else if i = 2 then toS s13 (by decide) else 1,
        ?_, ?_, ?_⟩,
      ⟨fun i => zpowersHom S3 (c123 ^ (i : ℕ)), ?_⟩⟩, nc⟩
  · have val : ∀ i g, φ i g = 1 ∨ φ i g = s12 := fun i g => by
      by_cases hg : g = 1
      · exact .inl (by rw [hg, map_one])
      · exact .inr (h i g hg)
    refine ⟨(joins_iff φ).2 fun i j _ x y => ?_, fun i => Set.ext fun s => ⟨?_, ?_⟩⟩
    · rcases val i x with a | a <;> rcases val j y with b | b <;> simp [a, b]
    · rintro ⟨g, rfl⟩
      exact val i g
    · have : Nontrivial (G i) := by
        have : Finite (G i) := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
        exact Finite.one_lt_card_iff_nontrivial.1 (by rw [hG]; decide)
      obtain ⟨g, hg⟩ := exists_ne (1 : G i)
      rintro (rfl | rfl)
      · exact one_mem _
      · exact ⟨g, h i g hg⟩
  · have nt : ∀ i, ∃ g : G i, g ≠ 1 := fun i => by
      have : Finite (G i) := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
      have : Nontrivial (G i) := Finite.one_lt_card_iff_nontrivial.1 (by rw [hG]; decide)
      exact exists_ne 1
    obtain ⟨x, hx⟩ := nt 1
    obtain ⟨y, hy⟩ := nt 2
    intro hJ
    have := (joins_iff φ).1 hJ 1 2 h21.symm x y
    rw [h1 x hx, h2 y hy] at this
    exact nc this
  · refine ⟨(joins_iff φ).2 fun i j _ x y => ?_, ?_⟩
    · rw [← ofAdd_toAdd x, ← ofAdd_toAdd y, h, h]
      exact Commute.zpow_zpow_self _ _ _
    · rintro i _ ⟨x, rfl⟩
      rw [← ofAdd_toAdd x, h]
      exact ⟨_, rfl⟩
  · refine (joins_iff (G := fun _ => S3) _).2 fun i j ne x y => ?_
    by_cases hi : i = 1
    · have hj : j ≠ 1 := fun h => ne (hi.trans h.symm)
      simp [hj]
    · simp [hi]
  · intro hJ
    have := (joins_iff (G := fun _ => S3) _).1 hJ 1 2 h21.symm s12 s13
    simp only [true_or, or_true, ite_true] at this
    exact nc this
  · intro i g hg; exact ite_eq_right hg
  · intro g hg; exact ite_eq_right hg
  · intro g hg; simp only [h21, ite_false, ite_true]; exact ite_eq_right hg
  · intro i h1 h2 g; simp [h1, h2]
  · intro i k
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_mul, zpow_natCast]

/-! ### What the single places do not see -/

/-- A homomorphism from the group of all sequences to a group in the universe `v` is trivial as soon
as it is trivial on every single `G i`. -/
def FactorsDecide (G : ℕ+ → Type u) [∀ i, Group (G i)] : Prop :=
  ∀ (K : Type v) [Group K] (ψ : (∀ i, G i) →* K), (∀ i (g : G i), ψ (Pi.mulSingle i g) = 1) → ψ = 1

section Factors

variable (G : ℕ+ → Type u) [∀ i, Group (G i)]

/-- The direct sum is normal in the group of all sequences. -/
instance finProd_normal : (finProd G).Normal where
  conj_mem f hf h := Set.Finite.subset hf fun i hi h1 => hi (by simp [h1])

/-- A subgroup that contains every `G i` contains the direct sum. -/
theorem finProd_le (H : Subgroup (∀ i, G i)) (h : ∀ i (g : G i), Pi.mulSingle i g ∈ H) :
    finProd G ≤ H := by
  have key : ∀ (s : Finset ℕ+) (f : ∀ i, G i), (∀ i, f i ≠ 1 → i ∈ s) → f ∈ H := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro f hf
      have : f = 1 := funext fun i => by
        by_contra hi
        exact absurd (hf i hi) (Finset.notMem_empty i)
      exact this ▸ one_mem H
    | insert a s ha ih =>
      intro f hf
      have e : f = Pi.mulSingle a (f a) * Function.update f a 1 := by
        funext i
        by_cases hi : i = a
        · subst hi; simp
        · simp [hi]
      rw [e]
      refine mul_mem (h a _) (ih _ fun i hi => ?_)
      by_cases hia : i = a
      · subst hia; simp at hi
      · rw [Function.update_of_ne hia] at hi
        exact (Finset.mem_insert.1 (hf i hi)).resolve_left hia
  exact fun f hf => key (Set.Finite.toFinset hf) f fun i hi => (Set.Finite.mem_toFinset _).2 hi

/-- The `G i` generate the direct sum. -/
theorem closure_factors :
    Subgroup.closure (⋃ i, Set.range (Pi.mulSingle i : G i → ∀ j, G j)) = finProd G := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) (finProd_le G _ fun i g =>
    Subgroup.subset_closure (Set.mem_iUnion.2 ⟨i, g, rfl⟩))
  intro f hf
  obtain ⟨i, g, rfl⟩ := Set.mem_iUnion.1 hf
  exact single_mem i g

/-- The direct sum is the whole group exactly when only finitely many `G i` have more than one
element. -/
theorem finProd_top : finProd G = ⊤ ↔ {i | Nontrivial (G i)}.Finite := by
  classical
  constructor
  · intro h
    let f : ∀ i, G i := fun i => if hi : Nontrivial (G i) then (exists_ne (1 : G i)).choose else 1
    have hf : f ∈ finProd G := h ▸ Subgroup.mem_top f
    refine Set.Finite.subset hf fun i hi => ?_
    have hi : Nontrivial (G i) := hi
    change f i ≠ 1
    simp only [f, dite_eq_left hi]
    exact (exists_ne (1 : G i)).choose_spec
  · intro h
    refine (Subgroup.eq_top_iff' _).2 fun f => h.subset fun i hi => ?_
    exact ⟨⟨f i, 1, hi⟩⟩

/-- If only finitely many `G i` have more than one element, the factors decide, for groups `K` of any
universe. -/
theorem decide_of_finite (h : {i | Nontrivial (G i)}.Finite) : FactorsDecide.{u, v} G := by
  intro K _ ψ hψ
  have := finProd_le G ψ.ker fun i g => (MonoidHom.mem_ker).2 (hψ i g)
  rw [(finProd_top G).2 h] at this
  exact MonoidHom.ext fun f => (MonoidHom.mem_ker).1 (this (Subgroup.mem_top f))

/-- The map onto the quotient by the direct sum is trivial on every `G i`. It is trivial only if the
direct sum is the whole group. -/
theorem quotient_map :
    (∀ i (g : G i), QuotientGroup.mk' (finProd G) (Pi.mulSingle i g) = 1) ∧
    (QuotientGroup.mk' (finProd G) = 1 ↔ finProd G = ⊤) := by
  refine ⟨fun i g => (QuotientGroup.eq_one_iff _).2 (single_mem i g), fun h => ?_, fun h => ?_⟩
  · rw [← QuotientGroup.ker_mk' (finProd G), h, MonoidHom.ker_one]
  · refine MonoidHom.ext fun f => (QuotientGroup.eq_one_iff _).2 ?_
    rw [h]; trivial

/-- The factors decide exactly when only finitely many of them have more than one element. -/
theorem decide_iff : FactorsDecide.{u, u} G ↔ {i | Nontrivial (G i)}.Finite :=
  ⟨fun h => (finProd_top G).1 ((quotient_map G).2.1 (h _ _ (quotient_map G).1)),
    decide_of_finite G⟩

end Factors

/-- Drill `no-freedom-left`. For all groups `G 1, G 2, …`, every homomorphism from the group of all
sequences to any group that is trivial on every single `G i` is trivial, exactly when only finitely
many of the `G i` have more than one element. For the positive half the target may lie in any universe
`v`; for the negative half the quotient by the direct sum serves. The five lines of the drill follow,
for all groups of the sizes named: it holds in the second and the fourth, and fails in the first, the
third and the fifth. Groups with these sizes exist. The `G i` generate the direct sum, which is normal
and is the whole group exactly when only finitely many of the `G i` have more than one element. -/
theorem no_freedom_left :
    (∀ (G : ℕ+ → Type u) [∀ i, Group (G i)],
      (FactorsDecide.{u, u} G ↔ {i | Nontrivial (G i)}.Finite) ∧
      ({i | Nontrivial (G i)}.Finite → FactorsDecide.{u, v} G) ∧
      Subgroup.closure (⋃ i, Set.range (Pi.mulSingle i : G i → ∀ j, G j)) = finProd G ∧
      (finProd G).Normal ∧ (finProd G = ⊤ ↔ {i | Nontrivial (G i)}.Finite) ∧
      (∀ i (g : G i), QuotientGroup.mk' (finProd G) (Pi.mulSingle i g) = 1) ∧
      (QuotientGroup.mk' (finProd G) = 1 ↔ finProd G = ⊤)) ∧
    (∀ (G : ℕ+ → Type u) [∀ i, Group (G i)],
      ((∀ i, Nat.card (G i) = 2) → ¬ FactorsDecide.{u, u} G) ∧
      ((∀ i, Nat.card (G i) = if (i : ℕ) ∣ 100 then 2 else 1) → FactorsDecide.{u, v} G) ∧
      ((∀ i, Nat.card (G i) = if (i : ℕ).Prime then 2 else 1) → ¬ FactorsDecide.{u, u} G) ∧
      ((∀ i ≤ 5, Nonempty (G i ≃* Multiplicative ℤ)) → (∀ i > 5, Nat.card (G i) = 1) →
        FactorsDecide.{u, v} G) ∧
      ((∀ i, Nat.card (G i) = i) → ¬ FactorsDecide.{u, u} G)) ∧
    ∀ n : ℕ+ → ℕ, ∀ i, Nat.card (Multiplicative (ZMod (n i))) = n i := by
  have more : ∀ (H : Type u) [Group H], 2 ≤ Nat.card H → Nontrivial H := fun H _ h => by
    have : Finite H := Nat.finite_of_card_ne_zero (by omega)
    exact Finite.one_lt_card_iff_nontrivial.1 h
  have less : ∀ (H : Type u) [Group H], Nat.card H = 1 → ¬ Nontrivial H := fun H _ h => by
    have := (Nat.card_eq_one_iff_unique.1 h).1
    exact not_nontrivial H
  refine ⟨fun G _ => ⟨decide_iff G, decide_of_finite G, closure_factors G, inferInstance,
    finProd_top G, (quotient_map G).1, (quotient_map G).2⟩,
    fun G _ => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun _ h => ?_, fun h => ?_⟩,
    fun n i => Nat.card_zmod _⟩
  · rw [decide_iff]
    exact fun hf => Set.infinite_univ (α := ℕ+) (hf.subset fun i _ => more _ (h i).ge)
  · refine decide_of_finite G ((small 100).subset fun i hi => ?_)
    by_contra hn
    refine less _ ((h i).trans (ite_eq_right fun hd => hn ?_)) hi
    exact PNat.coe_le_coe _ _ |>.1 (Nat.le_of_dvd (by decide) hd)
  · rw [decide_iff]
    intro hf
    exact primes (hf.subset fun i hi => more _ ((h i).trans (ite_eq_left hi)).ge)
  · refine decide_of_finite G ((small 5).subset fun i hi => ?_)
    by_contra hn
    exact less _ (h i (not_le.1 hn)) hi
  · rw [decide_iff]
    exact fun hf => large 2 (hf.subset fun i hi =>
      more _ (by rw [h]; exact PNat.coe_le_coe _ _ |>.2 hi))

/-! ### What finitely many places cannot change -/

/-- Sequences of residues modulo `2`. -/
abbrev P := ℕ+ → ZMod 2

/-- The sequences with only finitely many ones. -/
abbrev W : AddSubgroup P := finSum fun _ => ZMod 2

/-- Deleting the first entry. -/
def drop : P →+ P where
  toFun x i := x (i + 1)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Putting a `0` in front. -/
def front : P →+ P where
  toFun x i := if i = 1 then 0 else x (i - 1)
  map_zero' := by funext i; simp
  map_add' x y := by funext i; by_cases h : i = 1 <;> simp [h]

theorem drop_front (x : P) : drop (front x) = x := by
  funext i
  change (if i + 1 = 1 then 0 else x (i + 1 - 1)) = x i
  have h : i + 1 ≠ 1 := (PNat.lt_add_left 1 i).ne'
  rw [ite_eq_right h]
  congr 1
  exact PNat.eq (by rw [PNat.sub_coe, ite_eq_left (PNat.lt_add_left 1 i)]; simp)

theorem front_drop (x : P) (i : ℕ+) (h : i ≠ 1) : front (drop x) i = x i := by
  change (if i = 1 then 0 else x (i - 1 + 1)) = x i
  rw [ite_eq_right h, PNat.sub_add_of_lt (lt_of_le_of_ne (one_le_place i) h.symm)]

theorem drop_mem : W ≤ W.comap drop := fun _ hx =>
  Set.Finite.preimage (f := fun i : ℕ+ => i + 1) (fun _ _ _ _ h => add_right_cancel h) hx

theorem front_mem : W ≤ W.comap front := fun x hx =>
  (Set.Finite.union (Set.finite_singleton 1) (Set.Finite.image (fun i : ℕ+ => i + 1) hx)).subset
    fun i hi => by
      by_cases h : i = 1
      · exact .inl h
      · refine .inr ⟨i - 1, ?_, PNat.sub_add_of_lt (lt_of_le_of_ne (one_le_place i) (Ne.symm h))⟩
        change (if i = 1 then 0 else x (i - 1)) ≠ 0 at hi
        rwa [ite_eq_right h] at hi

/-- Drill `shift-the-row`. Deleting the first entry carries `W` into `W`, so it gives a homomorphism
from `P / W` to `P / W`, and this is bijective. On `P` it is not injective. Putting a `0` in front
also carries `W` into `W`. First in front and then delete gives back the sequence; first delete and
then in front changes at most the first place. The two maps on `P / W` undo each other. -/
theorem shift_the_row :
    ∃ (hd : W ≤ W.comap drop) (hf : W ≤ W.comap front),
      Function.Bijective (QuotientAddGroup.map W W drop hd) ∧
      (∀ x : P, QuotientAddGroup.map W W drop hd (x : P ⧸ W) = ((fun i => x (i + 1) : P) : P ⧸ W)) ∧
      ¬ Function.Injective drop ∧
      (∀ x : P, drop (front x) = x) ∧
      (∀ (x : P) (i : ℕ+), i ≠ 1 → front (drop x) i = x i) ∧
      (∀ q, QuotientAddGroup.map W W drop hd (QuotientAddGroup.map W W front hf q) = q) ∧
      ∀ q, QuotientAddGroup.map W W front hf (QuotientAddGroup.map W W drop hd q) = q := by
  have a : ∀ q, QuotientAddGroup.map W W drop drop_mem
      (QuotientAddGroup.map W W front front_mem q) = q := fun q => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [QuotientAddGroup.map_mk, QuotientAddGroup.map_mk, drop_front]
  have b : ∀ q, QuotientAddGroup.map W W front front_mem
      (QuotientAddGroup.map W W drop drop_mem q) = q := fun q => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [QuotientAddGroup.map_mk, QuotientAddGroup.map_mk, QuotientAddGroup.eq]
    refine (Set.finite_singleton (1 : ℕ+)).subset fun i hi => ?_
    by_contra h
    exact hi (by rw [Pi.add_apply, Pi.neg_apply, front_drop x i h, neg_add_cancel])
  refine ⟨drop_mem, front_mem, ⟨Function.LeftInverse.injective b, Function.RightInverse.surjective a⟩,
    fun _ => rfl, fun h => ?_, drop_front, front_drop, a, b⟩
  have : drop (Pi.single 1 1) = drop 0 := by
    funext i
    exact Pi.single_eq_of_ne (PNat.lt_add_left 1 i).ne' _
  have := congrFun (h this) 1
  simp at this

end Arche.Drills.Items.Switches
