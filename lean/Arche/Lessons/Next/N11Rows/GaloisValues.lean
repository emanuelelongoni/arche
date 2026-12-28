import Arche.Lessons.GroupProofs.ExtensionsCharacters1.OrthogonalityAverage
import Arche.Lessons.Characters.Integers
import Arche.Lessons.Galois.Cyclotomic
import Arche.Lessons.Permutations.Conjugacy

/-!
# Galois symmetry of the values of a character

The automorphisms of `ℚ(ζ)`, `ζ = e^{2πi/n}`, carry `χ(g)` to `χ(g^j)` when `g` has order `n`. Two
consequences: an irreducible character of degree above one has a zero, and a character has an integer
value at an element that is conjugate to its powers with coprime exponents.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.GaloisValues
open Module Representation Finset IntermediateField
open Arche.Lessons.GroupProofs.ExtensionsCharacters1
open scoped ComplexConjugate

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The root of unity `e^{2πi/n}`. -/
def ζ (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

lemma primitive (n : ℕ) [NeZero n] : IsPrimitiveRoot (ζ n) n :=
  Complex.isPrimitiveRoot_exp n (NeZero.ne n)

/-- The eigenvalues of `g` are `ζ^{a₁}, …, ζ^{a_d}`, and `χ(g^j) = ∑ ζ^{j aᵢ}`. -/
lemma powerValues [Finite G] (ρ : Representation ℂ G V) (g : G) :
    ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (a : Fin (finrank ℂ V) → ℕ),
      (∀ i, ρ g (b i) = ζ (orderOf g) ^ a i • b i) ∧
      ∀ j : ℕ, ρ.character (g ^ j) = ∑ i, ζ (orderOf g) ^ (j * a i) := by
  have : NeZero (orderOf g) := ⟨(orderOf_pos g).ne'⟩
  obtain ⟨b, c, hc, root⟩ := CharacterValues.eigenbasis ρ g
  have ex (i) : ∃ a : ℕ, ζ (orderOf g) ^ a = c i := by
    obtain ⟨a, -, ha⟩ := (primitive (orderOf g)).eq_pow_of_pow_eq_one (root i)
    exact ⟨a, ha⟩
  choose a ha using ex
  refine ⟨b, a, fun i => by rw [ha, hc], fun j => ?_⟩
  refine Shared.trace_diagonal b _ _ fun i => ?_
  rw [mul_comm, pow_mul, ha]
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_smul, hc, smul_smul, pow_succ]

/-- The values are algebraic integers, as sums of roots of unity. -/
lemma integral [Finite G] (ρ : Representation ℂ G V) (g : G) (j : ℕ) :
    IsIntegral ℤ (ρ.character (g ^ j)) := by
  have : NeZero (orderOf g) := ⟨(orderOf_pos g).ne'⟩
  obtain ⟨b, a, -, h⟩ := powerValues ρ g
  rw [h]
  exact IsIntegral.sum _ fun i _ => ((primitive (orderOf g)).isIntegral (orderOf_pos g)).pow _

/-- The step that both proofs share. The values `χ(g^m)` lie in `ℚ(ζ)`, and each automorphism `σ` of
`ℚ(ζ)` is one of the `σ_j` with `j` coprime to `n`, which carry `χ(g^m)` to `χ(g^{jm})`. -/
lemma galoisAction [Finite G] (ρ : Representation ℂ G V) (g : G) :
    ∃ x : ℕ → ℚ⟮ζ (orderOf g)⟯, (∀ m, (x m : ℂ) = ρ.character (g ^ m)) ∧
      ∀ s : Gal(ℚ⟮ζ (orderOf g)⟯/ℚ), ∃ j : ℕ, 1 ≤ j ∧ j.Coprime (orderOf g) ∧
        ∀ m, s (x m) = x (j * m) := by
  have : NeZero (orderOf g) := ⟨(orderOf_pos g).ne'⟩
  obtain ⟨b, a, -, h⟩ := powerValues ρ g
  obtain ⟨-, -, -, e, he⟩ := Galois.Cyclotomic.cyclotomicField (orderOf g)
  let w : ℚ⟮ζ (orderOf g)⟯ := AdjoinSimple.gen ℚ (ζ (orderOf g))
  have w1 : w ^ orderOf g = 1 := Subtype.ext (by simpa [w] using (primitive (orderOf g)).pow_eq_one)
  refine ⟨fun m => ∑ i, w ^ (m * a i), fun m => by rw [h]; simp [w], fun s => ?_⟩
  refine ⟨(e s : ZMod (orderOf g)).val + orderOf g, by have := orderOf_pos g; omega, ?_, fun m => ?_⟩
  · simpa using ZMod.val_coe_unit_coprime (e s)
  · have hs : s w = w ^ ((e s : ZMod (orderOf g)).val + orderOf g) := by
      rw [pow_add, w1, mul_one]; exact he s
    simp only [map_sum, map_pow, hs, ← pow_mul, mul_assoc]

/-- `ℚ(ζ)/ℚ` is a Galois extension. So a number in `ℚ(ζ)` that all automorphisms fix is rational, and
if it is an algebraic integer it is an integer. -/
lemma integerOfFixed (n : ℕ) [NeZero n] (y : ℚ⟮ζ n⟯) (fixed : ∀ s : Gal(ℚ⟮ζ n⟯/ℚ), s y = y)
    (int : IsIntegral ℤ (y : ℂ)) : ∃ m : ℤ, (y : ℂ) = m := by
  obtain ⟨-, -, gal, -⟩ := Galois.Cyclotomic.cyclotomicField n
  have : IsGalois ℚ ℚ⟮ζ n⟯ := gal
  have : FiniteDimensional ℚ ℚ⟮ζ n⟯ :=
    adjoin.finiteDimensional ((primitive n).isIntegral (NeZero.pos n)).tower_top
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed y).mpr fixed
  have hy : (y : ℂ) = q := by rw [← hq]; simp
  obtain ⟨m, hm⟩ := Characters.Integers.integers.2.2 q (hy ▸ int)
  exact ⟨m, by rw [hy, ← hm]; simp⟩

/-! ### Values that are integers -/

/-- Step 1. -/
lemma integerValue [Finite G] (g : G)
    (conjugate : ∀ j : ℕ, 1 ≤ j → j.Coprime (orderOf g) → IsConj g (g ^ j))
    (ρ : Representation ℂ G V) : ∃ m : ℤ, ρ.character g = m := by
  have : NeZero (orderOf g) := ⟨(orderOf_pos g).ne'⟩
  obtain ⟨x, hx, act⟩ := galoisAction ρ g
  have h1 : (x 1 : ℂ) = ρ.character g := by rw [hx, pow_one]
  rw [← h1]
  refine integerOfFixed _ _ (fun s => ?_) (by rw [hx]; exact integral ρ g 1)
  obtain ⟨j, pos, cop, hj⟩ := act s
  obtain ⟨t, ht⟩ := isConj_iff.mp (conjugate j pos cop)
  apply Subtype.ext
  rw [hj, mul_one, hx, h1, ← ht, CharacterProperties.class_function]

/-- Certifies `grp.rows.rational-class.proof`. -/
theorem rationalClass :
    (∀ {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (g : G), (∀ j : ℕ, 1 ≤ j → j.Coprime (orderOf g) → IsConj g (g ^ j)) →
      ∀ ρ : Representation ℂ G V, ∃ m : ℤ, ρ.character g = m) ∧
    (∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (Equiv.Perm (Fin m)) V) (g : Equiv.Perm (Fin m)),
      ∃ k : ℤ, ρ.character g = k) := by
  refine ⟨fun g h ρ => integerValue g h ρ, fun m _ _ _ _ ρ g => integerValue g (fun j _ cop => ?_) ρ⟩
  -- Step 2
  have := Permutations.Conjugacy.conjugacyCoprimePowers g (j : ℤ) (by simpa using cop.symm)
  simpa using this

/-! ### Every row of degree above one has a zero -/

/-- The numbers `j < n` that are coprime to `n`. For `n > 1` they satisfy `1 ≤ j`. -/
def J (n : ℕ) : Finset ℕ := (range n).filter fun j => j.Coprime n

lemma mem_J {n j : ℕ} : j ∈ J n ↔ j < n ∧ j.Coprime n := by simp [J]

/-- Multiplication by a number that is coprime to `n` permutes `J` modulo `n`. -/
lemma permute {n k : ℕ} (pos : 0 < n) (cop : k.Coprime n) :
    Set.InjOn (fun j => k * j % n) (J n) ∧ (J n).image (fun j => k * j % n) = J n := by
  have inj : Set.InjOn (fun j => k * j % n) (J n) := by
    intro i hi j hj h
    have : i ≡ j [MOD n] := Nat.ModEq.cancel_left_of_coprime cop.symm h
    exact this.eq_of_lt_of_lt (mem_J.mp hi).1 (mem_J.mp hj).1
  refine ⟨inj, eq_of_subset_of_card_le (fun i hi => ?_) (card_image_of_injOn inj).ge⟩
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  refine mem_J.mpr ⟨Nat.mod_lt _ pos, ?_⟩
  have : (k * j).Coprime n := cop.mul_left (mem_J.mp hj).2
  exact (Nat.mod_modEq (k * j) n).gcd_eq.trans this

/-- Step 1: the product of the values at the `c^j` is a nonzero integer, so `∏ |χ(c^j)|² ≥ 1`. -/
lemma productBound [Finite G] (ρ : Representation ℂ G V) (nonzero : ∀ g, ρ.character g ≠ 0) (c : G) :
    1 ≤ ∏ j ∈ J (orderOf c), ‖ρ.character (c ^ j)‖ ^ 2 := by
  have : NeZero (orderOf c) := ⟨(orderOf_pos c).ne'⟩
  obtain ⟨x, hx, act⟩ := galoisAction ρ c
  have val : ((∏ j ∈ J (orderOf c), x j : ℚ⟮ζ (orderOf c)⟯) : ℂ) =
      ∏ j ∈ J (orderOf c), ρ.character (c ^ j) := by
    rw [← prod_congr rfl fun j _ => hx j]
    exact map_prod (ℚ⟮ζ (orderOf c)⟯).val _ _
  obtain ⟨m, hm⟩ := integerOfFixed (orderOf c) (∏ j ∈ J (orderOf c), x j) (fun s => by
    obtain ⟨k, -, cop, hk⟩ := act s
    obtain ⟨inj, im⟩ := permute (orderOf_pos c) cop
    have red (j : ℕ) : x (k * j) = x (k * j % orderOf c) :=
      Subtype.ext (by rw [hx, hx, pow_mod_orderOf])
    rw [map_prod]
    conv_rhs => rw [← im, prod_image inj]
    exact prod_congr rfl fun j _ => (hk j).trans (red j))
    (by rw [val]; exact IsIntegral.prod _ fun j _ => integral ρ c j)
  rw [val] at hm
  have ne : m ≠ 0 := by
    rintro rfl
    exact prod_ne_zero_iff.mpr (fun j _ => nonzero (c ^ j)) (by simpa using hm)
  have one : (1 : ℝ) ≤ ‖(m : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs ne
  rw [prod_pow, ← norm_prod, hm]
  exact one_le_pow₀ one

/-- Step 2: by the inequality of the means, numbers `≥ 0` with product at least `1` have a sum that is at
least their number. -/
lemma sumBound {ι : Type*} (s : Finset ι) (f : ι → ℝ) (pos : ∀ i ∈ s, 0 ≤ f i)
    (h : 1 ≤ ∏ i ∈ s, f i) : (s.card : ℝ) ≤ ∑ i ∈ s, f i := by
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp
  have c : (0 : ℝ) < s.card := by exact_mod_cast ne.card_pos
  have am := Real.geom_mean_le_arith_mean s (fun _ => 1) f (fun _ _ => zero_le_one) (by simpa using c) pos
  simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one, one_mul] at am
  exact (one_le_div c).mp ((Real.one_le_rpow h (inv_nonneg.mpr c.le)).trans am)

open scoped Classical in
/-- The elements `c^j` with `j ∈ J` are the generators of `⟨c⟩`, each once. -/
lemma generators [Fintype G] (c : G) : Set.InjOn (fun j => c ^ j) (J (orderOf c)) ∧
    (J (orderOf c)).image (fun j => c ^ j) =
      univ.filter fun g => Subgroup.zpowers g = Subgroup.zpowers c := by
  constructor
  · intro i hi j hj h
    exact pow_injOn_Iio_orderOf (mem_J.mp hi).1 (mem_J.mp hj).1 h
  · ext g
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine Subgroup.eq_of_le_of_card_ge
        (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers c j)) ?_
      rw [Nat.card_zpowers, Nat.card_zpowers, (mem_J.mp hj).2.symm.orderOf_pow]
    · intro h
      have mem : g ∈ Subgroup.zpowers c := h ▸ Subgroup.mem_zpowers g
      obtain ⟨j, lt, rfl⟩ : ∃ j < orderOf c, c ^ j = g := by
        simpa using mem_zpowers_iff_mem_range_orderOf.mp mem
      refine ⟨j, mem_J.mpr ⟨lt, ?_⟩, rfl⟩
      have o : orderOf (c ^ j) = orderOf c := by
        rw [← Nat.card_zpowers, ← Nat.card_zpowers, h]
      rw [orderOf_pow] at o
      exact Nat.coprime_comm.mp ((Nat.div_eq_self.mp o).resolve_left (orderOf_pos c).ne')

open scoped Classical in
/-- Step 3: the sum over all elements other than `e`, by the cyclic subgroups that they generate. -/
lemma sumOverCyclic [Fintype G] (ρ : Representation ℂ G V) (nonzero : ∀ g, ρ.character g ≠ 0) :
    (Fintype.card G : ℝ) - 1 ≤ ∑ g ∈ univ.erase (1 : G), ‖ρ.character g‖ ^ 2 := by
  have maps : ∀ g ∈ univ.erase (1 : G),
      Subgroup.zpowers g ∈ (univ.erase (1 : G)).image Subgroup.zpowers :=
    fun g hg => mem_image_of_mem _ hg
  have card : (Fintype.card G : ℝ) - 1 = ((univ.erase (1 : G)).card : ℝ) := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [card, ← sum_fiberwise_of_maps_to maps, card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  refine sum_le_sum fun H hH => ?_
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hH
  have fibre : (univ.erase (1 : G)).filter (fun g => Subgroup.zpowers g = Subgroup.zpowers c) =
      (J (orderOf c)).image fun j => c ^ j := by
    rw [(generators c).2]
    ext g
    simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, and_iff_right_iff_imp]
    rintro h rfl
    rw [Subgroup.zpowers_one_eq_bot, eq_comm, Subgroup.zpowers_eq_bot] at h
    exact (mem_erase.mp hc).1 h
  rw [fibre, card_image_of_injOn (generators c).1, sum_image (generators c).1]
  exact sumBound _ _ (fun _ _ => sq_nonneg _) (productBound ρ nonzero c)

/-- By orthogonality the sum of `|χ(g)|²` over all `g` is `|G|`. -/
lemma total [Fintype G] (ρ : Representation ℂ G V) [IsIrreducible ρ] :
    ∑ g, ‖ρ.character g‖ ^ 2 = (Fintype.card G : ℝ) := by
  have h := (OrthogonalityAverage.orthogonality_by_averaging ρ ρ).1 ⟨Representation.Equiv.refl ρ⟩
  rw [Shared.ip, inv_mul_eq_one₀ (Shared.card_ne G)] at h
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h.symm

open scoped ComplexOrder in
/-- Certifies `grp.rows.has-zero.proof`. -/
theorem hasZero {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsIrreducible ρ]
    (degree : 1 < ρ.character 1) : ∃ g, ρ.character g = 0 := by
  classical
  by_contra! nonzero
  have := Fintype.ofFinite G
  have rest := sumOverCyclic ρ nonzero
  have all := total ρ
  rw [← add_sum_erase _ _ (mem_univ (1 : G))] at all
  rw [char_one] at degree all
  have d : (1 : ℝ) < finrank ℂ V := by exact_mod_cast degree
  rw [Complex.norm_natCast] at all
  nlinarith

end Arche.Lessons.Next.N11Rows.GaloisValues
