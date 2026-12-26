import Arche.Lessons.Characters.OrderPCubed
import Arche.Lessons.Characters.SquareRoots
import Arche.Lessons.Characters.Integers
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared

/-!
Burnside's theorem that `16` divides `|G| - k` for a group of odd order with `k` conjugacy classes, and
the groups with `21` elements. The file follows `grp.rows.odd-order-sixteen.proof`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.OddOrder
open Representation Module Finset
open scoped Classical ComplexConjugate
open Characters.Shared (conjugate)
open Characters.Integers (integers)
open Characters.DegreeDivides (degreeDivides)
open Characters.GroupAlgebra (groupAlgebra)
open Characters.SquareRoots (dualSimple)
open Characters.OrderPCubed.Enumeration (act moduleIso)

/-! ### Pairs under an involution without fixed points -/

section Pairs
variable {ι : Type*} [Fintype ι]

/-- One element from each pair `{x, σ x}` in `s`: the one with the smaller number. -/
def half (s : Finset ι) (σ : ι → ι) : Finset ι :=
  s.filter fun x => Fintype.equivFin ι x < Fintype.equivFin ι (σ x)

lemma sum_half {M : Type*} [AddCommMonoid M] {s : Finset ι} {σ : ι → ι} (mem : ∀ x ∈ s, σ x ∈ s)
    (inv : ∀ x ∈ s, σ (σ x) = x) (ne : ∀ x ∈ s, σ x ≠ x) (f : ι → M) :
    ∑ x ∈ s, f x = ∑ x ∈ half s σ, (f x + f (σ x)) := by
  rw [sum_add_distrib, half, ← sum_filter_add_sum_filter_not s
    (fun x => Fintype.equivFin ι x < Fintype.equivFin ι (σ x))]
  congr 1
  refine sum_bij' (fun x _ => σ x) (fun x _ => σ x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hs, h⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem x hs, ?_⟩
    rw [inv x hs]
    exact lt_of_le_of_ne (not_lt.mp h) fun e => ne x hs ((Fintype.equivFin ι).injective e)
  · intro x hx
    obtain ⟨hs, h⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem x hs, ?_⟩
    rw [inv x hs]
    exact not_lt.mpr h.le
  · intro x hx; exact inv x (mem_filter.mp hx).1
  · intro x hx; exact inv x (mem_filter.mp hx).1
  · intro x hx; rw [inv x (mem_filter.mp hx).1]
end Pairs

/-! ### Step 1: only the trivial character is real -/

section Real
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsIrreducible ρ]

omit [FiniteDimensional ℂ V] in
/-- The inner product of a character that is not trivial with the trivial character is zero. -/
lemma sum_eq_zero (hn : ρ.character ≠ 1) : ∑ g, ρ.character g = 0 := by
  have hG : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let := invertibleOfNonzero hG
  have := GroupProofs.ExtensionsCharacters2.Shared.irreducible_of_line (finrank_self ℂ)
    (trivial ℂ G ℂ)
  have one : (trivial ℂ G ℂ).character = 1 := by
    funext g
    change LinearMap.trace ℂ ℂ LinearMap.id = 1
    rw [LinearMap.trace_id, finrank_self, Nat.cast_one]
  have orth := char_orthonormal ρ (trivial ℂ G ℂ)
  rw [ite_eq_right (fun ⟨e⟩ => hn ((char_iso e).symm.trans one)), one] at orth
  simpa [hG] using orth

omit [Fintype G] in
/-- In a group of odd order only `e` is its own inverse. -/
lemma inv_ne [Finite G] (hodd : Odd (Nat.card G)) {g : G} (hg : g ≠ 1) : g⁻¹ ≠ g := by
  intro h
  apply hg
  have two : g ^ 2 = 1 := by rw [sq]; nth_rewrite 1 [← h]; exact inv_mul_cancel g
  have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one two) (orderOf_dvd_natCard g)
  rw [(Nat.coprime_two_left.mpr hodd).gcd_eq_one] at this
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp this)

/-- Step 1: an irreducible character with only real values is the trivial one. -/
theorem real_trivial (hodd : Odd (Nat.card G)) (real : ∀ g, conj (ρ.character g) = ρ.character g) :
    ρ.character = 1 := by
  by_contra hn
  have zero := sum_eq_zero ρ hn
  -- the sum of one value for each pair `{g, g⁻¹}`
  let s := ∑ g ∈ half (univ.erase (1 : G)) (·⁻¹), ρ.character g
  have total : 0 = ρ.character 1 + 2 * s := by
    rw [← zero, ← add_sum_erase univ _ (mem_univ (1 : G)), sum_half (σ := (·⁻¹))
      (fun g hg => by simpa using hg) (fun g _ => inv_inv g)
      (fun g hg => inv_ne hodd (mem_erase.mp hg).1), mul_sum]
    congr 1
    refine sum_congr rfl fun g _ => ?_
    rw [← conjugate, real, two_mul]
  have integral : IsIntegral ℤ s := IsIntegral.sum _ fun g _ => ρ.isIntegral_character g
  have rational : s = ((-(finrank ℂ V : ℚ) / 2 : ℚ) : ℂ) := by
    rw [char_one] at total
    push_cast
    linear_combination -total / 2
  obtain ⟨m, hm⟩ := integers.2.2 _ (rational ▸ integral)
  have even : (finrank ℂ V : ℤ) = 2 * -m := by
    have : (finrank ℂ V : ℚ) = 2 * -m := by linear_combination 2 * hm
    exact_mod_cast this
  have two : 2 ∣ finrank ℂ V := by exact_mod_cast Dvd.intro _ even.symm
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (two.trans (degreeDivides ρ)))
end Real

/-! ### The list of the irreducible representations -/

universe v

/-- `grp.chars.group-algebra` in the words of representations: finitely many irreducible
representations, known from their characters, that contain every irreducible character, with the sum of
the squares and the number of classes. -/
lemma list (G : Type v) [Group G] [Fintype G] :
    ∃ (J : Type v) (_ : Fintype J) (W : J → Type v) (_ : ∀ i, AddCommGroup (W i))
      (_ : ∀ i, Module ℂ (W i)) (_ : ∀ i, FiniteDimensional ℂ (W i))
      (R : ∀ i, Representation ℂ G (W i)) (_ : ∀ i, IsIrreducible (R i)),
      (∀ i j, (R i).character = (R j).character → i = j) ∧
      (∀ (V : Type v) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (τ : Representation ℂ G V) [IsIrreducible τ], ∃ i, (R i).character = τ.character) ∧
      Nat.card G = ∑ i, finrank ℂ (W i) ^ 2 ∧ Fintype.card J = Nat.card (ConjClasses G) := by
  obtain ⟨J, ft, S, d, simple, sep, all, deg, _, squares, card⟩ := groupAlgebra G
  let R (i) := act (G := G) (S i)
  have fd (i) : FiniteDimensional ℂ (S i) :=
    Module.Finite.of_injective ((S i).subtype.restrictScalars ℂ) (S i).subtype_injective
  have irr (i) : IsIrreducible (R i) := by
    rw [irreducible_iff_isSimpleModule_asModule]
    have := simple i
    exact IsSimpleModule.congr (moduleIso (G := G) (S i))
  refine ⟨J, ft, fun i => S i, inferInstance, inferInstance, fd, R, irr, fun i j h => ?_,
    fun V _ _ _ τ _ => ?_, ?_, ?_⟩
  · -- equal characters belong to isomorphic representations, by orthogonality
    have hG : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    let := invertibleOfNonzero hG
    have one := char_orthonormal (R j) (R j)
    rw [ite_eq_left ⟨Representation.Equiv.refl _⟩] at one
    have two := char_orthonormal (R j) (R i)
    rw [h, one] at two
    obtain ⟨u⟩ : Nonempty (Representation.Equiv (R i) (R j)) := by
      by_contra no
      rw [ite_eq_right no] at two
      exact one_ne_zero two
    let L := IntertwiningMap.equivLinearMapAsModule (R i) (R j) u.toIntertwiningMap
    let E := LinearEquiv.ofBijective L (show Function.Bijective L from u.toLinearEquiv.bijective)
    exact sep _ _ ⟨(moduleIso (G := G) (S i)).symm.trans (E.trans (moduleIso (G := G) (S j)))⟩
  · obtain ⟨i, ⟨u⟩⟩ := all τ.asModule
    let E := (moduleIso (G := G) (S i)).trans u
    let f := (IntertwiningMap.equivLinearMapAsModule (R i) τ).symm E.toLinearMap
    exact ⟨i, char_iso (f.ofBijective (show Function.Bijective f from E.bijective))⟩
  · rw [Nat.card_eq_fintype_card, squares]
    exact sum_congr rfl fun i _ => by rw [deg]
  · rw [card, Nat.card_eq_fintype_card]

/-! ### Step 2: the other characters come in pairs -/

/-- For an odd number `d` the number `d² - 1` is divisible by `8`. -/
lemma eight_dvd {d : ℕ} (hd : Odd d) : (8 : ℤ) ∣ (d : ℤ) ^ 2 - 1 := by
  obtain ⟨c, rfl⟩ := hd
  have eq : ((2 * c + 1 : ℕ) : ℤ) ^ 2 - 1 = 4 * (c * (c + 1)) := by push_cast; ring
  obtain ⟨e, he⟩ := (Int.even_mul_succ_self c).two_dvd
  exact ⟨e, by rw [eq, he]; ring⟩

/-- Step 2: `k = 1 + 2m` and `|G| = 1 + 2 ∑ dᵢ²` with `m` odd degrees `dᵢ`. -/
lemma pairs (G : Type v) [Group G] [Fintype G] (hodd : Odd (Nat.card G)) :
    ∃ (J : Type v) (t : Finset J) (d : J → ℕ), (∀ i ∈ t, Odd (d i)) ∧
      Nat.card (ConjClasses G) = 1 + 2 * t.card ∧ Nat.card G = 1 + 2 * ∑ i ∈ t, d i ^ 2 := by
  obtain ⟨J, _, W, _, _, _, R, _, sep, all, squares, card⟩ := list G
  -- the trivial character
  obtain ⟨o, ho⟩ : ∃ o, (R o).character = 1 := by
    have line : finrank ℂ (ULift.{v} ℂ) = 1 := by
      rw [ULift.moduleEquiv.finrank_eq, finrank_self]
    have := GroupProofs.ExtensionsCharacters2.Shared.irreducible_of_line line
      (trivial ℂ G (ULift.{v} ℂ))
    obtain ⟨o, ho⟩ := all _ (trivial ℂ G (ULift.{v} ℂ))
    refine ⟨o, ho.trans (funext fun g => ?_)⟩
    change LinearMap.trace ℂ _ LinearMap.id = 1
    rw [LinearMap.trace_id, line, Nat.cast_one]
  -- the conjugate character is the character of the dual representation
  have bar (i : J) : ∃ j, ∀ g, (R j).character g = conj ((R i).character g) := by
    have := dualSimple (R i)
    obtain ⟨j, hj⟩ := all _ (R i).dual
    exact ⟨j, fun g => by rw [hj, char_dual, conjugate]⟩
  choose σ hσ using bar
  have inv (i) : σ (σ i) = i := sep _ _ (funext fun g => by rw [hσ, hσ, Complex.conj_conj])
  have fixed : σ o = o := sep _ _ (funext fun g => by rw [hσ, ho]; simp)
  -- `χ ≠ conj χ` by Step 1
  have ne (i) (hi : i ≠ o) : σ i ≠ i := fun h =>
    hi (sep _ _ ((real_trivial (R i) hodd fun g => by rw [← hσ, h]).trans ho.symm))
  have mem (i) (hi : i ∈ univ.erase o) : σ i ∈ univ.erase o := by
    refine mem_erase.mpr ⟨fun h => (mem_erase.mp hi).1 ?_, mem_univ _⟩
    rw [← inv i, h, fixed]
  let d (i : J) := finrank ℂ (W i)
  have dσ (i) : d (σ i) = d i := by
    have := hσ i 1
    rw [char_one, char_one, Complex.conj_natCast] at this
    exact_mod_cast this
  have d1 : d o = 1 := by
    have := congrFun ho 1
    rw [char_one, Pi.one_apply] at this
    exact_mod_cast this
  have split (f : J → ℕ) : ∑ i, f i = f o + ∑ i ∈ half (univ.erase o) σ, (f i + f (σ i)) := by
    rw [← add_sum_erase univ f (mem_univ o), sum_half mem (fun i _ => inv i)
      (fun i hi => ne i (mem_erase.mp hi).1)]
  refine ⟨J, half (univ.erase o) σ, d, fun i _ => hodd.of_dvd_nat (degreeDivides (R i)), ?_, ?_⟩
  · rw [← card, ← card_univ, card_eq_sum_ones, split]
    simp [mul_comm]
  · rw [squares, split]
    change d o ^ 2 + ∑ i ∈ _, (d i ^ 2 + d (σ i) ^ 2) = _
    simp_rw [dσ, d1, ← two_mul, ← mul_sum, one_pow]

/-- The first part: `16` divides `|G| - k`. -/
theorem sixteen_dvd (G : Type v) [Group G] [Fintype G] (hodd : Odd (Nat.card G)) :
    (16 : ℤ) ∣ (Nat.card G : ℤ) - Nat.card (ConjClasses G) := by
  obtain ⟨J, t, d, odd, k, n⟩ := pairs G hodd
  have eq : (Nat.card G : ℤ) - Nat.card (ConjClasses G) = 2 * ∑ i ∈ t, ((d i : ℤ) ^ 2 - 1) := by
    rw [k, n, sum_sub_distrib]
    push_cast
    simp
    ring
  rw [eq, show (16 : ℤ) = 2 * 8 by norm_num]
  exact mul_dvd_mul_left 2 (dvd_sum fun i hi => eight_dvd (odd i hi))

/-! ### Step 3: twenty-one elements -/

/-- A group that is not commutative has fewer classes than elements. -/
lemma classes_lt (G : Type*) [Group G] [Finite G] (na : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (ConjClasses G) < Nat.card G := by
  refine lt_of_le_of_ne (Nat.card_le_card_of_surjective _ ConjClasses.mk_surjective) fun h => na ?_
  have inj := ((Nat.bijective_iff_surjective_and_card (ConjClasses.mk (α := G))).mpr
    ⟨ConjClasses.mk_surjective, h.symm⟩).1
  intro a b
  have : a * b * a⁻¹ = b := inj (Characters.Shared.conjMk a b)
  exact mul_inv_eq_iff_eq_mul.mp this

/-- The pairs `(b, i)`, read as the maps `x ↦ 2 ^ i x + b` of `ℤ/7`. -/
@[ext] structure Maps where
  b : ZMod 7
  i : ZMod 3

namespace Maps
/-- The factor `2 ^ i`. -/
def pow (i : ZMod 3) : ZMod 7 := 2 ^ i.val
lemma pow_add : ∀ i j, pow (i + j) = pow i * pow j := by unfold pow; decide
lemma pow_zero : pow 0 = 1 := by unfold pow; decide

instance : Group Maps where
  mul x y := ⟨pow x.i * y.b + x.b, x.i + y.i⟩
  one := ⟨0, 0⟩
  inv x := ⟨-(pow (-x.i) * x.b), -x.i⟩
  mul_assoc x y z := Maps.ext
    (show pow (x.i + y.i) * z.b + (pow x.i * y.b + x.b) = pow x.i * (pow y.i * z.b + y.b) + x.b by
      rw [pow_add]; ring) (add_assoc _ _ _)
  one_mul x := Maps.ext (show pow 0 * x.b + 0 = x.b by rw [pow_zero]; ring) (zero_add _)
  mul_one x := Maps.ext (show pow x.i * 0 + x.b = x.b by ring) (add_zero _)
  inv_mul_cancel x := Maps.ext (show pow (-x.i) * x.b + -(pow (-x.i) * x.b) = 0 by ring)
    (neg_add_cancel _)

lemma card : Nat.card Maps = 21 := by
  let e : Maps ≃ ZMod 7 × ZMod 3 :=
    ⟨fun x => (x.b, x.i), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

lemma not_comm : ¬ ∀ a b : Maps, a * b = b * a := by
  intro h
  have : pow 0 * 0 + 1 = pow 1 * 1 + 0 := congrArg Maps.b (h ⟨1, 0⟩ ⟨0, 1⟩)
  revert this
  unfold pow
  decide
end Maps

/-- Certifies `grp.rows.odd-order-sixteen.proof`: Burnside's congruence, and the example of the groups
with `21` elements. The last part adds that such a group exists. -/
theorem odd_order_sixteen :
    (∀ (G : Type v) [Group G] [Finite G], Odd (Nat.card G) →
      (16 : ℤ) ∣ (Nat.card G : ℤ) - Nat.card (ConjClasses G)) ∧
    (∀ (G : Type v) [Group G], Nat.card G = 21 → (¬ ∀ a b : G, a * b = b * a) →
      Nat.card (ConjClasses G) < 21 ∧ Nat.card (ConjClasses G) = 5) ∧
    ∃ (G : Type) (_ : Group G), Nat.card G = 21 ∧ ¬ ∀ a b : G, a * b = b * a := by
  refine ⟨fun G _ _ hodd => ?_, fun G _ h na => ?_, Maps, inferInstance, Maps.card, Maps.not_comm⟩
  · let := Fintype.ofFinite G
    exact sixteen_dvd G hodd
  · have : Finite G := Nat.finite_of_card_ne_zero (by rw [h]; norm_num)
    let := Fintype.ofFinite G
    have lt := classes_lt G na
    have dvd := sixteen_dvd G (by rw [h]; decide)
    rw [h] at lt dvd
    refine ⟨lt, ?_⟩
    omega

end Arche.Lessons.Next.N11Rows.OddOrder
