import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
# The units modulo a product of pairwise coprime numbers

Reduction modulo each factor is an isomorphism from the units modulo `m₁ ⋯ mᵣ` to the product of the
unit groups. Surjectivity is proved twice: by counting residues, and by an explicit preimage.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.UnitsModuloProducts

variable {r : ℕ}

/-- The theorem for all lists `m` of pairwise coprime positive integers: the rule sending the class of
an integer `u` to the list of its classes is an isomorphism of unit groups, Euler's function is
multiplicative, and the case of powers of distinct primes. -/
def Decomposition : Prop :=
  (∀ (r : ℕ) (m : Fin r → ℕ), (∀ i, 0 < m i) → Pairwise (fun i j => (m i).Coprime (m j)) →
    (∃ ρ : (ZMod (∏ i, m i))ˣ ≃* ∀ i, (ZMod (m i))ˣ,
      ∀ (x : (ZMod (∏ i, m i))ˣ) (u : ℤ), (x : ZMod (∏ i, m i)) = u →
        ∀ i, ((ρ x i : (ZMod (m i))ˣ) : ZMod (m i)) = u) ∧
    Nat.totient (∏ i, m i) = ∏ i, Nat.totient (m i)) ∧
  (∀ (r : ℕ) (p k : Fin r → ℕ), (∀ i, (p i).Prime) → Function.Injective p →
    Nonempty ((ZMod (∏ i, p i ^ k i))ˣ ≃* ∀ i, (ZMod (p i ^ k i))ˣ))

/-- Reduction modulo each factor, as a homomorphism of unit groups. -/
def reduction (m : Fin r → ℕ) : (ZMod (∏ i, m i))ˣ →* ∀ i, (ZMod (m i))ˣ :=
  MonoidHom.pi fun i => ZMod.unitsMap (Finset.dvd_prod_of_mem m (Finset.mem_univ i))

theorem reduction_class (m : Fin r → ℕ) (x : (ZMod (∏ i, m i))ˣ) (u : ℤ)
    (h : (x : ZMod (∏ i, m i)) = u) (i : Fin r) :
    ((reduction m x i : (ZMod (m i))ˣ) : ZMod (m i)) = u := by
  change ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i)) x = u
  rw [h, map_intCast]

/-- Fact (i), by induction: pairwise coprime numbers that divide `x` have a product that divides
`x`. -/
theorem prod_dvd {m : Fin r → ℕ} (coprime : Pairwise fun i j => (m i).Coprime (m j)) {x : ℤ}
    (dvd : ∀ i, (m i : ℤ) ∣ x) : ((∏ i, m i : ℕ) : ℤ) ∣ x := by
  have step : ∀ s : Finset (Fin r), ((∏ i ∈ s, m i : ℕ) : ℤ) ∣ x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have cop : (m i).Coprime (∏ j ∈ s, m j) :=
        Nat.Coprime.prod_right fun j hj => coprime fun e => hi (e ▸ hj)
      rw [Finset.prod_insert hi, Nat.cast_mul]
      exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr cop) (dvd i) ih
  exact step Finset.univ

/-- Fact (ii), used in one direction: an integer coprime to every factor is a unit modulo the
product. So a common solution of the congruences is a preimage. -/
theorem exists_preimage {m : Fin r → ℕ} (y : ∀ i, (ZMod (m i))ˣ) (x : ℤ)
    (solves : ∀ i, (x : ZMod (m i)) = y i) : ∃ z, reduction m z = y := by
  have cop : IsCoprime ((∏ i, m i : ℕ) : ℤ) x := by
    rw [Nat.cast_prod]
    refine IsCoprime.prod_left fun i _ => (ZMod.isUnit_intCast_iff_isCoprime x (m i)).mp ?_
    rw [solves i]
    exact (y i).isUnit
  obtain ⟨z, hz⟩ := (ZMod.isUnit_intCast_iff_isCoprime x _).mpr cop
  refine ⟨z, funext fun i => Units.ext ?_⟩
  rw [reduction_class m z x hz i, solves i]

/-- The kernel is trivial: `u ≡ 1` modulo every factor gives `u ≡ 1` modulo the product. -/
theorem reduction_injective {m : Fin r → ℕ} (coprime : Pairwise fun i j => (m i).Coprime (m j)) :
    Function.Injective (reduction m) := by
  refine (injective_iff_map_eq_one _).mpr fun x hx => Units.ext ?_
  obtain ⟨u, hu⟩ := ZMod.intCast_surjective (x : ZMod (∏ i, m i))
  have dvd : ∀ i, (m i : ℤ) ∣ u - 1 := fun i => by
    have := reduction_class m x u hu.symm i
    rw [hx] at this
    rw [← CharP.intCast_eq_zero_iff (ZMod (m i)) (m i), Int.cast_sub, ← this]
    simp
  have := (CharP.intCast_eq_zero_iff (ZMod (∏ i, m i)) (∏ i, m i) _).mpr (prod_dvd coprime dvd)
  rw [Int.cast_sub, Int.cast_one, sub_eq_zero] at this
  rw [← hu, this, Units.val_one]

/-- Both proofs end in the same way: an isomorphism, a comparison of orders, and prime powers. -/
theorem decomposition_of_surjective
    (surj : ∀ (r : ℕ) (m : Fin r → ℕ), (∀ i, 0 < m i) → Pairwise (fun i j => (m i).Coprime (m j)) →
      Function.Surjective (reduction m)) : Decomposition := by
  have main : ∀ (r : ℕ) (m : Fin r → ℕ), (∀ i, 0 < m i) →
      Pairwise (fun i j => (m i).Coprime (m j)) →
      ∃ ρ : (ZMod (∏ i, m i))ˣ ≃* ∀ i, (ZMod (m i))ˣ,
        ∀ (x : (ZMod (∏ i, m i))ˣ) (u : ℤ), (x : ZMod (∏ i, m i)) = u →
          ∀ i, ((ρ x i : (ZMod (m i))ˣ) : ZMod (m i)) = u := fun r m pos coprime =>
    ⟨MulEquiv.ofBijective (reduction m) ⟨reduction_injective coprime, surj r m pos coprime⟩,
      reduction_class m⟩
  refine ⟨fun r m pos coprime => ⟨main r m pos coprime, ?_⟩, fun r p k prime distinct => ?_⟩
  · obtain ⟨ρ, -⟩ := main r m pos coprime
    have (i : Fin r) : NeZero (m i) := ⟨(pos i).ne'⟩
    have : NeZero (∏ i, m i) := ⟨(Finset.prod_pos fun i _ => pos i).ne'⟩
    have card := Nat.card_congr ρ.toEquiv
    rw [Nat.card_pi] at card
    simpa only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using card
  · obtain ⟨ρ, -⟩ := main r (fun i => p i ^ k i) (fun i => pow_pos (prime i).pos _)
      fun i j ne => Nat.Coprime.pow _ _
        ((Nat.coprime_primes (prime i) (prime j)).mpr fun e => ne (distinct e))
    exact ⟨ρ⟩

/-- `grp.homs.units-mod-n-decomposition.proof-injective-then-count`: on all residues reduction is an
injective map between sets with `m₁ ⋯ mᵣ` elements, so it is surjective; a residue that reduces to
units is a unit. -/
theorem decomposition_by_counting : Decomposition := by
  refine decomposition_of_surjective fun r m pos coprime y => ?_
  have (i : Fin r) : NeZero (m i) := ⟨(pos i).ne'⟩
  have : NeZero (∏ i, m i) := ⟨(Finset.prod_pos fun i _ => pos i).ne'⟩
  let σ : ZMod (∏ i, m i) → ∀ i, ZMod (m i) := fun x i =>
    ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i)) x
  have value : ∀ (u : ℤ) (i : Fin r), σ u i = u := fun u i => map_intCast _ u
  have injective : Function.Injective σ := by
    intro a b eq
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective b
    have dvd : ∀ i, (m i : ℤ) ∣ x - z := fun i => by
      have := congrFun eq i
      rw [value, value] at this
      rw [← CharP.intCast_eq_zero_iff (ZMod (m i)) (m i), Int.cast_sub, this, sub_self]
    have := (CharP.intCast_eq_zero_iff (ZMod (∏ i, m i)) (∏ i, m i) _).mpr (prod_dvd coprime dvd)
    rwa [Int.cast_sub, sub_eq_zero] at this
  have size : Fintype.card (ZMod (∏ i, m i)) = Fintype.card (∀ i, ZMod (m i)) := by
    rw [Fintype.card_pi, ZMod.card]
    exact Finset.prod_congr rfl fun i _ => (ZMod.card (m i)).symm
  obtain ⟨a, ha⟩ := ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨injective, size⟩).2
    fun i => (y i : ZMod (m i))
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective a
  exact exists_preimage y x fun i => (value x i).symm.trans (congrFun ha i)

/-- `grp.homs.units-mod-n-decomposition.proof-build-the-preimage`: Bezout's identity gives `Eᵢ` equal to
`1` modulo `mᵢ` and to `0` modulo the other factors, and `∑ uᵢ Eᵢ` is the preimage. -/
theorem decomposition_by_preimage : Decomposition := by
  refine decomposition_of_surjective fun r m _ coprime y => ?_
  let M : Fin r → ℕ := fun i => ∏ j ∈ Finset.univ.erase i, m j
  have bezout : ∀ i, ∃ t s : ℤ, t * M i + s * m i = 1 := fun i => by
    have cop : (M i).Coprime (m i) :=
      Nat.Coprime.prod_left fun j hj => coprime (Finset.ne_of_mem_erase hj)
    exact Nat.isCoprime_iff_coprime.mpr cop
  choose t s bez using bezout
  choose u hu using fun i => ZMod.intCast_surjective (y i : ZMod (m i))
  have one : ∀ j, ((t j * M j : ℤ) : ZMod (m j)) = 1 := fun j => by
    have := congrArg (Int.cast : ℤ → ZMod (m j)) (bez j)
    simpa using this
  have zero : ∀ i j, i ≠ j → ((t i * M i : ℤ) : ZMod (m j)) = 0 := fun i j ne => by
    refine (CharP.intCast_eq_zero_iff (ZMod (m j)) (m j) _).mpr (Dvd.dvd.mul_left ?_ _)
    exact Int.natCast_dvd_natCast.mpr
      (Finset.dvd_prod_of_mem m (Finset.mem_erase.mpr ⟨ne.symm, Finset.mem_univ j⟩))
  refine exists_preimage y (∑ i, u i * (t i * M i)) fun j => ?_
  rw [Int.cast_sum, Finset.sum_eq_single j]
  · rw [Int.cast_mul, one, mul_one, hu]
  · intro i _ ne
    rw [Int.cast_mul, zero i j ne, mul_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

end Arche.Lessons.GroupProofs.Homomorphisms.UnitsModuloProducts
