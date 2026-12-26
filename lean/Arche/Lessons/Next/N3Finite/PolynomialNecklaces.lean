import Arche.Lessons.Catalogue.Actions.Necklaces
import Arche.Lessons.Next.N3Finite.Digits
import Arche.Lessons.Next.N3Finite.SharedC

/-! The monic irreducible polynomials whose degree divides `n` over a field with `q` elements
correspond to the necklaces with `n` beads in `q` colours. -/

namespace Arche.Lessons.Next.N3Finite.PolynomialNecklaces

open Polynomial Finset OrbitPolynomial SharedC Catalogue.Actions.Necklaces

/-- The monic irreducible polynomials in `F[X]` whose degree divides `n`. -/
abbrev Poly (F : Type*) [Field F] (n : ℕ) :=
  {P : F[X] // P.Monic ∧ Irreducible P ∧ P.natDegree ∣ n}

/-- A necklace: a class of colourings of the `n` beads in `q` colours up to rotation. -/
abbrev Necklace (n q : ℕ) := MulAction.orbitRel.Quotient (Rot n) (Colouring n q)

/-- The number of different rotations of a necklace: the number of colourings in its class. -/
noncomputable def rotations {n q : ℕ} (N : Necklace n q) : ℕ := N.orbit.ncard

section
variable {K : Type*} [Field K] [Finite K] {m q : ℕ}

/-- The element of `K` that belongs to a colouring, whose colours are read as digits. -/
def ofColouring (a : Kˣ) (f : Colouring (m + 1) q) : K := Digits.elt (n := m + 1) a f

lemma bij (hK : Nat.card K = q ^ (m + 1)) (a : Kˣ) (ha : ∀ y : Kˣ, y ∈ Subgroup.zpowers a) :
    Function.Bijective (ofColouring a : Colouring (m + 1) q → K) :=
  Digits.bijective hK a ha

lemma gen_inv (i : ZMod (m + 1)) : (gen (m + 1))⁻¹ • i = i - 1 := by
  rw [inv_smul_eq_iff]
  have := gen_pow (n := m + 1) 1 (i - 1)
  rw [pow_one, Nat.cast_one, sub_add_cancel] at this
  exact this.symm

/-- The rotation of the beads by one place is the rotation of the word. -/
lemma gen_smul (f : Colouring (m + 1) q) : gen (m + 1) • f = Digits.rot (n := m + 1) f :=
  funext fun i => congrArg f (gen_inv i)

/-- `φ` becomes the rotation by one place, and `φ ^ j` the rotation by `j` places. -/
lemma ofColouring_smul (hK : Nat.card K = q ^ (m + 1)) (a : Kˣ)
    (ha : ∀ y : Kˣ, y ∈ Subgroup.zpowers a) (f : Colouring (m + 1) q) (j : ℕ) :
    ofColouring a (gen (m + 1) ^ j • f) = ofColouring a f ^ q ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_smul, gen_smul, pow_succ, pow_mul, ← ih]
    exact (Digits.power (n := m + 1) hK a ha _).symm

/-- Step 1. The orbit of a colouring under the rotations becomes the orbit of `φ`. -/
lemma image_orbit (hK : Nat.card K = q ^ (m + 1)) (a : Kˣ)
    (ha : ∀ y : Kˣ, y ∈ Subgroup.zpowers a) (f : Colouring (m + 1) q) :
    ofColouring a '' MulAction.orbit (Rot (m + 1)) f = orbit q (ofColouring a f) := by
  ext y
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    obtain ⟨j, rfl⟩ := exists_pow g
    exact ⟨j, (ofColouring_smul hK a ha f j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨gen (m + 1) ^ j, rfl⟩, ofColouring_smul hK a ha f j⟩

lemma same_necklace (hK : Nat.card K = q ^ (m + 1)) (a : Kˣ)
    (ha : ∀ y : Kˣ, y ∈ Subgroup.zpowers a) (f g : Colouring (m + 1) q) :
    (Quotient.mk'' f : Necklace (m + 1) q) = Quotient.mk'' g ↔
      ∃ i : ℕ, ofColouring a f = ofColouring a g ^ q ^ i := by
  rw [Quotient.eq'', MulAction.orbitRel_apply]
  constructor
  · intro h
    have : ofColouring a f ∈ orbit q (ofColouring a g) :=
      image_orbit hK a ha g ▸ Set.mem_image_of_mem _ h
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, hi⟩
    have : ofColouring a f ∈ ofColouring a '' MulAction.orbit (Rot (m + 1)) g :=
      image_orbit hK a ha g ▸ ⟨i, hi.symm⟩
    exact (bij hK a ha).1.mem_set_image.mp this

/-- An orbit of `φ` with `d` elements becomes a necklace with `d` different rotations. -/
lemma rotations_mk (hK : Nat.card K = q ^ (m + 1)) (a : Kˣ)
    (ha : ∀ y : Kˣ, y ∈ Subgroup.zpowers a) (f : Colouring (m + 1) q) :
    rotations (Quotient.mk'' f : Necklace (m + 1) q) = (orbit q (ofColouring a f)).ncard := by
  rw [← image_orbit hK a ha f, Set.ncard_image_of_injective _ (bij hK a ha).1]
  rfl
end

/-- Steps 1 and 2 together. -/
lemma correspondence (F : Type*) [Field F] [Finite F] {n q : ℕ} (hn : 1 ≤ n)
    (hF : Nat.card F = q) :
    ∃ e : Poly F n ≃ Necklace n q, ∀ P, rotations (e P) = P.1.natDegree := by
  obtain _ | m := n
  · omega
  obtain ⟨K, _, _, _, hK⟩ := exists_extension F (Nat.succ_ne_zero m)
  rw [hF] at hK
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := Kˣ)
  have B := bij hK a ha
  -- a root of each polynomial, as a colouring
  have r : ∀ P : Poly F (m + 1), ∃ f : Colouring (m + 1) q,
      minpoly F (ofColouring a f) = P.1 := by
    rintro ⟨P, mon, irr, deg⟩
    obtain ⟨x, hx⟩ := exists_root (K := K) hF hK irr deg
    obtain ⟨f, rfl⟩ := B.2 x
    exact ⟨f, (minpoly.eq_of_irreducible_of_monic irr hx mon).symm⟩
  choose c hc using r
  let e : Poly F (m + 1) → Necklace (m + 1) q := fun P => Quotient.mk'' (c P)
  have he : Function.Bijective e := by
    constructor
    · intro P Q h
      apply Subtype.ext
      rw [← hc P, ← hc Q]
      exact ((minpoly_eq_iff hF hK _ _).mpr ((same_necklace hK a ha _ _).mp h)).symm
    · intro N
      induction N using Quotient.inductionOn with
      | h f =>
        have int : IsIntegral F (ofColouring a f) := .of_finite F _
        refine ⟨⟨minpoly F (ofColouring a f), minpoly.monic int, minpoly.irreducible int,
          degree_dvd hF hK _⟩, ?_⟩
        refine (same_necklace hK a ha _ _).mpr ((minpoly_eq_iff hF hK _ _).mp (Eq.symm ?_))
        exact hc ⟨minpoly F (ofColouring a f), _⟩
  refine ⟨Equiv.ofBijective e he, fun P => ?_⟩
  change rotations (Quotient.mk'' (c P) : Necklace (m + 1) q) = _
  rw [rotations_mk hK a ha, orbit_card (F := F) hF (isPeriod_degree hF hK _), hc]

/-- The polynomials whose degree divides `n`, counted by their degrees. -/
lemma card_poly (F : Type*) [Field F] [Finite F] {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (Poly F n) = ∑ d ∈ n.divisors, numIrr F d := by
  classical
  choose s hs card using exists_finset F
  have h : ∀ P : F[X], P ∈ n.divisors.biUnion s ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ∣ n := by
    intro P
    simp only [mem_biUnion, hs, Nat.mem_divisors]
    exact ⟨fun ⟨d, hd, h1, h2, h3⟩ => ⟨h1, h2, h3 ▸ hd.1⟩,
      fun ⟨h1, h2, h3⟩ => ⟨_, ⟨h3, by omega⟩, h1, h2, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card, Fintype.card_coe,
    card_biUnion]
  · exact sum_congr rfl fun d _ => card d
  · intro d _ d' _ ne
    refine disjoint_left.mpr fun P h h' => ne ?_
    rw [← ((hs d P).mp h).2.2, ← ((hs d' P).mp h').2.2]

/-- Certifies `fld.power.necklaces.proof`. The field `F` has `q` elements and `n ≥ 1`. The polynomials
are as many as the necklaces. One bijection takes the polynomials of degree `d` to the necklaces with
exactly `d` different rotations, for every `d`. The last part is the formula. -/
theorem main (F : Type*) [Field F] [Finite F] {n q : ℕ} (hn : 1 ≤ n) (hF : Nat.card F = q) :
    Nat.card (Poly F n) = Nat.card (Necklace n q) ∧
    (∃ e : Poly F n ≃ Necklace n q, ∀ P, rotations (e P) = P.1.natDegree) ∧
    (∀ d, d ∣ n → numIrr F d = Nat.card {N : Necklace n q // rotations N = d}) ∧
    ((∑ d ∈ n.divisors, numIrr F d : ℕ) : ℚ) =
      1 / n * ∑ d ∈ n.divisors, (Nat.totient d : ℚ) * (q : ℚ) ^ (n / d) := by
  obtain ⟨e, he⟩ := correspondence F hn hF
  have : NeZero n := ⟨by omega⟩
  refine ⟨Nat.card_congr e, ⟨e, he⟩, fun d hd => ?_, ?_⟩
  · refine Nat.card_congr (Equiv.trans ?_ (e.subtypeEquiv (p := fun P => P.1.natDegree = d)
      fun P => by rw [he]))
    exact {
      toFun := fun P => ⟨⟨P.1, P.2.1, P.2.2.1, P.2.2.2.symm ▸ hd⟩, P.2.2.2⟩
      invFun := fun P => ⟨P.1.1, P.1.2.1, P.1.2.2.1, P.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · rw [← card_poly F hn, Nat.card_congr e]
    exact (by_cycles n q).1

end Arche.Lessons.Next.N3Finite.PolynomialNecklaces
