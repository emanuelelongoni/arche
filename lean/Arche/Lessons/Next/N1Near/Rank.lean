import Arche.Lessons.Rank.Minors

/-!
# The rank of a matrix at each prime ideal

Certificate for `ring.near.rank.proof`.  The field `k(P) = R_P / P R_P` is Mathlib's
`P.ResidueField`, and the theorem on minors that the prose cites is
`Arche.Lessons.Rank.Minors.minors`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N1Near.Rank

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- `d` is an `r`-minor of `A`: the determinant for a choice of `r` rows and `r` columns. -/
def IsMinor (A : Matrix (Fin m) (Fin n) R) (r : ℕ) (d : R) : Prop :=
  ∃ (i : Fin r ↪ Fin m) (j : Fin r ↪ Fin n), (A.submatrix i j).det = d

/-- `r_A(P)`, the rank of the image of `A` over `k(P)`. -/
noncomputable def rankAt (A : Matrix (Fin m) (Fin n) R) (P : Ideal R) [P.IsPrime] : ℕ :=
  (A.map (algebraMap R P.ResidueField)).rank

/-- Step 1: the minors of the image of `A` in a field are the images of the minors.  So the rank
of the image is at least `r` exactly if some `r`-minor does not become `0`. -/
theorem image_rank {K : Type*} [Field K] (φ : R →+* K) (A : Matrix (Fin m) (Fin n) R) (r : ℕ) :
    r ≤ (A.map φ).rank ↔ ∃ d, IsMinor A r d ∧ φ d ≠ 0 := by
  have image (i : Fin r ↪ Fin m) (j : Fin r ↪ Fin n) :
      ((A.map φ).submatrix i j).det = φ (A.submatrix i j).det := (RingHom.map_det φ _).symm
  rw [← Arche.Lessons.Rank.Minors.minors]
  constructor
  · rintro ⟨i, j, h⟩
    exact ⟨_, ⟨i, j, rfl⟩, image i j ▸ h⟩
  · rintro ⟨_, ⟨i, j, rfl⟩, h⟩
    exact ⟨i, j, (image i j).symm ▸ h⟩

/-- Step 1: part (a). -/
theorem at_least (A : Matrix (Fin m) (Fin n) R) (P : Ideal R) [P.IsPrime] (r : ℕ) :
    r ≤ rankAt A P ↔ ∃ d, IsMinor A r d ∧ d ∉ P := by
  simp only [rankAt, image_rank, ne_eq, Ideal.algebraMap_residueField_eq_zero]

/-- Step 2: part (b). -/
theorem smaller (A : Matrix (Fin m) (Fin n) R) {P Q : Ideal R} [P.IsPrime] [Q.IsPrime]
    (h : Q ≤ P) : rankAt A P ≤ rankAt A Q := by
  obtain ⟨d, hd, hP⟩ := (at_least A P _).mp le_rfl
  exact (at_least A Q _).mpr ⟨d, hd, fun hQ => hP (h hQ)⟩

/-- Step 3: if the kernel of a homomorphism to a field is `P`, then the field may take the place
of `k(P)`. -/
theorem in_field {K : Type*} [Field K] (φ : R →+* K) (P : Ideal R) [P.IsPrime]
    (h : ∀ d, φ d = 0 ↔ d ∈ P) (A : Matrix (Fin m) (Fin n) R) : (A.map φ).rank = rankAt A P :=
  eq_of_forall_le_iff fun r => by simp only [image_rank, at_least, ne_eq, h]

/-- Step 3: part (c). -/
theorem integers (A : Matrix (Fin m) (Fin n) ℤ) :
    (∀ (p : ℕ) [Fact p.Prime], (A.map (Int.castRingHom (ZMod p))).rank ≤
      (A.map (Int.castRingHom ℚ)).rank) ∧
    {p : ℕ | ∃ _ : Fact p.Prime, (A.map (Int.castRingHom (ZMod p))).rank ≠
      (A.map (Int.castRingHom ℚ)).rank}.Finite := by
  have zero (d : ℤ) : Int.castRingHom ℚ d = 0 ↔ d ∈ (⊥ : Ideal ℤ) := by simp
  have atp (p : ℕ) (d : ℤ) :
      Int.castRingHom (ZMod p) d = 0 ↔ d ∈ Ideal.span {(p : ℤ)} := by
    rw [Ideal.mem_span_singleton]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd d p
  have le (p : ℕ) [hp : Fact p.Prime] : (A.map (Int.castRingHom (ZMod p))).rank ≤
      (A.map (Int.castRingHom ℚ)).rank := by
    have : (Ideal.span {(p : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp.out)
    rw [in_field _ _ (atp p), in_field _ _ zero]
    exact smaller A bot_le
  refine ⟨fun p _ => le p, ?_⟩
  obtain ⟨d, hd, h0⟩ := (image_rank (Int.castRingHom ℚ) A _).mp le_rfl
  have d0 : d ≠ 0 := fun h => h0 (by rw [h, map_zero])
  refine d.natAbs.divisors.finite_toSet.subset ?_
  rintro p ⟨hp, hne⟩
  refine Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨?_, Int.natAbs_ne_zero.mpr d0⟩)
  by_contra hn
  refine hne (le_antisymm (le p) ((image_rank _ A _).mpr ⟨d, hd, fun h => hn ?_⟩))
  exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h)

/-- **ring.near.rank.proof**: (a), with the union of the sets `D(d)`; (b); (c). -/
theorem certificate (A : Matrix (Fin m) (Fin n) R) :
    (∀ (r : ℕ) (P : Ideal R) [P.IsPrime], 1 ≤ r →
      (r ≤ rankAt A P ↔ ∃ d, IsMinor A r d ∧ d ∉ P)) ∧
    (∀ r : ℕ, 1 ≤ r → {P : PrimeSpectrum R | r ≤ rankAt A P.asIdeal} =
      ⋃ d ∈ {d | IsMinor A r d}, (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum R))) ∧
    (∀ (P Q : Ideal R) [P.IsPrime] [Q.IsPrime], Q ≤ P → rankAt A P ≤ rankAt A Q) ∧
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
      (∀ (p : ℕ) [Fact p.Prime], (A.map (Int.castRingHom (ZMod p))).rank ≤
        (A.map (Int.castRingHom ℚ)).rank) ∧
      {p : ℕ | ∃ _ : Fact p.Prime, (A.map (Int.castRingHom (ZMod p))).rank ≠
        (A.map (Int.castRingHom ℚ)).rank}.Finite := by
  refine ⟨fun r P _ _ => at_least A P r, fun r _ => ?_, fun P Q _ _ => smaller A,
    fun _ _ A => integers A⟩
  ext P
  simp [at_least]

end Arche.Lessons.Next.N1Near.Rank
