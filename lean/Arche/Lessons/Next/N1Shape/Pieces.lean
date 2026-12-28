import Arche.Lessons.MissingAlgebra.Primary.SpectrumTopology

/-! # When is the space of primes in one piece?

Certificate for `ring.spec.pieces.proof`. Cited, as in the prose: the correspondence of idempotents
with the open and closed sets (`ring.primary.spectrum-topology`) and the splitting of a ring by a
central idempotent (`ring.split.product`). -/

namespace Arche.Lessons.Next.N1Shape.Pieces

open PrimeSpectrum Arche.Lessons.MissingAlgebra.Primary.SpectrumTopology

universe u

/-- (a) The spectrum is not the union of two disjoint nonempty closed sets. -/
def OnePiece (R : Type u) [CommRing R] : Prop :=
  ¬ ∃ A B : Set (PrimeSpectrum R), IsClosed A ∧ IsClosed B ∧ A.Nonempty ∧ B.Nonempty ∧
    A ∩ B = ∅ ∧ A ∪ B = Set.univ

/-- (b) The only idempotents are `0` and `1`. -/
def TwoIdempotents (R : Type u) [CommRing R] : Prop := ∀ e : R, e ^ 2 = e → e = 0 ∨ e = 1

/-- (c) The ring is not a product of two nonzero rings. -/
def NoProduct (R : Type u) [CommRing R] : Prop :=
  ¬ ∃ (S T : Type u) (_ : Ring S) (_ : Ring T), Nontrivial S ∧ Nontrivial T ∧
    Nonempty (R ≃+* S × T)

variable {R : Type u} [CommRing R]

/-- The prime ideals that do not contain `a`. -/
def D (a : R) : Set (PrimeSpectrum R) := {P | a ∉ P.asIdeal}

theorem correspondence : Set.BijOn (D : R → Set (PrimeSpectrum R)) {e | e ^ 2 = e}
    {U | IsClopen U} := (spectrumTopology.{u, 0} R).2.2

theorem D_zero : D (0 : R) = ∅ :=
  Set.eq_empty_of_forall_notMem fun P h => h P.asIdeal.zero_mem

theorem D_one : D (1 : R) = Set.univ :=
  Set.eq_univ_of_forall fun P h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

/-- For an idempotent `D (1 - e)` is the complement of `D e`. -/
theorem D_compl {e : R} (he : e ^ 2 = e) : D (1 - e) = (D e)ᶜ := by
  ext P
  change 1 - e ∉ P.asIdeal ↔ ¬ e ∉ P.asIdeal
  rw [not_not]
  constructor
  · intro h
    refine (P.isPrime.mem_or_mem (?_ : e * (1 - e) ∈ P.asIdeal)).resolve_right h
    rw [show e * (1 - e) = 0 by linear_combination -he]
    exact P.asIdeal.zero_mem
  · intro h h'
    apply P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 _)
    simpa using P.asIdeal.add_mem h h'

theorem idem_compl {e : R} (he : e ^ 2 = e) : (1 - e) ^ 2 = 1 - e := by linear_combination he

/-- Step 1: under the correspondence `D e` is nonempty exactly if `e ≠ 0`. -/
theorem nonempty_iff {e : R} (he : e ^ 2 = e) : (D e).Nonempty ↔ e ≠ 0 := by
  rw [← Set.ne_empty_iff_nonempty, ← D_zero (R := R)]
  exact not_congr ⟨fun h => correspondence.injOn he (by simp) h, fun h => h ▸ rfl⟩

/-- Step 1: two disjoint closed sets with union `Spec R` are `D e` and `D (1 - e)` for exactly one
idempotent `e`. -/
theorem pair {A B : Set (PrimeSpectrum R)} (hA : IsClosed A) (hB : IsClosed B)
    (h : A ∩ B = ∅) (hu : A ∪ B = Set.univ) :
    ∃! e : R, e ^ 2 = e ∧ A = D e ∧ B = D (1 - e) := by
  have hc : B = Aᶜ := (IsCompl.of_eq h hu).compl_eq.symm
  have clopen : IsClopen A := ⟨hA, by rw [← isClosed_compl_iff, ← hc]; exact hB⟩
  obtain ⟨e, he, hD⟩ := correspondence.surjOn clopen
  exact ⟨e, ⟨he, hD.symm, by rw [D_compl he, hD, hc]⟩,
    fun f hf => correspondence.injOn hf.1 he (hf.2.1.symm.trans hD.symm)⟩

/-- Step 1: (a) is equivalent to (b). -/
theorem a_iff_b : OnePiece R ↔ TwoIdempotents R := by
  constructor
  · intro h e he
    by_contra! hne
    refine h ⟨D e, D (1 - e), (correspondence.mapsTo he).1,
      (correspondence.mapsTo (idem_compl he)).1, (nonempty_iff he).2 hne.1,
      (nonempty_iff (idem_compl he)).2 (sub_ne_zero.2 hne.2.symm), ?_, ?_⟩
    · rw [D_compl he, Set.inter_compl_self]
    · rw [D_compl he, Set.union_compl_self]
  · rintro h ⟨A, B, hA, hB, nA, nB, hd, hu⟩
    obtain ⟨e, ⟨he, rfl, rfl⟩, -⟩ := pair hA hB hd hu
    rcases h e he with rfl | rfl
    · exact (nonempty_iff he).1 nA rfl
    · exact (nonempty_iff (idem_compl he)).1 nB (sub_self _)

/-- Step 2: (b) is equivalent to (c). -/
theorem b_iff_c : TwoIdempotents R ↔ NoProduct R := by
  constructor
  · rintro h ⟨S, T, _, _, _, _, ⟨φ⟩⟩
    have he : φ.symm (1, 0) ^ 2 = φ.symm (1, 0) := by
      rw [← map_pow]
      congr 1
      ext <;> simp
    rcases h _ he with h0 | h1
    · have := (map_eq_zero_iff φ.symm φ.symm.injective).1 h0
      exact one_ne_zero (congrArg Prod.fst this)
    · have := (map_eq_one_iff φ.symm φ.symm.injective).1 h1
      exact zero_ne_one (congrArg Prod.snd this)
  · intro h e he
    by_contra! hne
    obtain ⟨-, -, -, -, ie, jf, p, -⟩ :=
      Arche.RingSplitting.ringProduct (e := e) (by rw [← pow_two, he]) (fun r => mul_comm e r)
    let _ := Arche.RingSplitting.factorRing e ie
    let _ := Arche.RingSplitting.factorRing (1 - e) jf
    refine h ⟨Arche.RingSplitting.part e, Arche.RingSplitting.part (1 - e), inferInstance,
      inferInstance, ?_, ?_, ⟨?_⟩⟩
    · exact ⟨⟨e, Arche.RingSplitting.generator e⟩, 0, fun h => hne.1 (congrArg Subtype.val h)⟩
    · exact ⟨⟨1 - e, Arche.RingSplitting.generator _⟩, 0,
        fun h => hne.2 (sub_eq_zero.1 (congrArg Subtype.val h)).symm⟩
    · exact { toEquiv := p.toEquiv, map_mul' := p.map_mul, map_add' := p.map_add }

/-- Step 3: a domain. -/
theorem of_domain [IsDomain R] : OnePiece R := a_iff_b.2 fun e he => by
  have h : e * (1 - e) = 0 := by linear_combination -he
  exact (mul_eq_zero.1 h).imp_right fun h => (sub_eq_zero.1 h).symm

/-- Step 3: the only maximal ideal belongs to every nonempty closed set. -/
theorem of_unique_maximal (h : ∃! M : Ideal R, M.IsMaximal) : OnePiece R := by
  obtain ⟨M, hM, only⟩ := h
  have key : ∀ A : Set (PrimeSpectrum R), IsClosed A → A.Nonempty → ⟨M, hM.isPrime⟩ ∈ A := by
    rintro A hA ⟨P, hP⟩
    obtain ⟨I, rfl⟩ := (isClosed_iff_zeroLocus_ideal A).1 hA
    obtain ⟨M', hM', hle⟩ := Ideal.exists_le_maximal _ P.isPrime.ne_top
    obtain rfl := only M' hM'
    exact fun x hx => hle (hP hx)
  rintro ⟨A, B, hA, hB, nA, nB, hd, -⟩
  have both : (⟨M, hM.isPrime⟩ : PrimeSpectrum R) ∈ A ∩ B := ⟨key A hA nA, key B hB nB⟩
  rw [hd] at both
  exact both

/-- Certifies `ring.spec.pieces.proof`: the three conditions are equivalent, and they hold for a
domain and for a ring with exactly one maximal ideal. -/
theorem pieces (R : Type u) [CommRing R] [Nontrivial R] :
    (OnePiece R ↔ TwoIdempotents R) ∧ (TwoIdempotents R ↔ NoProduct R) ∧
    (IsDomain R → OnePiece R) ∧ ((∃! M : Ideal R, M.IsMaximal) → OnePiece R) :=
  ⟨a_iff_b, b_iff_c, fun _ => of_domain, of_unique_maximal⟩

end Arche.Lessons.Next.N1Shape.Pieces
