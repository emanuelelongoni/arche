import Mathlib

namespace Arche.Lessons.CommutativeRings.Dimension
open Ideal

variable {A B : Type*} [CommRing A] [CommRing B]

/-- ring.comm.dimension.proof (a). Contract strict chains and lift one prime at a time. -/
theorem integralDim [Algebra A B] [Algebra.IsIntegral A B]
    (inj : Function.Injective (algebraMap A B)) : ringKrullDim B = ringKrullDim A := by
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B))
    intro p q h
    exact Ideal.IsIntegral.under_lt_under (show p.asIdeal < q.asIdeal from h)
  · refine iSup_le fun (l : LTSeries (PrimeSpectrum A)) => ?_
    suffices ∃ t : LTSeries (PrimeSpectrum B), t.length = l.length ∧
        t.last.asIdeal.under A = l.last.asIdeal by
      obtain ⟨t, ht, _⟩ := this
      rw [← ht]
      exact Order.LTSeries.length_le_krullDim t
    induction l using RelSeries.inductionOn' with
    | singleton p =>
      have h : (⊥ : Ideal B).under A ≤ p.asIdeal := by
        intro x hx
        have z : algebraMap A B x = 0 := hx
        rw [inj (z.trans (map_zero _).symm)]
        exact zero_mem _
      obtain ⟨Q, _, pr, e⟩ := exists_ideal_over_prime_of_isIntegral _ _ h
      exact ⟨RelSeries.singleton _ ⟨Q, pr⟩, rfl, e⟩
    | snoc p x h ih =>
      obtain ⟨t, len, e⟩ := ih
      change p.last.asIdeal < x.asIdeal at h
      obtain ⟨Q, le, pr, eq⟩ := exists_ideal_over_prime_of_isIntegral x.asIdeal
        t.last.asIdeal (e.trans_le h.le)
      have lt : t.last.asIdeal < Q := lt_of_le_of_ne le fun he =>
        h.ne (e.symm.trans ((congrArg (Ideal.under A) he).trans eq))
      exact ⟨t.snoc ⟨Q, pr⟩ lt, congrArg Nat.succ len, by simpa using eq⟩

lemma throughMap (g : A →+* B) (inj : Function.Injective g) (hi : g.IsIntegral) :
    ringKrullDim B = ringKrullDim A := by
  let := g.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hi⟩
  exact integralDim (A := A) (B := B) inj

-- Standalone copy of the cited normalization argument from Normalisation.lean.
namespace Auxiliary
open MvPolynomial
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] {n : ℕ}

lemma root (D : Subalgebra K A) (z : Fin n → A) (hz : ∀ i, IsIntegral D (z i))
    (t : A) (p : Polynomial (MvPolynomial (Fin n) K))
    (u : IsUnit p.leadingCoeff) (h : Polynomial.aevalTower (aeval z) t p = 0) :
    IsIntegral D t := by
  let B := integralClosure D A
  let b : Fin n → B := fun i => ⟨z i,hz i⟩
  let ψ : MvPolynomial (Fin n) K →ₐ[K] B := aeval b
  have e : (algebraMap B A).comp ψ.toRingHom = (aeval z).toRingHom := by
    have eq : (B.val.restrictScalars K).comp ψ = aeval z := by
      ext i
      simp [ψ,b]
    exact congrArg AlgHom.toRingHom eq
  apply isIntegral_trans (A := B)
  refine ⟨_, (Polynomial.monic_of_isUnit_leadingCoeff_inv_smul u).map ψ.toRingHom, ?_⟩
  rw [Polynomial.eval₂_map, e]
  change Polynomial.aevalTower (aeval z) t (u.unit⁻¹.val • p) = 0
  rw [Polynomial.smul_eq_C_mul, map_mul, h, mul_zero]

lemma reduce (x : Fin (n+1) → A) (hd : ¬ AlgebraicIndependent K x) :
    ∃ z : Fin n → A, ∀ D : Subalgebra K A,
      (∀ i, IsIntegral D (z i)) → ∀ i, IsIntegral D (x i) := by
  rw [algebraicIndependent_iff] at hd
  push Not at hd
  obtain ⟨f,hf,hn⟩ := hd
  let e := 2 + f.totalDegree
  let z := fun i : Fin n => x i.succ - x 0 ^ (e ^ i.succ.val)
  let p := finSuccEquiv K n (NoetherNormalization.varChange f f)
  have u : IsUnit p.leadingCoeff := NoetherNormalization.varChange_leadingCoeff_isUnit f hn
  have eq : (Polynomial.aevalTower (aeval z) (x 0)).comp
      ((finSuccEquiv K n).toAlgHom.comp (NoetherNormalization.T1 f 1)) = aeval x := by
    ext i
    cases i using Fin.cases <;>
      simp [NoetherNormalization.T1, finSuccEquiv_X_zero, finSuccEquiv_X_succ, Polynomial.aevalTower_X, Polynomial.aevalTower_C,z,e]
  refine ⟨z,fun D hz => ?_⟩
  have h0 := root D z hz (x 0) p u ((DFunLike.congr_fun eq f).trans hf)
  intro i
  cases i using Fin.cases with
  | zero => exact h0
  | succ i =>
    have h := (hz i).add (h0.pow (e ^ i.succ.val))
    simpa [z] using h

variable [Nontrivial A]

lemma inductionStep (x : Fin n → A) :
    ∃ (d : ℕ) (y : Fin d → A), d ≤ n ∧ (¬ AlgebraicIndependent K x → d < n) ∧
      AlgebraicIndependent K y ∧
      ∀ D : Subalgebra K A, (∀ i, IsIntegral D (y i)) → ∀ i, IsIntegral D (x i) := by
  induction n with
  | zero =>
    exact ⟨0,x,le_rfl,fun hn => (hn algebraicIndependent_empty_type).elim,
      algebraicIndependent_empty_type,fun _ h => h⟩
  | succ n ih =>
    by_cases h : AlgebraicIndependent K x
    · exact ⟨_,x,le_rfl,fun hn => (hn h).elim,h,fun _ h => h⟩
    obtain ⟨z,hz⟩ := reduce x h
    obtain ⟨d,y,hd,_,hy,ht⟩ := ih z
    exact ⟨d,y,by omega,fun _ => by omega,hy,fun D h => hz D (ht D h)⟩

-- Cited normalization lemma.
theorem normalise (x : Fin n → A) (hx : Algebra.adjoin K (Set.range x) = ⊤) :
    ∃ (d : ℕ) (y : Fin d → A), d ≤ n ∧ (¬ AlgebraicIndependent K x → d < n) ∧
      AlgebraicIndependent K y ∧ Algebra.IsIntegral (Algebra.adjoin K (Set.range y)) A := by
  obtain ⟨d,y,hd,hs,hy,ht⟩ := inductionStep (K := K) x
  let D := Algebra.adjoin K (Set.range y)
  have h := ht D (fun i => isIntegral_algebraMap
    (x := (⟨y i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : D)))
  have le : Algebra.adjoin K (Set.range x) ≤ (integralClosure D A).restrictScalars K :=
    Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩; exact h i)
  rw [hx] at le
  exact ⟨d,y,hd,hs,hy,⟨fun a => le (Algebra.mem_top)⟩⟩


end Auxiliary
open MvPolynomial
variable {k : Type*} [Field k] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) k)

lemma normalize (I : Ideal (MvPolynomial (Fin (n+1)) k)) (hi : I ≠ ⊤)
    (fnz : f ≠ 0) (fi : f ∈ I) :
    ∃ d ≤ n, ringKrullDim (MvPolynomial (Fin (n+1)) k ⧸ I) =
      ringKrullDim (MvPolynomial (Fin d) k) := by
  have := Ideal.Quotient.nontrivial_iff.mpr hi
  let g := Ideal.Quotient.mkₐ k I
  let x := fun i => g (X i)
  have eg : aeval x = g := by ext i; simp [x]
  have gen : Algebra.adjoin k (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, eg]
    exact top_unique (fun z _ => Ideal.Quotient.mkₐ_surjective k I z)
  have dep : ¬ AlgebraicIndependent k x := by
    rw [algebraicIndependent_iff_injective_aeval, eg]
    exact fun inj => fnz (inj ((Ideal.Quotient.eq_zero_iff_mem.mpr fi).trans (map_zero g).symm))
  obtain ⟨d,y,_,hs,hy,hi'⟩ := Auxiliary.normalise x gen
  let D := Algebra.adjoin k (Set.range y)
  refine ⟨d, Nat.le_of_lt_succ (hs dep), ?_⟩
  exact (integralDim (A := D) (B := MvPolynomial (Fin (n+1)) k ⧸ I)
    (fun _ _ h => Subtype.ext h)).trans (ringKrullDim_eq_of_ringEquiv hy.aevalEquiv.symm.toRingEquiv)

variable (k)
-- Set one variable at a time to zero, lifting the preceding coordinate chain
-- and prepending zero in the larger polynomial ring.
lemma coordinates (n : ℕ) : (n : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) k) := by
  induction n with
  | zero => simp [ringKrullDim_eq_zero_of_field]
  | succ n ih =>
    rw [ringKrullDim_eq_of_ringEquiv (finSuccEquiv k n).toRingEquiv, Nat.cast_succ]
    exact (add_le_add_left ih 1).trans
      (ringKrullDim_succ_le_of_surjective Polynomial.constantCoeff
        (fun x => ⟨Polynomial.C x, Polynomial.coeff_C_zero⟩)
        Polynomial.X_mem_nonZeroDivisors Polynomial.coeff_X_zero)

/-- ring.comm.dimension.proof (b). Remove the first prime and kill a nonzero equation. -/
theorem polynomialDim (n : ℕ) : ringKrullDim (MvPolynomial (Fin n) k) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine le_antisymm ?_ (coordinates k n)
    cases n with
    | zero => simp [ringKrullDim_eq_zero_of_field]
    | succ n =>
      refine iSup_le fun (l : LTSeries (PrimeSpectrum (MvPolynomial (Fin (n+1)) k))) => ?_
      by_cases hz : l.length = 0
      · rw [hz]; exact_mod_cast (Nat.zero_le (n+1))
      let t : LTSeries (PrimeSpectrum (MvPolynomial (Fin (n+1)) k)) := l.tail hz
      have strict : l.head.asIdeal < t.head.asIdeal := l.strictMono (by
        simp)
      obtain ⟨f, hf, nf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (ne_bot_of_gt strict)
      let I := Ideal.span {f}
      have sub : I ≤ t.head.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)
      obtain ⟨d, hd, eq⟩ := normalize f I (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' sub)
        nf (Ideal.subset_span (Set.mem_singleton f))
      rw [ih d (by omega), ringKrullDim_quotient] at eq
      let q : LTSeries (PrimeSpectrum.zeroLocus (R := MvPolynomial (Fin (n+1)) k) I) :=
        LTSeries.mk t.length (fun i => ⟨t i, sub.trans (t.head_le i)⟩)
          (fun _ _ h => t.strictMono h)
      have bound := (Order.LTSeries.length_le_krullDim q).trans eq.le
      have bl : l.length - 1 ≤ d := by
        change (↑(l.length - 1) : WithBot ℕ∞) ≤ ↑d at bound
        exact_mod_cast bound
      exact_mod_cast (show l.length ≤ n+1 by omega)

/-- ring.comm.dimension.proof (c). An injective evaluation presents the independent generators. -/
theorem normalizedDim {d : ℕ} (g : MvPolynomial (Fin d) k →+* A)
    (indep : Function.Injective g) (hi : g.IsIntegral) : ringKrullDim A = d :=
  (throughMap g indep hi).trans (polynomialDim k d)

/-- ring.comm.dimension.proof, all three clauses with independent quantifiers. -/
theorem dimension :
    (∀ (S : Type*) (T : Type*) [CommRing S] [CommRing T] [Algebra S T] [Algebra.IsIntegral S T],
      Function.Injective (algebraMap S T) → ringKrullDim T = ringKrullDim S) ∧
    (∀ (K : Type*) [Field K] (m : ℕ), ringKrullDim (MvPolynomial (Fin m) K) = m) ∧
    (∀ (K : Type*) (T : Type*) [Field K] [CommRing T] (d : ℕ) (g : MvPolynomial (Fin d) K →+* T),
      Function.Injective g → g.IsIntegral → ringKrullDim T = d) :=
  ⟨fun _ _ _ _ _ _ => integralDim, fun K _ => polynomialDim K,
    fun K _ _ _ _ => normalizedDim K⟩
end Arche.Lessons.CommutativeRings.Dimension
