import Arche.Lessons.QuadraticIdeals.Five

/-!
# Why 21 has two factorisations (`nt.ideals.eg-twenty-one`)

The ring `R = ℤ[√-5]`, its norm and its ideal classes come from `QuadraticIdeals.Five`.
-/
namespace Arche.Lessons.Examples.TwentyOne
open QuadraticAlgebra Ideal QuadraticIdeals.Five
noncomputable section

/-- `1 + 2√-5` and `1 - 2√-5`. -/
def s : R := ⟨1, 2⟩
def s' : R := ⟨1, -2⟩

/-- `P = (3, 1 + 2√-5)`, `Q = (7, 1 + 2√-5)` and their conjugates. -/
def P : Ideal R := span {3, s}
def P' : Ideal R := span {3, s'}
def Q : Ideal R := span {7, s}
def Q' : Ideal R := span {7, s'}

lemma norm_eq (z : R) : (QuadraticAlgebra.norm z).natAbs = (z.re ^ 2 + 5 * z.im ^ 2).natAbs := by
  congr 1; simp [norm_def]; ring

lemma absNorm_span (z : R) : absNorm (span {z}) = (z.re ^ 2 + 5 * z.im ^ 2).natAbs := by
  rw [absNorm_span_singleton, Algebra.norm_quadraticAlgebra_apply, norm_eq]

/-- There are no elements of norm `3` or `7`. -/
lemma no_norm (z : R) : (QuadraticAlgebra.norm z).natAbs ≠ 3 ∧
    (QuadraticAlgebra.norm z).natAbs ≠ 7 := by
  rw [norm_eq]
  have h1 := sq_nonneg z.re
  have h2 := sq_nonneg z.im
  have key : z.re ^ 2 + 5 * z.im ^ 2 ≠ 3 ∧ z.re ^ 2 + 5 * z.im ^ 2 ≠ 7 := by
    by_cases b : z.re ^ 2 + 5 * z.im ^ 2 ≤ 7
    · have : -2 ≤ z.re := by nlinarith
      have : z.re ≤ 2 := by nlinarith
      have : -1 ≤ z.im := by nlinarith
      have : z.im ≤ 1 := by nlinarith
      interval_cases z.re <;> interval_cases z.im <;> decide
    · constructor <;> omega
  omega

/-- An element whose norm is a product of two of the primes `3`, `7` is irreducible: a proper
factor would have the norm `3` or `7`. -/
lemma irreducible {z : R} (h : (QuadraticAlgebra.norm z).natAbs ∈ ({9, 49, 21} : Finset ℕ)) :
    Irreducible z := by
  have unit (a : R) (e : (QuadraticAlgebra.norm a).natAbs = 1) : IsUnit a :=
    isUnit_iff_norm_isUnit.mpr (Int.isUnit_iff_natAbs_eq.mpr e)
  constructor
  · intro u
    have := Int.isUnit_iff_natAbs_eq.mp (isUnit_iff_norm_isUnit.mp u)
    rw [this] at h; simp at h
  · intro a b e
    have mul : (QuadraticAlgebra.norm z).natAbs =
        (QuadraticAlgebra.norm a).natAbs * (QuadraticAlgebra.norm b).natAbs := by
      rw [e, map_mul, Int.natAbs_mul]
    have na := no_norm a
    have nb := no_norm b
    have ua := unit a
    have ub := unit b
    generalize (QuadraticAlgebra.norm a).natAbs = m at *
    generalize (QuadraticAlgebra.norm b).natAbs = n at *
    rw [mul] at h
    have pr3 := Nat.prime_three
    have pr7 : Nat.Prime 7 := by decide
    have hm : m ∈ Nat.divisors (m * n) := Nat.mem_divisors.mpr
      ⟨dvd_mul_right _ _, by intro z; rw [z] at h; simp at h⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    have d9 : Nat.divisors 9 = {1, 3, 9} := by decide
    have d49 : Nat.divisors 49 = {1, 7, 49} := by decide
    have d21 : Nat.divisors 21 = {1, 3, 7, 21} := by decide
    rcases h with h | h | h <;> rw [h] at hm <;>
      simp only [d9, d49, d21, Finset.mem_insert, Finset.mem_singleton] at hm <;>
      rcases hm with rfl | rfl | rfl | rfl <;>
      first | exact .inl (ua rfl) | exact .inr (ub (by omega))

/-- The residue map: an ideal `(p, 1 ± 2√-5)` is the kernel of a map onto `ℤ/p`. -/
lemma residue (p : ℕ) [hp : Fact p.Prime] (e k : ℤ) (r : ZMod p) (h5 : r * r = -5)
    (he : (1 : ZMod p) + e * r = 0) (hk : ((k * e : ℤ) : ZMod p) = 1) :
    (span {(p : R), ⟨1, e⟩}).IsPrime ∧ absNorm (span {(p : R), ⟨1, e⟩}) = p := by
  let f : R →+* ZMod p := (QuadraticAlgebra.lift (a := (-5 : ℤ)) (b := 0)
    ⟨r, by simp [h5]⟩).toRingHom
  have fv (z : R) : f z = z.re + z.im * r := by
    simp [f, QuadraticAlgebra.lift]
  have sur : Function.Surjective f := fun x => ⟨x.val, by simp⟩
  have ker : span {(p : R), ⟨1, e⟩} = RingHom.ker f := by
    apply le_antisymm
    · refine span_le.mpr ?_
      rintro z (rfl | rfl)
      · change f _ = 0; simp
      · change f _ = 0; rw [fv]; simpa using he
    · intro z hz
      have hz : (z.re : ZMod p) + z.im * r = 0 := (fv z).symm.trans hz
      -- `z - (k * im z) (1 + e√-5)` is a multiple of `p`
      have h1 : ((z.im - k * z.im * e : ℤ) : ZMod p) = 0 := by
        push_cast at hk ⊢; linear_combination -(z.im : ZMod p) * hk
      have h2 : ((z.re - k * z.im : ℤ) : ZMod p) = 0 := by
        push_cast at hk ⊢
        linear_combination hz - (k : ZMod p) * z.im * he + (z.im : ZMod p) * r * hk
      obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
      obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
      refine mem_span_pair.mpr ⟨⟨b, a⟩, ⟨k * z.im, 0⟩, ?_⟩
      ext
      · simp; linarith
      · simp; linarith
  rw [ker]
  refine ⟨RingHom.ker_isPrime f, ?_⟩
  rw [absNorm_apply]
  change Nat.card (R ⧸ RingHom.ker f) = p
  rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective sur).toEquiv, Nat.card_zmod]

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

lemma hP : P.IsPrime ∧ absNorm P = 3 := residue 3 2 2 1 (by decide) (by decide) (by decide)
lemma hP' : P'.IsPrime ∧ absNorm P' = 3 := residue 3 (-2) 1 2 (by decide) (by decide) (by decide)
lemma hQ : Q.IsPrime ∧ absNorm Q = 7 := residue 7 2 4 3 (by decide) (by decide) (by decide)
lemma hQ' : Q'.IsPrime ∧ absNorm Q' = 7 := residue 7 (-2) 3 4 (by decide) (by decide) (by decide)

/-- `(p) = (p, s)(p, s')` for `p = 3, 7`: all four products of generators are multiples of `p`,
and `p` is a combination of `p²` and `21`. -/
lemma conj_product (p a b c : ℤ) (h1 : 21 = p * c) (h2 : a * p ^ 2 + b * 21 = p) :
    span {(p : R)} = span {(p : R), s} * span {(p : R), s'} := by
  have ss : s * s' = 21 := by decide
  rw [span_pair_mul_span_pair]
  apply le_antisymm
  · refine (span_singleton_le_iff_mem _).mpr ?_
    have m1 : (p : R) * p ∈ span {(p : R) * p, p * s', s * p, s * s'} := subset_span (by simp)
    have m2 : s * s' ∈ span {(p : R) * p, p * s', s * p, s * s'} := subset_span (by simp)
    convert add_mem (mul_mem_left _ (a : R) m1) (mul_mem_left _ (b : R) m2) using 1
    rw [ss]
    have := congrArg (Int.cast : ℤ → R) h2
    push_cast at this
    linear_combination -this
  · refine span_le.mpr ?_
    rintro z (rfl | rfl | rfl | rfl) <;> refine mem_span_singleton.mpr ?_
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · rw [ss]; exact ⟨c, by exact_mod_cast congrArg (Int.cast : ℤ → R) h1⟩

lemma three : span {(3 : R)} = P * P' := by
  simpa [P, P'] using conj_product 3 (-2) 1 7 (by decide) (by decide)
lemma seven : span {(7 : R)} = Q * Q' := by
  simpa [Q, Q'] using conj_product 7 1 (-2) 3 (by decide) (by decide)

/-- An ideal contained in two different primes `I`, `J` and of the norm `N(I) N(J)` is `IJ`. -/
lemma of_contained {I J K : Ideal R} (hI : I.IsPrime) (hJ : J.IsPrime)
    (n : absNorm I = 3) (m : absNorm J = 7) (a : K ≤ I) (b : K ≤ J) (hK : absNorm K = 21) :
    K = I * J := by
  have i0 : I ≠ ⊥ := by rintro rfl; simp at n
  have j0 : J ≠ ⊥ := by rintro rfl; simp at m
  have ne : I ≠ J := by rintro rfl; omega
  have cop : IsCoprime I J := isCoprime_iff_sup_eq.mpr
    ((hI.isMaximal i0).coprime_of_ne (hJ.isMaximal j0) ne)
  refine sameSize ?_ (by rw [hK, map_mul, n, m]) (by rw [map_mul, n, m]; decide)
  rw [mul_eq_inf_of_isCoprime cop]
  exact le_inf a b

lemma norm_s : absNorm (span {s}) = 21 := by rw [absNorm_span]; decide
lemma norm_s' : absNorm (span {s'}) = 21 := by rw [absNorm_span]; decide

lemma le_left (a b : R) : span {b} ≤ span {a, b} := span_mono (by simp)

lemma not_principal {I : Ideal R} (h : absNorm I = 3 ∨ absNorm I = 7) :
    ¬ Submodule.IsPrincipal I := by
  rintro ⟨z, hz⟩
  have e : absNorm I = (QuadraticAlgebra.norm z).natAbs := by
    rw [hz]; exact (absNorm_span_singleton z).trans (by rw [Algebra.norm_quadraticAlgebra_apply])
  have := no_norm z
  omega

/-- As there are only two ideal classes, the product of two ideals that are not principal is
principal. -/
lemma product_principal {I J : Ideal R} (hI : ¬ Submodule.IsPrincipal I)
    (hJ : ¬ Submodule.IsPrincipal J) : Submodule.IsPrincipal (I * J) := by
  have nz {I : Ideal R} (h : ¬ Submodule.IsPrincipal I) : I ∈ nonZeroDivisors (Ideal R) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (by rintro rfl; exact h bot_isPrincipal)
  let A : NZ := ⟨I, nz hI⟩
  let B : NZ := ⟨J, nz hJ⟩
  have cA : cl A = cl t := (classes.2 _).resolve_left fun h => hI ((principalClass A).mp h)
  have cB : cl B = cl t := (classes.2 _).resolve_left fun h => hJ ((principalClass B).mp h)
  exact (principalClass (A * B)).mp (by rw [map_mul, cA, cB]; exact orderTwo.1)

/-- `nt.ideals.eg-twenty-one`. The two factorisations of `21` into irreducible elements, and the
four prime ideals behind them. -/
theorem twentyOne :
    -- the two factorisations, really different, with irreducible factors
    ((21 : R) = 3 * 7 ∧ (21 : R) = s * s') ∧
    (∀ z : R, (QuadraticAlgebra.norm z).natAbs ≠ 3 ∧ (QuadraticAlgebra.norm z).natAbs ≠ 7) ∧
    (Irreducible (3 : R) ∧ Irreducible (7 : R) ∧ Irreducible s ∧ Irreducible s') ∧
    (¬ Associated 3 s ∧ ¬ Associated 3 s') ∧
    -- the four ideals: prime, of norm 3 and 7, conjugate
    (P.IsPrime ∧ P'.IsPrime ∧ Q.IsPrime ∧ Q'.IsPrime) ∧
    (absNorm P = 3 ∧ absNorm P' = 3 ∧ absNorm Q = 7 ∧ absNorm Q' = 7) ∧
    (P.map (starRingEnd R) = P' ∧ Q.map (starRingEnd R) = Q') ∧
    -- the four equations
    (span {(3 : R)} = P * P' ∧ span {(7 : R)} = Q * Q' ∧ span {s} = P * Q ∧ span {s'} = P' * Q') ∧
    -- the only factorisation of `(21)` into prime ideals, and its factors are different
    (span {(21 : R)} = P * P' * Q * Q' ∧ [P, P', Q, Q'].Nodup ∧
      ∀ m : Multiset (Ideal R), (∀ I ∈ m, I.IsPrime) → m.prod = span {(21 : R)} →
        m = {P, P', Q, Q'}) ∧
    -- none of them is principal, each product of two of them is
    (∀ I ∈ ({P, P', Q, Q'} : Set (Ideal R)), ¬ Submodule.IsPrincipal I ∧
      ∀ J ∈ ({P, P', Q, Q'} : Set (Ideal R)), Submodule.IsPrincipal (I * J)) := by
  have n3 : (QuadraticAlgebra.norm (3 : R)).natAbs = 9 := by decide
  have n7 : (QuadraticAlgebra.norm (7 : R)).natAbs = 49 := by decide
  have ns : (QuadraticAlgebra.norm s).natAbs = 21 := by decide
  have ns' : (QuadraticAlgebra.norm s').natAbs = 21 := by decide
  have eqs : span {s} = P * Q := of_contained hP.1 hQ.1 hP.2 hQ.2 (le_left _ _) (le_left _ _) norm_s
  have eqs' : span {s'} = P' * Q' :=
    of_contained hP'.1 hQ'.1 hP'.2 hQ'.2 (le_left _ _) (le_left _ _) norm_s'
  have fac : span {(21 : R)} = P * P' * Q * Q' := by
    rw [mul_assoc (P * P'), ← three, ← seven, span_singleton_mul_span_singleton]
    congr 2
  have np : ∀ I ∈ ({P, P', Q, Q'} : Set (Ideal R)), ¬ Submodule.IsPrincipal I := by
    rintro I (rfl | rfl | rfl | rfl)
    · exact not_principal (.inl hP.2)
    · exact not_principal (.inl hP'.2)
    · exact not_principal (.inr hQ.2)
    · exact not_principal (.inr hQ'.2)
  have assoc (z : R) (hz : absNorm (span {z}) = 21) : ¬ Associated 3 z := fun h => by
    have := congrArg absNorm (span_singleton_eq_span_singleton.mpr h)
    rw [hz, absNorm_span] at this
    revert this; decide
  -- `1 + 2√-5 - (1 - 2√-5) = 4√-5`, so an ideal with both generators is too large
  have dif (p : ℕ) (hp : p = 3 ∨ p = 7) (I : Ideal R) (hI : I.IsPrime) (hn : absNorm I = p)
      (a : s ∈ I) (b : s' ∈ I) : False := by
    have two : (2 : R) ∈ I := by convert add_mem a b using 1; decide
    have odd : (p : R) ∈ I := hn ▸ absNorm_mem I
    apply hI.ne_top
    refine (eq_top_iff_one I).mpr ?_
    rcases hp with rfl | rfl
    · convert sub_mem odd two using 1; decide
    · convert sub_mem odd (mul_mem_left _ 3 two) using 1; decide
  have mem (a b : R) : b ∈ span {a, b} := subset_span (by simp)
  refine ⟨⟨by decide, by decide⟩, no_norm,
    ⟨irreducible (by rw [n3]; decide), irreducible (by rw [n7]; decide),
      irreducible (by rw [ns]; decide), irreducible (by rw [ns']; decide)⟩,
    ⟨assoc _ norm_s, assoc _ norm_s'⟩, ⟨hP.1, hP'.1, hQ.1, hQ'.1⟩, ⟨hP.2, hP'.2, hQ.2, hQ'.2⟩,
    ?_, ⟨three, seven, eqs, eqs'⟩, ⟨fac, ?_, ?_⟩,
    fun I hI => ⟨np I hI, fun J hJ => product_principal (np I hI) (np J hJ)⟩⟩
  · have hs : starRingEnd R s = s' := by decide
    have h3 : starRingEnd R 3 = 3 := by decide
    have h7 : starRingEnd R 7 = 7 := by decide
    constructor <;> simp only [P, P', Q, Q', map_span, Set.image_insert_eq, Set.image_singleton,
      hs, h3, h7]
  · have a1 : P ≠ P' := fun h => dif 3 (.inl rfl) P hP.1 hP.2 (mem _ _) (h ▸ mem _ _)
    have a2 : Q ≠ Q' := fun h => dif 7 (.inr rfl) Q hQ.1 hQ.2 (mem _ _) (h ▸ mem _ _)
    have b (I J : Ideal R) (h : absNorm I = 3) (k : absNorm J = 7) : I ≠ J := by
      rintro rfl; omega
    simp [a1, a2, b P Q hP.2 hQ.2, b P Q' hP.2 hQ'.2, b P' Q hP'.2 hQ.2, b P' Q' hP'.2 hQ'.2]
  · intro m hm e
    have nz : (span {(21 : R)} : Ideal R) ≠ 0 := by
      intro h
      have := congrArg absNorm h
      rw [absNorm_span] at this
      revert this; simp
    have pr {I : Ideal R} (h : I.IsPrime) (h0 : I ≠ 0) : Prime I := prime_of_isPrime h0 h
    have ne {I : Ideal R} (h : absNorm I ≠ 0) : I ≠ 0 := by rintro rfl; simp at h
    refine Multiset.rel_eq.mp ((UniqueFactorizationMonoid.factors_unique (f := m)
      (g := {P, P', Q, Q'}) ?_ ?_ ?_).mono fun _ _ _ _ h => associated_iff_eq.mp h)
    · intro I hI
      refine (pr (hm I hI) ?_).irreducible
      rintro rfl
      exact nz (e ▸ Multiset.prod_eq_zero hI)
    · intro I hI
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hI
      rcases hI with rfl | rfl | rfl | rfl
      · exact (pr hP.1 (ne (by rw [hP.2]; decide))).irreducible
      · exact (pr hP'.1 (ne (by rw [hP'.2]; decide))).irreducible
      · exact (pr hQ.1 (ne (by rw [hQ.2]; decide))).irreducible
      · exact (pr hQ'.1 (ne (by rw [hQ'.2]; decide))).irreducible
    · rw [e, fac]
      simp [mul_assoc]

end
end Arche.Lessons.Examples.TwentyOne
