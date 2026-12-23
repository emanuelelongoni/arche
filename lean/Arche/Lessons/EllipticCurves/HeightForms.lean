import Mathlib
namespace Arche.Lessons.EllipticCurves.HeightForms
open Polynomial

/-- The common zero argument over the complex numbers (nt.elliptic.height.proof, step 3). -/
theorem commonZero {A B m e : ℂ} (disc : 4*A^3+27*B^2 ≠ 0)
    (hf : m^4-2*A*m^2*e^2-8*B*m*e^3+A^2*e^4 = 0)
    (hg : 4*e*(m^3+A*m*e^2+B*e^3) = 0) : m=0 ∧ e=0 := by
  by_cases he : e=0
  · subst e
    simpa using hf
  have root := (mul_eq_zero.mp hg).resolve_left (by exact mul_ne_zero (by norm_num) he)
  have der : 3*m^2+A*e^2=0 := by
    apply sq_eq_zero_iff.mp
    linear_combination hf + 8*m*root
  have bval : B*e^3=2*m^3 := by linear_combination root - m*der
  apply False.elim
  apply mul_ne_zero disc (pow_ne_zero 6 he)
  calc
    _ = 4*(A*e^2)^3+27*(B*e^3)^2 := by ring
    _ = 0 := by rw [bval,show A*e^2 = -3*m^2 by linear_combination der]; ring

/-- The form `F` of degree four, over any ring. -/
noncomputable def F {K : Type*} [CommRing K] (a b : K) : MvPolynomial (Fin 2) K :=
  .X 0^4 - .C (2*a) * (.X 0^2 * .X 1^2) - .C (8*b) * (.X 0 * .X 1^3) + .C (a^2) * .X 1^4

/-- The form `G` of degree four. -/
noncomputable def G {K : Type*} [CommRing K] (a b : K) : MvPolynomial (Fin 2) K :=
  .C 4 * (.X 0^3 * .X 1) + .C (4*a) * (.X 0 * .X 1^3) + .C (4*b) * .X 1^4

/-- The coordinate polynomials of the two forms on the line `e = 1`. -/
noncomputable def f {K : Type*} [CommRing K] (a b : K) : K[X] :=
  X^4 - C (2*a) * X^2 - C (8*b) * X + C (a^2)
noncomputable def g {K : Type*} [CommRing K] (a b : K) : K[X] :=
  C 4 * X^3 + C (4*a) * X + C (4*b)

section
variable {K : Type*} [CommRing K] (a b : K)

lemma homF : (f a b).homogenize 4 = F a b := by
  simp only [f, F, homogenize_sub, homogenize_add, homogenize_C_mul, homogenize_C]
  rw [homogenize_X_pow le_rfl, homogenize_X_pow (by norm_num), homogenize_X (by norm_num)]
  simp

lemma homG : (g a b).homogenize 4 = G a b := by
  simp only [g, G, homogenize_add, homogenize_C_mul, homogenize_C]
  rw [homogenize_X_pow (by norm_num), homogenize_X (by norm_num)]
  simp

lemma degF [Nontrivial K] : (f a b).natDegree = 4 := by unfold f; compute_degree!
lemma degG : (g a b).natDegree ≤ 4 := by unfold g; compute_degree!
end

/-- Without a common zero the two polynomials are coprime over `ℚ`. -/
theorem coprime {a b : ℚ} (disc : 4*a^3+27*b^2 ≠ 0) : IsCoprime (f a b) (g a b) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  by_contra! h
  obtain ⟨h1,h2⟩ := h
  have d : 4*(a:ℂ)^3+27*(b:ℂ)^2 ≠ 0 := by exact_mod_cast disc
  refine one_ne_zero (commonZero (m:=z) (e:=1) d ?_ ?_).2
  · simp [f] at h1
    linear_combination h1
  · simp [g] at h2
    linear_combination h2

/-- `(u,v) ↦ uf+vg` between two spaces of dimension eight. -/
noncomputable def combine (a b : ℚ) :
    (degreeLT ℚ 4 × degreeLT ℚ 4) →ₗ[ℚ] degreeLT ℚ 8 :=
  LinearMap.codRestrict _
    ((LinearMap.mulRight ℚ (f a b)).comp ((degreeLT ℚ 4).subtype.comp (LinearMap.fst ..)) +
     (LinearMap.mulRight ℚ (g a b)).comp ((degreeLT ℚ 4).subtype.comp (LinearMap.snd ..)))
    (by
      rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
      rw [mem_degreeLT] at hu hv
      have bound (p q : ℚ[X]) (hp : p.degree < (4:ℕ)) (hq : q.natDegree ≤ 4) :
          p*q ∈ degreeLT ℚ 8 := by
        rw [mem_degreeLT]
        by_cases p0 : p = 0
        · rw [p0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
        have := (natDegree_lt_iff_degree_lt p0).mpr hp
        exact (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr natDegree_mul_le)).trans_lt
          (WithBot.coe_lt_coe.mpr (by omega))
      exact add_mem (bound u _ hu (degF a b).le) (bound v _ hv (degG a b)))

lemma combine_apply (a b : ℚ) (u v : degreeLT ℚ 4) :
    (combine a b (u,v) : ℚ[X]) = u*f a b + v*g a b := rfl

/-- If `uf = -vg`, then the coprime form of degree four divides one of degree three. -/
theorem injective {a b : ℚ} (disc : 4*a^3+27*b^2 ≠ 0) : Function.Injective (combine a b) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩ e
  have e' : u*f a b + v*g a b = 0 := congrArg Subtype.val e
  have dv : f a b ∣ v := (coprime disc).dvd_of_dvd_mul_right ⟨-u, by linear_combination e'⟩
  have f0 : f a b ≠ 0 := fun h => by simpa [h] using degF a b
  have v0 : v = 0 := by
    refine eq_zero_of_dvd_of_degree_lt dv ?_
    rw [degree_eq_natDegree f0, degF]
    exact mem_degreeLT.mp hv
  subst v0
  have u0 : u = 0 := by simpa [f0] using e'
  subst u0
  rfl

theorem surjective {a b : ℚ} (disc : 4*a^3+27*b^2 ≠ 0) :
    Function.Surjective (combine a b) := by
  have dim (n : ℕ) : Module.finrank ℚ (degreeLT ℚ n) = n := by
    simp [(degreeLTEquiv ℚ n).finrank_eq]
  have fin (n : ℕ) : FiniteDimensional ℚ (degreeLT ℚ n) :=
    Module.Finite.equiv (degreeLTEquiv ℚ n).symm
  have := fin 4
  have := fin 8
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_prod, dim, dim])).mp (injective disc)

/-- A common denominator of a rational polynomial. -/
lemma clear (p : ℚ[X]) : ∃ N : ℤ, 1 ≤ N ∧ ∀ k : ℤ, ∃ q : ℤ[X],
    q.map (Int.castRingHom ℚ) = C ((k*N : ℤ) : ℚ) * p := by
  obtain ⟨n,hn,e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  have n0 := nonZeroDivisors.ne_zero hn
  have e' : (IsLocalization.integerNormalization (nonZeroDivisors ℤ) p).map
      (Int.castRingHom ℚ) = C (n:ℚ) * p := by
    rw [← smul_eq_C_mul, Int.cast_smul_eq_zsmul]; exact e
  refine ⟨n^2, by have := sq_pos_of_ne_zero n0; omega, fun k =>
    ⟨C (k*n) * IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, ?_⟩⟩
  rw [Polynomial.map_mul, e', map_C, ← mul_assoc, ← C_mul]
  congr 2
  simp; ring

/-- nt.elliptic.height.proof, step 3: integral forms of degree three with `uF+vG = R m^7`
and `uF+vG = R e^7`. -/
theorem forms (a b : ℤ) (disc : 4*a^3+27*b^2 ≠ 0) :
    ∃ R : ℤ, 1 ≤ R ∧ ∃ u₁ v₁ u₂ v₂ : MvPolynomial (Fin 2) ℤ,
      u₁.IsHomogeneous 3 ∧ v₁.IsHomogeneous 3 ∧ u₂.IsHomogeneous 3 ∧ v₂.IsHomogeneous 3 ∧
      u₁*F a b + v₁*G a b = .C R * .X 0^7 ∧ u₂*F a b + v₂*G a b = .C R * .X 1^7 := by
  have disc' : 4*(a:ℚ)^3+27*(b:ℚ)^2 ≠ 0 := by exact_mod_cast disc
  obtain ⟨⟨u,v⟩,h⟩ := surjective disc' ⟨(X^7 : ℚ[X]), mem_degreeLT.mpr (by rw [degree_X_pow]; norm_num)⟩
  obtain ⟨⟨s,t⟩,k⟩ := surjective disc' ⟨(1 : ℚ[X]), mem_degreeLT.mpr (by rw [degree_one]; norm_num)⟩
  replace h : (u:ℚ[X])*f (a:ℚ) b + (v:ℚ[X])*g (a:ℚ) b = X^7 := congrArg Subtype.val h
  replace k : (s:ℚ[X])*f (a:ℚ) b + (t:ℚ[X])*g (a:ℚ) b = 1 := congrArg Subtype.val k
  obtain ⟨A,hA,cA⟩ := clear u
  obtain ⟨B,hB,cB⟩ := clear v
  obtain ⟨S,hS,cS⟩ := clear s
  obtain ⟨T,hT,cT⟩ := clear t
  obtain ⟨u',hu⟩ := cA (B*S*T)
  obtain ⟨v',hv⟩ := cB (A*S*T)
  obtain ⟨s',hs⟩ := cS (A*B*T)
  obtain ⟨t',ht⟩ := cT (A*B*S)
  have inj : Function.Injective (Polynomial.map (Int.castRingHom ℚ)) :=
    map_injective _ Int.cast_injective
  have mf : (f a b).map (Int.castRingHom ℚ) = f (a:ℚ) b := by
    simp [f, C_ofNat]
  have mg : (g a b).map (Int.castRingHom ℚ) = g (a:ℚ) b := by
    simp [g, C_ofNat]
  have deg (p : ℤ[X]) (c : ℚ) (q : degreeLT ℚ 4)
      (e : p.map (Int.castRingHom ℚ) = C c * q) : p.natDegree ≤ 3 := by
    rw [← natDegree_map_eq_of_injective
      (f := Int.castRingHom ℚ) Int.cast_injective p, e]
    refine (natDegree_C_mul_le _ _).trans ?_
    by_cases q0 : (q:ℚ[X]) = 0
    · simp [q0]
    have := (natDegree_lt_iff_degree_lt q0).mpr (mem_degreeLT.mp q.2)
    omega
  have lift (p q : ℤ[X]) (hp : p.natDegree ≤ 3) (hq : q.natDegree ≤ 3) :
      (p*f a b+q*g a b).homogenize 7 = p.homogenize 3*F a b+q.homogenize 3*G a b := by
    rw [homogenize_add, ← homF, ← homG, ← homogenize_mul _ _ hp (degF a b).le,
      ← homogenize_mul _ _ hq (degG a b)]
  have e1 : u'*f a b+v'*g a b = C (A*B*S*T) * X^7 := by
    apply inj
    simp only [Polynomial.map_add, Polynomial.map_mul, mf, mg, hu, hv, map_C, Polynomial.map_pow,
      map_X, Int.coe_castRingHom, Int.cast_mul, C_mul]
    linear_combination (C (A:ℚ)*C (B:ℚ)*C (S:ℚ)*C (T:ℚ))*h
  have e2 : s'*f a b+t'*g a b = C (A*B*S*T) := by
    apply inj
    simp only [Polynomial.map_add, Polynomial.map_mul, mf, mg, hs, ht, map_C,
      Int.coe_castRingHom, Int.cast_mul, C_mul]
    linear_combination (C (A:ℚ)*C (B:ℚ)*C (S:ℚ)*C (T:ℚ))*k
  have hdu := deg _ _ _ hu
  have hdv := deg _ _ _ hv
  have hds := deg _ _ _ hs
  have hdt := deg _ _ _ ht
  refine ⟨A*B*S*T, ?_, u'.homogenize 3, v'.homogenize 3, s'.homogenize 3, t'.homogenize 3,
    isHomogeneous_homogenize _, isHomogeneous_homogenize _, isHomogeneous_homogenize _,
    isHomogeneous_homogenize _, ?_, ?_⟩
  · have : 0 < A*B*S*T := by positivity
    omega
  · rw [← lift _ _ hdu hdv, e1, homogenize_C_mul, homogenize_X_pow le_rfl]
    simp
  · rw [← lift _ _ hds hdt, e2, homogenize_C]

/-- A form of degree `k` is at most a constant times the `k`-th power of the larger variable. -/
theorem size {k : ℕ} (p : MvPolynomial (Fin 2) ℤ) (hp : p.IsHomogeneous k) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (m e : ℤ) (H : ℝ), |(m:ℝ)| ≤ H → |(e:ℝ)| ≤ H →
      |((MvPolynomial.eval ![m,e] p : ℤ) : ℝ)| ≤ c*H^k := by
  refine ⟨∑ d ∈ p.support, |(p.coeff d : ℝ)|, by positivity, fun m e H hm he => ?_⟩
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have deg : d 0 + d 1 = k := by
    have := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [abs_mul, Fin.prod_univ_two, abs_mul, abs_pow, abs_pow, ← deg, pow_add]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have H0 : 0 ≤ H := (abs_nonneg _).trans hm
  gcongr

end Arche.Lessons.EllipticCurves.HeightForms
