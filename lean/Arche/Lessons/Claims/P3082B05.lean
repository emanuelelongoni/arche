import Mathlib

/-!
Certificates for claims of the inquiry `library/inquiries/dimension`.
-/

namespace Arche.Lessons.Claims.P3082B05

open Polynomial
open scoped Real InnerProductSpace

/-! ### moving average -/

/-- The antiderivative with constant term zero. -/
noncomputable def antideriv : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  Polynomial.lsum (fun n => ((n : ℝ) + 1)⁻¹ • Polynomial.monomial (n + 1))

lemma antideriv_monomial (n : ℕ) (a : ℝ) :
    antideriv (monomial n a) = ((n : ℝ) + 1)⁻¹ • monomial (n + 1) a := by
  simp [antideriv, lsum_apply, sum_monomial_index]

lemma derivative_antideriv (p : ℝ[X]) : derivative (antideriv p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    have h : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [antideriv_monomial, derivative_smul, derivative_monomial, smul_monomial]
    congr 1
    push_cast
    simp only [smul_eq_mul]
    field_simp

lemma natDegree_antideriv_le (p : ℝ[X]) : (antideriv p).natDegree ≤ p.natDegree + 1 := by
  rw [antideriv, lsum_apply, Polynomial.sum_def]
  refine natDegree_sum_le_of_forall_le _ _ (fun n hn => ?_)
  rw [LinearMap.smul_apply]
  exact (natDegree_smul_le _ _).trans
    ((natDegree_monomial_le _).trans (Nat.add_le_add_right (le_natDegree_of_mem_supp n hn) 1))

/-- The moving average as a linear map on polynomials. -/
noncomputable def avg : ℝ[X] →ₗ[ℝ] ℝ[X] := (taylor (1 : ℝ) - LinearMap.id) ∘ₗ antideriv

lemma avg_eval (p : ℝ[X]) (x : ℝ) : (avg p).eval x = ∫ t in x..x + 1, p.eval t := by
  have h : (∫ t in x..x + 1, p.eval t)
      = (antideriv p).eval (x + 1) - (antideriv p).eval x := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => (antideriv p).eval y) (f' := fun y => p.eval y) (fun t _ => ?_)
      (p.continuous.intervalIntegrable _ _)
    have := (antideriv p).hasDerivAt t
    rwa [derivative_antideriv] at this
  rw [h]
  simp [avg, taylor_eval]

lemma avg_injective : Function.Injective avg := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have hstep : ∀ x : ℝ, (antideriv p).eval (x + 1) = (antideriv p).eval x := by
    intro x
    have := congrArg (fun f : ℝ[X] => f.eval x) hp
    simp [avg, taylor_eval, sub_eq_zero] at this
    exact this
  have hnat : ∀ k : ℕ, (antideriv p).eval (k : ℝ) = (antideriv p).eval 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, hstep, ih]
  have hconst : antideriv p - C ((antideriv p).eval 0) = 0 := by
    refine eq_zero_of_infinite_isRoot _ ?_
    refine Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → ℝ)) ?_
      (Set.infinite_range_of_injective Nat.cast_injective)
    rintro _ ⟨k, rfl⟩
    simp [IsRoot, hnat k]
  have := congrArg derivative (sub_eq_zero.mp hconst)
  rwa [derivative_antideriv, derivative_C] at this

lemma degree_avg_le (p : ℝ[X]) : (avg p).degree ≤ p.degree := by
  by_cases hp : p = 0
  · simp [hp]
  have hP : antideriv p ≠ 0 := by
    intro h
    apply hp
    have := congrArg derivative h
    rwa [derivative_antideriv, derivative_zero] at this
  have hlt : (avg p).degree < (antideriv p).degree := by
    have h : avg p = taylor 1 (antideriv p) - antideriv p := by simp [avg]
    rw [h]
    have := degree_sub_lt_left (p := taylor 1 (antideriv p)) (q := antideriv p)
      (degree_taylor _ _) (by simpa [taylor_eq_zero] using hP) (leadingCoeff_taylor _ _)
    rwa [degree_taylor] at this
  by_cases ha : avg p = 0
  · simp [ha]
  have h1 : (avg p).natDegree < (antideriv p).natDegree := natDegree_lt_natDegree ha hlt
  have h2 := natDegree_antideriv_le p
  rw [degree_eq_natDegree ha, degree_eq_natDegree hp]
  exact_mod_cast (show (avg p).natDegree ≤ p.natDegree by omega)

/-- `moving-average`. -/
theorem moving_average (q : ℝ[X]) :
    ∃! p : ℝ[X], ∀ x : ℝ, q.eval x = ∫ t in x..x + 1, p.eval t := by
  have key : ∀ p : ℝ[X], (∀ x : ℝ, q.eval x = ∫ t in x..x + 1, p.eval t) ↔ avg p = q := by
    intro p
    constructor
    · intro h
      exact Polynomial.funext (fun x => by rw [avg_eval, h x])
    · intro h x
      rw [← h, avg_eval]
  simp only [key]
  have hmaps : ∀ p ∈ degreeLT ℝ (q.natDegree + 1), avg p ∈ degreeLT ℝ (q.natDegree + 1) := by
    intro p hp
    rw [mem_degreeLT] at hp ⊢
    exact (degree_avg_le p).trans_lt hp
  let f : degreeLT ℝ (q.natDegree + 1) →ₗ[ℝ] degreeLT ℝ (q.natDegree + 1) := avg.restrict hmaps
  have : FiniteDimensional ℝ (degreeLT ℝ (q.natDegree + 1)) :=
    Module.Finite.equiv (degreeLTEquiv ℝ (q.natDegree + 1)).symm
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (avg_injective (congrArg Subtype.val h))
  have hq : q ∈ degreeLT ℝ (q.natDegree + 1) := by
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨p, hp⟩ := LinearMap.surjective_of_injective hf ⟨q, hq⟩
  have hpq : avg p.1 = q := congrArg Subtype.val hp
  exact ⟨p.1, hpq, fun p' hp' => avg_injective (hp'.trans hpq.symm)⟩

/-! ### inverses with cube roots -/

/-- `roots-below`. -/
theorem roots_below (a b c : ℚ) (z : ℝ)
    (hz : z = a + b * (2 : ℝ) ^ ((1 : ℝ) / 3) + c * (4 : ℝ) ^ ((1 : ℝ) / 3)) (h0 : z ≠ 0) :
    ∃ a' b' c' : ℚ,
      1 / z = a' + b' * (2 : ℝ) ^ ((1 : ℝ) / 3) + c' * (4 : ℝ) ^ ((1 : ℝ) / 3) := by
  set α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3) with hα
  have h3 : α ^ 3 = 2 := by
    rw [hα, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 3) = α ^ 2 := by
    rw [hα, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h4] at hz ⊢
  set m : ℚ[X] := X ^ 3 - C 2 with hm
  have hmon : m.Monic := monic_X_pow_sub_C 2 (by norm_num)
  have hdeg : m.natDegree = 3 := natDegree_X_pow_sub_C (2 : ℚ)
  have hirr : Irreducible m := by
    refine (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_three).2 (fun r hr => ?_)
    have h1 : (r : ℝ) ^ 3 = α ^ 3 := by
      rw [h3]
      exact_mod_cast hr
    have h2 : (r : ℝ) = α := (Odd.pow_inj (by decide : Odd 3)).1 h1
    have hirrat : Irrational α := by
      refine irrational_nrt_of_notint_nrt 3 2 (by exact_mod_cast h3) ?_ (by norm_num)
      rintro ⟨y, hy⟩
      have hy3 : y ^ 3 = 2 := by
        have : ((y : ℝ)) ^ 3 = 2 := by rw [← hy, h3]
        exact_mod_cast this
      have hlo : 1 < y := by
        by_contra h
        have : y ^ 3 ≤ 1 ^ 3 := (Odd.pow_le_pow (by decide : Odd 3)).2 (not_lt.1 h)
        omega
      have : (2 : ℤ) ^ 3 ≤ y ^ 3 := (Odd.pow_le_pow (by decide : Odd 3)).2 hlo
      omega
    exact hirrat ⟨r, h2⟩
  have hαm : aeval α m = 0 := by
    simp [hm, h3, map_ofNat]
  set r : ℚ[X] := C c * X ^ 2 + C b * X + C a with hr
  have hrz : aeval α r = z := by
    rw [hz]
    simp [hr]
    ring
  have hr0 : r ≠ 0 := by
    intro h
    apply h0
    rw [← hrz, h, map_zero]
  have hcop : IsCoprime m r := by
    refine hirr.coprime_iff_not_dvd.2 (fun hdvd => ?_)
    have h1 := natDegree_le_of_dvd hdvd hr0
    have h2 : r.natDegree ≤ 2 := by
      rw [hr]
      exact natDegree_quadratic_le
    omega
  obtain ⟨u, v, huv⟩ := hcop
  set s := v %ₘ m with hs
  have hsα : aeval α s = aeval α v := by
    have := congrArg (aeval α) (modByMonic_add_div v m)
    rw [map_add, map_mul, hαm, zero_mul, add_zero] at this
    exact this
  have hinv : aeval α v * z = 1 := by
    have := congrArg (aeval α) huv
    rwa [map_add, map_mul, map_mul, map_one, hαm, mul_zero, zero_add, hrz] at this
  have hsdeg : s.natDegree < 3 := by
    have := natDegree_modByMonic_lt v hmon (fun h => by rw [h, natDegree_one] at hdeg; omega)
    rwa [hdeg] at this
  refine ⟨s.coeff 0, s.coeff 1, s.coeff 2, ?_⟩
  have hexp : aeval α s = s.coeff 0 + s.coeff 1 * α + s.coeff 2 * α ^ 2 := by
    rw [aeval_eq_sum_range' hsdeg]
    simp [Finset.sum_range_succ, Algebra.smul_def]
  rw [← hexp, hsα, div_eq_iff h0, hinv]

/-! ### inverse in powers -/

/-- `inverse-in-powers`. -/
theorem inverse_in_powers {K : Type*} [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (hA : IsUnit A) :
    A⁻¹ ∈ Submodule.span K (Set.range fun i : ℕ => A ^ i) := by
  set S := Submodule.span K (Set.range fun i : ℕ => A ^ i) with hS
  have hmaps : ∀ x ∈ S, LinearMap.mulLeft K A x ∈ S := by
    intro x hx
    have : S ≤ S.comap (LinearMap.mulLeft K A) := by
      rw [hS, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i + 1, by simp [pow_succ']⟩
    exact this hx
  let f : S →ₗ[K] S := (LinearMap.mulLeft K A).restrict hmaps
  have hf : Function.Injective f := fun x y h =>
    Subtype.ext (hA.mul_left_cancel (congrArg Subtype.val h))
  have h1 : (1 : Matrix (Fin n) (Fin n) K) ∈ S := Submodule.subset_span ⟨0, pow_zero A⟩
  obtain ⟨B, hB⟩ := LinearMap.surjective_of_injective hf ⟨1, h1⟩
  have hAB : A * B.1 = 1 := congrArg Subtype.val hB
  rw [Matrix.inv_eq_right_inv hAB]
  exact B.2

/-! ### slices -/

lemma exists_large_support {A K : Type*} [Fintype A] [DecidableEq A] [Field K] [DecidableEq K]
    (H : Submodule K (A → K)) :
    ∃ h ∈ H, Module.finrank K H ≤ (Finset.univ.filter fun x => h x ≠ 0).card := by
  classical
  let supp : (A → K) → Finset A := fun h => Finset.univ.filter fun x => h x ≠ 0
  let T : Finset (Finset A) := Finset.univ.filter fun s => ∃ h ∈ H, supp h = s
  have hT : T.Nonempty := ⟨supp 0, by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨0, H.zero_mem, rfl⟩⟩
  obtain ⟨s, hs, hmax⟩ := T.exists_max_image Finset.card hT
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  obtain ⟨v, hv, hvs⟩ := hs
  refine ⟨v, hv, ?_⟩
  show Module.finrank K H ≤ (supp v).card
  rw [hvs]
  by_contra hlt
  rw [not_le] at hlt
  let res : H →ₗ[K] (s → K) := (LinearMap.funLeft K K (Subtype.val : s → A)) ∘ₗ H.subtype
  have hker : LinearMap.ker res ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using hlt
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hwA : (w : A → K) ≠ 0 := fun h => hw0 (Subtype.ext h)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hwA
  have hws : ∀ x ∈ s, (w : A → K) x = 0 := by
    intro x hx
    have := congrFun (LinearMap.mem_ker.1 hw) ⟨x, hx⟩
    exact this
  have has : a ∉ s := fun h => ha (hws a h)
  have hsub : insert a s ⊆ supp (v + w.1) := by
    intro x hx
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · have : v x = 0 := by
        by_contra h
        apply has
        rw [← hvs]
        simp [supp, h]
      simpa [this] using ha
    · rw [hws x hx, add_zero]
      rw [← hvs] at hx
      simpa [supp] using hx
  have hbig := hmax (supp (v + w.1)) (by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v + w.1, H.add_mem hv w.2, rfl⟩)
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem has] at this
  omega

/-- `slices`. -/
theorem slices {A K : Type*} [Fintype A] [DecidableEq A] [Field K] (p q r : ℕ)
    (f₁ : Fin p → A → K) (g₁ : Fin p → A → A → K)
    (f₂ : Fin q → A → K) (g₂ : Fin q → A → A → K)
    (f₃ : Fin r → A → K) (g₃ : Fin r → A → A → K)
    (hT : ∀ x y z : A, (if x = y ∧ y = z then (1 : K) else 0)
      = (∑ i, f₁ i x * g₁ i y z) + (∑ j, f₂ j y * g₂ j x z) + ∑ k, f₃ k z * g₃ k x y) :
    Fintype.card A ≤ p + q + r := by
  classical
  let L : (A → K) →ₗ[K] (Fin p → K) :=
    LinearMap.pi fun i => ∑ x, (f₁ i x) • LinearMap.proj x
  have hL : ∀ h i, L h i = ∑ x, f₁ i x * h x := by
    intro h i
    simp [L]
  have hdim : Fintype.card A - p ≤ Module.finrank K (LinearMap.ker L) := by
    have h1 := L.finrank_range_add_finrank_ker
    have h2 := (LinearMap.range L).finrank_le
    rw [Module.finrank_fintype_fun_eq_card] at h1
    rw [Module.finrank_fin_fun] at h2
    omega
  obtain ⟨h, hh, hsupp⟩ := exists_large_support (LinearMap.ker L)
  have hzero : ∀ i, ∑ x, f₁ i x * h x = 0 := by
    intro i
    rw [← hL, LinearMap.mem_ker.1 hh]
    rfl
  let U : Matrix A (Fin q ⊕ Fin r) K := fun y =>
    Sum.elim (fun j => f₂ j y) (fun k => ∑ x, h x * g₃ k x y)
  let V : Matrix (Fin q ⊕ Fin r) A K :=
    Sum.elim (fun j z => ∑ x, h x * g₂ j x z) (fun k z => f₃ k z)
  have hmat : Matrix.diagonal h = U * V := by
    ext y z
    have key : ∑ x, h x * (if x = y ∧ y = z then (1 : K) else 0) = Matrix.diagonal h y z := by
      rw [Matrix.diagonal_apply]
      by_cases hyz : y = z
      · simp [hyz]
      · simp [hyz]
    rw [← key, Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [U, V, Sum.elim_inl, Sum.elim_inr]
    simp only [hT, mul_add, Finset.sum_add_distrib]
    have e1 : ∑ x, h x * ∑ i, f₁ i x * g₁ i y z = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have : ∑ x, h x * (f₁ i x * g₁ i y z) = (∑ x, f₁ i x * h x) * g₁ i y z := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [this, hzero, zero_mul]
    have e2 : ∑ x, h x * ∑ j, f₂ j y * g₂ j x z = ∑ j, f₂ j y * ∑ x, h x * g₂ j x z := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun x _ => by ring))
    have e3 : ∑ x, h x * ∑ k, f₃ k z * g₃ k x y = ∑ k, (∑ x, h x * g₃ k x y) * f₃ k z := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun x _ => by ring))
    rw [e1, e2, e3, zero_add]
  have hrank : (Matrix.diagonal h).rank ≤ q + r := by
    rw [hmat]
    refine (Matrix.rank_mul_le_left U V).trans ?_
    refine (Matrix.rank_le_card_width U).trans ?_
    simp
  rw [Matrix.rank_diagonal, Fintype.card_subtype] at hrank
  omega

/-! ### line and plane, grids -/

/-- `line-and-plane`. -/
theorem line_and_plane :
    ∃ f : ℝ → ℝ × ℝ, Function.Bijective f ∧ ∀ x y, f (x + y) = f x + f y := by
  have h : Module.rank ℚ ℝ = Module.rank ℚ (ℝ × ℝ) := by
    rw [rank_prod', Real.rank_rat_real, Cardinal.continuum_add_self]
  obtain ⟨e⟩ := nonempty_linearEquiv_of_rank_eq h
  exact ⟨e, e.bijective, fun x y => map_add e x y⟩

/-- `different-grids`. -/
theorem different_grids (m n : ℕ) (f : (Fin m → ℤ) → (Fin n → ℤ)) (hf : Function.Bijective f)
    (hadd : ∀ x y, f (x + y) = f x + f y) : m = n := by
  let e : (Fin m → ℤ) ≃+ (Fin n → ℤ) :=
    { Equiv.ofBijective f hf with map_add' := hadd }
  have h := e.toIntLinearEquiv.finrank_eq
  simpa using h

/-! ### equation of a path -/

/-- `equation-of-a-path`. -/
theorem equation_of_a_path (p q : ℝ[X]) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧
      ∀ t : ℝ, MvPolynomial.eval ![p.eval t, q.eval t] F = 0 := by
  classical
  set N := p.natDegree + q.natDegree with hN
  set D := N * N + 1 with hD
  have hmem : ∀ ij : Fin (N + 1) × Fin (N + 1),
      p ^ (ij.1 : ℕ) * q ^ (ij.2 : ℕ) ∈ degreeLT ℝ D := by
    intro ij
    rw [mem_degreeLT]
    refine degree_le_natDegree.trans_lt ?_
    have h1 : (ij.1 : ℕ) ≤ N := by omega
    have h2 : (ij.2 : ℕ) ≤ N := by omega
    have : (p ^ (ij.1 : ℕ) * q ^ (ij.2 : ℕ)).natDegree < D := by
      have hle : (p ^ (ij.1 : ℕ) * q ^ (ij.2 : ℕ)).natDegree
          ≤ (ij.1 : ℕ) * p.natDegree + (ij.2 : ℕ) * q.natDegree :=
        natDegree_mul_le.trans (Nat.add_le_add natDegree_pow_le natDegree_pow_le)
      have : (ij.1 : ℕ) * p.natDegree + (ij.2 : ℕ) * q.natDegree
          ≤ N * p.natDegree + N * q.natDegree :=
        Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)
      rw [← Nat.mul_add, ← hN] at this
      omega
    exact_mod_cast this
  let v : Fin (N + 1) × Fin (N + 1) → degreeLT ℝ D := fun ij => ⟨_, hmem ij⟩
  have : FiniteDimensional ℝ (degreeLT ℝ D) := Module.Finite.equiv (degreeLTEquiv ℝ D).symm
  have hdim : Module.finrank ℝ (degreeLT ℝ D) = D := by
    rw [(degreeLTEquiv ℝ D).finrank_eq, Module.finrank_fin_fun]
  by_cases hN0 : N = 0
  · have hp : p.natDegree = 0 := by omega
    obtain ⟨a, ha⟩ := natDegree_eq_zero.1 hp
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C a, ?_, fun t => ?_⟩
    · intro h
      have h1 := congrArg (MvPolynomial.eval ![a + 1, 0]) h
      simp at h1
    · simp [← ha]
  have hdep : ¬ LinearIndependent ℝ v := by
    intro h
    have := h.fintype_card_le_finrank
    rw [hdim, Fintype.card_prod, Fintype.card_fin] at this
    have : (N + 1) * (N + 1) = N * N + 2 * N + 1 := by ring
    omega
  obtain ⟨c, hc, ij₀, hij⟩ := Fintype.not_linearIndependent_iff.1 hdep
  let e : Fin (N + 1) × Fin (N + 1) → (Fin 2 →₀ ℕ) := fun ij =>
    Finsupp.single 0 (ij.1 : ℕ) + Finsupp.single 1 (ij.2 : ℕ)
  have he : Function.Injective e := by
    intro a b h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp [e] at h0 h1
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  refine ⟨∑ ij, MvPolynomial.monomial (e ij) (c ij), ?_, fun t => ?_⟩
  · intro h
    apply hij
    have := congrArg (fun F : MvPolynomial (Fin 2) ℝ => F.coeff (e ij₀)) h
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, he.eq_iff] using this
  · have h1 := congrArg (fun w : degreeLT ℝ D => (w : ℝ[X]).eval t) hc
    simp only [v, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero,
      eval_zero, eval_finsetSum, eval_smul, eval_mul, eval_pow, smul_eq_mul] at h1
    rw [map_sum, ← h1]
    refine Finset.sum_congr rfl (fun ij _ => ?_)
    simp [e, MvPolynomial.eval_monomial, Finsupp.prod_add_index', pow_add]

/-! ### exchange in both directions -/

lemma exchange {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι K V) (i : ι) (v : V) (h : b.repr v i ≠ 0) :
    LinearIndependent K (Function.update b i v) ∧
      Submodule.span K (Set.range (Function.update b i v)) = ⊤ := by
  have : FiniteDimensional K V := Module.Basis.finiteDimensional_of_finite b
  set S := Submodule.span K (Set.range (Function.update b i v)) with hS
  have hv : v ∈ S := Submodule.subset_span ⟨i, Function.update_self ..⟩
  have hk : ∀ k, k ≠ i → b k ∈ S := fun k hk =>
    Submodule.subset_span ⟨k, Function.update_of_ne hk ..⟩
  have hi : b i ∈ S := by
    have hsum := b.sum_repr v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
    have h1 : (b.repr v i) • b i ∈ S := by
      have : (b.repr v i) • b i = v - ∑ k ∈ Finset.univ.erase i, b.repr v k • b k :=
        eq_sub_of_add_eq hsum
      rw [this]
      exact S.sub_mem hv (S.sum_mem fun k hk' => S.smul_mem _ (hk k (Finset.ne_of_mem_erase hk')))
    exact (S.smul_mem_iff h).1 h1
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hki : k = i
    · rw [hki]; exact hi
    · exact hk k hki
  refine ⟨?_, htop⟩
  exact linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq htop.symm)
    (Module.finrank_eq_card_basis b).symm

/-- `exchange-both-ways`. -/
theorem exchange_both_ways {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (n : ℕ)
    (hn : 1 ≤ n) (b c : Module.Basis (Fin n) K V) :
    ∃ j : Fin n,
      (LinearIndependent K (Function.update b ⟨0, hn⟩ (c j)) ∧
        Submodule.span K (Set.range (Function.update b ⟨0, hn⟩ (c j))) = ⊤) ∧
      (LinearIndependent K (Function.update c j (b ⟨0, hn⟩)) ∧
        Submodule.span K (Set.range (Function.update c j (b ⟨0, hn⟩))) = ⊤) := by
  set i : Fin n := ⟨0, hn⟩
  have hsum : ∑ j, c.repr (b i) j * b.repr (c j) i = 1 := by
    have h1 : b.repr (∑ j, c.repr (b i) j • c j) i = 1 := by
      rw [c.sum_repr, b.repr_self, Finsupp.single_eq_same]
    rw [map_sum, sum_apply] at h1
    simpa only [map_smul, smul_apply, smul_eq_mul] using h1
  have : ∃ j, c.repr (b i) j * b.repr (c j) i ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero (fun j _ => h j)] at hsum
    exact zero_ne_one hsum
  obtain ⟨j, hj⟩ := this
  exact ⟨j, exchange b i (c j) (right_ne_zero_of_mul hj),
    exchange c j (b i) (left_ne_zero_of_mul hj)⟩

/-! ### pushing away -/

lemma obtuse_upper (n m : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin n))
    (hu : ∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ < 0) : m ≤ n + 1 := by
  by_contra hm
  have hm' : n + 2 ≤ m := by omega
  let w : Fin (n + 2) → EuclideanSpace ℝ (Fin n) := fun i => u (Fin.castLE hm' i)
  have hw : ∀ i j, i ≠ j → ⟪w i, w j⟫_ℝ < 0 := fun i j h =>
    hu _ _ (fun e => h (Fin.castLE_injective hm' e))
  let v : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun i => w i.castSucc
  have hdep : ¬ LinearIndependent ℝ v := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have key : ∀ g : Fin (n + 1) → ℝ, ∑ i, g i • v i = 0 → (∃ i, 0 < g i) → False := by
    intro g hg ⟨i₁, hi₁⟩
    set I := Finset.univ.filter (fun i => 0 < g i) with hI
    set J := Finset.univ.filter (fun i => ¬ 0 < g i) with hJ
    set x := ∑ i ∈ I, g i • v i with hx
    have hx' : x = ∑ j ∈ J, (-g j) • v j := by
      have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < g i)
        (fun i => g i • v i)
      rw [hg] at this
      simp only [neg_smul, Finset.sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_left this
    have hle : ⟪x, x⟫_ℝ ≤ 0 := by
      conv_lhs => arg 2; rw [hx]
      conv_lhs => arg 3; rw [hx']
      rw [sum_inner]
      refine Finset.sum_nonpos (fun i hi => ?_)
      rw [inner_sum]
      refine Finset.sum_nonpos (fun j hj => ?_)
      rw [real_inner_smul_left, real_inner_smul_right]
      have h1 : 0 < g i := (Finset.mem_filter.1 hi).2
      have h2 : ¬ 0 < g j := (Finset.mem_filter.1 hj).2
      have hij : i ≠ j := fun e => h2 (e ▸ h1)
      have h3 : ⟪v i, v j⟫_ℝ < 0 := hw _ _ (fun e => hij (Fin.castSucc_injective _ e))
      have h4 : 0 ≤ -g j := by linarith [not_lt.1 h2]
      exact mul_nonpos_of_nonneg_of_nonpos h1.le
        (mul_nonpos_of_nonneg_of_nonpos h4 h3.le)
    have hx0 : x = 0 := inner_self_eq_zero.1 (le_antisymm hle real_inner_self_nonneg)
    have hlast : ⟪x, w (Fin.last (n + 1))⟫_ℝ < 0 := by
      rw [hx, sum_inner]
      refine Finset.sum_neg (fun i hi => ?_) ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₁⟩⟩
      rw [real_inner_smul_left]
      exact mul_neg_of_pos_of_neg (Finset.mem_filter.1 hi).2
        (hw _ _ (Fin.castSucc_lt_last i).ne)
    rw [hx0, inner_zero_left] at hlast
    exact lt_irrefl _ hlast
  rcases lt_or_gt_of_ne hi₀ with h | h
  · refine key (fun i => -g i) ?_ ⟨i₀, by linarith⟩
    simp only [neg_smul, Finset.sum_neg_distrib, hg, neg_zero]
  · exact key g hg ⟨i₀, h⟩

lemma obtuse_exists (n : ℕ) :
    ∃ u : Fin (n + 1) → EuclideanSpace ℝ (Fin n), ∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ < 0 := by
  let one : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (fun _ => 1)
  let a : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun i =>
    ((n : ℝ) + 1) • EuclideanSpace.single i 1 - one
  have hone : one ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0) h
    simp [one] at this
  have hmem : ∀ i, a i ∈ (ℝ ∙ one)ᗮ := by
    intro i
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [a, one, PiLp.inner_apply, Finset.sum_sub_distrib]
  have hdim : Module.finrank ℝ (ℝ ∙ one)ᗮ = n := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
    exact Submodule.finrank_orthogonal_span_singleton hone
  let e : (ℝ ∙ one)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdOrthonormalBasis ℝ (ℝ ∙ one)ᗮ).reindex (finCongr hdim)).repr
  refine ⟨fun i => e ⟨a i, hmem i⟩, fun i j hij => ?_⟩
  rw [e.inner_map_map, Submodule.coe_inner]
  show ⟪a i, a j⟫_ℝ < 0
  have h1 : ∀ k : Fin (n + 1), ⟪EuclideanSpace.single k (1 : ℝ), one⟫_ℝ = 1 := by
    intro k
    rw [EuclideanSpace.inner_single_left]
    simp [one]
  have h2 : ⟪one, one⟫_ℝ = (n : ℝ) + 1 := by
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [one]
  have h3 : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [hij]
  have h1' : ∀ k : Fin (n + 1), ⟪one, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = 1 := fun k => by
    rw [real_inner_comm]; exact h1 k
  have : ⟪a i, a j⟫_ℝ = -((n : ℝ) + 1) := by
    simp only [a, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h1, h1', h2, h3]
    ring
  rw [this]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- `pushing-away`. -/
theorem pushing_away (n : ℕ) (_hn : 1 ≤ n) :
    IsGreatest {m : ℕ | ∃ u : Fin m → EuclideanSpace ℝ (Fin n),
      ∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ < 0} (n + 1) :=
  ⟨obtuse_exists n, fun m ⟨u, hu⟩ => obtuse_upper n m u hu⟩

end Arche.Lessons.Claims.P3082B05
