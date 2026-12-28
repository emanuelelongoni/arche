import Mathlib
import Arche.Lessons.Claims.IP2
import Arche.Lessons.Reciprocity.LocalGlobal

/-!
Certificates for claims of the inquiry "Somebody thinks of a place" (`ideal-points`), batch IP3:
fixed points of polynomial maps of prime order, the map of three letters, the points of pairs of
polynomials, the points of the circle on a clock, a polynomial that is a square everywhere, and the
guessing trick with lies.
-/

namespace Arche.Lessons.Claims.IP3

open MvPolynomial

section FixedPoint

variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-- The `k`-fold composition of a polynomial map, as polynomials. -/
private noncomputable def iter (F : Fin n → MvPolynomial (Fin n) R) :
    ℕ → Fin n → MvPolynomial (Fin n) R
  | 0 => X
  | k + 1 => fun i => aeval (iter F k) (F i)

private theorem map_iter (f : R →+* S) (F : Fin n → MvPolynomial (Fin n) R) (k : ℕ) (i : Fin n) :
    map f (iter F k i) = iter (fun j => map f (F j)) k i := by
  induction k generalizing i with
  | zero => simp [iter]
  | succ k ih =>
    have h : (fun j => map f (iter F k j)) = iter (fun j => map f (F j)) k := funext ih
    rw [iter, iter, map_aeval_eq_aeval_map_map, h]

private theorem eval_iter (F : Fin n → MvPolynomial (Fin n) R) (k : ℕ) (v : Fin n → R) (i : Fin n) :
    eval v (iter F k i) = (fun w j => eval w (F j))^[k] v i := by
  induction k generalizing i with
  | zero => simp [iter]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h : (eval v).comp (aeval (R := R) (iter F k)).toRingHom
        = eval (fun j => eval v (iter F k j)) := by
      apply ringHom_ext
      · intro r; simp [algebraMap_eq]
      · intro j; simp
    have := RingHom.congr_fun h (F i)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [iter, this]
    exact congrArg (fun w => eval w (F i)) (funext ih)

/-- `fixed-point`: a polynomial map of complex space whose `q`-fold composition is the identity,
`q` a prime, has a fixed point. -/
theorem fixed_point (q n : ℕ) (hq : q.Prime) (_hn : 1 ≤ n) (F : Fin n → MvPolynomial (Fin n) ℂ)
    (hF : ∀ v : Fin n → ℂ, (fun w i => eval w (F i))^[q] v = v) :
    ∃ v : Fin n → ℂ, (fun i => eval v (F i)) = v := by
  classical
  by_contra hno
  have htop : Ideal.span (Set.range fun i => F i - X i) = ⊤ := by
    have hz : zeroLocus ℂ (Ideal.span (Set.range fun i => F i - X i)) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro v hv
      refine hno ⟨v, funext fun i => ?_⟩
      have := hv (F i - X i) (Ideal.subset_span ⟨i, rfl⟩)
      simpa [sub_eq_zero] using this
    have := vanishingIdeal_zeroLocus_eq_radical (K := ℂ)
      (Ideal.span (Set.range fun i => F i - X i))
    rw [hz, vanishingIdeal_empty] at this
    exact Ideal.radical_eq_top.1 this.symm
  obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun.1
    (htop ▸ Submodule.mem_top : (1 : MvPolynomial (Fin n) ℂ) ∈ _))
  have hGq : ∀ i, iter F q i = X i := by
    intro i
    apply MvPolynomial.funext
    intro v
    rw [eval_iter, hF, eval_X]
  set s : Finset ℂ := (Finset.univ.biUnion fun i => (F i).coeffs ∪ (g i).coeffs) ∪ {(q : ℂ)⁻¹}
    with hs
  set A : Subring ℂ := Subring.closure (s : Set ℂ) with hA
  have hmem : ∀ P : MvPolynomial (Fin n) ℂ, P.coeffs ⊆ s →
      ∃ P' : MvPolynomial (Fin n) A, map A.subtype P' = P := by
    intro P hP
    have : P ∈ Set.range (map (σ := Fin n) A.subtype) := by
      rw [mem_range_map_iff_coeffs_subset]
      intro c hc
      exact ⟨⟨c, Subring.subset_closure (hP hc)⟩, rfl⟩
    exact this
  have hF' : ∀ i, ∃ P' : MvPolynomial (Fin n) A, map A.subtype P' = F i := fun i => by
    refine hmem _ fun c hc => ?_
    rw [hs, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inl ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hc⟩
  have hg' : ∀ i, ∃ P' : MvPolynomial (Fin n) A, map A.subtype P' = g i := fun i => by
    refine hmem _ fun c hc => ?_
    rw [hs, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inl ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hc⟩
  choose F' hF' using hF'
  choose g' hg' using hg'
  have hinj : Function.Injective (map (σ := Fin n) A.subtype) :=
    map_injective _ Subtype.val_injective
  have hsum : ∑ i, g' i * (F' i - X i) = 1 := by
    apply hinj
    simp only [map_sum, map_mul, map_sub, map_one, map_X, hF', hg']
    exact hg
  have hiter : ∀ i, iter F' q i = X i := by
    intro i
    apply hinj
    rw [map_iter, map_X]
    simp only [hF']
    exact hGq i
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  set π : A →+* A ⧸ m := Ideal.Quotient.mk m with hπ
  have hfin : Finite (A ⧸ m) := by
    set t : Finset A := s.attach.image fun c => ⟨c.1, Subring.subset_closure c.2⟩ with ht
    refine Arche.Lessons.Claims.IP2.finite_field (t.image π) ?_
    have h1 : Subring.closure (t : Set A) = ⊤ := by
      have htA : (t : Set A) = ((↑) : A → ℂ) ⁻¹' (s : Set ℂ) := by
        ext x
        constructor
        · intro hx
          obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hx
          exact c.2
        · intro hx
          exact Finset.mem_image.2 ⟨⟨x.1, hx⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
      have himg : A.subtype '' (t : Set A) = (s : Set ℂ) := by
        rw [htA]
        exact Set.image_preimage_eq_of_subset fun c hc =>
          ⟨⟨c, Subring.subset_closure hc⟩, rfl⟩
      have hmap : (Subring.closure (t : Set A)).map A.subtype = A := by
        rw [RingHom.map_closure, himg]
      rw [eq_top_iff]
      intro c _
      have hc : (c : ℂ) ∈ (Subring.closure (t : Set A)).map A.subtype := by
        rw [hmap]; exact c.2
      obtain ⟨d, hd, hdc⟩ := Subring.mem_map.1 hc
      rwa [Subtype.val_injective hdc] at hd
    rw [Finset.coe_image, ← RingHom.map_closure, h1, ← RingHom.range_eq_map,
      RingHom.range_eq_top]
    exact Ideal.Quotient.mk_surjective
  have := Fintype.ofFinite (A ⧸ m)
  have hqA : (q : ℂ)⁻¹ ∈ A :=
    Subring.subset_closure (by simp [hs])
  have hqK : (q : A ⧸ m) ≠ 0 := by
    intro h0
    have h1 : (q : A) * ⟨_, hqA⟩ = 1 := by
      apply Subtype.ext
      have : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
      simp [this]
    have := congrArg π h1
    rw [map_mul, map_natCast, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  set H : Fin n → MvPolynomial (Fin n) (A ⧸ m) := fun i => map π (F' i) with hH
  set f : (Fin n → A ⧸ m) → (Fin n → A ⧸ m) := fun w j => eval w (H j) with hf
  have hfq : ∀ v, f^[q] v = v := by
    intro v
    funext i
    have h1 : iter H q i = X i := by
      rw [hH, ← map_iter, hiter, map_X]
    rw [← eval_iter, h1, eval_X]
  have hcard : ¬ q ∣ Fintype.card (Fin n → A ⧸ m) := by
    intro hd
    obtain ⟨p, hp⟩ := CharP.exists (A ⧸ m)
    obtain ⟨k, hpp, hk⟩ := FiniteField.card (A ⧸ m) p
    rw [Fintype.card_fun, hk, ← pow_mul] at hd
    have : q = p := (Nat.prime_dvd_prime_iff_eq hq hpp).1 (hq.dvd_of_dvd_pow hd)
    subst this
    exact hqK (CharP.cast_eq_zero _ _)
  have : Fact q.Prime := ⟨hq⟩
  let σ : Equiv.Perm (Fin n → A ⧸ m) :=
    { toFun := f
      invFun := f^[q - 1]
      left_inv := fun v => by
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hq.one_le, hfq]
      right_inv := fun v => by
        rw [← Function.iterate_succ_apply' f, Nat.succ_eq_add_one, Nat.sub_add_cancel hq.one_le,
          hfq] }
  have hσ : σ ^ q ^ 1 = 1 := by
    ext1 v
    rw [pow_one, Equiv.Perm.coe_pow]
    exact hfq v
  obtain ⟨v, hv⟩ := Equiv.Perm.exists_fixed_point_of_prime hcard hσ
  have h1 := congrArg (eval v) (congrArg (map π) hsum)
  simp only [map_sum, map_mul, map_sub, map_one, map_X, eval_X] at h1
  have h2 : ∀ i, eval v (map π (F' i)) = v i := fun i => congrFun (show f v = v from hv) i
  simp only [h2, sub_self, mul_zero, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

end FixedPoint

section Three

private noncomputable def x : MvPolynomial (Fin 3) ℂ := X 0
private noncomputable def y : MvPolynomial (Fin 3) ℂ := X 1
private noncomputable def z : MvPolynomial (Fin 3) ℂ := X 2
private noncomputable def u : MvPolynomial (Fin 3) ℂ := 1 + x * y
private noncomputable def w : MvPolynomial (Fin 3) ℂ := 4 + 3 * x * y

private noncomputable def G : Fin 3 → MvPolynomial (Fin 3) ℂ :=
  ![u ^ 3 * z + y ^ 2 * u * w, y + 3 * x * u ^ 2 * z + 3 * x * y ^ 2 * w,
    2 * x - 3 * x ^ 2 * y - x ^ 3 * z]

private theorem hasStrictFDerivAt_eval (p : MvPolynomial (Fin 3) ℂ) (v : Fin 3 → ℂ) :
    HasStrictFDerivAt (𝕜 := ℂ) (fun w => eval w p)
      (∑ i, eval v (pderiv i p) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i)
      v := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    refine (hasStrictFDerivAt_const (𝕜 := ℂ) a v).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun d => ?_
    simp [sum_apply]
  | add p q hp hq =>
    simp only [map_add]
    refine (hp.fun_add hq).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun d => ?_
    simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h := hp.fun_mul (hasStrictFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 3 => ℂ) n v)
    simp only [map_mul, eval_X]
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun d => ?_
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    have : ∑ i, eval v p * eval v (pderiv i (X n : MvPolynomial (Fin 3) ℂ)) * d i
        = eval v p * d n := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hi
        rw [pderiv_X_of_ne hi.symm]
        simp
      · simp
    rw [this, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- A polynomial map of three letters whose Jacobian determinant is a non-zero constant is
injective near each point. -/
private theorem locally_injective (F : Fin 3 → MvPolynomial (Fin 3) ℂ)
    (hF : (Matrix.of fun i j => pderiv j (F i)).det = -2) (v : Fin 3 → ℂ) :
    ∃ U : Set (Fin 3 → ℂ), IsOpen U ∧ v ∈ U ∧ Set.InjOn (fun w i => eval w (F i)) U := by
  set J : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => eval v (pderiv j (F i)) with hJ
  have hdet : J.det = -2 := by
    have : J = (Matrix.of fun i j => pderiv j (F i)).map (eval v) := by
      ext i j; simp [hJ]
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hF, map_neg, map_ofNat]
  have hu : IsUnit J.det := by
    rw [hdet]; exact isUnit_iff_ne_zero.2 (by norm_num)
  let _ := J.invertibleOfIsUnitDet hu
  let e : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ) :=
    (Matrix.toLinearEquiv' J inferInstance).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt (𝕜 := ℂ) (fun w i => eval w (F i))
      (e : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) v := by
    refine hasStrictFDerivAt_pi'.2 fun i => ?_
    refine (hasStrictFDerivAt_eval (F i) v).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun d => ?_
    change _ = (J.mulVec d) i
    simp [hJ, sum_apply, Matrix.mulVec, dotProduct]
  exact ⟨(hd.toOpenPartialHomeomorph _).source, (hd.toOpenPartialHomeomorph _).open_source,
    hd.mem_toOpenPartialHomeomorph_source, by
      simpa only [HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using
        (hd.toOpenPartialHomeomorph _).injOn⟩

/-- `three-to-one`: the determinant of the derivatives of the map of three letters is `-2`, and the
three different points have the same image, so the map is not injective, although it is
injective near each point. -/
theorem three_to_one :
    let x : MvPolynomial (Fin 3) ℂ := X 0;
    let y : MvPolynomial (Fin 3) ℂ := X 1;
    let z : MvPolynomial (Fin 3) ℂ := X 2;
    let u := 1 + x * y;
    let w := 4 + 3 * x * y;
    let F : Fin 3 → MvPolynomial (Fin 3) ℂ :=
      ![u ^ 3 * z + y ^ 2 * u * w, y + 3 * x * u ^ 2 * z + 3 * x * y ^ 2 * w,
        2 * x - 3 * x ^ 2 * y - x ^ 3 * z];
    (Matrix.of fun i j => pderiv j (F i)).det = -2 ∧
      (fun i => eval ![0, 0, -(1 / 4)] (F i)) = ![-(1 / 4), 0, 0] ∧
      (fun i => eval ![1, -(3 / 2), 13 / 2] (F i)) = ![-(1 / 4), 0, 0] ∧
      (fun i => eval ![-1, 3 / 2, 13 / 2] (F i)) = ![-(1 / 4), 0, 0] ∧
      [(![0, 0, -(1 / 4)] : Fin 3 → ℂ), ![1, -(3 / 2), 13 / 2], ![-1, 3 / 2, 13 / 2]].Nodup ∧
      ¬ Function.Injective (fun (v : Fin 3 → ℂ) i => eval v (F i)) ∧
      (∀ p : Fin 3 → ℂ, ∃ U : Set (Fin 3 → ℂ), IsOpen U ∧ p ∈ U ∧
        Set.InjOn (fun v i => eval v (F i)) U) := by
  intro x y z u w F
  have hdet : (Matrix.of fun i j => pderiv j (F i)).det = -2 := by
    have h3 : ∀ j : Fin 3, pderiv j (3 : MvPolynomial (Fin 3) ℂ) = 0 := fun j =>
      (pderiv j).map_natCast 3
    have h4 : ∀ j : Fin 3, pderiv j (4 : MvPolynomial (Fin 3) ℂ) = 0 := fun j =>
      (pderiv j).map_natCast 4
    have h2 : ∀ j : Fin 3, pderiv j (2 : MvPolynomial (Fin 3) ℂ) = 0 := fun j =>
      (pderiv j).map_natCast 2
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, u, w, x, y, z, map_add, map_sub, pderiv_mul, pderiv_pow,
      pderiv_one, h2, h3, h4, pderiv_X_self, ne_eq, Fin.reduceEq, not_false_eq_true,
      pderiv_X_of_ne]
    push_cast
    ring
  have h1 : (fun i => eval ![0, 0, -(1 / 4)] (F i)) = ![-(1 / 4), 0, 0] := by
    funext i
    fin_cases i <;> simp [F, u, w, x, y, z] <;> norm_num
  have h2 : (fun i => eval ![1, -(3 / 2), 13 / 2] (F i)) = ![-(1 / 4), 0, 0] := by
    funext i
    fin_cases i <;> simp [F, u, w, x, y, z] <;> norm_num
  have h3 : (fun i => eval ![-1, 3 / 2, 13 / 2] (F i)) = ![-(1 / 4), 0, 0] := by
    funext i
    fin_cases i <;> simp [F, u, w, x, y, z] <;> norm_num
  have ne12 : (![0, 0, -(1 / 4)] : Fin 3 → ℂ) ≠ ![1, -(3 / 2), 13 / 2] := fun h => by
    simpa using congrFun h 0
  have ne13 : (![0, 0, -(1 / 4)] : Fin 3 → ℂ) ≠ ![-1, 3 / 2, 13 / 2] := fun h => by
    simpa using congrFun h 0
  have ne23 : (![1, -(3 / 2), 13 / 2] : Fin 3 → ℂ) ≠ ![-1, 3 / 2, 13 / 2] := fun h => by
    have := congrFun h 0
    norm_num at this
  refine ⟨hdet, h1, h2, h3, ?_, fun h => ne12 (h (h1.trans h2.symm)),
    locally_injective F hdet⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨ne12, ne13⟩, ne23⟩

end Three

section Pairs

open Polynomial in
/-- A ring map from pairs of real polynomials to the reals that is honest on the constant
pairs is the value of one of the two polynomials at a place. -/
private theorem pairs_point (φ : Polynomial ℝ × Polynomial ℝ →+* ℝ)
    (h : ∀ r : ℝ, φ (Polynomial.C r, Polynomial.C r) = r) :
    ∃ c : ℝ, (∀ f g : Polynomial ℝ, φ (f, g) = f.eval c) ∨
      (∀ f g : Polynomial ℝ, φ (f, g) = g.eval c) := by
  have he : φ (1, 0) * φ (1, 0) = φ (1, 0) := by
    rw [← map_mul]; congr 1; simp
  have hsum : φ (1, 0) + φ (0, 1) = 1 := by
    rw [← map_add, ← map_one φ]; congr 1; simp
  have key : ∀ ψ : ℝ[X] →+* ℝ, (∀ r, ψ (Polynomial.C r) = r) → ∀ f : ℝ[X], ψ f = f.eval (ψ X) := by
    intro ψ hψ f
    have : ψ = evalRingHom (ψ X) := by
      apply Polynomial.ringHom_ext
      · intro r; simp [hψ]
      · simp
    exact RingHom.congr_fun this f
  have h01 : φ (1, 0) = 0 ∨ φ (1, 0) = 1 := by
    have : φ (1, 0) * (φ (1, 0) - 1) = 0 := by rw [mul_sub, he, mul_one, sub_self]
    rcases mul_eq_zero.1 this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h1)
  rcases h01 with h0 | h1
  · have h1' : φ (0, 1) = 1 := by rwa [h0, zero_add] at hsum
    have hg : ∀ f g : ℝ[X], φ (f, g) = φ (g, g) := by
      intro f g
      have a : φ (f, g) * φ (0, 1) = φ (g, g) * φ (0, 1) := by
        rw [← map_mul, ← map_mul]; congr 1; simp
      rwa [h1', mul_one, mul_one] at a
    let ψ : ℝ[X] →+* ℝ := φ.comp ((RingHom.id _).prod (RingHom.id _))
    refine ⟨ψ X, Or.inr fun f g => ?_⟩
    rw [hg]
    exact key ψ h g
  · have hf : ∀ f g : ℝ[X], φ (f, g) = φ (f, f) := by
      intro f g
      have a : φ (f, g) * φ (1, 0) = φ (f, f) * φ (1, 0) := by
        rw [← map_mul, ← map_mul]; congr 1; simp
      rwa [h1, mul_one, mul_one] at a
    let ψ : ℝ[X] →+* ℝ := φ.comp ((RingHom.id _).prod (RingHom.id _))
    refine ⟨ψ X, Or.inl fun f g => ?_⟩
    rw [hf]
    exact key ψ h f

open Polynomial in
/-- `pairs`: a ring map from pairs of real polynomials to the reals that is honest on the constant
pairs is the value of one of the two polynomials at a place, and these points are two separate
lines. The maps `L` and `R` are the
evaluations of the first and of the second polynomial. -/
theorem pairs :
    (∀ φ : ℝ[X] × ℝ[X] →+* ℝ, (∀ r : ℝ, φ (Polynomial.C r, Polynomial.C r) = r) →
      ∃ c : ℝ, (∀ f g : ℝ[X], φ (f, g) = f.eval c) ∨ (∀ f g : ℝ[X], φ (f, g) = g.eval c)) ∧
    let L : ℝ → (ℝ[X] × ℝ[X] →+* ℝ) := fun c => (evalRingHom c).comp (RingHom.fst _ _);
    let R : ℝ → (ℝ[X] × ℝ[X] →+* ℝ) := fun c => (evalRingHom c).comp (RingHom.snd _ _);
    {φ : ℝ[X] × ℝ[X] →+* ℝ | ∀ r : ℝ, φ (Polynomial.C r, Polynomial.C r) = r}
        = Set.range L ∪ Set.range R ∧
      Function.Injective L ∧ Function.Injective R ∧ Disjoint (Set.range L) (Set.range R) := by
  refine ⟨pairs_point, ?_⟩
  intro L R
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext φ
    constructor
    · intro h
      obtain ⟨c, hc | hc⟩ := pairs_point φ h
      · exact Or.inl ⟨c, RingHom.ext fun p => by simpa [L] using (hc p.1 p.2).symm⟩
      · exact Or.inr ⟨c, RingHom.ext fun p => by simpa [R] using (hc p.1 p.2).symm⟩
    · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩) r <;> simp [L, R]
  · intro a b h
    simpa [L] using RingHom.congr_fun h (Polynomial.X, 0)
  · intro a b h
    simpa [R] using RingHom.congr_fun h (0, Polynomial.X)
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    have := RingHom.congr_fun h (1, 0)
    simp [L, R] at this

end Pairs

section Circle

/-- `circle-count`: the number of points of the circle on a clock with an odd prime number of
hours. -/
theorem circle_count (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (IsSquare (-1 : ZMod p) →
        Nat.card {a : ZMod p × ZMod p // a.1 ^ 2 + a.2 ^ 2 = 1} = p - 1) ∧
      (¬ IsSquare (-1 : ZMod p) →
        Nat.card {a : ZMod p × ZMod p // a.1 ^ 2 + a.2 ^ 2 = 1} = p + 1) := by
  classical
  have hpr : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).1 this)
  -- the points other than `(-1, 0)` correspond to the slopes `t` with `1 + t ^ 2 ≠ 0`
  have hx : ∀ a : ZMod p × ZMod p, a.1 ^ 2 + a.2 ^ 2 = 1 → a ≠ (-1, 0) → a.1 + 1 ≠ 0 := by
    intro a ha hne h
    have h1 : a.1 = -1 := eq_neg_of_add_eq_zero_left h
    rw [h1] at ha
    have : a.2 ^ 2 = 0 := by linear_combination ha
    exact hne (Prod.ext h1 (pow_eq_zero_iff two_ne_zero |>.1 this))
  have ht : ∀ a : ZMod p × ZMod p, a.1 ^ 2 + a.2 ^ 2 = 1 → a.1 + 1 ≠ 0 →
      1 + (a.2 / (a.1 + 1)) ^ 2 = 2 / (a.1 + 1) := by
    intro a ha h
    field_simp
    linear_combination ha
  let e : {t : ZMod p // 1 + t ^ 2 ≠ 0} ≃
      {a : ZMod p × ZMod p // (a.1 ^ 2 + a.2 ^ 2 = 1) ∧ a ≠ (-1, 0)} :=
    { toFun := fun t => ⟨((1 - t.1 ^ 2) / (1 + t.1 ^ 2), 2 * t.1 / (1 + t.1 ^ 2)), by
        have h := t.2
        refine ⟨?_, ?_⟩
        · show ((1 - t.1 ^ 2) / (1 + t.1 ^ 2)) ^ 2 + (2 * t.1 / (1 + t.1 ^ 2)) ^ 2 = 1
          rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero _ h)]
          ring
        · intro hc
          have h1 := congrArg Prod.fst hc
          simp only at h1
          rw [div_eq_iff h] at h1
          exact h2 (by linear_combination h1)⟩
      invFun := fun a => ⟨a.1.2 / (a.1.1 + 1), by
        have h := hx a.1 a.2.1 a.2.2
        rw [ht a.1 a.2.1 h]
        exact div_ne_zero h2 h⟩
      left_inv := fun t => by
        apply Subtype.ext
        have h := t.2
        have h1 : (1 - t.1 ^ 2) / (1 + t.1 ^ 2) + 1 = 2 / (1 + t.1 ^ 2) := by
          rw [div_add_one h]; congr 1; ring
        show 2 * t.1 / (1 + t.1 ^ 2) / ((1 - t.1 ^ 2) / (1 + t.1 ^ 2) + 1) = t.1
        rw [h1, div_div_div_cancel_right₀ h, mul_div_cancel_left₀ _ h2]
      right_inv := fun a => by
        apply Subtype.ext
        have h := hx a.1 a.2.1 a.2.2
        have ha := a.2.1
        have h1 := ht a.1 ha h
        have h3 : 1 - (a.1.2 / (a.1.1 + 1)) ^ 2 = 2 * a.1.1 / (a.1.1 + 1) := by
          have : 1 - (a.1.2 / (a.1.1 + 1)) ^ 2 = 2 - 2 / (a.1.1 + 1) := by
            linear_combination -h1
          rw [this]
          field_simp
          ring
        apply Prod.ext
        · show (1 - (a.1.2 / (a.1.1 + 1)) ^ 2) / (1 + (a.1.2 / (a.1.1 + 1)) ^ 2) = a.1.1
          rw [h1, h3, div_div_div_cancel_right₀ h, mul_div_cancel_left₀ _ h2]
        · show 2 * (a.1.2 / (a.1.1 + 1)) / (1 + (a.1.2 / (a.1.1 + 1)) ^ 2) = a.1.2
          rw [h1]
          field_simp }
  have hpt : ((-1, 0) : ZMod p × ZMod p).1 ^ 2 + ((-1, 0) : ZMod p × ZMod p).2 ^ 2 = 1 := by simp
  have hcount : Nat.card {a : ZMod p × ZMod p // a.1 ^ 2 + a.2 ^ 2 = 1}
      = Nat.card {t : ZMod p // 1 + t ^ 2 ≠ 0} + 1 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype]
    rw [← Finset.filter_filter, Finset.filter_ne', Finset.card_erase_add_one]
    simp
  have hslopes : Nat.card {t : ZMod p // 1 + t ^ 2 ≠ 0}
      + (Finset.univ.filter fun t : ZMod p => 1 + t ^ 2 = 0).card = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, add_comm,
      Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card]
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨i, hi⟩ := hs
    have hi2 : i ^ 2 = -1 := by rw [sq, ← hi]
    have hne : i ≠ -i := by
      intro h
      have : 2 * i = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · exact h2 h'
      · rw [h', mul_zero, neg_eq_zero] at hi
        exact one_ne_zero hi
    have : (Finset.univ.filter fun t : ZMod p => 1 + t ^ 2 = 0) = {i, -i} := by
      ext t
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and]
      rw [← sq_eq_sq_iff_eq_or_eq_neg, hi2]
      exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    rw [this, Finset.card_pair hne] at hslopes
    omega
  · have : (Finset.univ.filter fun t : ZMod p => 1 + t ^ 2 = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t _ h
      exact hs ⟨t, by linear_combination -h⟩
    rw [this, Finset.card_empty] at hslopes
    omega

end Circle

section Square

/-- `square-everywhere`: a polynomial with whole coefficients whose values are squares modulo every
prime takes only squares. -/
theorem square_everywhere (f : Polynomial ℤ)
    (h : ∀ p : ℕ, p.Prime → ∀ a : ℤ, IsSquare ((f.eval a : ℤ) : ZMod p)) :
    ∀ n : ℤ, ∃ b : ℤ, f.eval n = b ^ 2 := by
  intro n
  refine (Arche.Lessons.Reciprocity.LocalGlobal.localGlobal (f.eval n)).1 fun p hp => ?_
  obtain ⟨c, hc⟩ := h p hp n
  obtain ⟨d, hd⟩ := ZMod.intCast_surjective c
  exact ⟨d, by rw [hc, hd, sq]⟩

end Square

section Lie

/-- `one-lie`: with `3 + 2 * k` primes and at most `k` wrong remainders for each candidate, only one
number from `0` to `1000` explains the list. -/
theorem one_lie (k : ℕ) (p : Fin (3 + 2 * k) → ℕ) (hmono : StrictMono p)
    (hp : ∀ i, (p i).Prime)
    (hbig : 1001 ≤ p ⟨0, by omega⟩ * p ⟨1, by omega⟩ * p ⟨2, by omega⟩)
    (a : Fin (3 + 2 * k) → ℕ) (m n : ℕ) (hm : m ≤ 1000) (hn : n ≤ 1000)
    (hma : (Finset.univ.filter fun i => m % p i ≠ a i).card ≤ k)
    (hna : (Finset.univ.filter fun i => n % p i ≠ a i).card ≤ k) : m = n := by
  set S := Finset.univ.filter fun i => m % p i = a i ∧ n % p i = a i with hS
  have h3 : 3 ≤ S.card := by
    have hsub : Finset.univ \ S ⊆ (Finset.univ.filter fun i => m % p i ≠ a i)
        ∪ (Finset.univ.filter fun i => n % p i ≠ a i) := by
      intro i hi
      simp only [hS, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_union] at hi ⊢
      exact not_and_or.1 hi
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  let f := S.orderEmbOfCardLe h3
  have hf : StrictMono f := f.strictMono
  have h01 : (f 0).val < (f 1).val := hf (show (0 : Fin 3) < 1 by decide)
  have h12 : (f 1).val < (f 2).val := hf (show (1 : Fin 3) < 2 by decide)
  have hle : ∀ (j : ℕ) (hj : j < 3 + 2 * k) (i : Fin (3 + 2 * k)), j ≤ i.val →
      p ⟨j, hj⟩ ≤ p i := fun j hj i h => hmono.monotone h
  have hprod : 1001 ≤ p (f 0) * p (f 1) * p (f 2) :=
    hbig.trans (Nat.mul_le_mul (Nat.mul_le_mul (hle 0 _ _ (Nat.zero_le _))
      (hle 1 _ _ (by omega))) (hle 2 _ _ (by omega)))
  have hdvd : ∀ j, ((p (f j) : ℕ) : ℤ) ∣ (n : ℤ) - m := by
    intro j
    have hj : f j ∈ S := S.orderEmbOfCardLe_mem h3 j
    have hj' := (Finset.mem_filter.1 hj).2
    have : m ≡ n [MOD p (f j)] := hj'.1.trans hj'.2.symm
    exact Nat.modEq_iff_dvd.1 this
  have hcop : ∀ i j : Fin 3, i < j → Nat.Coprime (p (f i)) (p (f j)) := fun i j h =>
    (Nat.coprime_primes (hp _) (hp _)).2 (hmono (hf h)).ne
  have hall : ((p (f 0) * p (f 1) * p (f 2) : ℕ) : ℤ) ∣ (n : ℤ) - m := by
    rw [Int.natCast_dvd]
    have d : ∀ j, p (f j) ∣ ((n : ℤ) - m).natAbs := fun j => Int.natCast_dvd.1 (hdvd j)
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (Nat.Coprime.mul_left (hcop 0 2 (by decide)) (hcop 1 2 (by decide)))
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (hcop 0 1 (by decide)) (d 0) (d 1)) (d 2)
  have h0 : (n : ℤ) - m = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hall
    rw [abs_lt]
    omega
  omega

end Lie

end Arche.Lessons.Claims.IP3
