import Arche.Lessons.RealClosed.Shared
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.RingTheory.Polynomial.Vieta

/-! # `R(i)` is algebraically closed, with symmetric functions of the roots
(logic.real.adjoin-i.proof-by-symmetric-functions) -/

open Polynomial IntermediateField
namespace Arche.Lessons.RealClosed.AdjoinISymmetric
open Shared

section Pairs
variable {A : Type*} [CommRing A] {d : ℕ}

/-- The number `x_j + x_k + t x_j x_k` for an unordered pair `{j, k}`. -/
def pairValue (t : ℕ) (x : Fin d → A) : Sym2 (Fin d) → A :=
  Sym2.lift ⟨fun j k => x j + x k + t * (x j * x k), fun j k => by ring⟩

lemma pairValue_mk (t : ℕ) (x : Fin d → A) (j k : Fin d) :
    pairValue t x s(j, k) = x j + x k + t * (x j * x k) := rfl

/-- The pairs with `j ≠ k`. -/
def pairs (d : ℕ) : Finset (Sym2 (Fin d)) := Finset.univ.filter fun s => ¬ s.IsDiag

lemma card_pairs (d : ℕ) : (pairs d).card = d.choose 2 := by
  rw [pairs, ← Fintype.card_subtype, Sym2.card_subtype_not_diag, Fintype.card_fin]

/-- The polynomial `g_t` with the roots `x_j + x_k + t x_j x_k`. -/
noncomputable def pairPoly (t : ℕ) (x : Fin d → A) : A[X] :=
  ∏ s ∈ pairs d, (X - C (pairValue t x s))

lemma pairPoly_map {B : Type*} [CommRing B] (φ : A →+* B) (t : ℕ) (x : Fin d → A) :
    (pairPoly t x).map φ = pairPoly t (φ ∘ x) := by
  rw [pairPoly, pairPoly, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  induction s with
  | _ j k => simp [pairValue_mk]

/-- A permutation of the `x_j` permutes the numbers `x_j + x_k + t x_j x_k`. -/
lemma pairPoly_perm (t : ℕ) (x : Fin d → A) (σ : Equiv.Perm (Fin d)) :
    pairPoly t (x ∘ σ) = pairPoly t x := by
  refine Finset.prod_bij (fun s _ => s.map σ) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rwa [Sym2.isDiag_map σ.injective]
  · intro s _ s' _ h
    exact Sym2.map.injective σ.injective h
  · intro s hs
    refine ⟨s.map σ.symm, ?_, ?_⟩
    · simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rwa [Sym2.isDiag_map σ.symm.injective]
    · rw [Sym2.map_map]; simp
  · intro s _
    induction s with
    | _ j k => rfl

lemma pairPoly_monic (t : ℕ) (x : Fin d → A) : (pairPoly t x).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma pairPoly_natDegree [Nontrivial A] (t : ℕ) (x : Fin d → A) :
    (pairPoly t x).natDegree = d.choose 2 := by
  rw [pairPoly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp [card_pairs]

end Pairs

/-! ### Step 1: polynomials over `R` -/

/-- A symmetric polynomial over `R` in the roots `x_j` of a monic polynomial over `R` has a value in
`R`. -/
lemma aeval_symmetric_mem {R E : Type*} [Field R] [Field E] [Algebra R E] {f : R[X]}
    {x : Fin f.natDegree → E} (hx : f.map (algebraMap R E) = ∏ j, (X - C (x j)))
    {p : MvPolynomial (Fin f.natDegree) R} (hp : p.IsSymmetric) :
    MvPolynomial.aeval x p ∈ (⊥ : Subalgebra R E) := by
  rw [← MvPolynomial.symmetricSubalgebra.aevalMultiset_map (R := R) x ⟨p, hp⟩]
  refine MvPolynomial.symmetricSubalgebra.aevalMultiset_mem ⊥ fun i hi => ?_
  rw [Fintype.card_fin] at hi
  -- The elementary symmetric functions of the roots are the coefficients up to a sign.
  have h := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map x) (k := f.natDegree - (i + 1))
    (by simp)
  have hprod : ((Finset.univ.val.map x).map fun t => X - C t).prod = f.map (algebraMap R E) := by
    rw [hx, Multiset.map_map]; rfl
  rw [hprod, coeff_map] at h
  have hcard : Multiset.card (Finset.univ.val.map x) - (f.natDegree - (i + 1)) = i + 1 := by
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    omega
  rw [hcard] at h
  have h' : (Finset.univ.val.map x).esymm (i + 1) =
      (-1) ^ (i + 1) * algebraMap R E (f.coeff (f.natDegree - (i + 1))) := by
    rw [h, ← mul_assoc, ← mul_pow]; simp
  rw [h']
  exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (Subalgebra.algebraMap_mem _ _)

/-- The coefficients of `g_t` are symmetric polynomials in the `x_j` over `R`. So they lie in `R`. -/
lemma pairPoly_lifts {R E : Type*} [Field R] [Field E] [Algebra R E] {f : R[X]}
    {x : Fin f.natDegree → E} (hx : f.map (algebraMap R E) = ∏ j, (X - C (x j))) (t : ℕ) :
    ∃ g : R[X], g.map (algebraMap R E) = pairPoly t x := by
  refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n => ?_)
  set G : (MvPolynomial (Fin f.natDegree) R)[X] := pairPoly t MvPolynomial.X
  have hsymm : (G.coeff n).IsSymmetric := by
    intro σ
    have h := pairPoly_map (MvPolynomial.rename (R := R) σ).toRingHom t MvPolynomial.X
    have h' : ((MvPolynomial.rename (R := R) σ).toRingHom ∘ MvPolynomial.X) =
        (MvPolynomial.X ∘ σ : Fin f.natDegree → MvPolynomial (Fin f.natDegree) R) := by
      funext j; exact MvPolynomial.rename_X _ _
    rw [h', pairPoly_perm] at h
    have := congrArg (fun p => p.coeff n) h
    simp only [coeff_map] at this
    exact this
  have hval : (pairPoly t x).coeff n = MvPolynomial.aeval x (G.coeff n) := by
    have h := pairPoly_map (MvPolynomial.aeval (R := R) x).toRingHom t MvPolynomial.X
    have h' : ((MvPolynomial.aeval (R := R) x).toRingHom ∘ MvPolynomial.X) = x := by
      funext j; exact MvPolynomial.aeval_X _ _
    rw [h'] at h
    rw [← h, coeff_map]; rfl
  rw [hval]
  exact Algebra.mem_bot.1 (aeval_symmetric_mem hx hsymm)

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {D : Type*} [Field D] [Algebra R D] {i : D}

/-- If the sum and the product of two elements lie in `D = R(i)`, so do the elements: they are the roots
of a quadratic polynomial over `D`. -/
lemma exists_eq_of_sum_of_prod (h : SquaresAndOddRoots R) (hi : i ^ 2 = -1) (hD : R⟮i⟯ = ⊤)
    {E : Type*} [Field E] [Algebra D E] {x y : E} {s p : D} (hs : algebraMap D E s = x + y)
    (hp : algebraMap D E p = x * y) : ∃ w : D, algebraMap D E w = x := by
  have : CharZero D := charZero_of_injective_algebraMap (algebraMap R D).injective
  obtain ⟨w, hw⟩ := exists_root_of_natDegree_eq_two two_ne_zero (isSquare_withI h hi hD)
    (q := X ^ 2 - C s * X + C p) (by compute_degree!)
  have hw' := congrArg (algebraMap D E) hw
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, map_add, map_sub, map_mul,
    map_pow, map_zero, hs, hp] at hw'
  have h0 : (algebraMap D E w - x) * (algebraMap D E w - y) = 0 := by linear_combination hw'
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact ⟨w, sub_eq_zero.1 h0⟩
  · exact ⟨s - w, by rw [map_sub, hs, sub_eq_zero.1 h0]; ring⟩

lemma exists_enum {E : Type*} (M : Multiset E) {n : ℕ} (hn : Multiset.card M = n) :
    ∃ x : Fin n → E, M = Finset.univ.val.map x := by
  obtain ⟨l, rfl⟩ : ∃ l : List E, M = l := ⟨M.toList, M.coe_toList.symm⟩
  rw [Multiset.coe_card] at hn
  subst hn
  exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]⟩

/-- Induction on `m`, where the degree is `2^m u` with odd `u`. -/
lemma exists_root_real (h : SquaresAndOddRoots R) (hi : i ^ 2 = -1) (hD : R⟮i⟯ = ⊤) (m : ℕ) :
    ∀ (u : ℕ) (f : R[X]), Odd u → f.Monic → f.natDegree = 2 ^ m * u → ∃ z : D, aeval z f = 0 := by
  induction m with
  | zero =>
    intro u f hu _ hd
    obtain ⟨x, hx⟩ := h.root f (by rw [hd]; simpa using hu)
    exact ⟨algebraMap R D x, by rw [aeval_algebraMap_apply_eq_algebraMap_eval, hx, map_zero]⟩
  | succ m ih =>
    intro u f hu hf hd
    have : CharZero D := charZero_of_injective_algebraMap (algebraMap R D).injective
    -- The roots `x_j` in a larger field `E`.
    let E := AlgebraicClosure D
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap D E).injective
    obtain ⟨x, hx⟩ : ∃ x : Fin f.natDegree → E, f.map (algebraMap R E) = ∏ j, (X - C (x j)) := by
      have hs : (f.map (algebraMap R E)).Splits := IsAlgClosed.splits _
      obtain ⟨x, hx⟩ := exists_enum (f.map (algebraMap R E)).roots
        (by rw [← hs.natDegree_eq_card_roots, natDegree_map] : _ = f.natDegree)
      refine ⟨x, (hs.eq_prod_roots_of_monic (hf.map _)).trans ?_⟩
      rw [hx, Multiset.map_map]
      rfl
    -- The degree of `g_t` is `2^m u (d - 1)`.
    have hchoose : f.natDegree.choose 2 = 2 ^ m * (u * (f.natDegree - 1)) := by
      rw [Nat.choose_two_right, hd, pow_succ]
      rw [show 2 ^ m * 2 * u * (2 ^ m * 2 * u - 1) = 2 ^ m * (u * (2 ^ m * 2 * u - 1)) * 2 by ring]
      exact Nat.mul_div_cancel _ two_pos
    have hodd : Odd (u * (f.natDegree - 1)) := by
      refine hu.mul (Nat.Even.sub_odd ?_ ?_ odd_one)
      · rw [hd]; exact Nat.mul_pos (by positivity) hu.pos
      · rw [hd, pow_succ]; exact ((even_two.mul_left _).mul_right _)
    -- By induction one of the numbers `x_j + x_k + t x_j x_k` lies in `D`.
    have key : ∀ t : ℕ, ∃ s : Sym2 (Fin f.natDegree), ∃ z : D, algebraMap D E z = pairValue t x s := by
      intro t
      obtain ⟨g, hg⟩ := pairPoly_lifts hx t
      have hgm : g.Monic := by
        rw [← monic_map_iff (f := algebraMap R E), hg]; exact pairPoly_monic t x
      have hgd : g.natDegree = 2 ^ m * (u * (f.natDegree - 1)) := by
        rw [← natDegree_map (algebraMap R E), hg, pairPoly_natDegree, hchoose]
      obtain ⟨z, hz⟩ := ih _ g hodd hgm hgd
      have hz' : (pairPoly t x).eval (algebraMap D E z) = 0 := by
        rw [← hg, eval_map_algebraMap, aeval_algebraMap_apply, hz, map_zero]
      rw [pairPoly, eval_prod, Finset.prod_eq_zero_iff] at hz'
      obtain ⟨s, -, hs⟩ := hz'
      exact ⟨s, z, by simpa [sub_eq_zero] using hs⟩
    choose s z hsz using key
    -- For one pair this holds for two different `t`.
    obtain ⟨t, t', htt, hst⟩ := Finite.exists_ne_map_eq_of_infinite s
    obtain ⟨j, k, hjk⟩ : ∃ j k, s t = s(j, k) := by
      induction hs : s t with
      | _ j k => exact ⟨j, k, rfl⟩
    have e1 := hsz t
    have e2 := hsz t'
    rw [hjk, pairValue_mk] at e1
    rw [← hst, hjk, pairValue_mk] at e2
    have htt' : (t : D) - t' ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne htt)
    have hprod : algebraMap D E ((z t - z t') / (t - t')) = x j * x k := by
      have : algebraMap D E (t - t') ≠ 0 := (_root_.map_ne_zero _).2 htt'
      rw [map_div₀, div_eq_iff this, map_sub, e1, e2, map_sub, map_natCast, map_natCast]
      ring
    have hsum : algebraMap D E (z t - t * ((z t - z t') / (t - t'))) = x j + x k := by
      rw [map_sub, map_mul, hprod, e1, map_natCast]; ring
    obtain ⟨w, hw⟩ := exists_eq_of_sum_of_prod h hi hD hsum hprod
    refine ⟨w, (algebraMap D E).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply, hw, ← eval_map_algebraMap, hx, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-! ### Step 2: all polynomials -/

/-- The conjugation of `R(i)`. -/
lemma exists_conj (hi : i ^ 2 = -1) (hD : R⟮i⟯ = ⊤) : ∃ τ : D →ₐ[R] D, (∀ z, τ (τ z) = z) ∧
    ∀ z, τ z = z → ∃ a, algebraMap R D a = z := by
  have hmin : minpoly R i = X ^ 2 + 1 :=
    (minpoly.eq_of_irreducible_of_monic irreducible_X_sq_add_one (by simp [hi]) (by monicity!)).symm
  have hint : IsIntegral R i := ⟨X ^ 2 + 1, by monicity!, by simp [hi]⟩
  let pb := adjoin.powerBasis hint
  let τ₀ : R⟮i⟯ →ₐ[R] D := pb.lift (-i) (by
    rw [adjoin.powerBasis_gen, minpoly_gen, hmin]; simp [hi])
  have hτ₀ : τ₀ (AdjoinSimple.gen R i) = -i := by
    rw [← adjoin.powerBasis_gen hint]; exact pb.lift_gen _ _
  let τ : D →ₐ[R] D := τ₀.comp ((equivOfEq hD).trans topEquiv).symm.toAlgHom
  have hτi : τ i = -i := by
    rw [← hτ₀]
    change τ₀ _ = _
    congr 1
  have hτ : ∀ a b : R, τ (algebraMap R D a + algebraMap R D b * i) =
      algebraMap R D a - algebraMap R D b * i := by
    intro a b
    rw [map_add, map_mul, hτi, τ.commutes, τ.commutes]; ring
  have : CharZero D := charZero_of_injective_algebraMap (algebraMap R D).injective
  refine ⟨τ, fun z => ?_, fun z hz => ?_⟩
  · obtain ⟨a, b, rfl⟩ := exists_eq_add_mul hi hD z
    rw [hτ, map_sub, map_mul, hτi, τ.commutes, τ.commutes]; ring
  · obtain ⟨a, b, rfl⟩ := exists_eq_add_mul hi hD z
    rw [hτ] at hz
    refine ⟨a, ?_⟩
    have : 2 * (algebraMap R D b * i) = 0 := by linear_combination -hz
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h two_ne_zero
    · rw [h, add_zero]

/-- logic.real.adjoin-i.proof-by-symmetric-functions. If in the ordered field `R` each positive element is
a square and each polynomial of odd degree has a root, then `R(i)` with `i² = -1` is algebraically
closed. -/
theorem isAlgClosed_adjoin_i {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (square : ∀ a : R, 0 < a → ∃ b, b ^ 2 = a)
    (root : ∀ f : R[X], Odd f.natDegree → ∃ x, f.eval x = 0)
    {D : Type*} [Field D] [Algebra R D] {i : D} (hi : i ^ 2 = -1) (hD : R⟮i⟯ = ⊤) :
    IsAlgClosed D := by
  have h : SquaresAndOddRoots R := ⟨square, root⟩
  obtain ⟨τ, hττ, hfix⟩ := exists_conj hi hD
  refine .of_exists_root _ fun f hf hirr => ?_
  -- `f` times the conjugate polynomial has coefficients in `R`.
  set f' := f.map τ.toRingHom with hf'
  have hcomp : τ.toRingHom.comp τ.toRingHom = RingHom.id D := RingHom.ext hττ
  have hf'' : f'.map τ.toRingHom = f := by rw [hf', Polynomial.map_map, hcomp, Polynomial.map_id]
  have hff : (f * f').map τ.toRingHom = f * f' := by rw [Polynomial.map_mul, hf'', ← hf', mul_comm]
  obtain ⟨g, hg⟩ : ∃ g : R[X], g.map (algebraMap R D) = f * f' := by
    refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n => ?_)
    refine hfix _ ?_
    have := congrArg (fun p => p.coeff n) hff
    simp only [coeff_map] at this
    exact this
  have hf'm : f'.Monic := hf.map _
  have hgm : g.Monic := by
    rw [← monic_map_iff (f := algebraMap R D), hg]; exact hf.mul hf'm
  have hgd : g.natDegree ≠ 0 := by
    rw [← natDegree_map (algebraMap R D), hg, hf.natDegree_mul hf'm]
    have := hirr.natDegree_pos
    omega
  obtain ⟨m, u, hu, hd⟩ := Nat.exists_eq_two_pow_mul_odd hgd
  obtain ⟨z, hz⟩ := exists_root_real h hi hD m u g hu hgm hd
  rw [← eval_map_algebraMap, hg, eval_mul] at hz
  rcases mul_eq_zero.1 hz with hz | hz
  · exact ⟨z, hz⟩
  · refine ⟨τ z, ?_⟩
    have := congrArg τ.toRingHom hz
    rw [map_zero, ← eval_map_apply, hf''] at this
    exact this

end Arche.Lessons.RealClosed.AdjoinISymmetric
