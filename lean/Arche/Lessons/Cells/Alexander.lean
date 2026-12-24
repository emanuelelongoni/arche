import Arche.Lessons.Cells.AlexanderModule
import Arche.Lessons.Cells.KnotPlane

/-! `top.knots.alexander.proof`, steps 3 to 5. -/

set_option autoImplicit false

namespace Arche.Lessons.Cells.Alexander
open Arche.Lessons.Knots Diagram Colouring
open AlexanderModule KnotPlane
open scoped LaurentPolynomial Matrix
open LaurentPolynomial (T)

/-- The units of `Λ` are `±t^k`. -/
theorem unit_iff (u : Λ) : IsUnit u ↔ ∃ k : ℤ, u = T k ∨ u = -T k := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow (u : Λ)
    obtain ⟨m, q, hq⟩ := LaurentPolynomial.exists_T_pow (↑u⁻¹ : Λ)
    have e : p * q = Polynomial.X ^ (n + m) := by
      apply Polynomial.toLaurent_injective
      rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow]
      calc (u : Λ) * T n * (↑u⁻¹ * T m) = (u * ↑u⁻¹ : Λ) * (T n * T m) := by ring
        _ = _ := by rw [Units.mul_inv, one_mul, ← LaurentPolynomial.T_add]; push_cast; rfl
    obtain ⟨i, _, v, hv⟩ := (dvd_prime_pow Polynomial.prime_X _).mp (Dvd.intro q e)
    obtain ⟨r, hr, hrv⟩ := Polynomial.isUnit_iff.mp (v⁻¹).isUnit
    have hp' : p = Polynomial.C r * Polynomial.X ^ i := by
      rw [hrv, ← hv, mul_comm p, ← mul_assoc, Units.inv_mul, one_mul]
    have hu : (u : Λ) = (LaurentPolynomial.C r : Λ) * (T (i - n) : Λ) := by
      have : (u : Λ) = ((u : Λ) * T n) * T (-n) := by
        rw [mul_assoc, ← LaurentPolynomial.T_add]; simp
      rw [this, ← hp, hp', map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow, mul_assoc,
        ← LaurentPolynomial.T_add, sub_eq_add_neg]
    refine ⟨i - n, ?_⟩
    rcases Int.isUnit_iff.mp hr with rfl | rfl
    · left; rw [hu]; simp
    · right; rw [hu]; simp
  · rintro ⟨k, rfl | rfl⟩
    · exact LaurentPolynomial.isUnit_T k
    · exact (LaurentPolynomial.isUnit_T k).neg

section matrices
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] [IsDomain R] {V : Type*} [Fintype V] [DecidableEq V]

/-- If `P k = 0`, the cofactors of a row are proportional to `k`. -/
lemma adj_rel (P : Matrix V V R) (k : V → R) (hk : P *ᵥ k = 0) (h0 : k ≠ 0) (i a b : V) :
    k b * P.adjugate a i = k a * P.adjugate b i := by
  have h : (P.updateRow i (k b • Pi.single a 1 + (-k a) • Pi.single b 1)).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨k, h0, funext fun x => ?_⟩
    by_cases hx : x = i
    · subst hx
      change (P.updateRow x _ x) ⬝ᵥ k = 0
      rw [Matrix.updateRow_self]
      simp [add_dotProduct]; ring
    · change (P.updateRow i _ x) ⬝ᵥ k = 0
      rw [Matrix.updateRow_ne hx]
      exact congrFun hk x
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
    ← Matrix.adjugate_apply, ← Matrix.adjugate_apply] at h
  linear_combination h

/-- Leaving out the row and the column of `v`. -/
lemma adj_minor (P : Matrix V V R) (v : V) :
    P.adjugate v v = (Matrix.of fun i j : {x // x ≠ v} => P i.1 j.1).det := by
  rw [Matrix.adjugate_apply, Matrix.twoBlockTriangular_det _ (· ≠ v)]
  · have h2 : (Matrix.toBlock (P.updateRow v (Pi.single v 1)) (fun x => ¬ x ≠ v) fun x => ¬ x ≠ v).det = 1 := by
      have : Subsingleton {x // ¬ x ≠ v} := ⟨fun a b => Subtype.ext
        ((not_not.mp a.2).trans (not_not.mp b.2).symm)⟩
      rw [Matrix.det_eq_elem_of_subsingleton _ (⟨v, not_not.mpr rfl⟩ : {x // ¬ x ≠ v})]
      simp [Matrix.toBlock]
    rw [h2, mul_one]
    congr 1
    ext i j
    simp [Matrix.toBlock, Matrix.updateRow_ne i.2]
  · intro i hi j hj
    obtain rfl := not_not.mp hi
    rw [Matrix.updateRow_self, Pi.single_eq_of_ne hj]

lemma det_updateRow (P : Matrix V V R) (i : V) (w : V → R) :
    (P.updateRow i w).det = ∑ a, P.adjugate a i * w a := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose]
  rfl
end matrices

variable {V : Type} [Fintype V] (K : KnotDiagram V)
noncomputable section
open Classical

/-- The row of the crossing `v`: the relation `z-ty-(1-t)x` or `y-tz-(1-t)x`. -/
def row (v : V) : K.Arc → Λ :=
  if K.sign v then Pi.single (K.start v) 1 - (t • Pi.single (K.incoming v) 1 + (1 - t) • Pi.single (K.upper v) 1)
  else Pi.single (K.incoming v) 1 - (t • Pi.single (K.start v) 1 + (1 - t) • Pi.single (K.upper v) 1)

/-- The determinant that arises when one leaves out the row of `v` and the column of the arc `s v`. The
bijection `s` numbers the arcs by the crossings; every row, every column and every order of the other
columns occurs. -/
def minor (s : V ≃ K.Arc) (v : V) : Λ := (Matrix.of fun i j : {x // x ≠ v} => row K i.1 (s j.1)).det

/-- The matrix `B` with numbered columns. -/
def sq (s : V ≃ K.Arc) : Matrix V V Λ := fun x y => row K x (s y)

lemma minor_eq (s : V ≃ K.Arc) (v : V) : minor K s v = (sq K s).adjugate v v := (adj_minor (sq K s) v).symm

instance : Fintype K.Arc := Fintype.ofEquiv V K.arcs

/-- The sum of all columns is zero. -/
lemma row_sum (v : V) : ∑ a, row K v a = 0 := by
  have e : ∀ b : K.Arc, ∑ a, (Pi.single b 1 : K.Arc → Λ) a = 1 := fun b => by
    simp [Finset.sum_pi_single']
  unfold row
  split_ifs <;> simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, e] <;> ring

lemma sq_one (s : V ≃ K.Arc) : sq K s *ᵥ 1 = 0 := by
  funext x
  have := row_sum K x
  rw [← Equiv.sum_comp s] at this
  simpa [Matrix.mulVec, dotProduct, sq] using this

/-- Step 3. The relation between the rows. The units come from the heights. -/
theorem rows_relation : ∃ k : V → Λ, (∀ v, IsUnit (k v)) ∧ ∑ v, k v • row K v = 0 := by
  obtain ⟨h, hh⟩ := K.heights
  -- the element of a piece: the arc, weighted by the height of the region on its left side
  let φ : V × Bool → K.Arc → Λ := fun p => (T (-h (K.side p true)) : Λ) • Pi.single (K.arc p) 1
  let k : V → Λ := fun v => if K.sign v then T (-h (K.side (v, false) true)) else -T (-h (K.side (v, true) true))
  have shift : ∀ a b : ℤ, a = b + 1 → (T (-b) : Λ) = T (-a) * t := fun a b e => by
    rw [← LaurentPolynomial.T_add]; congr 1; omega
  have around : ∀ v, k v • row K v = (φ (v, true) + φ (v, false)) -
      (φ (K.next.symm (v, true)) + φ (K.next.symm (v, false))) := by
    intro v
    have a1 := hh (v, true)
    have a2 := hh (v, false)
    have a3 := hh (K.next.symm (v, true))
    have a4 := hh (K.next.symm (v, false))
    have e1 : K.arc (K.next.symm (v, true)) = K.upper v := K.arc_over v
    simp only [k, row, φ, e1]
    change _ = (_ • Pi.single (K.upper v) 1 + _ • Pi.single (K.start v) 1) -
      (_ • Pi.single (K.upper v) 1 + _ • Pi.single (K.incoming v) 1)
    generalize (Pi.single (K.upper v) 1 : K.Arc → Λ) = x
    generalize (Pi.single (K.start v) 1 : K.Arc → Λ) = z
    generalize (Pi.single (K.incoming v) 1 : K.Arc → Λ) = y
    cases hs : K.sign v
    · obtain ⟨c1, c2, c3, c4⟩ := K.corners' v hs
      rw [c1] at a1
      rw [← c2, ← c3] at a4
      rw [← c2, shift _ _ a1, shift _ _ a4]
      simp only [Bool.false_eq_true, ite_false]
      module
    · obtain ⟨c1, c2, c3, c4⟩ := K.corners v hs
      rw [c3, c4] at a3
      rw [← c2] at a2
      rw [c3, shift _ _ a2, shift _ _ a3]
      simp only [ite_true]
      module
  refine ⟨k, fun v => ?_, ?_⟩
  · simp only [k]
    split_ifs
    · exact LaurentPolynomial.isUnit_T _
    · exact (LaurentPolynomial.isUnit_T _).neg
  · -- each piece is met twice
    simp only [around, Finset.sum_sub_distrib]
    have s1 : ∀ f : V × Bool → K.Arc → Λ, ∑ v, (f (v, true) + f (v, false)) = ∑ p, f p := fun f => by
      rw [Fintype.sum_prod_type]; simp
    rw [s1, s1 fun p => φ (K.next.symm p), Equiv.sum_comp K.next.symm φ, sub_self]

/-- Part (b): all the determinants are equal up to units. -/
theorem minors_associated (s s' : V ≃ K.Arc) (v v' : V) : Associated (minor K s v) (minor K s' v') := by
  obtain ⟨k, hk, hr⟩ := rows_relation K
  let π : Equiv.Perm V := s'.trans s.symm
  have e1 : minor K s' v' = (Equiv.Perm.sign π : Λ) * (sq K s).adjugate (π v') v' := by
    rw [minor_eq, Matrix.adjugate_apply, Matrix.adjugate_apply, ← Matrix.det_permute']
    congr 1
    ext x y
    by_cases hx : x = v'
    · subst hx
      simp [Matrix.updateRow_self, Pi.single_apply]
    · simp [Matrix.updateRow_ne hx, sq, π]
  have e2 : (sq K s).adjugate (π v') v' = (sq K s).adjugate v v' := by
    have := adj_rel (sq K s) 1 (sq_one K s) (by
      obtain ⟨a⟩ := K.nonempty
      exact fun h => one_ne_zero (congrFun h a)) v' (π v') v
    simpa using this
  have e3 : k v' * (sq K s).adjugate v v = k v * (sq K s).adjugate v v' := by
    have := adj_rel (sq K s)ᵀ k (by
      funext y
      have := congrFun hr (s y)
      simpa [Matrix.mulVec, dotProduct, sq, mul_comm] using this) (fun h => by
        have := hk v
        rw [h] at this; exact not_isUnit_zero this) v v v'
    rwa [← Matrix.adjugate_transpose] at this
  rw [minor_eq, e1, e2]
  have a1 : Associated ((sq K s).adjugate v v) (k v' * (sq K s).adjugate v v) :=
    (associated_unit_mul_left _ _ (hk v')).symm
  have a2 : Associated (k v * (sq K s).adjugate v v') ((sq K s).adjugate v v') :=
    associated_unit_mul_left _ _ (hk v)
  have a3 : IsUnit ((Equiv.Perm.sign π : ℤ) : Λ) := (Equiv.Perm.sign π).isUnit.map (Int.castRingHom Λ)
  exact (a1.trans (e3 ▸ a2)).trans (associated_unit_mul_left _ _ a3).symm

/-- All cofactors lie in the ideal of one determinant. -/
lemma dvd_adj (s : V ≃ K.Arc) (v a b : V) : minor K s v ∣ (sq K s).adjugate a b := by
  have e2 : (sq K s).adjugate a b = (sq K s).adjugate b b := by
    have := adj_rel (sq K s) 1 (sq_one K s) (by
      obtain ⟨a⟩ := K.nonempty
      exact fun h => one_ne_zero (congrFun h a)) b a b
    simpa using this
  rw [e2, ← minor_eq]
  exact (minors_associated K s s v b).dvd

/-- The relations between the generators of `A(D)` are the combinations of the rows. -/
theorem relation_iff (m : K.Arc → Λ) :
    ∑ a, m a • gen K.code a = 0 ↔ ∃ c : V → Λ, m = ∑ v, c v • row K v := by
  let L := Finsupp.linearEquivFunOnFinite Λ Λ K.Arc
  have e0 : ∑ a, m a • gen K.code a = Submodule.Quotient.mk (L.symm m) := by
    change _ = Submodule.mkQ _ (L.symm m)
    have : L.symm m = ∑ a, m a • free a := by
      apply L.injective
      ext b
      simp [L, Finsupp.single_apply]
    rw [this, map_sum]
    exact Finset.sum_congr rfl fun a _ => ((Submodule.mkQ _).map_smul _ _).symm
  have e1 : rels K.code = Set.range fun v => L.symm (row K v) := by
    ext r
    have hw : ∀ v, words free (.cross (K.sign v) (wire (K.upper v)) (wire (K.incoming v)) (wire (K.start v))) =
        [L.symm (row K v)] := fun v => by
      have ls : ∀ a, L.symm (Pi.single a 1) = free a := fun a => by
        apply L.injective; ext b; simp [L, Finsupp.single_apply, eq_comm]
      unfold row
      simp only [words, wire]
      split_ifs <;> simp only [map_sub, map_add, map_smul, ls]
    constructor
    · rintro ⟨p, hp, hr⟩
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
      rw [hw, List.mem_singleton] at hr
      exact ⟨v, hr.symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨_, List.mem_map.mpr ⟨v, by simp, rfl⟩, by rw [hw]; exact List.mem_singleton_self _⟩
  rw [e0, Submodule.Quotient.mk_eq_zero, e1, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun c => ?_
  rw [LinearEquiv.eq_symm_apply, map_sum]
  simp only [map_smul, LinearEquiv.apply_symm_apply]
  exact eq_comm

/-- The ideal of step 2 is generated by one determinant. -/
theorem minors_span (s : V ≃ K.Arc) (v : V) : minors Λ (gen K.code) = Ideal.span {minor K s v} := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨N, ⟨i₀, h⟩, rfl⟩
    have h' : ∀ i, ∃ c : V → Λ, i ≠ i₀ → N i = ∑ v, c v • row K v := fun i => by
      by_cases hi : i = i₀
      · exact ⟨0, fun h => absurd hi h⟩
      · obtain ⟨c, hc⟩ := (relation_iff K _).mp (h i hi)
        exact ⟨c, fun _ => hc⟩
    choose c hc using h'
    let C : Matrix V V Λ := fun x v => c (s x) v
    have e : N.submatrix s s = (C * sq K s).updateRow (s.symm i₀) (fun y => N i₀ (s y)) := by
      ext x y
      by_cases hx : x = s.symm i₀
      · subst hx; simp [Matrix.updateRow_self]
      · rw [Matrix.updateRow_ne hx, Matrix.submatrix_apply,
          hc (s x) fun h => hx (by rw [← h, s.symm_apply_apply]), Matrix.mul_apply]
        simp [C, sq]
    change N.det ∈ _
    rw [← Matrix.det_submatrix_equiv_self s N, e, det_updateRow]
    refine Ideal.sum_mem _ fun a _ => Ideal.mul_mem_right _ _ ?_
    rw [Matrix.adjugate_mul_distrib, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun b _ => Ideal.mul_mem_right _ _
      (Ideal.mem_span_singleton.mpr (dvd_adj K s v a b))
  · rw [Ideal.span_singleton_le_iff_mem, minor_eq, Matrix.adjugate_apply]
    refine Ideal.subset_span ⟨((sq K s).updateRow v (Pi.single v 1)).submatrix s.symm s.symm,
      ⟨s v, fun i hi => ?_⟩, Matrix.det_submatrix_equiv_self _ _⟩
    refine (relation_iff K _).mpr ⟨Pi.single (s.symm i) 1, ?_⟩
    funext a
    have hi' : s.symm i ≠ v := fun h => hi (by rw [← h, s.apply_symm_apply])
    rw [Matrix.submatrix_apply, Matrix.updateRow_ne hi', Finset.sum_apply,
      Finset.sum_eq_single (s.symm i) (fun c _ hc => by simp [hc]) (by simp)]
    simp [sq]

lemma gen_span {A : Type} (D : Code A) : Submodule.span Λ (Set.range (gen D)) = ⊤ := by
  have : Set.range (gen D) = (Submodule.mkQ _) '' Set.range (free (A := A)) := by
    rw [← Set.range_comp]; rfl
  rw [this, Submodule.span_image]
  have h : Submodule.span Λ (Set.range (free (A := A))) = ⊤ := by
    have := (Finsupp.basisSingleOne (R := Λ) (ι := A)).span_eq
    rwa [Finsupp.coe_basisSingleOne] at this
  rw [h, Submodule.map_top, Submodule.range_mkQ]

instance : Nonempty K.Arc := K.nonempty.map K.start

/-- Part (b): equivalent knot diagrams have the same polynomial up to units. -/
theorem alexander_invariant {V' : Type} [Fintype V'] (K' : KnotDiagram V') (h : Chain K.code K'.code)
    (s : V ≃ K.Arc) (v : V) (s' : V' ≃ K'.Arc) (v' : V') : Associated (minor K s v) (minor K' s' v') := by
  obtain ⟨φ⟩ := AlexanderModule.invariant h
  have := minors_eq φ (gen K.code) (gen_span _) (gen K'.code) (gen_span _)
  rw [minors_span K s v, minors_span K' s' v'] at this
  exact Ideal.span_singleton_eq_span_singleton.mp this

/-- A diagram of the trivial knot has the polynomial `1`. -/
theorem trivial_knot (h : Chain K.code circle) (s : V ≃ K.Arc) (v : V) : Associated (minor K s v) 1 := by
  obtain ⟨φ⟩ := AlexanderModule.invariant h
  have := minors_eq φ (gen K.code) (gen_span _) (gen circle) (gen_span _)
  rw [minors_span K s v] at this
  rw [← Ideal.span_singleton_eq_span_singleton, this, Ideal.span_singleton_one, Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨1, ⟨(), fun i hi => absurd rfl hi⟩, Matrix.det_one⟩
end
end Arche.Lessons.Cells.Alexander
