import Arche.Lessons.RiemannSurfaces.HyperellipticGenus

/-! If the degree of `P` is even, the functions `1 / (x - a)` and `y / (x - a) ^ k` for a zero `a`
of `P` satisfy an equation of the same kind with a polynomial of odd degree. -/

namespace Arche.Lessons.RiemannSurfaces.HyperellipticOdd
noncomputable section
open Set Filter Polynomial Topology
open Shared Functions Arche.Lessons.RiemannSurfaces.Degree AlgebraicPoly AlgebraicModel AlgebraicKummer
  HyperellipticGenus
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false

/-- The new polynomial `R` with `Q(a + 1 / w) = w ^ (-(2k - 1)) R(w)`, where `P = (x - a) Q`. -/
lemma new_poly {P : ℂ[X]} (h : Good P) {k : ℕ} (hk : P.natDegree = 2 * k) {a : ℂ}
    (ha : P.eval a = 0) : ∃ R : ℂ[X], Good R ∧ R.natDegree = 2 * k - 1 ∧
      ∀ z w : ℂ, w ≠ 0 → w * (z - a) = 1 → w ^ (2 * k) * P.eval z = R.eval w := by
  classical
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr ha
  have Q0 : Q ≠ 0 := by rintro rfl; exact h.ne (by rw [hQ, mul_zero])
  have k1 := h.1
  have dQ : Q.natDegree = 2 * k - 1 := by
    have := congrArg natDegree hQ
    rw [natDegree_mul (X_sub_C_ne_zero a) Q0, natDegree_X_sub_C] at this
    omega
  have Qa : Q.eval a ≠ 0 := fun e => by
    refine h.simple ha ?_
    rw [hQ]; simp [derivative_mul, e]
  let S := Q.comp (X + C a)
  have eS (t) : S.eval t = Q.eval (t + a) := by simp [S]
  have dS : S.natDegree = 2 * k - 1 := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one, dQ]
  have S0 : S ≠ 0 := fun e => Qa (by have := eS 0; rw [e, zero_add, eval_zero] at this; exact this.symm)
  have key : ∀ z w : ℂ, w ≠ 0 → w * (z - a) = 1 → w ^ (2 * k) * P.eval z = S.reverse.eval w := by
    intro z w w0 e
    have z1 : z - a = w⁻¹ := eq_inv_of_mul_eq_one_right e
    have := Sphere.evalInv S w0
    rw [eS, ← z1, sub_add_cancel, dS] at this
    rw [hQ, eval_mul, eval_sub, eval_X, eval_C, this, zpow_neg, zpow_natCast]
    have : w ^ (2 * k) = w ^ (2 * k - 1) * w := by rw [← pow_succ]; congr 1; omega
    rw [this, z1]
    field_simp
  have dR : S.reverse.natDegree ≤ 2 * k - 1 := dS ▸ reverse_natDegree_le S
  have R0 : S.reverse ≠ 0 := by rwa [Ne, reverse_eq_zero]
  have card : 2 * k - 1 ≤ S.reverse.roots.toFinset.card := by
    have : ((P.roots.toFinset.erase a).image fun r => (r - a)⁻¹).card = 2 * k - 1 := by
      rw [Finset.card_image_of_injective, Finset.card_erase_of_mem, h.2, hk]
      · simpa [h.ne] using ha
      · intro r s e
        simpa using e
    rw [← this]
    refine Finset.card_le_card fun w hw => ?_
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨ne, hr⟩ := Finset.mem_erase.mp hr
    have hr : P.eval r = 0 := by simpa [h.ne] using hr
    have r0 : r - a ≠ 0 := sub_ne_zero.mpr ne
    have := key r (r - a)⁻¹ (inv_ne_zero r0) (inv_mul_cancel₀ r0)
    rw [hr, mul_zero] at this
    simpa [R0] using this.symm
  have c1 := Multiset.toFinset_card_le S.reverse.roots
  have c2 := S.reverse.card_roots'
  exact ⟨S.reverse, ⟨by omega, by omega⟩, by omega, key⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {x y : X → OnePoint ℂ}

theorem to_odd {P : ℂ[X]} (h : Good P) {k : ℕ} (hk : P.natDegree = 2 * k)
    (M : Model (kum 2 P) x y) : ∃ (R : ℂ[X]) (u v : X → OnePoint ℂ), Good R ∧
      R.natDegree = 2 * k - 1 ∧ Model (kum 2 R) u v := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P (by
    rw [degree_eq_natDegree h.ne]; exact_mod_cast (by have := h.1; omega))
  obtain ⟨R, gR, dR, key⟩ := new_poly h hk ha
  obtain ⟨nc, -⟩ := stepOne h M
  obtain ⟨A, B, fA, fB, fin, bij⟩ := M.bij
  have mx := mero_toC M.hx
  have my := mero_toC M.hy
  let u' : X → ℂ := fun p => (toC (x p) - a)⁻¹
  let v' : X → ℂ := fun p => toC (y p) * (toC (x p) - a)⁻¹ ^ k
  have mu : Mero u' := fun p =>
    (show MeroAt (fun p => toC (x p) - a) p from (mx p).fun_sub (MeromorphicAt.const a _)).inv
  have mv : Mero v' := fun p => MeromorphicAt.fun_mul (my p) (MeromorphicAt.fun_pow (mu p) k)
  obtain ⟨u, hu, nu, fu, -⟩ := fill' mu
  obtain ⟨v, hv, nv, fv, -⟩ := fill' mv
  let A' : Set X := A ∪ {p | ¬ u p = u' p} ∪ {p | ¬ v p = v' p} ∪ x ⁻¹' {(a : OnePoint ℂ)}
  have fA' : A'.Finite := ((fA.union fu).union fv).union (fibre M.hx nc a)
  -- outside `A'` everything is as expected
  have good (p) (hp : p ∉ A') : p ∉ A ∧ u p = u' p ∧ v p = v' p ∧ toC (x p) - a ≠ 0 := by
    simp only [A', mem_union, not_or, mem_ofPred_eq, not_not] at hp
    refine ⟨hp.1.1.1, hp.1.1.2, hp.1.2, fun e => hp.2 ?_⟩
    rw [mem_preimage, mem_singleton_iff, ← coe_toC (fin p hp.1.1.1).1, sub_eq_zero.mp e]
  refine ⟨R, u, v, gR, dR, mk_model hu nu hv nv fA' (fun p hp => ?_) (fun p hp => ?_) ?_ ?_⟩
  · obtain ⟨-, e1, e2, -⟩ := good p hp
    rw [e1, e2]; simp
  · obtain ⟨h1, e1, e2, e3⟩ := good p hp
    rw [e1, e2, toC_coe, toC_coe, kum_eval, ← key (toC (x p)) _ (inv_ne_zero e3) (inv_mul_cancel₀ e3),
      ← equation M (fin p h1).1 (fin p h1).2]
    simp only [v']; ring
  · intro p hp q hq e
    obtain ⟨h1, e1, e2, e3⟩ := good p hp
    obtain ⟨g1, f1, f2, f3⟩ := good q hq
    simp only [e1, e2, f1, f2, toC_coe, Prod.mk.injEq] at e
    have ex : toC (x p) = toC (x q) := by simpa [u'] using e.1
    have ey : toC (y p) = toC (y q) := by
      have := e.2
      simp only [v'] at this
      rw [ex] at this
      exact mul_right_cancel₀ (pow_ne_zero k (inv_ne_zero f3)) this
    exact bij.injOn h1 g1 (Prod.ext ex ey)
  · -- the exceptions on the new curve
    let T : ℂ × ℂ → ℂ × ℂ := fun c => ((c.1 - a)⁻¹, c.2 * (c.1 - a)⁻¹ ^ k)
    have dg : (kum 2 R).natDegree ≠ 0 := by rw [kum_degree]; norm_num
    refine (((zeros_finite gR.irreducible dg 0).image fun t => ((0 : ℂ), t)).union
      ((fB.image T).union (fA'.image fun p => T (toC (x p), toC (y p))))).subset ?_
    rintro ⟨s, t⟩ ⟨hc, hn⟩
    have hc : (kum 2 R).evalEval s t = 0 := hc
    by_cases s0 : s = 0
    · subst s0; exact .inl ⟨t, hc, rfl⟩
    refine .inr ?_
    have ez : s * ((a + s⁻¹) - a) = 1 := by rw [add_sub_cancel_left, mul_inv_cancel₀ s0]
    let c : ℂ × ℂ := (a + s⁻¹, t * s⁻¹ ^ k)
    have Tc : T c = (s, t) := by
      simp only [T, c, add_sub_cancel_left, inv_inv]
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ s0, one_pow, mul_one]
    have cc : (kum 2 P).evalEval c.1 c.2 = 0 := by
      have := key (a + s⁻¹) s s0 ez
      rw [kum_eval, sub_eq_zero] at hc ⊢
      rw [← hc] at this
      simp only [c]
      rw [mul_pow, ← this, ← pow_mul, mul_comm k 2, mul_comm (s ^ (2 * k)), mul_assoc, ← mul_pow,
        mul_inv_cancel₀ s0, one_pow, mul_one]
    by_cases cB : c ∈ B
    · exact .inl ⟨c, cB, Tc⟩
    have mem : c ∈ {c : ℂ × ℂ | (kum 2 P).evalEval c.1 c.2 = 0} \ B := ⟨cc, cB⟩
    obtain ⟨p, hp, e⟩ := bij.surjOn mem
    refine .inr ⟨p, ?_, by simpa only [← e] using Tc⟩
    by_contra hp'
    obtain ⟨-, e1, e2, -⟩ := good p hp'
    refine hn ⟨p, hp', ?_⟩
    simp only [e1, e2, toC_coe]
    rw [← Tc, ← e]

end
end Arche.Lessons.RiemannSurfaces.HyperellipticOdd
