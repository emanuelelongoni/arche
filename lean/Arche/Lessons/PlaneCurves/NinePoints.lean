import Arche.Lessons.PlaneCurves.Rules
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
geo.plane-curves.nine-points.proof: a cubic through eight of the nine common points of two cubics
passes through the ninth, for nine different points (a) and for points on a smooth cubic, counted
with multiplicity (b).
-/

namespace Arche.Lessons.PlaneCurves.NinePoints
open MvPolynomial Basic Forms Bezout Lines Gradient Matrix Noether Rules
open ThirdPoint (IsList)
open scoped Classical
noncomputable section
variable {k : Type*} [Field k]

/-! ### Part (b) -/

/-- Part (b). `E` is the list of the first eight points; `P` and `Q` are the last points of the
lists of `C`, `F` and of `C`, `G`. -/
theorem ninth_point [IsAlgClosed k] {C F G : Hom k} (hC : C.IsHomogeneous 3) (hs : Smooth C)
    (hF : F.IsHomogeneous 3) (hG : G.IsHomogeneous 3) (nF : ¬ C ∣ F) (nG : ¬ C ∣ G)
    {E : Multiset (Plane k)} {P Q : Plane k} (_h8 : E.card = 8)
    (hP : IsList C F (P ::ₘ E)) (hQ : IsList C G (Q ::ₘ E)) : P = Q := by
  have inf : Infinite k := IsAlgClosed.instInfinite
  have irr := smooth_irreducible hC hs
  have n0 := smooth_ne_zero hC hs
  -- a line through `P`, and its points `P, R, S`
  obtain ⟨a, ha, haP⟩ : ∃ a : Fin 3 → k, a ≠ 0 ∧ Vanishes (lin a) P := by
    have hP := (hP.mem_iff hC hF (P := P)).1 (by simp)
    exact ⟨_, ThirdPoint.lineOf_ne_zero hs P P, (ThirdPoint.lineOf_vanishes hC hP.1 P).1⟩
  obtain ⟨D, hD, h3⟩ := exists_list hC (lin_homogeneous a) (by norm_num) le_rfl
    (line_relPrime hC hs ha)
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem ((hD.mem_iff hC (lin_homogeneous a)).2
    ⟨((hP.mem_iff hC hF (P := P)).1 (by simp)).1, haP⟩)
  obtain ⟨R, S, rfl⟩ := Multiset.card_eq_two.1 (by simpa using h3 : T.card = 2)
  -- Noether's theorem at the smooth points of `C`
  have hGl := hG.mul (lin_homogeneous a)
  have list : IsList C (G * lin a) (Q ::ₘ E + P ::ₘ {R, S}) := hQ.mul hC n0 hD
  have loc : ∀ X, Vanishes C X ∧ Vanishes F X → LocalCond C F (G * lin a) X := by
    intro X hX
    refine local_of_smooth hC hF hGl hX.1 ?_ ?_
    · by_contra h; push Not at h; exact X.rep_ne_zero (hs _ h)
    · rw [hP X, list X, Nat.cast_le, Multiset.count_add, Multiset.count_cons, Multiset.count_cons,
        Multiset.count_cons]
      omega
  have cop : IsRelPrime C F := irr.isRelPrime_iff_not_dvd.2 nF
  obtain ⟨A, B, -, hB, e⟩ := (mem_span_iff_forms hC hF hGl).1
    (mem_span_of_local hC hF hGl (by norm_num) cop fun X h1 h2 => loc X ⟨h1, h2⟩)
  have nB : B ≠ 0 := by
    rintro rfl
    rw [zero_mul, add_zero] at e
    rcases irr.prime.dvd_or_dvd (Dvd.intro_left _ e.symm) with h | h
    · exact nG h
    · exact irr.not_isUnit (line_relPrime hC hs ha dvd_rfl h)
  obtain ⟨b, rfl⟩ := exists_lin (hB.resolve_right nB).2
  have hb : b ≠ 0 := by rintro rfl; exact nB lin_zero
  -- the list of `C` and `B` is `Q, R, S`
  have hBl : IsList C (lin b) {R, S, Q} := by
    intro X
    have h1 : projInt C (G * lin a) X = projInt C (lin b) X + projInt C F X := by
      rw [e, add_comm, projInt_add, ThirdPoint.projInt_mul hC n0]
    rw [list X, hP X] at h1
    have h2 : projInt C (lin b) X ≠ ⊤ := by
      intro h; rw [h, top_add] at h1; exact ENat.natCast_ne_top _ h1
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 h2
    rw [← hc] at h1 ⊢
    norm_cast at h1 ⊢
    simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons,
      Multiset.count_singleton] at h1 ⊢
    omega
  have hAl : IsList C (lin a) {R, S, P} := by
    have : (P ::ₘ {R, S} : Multiset (Plane k)) = {R, S, P} := by
      rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
        Multiset.cons_swap P R, ← Multiset.singleton_add P, add_comm]
      rfl
    exact this ▸ hD
  -- the two lines agree
  exact ThirdPoint.third_unique hC hs ha hb hAl hBl

/-! ### Part (a) -/

lemma res_isHomogeneous {F : Hom k} {m : ℕ} (hF : F.IsHomogeneous m) : (res F).IsHomogeneous m := by
  have := hF.aeval (![X 0, X 1, 0] : Fin 3 → Aff k) (n := 1) (by
    intro i; fin_cases i
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _)
  rw [one_mul] at this
  exact this

lemma pderiv_res (j : Fin 2) (F : Hom k) : pderiv j (res F) = res (pderiv j.castSucc F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [algHom_C, algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have h : pderiv j (res (X i : Hom k)) = res (pderiv j.castSucc (X i)) := by
      fin_cases i <;> fin_cases j <;> simp [res, pderiv_X]
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, h]
    simp

/-- The linear form on the line `z = 0` with the zero `q`. -/
def ell (q : Fin 2 → k) : Aff k := C (q 1) * X 0 - C (q 0) * X 1

/-- A form in two variables that is zero at `q` is a multiple of the linear form with that zero. -/
lemma ell_dvd {q : Fin 2 → k} (hq : q ≠ 0) {p : Aff k} {m : ℕ} (hp : p.IsHomogeneous m)
    (h0 : eval q p = 0) : ell q ∣ p := by
  let I := Ideal.span {ell q}
  let φ := Ideal.Quotient.mkₐ k I
  have h : φ (C (q 1) * X 0) = φ (C (q 0) * X 1) :=
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)
  have key (i : Fin 2) (hi : q i ≠ 0) : φ p = 0 := by
    let c := φ (C (q i)⁻¹ * X i)
    have e : φ = aeval (c • fun j => algebraMap k (Aff k ⧸ I) (q j)) := by
      ext1 j
      rw [aeval_X, Pi.smul_apply, smul_eq_mul]
      have h1 : φ (C (q i) * X j) = φ (C (q j) * X i) := by
        fin_cases i <;> fin_cases j
        · rfl
        · exact h.symm
        · exact h
        · rfl
      have h2 : φ (X j) = φ (C (q i)⁻¹) * φ (C (q i) * X j) := by
        rw [← map_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hi, C_1, one_mul]
      have h3 : algebraMap k (Aff k ⧸ I) (q j) = φ (C (q j)) := rfl
      rw [h2, h1, h3, show c = φ (C (q i)⁻¹) * φ (X i) from map_mul _ _ _, map_mul]; ring
    rw [e, aeval_smul_of_homogeneous hp]
    have : aeval (fun j => algebraMap k (Aff k ⧸ I) (q j)) p = algebraMap k _ (eval q p) := by
      have h4 : (aeval fun j => algebraMap k (Aff k ⧸ I) (q j)) =
          (Algebra.ofId k (Aff k ⧸ I)).comp (aeval q) := by
        ext1 j; rw [AlgHom.comp_apply, aeval_X, aeval_X]; rfl
      rw [h4, AlgHom.comp_apply, aeval_eq_eval']; rfl
    rw [this, h0, map_zero, mul_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (key i hi))

/-- A divisor of `F(x,y,0) ≠ 0` is a constant or has a zero on the line. -/
lemma unit_or_zero [IsAlgClosed k] {F : Hom k} {m : ℕ} (hF : F.IsHomogeneous m) (hF0 : res F ≠ 0)
    {q : Aff k} (h1 : q ∣ res F) :
    IsUnit q ∨ ∃ v : Fin 3 → k, v ≠ 0 ∧ v 2 = 0 ∧ eval ![v 0, v 1] q = 0 := by
  obtain ⟨r, e⟩ := h1
  have e1 : Forms.ext (res F) = Forms.ext q * Forms.ext r := by rw [e, map_mul]
  have n1 : Forms.ext (res F) ≠ 0 := fun h => hF0 (by rw [← res_ext (res F), h, map_zero])
  obtain ⟨a, b, _, ha, _⟩ := factor_homogeneous (e1 ▸ ext_res_isHomogeneous hF) (e1 ▸ n1)
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · left
    have := (isUnit_of_form ha (left_ne_zero_of_mul (e1 ▸ n1))).map (res (k := k))
    rwa [res_ext] at this
  · right
    obtain ⟨v, hv, h1, h2⟩ := common_zero ha ha0 ![0, 0, 1]
    rw [eval_ext] at h2
    exact ⟨v, hv, by simpa [dotProduct, Fin.sum_univ_three] using h1, h2⟩

lemma vec_eq {v : Fin 3 → k} (hv : v 2 = 0) :
    v = ![(![v 0, v 1] : Fin 2 → k) 0, (![v 0, v 1] : Fin 2 → k) 1, 0] := by
  ext i; fin_cases i <;> simp [hv]

lemma eval_res' (F : Hom k) {v : Fin 3 → k} (hv : v 2 = 0) :
    eval ![v 0, v 1] (res F) = eval v F := by
  conv_rhs => rw [vec_eq hv]
  exact eval_res F _

lemma rep_two {P : Plane k} : P.rep 2 = 0 ↔ Vanishes (X 2) P := by rw [Vanishes, eval_X]

/-- On the line `z = 0` neither cubic is zero: otherwise the line would contain three of the common
points, counted with multiplicity. -/
lemma res_ne_zero [IsAlgClosed k] {F G : Hom k} (hG : G.IsHomogeneous 3)
    (cop : IsRelPrime F G) {Q : Plane k} (h1 : projInt F G Q = 1)
    (only : ∀ X, Vanishes F X → Vanishes G X → X.rep 2 = 0 → X = Q) : res F ≠ 0 := by
  intro h
  have hz : (X 2 : Hom k) ∣ F := z_dvd_iff.2 h
  have cz : IsRelPrime (X 2 : Hom k) G := fun q h1 h2 => cop (h1.trans hz) h2
  have s := sum_projInt (isHomogeneous_X k (2 : Fin 3)) hG le_rfl (by norm_num) cz
  rw [finsum_eq_single _ Q] at s
  · have := projInt_dvd (F := G) hz Q
    rw [projInt_comm, s, projInt_comm G F, h1] at this
    exact absurd this (by decide)
  · intro X hX
    refine (projInt_eq_zero (isHomogeneous_X k (2 : Fin 3)) hG).2 fun ⟨a, b⟩ => hX ?_
    exact only X (vanishes_of_dvd hz a) b (rep_two.2 a)

/-- Step 1 in coordinates in which the line through the ninth point `Q` is `z = 0`. -/
theorem core [IsAlgClosed k] {F G H : Hom k} (hF : F.IsHomogeneous 3) (hG : G.IsHomogeneous 3)
    (hH : H.IsHomogeneous 3) (cop : IsRelPrime F G)
    (one : ∀ X, Vanishes F X → Vanishes G X → projInt F G X = 1) {Q : Plane k}
    (qF : Vanishes F Q) (qG : Vanishes G Q) (q2 : Q.rep 2 = 0)
    (other : ∀ X, Vanishes F X → Vanishes G X → X ≠ Q → X.rep 2 ≠ 0 ∧ Vanishes H X) :
    ∃ a b : k, H = C a * F + C b * G := by
  have only : ∀ X, Vanishes F X → Vanishes G X → X.rep 2 = 0 → X = Q := fun X h1 h2 h => by
    by_contra hX; exact (other X h1 h2 hX).1 h
  have hz := isHomogeneous_X k (2 : Fin 3)
  -- `H z` is a combination with linear forms `A`, `B`
  obtain ⟨A, B, hA, hB, e⟩ := (mem_span_iff_forms hF hG (hH.mul hz)).1
    (mem_span_of_local hF hG (hH.mul hz) (by norm_num) cop fun X h1 h2 =>
      local_of_simple hF hG (hH.mul hz) (one X h1 h2) (vanishes_mul.2 (by
        by_cases hX : X = Q
        · right; subst hX; exact rep_two.1 q2
        · left; exact (other X h1 h2 hX).2)))
  -- restriction to the line
  have e0 := congrArg (res (k := k)) e
  rw [map_mul, res_z, mul_zero, map_add, map_mul, map_mul] at e0
  have nF0 := res_ne_zero hG cop (one Q qF qG) only
  have nG0 := res_ne_zero hF cop.symm (by rw [projInt_comm]; exact one Q qF qG)
    fun X h1 h2 => only X h2 h1
  set q : Fin 2 → k := ![Q.rep 0, Q.rep 1] with hq
  have q0 : q ≠ 0 := fun h => Q.rep_ne_zero (by
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp [hq] at h0 h1
    ext i; fin_cases i <;> simp [h0, h1, q2])
  obtain ⟨F1, eF⟩ := ell_dvd q0 (res_isHomogeneous hF) (by rw [hq, eval_res' F q2]; exact qF)
  obtain ⟨G1, eG⟩ := ell_dvd q0 (res_isHomogeneous hG) (by rw [hq, eval_res' G q2]; exact qG)
  have nl : ell q ≠ 0 := left_ne_zero_of_mul (eF ▸ nF0)
  -- the cofactors have no common factor, since the gradients at `Q` are independent
  have cop1 : IsRelPrime F1 G1 := by
    intro c h1 h2
    have dF : c ∣ res F := eF ▸ h1.mul_left _
    have dG : c ∣ res G := eG ▸ h2.mul_left _
    refine (unit_or_zero hF nF0 dF).resolve_right ?_
    rintro ⟨v, hv, hv2, hc⟩
    have zero {p : Aff k} (h : c ∣ p) : eval ![v 0, v 1] p = 0 := by
      obtain ⟨r, rfl⟩ := h; rw [map_mul, hc, zero_mul]
    have hX : Projectivization.mk k v hv = Q := by
      refine only _ ((vanishes_mk hF v hv).2 ?_) ((vanishes_mk hG v hv).2 ?_)
        (rep_two.2 ((vanishes_mk hz v hv).2 (by rw [eval_X, hv2])))
      · rw [← eval_res' F hv2]; exact zero dF
      · rw [← eval_res' G hv2]; exact zero dG
    obtain ⟨t, ht⟩ := Projectivization.exists_smul_eq_mk_rep k v hv
    rw [hX, Units.smul_def] at ht
    have lv : eval ![v 0, v 1] (ell q) = 0 := by
      simp only [ell, hq, ← ht]
      simp; ring
    have double {F : Hom k} {F1 : Aff k} (hF : F.IsHomogeneous 3) (eF : res F = ell q * F1)
        (h1 : c ∣ F1) : ∃ x : k, grad F Q.rep = ![0, 0, x] := by
      have d (j : Fin 2) : eval v (pderiv j.castSucc F) = 0 := by
        rw [← eval_res' _ hv2, ← pderiv_res, eF, Derivation.leibniz]
        simp only [map_add, smul_eq_mul, map_mul, lv, zero h1]; ring
      refine ⟨grad F Q.rep 2, ?_⟩
      have g := grad_smul hF (t : k) v
      rw [ht] at g
      have d0 := d 0
      have d1 := d 1
      ext i; fin_cases i
      · have := congrFun g 0
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact this.trans (by rw [show grad F v 0 = 0 from d0, mul_zero]; rfl)
      · have := congrFun g 1
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact this.trans (by rw [show grad F v 1 = 0 from d1, mul_zero]; rfl)
      · rfl
    obtain ⟨x, hx⟩ := double hF eF h1
    obtain ⟨y, hy⟩ := double hG eG h2
    have ind := ((ThirdPoint.projInt_eq_one hF hG).1 (one Q qF qG)).2
    rw [hx, hy] at ind
    have := ind y (-x) (by ext i; fin_cases i <;> simp; ring)
    have hx0 : x = 0 := by simpa using this.2
    exact one_ne_zero (ind 1 0 (by ext i; fin_cases i <;> simp [hx0])).1
  -- `F'` divides `B` on the line, and the degrees give `B = 0`
  have e1 : res A * F1 + res B * G1 = 0 := by
    apply mul_left_cancel₀ nl
    rw [eF, eG] at e0; linear_combination -e0
  have degl : (ell q).totalDegree ≤ 1 := by
    have : (ell q).IsHomogeneous 1 := (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
    exact this.totalDegree_le
  have form {A : Hom k} (hA : FormSub A (3 + 1) 3) : A.IsHomogeneous 1 := by
    rcases hA with ⟨_, h⟩ | rfl
    · exact h
    · exact isHomogeneous_zero _ _ _
  have B0 : res B = 0 := by
    by_contra hB0
    have d : F1 ∣ res B := cop1.dvd_of_dvd_mul_right ⟨-res A, by linear_combination e1⟩
    have d1 := totalDegree_le_of_dvd_of_isDomain d hB0
    have d2 := (res_isHomogeneous (form hB)).totalDegree_le
    have d3 := (res_isHomogeneous hF).totalDegree nF0
    have d4 := totalDegree_mul (ell q) F1
    rw [← eF, d3] at d4
    omega
  have A0 : res A = 0 := by
    rw [B0, zero_mul, add_zero] at e1
    exact (mul_eq_zero.1 e1).resolve_right fun h => nF0 (by rw [eF, h, mul_zero])
  -- so `A = a z` and `B = b z`
  have const {A : Hom k} (hA : A.IsHomogeneous 1) (h : res A = 0) : ∃ a, A = X 2 * C a := by
    obtain ⟨A', rfl⟩ := z_dvd_iff.2 h
    by_cases h0 : (X 2 : Hom k) * A' = 0
    · exact ⟨0, by rw [h0, map_zero, mul_zero]⟩
    · obtain ⟨p, r, hpr, h1, h2⟩ := factor_homogeneous hA h0
      have := h1.inj_right hz (left_ne_zero_of_mul h0)
      obtain rfl : r = 0 := by omega
      exact ⟨_, by rw [← eq_C_of_homogeneous h2]⟩
  obtain ⟨a, rfl⟩ := const (form hA) A0
  obtain ⟨b, rfl⟩ := const (form hB) B0
  refine ⟨a, b, mul_left_cancel₀ (X_ne_zero (R := k) (2 : Fin 3)) ?_⟩
  linear_combination e

/-- Finitely many common zeros: there is no common factor. -/
lemma relPrime_of_finite [IsAlgClosed k] {F G : Hom k} (hF : F.IsHomogeneous 3)
    (hG : G.IsHomogeneous 3) (fin : (PZeros F G).Finite) : IsRelPrime F G := by
  have nF : F ≠ 0 := by
    rintro rfl
    exact infinite_zeros hG (by norm_num) (fin.subset fun P hP => ⟨map_zero _, hP⟩)
  rintro q h1 h2
  obtain ⟨r, e⟩ := h1
  obtain ⟨a, b, _, ha, _⟩ := factor_homogeneous (e ▸ hF) (e ▸ nF)
  rcases Nat.eq_zero_or_pos a with rfl | h0
  · exact isUnit_of_form ha (left_ne_zero_of_mul (e ▸ nF))
  · exact absurd (fin.subset fun P hP => ⟨vanishes_of_dvd ⟨r, e⟩ hP, vanishes_of_dvd h2 hP⟩)
      (infinite_zeros ha h0)

/-- If there are nine common zeros, then all intersection numbers are `1`. -/
lemma all_one [IsAlgClosed k] {F G : Hom k} (hF : F.IsHomogeneous 3) (hG : G.IsHomogeneous 3)
    (cop : IsRelPrime F G) {P : Fin 9 → Plane k} (inj : Function.Injective P)
    (common : ∀ X, Vanishes F X ∧ Vanishes G X ↔ ∃ i, P i = X) (i : Fin 9) :
    projInt F G (P i) = 1 := by
  have s := sum_projInt hF hG (by norm_num) (by norm_num) cop
  have e : ∑ᶠ X, projInt F G X = ∑ i, projInt F G (P i) := by
    rw [← finsum_eq_sum_of_fintype, ← finsum_mem_range inj]
    refine finsum_congr fun X => ?_
    by_cases hX : X ∈ Set.range P
    · rw [finsum_eq_if, ite_eq_left hX]
    · rw [finsum_eq_if, ite_eq_right hX]
      exact (projInt_eq_zero hF hG).2 fun h => hX ((common X).1 h)
  rw [e] at s
  have ge (i : Fin 9) : 1 ≤ projInt F G (P i) :=
    one_le_projInt hF hG ((common _).2 ⟨i, rfl⟩).1 ((common _).2 ⟨i, rfl⟩).2
  have nt (i : Fin 9) : projInt F G (P i) ≠ ⊤ := fun h => by
    have := Finset.single_le_sum (f := fun i => projInt F G (P i)) (fun _ _ => zero_le)
      (Finset.mem_univ i)
    rw [s, h, top_le_iff] at this
    exact ENat.natCast_ne_top _ this
  choose c hc using fun i => ENat.ne_top_iff_exists.1 (nt i)
  simp only [← hc] at s ge ⊢
  norm_cast at s ge ⊢
  have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun _ : Fin 9 => 1) (g := c)
    fun i _ => by exact_mod_cast ge i).1 (by rw [s]; simp)
  exact (this i (Finset.mem_univ i)).symm

/-- A line through one point that avoids finitely many others. -/
lemma exists_line_through [Infinite k] {ι : Type*} [Finite ι] (Q : Plane k) (P : ι → Plane k)
    (h : ∀ i, P i ≠ Q) : ∃ a : Fin 3 → k, a ⬝ᵥ Q.rep = 0 ∧ ∀ i, a ⬝ᵥ (P i).rep ≠ 0 := by
  let dot (w : Fin 3 → k) : Module.Dual k (Fin 3 → k) :=
    { toFun := fun a => a ⬝ᵥ w
      map_add' := fun a b => add_dotProduct a b w
      map_smul' := fun c a => smul_dotProduct c a w }
  let f (i : ι) := dot (P i).rep
  have hf (i : ι) (a : Fin 3 → k) : f i a = a ⬝ᵥ (P i).rep := rfl
  obtain ⟨a, ha, h'⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (LinearMap.ker (dot Q.rep)) f
    (by
      intro i
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (cross_rep_ne_zero (h i))
      refine ⟨Q.rep ⨯₃ Pi.single j 1, ?_, ?_⟩
      · change (Q.rep ⨯₃ Pi.single j 1) ⬝ᵥ Q.rep = 0
        rw [dotProduct_comm, dot_self_cross]
      · rw [hf, dotProduct_comm, triple_product_permutation, triple_product_permutation,
          dotProduct_comm, dotProduct_single_one]
        exact hj)
  exact ⟨a, ha, h'⟩

/-- Part (a). The common zeros of `F` and `G` are nine different points `P i`; the ninth point is
`P j`. -/
theorem eight_points [IsAlgClosed k] {F G H : Hom k} (hF : F.IsHomogeneous 3)
    (hG : G.IsHomogeneous 3) (hH : H.IsHomogeneous 3) {P : Fin 9 → Plane k}
    (inj : Function.Injective P) (common : ∀ X, Vanishes F X ∧ Vanishes G X ↔ ∃ i, P i = X)
    (j : Fin 9) (h8 : ∀ i ≠ j, Vanishes H (P i)) :
    (∃ a b : k, H = C a * F + C b * G) ∧ Vanishes H (P j) := by
  have inf : Infinite k := IsAlgClosed.instInfinite
  have fin : (PZeros F G).Finite := (Set.finite_range P).subset fun X hX => (common X).1 hX
  have cop := relPrime_of_finite hF hG fin
  have one := all_one hF hG cop inj common
  have main : ∃ a b : k, H = C a * F + C b * G := by
    obtain ⟨a, ha, hP⟩ := exists_line_through (P j) (fun i : {i // i ≠ j} => P i)
      fun i h => i.2 (inj h)
    have a0 : a ≠ 0 := by
      rintro rfl
      obtain ⟨i, hi⟩ := exists_ne j
      exact hP ⟨i, hi⟩ (zero_dotProduct _)
    obtain ⟨M, hM, eM⟩ := exists_line_coordinates a0
    have hM' : IsUnit M⁻¹.det := isUnit_nonsing_inv_det M hM
    have act1 (X : Plane k) : act hM (act hM' X) = X := act_act hM hM' (mul_nonsing_inv _ hM) X
    have act2 (X : Plane k) : act hM' (act hM X) = X := act_act hM' hM (nonsing_inv_mul _ hM) X
    have two (X : Plane k) : X.rep 2 = 0 ↔ a ⬝ᵥ (act hM X).rep = 0 := by
      rw [rep_two, ← eM, vanishes_subst hM (lin_homogeneous a), Vanishes, eval_lin]
    obtain ⟨x, y, e⟩ := core (F := subst M F) (G := subst M G) (H := subst M H) (Q := act hM' (P j))
      (subst_isHomogeneous M hF) (subst_isHomogeneous M hG) (subst_isHomogeneous M hH)
      (relPrime_subst hM cop)
      (fun X h1 h2 => by
        rw [vanishes_subst hM hF] at h1
        rw [vanishes_subst hM hG] at h2
        obtain ⟨i, hi⟩ := (common _).1 ⟨h1, h2⟩
        rw [projInt_subst hM hF hG, ← hi, one])
      (by rw [vanishes_subst hM hF, act1]; exact ((common _).2 ⟨j, rfl⟩).1)
      (by rw [vanishes_subst hM hG, act1]; exact ((common _).2 ⟨j, rfl⟩).2)
      (by rw [two, act1, ha])
      (fun X h1 h2 hX => by
        rw [vanishes_subst hM hF] at h1
        rw [vanishes_subst hM hG] at h2
        obtain ⟨i, hi⟩ := (common _).1 ⟨h1, h2⟩
        have hij : i ≠ j := by rintro rfl; exact hX (by rw [hi, act2])
        rw [Ne, two, vanishes_subst hM hH, ← hi]
        exact ⟨hP ⟨i, hij⟩, h8 i hij⟩)
    refine ⟨x, y, ?_⟩
    have := congrArg (subst M⁻¹) e
    simpa only [map_add, map_mul, subst_inv hM, algHom_C, algebraMap_eq] using this
  refine ⟨main, ?_⟩
  obtain ⟨a, b, rfl⟩ := main
  have h := (common (P j)).2 ⟨j, rfl⟩
  rw [Vanishes, map_add, map_mul, map_mul, show eval (P j).rep F = 0 from h.1,
    show eval (P j).rep G = 0 from h.2]; ring

/-- geo.plane-curves.nine-points.proof, both parts. -/
theorem ninePoints [IsAlgClosed k] :
    -- (a)
    (∀ F G H : Hom k, F.IsHomogeneous 3 → G.IsHomogeneous 3 → H.IsHomogeneous 3 →
      ∀ P : Fin 9 → Plane k, Function.Injective P →
      (∀ X, Vanishes F X ∧ Vanishes G X ↔ ∃ i, P i = X) → (∀ i ≠ 8, Vanishes H (P i)) →
      (∃ a b : k, H = C a * F + C b * G) ∧ Vanishes H (P 8)) ∧
    -- (b)
    (∀ C F G : Hom k, C.IsHomogeneous 3 → F.IsHomogeneous 3 → G.IsHomogeneous 3 →
      (∀ v : Fin 3 → k, (∀ i, eval v (pderiv i C) = 0) → v = 0) → ¬ C ∣ F → ¬ C ∣ G →
      ∀ (E : Multiset (Plane k)) (P Q : Plane k), E.card = 8 →
      (∀ X, projInt C F X = (P ::ₘ E).count X) → (∀ X, projInt C G X = (Q ::ₘ E).count X) →
      Q = P) :=
  ⟨fun _ _ _ hF hG hH _ inj common h => eight_points hF hG hH inj common 8 h,
    fun _ _ _ hC hF hG hs nF nG _ _ _ h8 hP hQ => (ninth_point hC hs hF hG nF nG h8 hP hQ).symm⟩

end
end Arche.Lessons.PlaneCurves.NinePoints
