import Arche.Lessons.PlaneCurves.Forms
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
geo.plane-curves.bezout.proof. Steps 2 (`Forms.finrank_Rd`) and 3 (`Forms.cancel_z`) are in
`Forms`, the independence of the coordinates (`Basic.projInt_eq`) in `Basic`. Here: step 4, the
comparison of the forms of high degree with `k[x,y]/(f,g)`, and step 1, the choice of coordinates.
-/

namespace Arche.Lessons.PlaneCurves.Bezout
open MvPolynomial Basic Decompose Forms TauCeti Matrix
noncomputable section
variable {k : Type*} [Field k]

/-! ### Step 4: the comparison -/

/-- If `H(x,y,1)` is a combination of `F(x,y,1)` and `G(x,y,1)`, then `z^r H` is one of `F`, `G`. -/
lemma homogenize_comb {F G H : Hom k} {m n d : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (hH : H.IsHomogeneous d)
    (h : dehom H ∈ Ideal.span {dehom F, dehom G}) : ∃ r, X 2 ^ r * H ∈ Ideal.span {F, G} := by
  obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.mp h
  let t := a.totalDegree + b.totalDegree + d
  obtain ⟨A, hA, eA⟩ := exists_isHomogeneous_dehomogenize_eq 2 (p := a) (N := t + n) (by omega)
  obtain ⟨B, hB, eB⟩ := exists_isHomogeneous_dehomogenize_eq 2 (p := b) (N := t + m) (by omega)
  refine ⟨t + m + n - d, Ideal.mem_span_pair.mpr ⟨A, B, ?_⟩⟩
  apply dehomogenize_injOn 2 (t + m + n)
  · have h1 := hA.mul hF
    have h2 := hB.mul hG
    rw [show t + n + m = t + m + n by ring] at h1
    exact h1.add h2
  · have := (isHomogeneous_X_pow (R := k) (2 : Fin 3) (t + m + n - d)).mul hH
    rwa [Nat.sub_add_cancel (by omega)] at this
  · simp only [map_add, map_mul, map_pow, eA, eB, dehomogenize_X, Fin.insertNth_apply_same,
      one_pow, one_mul]
    exact e

/-- With steps 3: without common zeros at infinity `H(x,y,1) ∈ (f, g)` gives `H ∈ (F, G)`. -/
theorem mem_span_of_dehom [IsAlgClosed k] {F G H : Hom k} {m n d : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (hH : H.IsHomogeneous d) (hinf : NoZeroAtInfinity F G)
    (h : dehom H ∈ Ideal.span {dehom F, dehom G}) : H ∈ Ideal.span {F, G} := by
  obtain ⟨r, hr⟩ := homogenize_comb hF hG hH h
  exact cancel_z_pow (relPrime_res hF hG hinf) r hr

/-- `H ↦ H(x,y,1)` from the forms of degree `d` to `k[x,y]/(f,g)`. -/
def toGlob (F G : Hom k) (d : ℕ) : S k d →ₗ[k] Glob (dehom F) (dehom G) :=
  ((Ideal.Quotient.mkₐ k (Ideal.span {dehom F, dehom G})).comp dehom).toLinearMap.comp
    (S k d).subtype

/-- The map `R_d → k[x,y]/(f,g)` is well defined and injective. -/
theorem ker_toGlob [IsAlgClosed k] {F G : Hom k} {m n e : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (hinf : NoZeroAtInfinity F G) :
    LinearMap.ker (toGlob F G (m + n + e)) =
      (LinearMap.range (comb F G (n + e) (m + e))).submoduleOf (S k (m + n + e)) := by
  ext ⟨H, hH⟩
  rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap]
  change Ideal.Quotient.mk _ (dehom H) = 0 ↔ H ∈ LinearMap.range (comb F G (n + e) (m + e))
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h
    obtain ⟨A, B, hA, hB, e'⟩ := (mem_span_iff_forms hF hG hH).mp
      (mem_span_of_dehom hF hG hH hinf h)
    have hA' : A.IsHomogeneous (n + e) := by
      rcases hA with ⟨_, h⟩ | rfl
      · rwa [show m + n + e - m = n + e by omega] at h
      · exact isHomogeneous_zero _ _ _
    have hB' : B.IsHomogeneous (m + e) := by
      rcases hB with ⟨_, h⟩ | rfl
      · rwa [show m + n + e - n = m + e by omega] at h
      · exact isHomogeneous_zero _ _ _
    exact ⟨(⟨A, hA'⟩, ⟨B, hB'⟩), e'.symm⟩
  · rintro ⟨x, rfl⟩
    rw [comb_apply, map_add, map_mul, map_mul]
    exact Ideal.mem_span_pair.mpr ⟨_, _, rfl⟩

/-- For large `d` the map is surjective. -/
theorem toGlob_surjective {F G : Hom k} [Module.Finite k (Glob (dehom F) (dehom G))] :
    ∃ N, ∀ d ≥ N, Function.Surjective (toGlob F G d) := by
  classical
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := k) (M := Glob (dehom F) (dehom G))
  choose p hp using fun x : Glob (dehom F) (dehom G) => Ideal.Quotient.mk_surjective x
  refine ⟨T.sup fun x => (p x).totalDegree, fun d hd => ?_⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hT, Submodule.span_le]
  intro x hx
  obtain ⟨H, hH, e⟩ := exists_isHomogeneous_dehomogenize_eq 2 (p := p x) (N := d)
    ((Finset.le_sup (f := fun x => (p x).totalDegree) hx).trans hd)
  refine ⟨⟨H, hH⟩, ?_⟩
  change Ideal.Quotient.mk _ (dehom H) = x
  rw [e, hp]

/-- Step 4: without common zeros at infinity `k[x,y]/(f,g)` has the dimension `m n`. -/
theorem finrank_glob [IsAlgClosed k] {F G : Hom k} {m n : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (nF : F ≠ 0) (nG : G ≠ 0) (cop : IsRelPrime F G)
    (hinf : NoZeroAtInfinity F G) : Module.finrank k (Glob (dehom F) (dehom G)) = m * n := by
  have := finite_glob (dehomogenize_ne_zero_of_isHomogeneous 2 hF nF)
    (relPrime_dehom 2 hF hG nF cop)
  obtain ⟨N, hN⟩ := toGlob_surjective (F := F) (G := G)
  rw [← finrank_Rd (e := N) hF hG nG cop]
  exact ((Submodule.quotEquivOfEq _ _ (ker_toGlob (e := N) hF hG hinf)).symm.trans
    ((toGlob F G (m + n + N)).quotKerEquivOfSurjective (hN _ (by omega)))).finrank_eq.symm

/-! ### Step 1: the coordinates -/

/-- The point with the coordinates `(a₀ : a₁ : 1)` after the change of coordinates `M`. -/
def place {M : Matrix (Fin 3) (Fin 3) k} (hM : IsUnit M.det) (a : Fin 2 → k) : Plane k :=
  Projectivization.mk k (M.mulVec (up a)) (mulVec_ne_zero hM (up_ne_zero a))

lemma isChart_place {M : Matrix (Fin 3) (Fin 3) k} (hM : IsUnit M.det) (a : Fin 2 → k) :
    IsChart M a (place hM a) := ⟨hM, _, rfl⟩

lemma place_injective {M : Matrix (Fin 3) (Fin 3) k} (hM : IsUnit M.det) :
    Function.Injective (place hM) := by
  intro a b h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp h
  have := congrArg M⁻¹.mulVec hc
  rw [mulVec_smul, mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec, one_mulVec] at this
  have h2 := congrFun this 2
  simp only [up, Pi.smul_apply, Fin.insertNth_apply_same, smul_eq_mul, mul_one] at h2
  ext j
  have := congrFun this ((2 : Fin 3).succAbove j)
  simp only [up, Pi.smul_apply, Fin.insertNth_apply_succAbove, smul_eq_mul, h2, one_mul] at this
  exact this.symm

/-- In suitable coordinates `F` and `G` have no common zero at infinity, and all common zeros are
of the form `(a₀ : a₁ : 1)`. -/
theorem exists_coordinates [Infinite k] {F G : Hom k} {m n : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (nF : F ≠ 0) (cop : IsRelPrime F G) :
    ∃ (M : Matrix (Fin 3) (Fin 3) k) (hM : IsUnit M.det),
      NoZeroAtInfinity (subst M F) (subst M G) ∧ PZeros F G ⊆ Set.range (place hM) := by
  obtain ⟨N, hN, h⟩ := exists_frame (pzeros_finite hF hG nF cop)
  have hM : IsUnit N⁻¹.det := isUnit_nonsing_inv_det N hN
  have key (v : Fin 3 → k) : N.mulVec (N⁻¹.mulVec v) = v := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hN, one_mulVec]
  refine ⟨N⁻¹, hM, fun v hv hv2 h1 h2 => ?_, fun P hP => ?_⟩
  · rw [eval_subst] at h1 h2
    have hw := mulVec_ne_zero hM hv
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k _ hw
    refine h _ ⟨(vanishes_mk hF _ hw).mpr h1, (vanishes_mk hG _ hw).mpr h2⟩ ?_
    rw [← hc, Units.smul_def, mulVec_smul, key, Pi.smul_apply, hv2, smul_zero]
  · have h2 := h P hP
    set w := N.mulVec P.rep with hw
    refine ⟨fun j => w ((2 : Fin 3).succAbove j) / w 2, ?_⟩
    conv_rhs => rw [← P.mk_rep]
    rw [place, Projectivization.mk_eq_mk_iff']
    refine ⟨(w 2)⁻¹, ?_⟩
    have : up (fun j => w ((2 : Fin 3).succAbove j) / w 2) = (w 2)⁻¹ • w := by
      ext r
      refine Fin.succAboveCases 2 ?_ (fun j => ?_) r
      · simp [h2]
      · simp [div_eq_inv_mul]
    rw [this, mulVec_smul, hw, mulVec_mulVec, nonsing_inv_mul _ hN, one_mulVec]

/-- The common zeros are the points with a number different from `0`. -/
theorem projInt_eq_zero {F G : Hom k} {m n : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) {P : Plane k} :
    projInt F G P = 0 ↔ ¬ (Vanishes F P ∧ Vanishes G P) := by
  rw [projInt_eq (chart_spec P) hF hG, Local.interNum_eq_zero, vanishes_chart hF (chart_spec P),
    vanishes_chart hG (chart_spec P), not_and_or]

/-- Bézout's theorem with the divisibility form of the hypothesis. -/
theorem sum_projInt [IsAlgClosed k] {F G : Hom k} {m n : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (hm : 1 ≤ m) (hn : 1 ≤ n) (cop : IsRelPrime F G) :
    ∑ᶠ P, projInt F G P = (m * n : ℕ) := by
  classical
  have : Infinite k := IsAlgClosed.instInfinite
  have nF := left_ne_zero hG hn cop
  have nG := left_ne_zero hF hm cop.symm
  obtain ⟨M, hM, hinf, hr⟩ := exists_coordinates hF hG nF cop
  have hF' := subst_isHomogeneous M hF
  have hG' := subst_isHomogeneous M hG
  have inv (H : Hom k) : subst M⁻¹ (subst M H) = H := by
    rw [subst_mul, mul_nonsing_inv _ hM, subst_one]
  have inv' (H : Hom k) : subst M (subst M⁻¹ H) = H := by
    rw [subst_mul, nonsing_inv_mul _ hM, subst_one]
  have cop' : IsRelPrime (subst M F) (subst M G) := fun Q h1 h2 => by
    have a := map_dvd (subst M⁻¹) h1
    have b := map_dvd (subst M⁻¹) h2
    rw [inv] at a b
    have := (cop a b).map (subst M)
    rwa [inv'] at this
  have nF' : subst M F ≠ 0 := left_ne_zero hG' hn cop'
  have nG' : subst M G ≠ 0 := left_ne_zero hF' hm cop'.symm
  have nd := dehomogenize_ne_zero_of_isHomogeneous 2 hF' nF'
  have cd := relPrime_dehom 2 hF' hG' nF' cop'
  have := (zeros_finite nd cd).fintype
  have s := sum_interNum nd cd
  rw [finrank_glob hF' hG' nF' nG' cop' hinf] at s
  have e1 : ∑ᶠ P, projInt F G P = ∑ᶠ P ∈ Set.range (place hM), projInt F G P := by
    refine finsum_congr fun P => ?_
    by_cases hP : P ∈ Set.range (place hM)
    · rw [finsum_eq_if, ite_eq_left hP]
    · rw [finsum_eq_if, ite_eq_right hP]
      exact (projInt_eq_zero hF hG).mpr fun h => hP (hr h)
  have e2 (a : Fin 2 → k) : projInt F G (place hM a) =
      interNum (dehom (subst M F)) (dehom (subst M G)) a :=
    projInt_eq (isChart_place hM a) hF hG
  rw [e1, finsum_mem_range (place_injective hM), finsum_congr e2, ← s]
  rw [← finsum_eq_sum_of_fintype]
  rw [finsum_set_coe_eq_finsum_mem (Zeros (dehom (subst M F)) (dehom (subst M G)))]
  refine finsum_congr fun a => ?_
  by_cases ha : a ∈ Zeros (dehom (subst M F)) (dehom (subst M G))
  · rw [finsum_eq_if, ite_eq_left ha]
  · rw [finsum_eq_if, ite_eq_right ha]
    exact Local.interNum_eq_zero.mpr (by rw [← not_and_or]; exact ha)

/-- geo.plane-curves.bezout.proof. The intersection number may be computed in all coordinates in
which the point is not on `z = 0`; only finitely many points have a number different from `0`; and
the sum of all the numbers is `m n`. -/
theorem bezout [IsAlgClosed k] {F G : Hom k} {m n : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (cop : ∀ Q, 0 < Q.totalDegree → Q ∣ F → ¬ Q ∣ G) :
    (∀ (P : Plane k) (M : Matrix (Fin 3) (Fin 3) k) (a : Fin 2 → k), IsChart M a P →
      projInt F G P = interNum (dehom (subst M F)) (dehom (subst M G)) a) ∧
    (Function.support (projInt F G)).Finite ∧
    ∑ᶠ P, projInt F G P = m * n := by
  have cop' := relPrime_of cop
  refine ⟨fun P M a h => projInt_eq h hF hG, ?_, by
    rw [sum_projInt hF hG hm hn cop']; push_cast; rfl⟩
  refine (pzeros_finite hF hG (left_ne_zero hG hn cop') cop').subset fun P hP => ?_
  by_contra h
  exact hP ((projInt_eq_zero hF hG).mpr h)

end
end Arche.Lessons.PlaneCurves.Bezout
