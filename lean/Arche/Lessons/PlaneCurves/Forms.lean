import Arche.Lessons.PlaneCurves.Local
import Arche.Lessons.PlaneCurves.Lines
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
Forms in three variables, for geo.plane-curves.bezout.proof and geo.plane-curves.noether.proof:
common factors and the passage to `z = 1`, coordinates that avoid finitely many points, the
dimension of the forms of degree `d` modulo two forms (step 2), and the cancellation of `z`
(step 3).
-/

namespace Arche.Lessons.PlaneCurves.Forms
open MvPolynomial Basic Lines TauCeti Matrix
open scoped LinearAlgebra.Projectivization
noncomputable section
variable {k : Type*} [Field k]

/-! ### Common factors -/

/-- "No common factor of positive degree" in the language of divisibility. -/
lemma relPrime_of {σ : Type*} [Nonempty σ] {F G : MvPolynomial σ k}
    (h : ∀ Q, 0 < Q.totalDegree → Q ∣ F → ¬ Q ∣ G) : IsRelPrime F G := by
  intro Q h1 h2
  have hQ : Q.totalDegree = 0 := Nat.eq_zero_of_not_pos fun hp => h Q hp h1 h2
  have e := totalDegree_eq_zero_iff_eq_C.mp hQ
  rw [e]
  refine (isUnit_iff_ne_zero.mpr fun h0 => ?_).map C
  rw [h0, map_zero] at e
  rw [e, zero_dvd_iff] at h1 h2
  exact h (X (Classical.arbitrary σ)) (by simp) (h1 ▸ dvd_zero _) (h2 ▸ dvd_zero _)

lemma relPrime_iff {σ : Type*} [Nonempty σ] {F G : MvPolynomial σ k} :
    IsRelPrime F G ↔ ∀ Q, 0 < Q.totalDegree → Q ∣ F → ¬ Q ∣ G := by
  refine ⟨fun h Q hQ h1 h2 => ?_, relPrime_of⟩
  obtain ⟨c, _, e⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 (h h1 h2)
  rw [e, totalDegree_C] at hQ
  exact absurd hQ (lt_irrefl 0)

lemma isUnit_of_form {F : Hom k} (h : F.IsHomogeneous 0) (h0 : F ≠ 0) : IsUnit F := by
  rw [eq_C_of_homogeneous h] at h0 ⊢
  exact (isUnit_iff_ne_zero.2 fun hc => h0 (by rw [hc, C_0])).map C

lemma not_isUnit_of_form {F : Hom k} {m : ℕ} (h : F.IsHomogeneous m) (hm : 1 ≤ m) : ¬ IsUnit F := by
  intro hu
  obtain ⟨c, hc, e⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hu
  have h1 : F ≠ 0 := hu.ne_zero
  have := h.inj_right (e ▸ isHomogeneous_C _ c) h1
  omega

lemma left_ne_zero {F G : Hom k} {n : ℕ} (hG : G.IsHomogeneous n) (hn : 1 ≤ n)
    (cop : IsRelPrime F G) : F ≠ 0 := by
  rintro rfl
  exact not_isUnit_of_form hG hn (cop (dvd_zero _) dvd_rfl)

lemma exists_factor_map {A B : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing B] (φ : A →+* B) {q : A} (nq : q ≠ 0) (hq : ¬ IsUnit (φ q)) :
    ∃ p, Irreducible p ∧ p ∣ q ∧ ¬ IsUnit (φ p) := by
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl nq
  | unit u hu => exact absurd (hu.map φ) hq
  | mul b i nb hi ih =>
    by_cases h : IsUnit (φ i)
    · obtain ⟨p, h1, h2, h3⟩ := ih nb fun hb => hq (by rw [map_mul]; exact h.mul hb)
      exact ⟨p, h1, h2.mul_left _, h3⟩
    · exact ⟨i, hi, dvd_mul_right _ _, h⟩

/-- A factor of `F(.., 1, ..)` comes from a factor of `F`, up to a power of the coordinate. -/
lemma lift_factor (i : Fin 3) {F : Hom k} {m : ℕ} (hF : F.IsHomogeneous m) {q r : Aff k}
    (e : dehomogenize i F = q * r) : ∃ N, ∀ N' ≥ N, ∃ Q : Hom k, Q.IsHomogeneous N' ∧
      dehomogenize i Q = q ∧ ∃ s, Q ∣ X i ^ s * F := by
  refine ⟨q.totalDegree + m, fun N hN => ?_⟩
  obtain ⟨Q, hQ, eQ⟩ := exists_isHomogeneous_dehomogenize_eq i (p := q) (N := N) (by omega)
  obtain ⟨R, hR, eR⟩ := exists_isHomogeneous_dehomogenize_eq i (p := r) (N := r.totalDegree) le_rfl
  refine ⟨Q, hQ, eQ, N + r.totalDegree - m, R, ?_⟩
  apply dehomogenize_injOn i (N + r.totalDegree)
  · have := ((isHomogeneous_X_pow (R := k) i (N + r.totalDegree - m)).mul hF)
    rwa [Nat.sub_add_cancel (by omega)] at this
  · exact hQ.mul hR
  · simp [dehomogenize_X, eQ, eR, e]

/-- If `F` and `G` have no common factor, then `F(x,y,1)` and `G(x,y,1)` have none. -/
theorem relPrime_dehom (i : Fin 3) {F G : Hom k} {m n : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (nF : F ≠ 0) (cop : IsRelPrime F G) :
    IsRelPrime (dehomogenize i F) (dehomogenize i G) := by
  rintro q ⟨r, h1⟩ ⟨r', h2⟩
  by_contra hu
  have nq : q ≠ 0 := by
    rintro rfl
    exact dehomogenize_ne_zero_of_isHomogeneous i hF nF (by rw [h1, zero_mul])
  obtain ⟨N, hN⟩ := lift_factor i hF h1
  obtain ⟨N', hN'⟩ := lift_factor i hG h2
  obtain ⟨Q, hQ, eQ, s, dF⟩ := hN (max N N') (le_max_left _ _)
  obtain ⟨Q', hQ', eQ', s', dG⟩ := hN' (max N N') (le_max_right _ _)
  obtain rfl : Q = Q' := dehomogenize_injOn i _ hQ hQ' (eQ.trans eQ'.symm)
  obtain ⟨P, hP, hPQ, nu⟩ := exists_factor_map (dehomogenize i : Hom k →ₐ[k] Aff k).toRingHom
    (q := Q) (by rintro rfl; exact nq (by rw [← eQ, map_zero])) (by
      change ¬ IsUnit (dehomogenize i Q); rwa [eQ])
  have nz (s : ℕ) : ¬ P ∣ X i ^ s := fun h => nu <| by
    have := map_dvd (dehomogenize i : Hom k →ₐ[k] Aff k) h
    rw [map_pow, dehomogenize_X, Fin.insertNth_apply_same, one_pow] at this
    exact isUnit_of_dvd_one this
  exact hP.not_isUnit (cop ((hP.prime.dvd_or_dvd (hPQ.trans dF)).resolve_left (nz _))
    ((hP.prime.dvd_or_dvd (hPQ.trans dG)).resolve_left (nz _)))

/-! ### Common zeros -/

/-- The common zeros of two forms. -/
def PZeros (F G : Hom k) : Set (Plane k) := {P | Vanishes F P ∧ Vanishes G P}

theorem pzeros_finite {F G : Hom k} {m n : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (nF : F ≠ 0) (cop : IsRelPrime F G) : (PZeros F G).Finite := by
  let pt (i : Fin 3) (a : Fin 2 → k) : Plane k :=
    Projectivization.mk k (i.insertNth (α := fun _ => k) 1 a)
      (fun h => one_ne_zero (α := k) (by simpa using congrFun h i))
  have fin (i : Fin 3) : (pt i '' Decompose.Zeros (dehomogenize i F) (dehomogenize i G)).Finite :=
    (Decompose.zeros_finite (dehomogenize_ne_zero_of_isHomogeneous i hF nF)
      (relPrime_dehom i hF hG nF cop)).image _
  refine (Set.finite_iUnion fin).subset fun P hP => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp P.rep_ne_zero
  rw [Pi.zero_apply] at hi
  refine Set.mem_iUnion.mpr ⟨i, fun j => P.rep (i.succAbove j) / P.rep i, ⟨?_, ?_⟩, ?_⟩
  · rw [eval_dehomogenize_div i hF _ hi, show eval P.rep F = 0 from hP.1]; simp
  · rw [eval_dehomogenize_div i hG _ hi, show eval P.rep G = 0 from hP.2]; simp
  · conv_rhs => rw [← P.mk_rep]
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨(P.rep i)⁻¹, funext fun r => ?_⟩
    refine Fin.succAboveCases i ?_ (fun j => ?_) r
    · simp [hi]
    · simp [div_eq_inv_mul]

/-- A linear form that is zero at none of finitely many points. -/
lemma exists_line_avoiding [Infinite k] {Z : Set (Plane k)} (hZ : Z.Finite) (w : Fin 3 → k)
    (hw : w ≠ 0) : ∃ a : Fin 3 → k, a ⬝ᵥ w ≠ 0 ∧ ∀ P ∈ Z, a ⬝ᵥ P.rep ≠ 0 := by
  have : Finite Z := hZ
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := k)
    (fun o : Option Z => o.elim w fun P => P.1.rep)
    (by rintro (_ | P); exacts [hw, P.1.rep_ne_zero])
  have e (v : Fin 3 → k) : (fun i => φ (Pi.single i 1)) ⬝ᵥ v = φ v := by
    rw [LinearMap.pi_apply_eq_sum_univ φ v]
    simp only [dotProduct, smul_eq_mul, mul_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2; ext j; simp [Pi.single_apply, eq_comm]
  exact ⟨fun i => φ (Pi.single i 1), by rw [e]; exact hφ none, fun P hP => by
    rw [e]; exact hφ (some ⟨P, hP⟩)⟩

/-- Coordinates in which none of finitely many points lies on `z = 0`. -/
theorem exists_frame [Infinite k] {Z : Set (Plane k)} (hZ : Z.Finite) :
    ∃ N : Matrix (Fin 3) (Fin 3) k, IsUnit N.det ∧ ∀ P ∈ Z, (N.mulVec P.rep) 2 ≠ 0 := by
  obtain ⟨a, h1, h2⟩ := exists_line_avoiding hZ ![0, 0, 1] (fun h => by simpa using congrFun h 2)
  refine ⟨!![1, 0, 0; 0, 1, 0; a 0, a 1, a 2], ?_, fun P hP => ?_⟩
  · have : a 2 ≠ 0 := by simpa [dotProduct, Fin.sum_univ_three] using h1
    simpa [det_fin_three] using this
  · have := h2 P hP
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using this

/-- A form of positive degree has infinitely many zeros. -/
theorem infinite_zeros [IsAlgClosed k] {F : Hom k} {m : ℕ} (hF : F.IsHomogeneous m) (hm : 1 ≤ m) :
    {P | Vanishes F P}.Infinite := by
  intro hZ
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨a, _, h⟩ := exists_line_avoiding hZ ![0, 0, 1] (fun h => by simpa using congrFun h 2)
  obtain ⟨v, hv, h1, h2⟩ := common_zero hF hm a
  have hP : Vanishes F (Projectivization.mk k v hv) := (vanishes_mk hF v hv).mpr h2
  refine h _ hP ?_
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k v hv
  rw [← hc, Units.smul_def, dotProduct_smul, h1, smul_zero]

/-! ### Step 3: cancellation of `z` -/

/-- `F(x, y, 0)`. -/
def res : Hom k →ₐ[k] Aff k := aeval ![X 0, X 1, 0]

/-- A polynomial in `x, y` as a polynomial in `x, y, z`. -/
def ext : Aff k →ₐ[k] Hom k := aeval ![X 0, X 1]

lemma res_ext (p : Aff k) : res (ext p) = p := by
  have : (res (k := k)).comp ext = AlgHom.id k _ := by
    ext1 i; fin_cases i <;> simp [res, ext]
  exact DFunLike.congr_fun this p

lemma res_z : res (X 2 : Hom k) = 0 := by simp [res]

lemma z_dvd_sub (F : Hom k) : (X 2 : Hom k) ∣ F - ext (res F) := by
  let q := Ideal.Quotient.mkₐ k (Ideal.span {(X 2 : Hom k)})
  have : q = (q.comp ext).comp res := by
    ext1 i
    fin_cases i
    · simp [res, ext]
    · simp [res, ext]
    · simp only [AlgHom.comp_apply]
      change q (X 2) = q (ext (res (X 2)))
      rw [res_z, map_zero, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h := DFunLike.congr_fun this F
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)

lemma z_dvd_iff {F : Hom k} : (X 2 : Hom k) ∣ F ↔ res F = 0 := by
  constructor
  · rintro ⟨G, rfl⟩; rw [map_mul, res_z, zero_mul]
  · intro h; simpa [h] using z_dvd_sub F

lemma eval_res (F : Hom k) (a : Fin 2 → k) : eval a (res F) = eval ![a 0, a 1, 0] F := by
  have : (aeval a : Aff k →ₐ[k] k).comp res = aeval ![a 0, a 1, 0] := by
    ext1 i; fin_cases i <;> simp [res]
  have := DFunLike.congr_fun this F
  rwa [AlgHom.comp_apply, aeval_eq_eval', aeval_eq_eval'] at this

lemma eval_ext (p : Aff k) (v : Fin 3 → k) : eval v (ext p) = eval ![v 0, v 1] p := by
  have : (aeval v : Hom k →ₐ[k] k).comp ext = aeval ![v 0, v 1] := by
    ext1 i; fin_cases i <;> simp [ext]
  have := DFunLike.congr_fun this p
  rwa [AlgHom.comp_apply, aeval_eq_eval', aeval_eq_eval'] at this

lemma ext_res_isHomogeneous {F : Hom k} {m : ℕ} (hF : F.IsHomogeneous m) :
    (ext (res F)).IsHomogeneous m := by
  have e : (ext (k := k)).comp res = aeval ![X 0, X 1, 0] := by
    ext1 i; fin_cases i <;> simp [res, ext]
  have := hF.aeval (![X 0, X 1, 0] : Fin 3 → Hom k) (n := 1) (by
    intro i; fin_cases i
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _)
  rw [← e, one_mul] at this
  exact this

/-- `F` and `G` have no common zero with `z = 0`. -/
def NoZeroAtInfinity (F G : Hom k) : Prop :=
  ∀ v : Fin 3 → k, v ≠ 0 → v 2 = 0 → eval v F = 0 → eval v G ≠ 0

/-- Then `F(x,y,0)` and `G(x,y,0)` have no common factor. -/
lemma relPrime_res [IsAlgClosed k] {F G : Hom k} {m n : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (h : NoZeroAtInfinity F G) : IsRelPrime (res F) (res G) := by
  have key {F : Hom k} {m : ℕ} (hF : F.IsHomogeneous m) (hF0 : res F ≠ 0) (q : Aff k)
      (h1 : q ∣ res F) : IsUnit q ∨ ∃ v : Fin 3 → k, v ≠ 0 ∧ v 2 = 0 ∧ eval ![v 0, v 1] q = 0 := by
    obtain ⟨r, e⟩ := h1
    have e1 : ext (res F) = ext q * ext r := by rw [e, map_mul]
    have n1 : ext (res F) ≠ 0 := fun h => hF0 (by rw [← res_ext (res F), h, map_zero])
    obtain ⟨a, b, _, ha, _⟩ := factor_homogeneous (e1 ▸ ext_res_isHomogeneous hF) (e1 ▸ n1)
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · left
      have := (isUnit_of_form ha (left_ne_zero_of_mul (e1 ▸ n1))).map (res (k := k))
      rwa [res_ext] at this
    · right
      obtain ⟨v, hv, h1, h2⟩ := common_zero ha ha0 ![0, 0, 1]
      rw [eval_ext] at h2
      exact ⟨v, hv, by simpa [dotProduct, Fin.sum_univ_three] using h1, h2⟩
  have fin {F : Hom k} {q : Aff k} (d : q ∣ res F) {v : Fin 3 → k} (hv : v 2 = 0)
      (hq : eval ![v 0, v 1] q = 0) : eval v F = 0 := by
    have e : v = ![(![v 0, v 1] : Fin 2 → k) 0, (![v 0, v 1] : Fin 2 → k) 1, 0] := by
      ext i; fin_cases i <;> simp [hv]
    obtain ⟨r, hr⟩ := d
    rw [e, ← eval_res, hr, map_mul, hq, zero_mul]
  intro q h1 h2
  by_contra hu
  have : ∃ v : Fin 3 → k, v ≠ 0 ∧ v 2 = 0 ∧ eval ![v 0, v 1] q = 0 := by
    by_cases hF0 : res F = 0
    · by_cases hG0 : res G = 0
      · obtain ⟨v, hv, h3, _⟩ := common_zero (isHomogeneous_X k (0 : Fin 3)) le_rfl ![0, 0, 1]
        have hv2 : v 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using h3
        exact absurd (fin (F := G) (q := 0) (by rw [hG0]) hv2 (map_zero _))
          (h v hv hv2 (fin (F := F) (q := 0) (by rw [hF0]) hv2 (map_zero _)))
      · exact (key hG hG0 q h2).resolve_left hu
    · exact (key hF hF0 q h1).resolve_left hu
  obtain ⟨v, hv, hv2, h0⟩ := this
  exact h v hv hv2 (fin h1 hv2 h0) (fin h2 hv2 h0)

/-- Step 3: if `z H` is a combination of `F` and `G`, then `H` is one. -/
theorem cancel_z {F G H : Hom k} (cop0 : IsRelPrime (res F) (res G))
    (h : X 2 * H ∈ Ideal.span {F, G}) : H ∈ Ideal.span {F, G} := by
  obtain ⟨A, B, e⟩ := Ideal.mem_span_pair.mp h
  have e0 := congrArg (res (k := k)) e
  rw [map_add, map_mul, map_mul, map_mul, res_z, zero_mul] at e0
  by_cases hF0 : res F = 0
  · -- then `G(x,y,0)` is a constant, and `z` divides `B`
    have hu : IsUnit (res G) := cop0 (hF0 ▸ dvd_zero _) dvd_rfl
    obtain ⟨c, hc⟩ := hu.exists_right_inv
    obtain ⟨A', hA'⟩ := z_dvd_iff.mpr (show res (A - ext (res A * c) * G) = 0 by
      rw [map_sub, map_mul, res_ext]; linear_combination -res A * hc)
    have hB : res B = 0 := by
      rw [hF0, mul_zero, zero_add] at e0
      exact (mul_eq_zero.mp e0).resolve_right hu.ne_zero
    obtain ⟨B', hB'⟩ := z_dvd_iff.mpr (show res (B + ext (res A * c) * F) = 0 by
      rw [map_add, map_mul, hB, hF0]; ring)
    refine Ideal.mem_span_pair.mpr ⟨A', B', ?_⟩
    apply mul_left_cancel₀ (X_ne_zero (R := k) (2 : Fin 3))
    linear_combination e - F * hA' - G * hB'
  · obtain ⟨c, hc⟩ : res F ∣ res B := cop0.dvd_of_dvd_mul_right
      ⟨-res A, by linear_combination e0⟩
    obtain ⟨A', hA'⟩ := z_dvd_iff.mpr (show res (A + ext c * G) = 0 by
      apply mul_left_cancel₀ hF0
      rw [map_add, map_mul, res_ext]; linear_combination e0 - res G * hc)
    obtain ⟨B', hB'⟩ := z_dvd_iff.mpr (show res (B - ext c * F) = 0 by
      rw [map_sub, map_mul, res_ext]; linear_combination hc)
    refine Ideal.mem_span_pair.mpr ⟨A', B', ?_⟩
    apply mul_left_cancel₀ (X_ne_zero (R := k) (2 : Fin 3))
    linear_combination e - F * hA' - G * hB'

theorem cancel_z_pow {F G H : Hom k} (cop0 : IsRelPrime (res F) (res G)) (r : ℕ)
    (h : X 2 ^ r * H ∈ Ideal.span {F, G}) : H ∈ Ideal.span {F, G} := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    refine ih (cancel_z cop0 ?_)
    convert h using 1; ring

/-- `A` is a form of degree `d - m`, where forms of negative degree are `0`. -/
def FormSub (A : Hom k) (d m : ℕ) : Prop := (m ≤ d ∧ A.IsHomogeneous (d - m)) ∨ A = 0

lemma component_mul {A F : Hom k} {m : ℕ} (hF : F.IsHomogeneous m) (d : ℕ) :
    ∃ A', FormSub A' d m ∧ homogeneousComponent d (A * F) = A' * F := by
  have e : homogeneousComponent d (A * F) =
      ∑ i ∈ Finset.range (A.totalDegree + 1), if i + m = d then homogeneousComponent i A * F else 0 := by
    conv_lhs => rw [← sum_homogeneousComponent A, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i A).mul hF)]
    simp only [eq_comm]
  by_cases hd : m ≤ d
  · refine ⟨homogeneousComponent (d - m) A, .inl ⟨hd, homogeneousComponent_isHomogeneous _ _⟩, ?_⟩
    rw [e, Finset.sum_eq_single (d - m)]
    · rw [ite_eq_left (by omega)]
    · intro i _ hi; rw [ite_eq_right (by omega)]
    · intro hi
      rw [Finset.mem_range, not_lt] at hi
      rw [homogeneousComponent_eq_zero _ _ (by omega)]; simp
  · refine ⟨0, .inr rfl, ?_⟩
    rw [e, zero_mul]
    exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (by omega)]

/-- The parts of the right degrees of a combination. -/
theorem mem_span_iff_forms {F G H : Hom k} {m n d : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (hH : H.IsHomogeneous d) :
    H ∈ Ideal.span {F, G} ↔ ∃ A B, FormSub A d m ∧ FormSub B d n ∧ H = A * F + B * G := by
  constructor
  · intro h
    obtain ⟨A, B, e⟩ := Ideal.mem_span_pair.mp h
    obtain ⟨A', hA, eA⟩ := component_mul (A := A) hF d
    obtain ⟨B', hB, eB⟩ := component_mul (A := B) hG d
    refine ⟨A', B', hA, hB, ?_⟩
    rw [← eA, ← eB, ← map_add, e, homogeneousComponent_of_mem hH, ite_eq_left rfl]
  · rintro ⟨A, B, -, -, e⟩
    exact Ideal.mem_span_pair.mpr ⟨A, B, e.symm⟩

/-! ### Step 2: the dimension of forms of high degree modulo `F` and `G` -/

/-- The space of the forms of degree `d`. -/
abbrev S (k : Type*) [Field k] (d : ℕ) : Submodule k (Hom k) := homogeneousSubmodule (Fin 3) k d

instance (d : ℕ) : Module.Finite k (S k d) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 3) k d)

theorem finrank_S (d : ℕ) : Module.finrank k (S k d) = (d + 2).choose 2 := by
  have e : {s : Fin 3 →₀ ℕ | s.degree = d} = ((Finset.univ : Finset (Fin 3)).finsuppAntidiag d) := by
    ext s; simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  have e1 : S k d = AddMonoidAlgebra.supported k k
      (((Finset.univ : Finset (Fin 3)).finsuppAntidiag d : Finset _) : Set (Fin 3 →₀ ℕ)) := by
    rw [← e]; exact homogeneousSubmodule_eq_finsupp_supported (Fin 3) k d
  rw [e1, (AddMonoidAlgebra.supportedEquivFinsupp _).finrank_eq, Module.finrank_finsupp_self]
  simp only [SetLike.coe_sort_coe, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose]
  rw [Finset.card_univ, Fintype.card_fin, show 3 + d - 1 = d + 2 by omega]
  exact Nat.choose_symm_add

/-- `(A, B) ↦ A F + B G` on forms. -/
def comb (F G : Hom k) (p q : ℕ) : S k p × S k q →ₗ[k] Hom k :=
  ((LinearMap.mulRight k F).comp (S k p).subtype).coprod
    ((LinearMap.mulRight k G).comp (S k q).subtype)

lemma comb_apply (F G : Hom k) (p q : ℕ) (x : S k p × S k q) :
    comb F G p q x = x.1.1 * F + x.2.1 * G := rfl

/-- The kernel of `(A, B) ↦ A F + B G` consists of the pairs `(C G, - C F)`. -/
theorem finrank_ker_comb {F G : Hom k} {m n e : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (nG : G ≠ 0) (cop : IsRelPrime F G) :
    Module.finrank k (LinearMap.ker (comb F G (n + e) (m + e))) = Module.finrank k (S k e) := by
  symm
  have h1 (C : S k e) : C.1 * G ∈ S k (n + e) := by
    have := (show C.1.IsHomogeneous e from C.2).mul hG
    rwa [add_comm] at this
  have h2 (C : S k e) : -(C.1 * F) ∈ S k (m + e) := by
    have := ((show C.1.IsHomogeneous e from C.2).mul hF).neg
    rwa [add_comm] at this
  let φ : S k e →ₗ[k] LinearMap.ker (comb F G (n + e) (m + e)) :=
    { toFun := fun C => ⟨(⟨C.1 * G, h1 C⟩, ⟨-(C.1 * F), h2 C⟩), by
        rw [LinearMap.mem_ker, comb_apply]; ring⟩
      map_add' := fun C D => by
        ext1; ext1 <;> ext1
        · exact add_mul _ _ _
        · change -((C.1 + D.1) * F) = -(C.1 * F) + -(D.1 * F); ring
      map_smul' := fun c C => by
        ext1; ext1 <;> ext1
        · exact smul_mul_assoc _ _ _
        · change -((c • C.1) * F) = c • -(C.1 * F); rw [smul_mul_assoc, smul_neg] }
  refine (LinearEquiv.ofBijective φ ⟨?_, ?_⟩).finrank_eq
  · intro C D h
    have := congrArg (fun x => x.1.1.1) h
    exact Subtype.ext (mul_right_cancel₀ nG this)
  · rintro ⟨⟨⟨A, hA⟩, ⟨B, hB⟩⟩, hAB⟩
    rw [LinearMap.mem_ker, comb_apply] at hAB
    change A * F + B * G = 0 at hAB
    obtain ⟨C, hC⟩ : G ∣ A := cop.symm.dvd_of_dvd_mul_right ⟨-B, by linear_combination hAB⟩
    have hB' : B = -(C * F) := by
      apply mul_right_cancel₀ nG
      rw [hC] at hAB; linear_combination hAB
    have hCe : C.IsHomogeneous e := by
      by_cases h0 : A = 0
      · have : C = 0 := (mul_eq_zero.mp (hC.symm.trans h0)).resolve_left nG
        rw [this]; exact isHomogeneous_zero _ _ _
      · obtain ⟨a, b, hab, ha, hb⟩ := factor_homogeneous (hC ▸ hA) (hC ▸ h0)
        have := ha.inj_right hG nG
        obtain rfl : b = e := by omega
        exact hb
    refine ⟨⟨C, hCe⟩, ?_⟩
    ext1; ext1 <;> ext1
    · exact (hC.trans (mul_comm _ _)).symm
    · exact hB'.symm

/-- `R_d`, the forms of degree `d` modulo the combinations `A F + B G` with forms `A`, `B` of the
degrees `p`, `q`. -/
abbrev Rd (F G : Hom k) (d p q : ℕ) :=
  S k d ⧸ (LinearMap.range (comb F G p q)).submoduleOf (S k d)

/-- Step 2: for `d = m + n + e` the space `R_d` has the dimension `m n`. -/
theorem finrank_Rd {F G : Hom k} {m n e : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) (nG : G ≠ 0) (cop : IsRelPrime F G) :
    Module.finrank k (Rd F G (m + n + e) (n + e) (m + e)) = m * n := by
  have hle : LinearMap.range (comb F G (n + e) (m + e)) ≤ S k (m + n + e) := by
    rintro _ ⟨x, rfl⟩
    rw [comb_apply]
    have h1 := (show x.1.1.IsHomogeneous _ from x.1.2).mul hF
    have h2 := (show x.2.1.IsHomogeneous _ from x.2.2).mul hG
    rw [show n + e + m = m + n + e by ring] at h1
    rw [show m + e + n = m + n + e by ring] at h2
    exact h1.add h2
  have r1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (comb F G (n + e) (m + e))).submoduleOf (S k (m + n + e)))
  have r2 := LinearMap.finrank_range_add_finrank_ker (comb F G (n + e) (m + e))
  rw [(Submodule.submoduleOfEquivOfLe hle).finrank_eq] at r1
  rw [finrank_ker_comb hF hG nG cop, Module.finrank_prod] at r2
  simp only [finrank_S] at r1 r2
  have c (x : ℕ) : 2 * (x + 2).choose 2 = (x + 2) * (x + 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (x + 2)).two_dvd]; rfl
  have c1 := c (m + n + e); have c2 := c (n + e); have c3 := c (m + e); have c4 := c e
  change Module.finrank k (Rd F G (m + n + e) (n + e) (m + e)) + _ = _ at r1
  nlinarith

end
end Arche.Lessons.PlaneCurves.Forms
