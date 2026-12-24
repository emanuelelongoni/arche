import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import TauCeti.RingTheory.MvPolynomial.Dehomogenization

/-!
Definitions for the plane-curve certificates. `Loc a` is the ring of the fractions `u/v` with
`v(a) ≠ 0`, `interNum f g a` is the dimension of `Loc a / (f, g)` in `ℕ∞`, and `projInt F G P` is
the intersection number of `F(x,y,1)` and `G(x,y,1)` after a linear change of coordinates that
moves `P` off the line `z = 0`. `projInt_eq` says that every such change gives the same number.
-/

namespace Arche.Lessons.PlaneCurves.Basic
open MvPolynomial TauCeti
open scoped LinearAlgebra.Projectivization
noncomputable section
variable {k : Type*} [Field k]

/-- Polynomials in `x, y`. -/
abbrev Aff (k : Type*) [Field k] := MvPolynomial (Fin 2) k
/-- Polynomials in `x, y, z`. -/
abbrev Hom (k : Type*) [Field k] := MvPolynomial (Fin 3) k
/-- The projective plane. -/
abbrev Plane (k : Type*) [Field k] := ℙ k (Fin 3 → k)

/-- The polynomials that are zero at `a`. -/
def ptIdeal (a : Fin 2 → k) : Ideal (Aff k) := RingHom.ker (eval a)

@[simp] lemma mem_ptIdeal {a : Fin 2 → k} {f : Aff k} : f ∈ ptIdeal a ↔ eval a f = 0 := Iff.rfl

instance ptIdeal_isMaximal (a : Fin 2 → k) : (ptIdeal a).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨C c, eval_C c⟩

instance ptIdeal_isPrime (a : Fin 2 → k) : (ptIdeal a).IsPrime := (ptIdeal_isMaximal a).isPrime

/-- The local ring at `a`: all fractions `u/v` with `v(a) ≠ 0`. -/
abbrev Loc (a : Fin 2 → k) := Localization.AtPrime (ptIdeal a)

/-- A polynomial as an element of the local ring. -/
abbrev toLoc (a : Fin 2 → k) : Aff k →+* Loc a := algebraMap (Aff k) (Loc a)

/-- The ideal `(f, g)` of the local ring. -/
def locIdeal (f g : Aff k) (a : Fin 2 → k) : Ideal (Loc a) := Ideal.span {toLoc a f, toLoc a g}

/-- The intersection number of `f` and `g` at `a`: the dimension of `Loc a / (f, g)`, with the
value `⊤` if it is infinite. -/
def interNum (f g : Aff k) (a : Fin 2 → k) : ℕ∞ :=
  Cardinal.toENat (Module.rank k (Loc a ⧸ locIdeal f g a))

lemma interNum_eq_length (f g : Aff k) (a : Fin 2 → k) :
    interNum f g a = Module.length k (Loc a ⧸ locIdeal f g a) :=
  (Module.length_eq_rank _ _).symm

lemma isUnit_toLoc {a : Fin 2 → k} {f : Aff k} : IsUnit (toLoc a f) ↔ eval a f ≠ 0 :=
  (IsLocalization.AtPrime.isUnit_to_map_iff (Loc a) (ptIdeal a) f).trans Iff.rfl

/-- `f/s` in the local ring lies in the ideal of `I` exactly if `t f ∈ I` with `t(a) ≠ 0`. -/
lemma toLoc_mem_map {a : Fin 2 → k} {I : Ideal (Aff k)} {f : Aff k} :
    toLoc a f ∈ I.map (toLoc a) ↔ ∃ s, eval a s ≠ 0 ∧ s * f ∈ I := by
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (ptIdeal a).primeCompl]
  exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, h⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, h⟩⟩

lemma locIdeal_eq_map (f g : Aff k) (a : Fin 2 → k) :
    locIdeal f g a = (Ideal.span {f, g}).map (toLoc a) := by
  rw [Ideal.map_span, Set.image_pair]; rfl

lemma mem_locIdeal {f g h : Aff k} {a : Fin 2 → k} :
    toLoc a h ∈ locIdeal f g a ↔ ∃ s u v, eval a s ≠ 0 ∧ s * h = u * f + v * g := by
  rw [locIdeal_eq_map, toLoc_mem_map]
  simp only [Ideal.mem_span_pair]
  exact ⟨fun ⟨s, hs, u, v, e⟩ => ⟨s, u, v, hs, e.symm⟩, fun ⟨s, u, v, hs, e⟩ => ⟨s, hs, u, v, e.symm⟩⟩

lemma aeval_eq_eval' {σ : Type*} (v : σ → k) (F : MvPolynomial σ k) : aeval v F = eval v F := by
  rw [aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self, map_id]

/-! ### Projective points and coordinates -/

/-- The point `(a₀ : a₁ : 1)` as a vector. -/
abbrev up (a : Fin 2 → k) : Fin 3 → k := (2 : Fin 3).insertNth 1 a

lemma up_eq (a : Fin 2 → k) : up a = ![a 0, a 1, 1] := by
  ext i; fin_cases i <;> rfl

lemma up_ne_zero (a : Fin 2 → k) : up a ≠ 0 := fun h => by
  have := congrFun h 2
  simp at this

/-- `F(x, y, 1)`. -/
abbrev dehom : Hom k →ₐ[k] Aff k := dehomogenize 2

lemma eval_dehom (F : Hom k) (a : Fin 2 → k) : eval a (dehom F) = eval (up a) F :=
  eval_dehomogenize 2 F a

/-- The linear substitution `v ↦ M v` in a polynomial. -/
def subst (M : Matrix (Fin 3) (Fin 3) k) : Hom k →ₐ[k] Hom k :=
  aeval fun i => ∑ j, C (M i j) * X j

lemma eval_subst (M : Matrix (Fin 3) (Fin 3) k) (F : Hom k) (v : Fin 3 → k) :
    eval v (subst M F) = eval (M.mulVec v) F := by
  have : ((aeval v : Hom k →ₐ[k] k).comp (subst M)) = aeval (M.mulVec v) := by
    ext i; simp [subst, Matrix.mulVec, dotProduct]
  have e := DFunLike.congr_fun this F
  rwa [AlgHom.comp_apply, aeval_eq_eval', aeval_eq_eval'] at e

lemma subst_mul (M N : Matrix (Fin 3) (Fin 3) k) (F : Hom k) :
    subst N (subst M F) = subst (M * N) F := by
  have : (subst N).comp (subst M) = subst (M * N) := by
    ext1 i
    simp only [subst, AlgHom.comp_apply, aeval_X, map_sum, map_mul, algHom_C, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul, algebraMap_eq]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  exact DFunLike.congr_fun this F

@[simp] lemma subst_one (F : Hom k) : subst 1 F = F := by
  have : subst (1 : Matrix (Fin 3) (Fin 3) k) = AlgHom.id k _ := by
    ext1 i; simp [subst, Matrix.one_apply]
  exact DFunLike.congr_fun this F

lemma subst_isHomogeneous {F : Hom k} {m : ℕ} (M : Matrix (Fin 3) (Fin 3) k)
    (h : F.IsHomogeneous m) : (subst M F).IsHomogeneous m := by
  have := h.aeval (fun i => ∑ j, C (M i j) * X j) (n := 1) fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
  rw [one_mul] at this
  exact this

/-- `M` is a change of coordinates in which `P` is the point `(a₀ : a₁ : 1)`, so that `P` does not
lie on the line `z = 0` of the new coordinates. -/
def IsChart (M : Matrix (Fin 3) (Fin 3) k) (a : Fin 2 → k) (P : Plane k) : Prop :=
  IsUnit M.det ∧ ∃ h : M.mulVec (up a) ≠ 0, Projectivization.mk k (M.mulVec (up a)) h = P

lemma mulVec_ne_zero {M : Matrix (Fin 3) (Fin 3) k} (hM : IsUnit M.det) {v : Fin 3 → k}
    (hv : v ≠ 0) : M.mulVec v ≠ 0 := fun h => hv <| by
  have := congrArg (M⁻¹.mulVec) h
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM] using this

/-- The coordinates in which the coordinate with the number `i` becomes the last one. -/
def stdMatrix (i : Fin 3) : Matrix (Fin 3) (Fin 3) k :=
  Matrix.of fun r c => (i.insertNth (α := fun _ => k) (if c = 2 then 1 else 0)
    (fun j => if (2 : Fin 3).succAbove j = c then 1 else 0)) r

lemma stdMatrix_mulVec (i : Fin 3) (a : Fin 2 → k) :
    (stdMatrix i).mulVec (up a) = i.insertNth (α := fun _ => k) 1 a := by
  ext r; fin_cases i <;> fin_cases r <;>
    simp [stdMatrix, Matrix.mulVec, dotProduct, up_eq, Fin.succAbove, Fin.insertNth, Fin.succAboveCases]

lemma stdMatrix_det (i : Fin 3) : IsUnit (stdMatrix (k := k) i).det := by
  fin_cases i <;>
    simp [stdMatrix, Matrix.det_fin_three, Fin.succAbove, Fin.insertNth, Fin.succAboveCases]

lemma dehom_subst_std (i : Fin 3) (F : Hom k) : dehom (subst (stdMatrix i) F) = dehomogenize i F := by
  have : (dehom (k := k)).comp (subst (stdMatrix i)) = dehomogenize i := by
    ext1 r
    fin_cases i <;> fin_cases r <;>
    simp [subst, stdMatrix, dehomogenize_X, Fin.sum_univ_three, Fin.succAbove, Fin.insertNth,
      Fin.succAboveCases]
  exact DFunLike.congr_fun this F

lemma isChart_std (i : Fin 3) (v : Fin 3 → k) (hv : v ≠ 0) (hi : v i ≠ 0) :
    IsChart (stdMatrix i) (fun j => v (i.succAbove j) / v i) (Projectivization.mk k v hv) := by
  refine ⟨stdMatrix_det i, mulVec_ne_zero (stdMatrix_det i) (up_ne_zero _), ?_⟩
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨(v i)⁻¹, ?_⟩
  rw [stdMatrix_mulVec]
  ext r
  refine Fin.succAboveCases i ?_ (fun j => ?_) r
  · simp [hi]
  · simp [div_eq_inv_mul]

lemma exists_chart (P : Plane k) : ∃ Ma : Matrix (Fin 3) (Fin 3) k × (Fin 2 → k),
    IsChart Ma.1 Ma.2 P := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp P.rep_ne_zero
  exact ⟨(_, _), P.mk_rep ▸ isChart_std i P.rep P.rep_ne_zero hi⟩

/-- Chosen coordinates at `P`. -/
def chart (P : Plane k) := (exists_chart P).choose
lemma chart_spec (P : Plane k) : IsChart (chart P).1 (chart P).2 P := (exists_chart P).choose_spec

/-- The intersection number of two forms at a point of the projective plane: the number of
`F(x,y,1)` and `G(x,y,1)` in coordinates for which the point is not on `z = 0`. -/
def projInt (F G : Hom k) (P : Plane k) : ℕ∞ :=
  interNum (dehom (subst (chart P).1 F)) (dehom (subst (chart P).1 G)) (chart P).2

/-- `F` is zero at the point `P`. -/
def Vanishes (F : Hom k) (P : Plane k) : Prop := eval P.rep F = 0

lemma vanishes_mk {F : Hom k} {m : ℕ} (hF : F.IsHomogeneous m) (v : Fin 3 → k) (hv : v ≠ 0) :
    Vanishes F (Projectivization.mk k v hv) ↔ eval v F = 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k v hv
  rw [Vanishes, ← hc, Units.smul_def, hF.eval_smul]
  simp

lemma vanishes_chart {F : Hom k} {m : ℕ} (hF : F.IsHomogeneous m) {M : Matrix (Fin 3) (Fin 3) k}
    {a : Fin 2 → k} {P : Plane k} (h : IsChart M a P) :
    Vanishes F P ↔ eval a (dehom (subst M F)) = 0 := by
  obtain ⟨_, h0, rfl⟩ := h
  rw [vanishes_mk hF, eval_dehom, eval_subst]

/-! ### Independence of the coordinates -/

/-- The value at `a` of an element of the local ring. -/
def ev (a : Fin 2 → k) : Loc a →ₐ[k] k :=
  IsLocalization.liftAlgHom (M := (ptIdeal a).primeCompl) (f := (aeval a : Aff k →ₐ[k] k))
    fun y => isUnit_iff_ne_zero.mpr fun h => y.2 (by rwa [aeval_eq_eval'] at h)

@[simp] lemma ev_toLoc (a : Fin 2 → k) (f : Aff k) : ev a (toLoc a f) = eval a f := by
  simp only [ev, IsLocalization.liftAlgHom_apply]
  rw [IsLocalization.lift_eq]; exact aeval_eq_eval' a f

lemma isUnit_iff_ev {a : Fin 2 → k} {x : Loc a} : IsUnit x ↔ ev a x ≠ 0 := by
  obtain ⟨f, s, rfl⟩ := IsLocalization.exists_mk'_eq (ptIdeal a).primeCompl x
  have hs : eval a (s : Aff k) ≠ 0 := s.2
  have h : IsLocalization.mk' (Loc a) f s * toLoc a s = toLoc a f := IsLocalization.mk'_spec _ _ _
  have us := isUnit_toLoc.mpr hs
  have e := congrArg (ev a) h
  rw [map_mul, ev_toLoc, ev_toLoc] at e
  rw [← us.mul_right_iff, h, isUnit_toLoc, ← e]
  simp [hs]

lemma aeval_smul_of_homogeneous {σ S : Type*} [CommRing S] [Algebra k S] {F : MvPolynomial σ k}
    {m : ℕ} (hF : F.IsHomogeneous m) (c : S) (p : σ → S) :
    aeval (c • p) F = c ^ m * aeval p F := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = m := by
    rw [hF.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    this]
  ring

section transition
variable {N N' : Matrix (Fin 3) (Fin 3) k} {a b : Fin 2 → k} {c : k}

/-- The coordinate with the number `i` after the substitution `N`, as a function near `b`. -/
def coord (N : Matrix (Fin 3) (Fin 3) k) (b : Fin 2 → k) (i : Fin 3) : Loc b :=
  toLoc b (dehom (subst N (X i)))

lemma ev_coord (h : N.mulVec (up b) = c • up a) (i : Fin 3) : ev b (coord N b i) = c * up a i := by
  rw [coord, ev_toLoc, eval_dehom, eval_subst, h, eval_X]; rfl

lemma coord_unit (hc : c ≠ 0) (h : N.mulVec (up b) = c • up a) : IsUnit (coord N b 2) := by
  rw [isUnit_iff_ev, ev_coord h]; simpa [up_eq] using hc

/-- A polynomial `f(x, y)` read in the other coordinates, `x ↦ ℓ₀/ℓ₂`, `y ↦ ℓ₁/ℓ₂`. -/
def pre (N : Matrix (Fin 3) (Fin 3) k) (b : Fin 2 → k) : Aff k →ₐ[k] Loc b :=
  aeval fun j => Ring.inverse (coord N b 2) * coord N b ((2 : Fin 3).succAbove j)

lemma pre_dehom (hu : IsUnit (coord N b 2)) {F : Hom k} {m : ℕ} (hF : F.IsHomogeneous m) :
    pre N b (dehom F) = Ring.inverse (coord N b 2) ^ m * toLoc b (dehom (subst N F)) := by
  have e1 : (pre N b).comp (dehom (k := k)) =
      aeval (Ring.inverse (coord N b 2) • coord N b) := by
    ext1 i
    refine Fin.succAboveCases 2 ?_ (fun j => ?_) i
    · simp [dehomogenize_X, Ring.inverse_mul_cancel _ hu]
    · simp [dehomogenize_X, pre]
  have e2 : (aeval (coord N b) : Hom k →ₐ[k] Loc b) =
      ((IsScalarTower.toAlgHom k (Aff k) (Loc b)).comp (dehom (k := k))).comp (subst N) := by
    ext1 i; simp [coord]
  have := DFunLike.congr_fun e1 F
  rw [AlgHom.comp_apply] at this
  rw [this]
  rw [aeval_smul_of_homogeneous hF, e2]
  rfl

lemma ev_pre (hc : c ≠ 0) (h : N.mulVec (up b) = c • up a) (f : Aff k) :
    ev b (pre N b f) = eval a f := by
  have : (ev b).comp (pre N b) = aeval a := by
    ext1 j
    have hu := coord_unit hc h
    have e := congrArg (ev b) (Ring.inverse_mul_cancel _ hu)
    rw [map_mul, ev_coord h, map_one] at e
    simp only [up, Fin.insertNth_apply_same, mul_one] at e
    simp only [AlgHom.comp_apply, pre, aeval_X, map_mul, ev_coord h, up,
      Fin.insertNth_apply_succAbove]
    linear_combination a j * e
  have e := DFunLike.congr_fun this f
  rwa [AlgHom.comp_apply, aeval_eq_eval'] at e

/-- The map of the local rings that belongs to a change of coordinates. -/
def trans (hc : c ≠ 0) (h : N.mulVec (up b) = c • up a) : Loc a →ₐ[k] Loc b :=
  IsLocalization.liftAlgHom (M := (ptIdeal a).primeCompl) (f := pre N b)
    fun y => isUnit_iff_ev.mpr (by rw [ev_pre hc h]; exact y.2)

lemma trans_toLoc (hc : c ≠ 0) (h : N.mulVec (up b) = c • up a) (f : Aff k) :
    trans hc h (toLoc a f) = pre N b f := by
  simp only [trans, IsLocalization.liftAlgHom_apply]
  rw [IsLocalization.lift_eq]; rfl

lemma trans_trans {c' : k} (hc : c ≠ 0) (h : N.mulVec (up b) = c • up a) (hc' : c' ≠ 0)
    (h' : N'.mulVec (up a) = c' • up b) (e : N * N' = 1) (x : Loc a) :
    trans hc' h' (trans hc h x) = x := by
  have : (trans hc' h').comp (trans hc h) = AlgHom.id k (Loc a) := by
    apply IsLocalization.algHom_ext (ptIdeal a).primeCompl
    ext1 j
    have hu := coord_unit hc h
    have key (i : Fin 3) : trans hc' h' (coord N b i) =
        Ring.inverse (coord N' a 2) * toLoc a (dehom (X i)) := by
      rw [coord, trans_toLoc, pre_dehom (coord_unit hc' h')
        (subst_isHomogeneous N (isHomogeneous_X k i)), subst_mul, e, subst_one, pow_one]
    have e1 := congrArg (trans hc' h') (Ring.inverse_mul_cancel _ hu)
    rw [map_mul, key, map_one] at e1
    simp only [dehom, dehomogenize_X, Fin.insertNth_apply_same, map_one, mul_one] at e1
    change trans hc' h' (trans hc h (toLoc a (X j))) = toLoc a (X j)
    rw [trans_toLoc, pre, aeval_X, map_mul, key]
    simp only [dehom, dehomogenize_X, Fin.insertNth_apply_succAbove]
    rw [← mul_assoc, e1, one_mul]
  exact DFunLike.congr_fun this x
end transition

/-- Two systems of coordinates at one point have isomorphic local rings, and the isomorphism takes
`F(x,y,1)` to `F(x,y,1)` of the other system times an invertible element. -/
theorem exists_equiv {M M' : Matrix (Fin 3) (Fin 3) k} {a b : Fin 2 → k} {P : Plane k}
    (h : IsChart M a P) (h' : IsChart M' b P) :
    ∃ e : Loc a ≃ₐ[k] Loc b, ∀ (F : Hom k) (m : ℕ), F.IsHomogeneous m →
      ∃ u : Loc b, IsUnit u ∧ e (toLoc a (dehom (subst M F))) = u * toLoc b (dehom (subst M' F)) := by
  obtain ⟨hM, h0, hP⟩ := h
  obtain ⟨hM', h0', hP'⟩ := h'
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff k _ _ h0' h0).mp (hP'.trans hP.symm)
  have h1 : (M⁻¹ * M').mulVec (up b) = (c : k) • up a := by
    rw [← Matrix.mulVec_mulVec, ← hc, Units.smul_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
  have h2 : (M'⁻¹ * M).mulVec (up a) = ((c⁻¹ : kˣ) : k) • up b := by
    have hc' : M.mulVec (up a) = c⁻¹ • M'.mulVec (up b) := by rw [← hc, inv_smul_smul]
    rw [← Matrix.mulVec_mulVec, hc', Units.smul_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hM', Matrix.one_mulVec]
  have e1 : (M⁻¹ * M') * (M'⁻¹ * M) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M', Matrix.mul_nonsing_inv _ hM', Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hM]
  have e2 : (M'⁻¹ * M) * (M⁻¹ * M') = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, Matrix.mul_nonsing_inv _ hM, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hM']
  refine ⟨AlgEquiv.ofAlgHom (trans c.ne_zero h1) (trans c⁻¹.ne_zero h2)
    (AlgHom.ext fun x => trans_trans c⁻¹.ne_zero h2 c.ne_zero h1 e2 x)
    (AlgHom.ext fun x => trans_trans c.ne_zero h1 c⁻¹.ne_zero h2 e1 x), fun F m hF => ?_⟩
  have hu := coord_unit c.ne_zero h1
  refine ⟨Ring.inverse (coord (M⁻¹ * M') b 2) ^ m, (hu.ringInverse).pow m, ?_⟩
  change trans c.ne_zero h1 _ = _
  rw [trans_toLoc, pre_dehom hu (subst_isHomogeneous M hF), subst_mul, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hM, Matrix.one_mul]

lemma span_pair_units {R : Type*} [CommRing R] {f g u v : R} (hu : IsUnit u) (hv : IsUnit v) :
    Ideal.span {u * f, v * g} = Ideal.span {f, g} := by
  rw [Ideal.span_insert, Ideal.span_insert, Ideal.span_singleton_mul_left_unit hu,
    Ideal.span_singleton_mul_left_unit hv]

/-- The equivalence of `exists_equiv` takes the ideal `(F, G)` to `(F, G)`. -/
theorem exists_equiv_ideal {M M' : Matrix (Fin 3) (Fin 3) k} {a b : Fin 2 → k} {P : Plane k}
    (h : IsChart M a P) (h' : IsChart M' b P) {F G : Hom k} {m n : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) :
    ∃ e : Loc a ≃ₐ[k] Loc b,
      (locIdeal (dehom (subst M F)) (dehom (subst M G)) a).map (e : Loc a →+* Loc b) =
        locIdeal (dehom (subst M' F)) (dehom (subst M' G)) b ∧
      ∀ (H : Hom k) (d : ℕ), H.IsHomogeneous d → ∃ u : Loc b, IsUnit u ∧
        e (toLoc a (dehom (subst M H))) = u * toLoc b (dehom (subst M' H)) := by
  obtain ⟨e, he⟩ := exists_equiv h h'
  obtain ⟨u, hu, eu⟩ := he F m hF
  obtain ⟨v, hv, ev⟩ := he G n hG
  refine ⟨e, ?_, he⟩
  rw [locIdeal, Ideal.map_span, Set.image_pair]
  change Ideal.span {e _, e _} = _
  rw [eu, ev, span_pair_units hu hv]; rfl

/-- The number does not depend on the coordinates. -/
theorem interNum_chart {M M' : Matrix (Fin 3) (Fin 3) k} {a b : Fin 2 → k} {P : Plane k}
    (h : IsChart M a P) (h' : IsChart M' b P) {F G : Hom k} {m n : ℕ} (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous n) :
    interNum (dehom (subst M F)) (dehom (subst M G)) a =
      interNum (dehom (subst M' F)) (dehom (subst M' G)) b := by
  obtain ⟨e, he, _⟩ := exists_equiv_ideal h h' hF hG
  rw [interNum_eq_length, interNum_eq_length]
  exact (Ideal.quotientEquivAlg _ _ e he.symm).toLinearEquiv.length_eq

/-- The intersection number may be computed in all coordinates for which `P` is not on `z = 0`. -/
theorem projInt_eq {M : Matrix (Fin 3) (Fin 3) k} {a : Fin 2 → k} {P : Plane k}
    (h : IsChart M a P) {F G : Hom k} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) :
    projInt F G P = interNum (dehom (subst M F)) (dehom (subst M G)) a :=
  interNum_chart (chart_spec P) h hF hG

/-- The same with one coordinate `v i ≠ 0` set to `1`. -/
theorem projInt_std (i : Fin 3) (v : Fin 3 → k) (hv : v ≠ 0) (hi : v i ≠ 0) {F G : Hom k}
    {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) :
    projInt F G (Projectivization.mk k v hv) = interNum (dehomogenize i F) (dehomogenize i G)
      (fun j => v (i.succAbove j) / v i) := by
  rw [projInt_eq (isChart_std i v hv hi) hF hG, dehom_subst_std, dehom_subst_std]

end
end Arche.Lessons.PlaneCurves.Basic
