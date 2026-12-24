import Arche.Lessons.Valuations.SteinitzSum
import Mathlib.LinearAlgebra.Determinant

/-! The class of the ideal in a finitely generated torsion-free module over a Dedekind domain. -/

namespace Arche.Lessons.Valuations.Steinitz
open Module FractionalIdeal
open scoped nonZeroDivisors

section class_of_ideal
variable {R : Type*} [CommRing R] [IsDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- `R^m ⊕ I` inside `K^(m+1)`. The index of the last coordinate is `Sum.inr ()`. -/
def incl {m : ℕ} (I : Ideal R) : ((Fin m → R) × I) →ₗ[R] (Fin m ⊕ Unit → K) where
  toFun z := Sum.elim (fun i => algebraMap R K (z.1 i)) fun _ => algebraMap R K z.2
  map_add' z w := by ext (i | i) <;> simp
  map_smul' a z := by ext (i | i) <;> simp [Algebra.smul_def]

omit [IsDomain R] in
lemma incl_injective {m : ℕ} (I : Ideal R) : Function.Injective (incl K (m := m) I) := by
  intro z w e
  have inj := IsFractionRing.injective R K
  exact Prod.ext (funext fun i => inj (congrFun e (Sum.inl i)))
    (Subtype.ext (inj (congrFun e (Sum.inr ()))))

omit [IsDomain R] [IsFractionRing R K] in
/-- The images of the first basis vectors. -/
lemma incl_inl {m : ℕ} (I : Ideal R) (i : Fin m) :
    incl K I (Pi.single i 1, 0) = Pi.single (Sum.inl i) 1 := by
  classical
  ext (j | j)
  · by_cases h : j = i
    · subst h; simp [incl]
    · simp [incl, h]
  · simp [incl]

omit [IsDomain R] [IsFractionRing R K] in
lemma incl_inr {m : ℕ} (I : Ideal R) (x : I) :
    incl K (m := m) I (0, x) = algebraMap R K x • Pi.single (Sum.inr ()) 1 := by
  ext (j | j) <;> simp [incl]

omit [IsDomain R] in
/-- Two linear maps that agree on `R^m ⊕ I` are equal. -/
lemma ext_incl {m : ℕ} {I : Ideal R} (hI : I ≠ ⊥) {V : Type*} [AddCommGroup V] [Module K V]
    {F G : (Fin m ⊕ Unit → K) →ₗ[K] V} (h : ∀ z, F (incl K I z) = G (incl K I z)) : F = G := by
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have xK : algebraMap R K x ≠ 0 := by simpa using x0
  refine (Pi.basisFun K _).ext fun j => ?_
  rw [Pi.basisFun_apply]
  rcases j with j | j
  · rw [← incl_inl K I]; exact h _
  · have := h (0, ⟨x, hx⟩)
    rw [incl_inr, map_smul, map_smul] at this
    exact smul_right_injective V xK this

omit [IsDomain R] in
/-- Step 4. A homomorphism `R^m ⊕ I → R^n ⊕ J` extends to a linear map `K^(m+1) → K^(n+1)`. -/
lemma extend {m n : ℕ} {I J : Ideal R} (hI : I ≠ ⊥)
    (φ : ((Fin m → R) × I) →ₗ[R] (Fin n → R) × J) :
    ∃ F : (Fin m ⊕ Unit → K) →ₗ[K] (Fin n ⊕ Unit → K), ∀ z, F (incl K I z) = incl K J (φ z) := by
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have xK : algebraMap R K x ≠ 0 := by simpa using x0
  let F := (Pi.basisFun K (Fin m ⊕ Unit)).constr K (Sum.elim
    (fun i => incl K J (φ (Pi.single i 1, 0)))
    fun _ => (algebraMap R K x)⁻¹ • incl K J (φ (0, ⟨x, hx⟩)))
  have F1 (i : Fin m) : F (Pi.single (Sum.inl i) 1) = incl K J (φ (Pi.single i 1, 0)) := by
    rw [← Pi.basisFun_apply, Basis.constr_basis, Sum.elim_inl]
  have F2 : F (Pi.single (Sum.inr ()) 1) =
      (algebraMap R K x)⁻¹ • incl K J (φ (0, ⟨x, hx⟩)) := by
    rw [← Pi.basisFun_apply, Basis.constr_basis, Sum.elim_inr]
  refine ⟨F, fun z => ?_⟩
  -- Both sides are `R`-linear, so it is enough to compare them on the summands.
  suffices F.restrictScalars R ∘ₗ incl K I = incl K J ∘ₗ φ from LinearMap.congr_fun this z
  refine LinearMap.prod_ext ((Pi.basisFun R (Fin m)).ext fun i => ?_) (LinearMap.ext fun y => ?_)
  · rw [Pi.basisFun_apply]
    change F (incl K I (Pi.single i 1, 0)) = incl K J (φ (Pi.single i 1, 0))
    rw [incl_inl, F1]
  · change F (incl K I (0, y)) = incl K J (φ (0, y))
    let ψ := incl K J ∘ₗ φ
    have same : (y : R) • ((0 : Fin m → R), (⟨x, hx⟩ : I)) = x • ((0 : Fin m → R), y) :=
      Prod.ext (by simp) (Subtype.ext (mul_comm _ _))
    have h : algebraMap R K y • ψ (0, ⟨x, hx⟩) = algebraMap R K x • ψ (0, y) := by
      rw [algebraMap_smul, algebraMap_smul, ← ψ.map_smul, ← ψ.map_smul, same]
    rw [incl_inr, map_smul, F2, smul_comm]
    change (algebraMap R K x)⁻¹ • algebraMap R K y • ψ (0, ⟨x, hx⟩) = ψ (0, y)
    rw [h, smul_smul, inv_mul_cancel₀ xK, one_smul]

omit [IsDomain R] [IsFractionRing R K] in
/-- Step 4. If a linear map `F` of `K^(m+1)` maps `R^m ⊕ I` into `R^m ⊕ J`, then
`det F · I ⊆ J`: multiply the last column by `x ∈ I`. -/
lemma det_mem {m : ℕ} {I J : Ideal R} (φ : ((Fin m → R) × I) →ₗ[R] (Fin m → R) × J)
    (F : (Fin m ⊕ Unit → K) →ₗ[K] (Fin m ⊕ Unit → K))
    (hF : ∀ z, F (incl K I z) = incl K J (φ z)) (x : R) (hx : x ∈ I) :
    ∃ y ∈ J, algebraMap R K y = LinearMap.det F * algebraMap R K x := by
  classical
  let T : Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) K := LinearMap.toMatrix' F
  have hT (i j) : T i j = F (Pi.single j 1) i := by
    simp only [T, LinearMap.toMatrix'_apply]
  let c : Fin m ⊕ Unit → ((Fin m → R) × I) :=
    Sum.elim (fun i => (Pi.single i 1, 0)) fun _ => (0, ⟨x, hx⟩)
  -- The matrix with the new last column has the entries of the images of elements of `R^m ⊕ I`.
  let N : Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) R := fun i j =>
    Sum.elim (fun k => (φ (c j)).1 k) (fun _ => ((φ (c j)).2 : R)) i
  have entries : N.map (algebraMap R K) =
      T.updateCol (Sum.inr ()) (algebraMap R K x • T.col (Sum.inr ())) := by
    ext i j
    have h : N.map (algebraMap R K) i j = F (incl K I (c j)) i := by
      rw [hF]; rcases i with i | i <;> rfl
    rw [h]
    rcases j with j | j
    · rw [Matrix.updateCol_ne (by simp)]
      change F (incl K I (Pi.single j 1, 0)) i = _
      rw [incl_inl, hT]
    · rw [Matrix.updateCol_self]
      change F (incl K I (0, ⟨x, hx⟩)) i = _
      rw [incl_inr, map_smul, Pi.smul_apply, Pi.smul_apply, Matrix.col_apply, hT]
  refine ⟨N.det, ?_, ?_⟩
  · -- Each summand of the determinant has one factor in the last row, and it lies in `J`.
    rw [Matrix.det_apply]
    refine Submodule.sum_mem _ fun σ _ => ?_
    rw [Units.smul_def]
    refine Submodule.smul_of_tower_mem J _ ?_
    refine J.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ (σ.symm (Sum.inr ())))) ?_
    rw [Equiv.apply_symm_apply]
    exact (φ (c _)).2.2
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, entries, Matrix.det_updateCol_smul,
      ← LinearMap.det_toMatrix', mul_comm]
    congr 2
    exact Matrix.updateCol_eq_self _ _

omit [IsDomain R] in
/-- Step 4. An isomorphism gives `r = s` and `J = det T · I`. -/
lemma of_equiv {m n : ℕ} {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (e : ((Fin m → R) × I) ≃ₗ[R] (Fin n → R) × J) :
    m = n ∧ ∃ c : K, c ≠ 0 ∧
      (J : FractionalIdeal R⁰ K) = spanSingleton R⁰ c * (I : FractionalIdeal R⁰ K) := by
  obtain ⟨F, hF⟩ := extend K hI e.toLinearMap
  obtain ⟨G, hG⟩ := extend K hJ e.symm.toLinearMap
  have GF : G ∘ₗ F = LinearMap.id := ext_incl K hI fun z => by
    change G (F _) = incl K I z
    rw [hF, hG]; exact congrArg _ (e.symm_apply_apply z)
  have FG : F ∘ₗ G = LinearMap.id := ext_incl K hJ fun z => by
    change F (G _) = incl K J z
    rw [hG, hF]; exact congrArg _ (e.apply_symm_apply z)
  have mn : m = n := by
    have := (LinearEquiv.ofLinearMap F G FG GF).finrank_eq
    simpa using this
  subst mn
  have det : LinearMap.det G * LinearMap.det F = 1 := by
    rw [← LinearMap.det_comp, GF, LinearMap.det_id]
  have c0 : LinearMap.det F ≠ 0 := right_ne_zero_of_mul (det.trans_ne one_ne_zero)
  refine ⟨rfl, LinearMap.det F, c0, FractionalIdeal.ext fun t => ?_⟩
  rw [mem_singleton_mul]
  constructor
  · intro ht
    obtain ⟨y, hy, rfl⟩ := (mem_coeIdeal _).mp ht
    obtain ⟨x, hx, ex⟩ := det_mem K _ G hG y hy
    refine ⟨algebraMap R K x, (mem_coeIdeal _).mpr ⟨x, hx, rfl⟩, ?_⟩
    rw [ex, ← mul_assoc, mul_comm (LinearMap.det F), det, one_mul]
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_coeIdeal _).mp ht
    obtain ⟨y, hy, ey⟩ := det_mem K _ F hF x hx
    exact (mem_coeIdeal _).mpr ⟨y, hy, ey⟩

omit [IsDomain R] in
/-- Step 4. If `J = c I`, multiplication by `c` is an isomorphism from `I` to `J`. -/
lemma equiv_of_class {I J : Ideal R} {c : K} (hc : c ≠ 0)
    (h : (J : FractionalIdeal R⁰ K) = spanSingleton R⁰ c * (I : FractionalIdeal R⁰ K)) :
    Nonempty (I ≃ₗ[R] J) := by
  have ex (x : I) : ∃ y : J, algebraMap R K y = c * algebraMap R K x := by
    have : c * algebraMap R K x ∈ (J : FractionalIdeal R⁰ K) := by
      rw [h, mem_singleton_mul]
      exact ⟨_, (mem_coeIdeal _).mpr ⟨x, x.2, rfl⟩, rfl⟩
    obtain ⟨y, hy, e⟩ := (mem_coeIdeal _).mp this
    exact ⟨⟨y, hy⟩, e⟩
  choose f hf using ex
  have inj := IsFractionRing.injective R K
  let g : I →ₗ[R] J := ⟨⟨f, fun x y => Subtype.ext (inj (by simp [hf, mul_add]))⟩,
    fun a x => Subtype.ext (inj (by simp [hf, mul_left_comm]))⟩
  refine ⟨LinearEquiv.ofBijective g ⟨fun x y e => ?_, fun y => ?_⟩⟩
  · have e' : c * algebraMap R K x = c * algebraMap R K y := by
      rw [← hf, ← hf]; exact congrArg (fun t : J => algebraMap R K t) e
    exact Subtype.ext (inj (mul_left_cancel₀ hc e'))
  · have : algebraMap R K y ∈ (J : FractionalIdeal R⁰ K) := (mem_coeIdeal _).mpr ⟨y, y.2, rfl⟩
    rw [h, mem_singleton_mul] at this
    obtain ⟨t, ht, e⟩ := this
    obtain ⟨x, hx, rfl⟩ := (mem_coeIdeal _).mp ht
    exact ⟨⟨x, hx⟩, Subtype.ext (inj ((hf ⟨x, hx⟩).trans e.symm))⟩

end class_of_ideal

/-- `ring.valuations.steinitz.proof`, parts (a) and (b), with `m = r - 1` and `n = s - 1`. The
equation `J = c I` is written in the fractional ideals of `R`. -/
theorem steinitz (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] :
    (∀ (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [IsTorsionFree R M]
      [Nontrivial M], ∃ (m : ℕ) (I : Ideal R), I ≠ ⊥ ∧ Nonempty (M ≃ₗ[R] (Fin m → R) × I)) ∧
    ∀ (m n : ℕ) (I J : Ideal R), I ≠ ⊥ → J ≠ ⊥ →
      (Nonempty (((Fin m → R) × I) ≃ₗ[R] (Fin n → R) × J) ↔
        m = n ∧ ∃ c : K, c ≠ 0 ∧
          (J : FractionalIdeal R⁰ K) = spanSingleton R⁰ c * (I : FractionalIdeal R⁰ K)) := by
  refine ⟨fun M => partA M, fun m n I J hI hJ => ⟨fun ⟨e⟩ => of_equiv K hI hJ e, ?_⟩⟩
  rintro ⟨rfl, c, hc, h⟩
  obtain ⟨e⟩ := equiv_of_class K hc h
  exact ⟨(LinearEquiv.refl R _).prodCongr e⟩

end Arche.Lessons.Valuations.Steinitz
