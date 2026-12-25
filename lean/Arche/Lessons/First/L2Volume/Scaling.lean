import Arche.Lessons.Exterior.Determinant

/-! The size of a basis, the determinant and the trace, read off from volumes.
A volume on `V` is an alternating map `V [⋀^Fin n]→ₗ[R] R`, where `V` has a basis indexed by `Fin n`.
`LinearMap.det`, `LinearMap.trace` and `Module.Basis.det` are not used. -/

open Module
namespace Arche.Lessons.First.L2Volume.Scaling

universe u v w
variable {R : Type u} [CommRing R] {n : ℕ}

/-! ### lin.volume.size -/

/-- Step 1: with more arguments than coordinates every alternating map is zero. -/
theorem too_many {N : Type*} [AddCommGroup N] [Module R N] {m : ℕ} (h : n < m)
    (f : (Fin n → R) [⋀^Fin m]→ₗ[R] N) : f = 0 := by
  apply AlternatingMap.ext
  intro v
  have cols : v = fun j => ∑ i, v j i • (Pi.single i 1 : Fin n → R) := by
    funext j k
    simp [Finset.sum_apply, Pi.single_apply]
  have expand := f.toMultilinearMap.map_sum
    (fun j i => v j i • (Pi.single i 1 : Fin n → R))
  rw [← cols] at expand
  refine expand.trans (Finset.sum_eq_zero fun p _ => ?_)
  -- two of the indices agree
  obtain ⟨i, j, hij, hp⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simpa using h)
  refine (f.toMultilinearMap.map_smul_univ (fun j => v j (p j))
    (fun j => (Pi.single (p j) 1 : Fin n → R))).trans ?_
  have zero : f (fun j => (Pi.single (p j) 1 : Fin n → R)) = 0 :=
    f.map_eq_zero_of_eq _ (by simp only [hp]) hij
  exact (congrArg _ zero).trans (smul_zero _)

/-- The determinant of `n` columns, as the volume given by lin.exterior.characterised. -/
theorem exists_std (R : Type u) [CommRing R] (n : ℕ) :
    ∃ d : (Fin n → R) [⋀^Fin n]→ₗ[R] R,
      (∀ B : Matrix (Fin n) (Fin n) R, d B.transpose = B.det) ∧
      d (Exterior.Determinant.basis R) = 1 :=
  (Exterior.Determinant.characterised (0 : (Fin n → R) [⋀^Fin n]→ₗ[R] R) 1).2.1

/-- Step 2: pull the determinant back along a surjective map. -/
theorem le_of_surjective [Nontrivial R] {m : ℕ} (S : (Fin n → R) →ₗ[R] (Fin m → R))
    (hS : Function.Surjective S) : m ≤ n := by
  by_contra h
  obtain ⟨d, -, one⟩ := exists_std R m
  have zero := too_many (not_le.mp h) (d.compLinearMap S)
  choose u hu using fun i => hS (Exterior.Determinant.basis R i)
  have value : d.compLinearMap S u = 1 := by
    rw [AlternatingMap.compLinearMap_apply, ← one]
    exact congrArg d (funext hu)
  rw [zero] at value
  exact zero_ne_one value

/-- lin.volume.size.proof. Parts (a), (b) and (c) in this order. -/
theorem size (R : Type u) [CommRing R] [Nontrivial R] (m n : ℕ) :
    (n < m → ∀ (N : Type v) [AddCommGroup N] [Module R N]
      (f : (Fin n → R) [⋀^Fin m]→ₗ[R] N), f = 0) ∧
    ((∃ S : (Fin n → R) →ₗ[R] (Fin m → R), Function.Surjective S) → m ≤ n) ∧
    (∀ (M : Type w) [AddCommGroup M] [Module R M],
      Basis (Fin m) R M → Basis (Fin n) R M → m = n) := by
  refine ⟨fun h N _ _ f => too_many h f, fun ⟨S, hS⟩ => le_of_surjective S hS, ?_⟩
  intro M _ _ b c
  -- Step 3: coordinates give surjective maps in both directions
  exact le_antisymm
    (le_of_surjective (c.equivFun.symm.trans b.equivFun).toLinearMap
      (c.equivFun.symm.trans b.equivFun).surjective)
    (le_of_surjective (b.equivFun.symm.trans c.equivFun).toLinearMap
      (b.equivFun.symm.trans c.equivFun).surjective)

/-! ### Every volume is a multiple of one -/

variable {V : Type v} [AddCommGroup V] [Module R V]

/-- The volume with the value `1` at the basis `b`: the determinant of the coordinates. -/
noncomputable def omega (b : Basis (Fin n) R V) : V [⋀^Fin n]→ₗ[R] R :=
  (exists_std R n).choose.compLinearMap b.equivFun.toLinearMap

theorem omega_apply (b : Basis (Fin n) R V) (v : Fin n → V) :
    omega b v = (b.toMatrix v).det :=
  (exists_std R n).choose_spec.1 (b.toMatrix v)

theorem coordinates (b : Basis (Fin n) R V) (i : Fin n) :
    b.equivFun (b i) = Exterior.Determinant.basis R i := by
  funext j
  simp [Exterior.Determinant.basis, Pi.single_apply, eq_comm]

theorem omega_basis (b : Basis (Fin n) R V) : omega b b = 1 := by
  refine Eq.trans ?_ (exists_std R n).choose_spec.2
  exact congrArg (exists_std R n).choose (funext (coordinates b))

/-- Step 1 of scaling: `f = f(b₁, …, bₙ) ω`, by lin.exterior.characterised in coordinates. -/
theorem multiple (b : Basis (Fin n) R V) (f : V [⋀^Fin n]→ₗ[R] R) : f = f b • omega b := by
  apply AlternatingMap.ext
  intro v
  have h := (Exterior.Determinant.characterised
    (f.compLinearMap b.equivFun.symm.toLinearMap) (b.toMatrix v)).1
  have left : f.compLinearMap b.equivFun.symm.toLinearMap (b.toMatrix v).transpose = f v := by
    refine congrArg f (funext fun j => ?_)
    exact b.equivFun.symm_apply_apply (v j)
  have right : f.compLinearMap b.equivFun.symm.toLinearMap (Exterior.Determinant.basis R) =
      f b := by
    refine congrArg f (funext fun j => ?_)
    exact (LinearEquiv.symm_apply_eq _).mpr (coordinates b j).symm
  rw [left, right] at h
  rw [h, _root_.smul_apply, omega_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-! ### lin.volume.scaling -/

/-- `δ` is a number by which `T` multiplies every volume. -/
def Scales (n : ℕ) (T : V →ₗ[R] V) (δ : R) : Prop :=
  ∀ (f : V [⋀^Fin n]→ₗ[R] R) (v : Fin n → V), f (fun i => T (v i)) = δ * f v

/-- Step 2: the factor exists. -/
theorem scales_omega (b : Basis (Fin n) R V) (T : V →ₗ[R] V) :
    Scales n T (omega b fun i => T (b i)) := by
  have base (v : Fin n → V) :
      omega b (fun i => T (v i)) = omega b (fun i => T (b i)) * omega b v :=
    congrArg (fun g : V [⋀^Fin n]→ₗ[R] R => g v) (multiple b ((omega b).compLinearMap T))
  intro f v
  rw [multiple b f, _root_.smul_apply, _root_.smul_apply, base, smul_eq_mul,
    smul_eq_mul, mul_left_comm]

/-- Step 3: no other number has the property. -/
theorem scales_unique (b : Basis (Fin n) R V) {T : V →ₗ[R] V} {δ : R} (h : Scales n T δ) :
    δ = omega b fun i => T (b i) := by
  rw [h (omega b) b, omega_basis, mul_one]

/-- Step 4: the factor is the determinant of the matrix of `T` in each basis. -/
theorem scales_matrix {T : V →ₗ[R] V} {δ : R} (h : Scales n T δ) (c : Basis (Fin n) R V) :
    (LinearMap.toMatrix c c T).det = δ := by
  rw [scales_unique c h, omega_apply]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Basis.toMatrix_apply]

/-- Step 5: factors of two maps in a row are multiplied. -/
theorem scales_comp {S T : V →ₗ[R] V} {δ ε : R} (hS : Scales n S δ) (hT : Scales n T ε) :
    Scales n (S ∘ₗ T) (δ * ε) := by
  intro f v
  rw [mul_assoc, ← hT f v]
  exact hS f fun i => T (v i)

/-- lin.volume.scaling.proof. (a) the factor exists and is unique; (b) it is the determinant of
the matrix in every basis; (c) products and the identity, for the factors and for the matrices. -/
theorem scaling (b : Basis (Fin n) R V) :
    (∀ T : V →ₗ[R] V, ∃! δ : R, ∀ (f : V [⋀^Fin n]→ₗ[R] R) (v : Fin n → V),
      f (fun i => T (v i)) = δ * f v) ∧
    (∀ (T : V →ₗ[R] V) (δ : R), Scales n T δ →
      ∀ c : Basis (Fin n) R V, (LinearMap.toMatrix c c T).det = δ) ∧
    (∀ (S T : V →ₗ[R] V) (δ ε : R), Scales n S δ → Scales n T ε → Scales n (S ∘ₗ T) (δ * ε)) ∧
    Scales n (LinearMap.id : V →ₗ[R] V) 1 ∧
    (∀ (S T : V →ₗ[R] V) (c : Basis (Fin n) R V), (LinearMap.toMatrix c c (S ∘ₗ T)).det =
      (LinearMap.toMatrix c c S).det * (LinearMap.toMatrix c c T).det) ∧
    (∀ c : Basis (Fin n) R V, (LinearMap.toMatrix c c LinearMap.id).det = 1) := by
  have one : Scales n (LinearMap.id : V →ₗ[R] V) 1 := fun f v => (one_mul (f v)).symm
  refine ⟨fun T => ⟨_, scales_omega b T, fun δ h => scales_unique b h⟩,
    fun T δ h c => scales_matrix h c, fun S T δ ε => scales_comp, one, fun S T c => ?_,
    fun c => scales_matrix one c⟩
  rw [scales_matrix (scales_omega b S) c, scales_matrix (scales_omega b T) c]
  exact scales_matrix (scales_comp (scales_omega b S) (scales_omega b T)) c

/-! ### lin.volume.trace -/

/-- `T` applied to the argument at the place `i` only, as a multilinear map. -/
def term (T : V →ₗ[R] V) (f : V [⋀^Fin n]→ₗ[R] R) (i : Fin n) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => V) R :=
  f.toMultilinearMap.compLinearMap fun j => if j = i then T else LinearMap.id

theorem term_apply (T : V →ₗ[R] V) (f : V [⋀^Fin n]→ₗ[R] R) (i : Fin n) (v : Fin n → V) :
    term T f i v = f (Function.update v i (T (v i))) := by
  refine congrArg f (funext fun j => ?_)
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Step 1: the sum of these terms is a volume again. -/
def derived (T : V →ₗ[R] V) (f : V [⋀^Fin n]→ₗ[R] R) : V [⋀^Fin n]→ₗ[R] R :=
  { (∑ i, term T f i : MultilinearMap (RingHom.id R) (fun _ : Fin n => V) R) with
    map_eq_zero_of_eq' := by
      intro v i j he hij
      change (∑ k, term T f k : MultilinearMap (RingHom.id R) (fun _ : Fin n => V) R) v = 0
      rw [_root_.sum_apply]
      simp only [term_apply]
      -- the terms at other places keep two equal arguments
      rw [Fintype.sum_eq_add i j hij fun k hk => f.map_eq_zero_of_eq _
        (by rw [Function.update_of_ne hk.1.symm, Function.update_of_ne hk.2.symm, he]) hij]
      -- the two remaining terms differ by an exchange
      have swap : Function.update v j (T (v j)) =
          Function.update v i (T (v i)) ∘ Equiv.swap i j := by
        funext k
        by_cases hi : k = i
        · subst hi; simp [Function.update_of_ne hij, Function.update_of_ne hij.symm, he]
        · by_cases hj : k = j
          · subst hj; simp [he]
          · simp [Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]
      rw [swap, f.map_swap _ hij, add_neg_cancel] }

theorem derived_apply (T : V →ₗ[R] V) (f : V [⋀^Fin n]→ₗ[R] R) (v : Fin n → V) :
    derived T f v = ∑ i, f (Function.update v i (T (v i))) := by
  change (∑ k, term T f k : MultilinearMap (RingHom.id R) (fun _ : Fin n => V) R) v = _
  rw [_root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => term_apply T f i v

/-- `τ` is a number by which `T`, applied to one argument after another, multiplies every volume. -/
def Adds (n : ℕ) (T : V →ₗ[R] V) (τ : R) : Prop :=
  ∀ (f : V [⋀^Fin n]→ₗ[R] R) (v : Fin n → V),
    ∑ i, f (Function.update v i (T (v i))) = τ * f v

/-- Step 2: the factor exists. -/
theorem adds_derived (b : Basis (Fin n) R V) (T : V →ₗ[R] V) :
    Adds n T (derived T (omega b) b) := by
  have base (v : Fin n → V) :
      derived T (omega b) v = derived T (omega b) b * omega b v :=
    congrArg (fun g : V [⋀^Fin n]→ₗ[R] R => g v) (multiple b (derived T (omega b)))
  intro f v
  have scaled (w : Fin n → V) : f w = f b * omega b w :=
    congrArg (fun g : V [⋀^Fin n]→ₗ[R] R => g w) (multiple b f)
  rw [Finset.sum_congr rfl fun i _ => scaled _, scaled v, ← Finset.mul_sum, ← derived_apply, base, mul_left_comm]

/-- Step 2: no other number has the property. -/
theorem adds_unique (b : Basis (Fin n) R V) {T : V →ₗ[R] V} {τ : R} (h : Adds n T τ) :
    τ = derived T (omega b) b := by
  rw [derived_apply, h (omega b) b, omega_basis, mul_one]

/-- The sum of the diagonal entries of the matrix of `T` in the basis `c`. -/
noncomputable def diagonal (c : Basis (Fin n) R V) (T : V →ₗ[R] V) : R :=
  ∑ j, LinearMap.toMatrix c c T j j

/-- Step 3: the factor is the sum of the diagonal, by expanding the argument at the place `j`. -/
theorem adds_matrix {T : V →ₗ[R] V} {τ : R} (h : Adds n T τ) (c : Basis (Fin n) R V) :
    diagonal c T = τ := by
  rw [adds_unique c h, derived_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have column : T (c j) = ∑ i, LinearMap.toMatrix c c T i j • c i := by
    simp only [LinearMap.toMatrix_apply]
    exact (c.sum_repr (T (c j))).symm
  have expand := (omega c).toMultilinearMap.map_update_sum Finset.univ j
    (fun i => LinearMap.toMatrix c c T i j • c i) c
  rw [← column] at expand
  refine Eq.symm (expand.trans ?_)
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [MultilinearMap.map_update_smul, Function.update_eq_self]
    exact (congrArg _ (omega_basis c)).trans (mul_one _)
  · intro i _ hij
    rw [MultilinearMap.map_update_smul]
    have twice : omega c (Function.update c j (c i)) = 0 :=
      (omega c).map_eq_zero_of_eq _
        (by rw [Function.update_self, Function.update_of_ne hij]) hij
    exact (congrArg _ twice).trans (smul_zero _)

theorem adds_diagonal (b : Basis (Fin n) R V) (T : V →ₗ[R] V) : Adds n T (diagonal b T) := by
  rw [adds_matrix (adds_derived b T) b]
  exact adds_derived b T

/-- Step 4: the entries of the matrix depend linearly on the map. -/
theorem diagonal_linear (c : Basis (Fin n) R V) (S T : V →ₗ[R] V) (r s : R) :
    diagonal c (r • S + s • T) = r * diagonal c S + s * diagonal c T := by
  simp only [diagonal, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- Step 4: the double sum for `S T` is the one for `T S`. -/
theorem diagonal_comm (c : Basis (Fin n) R V) (S T : V →ₗ[R] V) :
    diagonal c (S ∘ₗ T) = diagonal c (T ∘ₗ S) := by
  simp only [diagonal, LinearMap.toMatrix_comp c c c, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- lin.volume.trace.proof. (a) the factor exists and is unique; (b) it is the sum of the diagonal
in every basis; (c) it is linear in the map and the same for `S T` and `T S`; it is `0` for `n = 0`. -/
theorem trace (b : Basis (Fin n) R V) :
    (∀ T : V →ₗ[R] V, ∃! τ : R, ∀ (f : V [⋀^Fin n]→ₗ[R] R) (v : Fin n → V),
      ∑ i, f (Function.update v i (T (v i))) = τ * f v) ∧
    (∀ (T : V →ₗ[R] V) (τ : R), Adds n T τ →
      ∀ c : Basis (Fin n) R V, ∑ j, LinearMap.toMatrix c c T j j = τ) ∧
    (∀ (S T : V →ₗ[R] V) (σ τ r s : R), Adds n S σ → Adds n T τ →
      Adds n (r • S + s • T) (r * σ + s * τ)) ∧
    (∀ (S T : V →ₗ[R] V) (σ τ : R), Adds n (S ∘ₗ T) σ → Adds n (T ∘ₗ S) τ → σ = τ) ∧
    (n = 0 → ∀ (T : V →ₗ[R] V) (τ : R), Adds n T τ → τ = 0) := by
  refine ⟨fun T => ⟨_, adds_derived b T, fun τ h => adds_unique b h⟩,
    fun T τ h c => adds_matrix h c, ?_, ?_, ?_⟩
  · intro S T σ τ r s hS hT
    rw [← adds_matrix hS b, ← adds_matrix hT b, ← diagonal_linear]
    exact adds_diagonal b _
  · intro S T σ τ hST hTS
    rw [← adds_matrix hST b, ← adds_matrix hTS b, diagonal_comm]
  · intro hn T τ h
    subst hn
    rw [← adds_matrix h b]
    exact Finset.sum_empty

end Arche.Lessons.First.L2Volume.Scaling
