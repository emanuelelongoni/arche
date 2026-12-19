import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Modules.FreeCoordinates

noncomputable section

universe u v w t

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {N : Type w} [AddCommGroup N] [Module R N] {I : Type t}

/-- mod.free.basis, finite support. -/
def combination (b : I → M) (c : I →₀ R) : M := c.sum fun i r => r • b i

variable (R) in
/-- mod.free.basis, generation. -/
def Generates (b : I → M) : Prop := ∀ x, ∃ c : I →₀ R, combination b c = x

variable (R) in
/-- mod.free.basis, independence. -/
def Independent (b : I → M) : Prop := ∀ c : I →₀ R, combination b c = 0 → c = 0

variable (R) in
/-- mod.free.basis, basis criterion. -/
def IsBasis (b : I → M) : Prop := Generates R b ∧ Independent R b

/-- mod.free.basis, comparison with the span and independence definitions. -/
theorem isBasis_iff_mathlib (b : I → M) :
    IsBasis R b ↔ LinearIndependent R b ∧ Submodule.span R (Set.range b) = ⊤ := by
  rw [linearIndependent_iff, ← Finsupp.range_linearCombination, LinearMap.range_eq_top]
  exact and_comm

/-- mod.free.coordinates.proof step 1, padding a sum by zeros. -/
theorem padded (b : I → M) (c : I →₀ R) (F : Finset I) (h : c.support ⊆ F) :
    combination b c = ∑ i ∈ F, c i • b i := by
  apply Finset.sum_subset h
  intro i _ hi
  simp only [Finsupp.notMem_support_iff.mp hi, zero_smul]

/-- mod.free.coordinates.proof step 1, distribute on the union of supports. -/
theorem combination_common (b : I → M) (c d : I →₀ R) (r s : R) :
    combination b (r • c + s • d) = r • combination b c + s • combination b d := by
  classical
  let F := c.support ∪ d.support
  have hc : c.support ⊆ F := Finset.subset_union_left
  have hd : d.support ⊆ F := Finset.subset_union_right
  have h : (r • c + s • d).support ⊆ F := by
    intro i hi
    by_contra hn
    apply Finsupp.mem_support_iff.mp hi
    simp [Finsupp.notMem_support_iff.mp (mt (@hc i) hn),
      Finsupp.notMem_support_iff.mp (mt (@hd i) hn)]
  rw [padded b _ F h, padded b c F hc, padded b d F hd, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, add_smul, mul_smul]

/-- mod.free.coordinates.proof step 1, the unit family. -/
theorem combination_unit (b : I → M) (j : I) :
    combination b (Finsupp.single j (1 : R)) = b j := by
  rw [combination, Finsupp.sum_single_index (by simp), one_smul]

/-- mod.free.coordinates via mod.free.coordinates.proof steps 1–5. -/
theorem coordinates (b : I → M) :
    (∀ (c d : I →₀ R) (r s : R), combination b (r • c + s • d) =
      r • combination b c + s • combination b d) ∧
    (∀ j, combination b (Finsupp.single j (1 : R)) = b j) ∧
    (IsBasis R b ↔ ∀ x, ∃! c : I →₀ R, combination b c = x) ∧
    (IsBasis R b → ∀ (x y : M) (r s : R) (c d e : I →₀ R), combination b c = x →
      combination b d = y → combination b e = r • x + s • y → e = r • c + s • d) ∧
    (IsBasis R b → ∀ (j : I) (e : I →₀ R), combination b e = b j →
      e = Finsupp.single j 1) ∧
    (IsEmpty I → (IsBasis R b ↔ ∀ x : M, x = 0)) := by
  have unique (hb : IsBasis R b) (x : M) : ∃! c : I →₀ R, combination b c = x := by
    obtain ⟨c, hc⟩ := hb.1 x
    refine ⟨c, hc, fun d hd => sub_eq_zero.mp (hb.2 _ ?_)⟩
    simpa [sub_eq_add_neg, hc, hd] using combination_common b d c (1 : R) (-1)
  have converse (h : ∀ x, ∃! c : I →₀ R, combination b c = x) : IsBasis R b :=
    ⟨fun x => (h x).exists, fun c hc => (h 0).unique hc (by simp [combination])⟩
  have respect : (IsBasis R b → ∀ (x y : M) (r s : R) (c d e : I →₀ R),
      combination b c = x → combination b d = y → combination b e = r • x + s • y →
      e = r • c + s • d) ∧ (IsBasis R b → ∀ (j : I) (e : I →₀ R),
      combination b e = b j → e = Finsupp.single j 1) := by
    exact ⟨fun hb x y r s c d e hc hd he =>
      (unique hb _).unique he (by rw [combination_common, hc, hd]),
      fun hb j e he => (unique hb _).unique he (combination_unit b j)⟩
  have empty (hi : IsEmpty I) : IsBasis R b ↔ ∀ x : M, x = 0 := by
    have onlyZero (c : I →₀ R) : c = 0 := Finsupp.ext fun i => hi.false i |>.elim
    constructor
    · intro hb x
      obtain ⟨c, hc⟩ := (unique hb x).exists
      rw [← hc, onlyZero c]
      simp [combination]
    · exact fun h => converse fun x => ⟨0, by simp [combination, h x], fun c _ => onlyZero c⟩
  exact ⟨combination_common b, combination_unit b, ⟨unique, converse⟩,
    respect.1, respect.2, empty⟩

variable {b : I → M}

/-- mod.free.coordinates.proof step 2, choose the unique coefficients. -/
def coords (hb : IsBasis R b) (x : M) : I →₀ R :=
  ((coordinates b).2.2.1.mp hb x).choose

/-- mod.free.coordinates.proof step 2, reconstruction. -/
theorem combination_coords (hb : IsBasis R b) (x : M) :
    combination b (coords hb x) = x :=
  ((coordinates b).2.2.1.mp hb x).choose_spec.1

/-- mod.free.coordinates.proof step 2, uniqueness. -/
theorem coords_unique (hb : IsBasis R b) (x : M) (c : I →₀ R)
    (hc : combination b c = x) : c = coords hb x :=
  ((coordinates b).2.2.1.mp hb x).unique hc (combination_coords hb x)

/-- mod.free.coordinates.proof step 4, operations on chosen coordinates. -/
theorem coords_common (hb : IsBasis R b) (x y : M) (r s : R) :
    coords hb (r • x + s • y) = r • coords hb x + s • coords hb y :=
  (coordinates b).2.2.2.1 hb x y r s _ _ _ (combination_coords hb x)
    (combination_coords hb y) (combination_coords hb _)

/-- mod.free.coordinates.proof step 4, coordinates of the basis. -/
theorem coords_basis (hb : IsBasis R b) (j : I) :
    coords hb (b j) = Finsupp.single j 1 :=
  (coordinates b).2.2.2.2.1 hb j _ (combination_coords hb _)

/-- mod.free.extension.proof steps 1–2, substitute the prescribed values. -/
def extend (hb : IsBasis R b) (w : I → N) : M →ₗ[R] N := by
  let f := fun x => combination w (coords hb x)
  have law (x y : M) (r s : R) : f (r • x + s • y) = r • f x + s • f y := by
    unfold f
    rw [coords_common, combination_common]
  exact { toFun := f
          map_add' := fun x y => by simpa using law x y 1 1
          map_smul' := fun r x => by simpa using law x 0 r 0 }

/-- mod.free.extension.proof step 1, evaluation formula. -/
theorem extend_apply (hb : IsBasis R b) (w : I → N) (x : M) :
    extend hb w x = combination w (coords hb x) := rfl

/-- mod.free.extension.proof step 3, prescribed values. -/
theorem extend_basis (hb : IsBasis R b) (w : I → N) (j : I) :
    extend hb w (b j) = w j := by
  rw [extend_apply, coords_basis, combination_unit]

/-- mod.free.extension.proof step 4, push through the sum. -/
theorem map_combination (T : M →ₗ[R] N) (c : I →₀ R) :
    T (combination b c) = combination (T ∘ b) c := by
  simp only [combination, Finsupp.sum, map_sum, map_smul, Function.comp_apply]

/-- mod.free.extension.proof step 4 and closing remark, generation suffices. -/
theorem agree_of_generates (hb : Generates R b) (T T' : M →ₗ[R] N)
    (h : ∀ i, T (b i) = T' (b i)) : T = T' := by
  apply LinearMap.ext
  intro x
  obtain ⟨c, rfl⟩ := hb x
  have he : T ∘ b = T' ∘ b := funext h
  rw [map_combination, map_combination, he]

/-- mod.free.extension via mod.free.extension.proof steps 1–5. -/
theorem extension (hb : IsBasis R b) (w : I → N) :
    ∃ T : M →ₗ[R] N, (∀ i, T (b i) = w i) ∧
      (∀ c : I →₀ R, T (combination b c) = combination w c) ∧
      (∀ T' : M →ₗ[R] N, (∀ i, T' (b i) = w i) → T' = T) ∧
      (IsEmpty I → (∀ x : M, x = 0) ∧ T = 0) ∧
      ((1 : R) = 0 → (∀ x : M, x = 0) ∧ ∀ y : N, y = 0) := by
  refine ⟨extend hb w, extend_basis hb w, ?_, ?_, ?_, ?_⟩
  · intro c
    have he : extend hb w ∘ b = w := funext (extend_basis hb w)
    rw [map_combination, he]
  · exact fun T h => agree_of_generates hb.1 T _ fun i => (h i).trans (extend_basis hb w i).symm
  · intro hi
    have hz := ((coordinates b).2.2.2.2.2 hi).mp hb
    refine ⟨hz, LinearMap.ext fun x => ?_⟩
    rw [hz x, map_zero, map_zero]
  · intro h
    constructor
    · intro x
      calc
        x = (1 : R) • x := (one_smul R x).symm
        _ = 0 := by rw [h, zero_smul]
    · intro y
      calc
        y = (1 : R) • y := (one_smul R y).symm
        _ = 0 := by rw [h, zero_smul]

variable {n m : ℕ}

/-- mod.free.matrix.proof step 1, unit columns. -/
def unitColumn (j : Fin n) : Fin n → R := fun i => if i = j then 1 else 0

/-- mod.free.matrix.proof step 1, evaluate a sum componentwise. -/
theorem component (c : Fin n → R) (i : Fin n) :
    (∑ j, c j • unitColumn j : Fin n → R) i = c i := by
  simp [Finset.sum_apply, unitColumn, mul_ite]

/-- mod.free.matrix.proof step 1, uniqueness gives a basis. -/
theorem standard : IsBasis R (unitColumn : Fin n → Fin n → R) ∧
    ∀ (v : Fin n → R) (c : Fin n →₀ R), combination unitColumn c = v → ∀ j, c j = v j := by
  have formula (c : Fin n →₀ R) : combination unitColumn c = (c : Fin n → R) := by
    rw [padded _ c Finset.univ (Finset.subset_univ _)]
    exact funext (component c)
  have readOff (v : Fin n → R) (c : Fin n →₀ R) (h : combination unitColumn c = v) :
      ∀ j, c j = v j := congrFun ((formula c).symm.trans h)
  refine ⟨(coordinates unitColumn).2.2.1.mpr ?_, readOff⟩
  intro v
  refine ⟨Finsupp.equivFunOnFinite.symm v, ?_, ?_⟩
  · simp [formula]
  · intro c hc
    exact Finsupp.ext fun j => by simpa using readOff v c hc j

/-- mod.free.matrix.proof step 1, expansion by components. -/
theorem expand (v : Fin n → R) : v = ∑ j, v j • unitColumn j :=
  (funext (component v)).symm

/-- mod.free.matrix.proof step 2, coefficients stay on the left. -/
def columnMap (A : Matrix (Fin m) (Fin n) R) : (Fin n → R) →ₗ[R] (Fin m → R) where
  toFun v i := ∑ j, v j * A i j
  map_add' v w := by
    funext i
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r v := by
    funext i
    simp [mul_assoc, Finset.mul_sum]

/-- mod.free.matrix.proof step 2, recover a column. -/
theorem columnMap_unit (A : Matrix (Fin m) (Fin n) R) (j : Fin n) :
    columnMap A (unitColumn j) = fun i => A i j := by
  funext i
  change ∑ k, unitColumn j k * A i k = A i j
  simp [unitColumn, ite_mul]

/-- mod.free.matrix.proof step 3, expand before applying the map. -/
theorem eq_columnMap (T : (Fin n → R) →ₗ[R] (Fin m → R)) :
    T = columnMap (Matrix.of fun i j => T (unitColumn j) i) := by
  apply LinearMap.ext
  intro v
  conv => lhs; rw [expand v, map_sum]
  funext i
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- mod.free.matrix.proof step 3, equality at the unit columns detects entries. -/
theorem columnMap_injective :
    Function.Injective (columnMap (R := R) (m := m) (n := n)) := by
  intro A B h
  apply Matrix.ext
  intro i j
  have he := congrArg (fun T : (Fin n → R) →ₗ[R] (Fin m → R) => T (unitColumn j)) h
  rw [columnMap_unit, columnMap_unit] at he
  exact congrFun he i

/-- mod.free.matrix.proof steps 2–3, prescribed columns determine the map. -/
theorem columns (A : Matrix (Fin m) (Fin n) R) :
    (∀ j, columnMap A (unitColumn j) = fun i => A i j) ∧
    (∀ v i, columnMap A v i = ∑ j, v j * A i j) ∧
    (∀ T : (Fin n → R) →ₗ[R] (Fin m → R),
      (∀ j, T (unitColumn j) = fun i => A i j) → T = columnMap A) := by
  refine ⟨columnMap_unit A, fun _ _ => rfl, ?_⟩
  intro T h
  have he : (Matrix.of fun i j => T (unitColumn j) i) = A :=
    Matrix.ext fun i j => congrFun (h j) i
  exact (eq_columnMap T).trans (congrArg columnMap he)

/-- mod.free.matrix.proof step 3, the unique representing matrix. -/
theorem representation (T : (Fin n → R) →ₗ[R] (Fin m → R)) :
    (T = columnMap (Matrix.of fun i j => T (unitColumn j) i)) ∧
    ∃! A : Matrix (Fin m) (Fin n) R, columnMap A = T := by
  exact ⟨eq_columnMap T, _, (eq_columnMap T).symm,
    fun _ h => columnMap_injective (h.trans (eq_columnMap T))⟩

/-- mod.free.matrix.proof step 4, commute each term and transport step 3. -/
theorem products (comm : ∀ a b : R, a * b = b * a) :
    (∀ (A : Matrix (Fin m) (Fin n) R) (v : Fin n → R), columnMap A v = A.mulVec v) ∧
    (∀ A : Matrix (Fin m) (Fin n) R, IsLinearMap R A.mulVec) ∧
    (∀ T : (Fin n → R) →ₗ[R] (Fin m → R),
      ∃! A : Matrix (Fin m) (Fin n) R, ∀ v, T v = A.mulVec v) := by
  have swap (A : Matrix (Fin m) (Fin n) R) (v : Fin n → R) :
      columnMap A v = A.mulVec v := by
    funext i
    exact Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => comm (v j) (A i j)
  refine ⟨swap, ?_, ?_⟩
  · intro A
    rw [← show ⇑(columnMap A) = A.mulVec from funext (swap A)]
    exact ⟨map_add _, map_smul _⟩
  · intro T
    obtain ⟨A, ha, hu⟩ := (representation T).2
    refine ⟨A, fun v => by rw [← ha, swap], ?_⟩
    intro B h
    apply hu
    exact LinearMap.ext fun v => (swap B v).trans (h v).symm

/-- mod.free.matrix.proof step 4, usual commutative-ring formulation. -/
theorem matrix_product {R : Type u} [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (v : Fin n → R) : columnMap A v = A.mulVec v :=
  (products mul_comm).1 A v

/-- mod.free.matrix.proof step 5, test homogeneity at the one-entry column. -/
theorem commutative_of_linear
    (h : ∀ A : Matrix (Fin 1) (Fin 1) R, IsLinearMap R A.mulVec) :
    ∀ a r : R, a * r = r * a := by
  intro a r
  let A : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ => a
  have he := congrFun ((h A).map_smul r (fun _ => 1)) 0
  simpa [A, Matrix.mulVec, dotProduct] using he

/-- mod.free.matrix.proof step 6, empty matrices and their represented maps. -/
theorem degenerate (h : n = 0 ∨ m = 0) :
    (∃! _A : Matrix (Fin m) (Fin n) R, True) ∧
    ∀ T : (Fin n → R) →ₗ[R] (Fin m → R), T = 0 := by
  have empty (A B : Matrix (Fin m) (Fin n) R) : A = B := by
    apply Matrix.ext
    intro i j
    rcases h with rfl | rfl
    · exact Fin.elim0 j
    · exact Fin.elim0 i
  refine ⟨⟨0, trivial, fun A _ => empty A 0⟩, ?_⟩
  intro T
  obtain ⟨A, ha⟩ := (representation T).2.exists
  obtain ⟨B, hb⟩ := (representation (0 : (Fin n → R) →ₗ[R] (Fin m → R))).2.exists
  exact ha.symm.trans ((congrArg columnMap (empty A B)).trans hb)

/-- mod.free.matrix via mod.free.matrix.proof steps 1–6, for the same ring throughout. -/
theorem matrices (R : Type u) [Ring R] :
    (∀ n : ℕ, IsBasis R (unitColumn : Fin n → Fin n → R) ∧
      ∀ (v : Fin n → R) (c : Fin n →₀ R), combination unitColumn c = v → ∀ j, c j = v j) ∧
    (∀ n m : ℕ, ∀ A : Matrix (Fin m) (Fin n) R,
      (∀ j, columnMap A (unitColumn j) = fun i => A i j) ∧
      (∀ v i, columnMap A v i = ∑ j, v j * A i j) ∧
      (∀ T : (Fin n → R) →ₗ[R] (Fin m → R),
        (∀ j, T (unitColumn j) = fun i => A i j) → T = columnMap A)) ∧
    (∀ n m : ℕ, ∀ T : (Fin n → R) →ₗ[R] (Fin m → R),
      (T = columnMap (Matrix.of fun i j => T (unitColumn j) i)) ∧
      ∃! A : Matrix (Fin m) (Fin n) R, columnMap A = T) ∧
    ((∀ a b : R, a * b = b * a) → ∀ n m : ℕ,
      (∀ (A : Matrix (Fin m) (Fin n) R) (v : Fin n → R), columnMap A v = A.mulVec v) ∧
      (∀ A : Matrix (Fin m) (Fin n) R, IsLinearMap R A.mulVec) ∧
      (∀ T : (Fin n → R) →ₗ[R] (Fin m → R),
        ∃! A : Matrix (Fin m) (Fin n) R, ∀ v, T v = A.mulVec v)) ∧
    ((∀ A : Matrix (Fin 1) (Fin 1) R, IsLinearMap R A.mulVec) → ∀ a r : R, a * r = r * a) ∧
    (∀ n m : ℕ, n = 0 ∨ m = 0 → (∃! _A : Matrix (Fin m) (Fin n) R, True) ∧
      ∀ T : (Fin n → R) →ₗ[R] (Fin m → R), T = 0) :=
  ⟨fun _ => standard, fun _ _ => columns, fun _ _ => representation,
    fun comm _ _ => products comm, commutative_of_linear, fun _ _ => degenerate⟩

end

end Arche.Lessons.Modules.FreeCoordinates
