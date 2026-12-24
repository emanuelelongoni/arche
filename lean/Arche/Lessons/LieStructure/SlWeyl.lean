import Arche.Lessons.LieStructure.SlModel
import Arche.Lessons.LieStructure.SchurQuotient

/-! `ring.lie-structure.weyl-character.proof`, step 7: the Weyl group of `𝔰𝔩_n` permutes the `ε_i`,
the alternating sums are determinants, and the character is the Schur polynomial. -/
namespace Arche.Lessons.LieStructure.SlWeyl
open Module LieAlgebra LieAlgebra.SpecialLinear LieAlgebras.Semisimple Shared Toral RootSpaces Roots
  Base Weights CasimirValue Pieces Reflections FormalSums Alternating CharacterFormula SlModel
attribute [local instance 100] LieRing.ofAssociativeRing
universe w
variable {n : ℕ}

/-- A permutation of the diagonal entries. -/
def moveH (σ : Equiv.Perm (Fin n)) : Hd n ≃ₗ[ℂ] Hd n where
  toFun h := ⟨⟨h.1.1.submatrix σ σ, by
    change ∑ i, h.1.1 (σ i) (σ i) = 0
    rw [Equiv.sum_comp σ fun i => h.1.1 i i]; exact sl_trace h.1⟩,
    fun i j q => h.2 _ _ (σ.injective.ne q)⟩
  invFun h := ⟨⟨h.1.1.submatrix σ.symm σ.symm, by
    change ∑ i, h.1.1 (σ.symm i) (σ.symm i) = 0
    rw [Equiv.sum_comp σ.symm fun i => h.1.1 i i]; exact sl_trace h.1⟩,
    fun i j q => h.2 _ _ (σ.symm.injective.ne q)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv h := Subtype.ext (Subtype.ext (Matrix.ext fun i j => by simp))
  right_inv h := Subtype.ext (Subtype.ext (Matrix.ext fun i j => by simp))

/-- The permutation `σ` as a map of the linear functions on `H`. -/
def perm (σ : Equiv.Perm (Fin n)) : Dual ℂ (Hd n) ≃ₗ[ℂ] Dual ℂ (Hd n) := (moveH σ).dualMap

lemma perm_ε (σ : Equiv.Perm (Fin n)) (i : Fin n) : perm σ (ε i) = ε (σ i) := rfl

lemma ext_ε {u v : Dual ℂ (Hd n) ≃ₗ[ℂ] Dual ℂ (Hd n)} (h : ∀ i, u (ε i) = v (ε i)) : u = v := by
  refine LinearEquiv.ext fun x => ?_
  have hx : x ∈ Submodule.span ℂ (Set.range (al n)) := by rw [(isBase isSimple).span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; rw [al, map_sub, map_sub, h, h]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

/-- Permutations act as a group. -/
def permHom : Equiv.Perm (Fin n) →* (Dual ℂ (Hd n) ≃ₗ[ℂ] Dual ℂ (Hd n)) where
  toFun := perm
  map_one' := ext_ε fun _ => rfl
  map_mul' _ _ := ext_ε fun _ => rfl

/-- The reflection in `ε_i - ε_j` exchanges `ε_i` and `ε_j`. -/
lemma s_swap {i j : Fin n} (h : i ≠ j) :
    s noSolvable maxToral (ε i - ε j) = perm (Equiv.swap i j) := by
  refine ext_ε fun k => ?_
  rw [s_apply, cow_eq h, ε_T, perm_ε]
  by_cases h1 : k = i
  · subst h1; rw [Equiv.swap_apply_left, if_pos rfl, if_neg h.symm]; module
  · by_cases h2 : k = j
    · subst h2; rw [Equiv.swap_apply_right, if_pos rfl, if_neg h]; module
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, if_neg (Ne.symm h1), if_neg (Ne.symm h2)]; module

/-- `W` consists of the permutations of the `ε_i`. -/
theorem weyl_range : weyl (H := Hd n) noSolvable maxToral = (permHom (n := n)).range := by
  rw [MonoidHom.range_eq_map, ← Equiv.Perm.closure_isSwap, MonoidHom.map_closure, weyl]
  congr 1
  ext u
  rw [roots_eq]
  constructor
  · rintro ⟨_, ⟨i, j, h, rfl⟩, rfl⟩
    exact ⟨Equiv.swap i j, ⟨i, j, h, rfl⟩, (s_swap h).symm⟩
  · rintro ⟨_, ⟨i, j, h, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, j, h, rfl⟩, s_swap h⟩

lemma ε_injective : Function.Injective (ε (n := n)) := fun i j q => by
  by_contra h
  exact ε_ne h (sub_eq_zero.mpr q)

lemma perm_injective : Function.Injective (permHom (n := n)) := fun σ τ q => Equiv.ext fun i => by
  have := congrArg (fun u : Dual ℂ (Hd n) ≃ₗ[ℂ] Dual ℂ (Hd n) => u (ε i)) q
  exact ε_injective this

/-- The determinant is the sign of the permutation. -/
lemma sgn_perm (σ : Equiv.Perm (Fin n)) : sgn (perm σ) = (Equiv.Perm.sign σ : ℤ) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => rw [show perm (1 : Equiv.Perm (Fin n)) = 1 from permHom.map_one, sgn_one]; simp
  | swap_mul f i j h ih =>
    rw [show perm (Equiv.swap i j * f) = perm (Equiv.swap i j) * perm f from permHom.map_mul _ _,
      sgn_mul, ih, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h]
    have : sgn (perm (Equiv.swap i j)) = -1 := by
      rw [← s_swap h]
      have e : (s noSolvable maxToral (ε i - ε j) : Dual ℂ (Hd n) →ₗ[ℂ] Dual ℂ (Hd n)) =
          LinearMap.transvection (Module.Dual.eval ℂ (Hd n) (T i j)) (-(ε i - ε j)) := by
        refine LinearMap.ext fun x => ?_
        change s noSolvable maxToral (ε i - ε j) x = _
        rw [s_apply, cow_eq h, LinearMap.transvection.apply, Module.Dual.eval_apply]; module
      rw [sgn, e, LinearMap.transvection.det, map_neg, Module.Dual.eval_apply, LinearMap.sub_apply,
        ε_T, ε_T, if_pos rfl, if_pos rfl, if_neg h, if_neg h.symm]
      norm_num
    rw [this]; simp

lemma ex_sum (c : Fin n → ℕ) (f : Fin n → Dual ℂ (Hd n)) :
    ex (∑ j, (c j : ℂ) • f j) = ∏ j, ex (f j) ^ c j := by
  classical
  have key (S : Finset (Fin n)) : ex (∑ j ∈ S, (c j : ℂ) • f j) = ∏ j ∈ S, ex (f j) ^ c j := by
    induction S using Finset.induction_on with
    | empty => rfl
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, ← ex_mul, ih, Nat.cast_smul_eq_nsmul]
      congr 1
      rw [ex, AddMonoidAlgebra.single_pow, one_pow]
  exact key _

/-- The alternating sum for `∑ c_j ε_j` is `det(x_i^(c_j))`. -/
theorem alt_det (c : Fin n → ℕ) : alt noSolvable maxToral (∑ j, (c j : ℂ) • ε j) =
    (Matrix.of fun i j : Fin n => ex (ε i) ^ c j).det := by
  classical
  let θ : Equiv.Perm (Fin n) ≃ weyl (H := Hd n) noSolvable maxToral :=
    (permHom.ofInjective perm_injective).toEquiv.trans
      (MulEquiv.subgroupCongr weyl_range.symm).toEquiv
  have hθ (σ) : (θ σ).1 = perm σ := rfl
  rw [alt, ← finsum_comp_equiv θ, finsum_eq_sum_of_fintype, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hθ, sgn_perm, map_sum]
  simp only [map_smul, perm_ε, Matrix.of_apply]
  rw [ex_sum c fun j => ε (σ j), Units.smul_def, Int.cast_smul_eq_zsmul]

/-- `x_1 ⋯ x_n = 1`. -/
lemma prod_x : ∏ i : Fin n, ex (ε i) = 1 := by
  have := ex_sum (fun _ => 1) (ε (n := n))
  simp only [Nat.cast_one, one_smul, pow_one, ε_sum] at this
  exact this.symm

lemma at_T (c : Fin n → ℕ) (i j : Fin n) : (∑ k, (c k : ℂ) • ε k) (T i j) = c i - c j := by
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, ε_T, smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma cow_al (k : Fin (n - 1)) : cow noSolvable maxToral (al n k) =
    T (⟨k, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ := cow_eq (by simp [Fin.ext_iff])

/-- The dominant weights are `∑ λ_i ε_i` with integers `λ_1 ≥ ⋯ ≥ λ_n = 0`, and the `λ_i` are
determined by the weight. -/
theorem dominant_iff (n0 : 0 < n) (l : Dual ℂ (Hd n)) :
    (∀ k, ∃ m : ℕ, l (cow noSolvable maxToral (al n k)) = m) ↔
      ∃! lam : Fin n → ℕ, Antitone lam ∧ lam ⟨n - 1, by omega⟩ = 0 ∧ l = ∑ i, (lam i : ℂ) • ε i := by
  classical
  constructor
  · intro h
    choose m hm using h
    let lam : Fin n → ℕ := fun i =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => (i : ℕ) ≤ (k : ℕ)), m k
    refine ⟨lam, ⟨fun i j ij => ?_, ?_, ?_⟩, ?_⟩
    · refine Finset.sum_le_sum_of_subset fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact (Fin.le_def.mp ij).trans hk
    · refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have := k.2; omega
    · refine ext_cow noSolvable maxToral (isBase isSimple) fun k => ?_
      rw [hm, cow_al, at_T]
      have : lam ⟨k, by omega⟩ = m k + lam ⟨k + 1, by omega⟩ := by
        simp only [lam]
        rw [show (Finset.univ.filter fun j : Fin (n - 1) => (k : ℕ) ≤ j) =
          insert k (Finset.univ.filter fun j : Fin (n - 1) => (k : ℕ) + 1 ≤ j) from by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega, Finset.sum_insert (by simp)]
      rw [this]; push_cast; ring
    · rintro lam' ⟨-, h0, h⟩
      have e : ∑ i, (lam' i : ℂ) • ε i = ∑ i, (lam i : ℂ) • ε i := by
        rw [← h]
        refine ext_cow noSolvable maxToral (isBase isSimple) fun k => ?_
        rw [hm, cow_al, at_T]
        have : lam ⟨k, by omega⟩ = m k + lam ⟨k + 1, by omega⟩ := by
          simp only [lam]
          rw [show (Finset.univ.filter fun j : Fin (n - 1) => (k : ℕ) ≤ j) =
            insert k (Finset.univ.filter fun j : Fin (n - 1) => (k : ℕ) + 1 ≤ j) from by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]; omega, Finset.sum_insert (by simp)]
        rw [this]; push_cast; ring
      funext i
      have := congrArg (fun x : Dual ℂ (Hd n) => x (T i ⟨n - 1, by omega⟩)) e
      simp only [at_T] at this
      have z : lam ⟨n - 1, by omega⟩ = 0 := Finset.sum_eq_zero fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have := k.2; omega
      rw [h0, z] at this
      simpa using this
  · rintro ⟨lam, ⟨anti, -, rfl⟩, -⟩ k
    refine ⟨lam ⟨k, by omega⟩ - lam ⟨k + 1, by omega⟩, ?_⟩
    rw [cow_al, at_T, Nat.cast_sub (anti (Fin.le_def.mpr (Nat.le_succ _)))]

/-- The diagram with the rows `λ_i`. -/
lemma exists_diagram (lam : Fin n → ℕ) (anti : Antitone lam) :
    ∃ μ : YoungDiagram, μ.colLen 0 ≤ n ∧ ∀ i : Fin n, μ.rowLen i = lam i := by
  refine ⟨YoungDiagram.ofRowLens (List.ofFn lam) (List.sortedGE_ofFn_iff.mpr anti), ?_, fun i => ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨h, -⟩ := YoungDiagram.mem_ofRowLens.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)
    simp at h
  · have := YoungDiagram.rowLen_ofRowLens (hw := List.sortedGE_ofFn_iff.mpr anti)
      (⟨i, by simp⟩ : Fin (List.ofFn lam).length)
    simpa using this

/-- Step 7: the character is the quotient of the determinants and the Schur polynomial. -/
theorem schur {V : Type w} [AddCommGroup V] [Module ℂ V] [LieRingModule (Sl n) V]
    [LieModule ℂ (Sl n) V] [LieModule.IsIrreducible ℂ (Sl n) V] [FiniteDimensional ℂ V] {v : V}
    {lam : Fin n → ℕ} (hv : IsHighest (Pos n) v (∑ i, (lam i : ℂ) • ε i)) (μ : YoungDiagram)
    (col : μ.colLen 0 ≤ n) (row : ∀ i : Fin n, μ.rowLen i = lam i) :
    (Matrix.of fun i j : Fin n => ex (ε i) ^ (n - 1 - j : ℕ)).det ≠ 0 ∧
    character (Hd n) V * (Matrix.of fun i j : Fin n => ex (ε i) ^ (n - 1 - j : ℕ)).det =
      (Matrix.of fun i j : Fin n => ex (ε i) ^ (lam j + (n - 1 - j))).det ∧
    character (Hd n) V = MvPolynomial.aeval (fun i => ex (ε i)) (TauCeti.diagramSchurPoly n ℂ μ) ∧
    ∀ ν, finrank ℂ (wt (Hd n) V ν) =
      Nat.card {Y : TauCeti.BoundedSSYT n μ // ∑ i, (Y.weight i : ℂ) • ε i = ν} := by
  classical
  have d0 : (Matrix.of fun i j : Fin n => ex (ε i) ^ (n - 1 - j : ℕ)).det = D (Pos n) := by
    rw [← alt_det, ← denominator isSimple (hL := noSolvable) (hH := maxToral), rho_eq]
  have ne : D (Pos n) ≠ 0 := fun z => by
    have := verma maxToral (isBase isSimple) (0 : Dual ℂ (Hd n))
    rw [z, map_zero, LinearMap.zero_apply] at this
    have := congrFun this (0 + rho (Pos n))
    simp at this
  have q : character (Hd n) V * (Matrix.of fun i j : Fin n => ex (ε i) ^ (n - 1 - j : ℕ)).det =
      (Matrix.of fun i j : Fin n => ex (ε i) ^ (lam j + (n - 1 - j))).det := by
    rw [d0, product isSimple hv, ← alt_det, rho_eq, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; rw [add_smul]
  have ch : character (Hd n) V =
      MvPolynomial.aeval (fun i => ex (ε i)) (TauCeti.diagramSchurPoly n ℂ μ) := by
    have b := congrArg (MvPolynomial.aeval (fun i => ex (ε (n := n) i))) (SchurQuotient.bialternant μ col)
    rw [map_mul, AlgHom.map_det, AlgHom.map_det] at b
    have m (c : Fin n → ℕ) : (MvPolynomial.aeval (R := ℂ) (fun i => ex (ε (n := n) i))).mapMatrix
        (Matrix.of fun i j : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ c j) =
          Matrix.of fun i j : Fin n => ex (ε i) ^ c j := by
      ext1 i j; simp
    rw [m fun j => n - 1 - j, m fun j => μ.rowLen j + (n - 1 - j)] at b
    simp only [row] at b
    rw [← q] at b
    exact (mul_right_cancel₀ (by rw [d0]; exact ne) b).symm
  refine ⟨by rw [d0]; exact ne, q, ch, fun ν => ?_⟩
  have := character_coeff (Hd n) V maxToral ν
  rw [ch, TauCeti.diagramSchurPoly_eq_sum, map_sum] at this
  have mon (Y : TauCeti.BoundedSSYT n μ) : MvPolynomial.aeval (fun i => ex (ε (n := n) i))
      (MvPolynomial.monomial Y.weight (1 : ℂ)) = ex (∑ i, (Y.weight i : ℂ) • ε i) := by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul, ex_sum,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [mon] at this
  have c : (∑ Y : TauCeti.BoundedSSYT n μ, ex (∑ i, (Y.weight i : ℂ) • ε i)).coeff ν =
      (Nat.card {Y : TauCeti.BoundedSSYT n μ // ∑ i, (Y.weight i : ℂ) • ε i = ν} : ℂ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [Finsupp.single_apply, eq_comm]
  rw [c] at this
  exact_mod_cast this.symm

end Arche.Lessons.LieStructure.SlWeyl
