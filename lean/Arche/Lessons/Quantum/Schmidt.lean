import Arche.Lessons.Quantum.Shared
import Arche.Lessons.SingularValues.Existence

/-! ana.quantum.schmidt.proof. -/

open Matrix
open scoped Kronecker ComplexOrder
open Arche.Lessons.Quantum.Shared

noncomputable section
namespace Arche.Lessons.Quantum.Schmidt

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `Ψ = ∑ σ_i u_i ⊗ v_i` as in part (a). -/
structure Decomposition (Ψ : ι × κ → ℂ) {r : ℕ} (σ : Fin r → ℝ) (u : Fin r → ι → ℂ)
    (v : Fin r → κ → ℂ) : Prop where
  anti : Antitone σ
  pos : ∀ i, 0 < σ i
  sq : ∑ i, σ i ^ 2 = 1
  onu : Orthonormal u
  onv : Orthonormal v
  eq : Ψ = ∑ i, (σ i : ℂ) • tmul (u i) (v i)

theorem dot_inner {n : Type*} [Fintype n] (x y : EuclideanSpace ℂ n) :
    star (x : n → ℂ) ⬝ᵥ (y : n → ℂ) = inner ℂ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

theorem tmul_orthonormal {J : Type*} [DecidableEq J] {u : J → ι → ℂ} {v : J → κ → ℂ}
    (hu : Orthonormal u) (hv : Orthonormal v) : Orthonormal fun i => tmul (u i) (v i) := by
  intro i j
  rw [dot_tmul, hu, hv]
  split <;> simp

/-- The length of `∑ σ_i u_i ⊗ v_i`. -/
theorem length {J : Type*} [Fintype J] [DecidableEq J] {u : J → ι → ℂ} {v : J → κ → ℂ}
    (hu : Orthonormal u) (hv : Orthonormal v) (σ : J → ℝ) :
    star (∑ i, (σ i : ℂ) • tmul (u i) (v i)) ⬝ᵥ (∑ i, (σ i : ℂ) • tmul (u i) (v i)) =
      ((∑ i, σ i ^ 2 : ℝ) : ℂ) := by
  rw [dot_sum (tmul_orthonormal hu hv)]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by
    rw [Complex.star_def, Complex.conj_ofReal, sq]

/-- Step 1, part (a). The singular value decomposition of the matrix of coordinates. -/
theorem partA {Ψ : ι × κ → ℂ} (h : IsUnitVec Ψ) :
    ∃ (r : ℕ) (σ : Fin r → ℝ) (u : Fin r → ι → ℂ) (v : Fin r → κ → ℂ), Decomposition Ψ σ u v := by
  classical
  let A : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ ι :=
    Matrix.toEuclideanLin (of fun j k => Ψ (j, k))
  obtain ⟨d, -⟩ := SingularValues.Existence.spectral A (finrank_euclideanSpace)
    (finrank_euclideanSpace)
  let S : Finset (Fin (Fintype.card κ)) := Finset.univ.filter fun i => d.σ i ≠ 0
  let g : Fin S.card ↪o Fin (Fintype.card κ) := S.orderEmbOfFin rfl
  have gS (i) : d.σ (g i) ≠ 0 := (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl i)).2
  have lt (i) : (g i).val < Fintype.card ι := by
    by_contra n
    exact gS i (d.tail _ (not_lt.mp n)).1
  let u : Fin S.card → ι → ℂ := fun i => d.u ⟨(g i).val, lt i⟩
  let v : Fin S.card → κ → ℂ := fun i => star (d.v (g i) : κ → ℂ)
  have onu : Orthonormal u := by
    intro i j
    rw [dot_inner, orthonormal_iff_ite.mp d.u.orthonormal]
    refine if_congr ?_ rfl rfl
    rw [Fin.mk.injEq, Fin.val_inj, g.injective.eq_iff]
  have onv : Orthonormal v := by
    intro i j
    rw [star_star, ← dotProduct_comm, dot_inner, orthonormal_iff_ite.mp d.v.orthonormal]
    refine if_congr ?_ rfl rfl
    rw [g.injective.eq_iff, eq_comm]
  have eq : Ψ = ∑ i, (d.σ (g i) : ℂ) • tmul (u i) (v i) := by
    ext ⟨j, k⟩
    have col : Ψ (j, k) = A (EuclideanSpace.single k 1) j := by
      simp [A, Matrix.toLpLin_apply]
    have ex : A (EuclideanSpace.single k 1) =
        ∑ i, inner ℂ (d.v i) (EuclideanSpace.single k (1 : ℂ)) • A (d.v i) := by
      conv_lhs => rw [← d.v.sum_repr (EuclideanSpace.single k 1), map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, d.v.repr_apply_apply]
    have only : ∑ i, inner ℂ (d.v i) (EuclideanSpace.single k (1 : ℂ)) • A (d.v i) =
        ∑ i, inner ℂ (d.v (g i)) (EuclideanSpace.single k (1 : ℂ)) • A (d.v (g i)) := by
      have m : Finset.univ.map g.toEmbedding = S := S.map_orderEmbOfFin_univ rfl
      have t : ∑ i, inner ℂ (d.v (g i)) (EuclideanSpace.single k (1 : ℂ)) • A (d.v (g i)) =
          ∑ i ∈ S, inner ℂ (d.v i) (EuclideanSpace.single k (1 : ℂ)) • A (d.v i) :=
        (Finset.sum_map Finset.univ g.toEmbedding fun i =>
          inner ℂ (d.v i) (EuclideanSpace.single k (1 : ℂ)) • A (d.v i)).symm.trans
            (Finset.sum_congr m fun _ _ => rfl)
      rw [t]
      refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
      · intro i _ hi
        have z : d.σ i = 0 := by simpa [S] using hi
        have : A (d.v i) = 0 := by
          by_cases l : i.val < Fintype.card ι
          · rw [d.eqn i ⟨i.val, l⟩ rfl, z]; simp
          · exact (d.tail i (not_lt.mp l)).2
        rw [this, smul_zero]
    rw [col, ex, only, Finset.sum_apply]
    have ap (f : Fin S.card → EuclideanSpace ℂ ι) : (∑ i, f i) j = ∑ i, f i j := by simp
    rw [ap]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [d.eqn (g i) ⟨(g i).val, lt i⟩ rfl]
    rw [EuclideanSpace.inner_single_right]
    simp [tmul, u, v]
    ring
  refine ⟨S.card, fun i => d.σ (g i), u, v, fun i j hij => d.anti (g.monotone hij),
    fun i => lt_of_le_of_ne (d.nn _) (gS i).symm, ?_, onu, onv, eq⟩
  have l := length onu onv fun i => d.σ (g i)
  rw [← eq] at l
  exact Complex.ofReal_injective (l.symm.trans (h.trans Complex.ofReal_one.symm))

/-! Step 2, part (b). -/

/-- The eigenvalues different from 0 of `∑ p_i u_i u_i*`, with multiplicity, are the `p_i ≠ 0`. -/
theorem nonzero_eigenvalues [DecidableEq ι] {r : ℕ} {u : Fin r → ι → ℂ} (hu : Orthonormal u)
    (p : Fin r → ℂ) (hp : ∀ i, p i ≠ 0) :
    (∑ i, p i • ketbra (u i)).charpoly.roots.filter (· ≠ 0) = Finset.univ.val.map p := by
  have e : ∑ i, p i • ketbra (u i) = columns u * (diagonal p * (columns u)ᴴ) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diagonal_mul, Matrix.smul_apply, ketbra_apply, smul_eq_mul, conjTranspose_apply]
    simp only [columns, Matrix.of_apply]
    ring
  have c := charpoly_mul_comm' (columns u) (diagonal p * (columns u)ᴴ)
  rw [← e, Matrix.mul_assoc, columns_gram hu, mul_one, charpoly_diagonal] at c
  have c' := congrArg (fun q => q.roots.filter (· ≠ 0)) c
  have ne : (∏ i, (Polynomial.X - Polynomial.C (p i))) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _).ne_zero
  have rt : (∏ i, (Polynomial.X - Polynomial.C (p i))).roots = Finset.univ.val.map p := by
    have := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map p)
    rwa [Multiset.map_map] at this
  have pw (n : ℕ) : (Polynomial.X ^ n : Polynomial ℂ) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have zero (n : ℕ) : (n • ({0} : Multiset ℂ)).filter (· ≠ 0) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha
    simpa using (Multiset.mem_of_mem_nsmul ha)
  rw [Polynomial.roots_mul (mul_ne_zero (pw _) (charpoly_monic _).ne_zero),
    Polynomial.roots_mul (mul_ne_zero (pw _) ne), Polynomial.roots_X_pow, Polynomial.roots_X_pow,
    Multiset.filter_add, Multiset.filter_add, zero, zero, zero_add, zero_add,
    rt] at c'
  rw [c', Multiset.filter_eq_self]
  intro a ha
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp ha
  exact hp i

variable {Ψ : ι × κ → ℂ} {r r' : ℕ} {σ : Fin r → ℝ} {u : Fin r → ι → ℂ} {v : Fin r → κ → ℂ}
  {σ' : Fin r' → ℝ} {u' : Fin r' → ι → ℂ} {v' : Fin r' → κ → ℂ}

/-- `tr₂ ΨΨ* = ∑ σ_i² u_i u_i*`, and similarly for the second part. -/
theorem parts (d : Decomposition Ψ σ u v) :
    ptr2 (ketbra Ψ) = ∑ i, ((σ i ^ 2 : ℝ) : ℂ) • ketbra (u i) ∧
    ptr1 (ketbra Ψ) = ∑ i, ((σ i ^ 2 : ℝ) : ℂ) • ketbra (v i) := by
  rw [d.eq]
  exact ⟨ptr2_ketbra_sum σ u v d.onv, ptr1_ketbra_sum σ u v d.onu⟩

theorem sum_state {J : Type*} [Fintype J] {w : J → ι → ℂ} (hw : ∀ i, IsUnitVec (w i)) {c : J → ℝ}
    (h : ∑ i, c i ^ 2 = 1) : IsState (∑ i, ((c i ^ 2 : ℝ) : ℂ) • ketbra (w i)) := by
  constructor
  · exact posSemidef_sum _ fun i _ =>
      (ketbra_state (hw i)).pos.smul (Complex.zero_le_real.mpr (sq_nonneg _))
  · rw [trace_sum]
    simp only [trace_smul, (ketbra_state (hw _)).tr, smul_eq_mul, mul_one]
    rw [← Complex.ofReal_sum, h, Complex.ofReal_one]

/-- `r` and the `σ_i` are determined by `Ψ`. -/
theorem determined (d : Decomposition Ψ σ u v) (d' : Decomposition Ψ σ' u' v') :
    ∃ h : r = r', ∀ i, σ i = σ' (Fin.cast h i) := by
  classical
  have ev {r : ℕ} {σ : Fin r → ℝ} {u : Fin r → ι → ℂ} {v : Fin r → κ → ℂ}
      (d : Decomposition Ψ σ u v) :
      (ptr2 (ketbra Ψ)).charpoly.roots.filter (· ≠ 0) =
        (Finset.univ.val.map σ).map fun x : ℝ => ((x ^ 2 : ℝ) : ℂ) := by
    rw [(parts d).1, nonzero_eigenvalues d.onu _ fun i =>
      Complex.ofReal_ne_zero.mpr (pow_pos (d.pos i) 2).ne', Multiset.map_map]
    rfl
  have back {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ i, 0 < σ i) :
      ((Finset.univ.val.map σ).map fun x : ℝ => ((x ^ 2 : ℝ) : ℂ)).map (fun z => √z.re) =
        Finset.univ.val.map σ := by
    rw [Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp, Complex.ofReal_re]
    exact Real.sqrt_sq (hσ i).le
  have m : Finset.univ.val.map σ = Finset.univ.val.map σ' := by
    rw [← back d.pos, ← back d'.pos, ← ev d, ← ev d']
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at m
  have l := m.eq_of_sortedGE d.anti.sortedGE_ofFn d'.anti.sortedGE_ofFn
  have hr : r = r' := by simpa using congrArg List.length l
  subst hr
  exact ⟨rfl, fun i => congrFun (List.ofFn_injective l) i⟩

/-- A unit vector that is a product is the product of two unit vectors. -/
theorem unit_factors {a : ι → ℂ} {b : κ → ℂ} (h : IsUnitVec (tmul a b)) :
    ∃ (a' : ι → ℂ) (b' : κ → ℂ), IsUnitVec a' ∧ IsUnitVec b' ∧ tmul a b = tmul a' b' := by
  have h' : (star a ⬝ᵥ a) * (star b ⬝ᵥ b) = 1 := by rw [← dot_tmul]; exact h
  have na := dotProduct_star_self_nonneg a
  obtain ⟨α, hα⟩ : ∃ α : ℝ, star a ⬝ᵥ a = α := ⟨(star a ⬝ᵥ a).re, by
    have := (Complex.le_def.mp na).2
    exact Complex.ext rfl this.symm⟩
  have α0 : 0 ≤ α := by rw [hα] at na; exact Complex.zero_le_real.mp na
  have αn : α ≠ 0 := by
    rintro rfl
    rw [hα] at h'
    simp at h'
  have s : ((√α : ℝ) : ℂ) * ((√α : ℝ) : ℂ) = α := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt α0]
  have sn : ((√α : ℝ) : ℂ) ≠ 0 := by
    intro z
    rw [z, zero_mul] at s
    exact αn (Complex.ofReal_eq_zero.mp s.symm)
  have αc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr αn
  refine ⟨((√α : ℝ) : ℂ)⁻¹ • a, ((√α : ℝ) : ℂ) • b, ?_, ?_, ?_⟩
  · rw [IsUnitVec, dot_smul_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, s,
      hα, inv_mul_cancel₀ αc]
  · rw [IsUnitVec, dot_smul_smul, Complex.star_def, Complex.conj_ofReal, s, ← hα, h']
  · ext p
    simp only [tmul, Pi.smul_apply, smul_eq_mul]
    field_simp

/-- `Ψ` is a product exactly if `r = 1`. -/
theorem product_iff (d : Decomposition Ψ σ u v) :
    (∃ a b, Ψ = tmul a b) ↔ r = 1 := by
  constructor
  · rintro ⟨a, b, e⟩
    have hΨ : IsUnitVec Ψ := by
      have := length d.onu d.onv σ
      rw [← d.eq, d.sq, Complex.ofReal_one] at this
      exact this
    rw [e] at hΨ
    obtain ⟨a', b', ha, hb, e'⟩ := unit_factors hΨ
    have one : Decomposition Ψ (fun _ : Fin 1 => (1 : ℝ)) (fun _ => a') (fun _ => b') :=
      ⟨antitone_const, fun _ => one_pos, by simp, fun i j => by
        rw [Subsingleton.elim i j]; exact ha.trans (by simp), fun i j => by
        rw [Subsingleton.elim i j]; exact hb.trans (by simp), by simp [e, e']⟩
    exact (determined d one).1
  · rintro rfl
    refine ⟨(σ 0 : ℂ) • u 0, v 0, ?_⟩
    rw [d.eq, Fin.sum_univ_one]
    ext p
    simp only [tmul, Pi.smul_apply, smul_eq_mul]
    ring

/-- Step 3, part (c). -/
theorem partC {ρ : Op ι} (h : IsState ρ) :
    ∃ Ψ : ι × ι → ℂ, IsUnitVec Ψ ∧ ptr2 (ketbra Ψ) = ρ := by
  classical
  obtain ⟨u, hu, e⟩ := spectral_sum h.pos.1
  let c : ι → ℝ := fun i => √(h.pos.1.eigenvalues i)
  have p : ptr2 (ketbra (∑ i, (c i : ℂ) • tmul (u i) (u i))) = ρ := by
    rw [ptr2_ketbra_sum c u u hu]
    conv_rhs => rw [e]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.sq_sqrt (h.pos.eigenvalues_nonneg i)]
  refine ⟨_, ?_, p⟩
  have t := ptr2_trace (ketbra (∑ i, (c i : ℂ) • tmul (u i) (u i))) 1
  rw [p, one_kronecker_one, mul_one, mul_one, h.tr, trace_ketbra] at t
  exact t.symm

/-- ana.quantum.schmidt.proof. First the operators `tr₂ T` and `tr₁ T`, then the parts (a), (b), (c). -/
theorem schmidt [DecidableEq ι] [DecidableEq κ] :
    (∀ T : Op (ι × κ),
      (∀ S : Op ι, (∀ E : Op ι, (S * E).trace = (T * (E ⊗ₖ (1 : Op κ))).trace) ↔ S = ptr2 T) ∧
      (∀ S : Op κ, (∀ E : Op κ, (S * E).trace = (T * ((1 : Op ι) ⊗ₖ E)).trace) ↔ S = ptr1 T)) ∧
    (∀ Ψ : ι × κ → ℂ, IsUnitVec Ψ →
      (∃ (r : ℕ) (σ : Fin r → ℝ) (u : Fin r → ι → ℂ) (v : Fin r → κ → ℂ),
        Decomposition Ψ σ u v) ∧
      IsState (ptr2 (ketbra Ψ)) ∧ IsState (ptr1 (ketbra Ψ)) ∧
      ∀ (r : ℕ) (σ : Fin r → ℝ) (u : Fin r → ι → ℂ) (v : Fin r → κ → ℂ), Decomposition Ψ σ u v →
        (ptr2 (ketbra Ψ)).charpoly.roots.filter (· ≠ 0) =
          Finset.univ.val.map (fun i => ((σ i ^ 2 : ℝ) : ℂ)) ∧
        (ptr1 (ketbra Ψ)).charpoly.roots.filter (· ≠ 0) =
          Finset.univ.val.map (fun i => ((σ i ^ 2 : ℝ) : ℂ)) ∧
        (∀ (r' : ℕ) (σ' : Fin r' → ℝ) (u' : Fin r' → ι → ℂ) (v' : Fin r' → κ → ℂ),
          Decomposition Ψ σ' u' v' → ∃ h : r = r', ∀ i, σ i = σ' (Fin.cast h i)) ∧
        ((∃ a b, Ψ = tmul a b) ↔ r = 1)) ∧
    ∀ ρ : Op ι, IsState ρ → ∃ Ψ : ι × ι → ℂ, IsUnitVec Ψ ∧ ptr2 (ketbra Ψ) = ρ := by
  refine ⟨fun T => ⟨ptr2_iff T, ptr1_iff T⟩, fun Ψ h => ?_, fun ρ h => partC h⟩
  have ex := partA h
  refine ⟨ex, ?_, ?_, fun r σ u v d => ⟨?_, ?_, fun r' σ' u' v' d' => determined d d',
    product_iff d⟩⟩
  · obtain ⟨r, σ, u, v, d⟩ := ex
    rw [(parts d).1]
    exact sum_state (fun i => (d.onu i i).trans (by simp)) d.sq
  · obtain ⟨r, σ, u, v, d⟩ := ex
    rw [(parts d).2]
    exact sum_state (fun i => (d.onv i i).trans (by simp)) d.sq
  · rw [(parts d).1]
    exact nonzero_eigenvalues d.onu _ fun i => Complex.ofReal_ne_zero.mpr (pow_pos (d.pos i) 2).ne'
  · rw [(parts d).2]
    exact nonzero_eigenvalues d.onv _ fun i => Complex.ofReal_ne_zero.mpr (pow_pos (d.pos i) 2).ne'

end Arche.Lessons.Quantum.Schmidt
