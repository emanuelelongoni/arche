import Mathlib

/-! Lifting roots of unity from the residue field of a complete discrete valuation ring, and the sum
of the lifted eigenvalues of an endomorphism. Auxiliary to BrauerCharacters.lean. -/

namespace Arche.Lessons.ModularRepresentations.BrauerCharactersLift

open Module IsLocalRing Polynomial
noncomputable section

variable (p : ℕ) [Fact p.Prime] {O K : Type*} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
  [Field K] [CharP K p] {res : O →+* K}

/-! ### The residue map -/
section Residue
omit [IsAdicComplete (maximalIdeal O) O]

theorem res_eq_zero (hres : Function.Surjective res) {x : O} : res x = 0 ↔ x ∈ maximalIdeal O := by
  have := RingHom.ker_isMaximal_of_surjective res hres
  rw [← IsLocalRing.eq_maximalIdeal this, RingHom.mem_ker]

theorem isUnit_of_res (hres : Function.Surjective res) {x : O} (h : res x ≠ 0) : IsUnit x := by
  by_contra hu
  exact h ((res_eq_zero hres).mpr ((mem_maximalIdeal _).mpr hu))

omit [Fact p.Prime] in
theorem cast_ne_zero {m : ℕ} (hm : ¬ p ∣ m) : (m : K) ≠ 0 := fun h =>
  hm ((CharP.cast_eq_zero_iff K p m).mp h)

end Residue

/-! ### Step 1: roots of unity -/

omit [Fact p.Prime] in
/-- Step 1. A root of unity `x` of an order prime to `p` in `K` has exactly one lift to a root of
unity in `O`, by Hensel's lemma. -/
theorem exists_unique_root (hres : Function.Surjective res) {m : ℕ} (hm : ¬ p ∣ m) {x : K}
    (hx : x ^ m = 1) : ∃! y : O, y ^ m = 1 ∧ res y = x := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  have mK := cast_ne_zero p (K := K) hm
  have x0 : x ≠ 0 := by rintro rfl; rw [zero_pow hm0] at hx; exact zero_ne_one hx
  obtain ⟨y₀, hy₀⟩ := hres x
  have h1 : (X ^ m - 1 : O[X]).eval y₀ ∈ maximalIdeal O := by
    rw [← res_eq_zero hres]; simp [hy₀, hx]
  have h2 : IsUnit (Ideal.Quotient.mk (maximalIdeal O) ((X ^ m - 1 : O[X]).derivative.eval y₀)) := by
    refine IsUnit.map _ (isUnit_of_res hres ?_)
    rw [derivative_sub, derivative_X_pow, derivative_one]
    simp [hy₀, mK, x0]
  obtain ⟨y, hy, hd⟩ := HenselianRing.exists_isRoot h1 h2
  have hy1 : y ^ m = 1 := by simpa [IsRoot, sub_eq_zero] using hy
  have hyx : res y = x := by
    have := (res_eq_zero hres).mpr hd
    rw [map_sub, sub_eq_zero] at this
    rw [this, hy₀]
  refine ⟨y, ⟨hy1, hyx⟩, fun z ⟨hz1, hzx⟩ => ?_⟩
  have e : (∑ i ∈ Finset.range m, z ^ i * y ^ (m - 1 - i)) * (z - y) = 0 := by
    rw [Commute.geom_sum₂_mul (Commute.all _ _), hz1, hy1, sub_self]
  have u : IsUnit (∑ i ∈ Finset.range m, z ^ i * y ^ (m - 1 - i)) := by
    refine isUnit_of_res hres ?_
    have (i) (hi : i ∈ Finset.range m) : x ^ i * x ^ (m - 1 - i) = x ^ (m - 1) := by
      rw [← pow_add]; congr 1; have := Finset.mem_range.mp hi; omega
    rw [map_sum]
    simp only [map_mul, map_pow, hyx, hzx]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_ne_zero mK (pow_ne_zero _ x0)
  exact sub_eq_zero.mp ((u.mul_right_eq_zero).mp e)

/-- `x` is a root of unity of an order prime to `p`. -/
def IsRegularRoot (x : K) : Prop := ∃ m : ℕ, ¬ p ∣ m ∧ x ^ m = 1

open Classical in
variable (res) in
/-- The lift `[x]` of a root of unity `x` of an order prime to `p`; it is `0` for all other `x`. -/
def tau (x : K) : O :=
  if h : ∃ y : O, res y = x ∧ ∃ m : ℕ, ¬ p ∣ m ∧ y ^ m = 1 then h.choose else 0

/-- `[x]` is the only root of unity of an order prime to `p` with the residue `x`. -/
theorem tau_unique (hres : Function.Surjective res) {m : ℕ} (hm : ¬ p ∣ m) {y : O}
    (hy : y ^ m = 1) : tau p res (res y) = y := by
  have h : ∃ z : O, res z = res y ∧ ∃ m : ℕ, ¬ p ∣ m ∧ z ^ m = 1 := ⟨y, rfl, m, hm, hy⟩
  rw [tau, dite_eq_left h]
  obtain ⟨h1, m', hm', h2⟩ := h.choose_spec
  -- a common multiple of the exponents
  have hmm : ¬ p ∣ m * m' := fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hm hm'
  refine (exists_unique_root p hres hmm (x := res y) (by
    rw [pow_mul, ← map_pow, hy, map_one, one_pow])).unique ⟨?_, h1⟩ ⟨?_, rfl⟩
  · rw [mul_comm, pow_mul, h2, one_pow]
  · rw [pow_mul, hy, one_pow]

theorem tau_spec (hres : Function.Surjective res) {m : ℕ} (hm : ¬ p ∣ m) {x : K} (hx : x ^ m = 1) :
    tau p res x ^ m = 1 ∧ res (tau p res x) = x := by
  obtain ⟨y, ⟨h1, h2⟩, -⟩ := exists_unique_root p hres hm hx
  rw [← h2, tau_unique p hres hm h1]
  exact ⟨h1, rfl⟩

/-- `[x y] = [x] [y]`. -/
theorem tau_mul (hres : Function.Surjective res) {x y : K} (hx : IsRegularRoot p x)
    (hy : IsRegularRoot p y) : tau p res (x * y) = tau p res x * tau p res y := by
  obtain ⟨m, hm, hx⟩ := hx
  obtain ⟨n, hn, hy⟩ := hy
  obtain ⟨a1, a2⟩ := tau_spec p hres hm hx
  obtain ⟨b1, b2⟩ := tau_spec p hres hn hy
  have hmn : ¬ p ∣ m * n := fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hm hn
  conv_lhs => rw [← a2, ← b2, ← map_mul]
  refine tau_unique p hres hmn ?_
  rw [mul_pow, pow_mul, a1, one_pow, one_mul, mul_comm m n, pow_mul, b1, one_pow]

theorem tau_one (hres : Function.Surjective res) : tau p res 1 = 1 := by
  have := tau_unique p hres (m := 1) (Fact.out : p.Prime).not_dvd_one (y := 1) (one_pow 1)
  simpa using this

/-! ### The sum of the lifted eigenvalues -/
section Endomorphisms
variable {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W]
  [Module K W] [FiniteDimensional K W]

variable (res) in
/-- `[λ₁] + ⋯ + [λ_n]` for the eigenvalues `λ_i` of `f` with their multiplicities, the zeros of the
characteristic polynomial. -/
def br (f : Module.End K V) : O := (f.charpoly.roots.map (tau p res)).sum

omit [Fact p.Prime] [IsAdicComplete (maximalIdeal O) O] [IsDiscreteValuationRing O] [IsDomain O]
  [CharP K p] in
/-- In a basis of eigenvectors. -/
theorem br_basis {ι : Type*} [Fintype ι] (b : Basis ι K V) {f : Module.End K V} {μ : ι → K}
    (h : ∀ i, f (b i) = μ i • b i) : br p res f = ∑ i, tau p res (μ i) := by
  classical
  have : LinearMap.toMatrix b b f = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, h, map_smul, Basis.repr_self, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [br, ← LinearMap.charpoly_toMatrix f b, this, Matrix.charpoly_diagonal,
    show ∏ i, (X - C (μ i)) = ((Finset.univ.val.map μ).map fun a => X - C a).prod by
      rw [Multiset.map_map]; rfl, roots_multiset_prod_X_sub_C, Multiset.map_map]
  rfl

open Classical in
omit [Fact p.Prime] in
/-- If `f^m = 1`, where `p` does not divide `m`, the space is the direct sum of the eigenspaces. -/
theorem isInternal_eigenspace [IsAlgClosed K] {m : ℕ} (hm : ¬ p ∣ m) {f : Module.End K V}
    (hf : f ^ m = 1) : DirectSum.IsInternal f.eigenspace := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  have ss : f.IsSemisimple := by
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ m - 1) ?_ (by simp [hf])
    exact (Polynomial.separable_X_pow_sub_C (1 : K) (cast_ne_zero p hm) one_ne_zero).squarefree
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.eigenspaces_iSupIndep ?_
  rw [← f.iSup_maxGenEigenspace_eq_top]
  exact iSup_congr fun μ => (ss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ).symm

omit [Fact p.Prime] in
/-- An endomorphism with `f^m = 1`, where `p` does not divide `m`, is diagonalisable. -/
theorem exists_eigenbasis [IsAlgClosed K] {m : ℕ} (hm : ¬ p ∣ m) {f : Module.End K V}
    (hf : f ^ m = 1) : ∃ (b : Basis (Fin (finrank K V)) K V) (μ : Fin (finrank K V) → K),
      (∀ i, f (b i) = μ i • b i) ∧ ∀ i, μ i ^ m = 1 := by
  classical
  have int := isInternal_eigenspace p hm hf
  let c := int.collectedBasis fun μ => finBasis K (f.eigenspace μ)
  have := Module.Finite.finite_basis c
  have := Fintype.ofFinite (Σ μ : K, Fin (finrank K (f.eigenspace μ)))
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis c).symm
  have hb (i) : f (c.reindex e i) = (e.symm i).1 • c.reindex e i := by
    rw [Basis.reindex_apply]
    exact Module.End.mem_eigenspace_iff.mp (int.collectedBasis_mem _ _)
  refine ⟨c.reindex e, fun i => (e.symm i).1, hb, fun i => ?_⟩
  have pw (k : ℕ) : (f ^ k) (c.reindex e i) = (e.symm i).1 ^ k • c.reindex e i := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hb, smul_smul, ← pow_succ]
  have := pw m
  rw [hf, one_apply_eq_self] at this
  have h0 : ((e.symm i).1 ^ m - 1) • c.reindex e i = 0 := by rw [sub_smul, one_smul, ← this, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right ((c.reindex e).ne_zero i))

/-- The residue of the sum is the trace. -/
theorem res_br [IsAlgClosed K] (hres : Function.Surjective res) {m : ℕ} (hm : ¬ p ∣ m)
    {f : Module.End K V} (hf : f ^ m = 1) : res (br p res f) = LinearMap.trace K V f := by
  classical
  obtain ⟨b, μ, hb, hμ⟩ := exists_eigenbasis p hm hf
  rw [br_basis p b hb, map_sum, LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(tau_spec p hres hm (hμ i)).2, Matrix.diag_apply, LinearMap.toMatrix_apply, hb]
  simp

/-- The eigenvalues of `f ⊗ f'` are the products of the eigenvalues. -/
theorem br_tensor [IsAlgClosed K] (hres : Function.Surjective res) {m : ℕ} (hm : ¬ p ∣ m)
    {f : Module.End K V} (hf : f ^ m = 1) {f' : Module.End K W} (hf' : f' ^ m = 1) :
    br p res (TensorProduct.map f f') = br p res f * br p res f' := by
  obtain ⟨b, μ, hb, hμ⟩ := exists_eigenbasis p hm hf
  obtain ⟨b', μ', hb', hμ'⟩ := exists_eigenbasis p hm hf'
  rw [br_basis p b hb, br_basis p b' hb', br_basis p (b.tensorProduct b')
    (μ := fun i => μ i.1 * μ' i.2) (fun i => by
      rw [Basis.tensorProduct_apply', TensorProduct.map_tmul, hb, hb', TensorProduct.smul_tmul_smul]),
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    tau_mul p hres ⟨m, hm, hμ i⟩ ⟨m, hm, hμ' j⟩

end Endomorphisms
end
end Arche.Lessons.ModularRepresentations.BrauerCharactersLift
