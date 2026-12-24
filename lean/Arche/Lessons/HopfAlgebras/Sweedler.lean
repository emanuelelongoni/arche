import Arche.Lessons.HopfAlgebras.Taft

/-! # The integrals of the smallest algebra of Taft -/

namespace Arche.Lessons.HopfAlgebras.Sweedler

open TaftAlgebra Taft HopfAlgebra Coalgebra

variable {k : Type*} [Field k]

lemma order_neg_one (h2 : (2 : k) ≠ 0) : orderOf (-1 : k) = 2 := by
  rw [orderOf_eq_prime_iff]
  refine ⟨by norm_num, fun h => h2 ?_⟩
  rw [← one_add_one_eq_two]
  nth_rw 1 [← h]
  exact neg_add_cancel 1

/-- `H`, with the generators `γ = g` and `χ = x`. -/
abbrev H (k : Type*) [Field k] : Type _ := Taft (-1 : k) 2
abbrev γ (k : Type*) [Field k] : H k := g (-1) 2
abbrev χ (k : Type*) [Field k] : H k := x (-1) 2

lemma γγ : γ k * γ k = 1 := by rw [← pow_two, g_pow]
lemma χχ : χ k * χ k = 0 := by rw [← pow_two, x_pow]
lemma χγ : χ k * γ k = -(γ k * χ k) := by rw [x_mul_g, neg_one_smul]

/-- `t = x + gx` and `t' = x - gx`. -/
def t (k : Type*) [Field k] : H k := χ k + γ k * χ k
def t' (k : Type*) [Field k] : H k := χ k - γ k * χ k

lemma t_eq : t k = (1 + γ k) * χ k := by rw [t, add_mul, one_mul]
lemma t'_eq : t' k = χ k * (1 + γ k) := by rw [t', mul_add, mul_one, χγ, sub_eq_add_neg]

/-- `gt = gx + x = t`. -/
lemma γ_t : γ k * t k = t k := by
  rw [t, mul_add, ← mul_assoc, γγ, one_mul, add_comm]

/-- `xt = x² + xgx = 0 - gx² = 0`. -/
lemma χ_t : χ k * t k = 0 := by
  rw [t, mul_add, ← mul_assoc, χγ, neg_mul, mul_assoc, χχ, mul_zero, neg_zero, add_zero]

lemma t'_γ : t' k * γ k = t' k := by
  rw [t'_eq, mul_assoc, add_mul, one_mul, γγ, add_comm]

lemma t'_χ : t' k * χ k = 0 := by
  rw [t', sub_mul, mul_assoc, χχ, mul_zero, sub_zero]

/-- As `g` and `x` generate `H`, two equations suffice for a left integral. -/
lemma left_of_generators {s : H k} (hg : γ k * s = s) (hx : χ k * s = 0) (h : H k) :
    h * s = ε (q := -1) le_rfl h • s := by
  induction h using induction with
  | scalar r => rw [AlgHom.commutes, ← Algebra.smul_def]; rfl
  | hg => rw [hg, ε_g, one_smul]
  | hx => rw [hx, ε_x, zero_smul]
  | add a b ha hb => rw [add_mul, ha, hb, map_add, add_smul]
  | mul a b ha hb => rw [mul_assoc, hb, mul_smul_comm, ha, smul_smul, map_mul, mul_comm]

lemma right_of_generators {s : H k} (hg : s * γ k = s) (hx : s * χ k = 0) (h : H k) :
    s * h = ε (q := -1) le_rfl h • s := by
  induction h using induction with
  | scalar r => rw [AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]; rfl
  | hg => rw [hg, ε_g, one_smul]
  | hx => rw [hx, ε_x, zero_smul]
  | add a b ha hb => rw [mul_add, ha, hb, map_add, add_smul]
  | mul a b ha hb => rw [← mul_assoc, ha, smul_mul_assoc, hb, smul_smul, map_mul]

/-- The basis `1, g, x, gx`. -/
noncomputable def base (k : Type*) [Field k] : Module.Basis (Fin 4) k (H k) :=
  (basis (-1 : k) le_rfl (by norm_num)).reindex ((Equiv.prodComm _ _).trans finProdFinEquiv)

lemma base_eq : ⇑(base k) = ![1, γ k, χ k, γ k * χ k] := by
  have e0 : ((Equiv.prodComm (Fin 2) (Fin 2)).trans finProdFinEquiv).symm (0 : Fin 4) = (0, 0) := by
    decide
  have e1 : ((Equiv.prodComm (Fin 2) (Fin 2)).trans finProdFinEquiv).symm (1 : Fin 4) = (1, 0) := by
    decide
  have e2 : ((Equiv.prodComm (Fin 2) (Fin 2)).trans finProdFinEquiv).symm (2 : Fin 4) = (0, 1) := by
    decide
  have e3 : ((Equiv.prodComm (Fin 2) (Fin 2)).trans finProdFinEquiv).symm (3 : Fin 4) = (1, 1) := by
    decide
  funext i
  fin_cases i
  · refine (Module.Basis.reindex_apply _ _ _).trans ?_
    refine (congrArg _ e0).trans ?_
    simp [basis_apply]
  · refine (Module.Basis.reindex_apply _ _ _).trans ?_
    refine (congrArg _ e1).trans ?_
    simp [basis_apply]
  · refine (Module.Basis.reindex_apply _ _ _).trans ?_
    refine (congrArg _ e2).trans ?_
    simp [basis_apply]
  · refine (Module.Basis.reindex_apply _ _ _).trans ?_
    refine (congrArg _ e3).trans ?_
    simp [basis_apply]

/-- Coefficients with respect to `1, g, x, gx` are unique. -/
lemma coeffs {a b c d : k} (h : a • (1 : H k) + b • γ k + c • χ k + d • (γ k * χ k) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have li := (base k).linearIndependent
  rw [Fintype.linearIndependent_iff] at li
  have := li ![a, b, c, d] (by simpa [Fin.sum_univ_four, base_eq] using h)
  exact ⟨this 0, this 1, this 2, this 3⟩

/-- The left integrals are the multiples of `t`. -/
lemma left_integral_multiple {s : H k} (hg : γ k * s = s) (hx : χ k * s = 0) :
    ∃ r : k, s = r • t k := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : k,
      s = a • (1 : H k) + b • γ k + c • χ k + d • (γ k * χ k) := by
    refine ⟨(base k).repr s 0, (base k).repr s 1, (base k).repr s 2, (base k).repr s 3,
      ((base k).sum_repr s).symm.trans ?_⟩
    rw [Fin.sum_univ_four, base_eq]
    rfl
  have e1 : γ k * (a • (1 : H k) + b • γ k + c • χ k + d • (γ k * χ k))
      = b • (1 : H k) + a • γ k + d • χ k + c • (γ k * χ k) := by
    simp only [mul_add, mul_smul_comm, mul_one, γγ, ← mul_assoc, one_mul]
    abel
  have e2 : χ k * (a • (1 : H k) + b • γ k + c • χ k + d • (γ k * χ k))
      = (0 : k) • (1 : H k) + (0 : k) • γ k + a • χ k + (-b) • (γ k * χ k) := by
    simp only [mul_add, mul_smul_comm, mul_one, χχ, ← mul_assoc, χγ, neg_mul, smul_neg, neg_smul,
      smul_zero, zero_smul]
    rw [mul_assoc, χχ]
    simp
  obtain ⟨-, -, ha, hb⟩ := coeffs (e2.symm.trans hx)
  have e3 : (b - a) • (1 : H k) + (a - b) • γ k + (d - c) • χ k + (c - d) • (γ k * χ k) = 0 := by
    have := sub_eq_zero.2 (e1.symm.trans hg)
    rw [← this]
    simp only [sub_smul]
    abel
  obtain ⟨-, -, hc, -⟩ := coeffs e3
  refine ⟨c, ?_⟩
  rw [ha, neg_eq_zero.1 hb, sub_eq_zero.1 hc, t, smul_add]
  simp

/-- `t'` is not a multiple of `t`, because `2 ≠ 0`. -/
lemma t'_not_multiple (h2 : (2 : k) ≠ 0) : ¬ ∃ r : k, t' k = r • t k := by
  rintro ⟨r, hr⟩
  have h : (0 : k) • (1 : H k) + (0 : k) • γ k + (1 - r) • χ k + (-1 - r) • (γ k * χ k) = 0 := by
    rw [← sub_eq_zero.2 hr, t, t']
    simp only [sub_smul, neg_smul, one_smul, zero_smul, smul_add]
    abel
  obtain ⟨-, -, h3, h4⟩ := coeffs h
  exact h2 (by linear_combination h3 - h4)

section Antipode
variable (h2 : (2 : k) ≠ 0)

/-- `S(x) = -gx`. -/
lemma S_χ : S le_rfl (order_neg_one h2) (χ k) = -(γ k * χ k) := by
  rw [S_x, xi, gi, Nat.add_one_sub_one, pow_one]

/-- `S(gx) = S(x)S(g) = -gxg = x`. -/
lemma S_γχ : S le_rfl (order_neg_one h2) (γ k * χ k) = χ k := by
  rw [S_mul, S_χ h2, S_g, gi, Nat.add_one_sub_one, pow_one, neg_mul, mul_assoc, χγ, mul_neg,
    neg_neg, ← mul_assoc, γγ, one_mul]

lemma S_t : S le_rfl (order_neg_one h2) (t k) = t' k := by
  rw [t, map_add, S_χ h2, S_γχ h2, t']; abel

lemma S_t' : S le_rfl (order_neg_one h2) (t' k) = -t k := by
  rw [t', map_sub, S_χ h2, S_γχ h2, t]; abel
end Antipode

/-! ## The module without a complement -/

/-- `gu = u`, `gv = -v` for `u = (1, 0)`, `v = (0, 1)`. -/
def Mg (k : Type*) [Field k] : Module.End k (k × k) :=
  LinearMap.prodMap LinearMap.id (-LinearMap.id)
/-- `xu = v`, `xv = 0`. -/
def Mx (k : Type*) [Field k] : Module.End k (k × k) :=
  LinearMap.prod 0 (LinearMap.fst k k k)

@[simp] lemma Mg_apply (p : k × k) : Mg k p = (p.1, -p.2) := rfl
@[simp] lemma Mx_apply (p : k × k) : Mx k p = (0, p.1) := rfl

/-- The module with the basis `u, v`. -/
def rho (k : Type*) [Field k] : H k →ₐ[k] Module.End k (k × k) :=
  lift (Mg k) (Mx k) (LinearMap.ext fun p => by simp [pow_two])
    (LinearMap.ext fun p => by simp [pow_two]) (LinearMap.ext fun p => by simp)

/-- `kv` is a submodule. -/
lemma line_stable (h : H k) (w : k × k) (hw : w ∈ Submodule.span k {((0, 1) : k × k)}) :
    rho k h w ∈ Submodule.span k {((0, 1) : k × k)} := by
  have mem : ∀ w : k × k, w ∈ Submodule.span k {((0, 1) : k × k)} ↔ w.1 = 0 := by
    intro w
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨r, rfl⟩; simp
    · intro h; exact ⟨w.2, by ext <;> simp [h]⟩
  induction h using induction generalizing w with
  | scalar r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply]; exact Submodule.smul_mem _ r hw
  | hg => rw [mem] at hw ⊢; simpa [rho] using hw
  | hx => rw [mem]; simp [rho]
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ (ha w hw) (hb w hw)
  | mul a b ha hb => rw [map_mul]; exact ha _ (hb w hw)

/-- A complement would contain some `u + λv`, but `x(u + λv) = v`. -/
lemma no_complement : ¬ ∃ W : Submodule k (k × k), (∀ (h : H k), ∀ w ∈ W, rho k h w ∈ W) ∧
    IsCompl (Submodule.span k {((0, 1) : k × k)}) W := by
  rintro ⟨W, stable, hW⟩
  have top : ((1, 0) : k × k) ∈ Submodule.span k {((0, 1) : k × k)} ⊔ W := by
    rw [hW.sup_eq_top]; trivial
  obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.1 top
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hw1 : w.1 = 1 := by simpa using congrArg Prod.fst hyw
  have hv : ((0, 1) : k × k) ∈ W := by
    have := stable (χ k) w hw
    simpa [rho, hw1] using this
  have := (Submodule.disjoint_def.1 hW.disjoint) _ (Submodule.mem_span_singleton_self _) hv
  simp at this

/-- **ring.hopf.eg-sweedler.** Let `2 ≠ 0` in `k`, and let `H` be the algebra of Taft for `n = 2`,
`q = -1`, with the basis `1, g, x, gx`. Then `t = x + gx` is a left integral, the left integrals
are its multiples, `t' = x - gx` is a right integral and not a multiple of `t`, the antipode takes
`t` to `t'` and `t'` to `-t`, and `ε(t) = 0`. The module with the basis `u, v` and `gu = u`,
`gv = -v`, `xu = v`, `xv = 0` has the submodule `kv`, which has no complement. -/
theorem sweedler (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) :
    letI : HopfAlgebra k (H k) := hopf le_rfl (order_neg_one h2)
    ((∃ b : Module.Basis (Fin 4) k (H k), ⇑b = ![1, γ k, χ k, γ k * χ k]) ∧
      γ k ^ 2 = 1 ∧ χ k ^ 2 = 0 ∧ χ k * γ k = -(γ k * χ k)) ∧
    (χ k + γ k * χ k = (1 + γ k) * χ k ∧ χ k - γ k * χ k = χ k * (1 + γ k)) ∧
    (∀ s : H k, (∀ h : H k, h * s = counit (R := k) h • s) ↔ ∃ r : k, s = r • (χ k + γ k * χ k)) ∧
    (∀ h : H k, (χ k - γ k * χ k) * h = counit (R := k) h • (χ k - γ k * χ k)) ∧
    (¬ ∃ r : k, χ k - γ k * χ k = r • (χ k + γ k * χ k)) ∧
    (antipode k (χ k + γ k * χ k) = χ k - γ k * χ k ∧
      antipode k (χ k - γ k * χ k) = -(χ k + γ k * χ k)) ∧
    counit (R := k) (χ k + γ k * χ k) = 0 ∧
    ∃ ρ : H k →ₐ[k] Module.End k (k × k),
      (ρ (γ k) (1, 0) = (1, 0) ∧ ρ (γ k) (0, 1) = -(0, 1) ∧
        ρ (χ k) (1, 0) = (0, 1) ∧ ρ (χ k) (0, 1) = 0) ∧
      (∀ h, ∀ w ∈ Submodule.span k {((0, 1) : k × k)},
        ρ h w ∈ Submodule.span k {((0, 1) : k × k)}) ∧
      ¬ ∃ W : Submodule k (k × k), (∀ (h : H k), ∀ w ∈ W, ρ h w ∈ W) ∧
        IsCompl (Submodule.span k {((0, 1) : k × k)}) W := by
  refine ⟨⟨⟨base k, base_eq⟩, g_pow _ _, x_pow _ _, χγ⟩, ⟨t_eq, t'_eq⟩, fun s => ⟨fun h => ?_, ?_⟩,
    right_of_generators t'_γ t'_χ, t'_not_multiple h2, ⟨S_t h2, S_t' h2⟩, ?_, rho k, ?_,
    line_stable, no_complement⟩
  · refine left_integral_multiple ((h (γ k)).trans ?_) ((h (χ k)).trans ?_)
    · change ε (q := -1) le_rfl (γ k) • s = s
      rw [ε_g, one_smul]
    · change ε (q := -1) le_rfl (χ k) • s = 0
      rw [ε_x, zero_smul]
  · rintro ⟨r, rfl⟩ h
    have := left_of_generators γ_t χ_t h
    rw [mul_smul_comm, smul_comm]
    exact congrArg (r • ·) this
  · change ε (q := -1) le_rfl (χ k + γ k * χ k) = 0
    rw [map_add, map_mul, ε_x, mul_zero, add_zero]
  · simp [rho]

end Arche.Lessons.HopfAlgebras.Sweedler
