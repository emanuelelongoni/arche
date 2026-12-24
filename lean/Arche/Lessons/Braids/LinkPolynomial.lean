import Arche.Lessons.Braids.Derivative
import Arche.Lessons.Braids.DeterminantIdeal
import Arche.Lessons.Braids.LinkGroupDef
import Arche.Lessons.Braids.Reverse

/-!
# The Alexander polynomial from the group of a closed braid (`grp.braids.link-polynomial`)

The strands are `Fin n`, and a braid group with at least one strand is written as `B_{m+1}`. The braid
`β^r` is `Reverse.rev β`, the group `G_β` is `LinkGroupDef.G β`, the module is `Derivative.M`, the ideal
`E_k` is `DeterminantIdeal.E`. The second step of the proof is `Reverse.P_rev`.
-/

namespace Arche.Lessons.Braids.LinkPolynomial
open LaurentPolynomial Matrix Burau Derivative DeterminantIdeal LinkGroupDef Reverse

variable {n m : ℕ}

/-! ### Step 1: part (a) -/

section Free
variable {φ : FreeGroup (Fin n) →* Multiplicative ℤ} (hφ : ∀ i, φ (.of i) = .ofAdd (-1))
include hφ

/-- `φ(β(w)) = φ(w)`. -/
lemma weight_act (b : Braid n) (w : FreeGroup (Fin n)) : φ (act n b w) = φ w := by
  have : φ.comp (act n b).toMonoidHom = φ := FreeGroup.ext_hom _ _ fun i => by
    obtain ⟨j, hj⟩ := act_conj_gen b i
    have := isConj_iff_eq.1 (φ.map_isConj hj)
    change φ (act n b (.of i)) = _
    rw [← this, hφ, hφ]
  exact DFunLike.congr_fun this w

/-- The linear map `β_*` with `β_*(dw) = d(β(w))`. -/
noncomputable def star (b : Braid n) : M φ →ₗ[Λ] M φ := push (act n b).toMonoidHom (weight_act hφ b)

lemma star_d (b : Braid n) (w : FreeGroup (Fin n)) : star hφ b (d φ w) = d φ (act n b w) :=
  push_d _ _ _

/-- The generators: the rows `i` and `i+1` of `B(σ_i)`. -/
lemma d_gen (i : Fin (n - 1)) (a : Fin n) :
    d φ (act n (σ i) (.of a)) = ∑ j, mat i a j • d φ (.of j) := by
  have w : ∀ a, wt φ (.of a) = T (-1) := fun a => by rw [wt, hφ]; rfl
  have w' : ∀ a, wt φ (.of a)⁻¹ = T 1 := fun a => by rw [wt, map_inv, hφ]; rfl
  have hX : X n (i.val + 1) = .of (hi i) := X_val (hi i)
  have lX : X n i.val = .of (lo i) := X_val (lo i)
  rw [act_σ, ← X_val, sAut_X, hX, lX, mat]
  by_cases h1 : a = lo i
  · subst h1; simp [Pi.single_apply]
  have h1' : a.val ≠ i.val := fun h => h1 (Fin.ext h)
  by_cases h2 : a = hi i
  · subst h2
    -- the product rule for `x_{i+1}⁻¹ x_i x_{i+1}`
    have : d φ ((.of (hi i))⁻¹ * .of (lo i) * .of (hi i)) =
        (T 1 : Λ) • d φ (.of (lo i)) + (1 - T 1 : Λ) • d φ (.of (hi i)) := by
      rw [d_mul, d_mul, d_inv, wt_mul, w, w', t_mul, sub_smul]; abel
    simp only [hi_val, Nat.succ_ne_self, h1, ↓reduceIte, this]
    simp [Pi.single_apply, add_smul, Finset.sum_add_distrib]
  · have h2' : a.val ≠ i.val + 1 := fun h => h2 (Fin.ext h)
    simp [h1, h2, h1', h2', X_val, Pi.single_apply]

/-- Part (a). -/
theorem d_act (b : Braid n) (i : Fin n) :
    d φ (act n b (.of i)) = ∑ j, (B n (rev b) : Mat n) i j • d φ (.of j) := by
  have comb : ∀ (A C : Mat n) (i : Fin n), ∑ j, A i j • ∑ k, C j k • d φ (.of k) =
      ∑ k, (A * C) i k • d φ (.of k) := fun A C i => by
    simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  induction b using braid_induction generalizing i with
  | one => simp [Matrix.one_apply]
  | gen a => rw [rev_σ, B_σ]; exact d_gen hφ a i
  | inv a =>
    -- the same computation with `β(β⁻¹(x_i)) = x_i`
    have inj : Function.Injective (star hφ (σ a)) := by
      refine Function.LeftInverse.injective (g := star hφ (σ a)⁻¹) fun v => ?_
      have : (star hφ (σ a)⁻¹).comp (star hφ (σ a)) = LinearMap.id := Derivative.hom_ext fun g => by
        rw [LinearMap.comp_apply, star_d, star_d, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel]
        simp
      exact DFunLike.congr_fun this v
    apply inj
    rw [star_d, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_sum]
    simp only [map_smul, star_d, d_gen hφ a]
    rw [rev_inv, rev_σ, B_σ_inv, comb, mat_inv_mul]
    simp [Matrix.one_apply]
  | mul b c hb hc =>
    rw [map_mul, MulAut.mul_apply, ← star_d hφ b, hc, map_sum]
    simp only [map_smul, star_d, hb]
    rw [comb, rev_mul, B_mul]

end Free

/-! ### Step 3: part (b) -/

/-- The homomorphism `φ_β` from `G_β` to the powers of `t` with `x_i ↦ t⁻¹`. -/
def weight (b : Braid n) : G b →* Multiplicative ℤ :=
  LinkGroupDef.lift b (FreeGroup.lift fun _ => .ofAdd (-1))
    fun _ => weight_act (fun _ => FreeGroup.lift_apply_of) b _

@[simp] lemma weight_x (b : Braid n) (i : Fin n) : weight b (x b i) = .ofAdd (-1) := by
  simp [weight]

lemma up_x (b : Braid n) (i : Fin n) : up (rels b) (weight b) (.of i) = .ofAdd (-1) := weight_x b i

/-- The coordinates of `dx_i`. -/
lemma basis_x (φ : FreeGroup (Fin n) →* Multiplicative ℤ) (i : Fin n) :
    (basis φ).equivFun (d φ (.of i)) = Pi.single i 1 := by
  rw [← basis_apply, Module.Basis.equivFun_apply, Module.Basis.repr_self]
  exact Finsupp.coe_single i 1

/-- `d(x_i β(x_i)⁻¹)` is the row `i` of `1 - B(β^r)`. -/
lemma d_relator (b : Braid n) (i : Fin n) :
    (basis (up (rels b) (weight b))).equivFun (d _ (relator b i)) = N (rev b) i := by
  set φ := up (rels b) (weight b)
  have hφ : ∀ i, φ (.of i) = .ofAdd (-1) := up_x b
  have e : d φ (relator b i) = d φ (.of i) - d φ (act n b (.of i)) := by
    have : wt φ (.of i) * wt φ (act n b (.of i))⁻¹ = 1 := by
      have h : wt φ (.of i) = wt φ (act n b (.of i)) := by rw [wt, wt, weight_act hφ]
      rw [h, wt_mul_inv]
    rw [relator, d_mul, d_inv, smul_neg, smul_smul, this, one_smul, sub_eq_add_neg]
  rw [e, d_act hφ, map_sub, map_sum]
  simp only [map_smul, basis_x]
  funext j
  simp [N, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- The quotient of `Λ^n` by the rows of `1 - B(β^r)`. -/
abbrev Rows (b : Braid n) : Type :=
  (Fin n → Λ) ⧸ Submodule.span Λ (Set.range (N (rev b)))

/-- Part (b), the isomorphism, inverse to `e_i ↦ dx_i`. -/
noncomputable def rowsEquiv (b : Braid n) : M (weight b) ≃ₗ[Λ] Rows b :=
  (quotEquiv (rels b) (weight b)).symm.trans
    (Submodule.Quotient.equiv _ _ (basis (up (rels b) (weight b))).equivFun (by
      rw [U, Submodule.map_span]
      change Submodule.span Λ (_ '' (_ '' Set.range (relator b))) = _
      rw [← Set.range_comp, ← Set.range_comp]
      congr 2
      funext i
      exact d_relator b i))

lemma rowsEquiv_x (b : Braid n) (i : Fin n) :
    rowsEquiv b (d _ (x b i)) = Submodule.Quotient.mk (Pi.single i 1) := by
  have : (quotEquiv (rels b) (weight b)).symm (d _ (x b i)) =
      Submodule.Quotient.mk (d _ (.of i)) := by
    rw [LinearEquiv.symm_apply_eq, quotEquiv_d]; rfl
  rw [rowsEquiv, LinearEquiv.trans_apply, this, Submodule.Quotient.equiv_apply]
  change Submodule.Quotient.mk ((basis (up (rels b) (weight b))).equivFun (d _ (.of i))) = _
  rw [basis_x]

lemma mk_sum (b : Braid n) (a : Fin n → Λ) :
    rowsEquiv b (∑ i, a i • d _ (x b i)) = Submodule.Quotient.mk a := by
  simp only [map_sum, map_smul, rowsEquiv_x]
  simp only [← Submodule.mkQ_apply, ← map_smul, ← map_sum]
  congr 1
  funext j; simp [Finset.sum_apply, Pi.single_apply]

/-- The `dx_i` generate `M(G_β,φ_β)`. -/
lemma gens (b : Braid n) : Submodule.span Λ (Set.range fun i => d (weight b) (x b i)) = ⊤ := by
  rw [eq_top_iff]; intro v _
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (rowsEquiv b v)
  rw [← mk_sum] at ha
  rw [← (rowsEquiv b).injective ha]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The rows of `1 - B(β^r)` generate the relations between the `dx_i`. -/
lemma rel_gens (b : Braid n) :
    Submodule.span Λ (Set.range (N (rev b))) = Rel fun i => d (weight b) (x b i) := by
  ext a
  rw [mem_Rel, ← (rowsEquiv b).map_eq_zero_iff, mk_sum, Submodule.Quotient.mk_eq_zero]

/-- An injective map from `m` to `m+1` elements leaves out one element. -/
lemma leave_out {f : Fin m → Fin (m + 1)} (hf : f.Injective) :
    ∃ (p : Fin (m + 1)) (e : Equiv.Perm (Fin m)), f = p.succAbove ∘ e := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ i, f i ≠ p := by
    by_contra h
    push Not at h
    have := Fintype.card_le_of_surjective f h
    simp at this
  choose e he using fun i => Fin.exists_succAbove_eq (hp i)
  have inj : e.Injective := fun i j h => hf (by rw [← he, ← he, h])
  exact ⟨p, Equiv.ofBijective e (Finite.injective_iff_bijective.1 inj), funext fun i => (he i).symm⟩

/-- The determinants of size `n-1` of `1 - B(β)` generate `Λ P_β`. -/
lemma E_rows (b : Braid (m + 1)) : E (Set.range (N b)) 1 = Ideal.span {P b} := by
  rw [E_eq, Fintype.card_fin, Nat.add_sub_cancel]
  apply le_antisymm
  · rw [← span_Minors, Ideal.span_le]
    rintro _ ⟨r, c, hr, ir, ic, rfl⟩
    choose f hf using hr
    have inj : f.Injective := fun i j h => ir (by rw [← hf, ← hf, h])
    obtain ⟨p, e, rfl⟩ := leave_out inj
    obtain ⟨q, e', rfl⟩ := leave_out ic
    have : (Matrix.of fun i j => r i ((q.succAbove ∘ e') j)) =
        (((N b).submatrix p.succAbove q.succAbove).submatrix e id).submatrix id e' := by
      ext1 i j; simp [← hf]
    rw [this, det_permute', det_permute, minors, SetLike.mem_coe, Ideal.mem_span_singleton]
    exact ((dvd_mul_left _ _).mul_left _).mul_left _
  · rw [Ideal.span_singleton_le_iff_mem]
    have h := minors b 0 0
    have e : P b = T (-(m : ℤ)) * ((N b).submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det := by
      rw [h]; simp [← mul_assoc]
    rw [e]
    exact Ideal.mul_mem_left _ _ (det_mem_J (fun i => N b (Fin.succAbove 0 i)) (Fin.succAbove 0)
      fun i => ⟨_, rfl⟩)

/-- Part (b), the ideal: for all finite systems of generators and all sets that generate the
relations. -/
theorem E_link (b : Braid (m + 1)) {k : ℕ} (g : Fin k → M (weight b))
    (hg : Submodule.span Λ (Set.range g) = ⊤) (A : Set (Fin k → Λ))
    (hA : Submodule.span Λ A = Rel g) : E A 1 = Ideal.span {P b} := by
  rw [determinant_ideal g _ hg (gens b) A _ hA (rel_gens b) 1, E_rows, P_rev]

/-! ### Step 4: part (c) -/

/-- The units of `Λ` are `±t^k`. -/
lemma unit_eq {u : Λ} (hu : IsUnit u) : ∃ k : ℤ, u = T k ∨ u = -T k := by
  obtain ⟨v, huv⟩ := hu.exists_right_inv
  obtain ⟨a, p, hp⟩ := LaurentPolynomial.exists_T_pow u
  obtain ⟨c, q, hq⟩ := LaurentPolynomial.exists_T_pow v
  -- a power of `t` times `u` is a polynomial that divides a power of the variable
  have hpq : p * q = Polynomial.X ^ (a + c) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow, Nat.cast_add, T_add]
    linear_combination (T (a : ℤ) * T (c : ℤ) : Λ) * huv
  obtain ⟨i, -, h⟩ := (dvd_prime_pow Polynomial.prime_X _).1 (Dvd.intro _ hpq)
  obtain ⟨w, hw⟩ := h.symm
  obtain ⟨z, hz, hz'⟩ := Polynomial.isUnit_iff.1 w.isUnit
  have hu : u = T ((i : ℤ) - a) * C z := by
    have : u = (u * T (a : ℤ)) * T (-(a : ℤ)) := by rw [mul_assoc, ← T_add]; simp
    rw [this, ← hp, ← hw, ← hz', map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C,
      sub_eq_add_neg, T_add]
    ring
  refine ⟨(i : ℤ) - a, ?_⟩
  rcases Int.isUnit_iff.1 hz with rfl | rfl
  · left; rw [hu]; simp
  · right; rw [hu]; simp

/-- The isomorphism respects the weights. -/
lemma weight_iso {b : Braid n} {c : Braid m} (ψ : G b ≃* G c)
    (h : ∀ i, ∃ j, IsConj (ψ (x b i)) (x c j)) (g : G b) : weight c (ψ g) = weight b g := by
  have : (weight c).comp ψ.toMonoidHom = weight b := LinkGroupDef.hom_ext fun i => by
    obtain ⟨j, hj⟩ := h i
    have := isConj_iff_eq.1 ((weight c).map_isConj hj)
    change weight c (ψ (x b i)) = _
    rw [this, weight_x, weight_x]
  exact DFunLike.congr_fun this g

/-- Part (c). -/
theorem P_iso (b : Braid (n + 1)) (c : Braid (m + 1)) (ψ : G b ≃* G c)
    (h : ∀ i, ∃ j, IsConj (ψ (x b i)) (x c j)) : ∃ k : ℤ, P b = T k * P c ∨ P b = -T k * P c := by
  let e : M (weight b) ≃ₗ[Λ] M (weight c) := isoEquiv ψ (weight_iso ψ h)
  -- the same ideal belongs to both modules
  have h1 : E (Set.range (N (rev c))) 1 = Ideal.span {P b} := by
    refine E_link b (fun i => e.symm (d _ (x c i))) ?_ _ ?_
    · have := congrArg (Submodule.map (e.symm : M (weight c) →ₗ[Λ] M (weight b))) (gens c)
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at this
      exact this
    · rw [rel_gens]; ext a
      rw [mem_Rel, mem_Rel, ← e.symm.map_eq_zero_iff, map_sum]; simp only [map_smul]
  have h2 : E (Set.range (N (rev c))) 1 = Ideal.span {P c} := E_link c _ (gens c) _ (rel_gens c)
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 (h2.symm.trans h1)
  obtain ⟨k, hk⟩ := unit_eq u.isUnit
  refine ⟨k, hk.imp (fun hk => ?_) fun hk => ?_⟩ <;> rw [← hu, hk, mul_comm]

/-- `grp.braids.link-polynomial.proof`. -/
theorem link_polynomial (m : ℕ) (b : Braid (m + 1)) :
    -- `β^r` reads a word for `β` from right to left, whatever the word is
    (∀ l : List (Fin (m + 1 - 1) × Bool), Action.ofWord l = b → rev b = Action.ofWord l.reverse) ∧
    -- `φ_β` is defined on `G_β`
    (∀ i, weight b (x b i) = .ofAdd (-1)) ∧
    -- (a)
    (∀ φ : FreeGroup (Fin (m + 1)) →* Multiplicative ℤ, (∀ i, φ (.of i) = .ofAdd (-1)) →
      ∀ i, d φ (act (m + 1) b (.of i)) =
        ∑ j, (B (m + 1) (rev b) : Mat (m + 1)) i j • d φ (.of j)) ∧
    -- (b) the isomorphism and the ideal `E_1`
    ((∃ e : M (weight b) ≃ₗ[Λ] (Fin (m + 1) → Λ) ⧸
          Submodule.span Λ (Set.range (1 - (B (m + 1) (rev b) : Mat (m + 1)))),
        ∀ i, e (d _ (x b i)) = Submodule.Quotient.mk (Pi.single i 1)) ∧
      ∀ (k : ℕ) (g : Fin k → M (weight b)) (A : Set (Fin k → Λ)),
        Submodule.span Λ (Set.range g) = ⊤ → Submodule.span Λ A = Rel g →
          E A 1 = Ideal.span {P b}) ∧
    -- (c)
    ∀ (m' : ℕ) (c : Braid (m' + 1)) (ψ : G b ≃* G c),
      (∀ i, ∃ j, IsConj (ψ (x b i)) (x c j)) →
        ∃ k : ℤ, P b = T k * P c ∨ P b = -T k * P c :=
  ⟨fun l hl => by rw [← hl, rev_ofWord], weight_x b, fun _ hφ => d_act hφ b,
    ⟨⟨rowsEquiv b, rowsEquiv_x b⟩, fun _ g A hg hA => E_link b g hg A hA⟩, fun _ c ψ h => P_iso b c ψ h⟩

end Arche.Lessons.Braids.LinkPolynomial
