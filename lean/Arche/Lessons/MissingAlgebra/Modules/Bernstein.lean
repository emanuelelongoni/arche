import Arche.Lessons.MissingAlgebra.Modules.Dimension

/-! Bernstein's inequality by Joseph's argument: the certificate of `ring.ore.bernstein.proof`. -/

namespace Arche.Lessons.MissingAlgebra.Modules.Bernstein
open Weyl WeylSize Dimension Leading Filter
open MvPolynomial (pderiv monomial)

noncomputable section
variable {K : Type*} [Field K] {σ : Type*}

lemma d_x (i j : σ) : (d j * x i : Op K σ) = x i * d j + poly (pderiv i (MvPolynomial.X j)) := by
  by_cases e : i = j
  · subst e
    rw [MvPolynomial.pderiv_X_self, map_one]
    refine LinearMap.ext fun q => ?_
    have : pderiv i (MvPolynomial.X i * q) = MvPolynomial.X i * pderiv i q + q := by
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, add_comm]
    exact this
  · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm e), map_zero, add_zero]
    refine LinearMap.ext fun q => ?_
    have : pderiv j (MvPolynomial.X i * q) = MvPolynomial.X i * pderiv j q := by
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne e, zero_mul, zero_add]
    exact this

/-- `[p(∂), x_i]` is the derivative of `p` in `∂`; in particular
`[∂_i^b, x_i] = b ∂_i^(b-1)`. -/
lemma poly_x (i : σ) (p : MvPolynomial σ K) :
    poly p * x i = x i * poly p + poly (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.pderiv_C, map_zero, add_zero, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact (Algebra.commutes c (x i))
  | add p q hp hq =>
    rw [map_add poly, add_mul, hp, hq, map_add (pderiv i), map_add poly, mul_add]
    exact add_add_add_comm _ _ _ _
  | mul_X p j hp =>
    have e : poly (pderiv i (p * MvPolynomial.X j)) =
        poly (pderiv i p) * d j + poly p * poly (pderiv i (MvPolynomial.X j)) := by
      rw [MvPolynomial.pderiv_mul, map_add poly, map_mul poly, map_mul poly, poly_X]
    rw [e, map_mul poly, poly_X, mul_assoc, d_x, mul_add, ← mul_assoc, hp, add_mul, mul_assoc,
      add_assoc]

/-- `[x^α ∂^β, x_i] = β_i x^α ∂^(β - e_i)`. -/
lemma mon_x (i : σ) (a : Exp σ) : (mon a * x i - x i * mon a : Op K σ) =
    (a.2 i : K) • mon (a.1, a.2 - Finsupp.single i 1) := by
  have h : (xs a.1 * x i : Op K σ) = x i * xs a.1 := LinearMap.ext fun q => by
    change monomial a.1 1 * (MvPolynomial.X i * q) = MvPolynomial.X i * (monomial a.1 1 * q)
    ring
  have e : (pderiv i (monomial a.2 1) : MvPolynomial σ K) =
      (a.2 i : K) • monomial (a.2 - Finsupp.single i 1) 1 := by
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.smul_monomial, one_mul, smul_eq_mul, mul_one]
  change xs a.1 * poly (monomial a.2 1) * x i - x i * (xs a.1 * poly (monomial a.2 1)) =
    _ • (xs a.1 * poly (monomial (a.2 - Finsupp.single i 1) 1))
  rw [mul_assoc, poly_x, mul_add, ← mul_assoc, h, mul_assoc, add_sub_cancel_left, e, map_smul,
    mul_smul_comm]

/-- `[∂_i, x^α ∂^β] = α_i x^(α - e_i) ∂^β`. -/
lemma d_mon' (i : σ) (a : Exp σ) : (d i * mon a - mon a * d i : Op K σ) =
    (a.1 i : K) • mon (a.1 - Finsupp.single i 1, a.2) := by
  have h : (mon a * d i : Op K σ) = mon (a + ex (.inr i)) := by
    change xs a.1 * ds a.2 * d i = xs (a.1 + 0) * ds (a.2 + Finsupp.single i 1)
    rw [add_zero, ds_succ, mul_assoc]
    congr 1
    rw [ds, ← poly_X, ← map_mul, ← map_mul, mul_comm]
  rw [h, d_mon, add_sub_cancel_left]

/-- The commutator that lowers the exponent of a variable: `[∂_i, D]` for `x_i` and `[D, x_i]`
for `∂_i`. -/
def low : σ ⊕ σ → Op K σ → Op K σ :=
  Sum.elim (fun i D => d i * D - D * d i) fun i D => D * x i - x i * D

/-- The generator that is used in the commutator. -/
def dual : σ ⊕ σ → σ ⊕ σ := Sum.swap

lemma low_eq (g : σ ⊕ σ) (D : Op K σ) :
    low g D = gen (dual g) * D - D * gen (dual g) ∨ low g D = D * gen (dual g) - gen (dual g) * D := by
  rcases g with i | i
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma pair_sub (a : σ ⊕ σ →₀ ℕ) (g : σ ⊕ σ) :
    Finsupp.sumFinsuppAddEquivProdFinsupp (a - Finsupp.single g 1) =
      Sum.elim (fun i => ((Finsupp.sumFinsuppAddEquivProdFinsupp a).1 - Finsupp.single i 1,
        (Finsupp.sumFinsuppAddEquivProdFinsupp a).2))
        (fun i => ((Finsupp.sumFinsuppAddEquivProdFinsupp a).1,
          (Finsupp.sumFinsuppAddEquivProdFinsupp a).2 - Finsupp.single i 1)) g := by
  classical
  rcases g with i | i <;> refine Prod.ext (Finsupp.ext fun j => ?_) (Finsupp.ext fun j => ?_)
  all_goals simp [Finsupp.single_apply]

variable [CharZero K] [Finite σ]

/-- On the coefficients of an operator the commutators are the partial derivatives. -/
lemma low_coef (g : σ ⊕ σ) (p : MvPolynomial (σ ⊕ σ) K) :
    low g (coef p : A K σ).1 = (coef (pderiv g p) : A K σ).1 := by
  let c : MvPolynomial (σ ⊕ σ) K →ₗ[K] Op K σ := (A K σ).val.toLinearMap.comp coef.toLinearMap
  have hc (p) : c p = (coef p : A K σ).1 := rfl
  have mono (a : σ ⊕ σ →₀ ℕ) : c (monomial a 1) =
      mon (Finsupp.sumFinsuppAddEquivProdFinsupp a) := by
    rw [hc, coef_monomial]
  have add (D E : Op K σ) : low g (D + E) = low g D + low g E := by
    rcases g with i | i
    · change d i * (D + E) - (D + E) * d i = (d i * D - D * d i) + (d i * E - E * d i)
      noncomm_ring
    · change (D + E) * x i - x i * (D + E) = (D * x i - x i * D) + (E * x i - x i * E)
      noncomm_ring
  have smul (r : K) (D : Op K σ) : low g (r • D) = r • low g D := by
    rcases g with i | i
    · change d i * (r • D) - (r • D) * d i = r • (d i * D - D * d i)
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    · change (r • D) * x i - x i * (r • D) = r • (D * x i - x i * D)
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [← hc, ← hc]
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, add, hp, hq, map_add, map_add]
  | monomial a r =>
    have e1 : (monomial a r : MvPolynomial (σ ⊕ σ) K) = r • monomial a 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have e2 : (pderiv g (monomial a 1) : MvPolynomial (σ ⊕ σ) K) =
        (a g : K) • monomial (a - Finsupp.single g 1) 1 := by
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.smul_monomial, one_mul, smul_eq_mul, mul_one]
    rw [e1, map_smul, smul, Derivation.map_smul, map_smul, e2, map_smul, mono, mono, pair_sub]
    congr 1
    rcases g with i | i
    · exact d_mon' i _
    · exact mon_x i _

/-- An operator lies in `B_k` exactly if its coefficients have degree at most `k`. -/
lemma coef_B {k : ℕ} (p : MvPolynomial (σ ⊕ σ) K) :
    (coef p : A K σ) ∈ BA k ↔ p ∈ Low K (σ ⊕ σ) (k + 1) := by
  constructor
  · intro h
    have le : (BA k : Submodule K (A K σ)) ≤ (Low K (σ ⊕ σ) (k + 1)).map coef.toLinearMap := by
      rw [BA_span, Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      have ha : deg a ≤ k := ha
      refine ⟨monomial (Finsupp.sumFinsuppAddEquivProdFinsupp.symm a) 1, monomial_low ?_ _, ?_⟩
      · rw [← deg_pair, AddEquiv.apply_symm_apply]; omega
      · refine (coef_monomial _).trans (Subtype.ext ?_)
        rw [AddEquiv.apply_symm_apply]; rfl
    obtain ⟨q, hq, e⟩ := le h
    rwa [← coef.injective e]
  · intro h
    refine low_induction (P := fun p => (coef p : A K σ) ∈ BA k) ?_ (fun p q hp hq => ?_)
      (fun a ha c => ?_) h
    · rw [map_zero]; exact zero_mem _
    · rw [map_add]; exact add_mem hp hq
    · have e : (monomial a c : MvPolynomial (σ ⊕ σ) K) = c • monomial a 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [e, map_smul, coef_monomial]
      exact Submodule.smul_mem _ _ (mon_mem (by rw [deg_pair]; omega))

/-- If an operator is not a constant, one of the commutators is not zero, because the
characteristic is `0`; and the commutators have smaller degree. -/
lemma commutator {k : ℕ} {D : A K σ} (hD : D ∈ BA (k + 1)) (no : D ∉ BA 0) :
    ∃ g, ∃ E : A K σ, E.1 = low g D.1 ∧ E ≠ 0 ∧ E ∈ BA k := by
  obtain ⟨p, rfl⟩ := coef.surjective D
  rw [coef_B] at hD no
  have : ∃ a : σ ⊕ σ →₀ ℕ, 1 ≤ a.degree ∧ p.coeff a ≠ 0 := by
    by_contra! h
    exact no fun a ha => h a (by omega)
  obtain ⟨a, ha, pa⟩ := this
  have a0 : a ≠ 0 := by rintro rfl; simp at ha
  obtain ⟨g, hg⟩ := Finsupp.ne_iff.mp a0
  have le : Finsupp.single g 1 ≤ a := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.mpr hg
  obtain ⟨b, rfl⟩ : ∃ b, a = b + Finsupp.single g 1 := ⟨_, (tsub_add_cancel_of_le le).symm⟩
  refine ⟨g, coef (pderiv g p), (low_coef g p).symm, fun z => ?_, ?_⟩
  · have z : pderiv g p = 0 := coef.injective (z.trans (map_zero coef).symm)
    have := congrArg (fun q => q.coeff b) z
    simp only [MvPolynomial.coeff_pderiv] at this
    refine (mul_eq_zero.mp this).elim pa fun h => ?_
    exact Nat.cast_add_one_ne_zero (R := K) (b g) (by exact_mod_cast h)
  · rw [coef_B]
    intro c hc
    rw [MvPolynomial.coeff_pderiv, hD _ (by rw [map_add, Finsupp.degree_single]; omega), zero_mul]

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (A K σ) M] [IsScalarTower K (A K σ) M]
  {V : Submodule K M}

omit [CharZero K] [Finite σ] in
lemma constant {D : A K σ} (h : D ∈ BA 0) : ∃ c : K, D = c • 1 := by
  have : (BA 0 : Submodule K (A K σ)) ≤ Submodule.span K {1} := by
    rw [BA_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, ha, rfl⟩
    have ha : deg a ≤ 0 := ha
    by_cases a0 : a = 0
    · rw [a0, monA_zero]; rfl
    · obtain ⟨g, b, e, _⟩ := peel (K := K) a0
      have := peel_deg e
      omega
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (this h)
  exact ⟨c, hc.symm⟩

/-- Step 1. If `0 ≠ D ∈ B_k`, then `D Γ_k ≠ 0`. -/
lemma acts (hV : V ≠ ⊥) (k : ℕ) : ∀ D : A K σ, D ∈ BA k →
    (∀ m ∈ Γ (σ := σ) V k, D • m = 0) → D = 0 := by
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  -- A constant that kills `V` is zero.
  have const (k : ℕ) (D : A K σ) (hD : D ∈ BA 0) (kill : ∀ m ∈ Γ (σ := σ) V k, D • m = 0) :
      D = 0 := by
    obtain ⟨c, rfl⟩ := constant hD
    have := kill v (V_le k hv)
    rw [smul_assoc, one_smul] at this
    rw [(smul_eq_zero.mp this).resolve_right v0, zero_smul]
  induction k with
  | zero => exact const 0
  | succ k ih =>
    intro D hD kill
    by_cases no : D ∈ BA 0
    · exact const _ D no kill
    obtain ⟨g, E, hE, E0, mem⟩ := commutator hD no
    -- `D y` and `y D` kill `Γ_(k-1)`, where `y` is the generator used in the commutator.
    let y : A K σ := genA (dual g)
    refine absurd (ih E mem fun m hm => ?_) E0
    have h1 : (y * D) • m = 0 := by
      rw [mul_smul, kill m (Γ_mono (Nat.le_succ k) hm), smul_zero]
    have h2 : (D * y) • m = 0 := by
      rw [mul_smul]
      refine kill _ ?_
      have := smul_Γ (genA_mem (K := K) (dual g)) hm
      rwa [add_comm] at this
    rcases low_eq g D.1 with e | e
    · have : E + D * y = y * D := Subtype.ext (by
        change E.1 + D.1 * gen (dual g) = gen (dual g) * D.1
        rw [hE, e, sub_add_cancel])
      have := congrArg (· • m) this
      simpa only [add_smul, h1, h2, add_zero] using this
    · have : E + y * D = D * y := Subtype.ext (by
        change E.1 + gen (dual g) * D.1 = D.1 * gen (dual g)
        rw [hE, e, sub_add_cancel])
      have := congrArg (· • m) this
      simpa only [add_smul, h1, h2, add_zero] using this

end

open Polynomial in
lemma natDegree_scale {F : Type*} [Field F] (h : F[X]) {c : F} (hc : c ≠ 0) :
    (h.comp (C c * X)).natDegree = h.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X c hc, mul_one]

/-- If the members of `U` are determined by what they do from `V` to `W`, then
`dim U ≤ dim V · dim W`. -/
lemma few {K E M : Type*} [Field K] [AddCommMonoid E] [Module K E] [AddCommGroup M] [Module K M]
    (act : E →ₗ[K] M →ₗ[K] M) (U : Submodule K E) (V W : Submodule K M) [Module.Finite K V]
    [Module.Finite K W] (h : ∀ D ∈ U, ∀ m ∈ V, act D m ∈ W)
    (inj : ∀ D ∈ U, ∀ D' ∈ U, (∀ m ∈ V, act D m = act D' m) → D = D') :
    Module.finrank K U ≤ Module.finrank K V * Module.finrank K W := by
  let f : U →ₗ[K] V →ₗ[K] W :=
    { toFun := fun D => (act D.1).restrict (h D.1 D.2)
      map_add' := fun D D' => by ext m; simp
      map_smul' := fun c D => by ext m; simp }
  have hf : Function.Injective f := fun D D' e =>
    Subtype.ext (inj D.1 D.2 D'.1 D'.2 fun m hm =>
      congrArg Subtype.val (LinearMap.congr_fun e ⟨m, hm⟩))
  rw [← Module.finrank_linearMap K K V W]
  exact LinearMap.finrank_le_finrank_of_injective hf

section
variable {K : Type*} [Field K] [CharZero K] {σ : Type*} [Fintype σ] {M : Type*}
  [AddCommGroup M] [Module K M] [Module (A K σ) M] [IsScalarTower K (A K σ) M]
  {V : Submodule K M}

lemma finrank_BA (k : ℕ) : Module.finrank K (BA k : Submodule K (A K σ)) =
    (2 * Fintype.card σ + k).choose (2 * Fintype.card σ) := by
  rw [← finrank_B (K := K) (σ := σ) k, ← BA_map]
  exact (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq

omit [CharZero K] [Fintype σ] in
lemma maps (k : ℕ) (D : A K σ) (hD : D ∈ BA k) (m : M) (hm : m ∈ Γ (σ := σ) V k) :
    smulA (K := K) (σ := σ) (M := M) D m ∈ Γ (σ := σ) V (2 * k) := by
  have := smul_Γ hD hm
  rwa [← two_mul] at this

lemma separates (ne : V ≠ ⊥) (k : ℕ) (D : A K σ) (hD : D ∈ BA k) (D' : A K σ) (hD' : D' ∈ BA k)
    (h : ∀ m ∈ Γ (σ := σ) V k,
      smulA (K := K) (σ := σ) (M := M) D m = smulA (K := K) (σ := σ) (M := M) D' m) : D = D' := by
  have mem : D + (-1 : K) • D' ∈ BA k := (BA k).add_mem hD ((BA k).smul_mem _ hD')
  have zero := acts ne k _ mem fun m hm => by
    have h : D • m = D' • m := h m hm
    rw [add_smul (R := A K σ), smul_assoc, h, neg_one_smul, add_neg_cancel]
  refine Subtype.ext (LinearMap.ext fun q => ?_)
  have z : D.1 q + (-1 : K) • D'.1 q = 0 := congrArg (fun E : A K σ => E.1 q) zero
  rwa [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at z

/-- Step 2. `dim B_k ≤ dim Γ_k · dim Γ_(2k)`. -/
lemma bound_BA (hV : V.FG) (ne : V ≠ ⊥) (k : ℕ) :
    Module.finrank K (BA (K := K) (σ := σ) k) ≤
      Module.finrank K (Γ (σ := σ) V k) * Module.finrank K (Γ (σ := σ) V (2 * k)) :=
  have := Module.Finite.iff_fg.mpr (finite_Γ (σ := σ) hV k)
  have := Module.Finite.iff_fg.mpr (finite_Γ (σ := σ) hV (2 * k))
  few (E := A K σ) (M := M) (smulA (K := K) (σ := σ) (M := M)) (BA k)
    (Γ (σ := σ) V k) (Γ (σ := σ) V (2 * k)) (maps k) (separates ne k)

/-- Step 2. `C(2n + k, 2n) ≤ dim Γ_k · dim Γ_(2k)`. -/
lemma bound (hV : V.FG) (ne : V ≠ ⊥) (k : ℕ) :
    (2 * Fintype.card σ + k).choose (2 * Fintype.card σ) ≤
      Module.finrank K (Γ (σ := σ) V k) * Module.finrank K (Γ (σ := σ) V (2 * k)) :=
  (finrank_BA (K := K) (σ := σ) k).symm.trans_le (bound_BA hV ne k)

open Polynomial in
/-- Step 2. The degree of the counting polynomial is at least `n`. -/
lemma lower (hV : V.FG) (ne : V ≠ ⊥) {h : ℚ[X]} (c : Counts σ V h) :
    Fintype.card σ ≤ h.natDegree := by
  let N := 2 * Fintype.card σ
  have : (preHilbertPoly ℚ N 0).natDegree ≤ (h * h.comp (C (2 : ℚ) * X)).natDegree := by
    apply degree_le
    filter_upwards [c, (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)).eventually c] with k h1 h2
    have e : (preHilbertPoly ℚ N 0).eval (k : ℚ) = ((N + k).choose N : ℚ) := by
      rw [preHilbertPoly_eq_choose_add_sub (F := ℚ) N (Nat.zero_le (k + N)), Nat.sub_zero, add_comm]
    rw [e]
    refine ⟨by positivity, ?_⟩
    have := bound (σ := σ) hV ne k
    simp only [id] at h2
    push_cast at h2
    rw [eval_mul, eval_comp, eval_mul, eval_C, eval_X, ← h1, ← h2]
    exact_mod_cast this
  rw [natDegree_preHilbertPoly] at this
  have := this.trans natDegree_mul_le
  rw [natDegree_scale h (two_ne_zero : (2 : ℚ) ≠ 0)] at this
  omega

end

/-- ring.ore.bernstein.proof. For a finitely generated module `M ≠ 0` over the Weyl algebra
`A_n` one has `n ≤ d(M) ≤ 2n`, where `d(M)` is the degree of the polynomial that counts
`Γ_k = B_k V` for every `V` of finite dimension with `A_n V = M`. If `n ≥ 1`, then `M` has
infinite dimension over `K`. -/
theorem bernstein (K : Type*) [Field K] [CharZero K] (n : ℕ) (M : Type*)
    [AddCommGroup M] [Module K M] [Module (A K (Fin n)) M] [IsScalarTower K (A K (Fin n)) M]
    [Module.Finite (A K (Fin n)) M] [Nontrivial M] :
    (∀ V : Submodule K M, V.FG → Submodule.span (A K (Fin n)) (V : Set M) = ⊤ →
      (∃ h, Counts (Fin n) V h) ∧
        ∀ h, Counts (Fin n) V h → h.natDegree = dim K (Fin n) M) ∧
    n ≤ dim K (Fin n) M ∧ dim K (Fin n) M ≤ 2 * n ∧ (1 ≤ n → ¬ Module.Finite K M) := by
  have ne {V : Submodule K M} (gen : Submodule.span (A K (Fin n)) (V : Set M) = ⊤) : V ≠ ⊥ := by
    rintro rfl
    rw [Submodule.bot_coe, Submodule.span_singleton_eq_bot.mpr rfl] at gen
    exact bot_ne_top gen
  obtain ⟨V, hV, gen⟩ := exists_V K (Fin n) M
  obtain ⟨h, c, up⟩ := exists_counts (σ := Fin n) hV
  have down := lower hV (ne gen) c
  rw [Fintype.card_fin] at up down
  have eq := dim_eq hV gen c
  refine ⟨fun V hV gen => ⟨(exists_counts hV).imp fun _ h => h.1, fun h c => dim_eq hV gen c⟩,
    eq ▸ down, eq ▸ up, fun hn fin => ?_⟩
  -- If `M` had finite dimension, `Γ_k = M` for `V = M`, and the degree would be `0`.
  have top (k : ℕ) : Γ (σ := Fin n) (⊤ : Submodule K M) k = ⊤ := top_le_iff.mp (V_le k)
  have c : Counts (Fin n) (⊤ : Submodule K M)
      (Polynomial.C (Module.finrank K (⊤ : Submodule K M) : ℚ)) :=
    Eventually.of_forall fun k => by rw [top, Polynomial.eval_C]
  have := dim_eq Module.Finite.fg_top (by simp) c
  rw [Polynomial.natDegree_C] at this
  omega

end Arche.Lessons.MissingAlgebra.Modules.Bernstein
