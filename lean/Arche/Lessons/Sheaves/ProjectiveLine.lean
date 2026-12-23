import Arche.Lessons.Sheaves.LineSheaf
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Certificate for `x.top.sheaves.projective-line.solution`: twisted functions on the projective
line, sorted by the powers of `z`. -/

namespace Arche.Lessons.Sheaves.ProjectiveLine
open TopologicalSpace LaurentPolynomial LineSheaf Module

variable {K : Type} [Field K]

/-- `(f, g) ↦ f - z^n g` for `f ∈ K[z]`, `g ∈ K[z⁻¹]`. Its kernel is the space of all pairs with
`f = z^n g`, and its image is the space of all `f - z^n g`. -/
noncomputable def D (K : Type) [Field K] (n : ℤ) : PolyPos K × PolyNeg K →ₗ[K] K[T;T⁻¹] :=
  (PolyPos K).subtype.comp (LinearMap.fst K _ _) -
    (LinearMap.mulLeft K (T n)).comp ((PolyNeg K).subtype.comp (LinearMap.snd K _ _))

lemma D_apply (n : ℤ) (x : PolyPos K × PolyNeg K) : D K n x = x.1.1 - T n * x.2.1 := rfl

/-- A coordinate map gives a basis. -/
lemma exists_basis {S M : Type} [AddCommGroup M] [Module K M] (φ : M →ₗ[K] S →₀ K)
    (hφ : Function.Injective φ) (v : S → M) (hv : ∀ k, φ (v k) = Finsupp.single k 1) :
    ∃ b : Basis S K M, ∀ k, b k = v k := by
  have hc : φ.comp (Finsupp.linearCombination K v) = LinearMap.id := by
    ext1 k
    ext1
    simp [hv]
  have hs : Function.Surjective φ := fun c =>
    ⟨Finsupp.linearCombination K v c, congrArg (fun ψ => ψ c) hc⟩
  refine ⟨Basis.ofRepr (LinearEquiv.ofBijective φ ⟨hφ, hs⟩), fun k => hφ ?_⟩
  rw [hv]
  exact (LinearEquiv.ofBijective φ ⟨hφ, hs⟩).apply_symm_apply (Finsupp.single k 1)

/-- The coefficients at the places in `S`. -/
noncomputable def coeffs (S : Set ℤ) : K[T;T⁻¹] →ₗ[K] S →₀ K :=
  (Finsupp.lsubtypeDomain S).comp (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

lemma coeffs_apply (S : Set ℤ) (f : K[T;T⁻¹]) (k : S) : coeffs S f k = f.coeff k.1 := rfl

lemma coeffs_T (S : Set ℤ) (k : S) : coeffs S (T k.1 : K[T;T⁻¹]) = Finsupp.single k 1 := by
  classical
  ext l
  rw [coeffs_apply, T_apply, Finsupp.single_apply]
  exact if_congr Subtype.ext_iff.symm rfl rfl

/-- The pair `(z^k, z^{k-n})` for `0 ≤ k ≤ n`. -/
noncomputable def pair (n : ℤ) (k : Set.Icc 0 n) : LinearMap.ker (D K n) :=
  ⟨(⟨T k.1, T_mem_pos k.2.1⟩, ⟨T (k.1 - n), T_mem_neg (by have := k.2.2; omega)⟩), by
    rw [LinearMap.mem_ker, D_apply, ← T_add, add_sub_cancel, sub_self]⟩

/-- Step 1: the pairs correspond to the intersection of `K[z]` and `z^n K[z⁻¹]`, and the `z^k` with
`0 ≤ k ≤ n` are a basis. -/
lemma kernel_basis (n : ℤ) : ∃ b : Basis (Set.Icc 0 n) K (LinearMap.ker (D K n)),
    ∀ k, b k = pair n k := by
  refine exists_basis ((coeffs (Set.Icc 0 n)).comp ((PolyPos K).subtype.comp
    ((LinearMap.fst K _ _).comp (LinearMap.ker (D K n)).subtype))) ?_ (pair n) fun k => ?_
  · rw [injective_iff_map_eq_zero]
    rintro ⟨⟨f, g⟩, h⟩ h0
    have h : f.1 = T n * g.1 := sub_eq_zero.1 h
    have hf : f.1 = 0 := by
      ext k
      by_cases hk : k ∈ Set.Icc 0 n
      · exact congrArg (fun c => c ⟨k, hk⟩) h0
      · rcases lt_or_ge k 0 with h1 | h1
        · exact mem_pos.1 f.2 k h1
        · have h2 : n < k := by
            by_contra h2; exact hk ⟨h1, not_lt.1 h2⟩
          rw [h, coeff_T_mul]
          exact mem_neg.1 g.2 _ (by omega)
    have hg : g.1 = 0 := (isUnit_T n).mul_right_eq_zero.1 (h.symm.trans hf)
    exact Subtype.ext (Prod.ext (Subtype.ext hf) (Subtype.ext hg))
  · exact coeffs_T _ k

/-- Step 1: `f` is in `K[z] + z^n K[z⁻¹]` iff no `z^k` with `n < k < 0` occurs in it. -/
lemma mem_range (n : ℤ) (f : K[T;T⁻¹]) :
    f ∈ LinearMap.range (D K n) ↔ ∀ k, n < k → k < 0 → f.coeff k = 0 := by
  classical
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩ k h1 h2
    have e : (D K n (a, b)).coeff k = a.1.coeff k - (T n * b.1).coeff k := by
      rw [D_apply, AddMonoidAlgebra.coeff_sub]; rfl
    rw [e, coeff_T_mul, mem_pos.1 a.2 k h2, mem_neg.1 b.2 (k - n) (by omega), sub_zero]
  · intro h
    rw [expand f]
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
    have hk0 : ¬ (n < k ∧ k < 0) := fun h' => Finsupp.mem_support_iff.1 hk (h k h'.1 h'.2)
    by_cases h0 : 0 ≤ k
    · exact ⟨(⟨T k, T_mem_pos h0⟩, 0), by rw [D_apply]; simp⟩
    · refine ⟨(0, -⟨T (k - n), T_mem_neg (by omega)⟩), ?_⟩
      rw [D_apply]
      change (0 : K[T;T⁻¹]) - T n * -T (k - n) = T k
      rw [mul_neg, sub_neg_eq_add, zero_add, ← T_add, add_sub_cancel]

/-- Step 1: the classes of the `z^k` with `n < k < 0` are a basis of the quotient. -/
lemma quotient_basis (n : ℤ) :
    ∃ b : Basis (Set.Ioo n 0) K (K[T;T⁻¹] ⧸ LinearMap.range (D K n)),
      ∀ k, b k = Submodule.Quotient.mk (T k.1) := by
  have hk : LinearMap.ker (coeffs (K := K) (Set.Ioo n 0)) = LinearMap.range (D K n) := by
    ext f
    rw [mem_range, LinearMap.mem_ker]
    exact ⟨fun h k h1 h2 => congrArg (fun c => c ⟨k, h1, h2⟩) h,
      fun h => Finsupp.ext fun k => h k.1 k.2.1 k.2.2⟩
  refine exists_basis ((LinearMap.range (D K n)).liftQ (coeffs (Set.Ioo n 0)) hk.ge) ?_ _
    fun k => coeffs_T _ k
  rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hk, Submodule.mkQ_map_self]

/-! ### Step 2: the cohomology of a cover with two sets -/

section TwoSets
variable {X : Type} [TopologicalSpace X] {F : Presheaf X} {U : Fin 2 → Opens X} {n : ℤ}
  (e₁ : PolyPos K ≃+ F.sec (U 0)) (e₂ : PolyNeg K ≃+ F.sec (U 1)) (e₁₂ : K[T;T⁻¹] ≃+ F.sec (U 0 ⊓ U 1))

/-- A pair `(f, g)` as a family of sections over `U_1` and `U_2`. -/
def two (s : F.sec (U 0)) (t : F.sec (U 1)) : ∀ i : Fin 2, F.sec (U i)
  | 0 => s
  | 1 => t

variable (h₁ : ∀ f, F.res inf_le_left (e₁ f) = e₁₂ f.1)
  (h₂ : ∀ g, F.res inf_le_right (e₂ g) = e₁₂ (T n * g.1))
include h₁ h₂

/-- A family is a cocycle of degree `0` iff `f = z^n g` on the intersection. -/
lemma cocycle_iff (x : PolyPos K × PolyNeg K) :
    δ F U 0 (zeroCochain (two (e₁ x.1) (e₂ x.2))) = 0 ↔ D K n x = 0 := by
  rw [δ_zeroCochain_eq_zero_iff, D_apply, sub_eq_zero, ← e₁₂.injective.eq_iff, ← h₁, ← h₂]
  constructor
  · exact fun h => h 0 1
  · intro h i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact h
    · have := congrArg (F.res (le_inf inf_le_right inf_le_left : U 1 ⊓ U 0 ≤ U 0 ⊓ U 1)) h
      rw [F.res_res, F.res_res] at this
      exact this.symm
    · rfl

/-- `Ȟ^0` is the space of all pairs with `f = z^n g`. -/
lemma H0_equiv : Nonempty (H F U 0 ≃+ LinearMap.ker (D K n)) := by
  let φ : LinearMap.ker (D K n) →+ (δ F U 0).ker := AddMonoidHom.mk'
    (fun x => ⟨zeroCochain (two (e₁ x.1.1) (e₂ x.1.2)), (cocycle_iff e₁ e₂ e₁₂ h₁ h₂ x.1).2 x.2⟩)
    fun x y => by
      apply Subtype.ext; apply Subtype.ext; funext i
      have : ∀ j, two (e₁ (x.1.1 + y.1.1)) (e₂ (x.1.2 + y.1.2)) j =
          two (e₁ x.1.1) (e₂ x.1.2) j + two (e₁ y.1.1) (e₂ y.1.2) j := by
        intro j; fin_cases j
        · exact map_add e₁ _ _
        · exact map_add e₂ _ _
      exact (congrArg _ (this _)).trans ((F.res (inter_le U i 0)).map_add _ _)
  have hφ : Function.Bijective φ := by
    constructor
    · intro x y h
      have h' : ∀ j, two (e₁ x.1.1) (e₂ x.1.2) j = two (e₁ y.1.1) (e₂ y.1.2) j := by
        intro j
        have := congrArg (F.res (le_inter_const j))
          (congrFun (congrArg (fun z => z.1.1) h) (fun _ => j))
        exact (F.res_self le_rfl _).symm.trans
          (((F.res_res _ _ _).symm.trans (this.trans (F.res_res _ _ _))).trans (F.res_self le_rfl _))
      exact Subtype.ext (Prod.ext (e₁.injective (h' 0)) (e₂.injective (h' 1)))
    · rintro ⟨c, hc⟩
      obtain ⟨g, rfl⟩ := zeroCochain_surjective c
      have hg : two (e₁ (e₁.symm (g 0))) (e₂ (e₂.symm (g 1))) = g := by
        funext j; fin_cases j
        · exact e₁.apply_symm_apply _
        · exact e₂.apply_symm_apply _
      refine ⟨⟨(e₁.symm (g 0), e₂.symm (g 1)), (cocycle_iff e₁ e₂ e₁₂ h₁ h₂ _).1 ?_⟩,
        Subtype.ext (congrArg zeroCochain hg)⟩
      exact (congrArg (fun g => δ F U 0 (zeroCochain g)) hg).trans hc
  exact ⟨((QuotientAddGroup.quotientAddEquivOfEq B_zero.symm).trans
    QuotientAddGroup.quotientBot).trans (AddEquiv.ofBijective φ hφ).symm⟩

omit h₁ h₂ in
/-- For two sets a cocycle of degree `1` is an arbitrary section over `U_1 ∩ U_2`. -/
lemma exists_cocycle (s : F.sec (U 0 ⊓ U 1)) : ∃ f : Z1 F U, f.1 0 1 = s := by
  let f : ∀ i j : Fin 2, F.sec (U i ⊓ U j)
    | 0, 0 => 0
    | 0, 1 => s
    | 1, 0 => -F.res (le_inf inf_le_right inf_le_left) s
    | 1, 1 => 0
  refine ⟨⟨f, fun i j k => ?_⟩, rfl⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [f]

/-- A cochain of degree `1` is a coboundary iff it is a difference `f - z^n g`. -/
lemma class_zero_iff (f : Z1 F U) :
    cls F U f = 0 ↔ e₁₂.symm (f.1 0 1) ∈ LinearMap.range (D K n) := by
  rw [cls_eq_zero_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(-e₁.symm (g 0), -e₂.symm (g 1)), e₁₂.injective ?_⟩
    rw [e₁₂.apply_symm_apply, hg, D_apply, map_sub, ← h₁, ← h₂, map_neg, map_neg, map_neg, map_neg,
      e₁.apply_symm_apply, e₂.apply_symm_apply]
    abel
  · rintro ⟨x, hx⟩
    have h01 : f.1 0 1 = F.res inf_le_right (-e₂ x.2) - F.res inf_le_left (-e₁ x.1) := by
      rw [← e₁₂.apply_symm_apply (f.1 0 1), ← hx, D_apply, map_sub, ← h₁, ← h₂, map_neg, map_neg]
      abel
    refine ⟨two (-e₁ x.1) (-e₂ x.2), fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · exact (Z1.self f.2 0).trans (sub_self _).symm
    · exact h01
    · have h := Z1.symm f.2 (i := 0) (j := 1) (V := U 1 ⊓ U 0)
        (le_inf inf_le_right inf_le_left) le_rfl
      rw [F.res_self, h01, map_sub, F.res_res, F.res_res, neg_sub] at h
      exact h
    · exact (Z1.self f.2 1).trans (sub_self _).symm

/-- `Ȟ^1` is the quotient of `K[z, z⁻¹]` by the space of all `f - z^n g`. -/
lemma H1_equiv : Nonempty (H F U 1 ≃+ K[T;T⁻¹] ⧸ LinearMap.range (D K n)) := by
  let φ : Z1 F U →+ K[T;T⁻¹] ⧸ LinearMap.range (D K n) := AddMonoidHom.mk'
    (fun f => Submodule.Quotient.mk (e₁₂.symm (f.1 0 1))) fun f g => by
      rw [← Submodule.Quotient.mk_add, ← map_add]; rfl
  have hφ : Function.Surjective φ := fun q => by
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨f, hf⟩ := exists_cocycle (F := F) (U := U) (e₁₂ p)
    exact ⟨f, congrArg Submodule.Quotient.mk (by rw [hf, e₁₂.symm_apply_apply])⟩
  have hk : (cls F U).ker = φ.ker := by
    ext f
    exact (class_zero_iff e₁ e₂ e₁₂ h₁ h₂ f).trans (Submodule.Quotient.mk_eq_zero _).symm
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective _ (cls_surjective F U)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hk).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ))⟩

end TwoSets

/-- Certifies `x.top.sheaves.projective-line.solution`: for every field `K` and every `n ∈ ℤ` the
space of the pairs `(f, g)` with `f ∈ K[z]`, `g ∈ K[z⁻¹]`, `f = z^n g` has the basis `z^k`,
`0 ≤ k ≤ n`, and the dimension `max(0, n+1)`; the quotient of `K[z, z⁻¹]` by all `f - z^n g` has the
classes of the `z^k`, `n < k < 0`, as a basis, and the dimension `max(0, -n-1)`; the difference is
`n + 1`. They are `Ȟ^0` and `Ȟ^1` of the cover of the projective line by `{z ≠ ∞}` and `{z ≠ 0}` with
values in the line bundle with the transition function `z^n`. -/
theorem certify (K : Type) [Field K] (n : ℤ) :
    (∀ x : PolyPos K × PolyNeg K, x ∈ LinearMap.ker (D K n) ↔ x.1.1 = T n * x.2.1) ∧
    ((∃ b : Basis (Set.Icc 0 n) K (LinearMap.ker (D K n)),
        ∀ k, (b k).1.1.1 = T k.1 ∧ (b k).1.2.1 = T (k.1 - n)) ∧
      FiniteDimensional K (LinearMap.ker (D K n)) ∧
      (finrank K (LinearMap.ker (D K n)) : ℤ) = max 0 (n + 1)) ∧
    ((∃ b : Basis (Set.Ioo n 0) K (K[T;T⁻¹] ⧸ LinearMap.range (D K n)),
        ∀ k, b k = Submodule.Quotient.mk (T k.1)) ∧
      FiniteDimensional K (K[T;T⁻¹] ⧸ LinearMap.range (D K n)) ∧
      (finrank K (K[T;T⁻¹] ⧸ LinearMap.range (D K n)) : ℤ) = max 0 (-n - 1)) ∧
    (finrank K (LinearMap.ker (D K n)) : ℤ) -
      finrank K (K[T;T⁻¹] ⧸ LinearMap.range (D K n)) = n + 1 ∧
    ((lineSheaf K n).IsSheaf ∧ ⨆ i, cover K i = ⊤ ∧
      Nonempty (H (lineSheaf K n) (cover K) 0 ≃+ LinearMap.ker (D K n)) ∧
      Nonempty (H (lineSheaf K n) (cover K) 1 ≃+ K[T;T⁻¹] ⧸ LinearMap.range (D K n))) := by
  obtain ⟨b, hb⟩ := kernel_basis (K := K) n
  obtain ⟨c, hc⟩ := quotient_basis (K := K) n
  have d1 : (finrank K (LinearMap.ker (D K n)) : ℤ) = max 0 (n + 1) := by
    rw [finrank_eq_nat_card_basis b, Nat.card_coe_set_eq, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    omega
  have d2 : (finrank K (K[T;T⁻¹] ⧸ LinearMap.range (D K n)) : ℤ) = max 0 (-n - 1) := by
    rw [finrank_eq_nat_card_basis c, Nat.card_coe_set_eq, ← Finset.coe_Ioo, Set.ncard_coe_finset, Int.card_Ioo]
    omega
  obtain ⟨e₁, e₂, e₁₂, h₁, h₂⟩ := trivialisations K n
  refine ⟨fun x => sub_eq_zero, ⟨⟨b, fun k => ?_⟩, Module.Finite.of_basis b, d1⟩,
    ⟨⟨c, hc⟩, Module.Finite.of_basis c, d2⟩, by rw [d1, d2]; omega,
    functions_isSheaf _, cover_eq, H0_equiv e₁ e₂ e₁₂ h₁ h₂, H1_equiv e₁ e₂ e₁₂ h₁ h₂⟩
  rw [hb]
  exact ⟨rfl, rfl⟩

end Arche.Lessons.Sheaves.ProjectiveLine
