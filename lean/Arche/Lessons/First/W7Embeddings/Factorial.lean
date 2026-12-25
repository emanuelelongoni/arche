import Arche.Lessons.First.W7Embeddings.SplittingUnique
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.Separable

/-!
# The degree of a splitting field divides a factorial

Certifies `fld.embeddings.factorial.proof`, by induction on the degree for all fields at once.
-/

namespace Arche.Lessons.First.W7Embeddings.Factorial

open Polynomial IntermediateField W7Extensions W7Extensions.OneElement
  W7Extensions.MinimalPolynomial
open SplittingUnique (IsSplittingFieldOf)
open Module (finrank)
open scoped Nat

universe u v

section Lemmas
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- If the roots of `f` outside `M` are roots of `h`, then `L` is generated over `M` by the roots of
`h`. -/
theorem generated_over {f : K[X]} (hL : IsSplittingFieldOf f L) (M : IntermediateField K L) {h : M[X]}
    (hs : (h.map (algebraMap M L)).Splits)
    (hr : ∀ x ∈ f.rootSet L, x ∈ M ∨ x ∈ h.rootSet L) : IsSplittingFieldOf h L := by
  refine ⟨hs, ?_⟩
  have : (adjoin M (h.rootSet L)).restrictScalars K = ⊤ := by
    rw [eq_top_iff, ← hL.2, adjoin_le_iff]
    intro x hx
    rcases hr x hx with hM | hh
    · exact (adjoin M (h.rootSet L)).algebraMap_mem ⟨x, hM⟩
    · exact subset_adjoin M _ hh
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ (adjoin M (h.rootSet L)).restrictScalars K := this ▸ mem_top
  exact hx

/-- The degrees multiply in the tower `K ⊆ M ⊆ L`. -/
theorem degrees (M : IntermediateField K L) (fin : FiniteDimensional K L) :
    finrank K L = finrank M L * finrank K M :=
  (ProductBasis.product_basis (K := K) (M := M) (L := L)).2.2 fin

theorem tower (M : IntermediateField K L) {p q : ℕ}
    (hM : FiniteDimensional K M ∧ finrank K M ∣ p) (hL : FiniteDimensional M L ∧ finrank M L ∣ q) :
    FiniteDimensional K L ∧ finrank K L ∣ q * p := by
  have h := ProductBasis.product_basis (K := K) (M := M) (L := L)
  have fin := h.2.1.2 ⟨hL.1, hM.1⟩
  exact ⟨fin, degrees M fin ▸ mul_dvd_mul hL.2 hM.2⟩

/-- Step 1. In degree 1 the root lies in `K`, so `L = K`. -/
theorem step1 {f : K[X]} (hf : f.natDegree = 1) (hL : IsSplittingFieldOf f L) :
    FiniteDimensional K L ∧ finrank K L = 1 := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have h1 : f.coeff 1 ≠ 0 := by rw [← hf]; exact leadingCoeff_ne_zero.2 hf0
  have top : (⊥ : IntermediateField K L) = ⊤ := by
    rw [eq_top_iff, ← hL.2, adjoin_le_iff]
    intro x hx
    have := (mem_rootSet_of_ne hf0).1 hx
    rw [aeval_eq_sum_range, hf] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Algebra.smul_def] at this
    refine mem_bot.2 ⟨-f.coeff 0 / f.coeff 1, ?_⟩
    have h1' : algebraMap K L (f.coeff 1) ≠ 0 := by simpa using h1
    rw [map_div₀, map_neg, div_eq_iff h1']
    linear_combination -this
  have h1 : finrank K L = 1 := bot_eq_top_iff_finrank_eq_one.1 top
  exact ⟨Module.finite_of_finrank_pos (by omega), h1⟩

end Lemmas

/-- The claim for one degree `n`, for all fields in one universe. -/
def Claim (n : ℕ) : Prop :=
  ∀ (K L : Type v) [Field K] [Field L] [Algebra K L] (f : K[X]), f.natDegree = n →
    IsSplittingFieldOf f L → FiniteDimensional K L ∧ finrank K L ∣ n !

section Steps
variable {K L : Type v} [Field K] [Field L] [Algebra K L] {f : K[X]} {n : ℕ}

/-- Step 2. An irreducible polynomial: take out one root. -/
theorem step2 (hn : 2 ≤ n) (ih : Claim.{v} (n - 1)) (hf : f.natDegree = n)
    (hL : IsSplittingFieldOf f L) (irr : Irreducible f) :
    FiniteDimensional K L ∧ finrank K L ∣ n ! := by
  obtain ⟨a, ha⟩ := hL.1.exists_eval_eq_zero (by
    rw [degree_map, degree_eq_natDegree irr.ne_zero, hf]
    exact_mod_cast (by omega : n ≠ 0))
  have hfa : aeval a f = 0 := by rwa [eval_map, ← aeval_def] at ha
  have alg : IsAlgebraic K a := ⟨f, irr.ne_zero, hfa⟩
  have hm := generates_minpoly alg
  -- `f` is a constant times the minimal polynomial of `a`
  have deg : finrank K K⟮a⟯ = n := by
    obtain ⟨u, hu⟩ := (hm.2 f).1 hfa
    have unit := (irr.isUnit_or_isUnit hu).resolve_left (not_unit hm)
    rw [finrank_eq alg, ← hf]
    conv_rhs => rw [hu]
    rw [natDegree_mul hm.1.ne_zero unit.ne_zero, natDegree_eq_zero_of_isUnit unit, add_zero]
  -- `f = (X - a) h` over `K(a)`
  have root : (f.map (algebraMap K K⟮a⟯)).IsRoot (OneRoot.gen K a) := by
    rw [IsRoot, eval_map, ← OneRoot.val_eq]
    exact Subtype.ext hfa
  obtain ⟨h, hh⟩ := dvd_iff_isRoot.2 root
  have hf0 : f.map (algebraMap K K⟮a⟯) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K K⟮a⟯).injective).2 irr.ne_zero
  have h0 : h ≠ 0 := by rintro rfl; exact hf0 (by rw [hh, mul_zero])
  have hdeg : h.natDegree = n - 1 := by
    have := congrArg natDegree hh
    rw [natDegree_map, hf, natDegree_mul (X_sub_C_ne_zero _) h0, natDegree_X_sub_C] at this
    omega
  have hhL : f.map (algebraMap K L) = (X - C a) * h.map (algebraMap K⟮a⟯ L) := by
    rw [IsScalarTower.algebraMap_eq K K⟮a⟯ L, ← Polynomial.map_map, hh, Polynomial.map_mul]
    simp
  have split : IsSplittingFieldOf h L := by
    refine generated_over hL K⟮a⟯ (splits_X_sub_C_mul_iff.1 (hhL ▸ hL.1)) fun x hx => ?_
    have hx' := (mem_rootSet_of_ne irr.ne_zero).1 hx
    rw [aeval_def, ← eval_map, hhL, eval_mul, mul_eq_zero] at hx'
    rcases hx' with hx' | hx'
    · left
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hx'
      exact hx' ▸ mem_adjoin_simple_self K a
    · right
      rw [mem_rootSet_of_ne h0, aeval_def, ← eval_map]
      exact hx'
  have := tower K⟮a⟯ ⟨finite_field hm, deg.dvd⟩ (ih K⟮a⟯ L h hdeg split)
  rwa [mul_comm, Nat.mul_factorial_pred (by omega)] at this

/-- Step 3. The field `M` generated over `K` by the roots of `g` is a splitting field of `g`. -/
theorem middle_field {g : K[X]} (g0 : g ≠ 0) (gs : (g.map (algebraMap K L)).Splits)
    (M : IntermediateField K L) (hM : M = adjoin K (g.rootSet L)) : IsSplittingFieldOf g M := by
  have sub : g.rootSet L ⊆ M := hM ▸ subset_adjoin K _
  refine ⟨splits_of_splits gs fun x hx => sub hx, ?_⟩
  rw [eq_top_iff]
  rintro x -
  rw [← mem_lift]
  have le : M ≤ lift (adjoin K (g.rootSet M)) := by
    conv_lhs => rw [hM]
    refine adjoin_le_iff.2 fun y hy => ?_
    refine (mem_lift (⟨y, sub hy⟩ : M)).2 (subset_adjoin K _ ?_)
    rw [mem_rootSet_of_ne g0] at hy ⊢
    apply (algebraMap M L).injective
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hy
  exact le x.2

/-- Step 3. A product of two polynomials: split one factor after the other. -/
theorem step3 {g h : K[X]} (hp : 0 < g.natDegree) (hq : 0 < h.natDegree)
    (ih : ∀ m, 1 ≤ m → m < n → Claim.{v} m) (hf : f.natDegree = n)
    (hL : IsSplittingFieldOf f L) (hgh : f = g * h) :
    FiniteDimensional K L ∧ finrank K L ∣ n ! := by
  have g0 : g ≠ 0 := by rintro rfl; simp at hp
  have h0 : h ≠ 0 := by rintro rfl; simp at hq
  have hn : g.natDegree + h.natDegree = n := by rw [← hf, hgh, natDegree_mul g0 h0]
  have hfL : (f.map (algebraMap K L)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K L).injective).2 (hgh ▸ mul_ne_zero g0 h0)
  have hs : f.map (algebraMap K L) = g.map (algebraMap K L) * h.map (algebraMap K L) := by
    rw [hgh, Polynomial.map_mul]
  have gs : (g.map (algebraMap K L)).Splits := hL.1.of_dvd hfL ⟨_, hs⟩
  have hhs : (h.map (algebraMap K L)).Splits := hL.1.of_dvd hfL (hs ▸ dvd_mul_left _ _)
  -- the field `M` generated by the roots of `g`
  obtain ⟨M, hMg⟩ : ∃ M : IntermediateField K L, M = adjoin K (g.rootSet L) := ⟨_, rfl⟩
  have hgM : g.rootSet L ⊆ M := hMg ▸ subset_adjoin K _
  have hM := middle_field g0 gs M hMg
  have hLM : IsSplittingFieldOf (h.map (algebraMap K M)) L := by
    refine generated_over hL M (by rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]) fun x hx => ?_
    have hx' := (mem_rootSet_of_ne (hgh ▸ mul_ne_zero g0 h0)).1 hx
    rw [hgh, map_mul, mul_eq_zero] at hx'
    rcases hx' with hx' | hx'
    · exact .inl (hgM ((mem_rootSet_of_ne g0).2 hx'))
    · right
      rw [mem_rootSet_of_ne ((Polynomial.map_ne_zero_iff (algebraMap K M).injective).2 h0),
        aeval_map_algebraMap]
      exact hx'
  obtain ⟨fin, dvd⟩ := tower M (ih _ hp (by omega) K M g rfl hM)
    (ih _ hq (by omega) M L _ (natDegree_map _) hLM)
  -- `p! q!` divides `(p+q)!`, with the quotient `binom(n, p)`
  have binom : (g.natDegree)! * (h.natDegree)! ∣ n ! :=
    ⟨n.choose g.natDegree, by
      rw [← Nat.choose_mul_factorial_mul_factorial (by omega : g.natDegree ≤ n),
        show n - g.natDegree = h.natDegree by omega]
      ring⟩
  exact ⟨fin, dvd.trans (mul_comm (h.natDegree)! _ ▸ binom)⟩

end Steps

/-- The induction on `n`, for all fields at once. -/
theorem claim (n : ℕ) (hn : 1 ≤ n) : Claim.{v} n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K L _ _ _ f hf hL
    rcases hn.eq_or_lt with rfl | hn2
    · obtain ⟨fin, h1⟩ := step1 hf hL
      exact ⟨fin, by rw [h1]; exact one_dvd _⟩
    by_cases irr : Irreducible f
    · exact step2 hn2 (ih (n - 1) (by omega) (by omega)) hf hL irr
    · have f0 : f ≠ 0 := by rintro rfl; simp at hf; omega
      have nu : ¬ IsUnit f := fun h => by
        rw [natDegree_eq_zero_of_isUnit h] at hf
        omega
      rw [irreducible_iff] at irr
      push Not at irr
      obtain ⟨g, h, hgh, hg, hh⟩ := irr nu
      have pos {k : K[X]} (hk : ¬ IsUnit k) (k0 : k ≠ 0) : 0 < k.natDegree :=
        Nat.pos_of_ne_zero fun h => hk (isUnit_iff_degree_eq_zero.2
          ((degree_eq_iff_natDegree_eq k0).2 h))
      exact step3 (pos hg (left_ne_zero_of_mul (hgh ▸ f0))) (pos hh (right_ne_zero_of_mul (hgh ▸ f0)))
        (fun m h1 h2 => ih m h2 h1) hf hL hgh

/-- The statement for fields in different universes: replace `K` by its copy inside `L`. -/
theorem degree_dvd {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {f : K[X]}
    (hf : 1 ≤ f.natDegree) (hL : IsSplittingFieldOf f L) :
    FiniteDimensional K L ∧ finrank K L ∣ (f.natDegree)! := by
  have f0 : f ≠ 0 := by rintro rfl; simp at hf
  let K₀ : IntermediateField K L := ⊥
  have h₀ : IsSplittingFieldOf (f.map (algebraMap K K₀)) L := by
    refine generated_over hL K₀ (by rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]; exact hL.1)
      fun x hx => .inr ?_
    rw [mem_rootSet_of_ne ((Polynomial.map_ne_zero_iff (algebraMap K K₀).injective).2 f0),
      aeval_map_algebraMap]
    exact (mem_rootSet_of_ne f0).1 hx
  have := tower K₀ (p := 1) ⟨inferInstance, by rw [IntermediateField.finrank_bot]⟩
    (claim _ hf K₀ L _ (natDegree_map _) h₀)
  rwa [mul_one] at this

/-- The example `X³ - 2`: a root generates a field of degree 3 with an embedding into `ℝ`, and over
`ℝ` the polynomial has only one root. -/
theorem cube_root_two {L : Type*} [Field L] [Algebra ℚ L]
    (hL : IsSplittingFieldOf (X ^ 3 - C 2 : ℚ[X]) L) : finrank ℚ L = 6 := by
  have deg3 : (X ^ 3 - C 2 : ℚ[X]).natDegree = 3 := natDegree_X_pow_sub_C _
  obtain ⟨fin, dvd⟩ := degree_dvd (by rw [deg3]; norm_num) hL
  rw [deg3] at dvd
  obtain ⟨a, ha⟩ := hL.1.exists_eval_eq_zero (by
    rw [degree_map, degree_X_pow_sub_C (by norm_num)]; norm_num)
  have ha3 : a ^ 3 = 2 := by simpa [sub_eq_zero] using ha
  obtain ⟨alg, hm, three⟩ := OneRoot.cubic ha3
  have mul := degrees ℚ⟮a⟯ fin
  rw [three] at mul
  have ne : finrank ℚ L ≠ 3 := by
    intro h3
    have top : ℚ⟮a⟯ = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top.1 (by omega)
    obtain ⟨w⟩ := (Nat.card_eq_one_iff_unique.1 OneRoot.cube_real).2
    obtain ⟨τ, -⟩ := OneRoot.generated (algebraMap ℚ ℝ) alg top (b := w.1)
      (by simp [hm, w.2])
    have split : ((X ^ 3 - C 2 : ℚ[X]).map (algebraMap ℚ ℝ)).Splits := by
      have := hL.1.map τ
      rwa [Polynomial.map_map, Subsingleton.elim (τ.comp (algebraMap ℚ L)) (algebraMap ℚ ℝ)] at this
    have card := split.natDegree_eq_card_roots
    have nodup := nodup_roots (((separable_X_pow_sub_C (2 : ℚ) (n := 3) (by norm_num)
      (by norm_num))).map (f := algebraMap ℚ ℝ))
    rw [natDegree_map, deg3, ← Multiset.toFinset_card_of_nodup nodup] at card
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by rw [← card]; norm_num)
    have real {z : ℝ} (hz : z ∈ ((X ^ 3 - C 2 : ℚ[X]).map (algebraMap ℚ ℝ)).roots.toFinset) :
        z ^ 3 = 2 := by
      have := (mem_roots'.1 (Multiset.mem_toFinset.1 hz)).2
      simpa [sub_eq_zero] using this
    have := (Nat.card_eq_one_iff_unique.1 OneRoot.cube_real).1
    exact hxy (congrArg Subtype.val (Subsingleton.elim (⟨x, real hx⟩ : {b : ℝ // b ^ 3 = 2})
      ⟨y, real hy⟩))
  have le := Nat.le_of_dvd (by norm_num) dvd
  have six : (3)! = 6 := rfl
  have pos : 0 < finrank ℚ L := Module.finrank_pos
  omega

/-- `fld.embeddings.factorial.proof`: the degree is finite and divides `n!`; with the examples of the
cubic polynomials over `ℚ` and of `X³ - 2`. -/
theorem factorial :
    (∀ {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] (f : K[X]), 1 ≤ f.natDegree →
      (f.map (algebraMap K L)).Splits ∧ adjoin K (f.rootSet L) = ⊤ →
      FiniteDimensional K L ∧ finrank K L ∣ (f.natDegree)!) ∧
    (∀ {L : Type v} [Field L] [Algebra ℚ L] (f : ℚ[X]), f.natDegree = 3 →
      IsSplittingFieldOf f L → finrank ℚ L ∈ ({1, 2, 3, 6} : Finset ℕ)) ∧
    (∀ {L : Type v} [Field L] [Algebra ℚ L], IsSplittingFieldOf (X ^ 3 - C 2 : ℚ[X]) L →
      finrank ℚ L = 6) := by
  refine ⟨fun f hf hL => degree_dvd hf hL, fun {L} _ _ f hf hL => ?_, cube_root_two⟩
  have := (degree_dvd (by omega) hL).2
  rw [hf] at this
  have six : Nat.divisors ((3)!) = {1, 2, 3, 6} := by decide
  rw [← six]
  exact Nat.mem_divisors.2 ⟨this, by decide⟩

end Arche.Lessons.First.W7Embeddings.Factorial
