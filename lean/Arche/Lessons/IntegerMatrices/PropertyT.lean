import Arche.Lessons.Geometric.Amenable
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic

/-! Consequences of Kazhdan's property (T) (`grp.amenable.property-t-consequences`). -/

namespace Arche.Lessons.IntegerMatrices.PropertyT

open Geometric.FreeNotAmenable (Amen loss)
open scoped ENNReal Classical

universe u

/-- `(K, ε)` is a Kazhdan pair: every unitary representation of `G` on a complex Hilbert space that
has a `(K, ε)`-invariant unit vector has an invariant vector `v ≠ 0`. -/
def KazhdanPair {G : Type u} [Group G] (K : Finset G) (ε : ℝ) : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : G →* (E ≃ₗᵢ[ℂ] E)), (∃ v : E, ‖v‖ = 1 ∧ ∀ g ∈ K, ‖π g v - v‖ < ε) →
      ∃ v : E, v ≠ 0 ∧ ∀ g, π g v = v

/-- Property (T). -/
def T (G : Type u) [Group G] : Prop := ∃ (K : Finset G) (ε : ℝ), 0 < ε ∧ KazhdanPair K ε

/-! ### Functions on a set on which `G` acts -/

/-- The Hilbert space `ℓ²(X)`. -/
abbrev L2 (X : Type u) := lp (fun _ : X => ℂ) 2

section Space
variable {X : Type u}

lemma summable_sq (f : L2 X) : Summable fun x => ‖f x‖ ^ 2 := by
  have h := (lp.memℓp f).summable (by norm_num)
  simpa using h

lemma norm_sq (f : L2 X) : ‖f‖ ^ 2 = ∑' x, ‖f x‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  simpa using h

lemma mem_of {f : X → ℂ} (h : Summable fun x => ‖f x‖ ^ 2) : Memℓp f 2 :=
  memℓp_gen (by simpa using h)

/-- A permutation of `X` moves the functions on `X`. -/
noncomputable def shift (σ : Equiv.Perm X) : L2 X ≃ₗᵢ[ℂ] L2 X where
  toFun f := ⟨fun x => f (σ⁻¹ x), mem_of ((Equiv.summable_iff σ⁻¹).mpr (summable_sq f))⟩
  invFun f := ⟨fun x => f (σ x), mem_of ((Equiv.summable_iff σ).mpr (summable_sq f))⟩
  map_add' f g := rfl
  map_smul' c f := rfl
  left_inv f := by ext x; exact congrArg f (σ.symm_apply_apply x)
  right_inv f := by ext x; exact congrArg f (σ.apply_symm_apply x)
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq, norm_sq]
    exact Equiv.tsum_eq σ⁻¹ fun x => ‖f x‖ ^ 2

/-- The unitary representation `(g f)(x) = f(g⁻¹ x)` of `G` on `ℓ²(X)`. -/
noncomputable def rep (G X : Type u) [Group G] [MulAction G X] : G →* (L2 X ≃ₗᵢ[ℂ] L2 X) where
  toFun g := shift (MulAction.toPerm g)
  map_one' := by
    ext f x
    change f ((1 : G)⁻¹ • x) = f x
    rw [inv_one, one_smul]
  map_mul' g h := by
    ext f x
    change f ((g * h)⁻¹ • x) = f (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev, mul_smul]

variable {G : Type u} [Group G] [MulAction G X]

lemma rep_apply (g : G) (f : L2 X) (x : X) : rep G X g f x = f (g⁻¹ • x) := rfl

/-- **Step 1.** If `G` is transitive on `X`, for example on the cosets of a subgroup, and `ℓ²(X)` has
an invariant vector `f ≠ 0`, then `X` is finite: `f` is constant. -/
lemma finite_of_invariant [MulAction.IsPretransitive G X] {f : L2 X} (hf : f ≠ 0)
    (hi : ∀ g, rep G X g f = f) : Finite X := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h; exact hf (by ext x; exact h x)
  have hc : ∀ x, f x = f x₀ := fun x => by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
    have h := congrArg (fun k : L2 X => k (g • x₀)) (hi g)
    simp only [rep_apply, inv_smul_smul] at h
    exact h.symm
  have hs := summable_sq f
  simp only [hc] at hs
  by_contra hX
  rw [not_finite_iff_infinite] at hX
  have := (summable_const_iff _).mp hs
  exact hx₀ (by simpa using this)

end Space

variable {G : Type u} [Group G]

/-- **Step 2.** Part (a): an amenable group with property (T) is finite. -/
theorem finite_of_amenable (h : T G) (ha : Amen G) : Finite G := by
  obtain ⟨K, ε, hε, hK⟩ := h
  -- a Følner set `F` with `2 δ < ε²`
  obtain ⟨F, hF, hFK⟩ := ha K (ε ^ 2 / 4) (by positivity)
  have hF0 : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  set a : ℂ := (((√(F.card : ℝ))⁻¹ : ℝ) : ℂ) with haa
  have hna : ‖a‖ ^ 2 = (F.card : ℝ)⁻¹ := by
    rw [haa, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hF0.le]
  -- `v` has the value `|F|^(-1/2)` on `F` and `0` elsewhere
  let v₀ : G → ℂ := fun x => if x ∈ F then a else 0
  have hv₀ : ∀ x, ‖v₀ x‖ ^ 2 = if x ∈ F then (F.card : ℝ)⁻¹ else 0 := fun x => by
    simp only [v₀]; split_ifs
    · exact hna
    · simp
  let v : L2 G := ⟨v₀, mem_of (summable_of_ne_finset_zero (s := F) fun x hx => by
    rw [hv₀, ite_eq_right hx])⟩
  have hvn : ‖v‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_sq, one_pow]
    change ∑' x, ‖v₀ x‖ ^ 2 = 1
    simp only [hv₀]
    rw [tsum_eq_sum (s := F) fun x hx => ite_eq_right hx, Finset.sum_congr rfl fun x hx => ite_eq_left hx,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hF0.ne']
  -- `|g v - v|² = (|gF \\ F| + |F \\ gF|) / |F| ≤ 2 δ < ε²`
  have hinv : ∀ g ∈ K, ‖rep G G g v - v‖ < ε := by
    intro g hg
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    let gF := F.image (g * ·)
    have hmem : ∀ x, g⁻¹ * x ∈ F ↔ x ∈ gF := fun x => by
      simp only [gF, Finset.mem_image]
      exact ⟨fun h => ⟨_, h, mul_inv_cancel_left g x⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    have hval : ∀ x, ‖(rep G G g v - v) x‖ ^ 2 =
        if x ∈ (gF \ F) ∪ (F \ gF) then (F.card : ℝ)⁻¹ else 0 := fun x => by
      change ‖v₀ (g⁻¹ * x) - v₀ x‖ ^ 2 = _
      simp only [v₀, hmem, Finset.mem_union, Finset.mem_sdiff]
      by_cases h1 : x ∈ gF <;> by_cases h2 : x ∈ F <;> simp [h1, h2, hna]
    have hc1 : (gF \ F).card = loss F g := by
      have : gF \ F = (F.filter fun x => g * x ∉ F).image (g * ·) := by
        ext x
        simp only [gF, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, h⟩; exact ⟨y, ⟨hy, h⟩, rfl⟩
        · rintro ⟨y, ⟨hy, h⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, h⟩
      rw [this, Finset.card_image_of_injective _ (mul_right_injective g), loss]
    have hc2 : (F \ gF).card = (gF \ F).card :=
      Finset.card_sdiff_comm (Finset.card_image_of_injective _ (mul_right_injective g)).symm
    have hdisj : Disjoint (gF \ F) (F \ gF) :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    rw [norm_sq]
    simp only [hval]
    rw [tsum_eq_sum (s := (gF \ F) ∪ (F \ gF)) fun x hx => ite_eq_right hx,
      Finset.sum_congr rfl fun x hx => ite_eq_left hx, Finset.sum_const, nsmul_eq_mul,
      Finset.card_union_of_disjoint hdisj, hc2, hc1]
    have h1 := hFK g hg
    push_cast
    calc ((loss F g : ℝ) + loss F g) * (F.card : ℝ)⁻¹
        ≤ (ε ^ 2 / 4 * F.card + ε ^ 2 / 4 * F.card) * (F.card : ℝ)⁻¹ := by gcongr
      _ = ε ^ 2 / 2 := by field_simp; ring
      _ < ε ^ 2 := by linarith [pow_pos hε 2]
  obtain ⟨f, hf, hi⟩ := hK (L2 G) (rep G G) ⟨v, hvn, hinv⟩
  exact finite_of_invariant hf hi

/-- **Step 3.** Part (b): a group with property (T) is generated by finitely many elements. -/
theorem finitely_generated (h : T G) : Group.FG G := by
  obtain ⟨K, ε, hε, hK⟩ := h
  let H := Subgroup.closure (K : Set G)
  -- the function that is `1` at the coset `H` is fixed by `K`
  let v : L2 (G ⧸ H) := lp.single 2 ((1 : G) : G ⧸ H) (1 : ℂ)
  have hvn : ‖v‖ = 1 := by rw [lp.norm_single (by norm_num)]; simp
  have hfix : ∀ g ∈ K, rep G (G ⧸ H) g v = v := by
    intro g hg
    have hgH : g ∈ H := Subgroup.subset_closure hg
    have hs : g • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
      change ((g * 1 : G) : G ⧸ H) = _
      rw [mul_one, eq_comm, QuotientGroup.eq]; simpa using hgH
    ext x
    rw [rep_apply]
    simp only [v, lp.single_apply, Pi.single_apply]
    have : g⁻¹ • x = ((1 : G) : G ⧸ H) ↔ x = ((1 : G) : G ⧸ H) := by
      rw [inv_smul_eq_iff, hs]
    simp only [this]
  obtain ⟨f, hf, hi⟩ := hK (L2 (G ⧸ H)) (rep G (G ⧸ H))
    ⟨v, hvn, fun g hg => by rw [hfix g hg, sub_self, norm_zero]; exact hε⟩
  have hfin : Finite (G ⧸ H) := finite_of_invariant hf hi
  -- `G` is generated by `K` and representatives of the cosets
  refine Group.fg_iff.mpr ⟨(K : Set G) ∪ Set.range (Quotient.out : G ⧸ H → G), ?_,
    K.finite_toSet.union (Set.finite_range _)⟩
  rw [eq_top_iff]
  intro g _
  have h1 : (Quotient.out (g : G ⧸ H))⁻¹ * g ∈ H := by
    rw [← QuotientGroup.eq]; exact Quotient.out_eq _
  rw [← mul_inv_cancel_left (Quotient.out (g : G ⧸ H)) g]
  exact mul_mem (Subgroup.subset_closure (Or.inr ⟨_, rfl⟩))
    (Subgroup.closure_mono Set.subset_union_left h1)

/-- **Step 4.** Part (c): each quotient of `G` has property (T). -/
theorem quotient (h : T G) (N : Subgroup G) [N.Normal] : T (G ⧸ N) := by
  obtain ⟨K, ε, hε, hK⟩ := h
  refine ⟨K.image (QuotientGroup.mk' N), ε, hε, fun E _ _ _ π ⟨v, hv, hinv⟩ => ?_⟩
  -- a representation of `G ⧸ N` is one of `G`, with the same invariant vectors
  obtain ⟨w, hw, hi⟩ := hK E (π.comp (QuotientGroup.mk' N))
    ⟨v, hv, fun g hg => hinv _ (Finset.mem_image_of_mem _ hg)⟩
  refine ⟨w, hw, fun q => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  exact hi g

/-- Abelian groups with finitely many generators are amenable: they are quotients of `ℤ ^ k`. -/
lemma amenable_of_abelian {A : Type u} [i : Group A] (hc : ∀ a b : A, a * b = b * a)
    (h : Group.FG A) : Amen A := by
  let _ : CommGroup A := { i with mul_comm := hc }
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.mp h
  obtain ⟨k, s, hs⟩ : ∃ (k : ℕ) (s : Fin k → A), Set.range s = S := by
    obtain ⟨k, s, -, hs⟩ := hfin.fin_param; exact ⟨k, s, hs⟩
  let f : (Fin k → Geometric.Amenable.Z) →* A :=
    { toFun := fun n => ∏ i, s i ^ (Multiplicative.toAdd (n i))
      map_one' := by simp
      map_mul' := fun m n => by simp [zpow_add, Finset.prod_mul_distrib] }
  refine Geometric.Amenable.quotient (Geometric.Amenable.lattice k) f ?_
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← hS, Subgroup.closure_le, ← hs]
  rintro _ ⟨i, rfl⟩
  refine ⟨Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ)), ?_⟩
  change ∏ j, s j ^ (Multiplicative.toAdd ((Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ)) :
    Fin k → Geometric.Amenable.Z) j)) = s i
  rw [Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same, toAdd_ofAdd]; exact zpow_one _
  · intro j _ hj; rw [Pi.mulSingle_eq_of_ne hj, toAdd_one]; exact zpow_zero _
  · simp

/-- **`grp.amenable.property-t-consequences.proof`.** Let `G` have property (T). (a) If `G` is
amenable, it is finite. (b) `G` is finitely generated. (c) Each quotient of `G` has property (T),
every amenable quotient is finite, and the largest abelian quotient is finite. -/
theorem consequences (h : T G) :
    (Amen G → Finite G) ∧ Group.FG G ∧
    (∀ (N : Subgroup G) [N.Normal], T (G ⧸ N) ∧ (Amen (G ⧸ N) → Finite (G ⧸ N))) ∧
    Finite (G ⧸ commutator G) := by
  refine ⟨finite_of_amenable h, finitely_generated h, fun N _ =>
    ⟨quotient h N, finite_of_amenable (quotient h N)⟩, ?_⟩
  have h1 := quotient h (commutator G)
  have hc : ∀ a b : G ⧸ commutator G, a * b = b * a := by
    intro a b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ b
    rw [← map_mul, ← map_mul]
    refine QuotientGroup.eq.mpr ?_
    have := Subgroup.commutator_mem_commutator (Subgroup.mem_top y⁻¹) (Subgroup.mem_top x⁻¹)
    rw [commutatorElement_def] at this
    simpa [commutator_def, mul_assoc] using this
  exact finite_of_amenable h1 (amenable_of_abelian hc (finitely_generated h1))

/-- No free group of rank at least `1` has property (T), because it has the quotient `ℤ`. -/
theorem free_not {α : Type u} [Nonempty α] : ¬ T (FreeGroup α) := by
  intro h
  let f : FreeGroup α →* Geometric.Amenable.Z := FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ)
  have hf : Function.Surjective f := fun n => by
    refine ⟨FreeGroup.of (Classical.arbitrary α) ^ (Multiplicative.toAdd n), ?_⟩
    rw [map_zpow, FreeGroup.lift_apply_of, ← ofAdd_zsmul]; simp
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  have := finite_of_amenable (quotient h f.ker)
    (Geometric.Amenable.quotient Geometric.Amenable.integers e.symm.toMonoidHom e.symm.surjective)
  have := Finite.of_equiv _ e.toEquiv
  exact not_finite (Multiplicative ℤ)

end Arche.Lessons.IntegerMatrices.PropertyT
