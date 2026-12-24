import Arche.Lessons.MissingAlgebra.Modules.Condition
import Arche.Lessons.MissingAlgebra.Modules.WeylSize
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Vector.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A ring without fractions and a ring with them: the certificate of
`ring.ore.eg-free-and-weyl`. -/

namespace Arche.Lessons.MissingAlgebra.Modules.EgFreeAndWeyl
open Condition Weyl WeylSize Filter Topology

universe u

section Free
variable {K : Type*} [Field K]

/-- The words in the letters `x = 0` and `y = 1`. -/
abbrev W := FreeMonoid (Fin 2)

/-- `K⟨x, y⟩`: its basis are the words, which are multiplied by writing one after the other. -/
abbrev Free (K : Type*) [Field K] := MonoidAlgebra K W

/-- A letter as an element of `K⟨x, y⟩`. -/
noncomputable def letter (K : Type*) [Field K] (i : Fin 2) : Free K :=
  MonoidAlgebra.single (FreeMonoid.of i) 1

lemma ne_support {a : Free K} (h : a ≠ 0) : a.coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr fun e => h (by ext w; rw [e]; rfl)

/-- The product of the longest words of two elements does not cancel. -/
instance : NoZeroDivisors (Free K) := by
  refine ⟨fun {a b} h => ?_⟩
  by_contra! ne
  obtain ⟨u, hu, longu⟩ := a.coeff.support.exists_max_image (fun w => w.toList.length) (ne_support ne.1)
  obtain ⟨v, hv, longv⟩ := b.coeff.support.exists_max_image (fun w => w.toList.length) (ne_support ne.2)
  have uniq : UniqueMul a.coeff.support b.coeff.support u v := by
    intro u' v' hu' hv' e
    have e' : u'.toList ++ v'.toList = u.toList ++ v.toList := by
      rw [← FreeMonoid.toList_mul, ← FreeMonoid.toList_mul, e]
    have l := congrArg List.length e'
    rw [List.length_append, List.length_append] at l
    have h1 : u'.toList.length ≤ u.toList.length := longu u' hu'
    have h2 : v'.toList.length ≤ v.toList.length := longv v' hv'
    have := List.append_inj e' (by omega)
    exact ⟨FreeMonoid.ext this.1, FreeMonoid.ext this.2⟩
  have := MonoidAlgebra.coeff_mul_mul_of_uniqueMul uniq
  rw [h] at this
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hu) (Finsupp.mem_support_iff.mp hv) this.symm

/-- Every word in an element of `R x` ends with `x`. -/
lemma ends (i : Fin 2) (r : Free K) {w : W} (h : (r * letter K i).coeff w ≠ 0) :
    ∃ u, w = u * FreeMonoid.of i := by
  by_contra! n
  exact h (MonoidAlgebra.coeff_mul_single_of_forall_mul_ne _ _ fun u => (n u).symm)

lemma begins (i : Fin 2) (r : Free K) {w : W} (h : (letter K i * r).coeff w ≠ 0) :
    ∃ u, w = FreeMonoid.of i * u := by
  by_contra! n
  exact h (MonoidAlgebra.coeff_single_mul_of_forall_mul_ne _ _ fun u => (n u).symm)

/-- `R x ∩ R y = 0`. -/
lemma left_zero {r s : Free K} (h : r * letter K 0 = s * letter K 1) : r * letter K 0 = 0 := by
  ext w
  by_contra n
  obtain ⟨u, hu⟩ := ends 0 r n
  rw [h] at n
  obtain ⟨v, hv⟩ := ends 1 s n
  have := congrArg (fun w => w.toList.getLast?) (hu.symm.trans hv)
  simp [FreeMonoid.toList_mul, FreeMonoid.toList_of] at this

/-- `x R ∩ y R = 0`. -/
lemma right_zero {r s : Free K} (h : letter K 0 * r = letter K 1 * s) : letter K 0 * r = 0 := by
  ext w
  by_contra n
  obtain ⟨u, hu⟩ := begins 0 r n
  rw [h] at n
  obtain ⟨v, hv⟩ := begins 1 s n
  have := congrArg (fun w => w.toList.head?) (hu.symm.trans hv)
  simp [FreeMonoid.toList_mul, FreeMonoid.toList_of] at this

lemma letter_ne (i : Fin 2) : letter K i ≠ 0 := fun h => by
  have := congrArg (fun a : Free K => a.coeff (FreeMonoid.of i)) h
  simp [letter] at this

lemma meet_zero : Ideal.span {letter K 0} ⊓ Ideal.span {letter K 1} = ⊥ := by
  refine eq_bot_iff.mpr fun z hz => ?_
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz.1
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hz.2
  exact left_zero hs.symm

/-- There are `2^(k+1) - 1` words of length at most `k`. -/
lemma words (k : ℕ) : Nat.card {w : W // w.toList.length ≤ k} = 2 ^ (k + 1) - 1 := by
  classical
  let f : {w : W // w.toList.length ≤ k} ≃ Σ j : Fin (k + 1), List.Vector (Fin 2) j :=
    { toFun := fun w => ⟨⟨w.1.toList.length, by have := w.2; omega⟩, ⟨w.1.toList, rfl⟩⟩
      invFun := fun v => ⟨FreeMonoid.ofList v.2.1, by
        have := v.2.2
        change v.2.1.length ≤ k
        omega⟩
      left_inv := fun w => rfl
      right_inv := by
        rintro ⟨⟨j, hj⟩, ⟨l, h⟩⟩
        change l.length = j at h
        subst h
        rfl }
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [card_vector, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j), Nat.geomSum_eq le_rfl]
  simp

end Free

section Weyl
variable {K : Type*} [Field K] [CharZero K] {σ : Type*} [Fintype σ]

/-- The quotient `C(N + k + m, N) / C(N + k, N)` tends to `1`. -/
lemma quotient (N m : ℕ) : Tendsto
    (fun k : ℕ => ((N + (k + m)).choose N : ℝ) / ((N + k).choose N : ℝ)) atTop (𝓝 1) := by
  have prod (k : ℕ) : (N.factorial : ℝ) * ((N + k).choose N : ℝ) =
      ∏ i ∈ Finset.range N, ((k : ℝ) + 1 + i) := by
    have := Nat.ascFactorial_eq_factorial_mul_choose k N
    rw [Nat.ascFactorial_eq_prod_range, add_comm k N] at this
    exact_mod_cast this.symm
  have eq (k : ℕ) : ((N + (k + m)).choose N : ℝ) / ((N + k).choose N : ℝ) =
      ∏ i ∈ Finset.range N, (1 + (m : ℝ) / ((k : ℝ) + 1 + i)) := by
    rw [← mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr N.factorial_ne_zero : (N.factorial : ℝ) ≠ 0),
      prod, prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : (k : ℝ) + 1 + i ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  simp_rw [eq]
  suffices Tendsto (fun k : ℕ => ∏ i ∈ Finset.range N, (1 + (m : ℝ) / ((k : ℝ) + 1 + i))) atTop
      (𝓝 (∏ i ∈ Finset.range N, ((1 : ℝ) + 0))) by simpa using this
  refine tendsto_finsetProd _ fun i _ => tendsto_const_nhds.add ?_
  refine tendsto_const_nhds.div_atTop ?_
  have : Tendsto (fun k : ℕ => (k : ℝ) + (1 + i)) atTop atTop :=
    tendsto_atTop_add_const_right atTop ((1 : ℝ) + i) tendsto_natCast_atTop_atTop
  simpa only [add_assoc] using this

omit [CharZero K] [Fintype σ] in
lemma in_B (a : A K σ) : ∃ m, a.1 ∈ (B m : Submodule K (Op K σ)) := by
  obtain ⟨D, hD⟩ := a
  have h : D ∈ Submodule.span K (Set.range (mon : Exp σ → Op K σ)) := by
    rw [span_mon]; exact hD
  change ∃ m, D ∈ (B m : Submodule K (Op K σ))
  clear hD
  induction h using Submodule.span_induction with
  | mem y hy => obtain ⟨c, rfl⟩ := hy; exact ⟨_, mon_mem le_rfl⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add y z _ _ hy hz =>
    obtain ⟨k, hk⟩ := hy
    obtain ⟨l, hl⟩ := hz
    exact ⟨max k l, add_mem (B_mono (le_max_left _ _) hk) (B_mono (le_max_right _ _) hl)⟩
  | smul c y _ hy => obtain ⟨k, hk⟩ := hy; exact ⟨k, Submodule.smul_mem _ _ hk⟩

omit [CharZero K] [Fintype σ] in
lemma B_le_A (k : ℕ) : (B k : Submodule K (Op K σ)) ≤ Subalgebra.toSubmodule (A K σ) := by
  rw [← span_mon]; exact Submodule.span_mono (Set.image_subset_range _ _)

omit [CharZero K] in
/-- An injective map keeps the dimension of a subspace. -/
lemma finrank_image {E : Type*} [AddCommGroup E] [Module K E] (V : Submodule K E) (f : E →ₗ[K] E)
    (h : ∀ v ∈ V, f v = 0 → v = 0) : Module.finrank K (V.map f) = Module.finrank K V := by
  have inj : Function.Injective (f.comp V.subtype) :=
    (injective_iff_map_eq_zero _).mpr fun v hv => Subtype.ext (h v.1 v.2 hv)
  rw [← LinearMap.finrank_range_of_inj inj, LinearMap.range_comp, Submodule.range_subtype]

omit [CharZero K] in
/-- Two independent subspaces of `U` are not larger than `U` together. -/
lemma room {E : Type*} [AddCommGroup E] [Module K E] {V V' U : Submodule K E}
    (pos : 0 < Module.finrank K U) (h : V ≤ U) (h' : V' ≤ U) (dis : V ⊓ V' = ⊥) :
    Module.finrank K V + Module.finrank K V' ≤ Module.finrank K U := by
  have : Module.Finite K U := Module.finite_of_finrank_pos pos
  have := Submodule.finiteDimensional_of_le h
  have := Submodule.finiteDimensional_of_le h'
  have sum := Submodule.finrank_sup_add_finrank_inf_eq V V'
  rw [dis, finrank_bot, add_zero] at sum
  rw [← sum]
  exact Submodule.finrank_mono (sup_le h h')

/-- The space `B_k a`. -/
noncomputable def Bmul (k : ℕ) (a : A K σ) : Submodule K (Op K σ) :=
  (B k).map (LinearMap.mulRight K a.1)

/-- `B_k a` has the dimension of `B_k`, because multiplication by `a` is injective. -/
lemma finrank_Bmul (k : ℕ) {a : A K σ} (ha : a ≠ 0) : Module.finrank K (Bmul k a) =
    (2 * Fintype.card σ + k).choose (2 * Fintype.card σ) := by
  rw [← finrank_B (K := K) (σ := σ) k]
  refine finrank_image (E := Op K σ) (B k) (LinearMap.mulRight K a.1) fun D hD h => ?_
  have : (⟨D, B_le_A k hD⟩ : A K σ) * a = 0 := Subtype.ext h
  exact congrArg Subtype.val ((mul_eq_zero.mp this).resolve_right ha)

/-- The Weyl algebra satisfies the left Ore condition. -/
lemma ore : Ore (A K σ) := by
  intro a b ha hb z
  obtain ⟨m₁, h₁⟩ := in_B a
  obtain ⟨m₂, h₂⟩ := in_B b
  let m := max m₁ m₂
  have inside {c : A K σ} (hc : c.1 ∈ (B m : Submodule K (Op K σ))) (k) : Bmul k c ≤ B (k + m) := by
    rintro _ ⟨D, hD, rfl⟩
    rw [← B_mul]; exact Submodule.mul_mem_mul hD hc
  -- For all `k` the subspaces `B_k a` and `B_k b` are independent.
  have twice (k : ℕ) : 2 * (2 * Fintype.card σ + k).choose (2 * Fintype.card σ) ≤
      (2 * Fintype.card σ + (k + m)).choose (2 * Fintype.card σ) := by
    have dis : Bmul k a ⊓ Bmul k b = ⊥ := by
      refine eq_bot_iff.mpr ?_
      rintro _ ⟨⟨D, hD, rfl⟩, ⟨E, hE, e⟩⟩
      have mem : (⟨D, B_le_A k hD⟩ : A K σ) * a ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
        ⟨Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩,
          Ideal.mem_span_singleton'.mpr ⟨⟨E, B_le_A k hE⟩, Subtype.ext e⟩⟩
      rw [z] at mem
      exact congrArg Subtype.val ((Submodule.mem_bot _).mp mem)
    have := room (E := Op K σ) (U := B (k + m))
      (by rw [finrank_B]; exact Nat.choose_pos (Nat.le_add_right _ _))
      (inside (B_mono (le_max_left _ _) h₁) k) (inside (B_mono (le_max_right _ _) h₂) k) dis
    rwa [finrank_Bmul k ha, finrank_Bmul k hb, finrank_B, ← two_mul] at this
  -- But for large `k` the quotient of the dimensions is smaller than `2`.
  obtain ⟨k, hk⟩ := ((quotient (2 * Fintype.card σ) m).eventually
    (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).exists
  have pos : (0 : ℝ) < ((2 * Fintype.card σ + k).choose (2 * Fintype.card σ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))
  rw [div_lt_iff₀ pos] at hk
  exact absurd (twice k) (not_le.mpr (by exact_mod_cast hk))

omit [CharZero K] [Fintype σ] in
/-- `(x ∂ - 1) x = x² ∂`. -/
lemma multiple (i : σ) : ((x i * d i - 1) * x i : Op K σ) = x i ^ 2 * d i := by
  have h : (d i * x i : Op K σ) = x i * d i + 1 := by
    have h1 := d_mon (K := K) i (ex (.inl i))
    have h2 := x_mon (K := K) i 0
    have h3 := x_mon (K := K) i (ex (.inr i))
    have h4 := d_mon (K := K) i 0
    rw [mon_zero, mul_one, zero_add] at h2 h4
    have h4' : (d i : Op K σ) = mon (ex (.inr i)) := by simpa using h4
    rw [← h2, ← add_comm (ex (Sum.inr i)), ← h3, ← h4'] at h1
    rw [h1]
    congr 1
    change (((Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : K) •
      mon ((Finsupp.single i 1 - Finsupp.single i 1 : σ →₀ ℕ), 0) = 1
    rw [Finsupp.single_eq_same, tsub_self, Nat.cast_one, one_smul]
    exact mon_zero
  rw [sub_mul, one_mul, mul_assoc, h, mul_add, mul_one, add_sub_cancel_right, pow_two, mul_assoc]

/-- The derivative `∂_i` in the Weyl algebra. -/
noncomputable def dA (i : σ) : A K σ := ⟨d i, gen_mem (.inr i)⟩

omit [CharZero K] [Fintype σ] in
lemma multiple_ne (i : σ) : (xA i * dA i - 1 : A K σ) ≠ 0 := fun h => by
  have := LinearMap.congr_fun (congrArg Subtype.val h) (1 : MvPolynomial σ K)
  change MvPolynomial.X i * MvPolynomial.pderiv i (1 : MvPolynomial σ K) - 1 =
    (0 : MvPolynomial σ K) at this
  rw [MvPolynomial.pderiv_one, mul_zero, zero_sub, neg_eq_zero] at this
  exact one_ne_zero this

omit [CharZero K] [Fintype σ] in
lemma dA_ne (i : σ) : (dA i : A K σ) ≠ 0 := fun h => by
  have := LinearMap.congr_fun (congrArg Subtype.val h) (MvPolynomial.X i : MvPolynomial σ K)
  change MvPolynomial.pderiv i (MvPolynomial.X i : MvPolynomial σ K) =
    (0 : MvPolynomial σ K) at this
  rw [MvPolynomial.pderiv_X_self] at this
  exact one_ne_zero this

omit [CharZero K] [Fintype σ] in
/-- `x ∂⁻¹ = (x ∂ - 1)⁻¹ x²` in a division ring of fractions. -/
lemma moved (i : σ) {D : Type*} [DivisionRing D] {j : A K σ →+* D} (h : LeftFractions (R := A K σ) D j) :
    j (xA i) * (j (dA i))⁻¹ = (j (xA i * dA i - 1))⁻¹ * j (xA i ^ 2) := by
  have e : ((xA i * dA i - 1) * xA i : A K σ) = xA i ^ 2 * dA i := Subtype.ext (multiple i)
  have e' := congrArg j e
  rw [map_mul, map_mul j (xA i ^ 2)] at e'
  rw [eq_inv_mul_iff_mul_eq₀ (h.ne (multiple_ne i)), ← mul_assoc, e', mul_assoc,
    mul_inv_cancel₀ (h.ne (dA_ne i)), mul_one]

end Weyl

/-- ring.ore.eg-free-and-weyl. -/
theorem egFreeAndWeyl (K : Type u) [Field K] :
    -- Two free letters.
    ((∀ a b : Free K, a * b = 0 → a = 0 ∨ b = 0) ∧
      Ideal.span {letter K 0} ⊓ Ideal.span {letter K 1} = ⊥ ∧
      (∀ (D : Type*) [DivisionRing D] (i : Free K →+* D), ¬ LeftFractions D i) ∧
      (∀ r s : Free K, letter K 0 * r = letter K 1 * s → letter K 0 * r = 0) ∧
      ∀ k, Nat.card {w : W // w.toList.length ≤ k} = 2 ^ (k + 1) - 1) ∧
    -- The Weyl algebra.
    (CharZero K → ∀ n, Ore (A K (Fin n)) ∧
      ∃ (D : Type u) (_ : DivisionRing D) (i : A K (Fin n) →+* D),
        LeftFractions (R := A K (Fin n)) D i) ∧
    -- A common multiple.
    ((xA 0 * dA 0 - 1) * xA 0 = xA 0 ^ 2 * (dA 0 : A K (Fin 1)) ∧
      ∀ (D : Type*) [DivisionRing D] (i : A K (Fin 1) →+* D),
        LeftFractions (R := A K (Fin 1)) D i →
        i (xA 0) * (i (dA 0))⁻¹ = (i (xA 0 * dA 0 - 1))⁻¹ * i (xA 0 ^ 2)) :=
  ⟨⟨fun _ _ h => mul_eq_zero.mp h, meet_zero,
      fun _ _ _ h => necessary h _ _ (letter_ne 0) (letter_ne 1) meet_zero,
      fun _ _ h => right_zero h, words⟩,
    fun _ n => ⟨ore, (condition.{_, 0, 0} (A K (Fin n))).1.mpr ore⟩,
    Subtype.ext (multiple 0), fun _ _ _ h => moved 0 h⟩

end Arche.Lessons.MissingAlgebra.Modules.EgFreeAndWeyl
