import Arche.Lessons.First.W8Whole.IntegralBasis

/-! The index of the integer combinations of a basis of whole numbers. -/

namespace Arche.Lessons.First.W8Whole.Index

open Matrix Finset TraceForm IntegralBasis

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The whole numbers of `K`, with addition. -/
def wholes (K : Type*) [Field K] : AddSubgroup K where
  carrier := {α | IsIntegral ℤ α}
  zero_mem' := isIntegral_zero
  add_mem' := IsIntegral.add
  neg_mem' := IsIntegral.neg

/-- The map that sends integers `x₁, …, xₙ` to `x₁ b₁ + ⋯ + xₙ bₙ`. -/
def combine (b : Fin n → K) : (Fin n → ℤ) →+ K where
  toFun x := ∑ i, x i • b i
  map_zero' := by simp
  map_add' x y := by simp [add_smul, sum_add_distrib]

/-- The group `M` of all `x₁ b₁ + ⋯ + xₙ bₙ` with integers `xᵢ`. -/
def combos (b : Fin n → K) : AddSubgroup K := (combine b).range

omit [NumberField K] in
theorem mem_combos {b : Fin n → K} {α : K} :
    α ∈ combos b ↔ ∃ x : Fin n → ℤ, ∑ i, x i • b i = α := Iff.rfl

omit [NumberField K] in
theorem combos_le {b : Fin n → K} (hb : ∀ i, IsIntegral ℤ (b i)) : combos b ≤ wholes K := by
  rintro _ ⟨x, rfl⟩
  change IsIntegral ℤ (∑ i, x i • b i)
  exact IsIntegral.sum _ fun i _ => (hb i).smul (x i)

/-- The cited theorem on the index: the columns of an integer matrix with a determinant other than
zero generate a subgroup of `ℤⁿ` whose index is the absolute value of the determinant. -/
theorem index_columns (C : Matrix (Fin n) (Fin n) ℤ) (hC : C.det ≠ 0) :
    (LinearMap.range C.mulVecLin).toAddSubgroup.index = C.det.natAbs := by
  have inj : Function.Injective C.mulVecLin := mulVec_injective_of_det_ne_zero hC
  have h := Submodule.natAbs_det_equiv (LinearMap.range C.mulVecLin)
    (LinearEquiv.ofInjective C.mulVecLin inj)
  rw [← Matrix.det_mulVecLin C]
  exact h.symm

/-- Step 1: `f = |det C|`, and `det C` is not zero. -/
theorem index_eq_det (hn : Module.finrank ℚ K = n) {ω b : Fin n → K} (hω : IsIntegralBasis ω)
    (hb : IsBasis b) (C : Matrix (Fin n) (Fin n) ℤ) (hC : ∀ j, b j = ∑ i, C i j • ω i) :
    C.det ≠ 0 ∧ (combos b).relIndex (wholes K) = C.det.natAbs := by
  have h0 : C.det ≠ 0 := by
    intro h
    have := disc_change_int C hC
    rw [h] at this
    exact disc_ne_zero hb (by simpa using this)
  refine ⟨h0, ?_⟩
  have inj : Function.Injective (combine ω) := fun x y h =>
    coordinates_unique (hω.isBasis hn).1 h
  have h1 : wholes K = (⊤ : AddSubgroup (Fin n → ℤ)).map (combine ω) := by
    ext α
    constructor
    · intro hα
      obtain ⟨x, hx, -⟩ := hω.2 α hα
      exact ⟨x, trivial, hx.symm⟩
    · rintro ⟨x, -, rfl⟩
      exact combos_le hω.1 ⟨x, rfl⟩
  have h2 : ∀ x, combine b x = combine ω (C *ᵥ x) := by
    intro x
    change ∑ j, x j • b j = ∑ i, (C *ᵥ x) i • ω i
    simp only [hC, smul_sum, mulVec, dotProduct, sum_smul, smul_smul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [mul_comm]
  have h3 : combos b = (LinearMap.range C.mulVecLin).toAddSubgroup.map (combine ω) := by
    ext α
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨C *ᵥ x, ⟨x, rfl⟩, (h2 x).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, h2 x⟩
  rw [h1, h3, AddSubgroup.relIndex_map_map_of_injective _ _ inj, AddSubgroup.relIndex_top_right,
    index_columns C h0]

/-- `nt.whole.index.proof`: the index `f` is finite (`relIndex` is not `0`), the discriminant of the
list is `f² d_K`, `f` moves every whole number into `M`, and only a prime whose square divides the
discriminant can divide `f`. -/
theorem index (hn : Module.finrank ℚ K = n) {b : Fin n → K} (hb : IsBasis b)
    (hi : ∀ i, IsIntegral ℤ (b i)) :
    combos b ≤ wholes K ∧ (combos b).relIndex (wholes K) ≠ 0 ∧
    disc b = ((combos b).relIndex (wholes K) : ℚ) ^ 2 * fieldDisc K ∧
    (∀ α : K, IsIntegral ℤ α → (combos b).relIndex (wholes K) • α ∈ combos b) ∧
    ((∀ p : ℕ, p.Prime → ¬ ∃ z : ℤ, disc b = (p : ℚ) ^ 2 * z) → combos b = wholes K) ∧
    ∀ p : ℕ, p.Prime → p ∣ (combos b).relIndex (wholes K) →
      ∃ z : ℤ, disc b = (p : ℚ) ^ 2 * z := by
  obtain ⟨ω, hω, -⟩ := exists_integral_basis hn
  obtain ⟨C, hC⟩ := exists_matrix hω hi
  obtain ⟨h0, h1⟩ := index_eq_det hn hω hb C hC
  set f := (combos b).relIndex (wholes K)
  -- Step 2
  have h2 : disc b = (f : ℚ) ^ 2 * fieldDisc K := by
    rw [disc_change_int C hC, disc_eq_fieldDisc hn hω, h1, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  -- Step 3
  have h3 : ∀ α : K, IsIntegral ℤ α → f • α ∈ combos b := by
    intro α hα
    have : f • (QuotientAddGroup.mk ⟨α, hα⟩ : wholes K ⧸ (combos b).addSubgroupOf (wholes K)) = 0 :=
      card_nsmul_eq_zero'
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      at this
    exact this
  -- Step 4
  have h4 : ∀ p : ℕ, p.Prime → p ∣ f → ∃ z : ℤ, disc b = (p : ℚ) ^ 2 * z := by
    rintro p - ⟨k, hk⟩
    exact ⟨k ^ 2 * fieldDisc K, by rw [h2, hk]; push_cast; ring⟩
  refine ⟨combos_le hi, by rw [h1]; exact Int.natAbs_ne_zero.mpr h0, h2, h3, fun h => ?_, h4⟩
  have : f = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpf⟩ := Nat.exists_prime_and_dvd hne
    exact h p hp (h4 p hp hpf)
  exact le_antisymm (combos_le hi) (AddSubgroup.relIndex_eq_one.mp this)

/-- If nothing is missing, the basis is an integral basis. -/
theorem isIntegralBasis_of_eq {b : Fin n → K} (hb : IsBasis b)
    (h : combos b = wholes K) : IsIntegralBasis b := by
  have hi : ∀ i, IsIntegral ℤ (b i) := fun i => by
    have : b i ∈ combos b := ⟨Pi.single i 1, by simp [combine, Pi.single_apply]⟩
    rw [h] at this; exact this
  refine ⟨hi, fun α hα => ?_⟩
  obtain ⟨x, hx⟩ : α ∈ combos b := h ▸ hα
  exact ⟨x, hx.symm, fun y hy => coordinates_unique hb.1 (hy.symm.trans hx.symm)⟩

omit [NumberField K] in
/-- If a prime `p` divides the index, Cauchy's theorem gives a whole number outside `M` whose
multiple by `p` lies in `M`, and the coordinates of the multiple may be changed modulo `p`. -/
theorem exists_missing {b : Fin n → K} (hi : ∀ i, IsIntegral ℤ (b i))
    (hf : (combos b).relIndex (wholes K) ≠ 0) {p : ℕ} (hp : p.Prime)
    (h : p ∣ (combos b).relIndex (wholes K)) :
    ∃ x : Fin n → ℤ, ∀ y : Fin n → ℤ, (∀ i, (p : ℤ) ∣ y i - x i) →
      ∃ α : K, IsIntegral ℤ α ∧ α ∉ combos b ∧ (p : ℤ) • α = ∑ i, y i • b i := by
  have := Fact.mk hp
  let Q := wholes K ⧸ (combos b).addSubgroupOf (wholes K)
  have : Finite Q := Nat.finite_of_card_ne_zero hf
  obtain ⟨c, hc⟩ := exists_prime_addOrderOf_dvd_card' (G := Q) p h
  obtain ⟨⟨α, hα⟩, rfl⟩ := QuotientAddGroup.mk_surjective c
  have out : α ∉ combos b := by
    intro hin
    have : (QuotientAddGroup.mk ⟨α, hα⟩ : Q) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_addSubgroupOf.mpr hin)
    rw [this, addOrderOf_zero] at hc
    exact hp.one_lt.ne hc
  have mult : p • α ∈ combos b := by
    have h0 := addOrderOf_nsmul_eq_zero (QuotientAddGroup.mk ⟨α, hα⟩ : Q)
    rw [hc, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at h0
    exact h0
  obtain ⟨x, hx⟩ := mult
  refine ⟨x, fun y hy => ?_⟩
  choose z hz using hy
  have hzM : combine b z ∈ combos b := ⟨z, rfl⟩
  refine ⟨α + combine b z, hα.add (combos_le hi hzM), fun h => out ?_, ?_⟩
  · simpa using sub_mem h hzM
  · have hx' : (p : ℤ) • α = combine b x := by rw [hx, natCast_zsmul]
    rw [smul_add, hx', ← map_zsmul, ← map_add]
    change combine b _ = combine b y
    congr 1
    funext i
    have := hz i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    omega

/-! ### The converse is false: the square root of three -/

open Polynomial in
/-- If `θ` generates the field and is a root of a monic irreducible polynomial of degree `n`, then the
field has the degree `n` and the powers below `n` are a basis. -/
theorem generator {θ : K} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {p : ℚ[X]} (mon : p.Monic)
    (irr : Irreducible p) (root : aeval θ p = 0) (deg : p.natDegree = n) :
    minpoly ℚ θ = p ∧ Module.finrank ℚ K = n ∧ IsBasis (fun j : Fin n => θ ^ (j : ℕ)) := by
  have hm : minpoly ℚ θ = p := (minpoly.eq_of_irreducible_of_monic irr root mon).symm
  have hn : Module.finrank ℚ K = n := by
    rw [← IntermediateField.finrank_top', ← hθ,
      IntermediateField.adjoin.finrank (.of_finite ℚ θ), hm, deg]
  refine ⟨hm, hn, (isBasis_iff hn _).mpr ?_⟩
  have := linearIndependent_pow (K := ℚ) θ
  rw [hm, deg] at this
  exact this

omit [NumberField K] in
/-- A rational number that is whole in `K` is an integer. -/
theorem rational_whole [CharZero K] {q : ℚ} (h : IsIntegral ℤ (q : K)) : ∃ z : ℤ, (z : ℚ) = q := by
  rw [← eq_ratCast (algebraMap ℚ K), isIntegral_algebraMap_iff] at h
  exact IsIntegrallyClosed.isIntegral_iff.mp h

open Polynomial in
/-- The last remark of `nt.whole.index`: for `K = ℚ(√3)` the discriminant of `1, √3` is `12`, which
is divisible by `2²`, and `1, √3` is an integral basis nevertheless. -/
theorem root_three {θ : K} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (h3 : θ ^ 2 = 3) :
    disc (fun j : Fin 2 => θ ^ (j : ℕ)) = 12 ∧
      IsIntegralBasis (fun j : Fin 2 => θ ^ (j : ℕ)) := by
  have deg : (X ^ 2 - C 3 : ℚ[X]).natDegree = 2 := by compute_degree!
  have mon : (X ^ 2 - C 3 : ℚ[X]).Monic := by monicity!
  have irr : Irreducible (X ^ 2 - C 3 : ℚ[X]) := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by simp [deg]) fun r hr => ?_
    have hr : r ^ 2 = 3 := by simpa [sub_eq_zero] using hr
    have : IsIntegral ℤ r := .of_pow two_pos (by rw [hr]; exact isIntegral_algebraMap (x := (3 : ℤ)))
    obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
    have hz : z ^ 2 = 3 := by
      have hr : (z : ℚ) ^ 2 = 3 := hr
      exact_mod_cast hr
    have := congrArg (Int.cast : ℤ → ZMod 4) hz
    push_cast at this
    revert this; generalize (z : ZMod 4) = w; revert w; decide
  obtain ⟨hm, hn, hb⟩ := generator hθ mon irr (by simp [h3]) deg
  have hi : ∀ i : Fin 2, IsIntegral ℤ (θ ^ (i : ℕ)) := fun i =>
    IsIntegral.pow (.of_pow two_pos (by rw [h3]; simpa using isIntegral_algebraMap (R := ℤ) (A := K) (x := 3))) _
  have hd : disc (fun j : Fin 2 => θ ^ (j : ℕ)) = 12 := by
    obtain ⟨σ⟩ := exists_images hn
    have h := disc_powers σ θ
    have hp := (minpoly_eq_prod hn σ hθ).2
    rw [hm, Fin.prod_univ_two] at hp
    have e0 := congrArg (eval 0) hp
    have e1 := congrArg (eval 1) hp
    simp at e0 e1
    have s : σ 0 θ + σ 1 θ = 0 := by linear_combination e1 - e0
    have : ((disc (fun j : Fin 2 => θ ^ (j : ℕ)) : ℚ) : ℂ) = 12 := by
      rw [h, Fin.prod_univ_two, show Ioi (0 : Fin 2) = {1} by decide,
        show Ioi (1 : Fin 2) = ∅ by decide, prod_singleton, prod_empty]
      linear_combination (σ 0 θ + σ 1 θ) * s + 4 * e0
    exact_mod_cast this
  refine ⟨hd, isIntegralBasis_of_eq hb ?_⟩
  obtain ⟨le, hf, -, -, -, h4⟩ := index hn hb hi
  refine le_antisymm le (AddSubgroup.relIndex_eq_one.mp ?_)
  by_contra hne
  obtain ⟨p, hp, hpf⟩ := Nat.exists_prime_and_dvd hne
  obtain rfl : p = 2 := by
    obtain ⟨z, hz⟩ := h4 p hp hpf
    rw [hd] at hz
    have h12 : p ^ 2 ∣ 12 := by
      have : (12 : ℤ) = (p : ℤ) ^ 2 * z := by exact_mod_cast hz
      exact_mod_cast Dvd.intro z this.symm
    have : p ≤ 3 := by have := Nat.le_of_dvd (by norm_num) h12; nlinarith
    interval_cases p <;> revert h12 hp <;> decide
  obtain ⟨x, hx⟩ := exists_missing hi hf hp hpf
  obtain ⟨α, hα, out, h⟩ := hx (fun i => x i % 2) fun i => by dsimp; omega
  have half : ∀ q : ℚ, IsIntegral ℤ (q : K) → q.den = 1 := fun q hq => by
    obtain ⟨z, rfl⟩ := rational_whole hq; simp
  have two : (2 : K) ≠ 0 := two_ne_zero
  rcases Int.emod_two_eq_zero_or_one (x 0) with a | a <;>
    rcases Int.emod_two_eq_zero_or_one (x 1) with b | b <;>
    simp [Fin.sum_univ_two, a, b] at h
  · exact out (h ▸ zero_mem _)
  · have : ((3 / 4 : ℚ) : K) = α ^ 2 := by
      push_cast; linear_combination (-1 / 4 : K) * h3 - (2 * α + θ) / 4 * h
    have := half _ (this ▸ hα.pow 2)
    norm_num at this
  · have : ((1 / 2 : ℚ) : K) = α := by push_cast; linear_combination (-1 / 2 : K) * h
    have := half _ (this ▸ hα)
    norm_num at this
  · have hβ : α ^ 2 - 1 = θ / 2 := by
      linear_combination (2 * α + 1 + θ) / 4 * h + (1 / 4 : K) * h3
    have : ((3 / 4 : ℚ) : K) = (α ^ 2 - 1) ^ 2 := by
      rw [hβ]; push_cast; linear_combination (-1 / 4 : K) * h3
    have := half _ (this ▸ ((hα.pow 2).sub isIntegral_one).pow 2)
    norm_num at this

end Arche.Lessons.First.W8Whole.Index
