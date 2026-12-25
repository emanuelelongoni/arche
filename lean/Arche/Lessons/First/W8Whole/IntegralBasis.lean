import Arche.Lessons.First.W8Whole.TraceForm

/-! An integral basis by the least discriminant. Mathlib's own integral basis is not used. -/

namespace Arche.Lessons.First.W8Whole.IntegralBasis

open Matrix Finset TraceForm

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- Every whole number is an integer combination of the whole numbers `ω₁, …, ωₙ` in exactly one
way. -/
def IsIntegralBasis (ω : Fin n → K) : Prop :=
  (∀ i, IsIntegral ℤ (ω i)) ∧
    ∀ α : K, IsIntegral ℤ α → ∃! x : Fin n → ℤ, α = ∑ i, x i • ω i

/-- The cited fact: a positive multiple of each element is whole. -/
theorem exists_multiple (α : K) : ∃ c : ℤ, 0 < c ∧ IsIntegral ℤ (c • α) := by
  obtain ⟨y, hy, h⟩ := IsAlgebraic.exists_integral_multiple
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ α))
  rcases lt_or_gt_of_ne hy with hy | hy
  · exact ⟨-y, by omega, by rw [neg_smul]; exact h.neg⟩
  · exact ⟨y, hy, h⟩

/-- Step 1: there is a basis of whole numbers. -/
theorem exists_whole_basis (hn : Module.finrank ℚ K = n) :
    ∃ b : Fin n → K, IsBasis b ∧ ∀ i, IsIntegral ℤ (b i) := by
  let b := Module.finBasisOfFinrankEq ℚ K hn
  choose c hc h using fun i => exists_multiple (b i)
  refine ⟨fun i => c i • b i, (isBasis_iff hn _).mpr ?_, h⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => g i * c i)
    (by rw [← hg]; exact sum_congr rfl fun i _ => by rw [mul_smul, Int.cast_smul_eq_zsmul]) i
  exact (mul_eq_zero.mp this).resolve_right (Int.cast_ne_zero.mpr (hc i).ne')

/-- Step 2: among these bases there is one whose discriminant has the least absolute value. -/
theorem exists_least (hn : Module.finrank ℚ K = n) :
    ∃ ω : Fin n → K, (IsBasis ω ∧ ∀ i, IsIntegral ℤ (ω i)) ∧
      ∀ b : Fin n → K, IsBasis b → (∀ i, IsIntegral ℤ (b i)) → |disc ω| ≤ |disc b| := by
  classical
  let P : ℕ → Prop := fun m => ∃ b : Fin n → K, (IsBasis b ∧ ∀ i, IsIntegral ℤ (b i)) ∧
    |disc b| = m
  have key : ∀ b : Fin n → K, (∀ i, IsIntegral ℤ (b i)) → ∃ m : ℕ, |disc b| = m := by
    intro b hb
    obtain ⟨d, hd⟩ := disc_integer hb
    exact ⟨d.natAbs, by rw [hd, Nat.cast_natAbs, Int.cast_abs]⟩
  have hP : ∃ m, P m := by
    obtain ⟨b, hb, hi⟩ := exists_whole_basis hn
    obtain ⟨m, hm⟩ := key b hi
    exact ⟨m, b, ⟨hb, hi⟩, hm⟩
  obtain ⟨ω, hω, hm⟩ := Nat.find_spec hP
  refine ⟨ω, hω, fun b hb hi => ?_⟩
  obtain ⟨m, h⟩ := key b hi
  rw [hm, h, Nat.cast_le]
  exact Nat.find_min' hP ⟨b, ⟨hb, hi⟩, h⟩

/-- The exchange in Step 3: replacing `ωᵢ` by an element with the coordinate `r` there multiplies the
discriminant by `r²`. -/
theorem disc_exchange (ω : Fin n → K) (y : Fin n → ℚ) (i : Fin n) :
    disc (Function.update ω i (∑ k, y k • ω k)) = y i ^ 2 * disc ω := by
  have h1 : Function.update ω i (∑ k, y k • ω k) =
      fun j => ∑ k, ((1 : Matrix (Fin n) (Fin n) ℚ).updateCol i y) k j • ω k := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, Matrix.one_apply]
  have h2 : ((1 : Matrix (Fin n) (Fin n) ℚ).updateCol i y).det = y i := by
    rw [← cramer_apply, cramer_one]; rfl
  rw [h1, disc_change, h2]

/-- Step 3: the coordinates of a whole number in a basis with the least discriminant are
integers. -/
theorem coordinates_integral (hn : Module.finrank ℚ K = n) {ω : Fin n → K} (hω : IsBasis ω)
    (hi : ∀ i, IsIntegral ℤ (ω i))
    (least : ∀ b : Fin n → K, IsBasis b → (∀ i, IsIntegral ℤ (b i)) → |disc ω| ≤ |disc b|)
    {α : K} (hα : IsIntegral ℤ α) (x : Fin n → ℚ) (hx : α = ∑ i, x i • ω i) (i : Fin n) :
    ∃ z : ℤ, x i = z := by
  by_contra hno
  set q : ℤ := ⌊x i⌋
  set r : ℚ := x i - q
  have r0 : 0 < r := lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le _))
    fun h => hno ⟨q, by linarith⟩
  have r1 : r < 1 := by have := Int.lt_floor_add_one (x i); linarith
  let y : Fin n → ℚ := Function.update x i r
  have hy : α - q • ω i = ∑ k, y k • ω k := by
    have h : ∀ k, y k • ω k = x k • ω k - if k = i then q • ω i else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk; simp [y, r, sub_smul, Int.cast_smul_eq_zsmul]
      · simp [y, hk]
    rw [sum_congr rfl fun k _ => h k, sum_sub_distrib, ← hx]
    simp
  have hd := disc_exchange ω y i
  rw [← hy, show y i = r by simp [y]] at hd
  have hD := disc_ne_zero hω
  have hb : IsBasis (Function.update ω i (α - q • ω i)) := by
    rw [isBasis_iff hn]
    by_contra h
    rw [disc_eq_zero h] at hd
    exact mul_ne_zero (pow_ne_zero 2 r0.ne') hD hd.symm
  have hw : ∀ k, IsIntegral ℤ (Function.update ω i (α - q • ω i) k) := by
    intro k
    by_cases hk : k = i
    · subst hk; simpa using hα.sub ((hi k).smul q)
    · simpa [hk] using hi k
  have := least _ hb hw
  rw [hd, abs_mul, abs_of_pos (pow_pos r0 2)] at this
  have : r ^ 2 < 1 := by nlinarith
  nlinarith [abs_pos.mpr hD]

/-- Integer coordinates in a basis are unique. -/
theorem coordinates_unique {ω : Fin n → K} (hω : LinearIndependent ℚ ω) {x y : Fin n → ℤ}
    (h : ∑ i, x i • ω i = ∑ i, y i • ω i) : x = y := by
  funext i
  have := Fintype.linearIndependent_iff.mp hω (fun i => (x i : ℚ) - y i) (by
    simp only [sub_smul, Int.cast_smul_eq_zsmul, sum_sub_distrib, h, sub_self]) i
  exact_mod_cast sub_eq_zero.mp this

/-- Steps 1 to 3: an integral basis exists. It is a basis of the field. -/
theorem exists_integral_basis (hn : Module.finrank ℚ K = n) :
    ∃ ω : Fin n → K, IsIntegralBasis ω ∧ IsBasis ω := by
  obtain ⟨ω, ⟨hω, hi⟩, least⟩ := exists_least hn
  refine ⟨ω, ⟨hi, fun α hα => ?_⟩, hω⟩
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    (hω.2 ▸ Submodule.mem_top : α ∈ Submodule.span ℚ (Set.range ω))
  choose z hz using coordinates_integral hn hω hi least hα x hx.symm
  have hz' : α = ∑ i, z i • ω i := by
    rw [← hx]; exact sum_congr rfl fun i _ => by rw [hz, Int.cast_smul_eq_zsmul]
  exact ⟨z, hz', fun y hy => coordinates_unique hω.1 (hy.symm.trans hz')⟩

omit [NumberField K] in
/-- Whole numbers are written in an integral basis by an integer matrix. -/
theorem exists_matrix {m : ℕ} {ω : Fin n → K} (hω : IsIntegralBasis ω) {b : Fin m → K}
    (hb : ∀ j, IsIntegral ℤ (b j)) :
    ∃ C : Matrix (Fin n) (Fin m) ℤ, ∀ j, b j = ∑ i, C i j • ω i := by
  choose x hx using fun j => (hω.2 (b j) (hb j)).exists
  exact ⟨of fun i j => x j i, hx⟩

/-- Part (b) of `nt.whole.trace-form` for an integer matrix. -/
theorem disc_change_int {ω b : Fin n → K} (C : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ j, b j = ∑ i, C i j • ω i) : disc b = (C.det : ℚ) ^ 2 * disc ω := by
  have : b = fun j => ∑ i, (C.map (Int.castRingHom ℚ)) i j • ω i := by
    funext j; rw [h]; exact sum_congr rfl fun i _ => by simp [Int.cast_smul_eq_zsmul]
  rw [this, disc_change, ← eq_intCast (Int.castRingHom ℚ), RingHom.map_det]
  rfl

omit [NumberField K] in
/-- If `ω'` is written in `ω` by `A` and `ω` in `ω'` by `B`, then `A B = 1`. -/
theorem mul_eq_one {ω ω' : Fin n → K} (hω : IsIntegralBasis ω) {A B : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ j, ω' j = ∑ i, A i j • ω i) (hB : ∀ j, ω j = ∑ i, B i j • ω' i) : A * B = 1 := by
  ext i j
  have h1 : ω j = ∑ i, (A * B) i j • ω i := by
    conv_lhs => rw [hB j]
    simp only [hA, smul_sum, Matrix.mul_apply, sum_smul, smul_smul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [mul_comm]
  have h2 : ω j = ∑ i, (1 : Matrix (Fin n) (Fin n) ℤ) i j • ω i := by simp [Matrix.one_apply]
  exact congrFun ((hω.2 (ω j) (hω.1 j)).unique (y₁ := fun i => (A * B) i j)
    (y₂ := fun i => (1 : Matrix (Fin n) (Fin n) ℤ) i j) h1 h2) i

/-- Step 4: two integral bases have the same discriminant. -/
theorem disc_unique {ω ω' : Fin n → K} (hω : IsIntegralBasis ω) (hω' : IsIntegralBasis ω') :
    disc ω = disc ω' := by
  obtain ⟨A, hA⟩ := exists_matrix hω hω'.1
  obtain ⟨B, hB⟩ := exists_matrix hω' hω.1
  have h : A.det * B.det = 1 := by rw [← det_mul, mul_eq_one hω hA hB, det_one]
  rw [disc_change_int A hA]
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h) with h | h <;> simp [h]

/-- `nt.whole.integral-basis.proof`: an integral basis exists, and all integral bases have the same
discriminant, an integer other than zero. -/
theorem integral_basis (hn : Module.finrank ℚ K = n) :
    (∃ ω : Fin n → K, IsIntegralBasis ω) ∧
    ∃ d : ℤ, d ≠ 0 ∧ ∀ ω : Fin n → K, IsIntegralBasis ω → disc ω = d := by
  obtain ⟨ω, hω, hb⟩ := exists_integral_basis hn
  obtain ⟨d, hd⟩ := disc_integer hω.1
  refine ⟨⟨ω, hω⟩, d, ?_, fun ω' hω' => (disc_unique hω' hω).trans hd⟩
  rintro rfl
  exact disc_ne_zero hb (by simpa using hd)

/-- An integral basis is a basis of the field. -/
theorem IsIntegralBasis.isBasis (hn : Module.finrank ℚ K = n) {ω : Fin n → K}
    (hω : IsIntegralBasis ω) : IsBasis ω := by
  obtain ⟨-, d, hd, h⟩ := integral_basis (K := K) hn
  rw [isBasis_iff hn]
  by_contra hno
  exact hd (by exact_mod_cast (h ω hω).symm.trans (disc_eq_zero hno))

/-- The discriminant `d_K` of the field. -/
noncomputable def fieldDisc (K : Type*) [Field K] [NumberField K] : ℤ :=
  (integral_basis (K := K) rfl).2.choose

theorem fieldDisc_ne_zero : fieldDisc K ≠ 0 := (integral_basis (K := K) rfl).2.choose_spec.1

theorem disc_eq_fieldDisc (hn : Module.finrank ℚ K = n) {ω : Fin n → K}
    (hω : IsIntegralBasis ω) : disc ω = fieldDisc K := by
  subst hn; exact (integral_basis (K := K) rfl).2.choose_spec.2 ω hω

/-- The case `K = ℚ` in the statement: the integral bases are `1` and `-1`, and the discriminant
is `1`. -/
theorem rational_field : (∀ ω : Fin 1 → ℚ, IsIntegralBasis ω ↔ ω 0 = 1 ∨ ω 0 = -1) ∧
    fieldDisc ℚ = 1 := by
  have whole : ∀ a : ℚ, IsIntegral ℤ a ↔ ∃ z : ℤ, (z : ℚ) = a := fun a =>
    IsIntegrallyClosed.isIntegral_iff
  have key : ∀ ω : Fin 1 → ℚ, IsIntegralBasis ω ↔ ω 0 = 1 ∨ ω 0 = -1 := by
    intro ω
    constructor
    · rintro ⟨h, h'⟩
      obtain ⟨z, hz⟩ := (whole _).mp (h 0)
      obtain ⟨x, hx, -⟩ := h' 1 isIntegral_one
      have : x 0 * z = 1 := by
        have : (1 : ℚ) = x 0 * z := by simpa [hz] using hx
        exact_mod_cast this.symm
      rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one_right _ this) with h | h <;>
        simp [← hz, h]
    · intro h
      have hs : ω 0 * ω 0 = 1 := by rcases h with h | h <;> simp [h]
      have h0 : ω 0 ≠ 0 := by rintro h; simp [h] at hs
      refine ⟨fun i => ?_, fun α hα => ?_⟩
      · rw [Fin.fin_one_eq_zero i]
        rcases h with h | h <;> rw [h]
        exacts [isIntegral_one, isIntegral_one.neg]
      · have hw : IsIntegral ℤ (α * ω 0) := hα.mul (by
          rcases h with h | h <;> rw [h]
          exacts [isIntegral_one, isIntegral_one.neg])
        obtain ⟨z, hz⟩ := (whole _).mp hw
        refine ⟨fun _ => z, by simp [hz, mul_assoc, hs], fun y hy => funext fun i => ?_⟩
        rw [Fin.fin_one_eq_zero i]
        have : (y 0 : ℚ) = z := by rw [hz, hy]; simp [mul_assoc, hs]
        exact_mod_cast this
  refine ⟨key, ?_⟩
  have h := disc_eq_fieldDisc (Module.finrank_self ℚ) ((key fun _ => 1).mpr (.inl rfl))
  have h1 : disc (fun _ : Fin 1 => (1 : ℚ)) = 1 := by
    simp [disc, TraceForm.gram]
  exact_mod_cast h.symm.trans h1

end Arche.Lessons.First.W8Whole.IntegralBasis
