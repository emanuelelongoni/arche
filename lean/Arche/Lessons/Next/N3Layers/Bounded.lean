import Arche.Lessons.First.W7Embeddings.Generator
import Arche.Lessons.Galois.FalsePrimitive
import Arche.Lessons.Next.N3Layers.ByPlaces

/-!
# Bad coefficients, and small degrees

Certifies `x.fld.layers.bounded.solution`.
-/

namespace Arche.Lessons.Next.N3Layers.Bounded

open Polynomial IntermediateField Module Shared

/-! ### Part (a) -/

/-- The field `F = ℚ(α, ω)`. -/
noncomputable abbrev F : IntermediateField ℚ ℂ := ℚ⟮α, ω⟯

noncomputable abbrev A : F := ⟨α, subset_adjoin ℚ _ (by simp)⟩
noncomputable abbrev W : F := ⟨ω, subset_adjoin ℚ _ (by simp)⟩

theorem A_cube : A ^ 3 = 2 := Subtype.ext α_cube
theorem W_eq : W ^ 2 + W + 1 = 0 := Subtype.ext ω_eq

theorem ω_sq_ne : ω ^ 2 ≠ 1 := by
  intro h
  apply ω_ne_one
  linear_combination ω_cube - ω * h

/-- An embedding sends `α` to one of `α, ωα, ω²α`. -/
theorem image_A (τ : F →ₐ[ℚ] ℂ) : ∃ j : Fin 3, τ A = ω ^ (j : ℕ) * α := by
  have h : τ A ^ 3 = 2 := by rw [← map_pow, A_cube, map_ofNat]
  have : (τ A - α) * ((τ A - ω * α) * (τ A - ω ^ 2 * α)) = 0 := by
    linear_combination h - α_cube - τ A * α * (τ A - ω * α) * ω_eq - α ^ 3 * ω_cube
  rcases mul_eq_zero.mp this with h | h
  · exact ⟨0, by simpa using sub_eq_zero.mp h⟩
  rcases mul_eq_zero.mp h with h | h
  · exact ⟨1, by simpa using sub_eq_zero.mp h⟩
  · exact ⟨2, by simpa using sub_eq_zero.mp h⟩

/-- It sends `ω` to `ω` or `ω²`. -/
theorem image_W (τ : F →ₐ[ℚ] ℂ) : ∃ e : Fin 2, τ W = ω ^ ((e : ℕ) + 1) := by
  have h : τ W ^ 2 + τ W + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one τ, ← map_add, W_eq, map_zero]
  have : (τ W - ω) * (τ W - ω ^ 2) = 0 := by
    linear_combination h - τ W * ω_eq + ω_cube
  rcases mul_eq_zero.mp this with h | h
  · exact ⟨0, by simpa using sub_eq_zero.mp h⟩
  · exact ⟨1, by simpa using sub_eq_zero.mp h⟩

theorem determined {τ τ' : F →ₐ[ℚ] ℂ} (h1 : τ A = τ' A) (h2 : τ W = τ' W) : τ = τ' := by
  refine algHom_ext_of_eq_adjoin ℚ (s := {α, ω}) rfl fun x hx => ?_
  rcases hx with rfl | rfl
  exacts [h1, h2]

/-- There are six embeddings. -/
theorem card_six : Nat.card (F →ₐ[ℚ] ℂ) = finrank ℚ F := by
  rw [← Nat.card_congr (RingHom.equivRatAlgHom _ _), First.W7Embeddings.Count.complex F]

/-- So all six pairs of images occur. -/
theorem all_six (j : Fin 3) (e : Fin 2) :
    ∃ τ : F →ₐ[ℚ] ℂ, τ A = ω ^ (j : ℕ) * α ∧ τ W = ω ^ ((e : ℕ) + 1) := by
  choose J hJ using image_A
  choose E hE using image_W
  have inj : Function.Injective fun τ => (J τ, E τ) := by
    intro τ τ' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact determined (by rw [hJ, hJ, h1]) (by rw [hE, hE, h2])
  have surj := (inj.bijective_of_nat_card_le (by
    rw [card_six, degree_six.2, Nat.card_eq_fintype_card]
    decide)).surjective
  obtain ⟨τ, hτ⟩ := surj (j, e)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hτ
  exact ⟨τ, hJ τ, hE τ⟩

/-- `ω` is not rational. -/
theorem ω_irrational (r : ℚ) : (r : ℂ) ≠ ω := by
  intro h
  have := ω_eq
  rw [← h] at this
  have : r ^ 2 + r + 1 = 0 := by exact_mod_cast this
  nlinarith [sq_nonneg (2 * r + 1)]

/-- The second factors `1 + cω` and `1 + cω²` are not 0. -/
theorem factor_ne (c : ℚ) (e : Fin 2) : 1 + c * ω ^ ((e : ℕ) + 1) ≠ 0 := by
  intro h
  fin_cases e
  · have h : 1 + c * ω = 0 := by simpa using h
    have hc : (c : ℂ) ≠ 0 := by rintro hc; simp [hc] at h
    refine ω_irrational (-1 / c) ?_
    push_cast
    rw [div_eq_iff hc]
    linear_combination -h
  · have h : 1 + c * ω ^ 2 = 0 := by simpa using h
    refine ω_irrational (-c) ?_
    push_cast
    linear_combination c * ω_cube - ω * h

/-- The powers `1, ω, ω²` are different. -/
theorem powers {i j : Fin 3} (h : ω ^ (i : ℕ) = ω ^ (j : ℕ)) : i = j :=
  Fin.ext (First.W7Embeddings.NormalLattice.ω_primitive.pow_inj i.2 j.2 h)

/-- The three equations `1 + cω = ω^j (1 + cω²)`. -/
theorem equations (c : ℚ) (j : Fin 3) (h : 1 + c * ω = ω ^ (j : ℕ) * (1 + c * ω ^ 2)) :
    (j = 0 ∧ c = 0) ∨ (j = 1 ∧ c = 1) := by
  have h1 : (1 : ℂ) - ω ≠ 0 := sub_ne_zero.mpr ω_ne_one.symm
  have h0 : ω ≠ 0 := by intro h; have := ω_cube; simp [h] at this
  fin_cases j
  · have h : 1 + c * ω = 1 + c * ω ^ 2 := by simpa using h
    have : (c : ℂ) * (ω * (1 - ω)) = 0 := by linear_combination h
    exact .inl ⟨rfl, by simpa using (mul_eq_zero.mp this).resolve_right (mul_ne_zero h0 h1)⟩
  · have h : 1 + c * ω = ω * (1 + c * ω ^ 2) := by simpa using h
    have : (1 - ω) * (1 - (c : ℂ)) = 0 := by linear_combination h + c * ω_cube
    have := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h1)
    exact .inr ⟨rfl, by exact_mod_cast this.symm⟩
  · have h : 1 + c * ω = ω ^ 2 * (1 + c * ω ^ 2) := by simpa using h
    exact (ω_sq_ne (by linear_combination -h - c * ω * ω_cube)).elim

/-- The element `γ = α(1 + cω)` of `F`. -/
noncomputable def γ (c : ℚ) : F := A * (1 + (c : F) * W)

theorem image {τ : F →ₐ[ℚ] ℂ} {j : Fin 3} {e : Fin 2} (h1 : τ A = ω ^ (j : ℕ) * α)
    (h2 : τ W = ω ^ ((e : ℕ) + 1)) (c : ℚ) :
    τ (γ c) = ω ^ (j : ℕ) * α * (1 + c * ω ^ ((e : ℕ) + 1)) := by
  rw [γ, map_mul, map_add, map_mul, map_one, map_ratCast, h1, h2]

/-- Two images with different second factors: move the power of `ω` to one side. -/
theorem cross {c : ℚ} {i j : Fin 3}
    (h : ω ^ (i : ℕ) * α * (1 + c * ω) = ω ^ (j : ℕ) * α * (1 + c * ω ^ 2)) :
    ∃ k : Fin 3, 1 + c * ω = ω ^ (k : ℕ) * (1 + c * ω ^ 2) := by
  have h : ω ^ (i : ℕ) * (1 + c * ω) = ω ^ (j : ℕ) * (1 + c * ω ^ 2) :=
    mul_left_cancel₀ α_ne (by linear_combination h)
  have hi : ω ^ (3 - (i : ℕ)) * ω ^ (i : ℕ) = 1 := by
    rw [← pow_add, Nat.sub_add_cancel i.2.le, ω_cube]
  refine ⟨⟨(3 - (i : ℕ) + j) % 3, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
  change _ = ω ^ ((3 - (i : ℕ) + j) % 3) * _
  rw [← pow_eq_pow_mod _ ω_cube, pow_add]
  linear_combination ω ^ (3 - (i : ℕ)) * h - (1 + c * ω) * hi

/-- Two of the six images are equal exactly for `c = 0` and `c = 1`. -/
theorem coincide (c : ℚ) :
    (∃ τ τ' : F →ₐ[ℚ] ℂ, τ ≠ τ' ∧ τ (γ c) = τ' (γ c)) ↔ c = 0 ∨ c = 1 := by
  constructor
  · rintro ⟨τ, τ', ne, h⟩
    obtain ⟨j, h1⟩ := image_A τ
    obtain ⟨e, h2⟩ := image_W τ
    obtain ⟨j', h1'⟩ := image_A τ'
    obtain ⟨e', h2'⟩ := image_W τ'
    rw [image h1 h2, image h1' h2'] at h
    have finish : (∃ k : Fin 3, 1 + c * ω = ω ^ (k : ℕ) * (1 + c * ω ^ 2)) → c = 0 ∨ c = 1 :=
      fun ⟨k, hk⟩ => (equations c k hk).imp And.right And.right
    by_cases he : e = e'
    · -- the same second factor
      subst he
      have hj := powers (mul_right_cancel₀ α_ne (mul_right_cancel₀ (factor_ne c e) h))
      subst hj
      exact (ne (determined (h1.trans h1'.symm) (h2.trans h2'.symm))).elim
    · fin_cases e <;> fin_cases e'
      · exact (he rfl).elim
      · exact finish (cross (i := j) (j := j') (by simpa using h))
      · exact finish (cross (i := j') (j := j) (by simpa using h.symm))
      · exact (he rfl).elim
  · obtain ⟨τ, h1, h2⟩ := all_six 0 0
    rintro (rfl | rfl)
    · obtain ⟨τ', h1', h2'⟩ := all_six 0 1
      refine ⟨τ, τ', ?_, by rw [image h1 h2, image h1' h2']; simp⟩
      rintro rfl
      have h := h2.symm.trans h2'
      have h : ω = ω ^ 2 := by simpa using h
      exact ω_sq_ne (by linear_combination ω * h + ω_cube)
    · obtain ⟨τ', h1', h2'⟩ := all_six 1 1
      refine ⟨τ, τ', ?_, ?_⟩
      · rintro rfl
        have h := mul_right_cancel₀ α_ne (h1.symm.trans h1')
        exact absurd (powers h) (by decide)
      · rw [image h1 h2, image h1' h2']
        have : (1 : ℂ) + ω = ω * (1 + ω ^ 2) := by linear_combination -ω_cube
        simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, zero_add, Rat.cast_one, one_mul]
        linear_combination α * this

/-- Step 1. The answer to (a). -/
theorem step1 (c : ℚ) : ℚ⟮α + c * (ω * α)⟯ ≠ ℚ⟮α, ω⟯ ↔ c = 0 ∨ c = 1 := by
  have val : α + c * (ω * α) = (γ c : ℂ) := by
    change _ = α * (1 + (((c : F) : ℂ)) * ω)
    push_cast
    ring
  have top : ℚ⟮α + c * (ω * α)⟯ = F ↔ ℚ⟮γ c⟯ = ⊤ := by
    rw [val, ← lift_adjoin_simple]
    conv_lhs => rhs; rw [← lift_top (F := ℚ) F]
    exact (lift_injective F).eq_iff
  rw [← coincide, Ne, top]
  constructor
  · intro h
    by_contra! hno
    exact h (First.W7Embeddings.Generator.step2 card_six fun τ τ' e =>
      by_contra fun ne => hno τ τ' ne e)
  · rintro ⟨τ, τ', ne, e⟩ h
    exact ne (First.W7Embeddings.Generator.step1 h e)

/-! ### Part (b) -/

/-- Step 2. An element of largest degree generates `L`. -/
theorem step2 {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L] {n : ℕ}
    (h : ∀ a : L, finrank K K⟮a⟯ ≤ n) :
    (∃ γ : L, K⟮γ⟯ = ⊤) ∧ FiniteDimensional K L ∧ finrank K L ≤ n := by
  have int (a : L) : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  -- an element of largest degree
  obtain ⟨γ, hγ⟩ : ∃ γ : L, ∀ a : L, finrank K K⟮a⟯ ≤ finrank K K⟮γ⟯ := by
    obtain ⟨γ, hγ⟩ := Nat.sSup_mem (s := Set.range fun a : L => finrank K K⟮a⟯) ⟨_, 0, rfl⟩
      ⟨n, by rintro _ ⟨a, rfl⟩; exact h a⟩
    refine ⟨γ, fun a => ?_⟩
    have hγ : finrank K K⟮γ⟯ = _ := hγ
    rw [hγ]
    exact le_csSup ⟨n, by rintro _ ⟨a, rfl⟩; exact h a⟩ ⟨a, rfl⟩
  have all (a : L) : a ∈ K⟮γ⟯ := by
    -- `K(γ, a)` has a primitive element
    have fin : FiniteDimensional K K⟮γ, a⟯ := finiteDimensional_adjoin fun x _ => int x
    let T : Set K⟮γ, a⟯ := {⟨γ, subset_adjoin K _ (by simp)⟩, ⟨a, subset_adjoin K _ (by simp)⟩}
    have gen : adjoin K T = ⊤ := First.W7Embeddings.SharedCount.adjoin_top T (by simp [T])
    obtain ⟨γ', hγ'⟩ := (ByPlaces.primitive.{_, _, 0} T gen fun x _ =>
      Algebra.IsSeparable.isSeparable K x).1
    have eq : K⟮(γ' : L)⟯ = K⟮γ, a⟯ := by
      rw [← lift_adjoin_simple, hγ', lift_top]
    -- `K(γ) ⊆ K(γ')`, and the degree is not larger
    have le : K⟮γ⟯ ≤ K⟮(γ' : L)⟯ := by
      rw [eq, adjoin_simple_le_iff]
      exact subset_adjoin K _ (by simp)
    have := adjoin.finiteDimensional (int (γ' : L))
    rw [eq_of_le_of_finrank_le le (hγ γ'), eq]
    exact subset_adjoin K _ (by simp)
  have top : K⟮γ⟯ = ⊤ := eq_top_iff.mpr fun a _ => all a
  have hn := h γ
  have fin := adjoin.finiteDimensional (int γ)
  rw [top] at hn fin
  exact ⟨⟨γ, top⟩, Module.Finite.equiv (topEquiv (F := K) (E := L)).toLinearEquiv,
    by rwa [finrank_top'] at hn⟩

/-! ### Part (c) -/

/-- Step 3. In the field of the cited witness every element has at most the degree `p`, and the
degree is `p²`. -/
theorem step3 (p : ℕ) [Fact p.Prime] :
    (∀ a : Galois.FalsePrimitive.L p,
      finrank (Galois.FalsePrimitive.K p) (Galois.FalsePrimitive.K p)⟮a⟯ ≤ p) ∧
    FiniteDimensional (Galois.FalsePrimitive.K p) (Galois.FalsePrimitive.L p) ∧
    finrank (Galois.FalsePrimitive.K p) (Galois.FalsePrimitive.L p) = p ^ 2 ∧ p < p ^ 2 := by
  obtain ⟨fin, deg, h⟩ := Galois.FalsePrimitive.witness p
  refine ⟨fun a => (h a).2.1, fin, deg, ?_⟩
  have := (Fact.out : p.Prime).two_le
  nlinarith

/-- `x.fld.layers.bounded.solution`. Part (a) with `α = ∛2` and `ω = e^{2πi/3}`; part (b); part (c),
that (b) is false for algebraic extensions in general. -/
theorem solution :
    (α = (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) ∧ ω = Complex.exp (2 * Real.pi * Complex.I / 3) ∧
      ∀ c : ℚ, ℚ⟮α + c * (ω * α)⟯ ≠ ℚ⟮α, ω⟯ ↔ c = 0 ∨ c = 1) ∧
    (∀ (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L] (n : ℕ),
      (∀ a : L, finrank K K⟮a⟯ ≤ n) → FiniteDimensional K L ∧ finrank K L ≤ n) ∧
    ¬ (∀ (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (n : ℕ),
      (∀ a : L, finrank K K⟮a⟯ ≤ n) → FiniteDimensional K L ∧ finrank K L ≤ n) ∧
    ∀ (p : ℕ) [Fact p.Prime],
      (∀ a : Galois.FalsePrimitive.L p,
        finrank (Galois.FalsePrimitive.K p) (Galois.FalsePrimitive.K p)⟮a⟯ ≤ p) ∧
      FiniteDimensional (Galois.FalsePrimitive.K p) (Galois.FalsePrimitive.L p) ∧
      finrank (Galois.FalsePrimitive.K p) (Galois.FalsePrimitive.L p) = p ^ 2 ∧ p < p ^ 2 := by
  refine ⟨⟨α_def, ω_def, step1⟩, fun K L _ _ _ _ n h => (step2 h).2, fun h => ?_,
    fun p _ => step3 p⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨h1, fin, h2, h3⟩ := step3 2
  have h4 := (h (Galois.FalsePrimitive.K 2) (Galois.FalsePrimitive.L 2) 2 h1).2
  omega

end Arche.Lessons.Next.N3Layers.Bounded
