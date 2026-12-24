import Arche.Lessons.First.W7Embeddings.EgCount

/-!
# A generator has as many images as there are embeddings

Certifies `x.fld.embeddings.generator.solution`.
-/

namespace Arche.Lessons.First.W7Embeddings.Generator

open IntermediateField Module SharedCount
open Arche.Lessons.First.W7Extensions

section PartA
variable {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]

/-- The restriction of an embedding of `L` to `K(a)`. -/
def res (a : L) (σ : L →ₐ[K] Ω) : K⟮a⟯ →ₐ[K] Ω := σ.comp K⟮a⟯.val

/-- An embedding of `K(a)` over `K` is determined by the image of `a`. -/
theorem determined {a : L} {τ τ' : K⟮a⟯ →ₐ[K] Ω}
    (h : τ (AdjoinSimple.gen K a) = τ' (AdjoinSimple.gen K a)) : τ = τ' := by
  refine algHom_ext_of_eq_adjoin K (s := {a}) rfl fun x hx => ?_
  obtain rfl : x = a := hx
  exact h

/-- Step 1. If `L = K(a)`, then the `σ_i(a)` are different. -/
theorem step1 {a : L} (ha : K⟮a⟯ = ⊤) : Function.Injective fun σ : L →ₐ[K] Ω => σ a := by
  intro σ σ' h
  have : res a σ = res a σ' := determined h
  refine AlgHom.ext fun x => ?_
  exact DFunLike.congr_fun this ⟨x, ha ▸ mem_top⟩

variable [FiniteDimensional K L]

/-- Step 2. If the `σ_i(a)` are different, then `K(a)` has at least `n` embeddings, so
`n ≤ [K(a) : K]` and `L = K(a)`. -/
theorem step2 (hn : Nat.card (L →ₐ[K] Ω) = finrank K L) {a : L}
    (h : Function.Injective fun σ : L →ₐ[K] Ω => σ a) : K⟮a⟯ = ⊤ := by
  have inj : Function.Injective (res (K := K) (Ω := Ω) a) := fun σ σ' e =>
    h (DFunLike.congr_fun e (AdjoinSimple.gen K a))
  obtain ⟨fin, le⟩ := Count.step1 (L := K⟮a⟯) (algebraMap K Ω)
  have : Finite (K⟮a⟯ →ₐ[K] Ω) := Finite.of_equiv _ Ext.algHom
  rw [Nat.card_congr Ext.algHom] at le
  refine eq_of_le_of_finrank_le le_top ?_
  rw [finrank_top', ← hn]
  exact (Nat.card_le_card_of_injective _ inj).trans le

/-- Every embedding of `K(a)` extends to `L`: otherwise `L` would have fewer than
`[K(a) : K] [L : K(a)]` embeddings. -/
theorem res_surjective (hn : Nat.card (L →ₐ[K] Ω) = finrank K L) (a : L) :
    Function.Surjective (res (K := K) (Ω := Ω) a) := by
  classical
  intro τ₀
  by_contra! hno
  let σ := algebraMap K Ω
  let e := Ext.algHom (K := K) (L := K⟮a⟯) (Ω := Ω)
  have fin := (Count.step1 (L := K⟮a⟯) σ).1
  have := Fintype.ofFinite (Ext σ K⟮a⟯)
  have finE (τ : Ext σ K⟮a⟯) : Finite (Ext τ.1 L) := (Count.step1 τ.1).1
  have h0 : Nat.card (Ext (e.symm τ₀).1 L) = 0 := by
    have : IsEmpty (Ext (e.symm τ₀).1 L) := ⟨fun ρ =>
      hno (Ext.algHom (K := K) ((Count.restrict (M := K⟮a⟯) σ).symm ⟨e.symm τ₀, ρ⟩))
        (AlgHom.ext fun x => ρ.apply x)⟩
    exact Nat.card_of_isEmpty
  have lt : ∑ τ : Ext σ K⟮a⟯, Nat.card (Ext τ.1 L) < ∑ _τ : Ext σ K⟮a⟯, finrank K⟮a⟯ L :=
    Finset.sum_lt_sum (fun τ _ => (Count.step1 τ.1).2)
      ⟨e.symm τ₀, Finset.mem_univ _, by rw [h0]; exact finrank_pos⟩
  have total : Nat.card (Ext σ L) = finrank K L := by rw [Nat.card_congr Ext.algHom, hn]
  rw [← Nat.card_sigma, ← Nat.card_congr (Count.restrict (M := K⟮a⟯) (N := L) σ), total,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
    ← finrank_mul_finrank K K⟮a⟯ L] at lt
  exact absurd (Nat.mul_le_mul_right _ (Count.step1 (L := K⟮a⟯) σ).2) (not_le.mpr lt)

/-- The answer to (a): the number of different images of `a` is `[K(a) : K]`. -/
theorem number (hn : Nat.card (L →ₐ[K] Ω) = finrank K L) (a : L) :
    Nat.card (Set.range fun σ : L →ₐ[K] Ω => σ a) = finrank K K⟮a⟯ := by
  have inj : Function.Injective fun τ : K⟮a⟯ →ₐ[K] Ω => τ (AdjoinSimple.gen K a) :=
    fun _ _ => determined
  have hr : (Set.range fun σ : L →ₐ[K] Ω => σ a) =
      Set.range fun τ : K⟮a⟯ →ₐ[K] Ω => τ (AdjoinSimple.gen K a) :=
    (res_surjective hn a).range_comp fun τ : K⟮a⟯ →ₐ[K] Ω => τ (AdjoinSimple.gen K a)
  rw [hr, Nat.card_range_of_injective inj, ← Nat.card_congr Ext.algHom]
  exact (Count.step1 (L := K⟮a⟯) (algebraMap K Ω)).2.antisymm
    (Count.step2_count (algebraMap K Ω) (by rw [Nat.card_congr Ext.algHom, hn]) a)

end PartA

/-! ### Part (b) -/

open EgCount

/-- `√6 = √2 √3` as an element of `L = ℚ(√2, √3)`. -/
noncomputable abbrev s6 : EgCount.L := s2 * s3

/-- Two combinations of `1, √2, √3, √6` that are equal as complex numbers have equal coordinates. -/
theorem compare {w x y z w' x' y' z' : ℚ}
    (h : ((FourNumbers.num w x y z : ℝ) : ℂ) = (FourNumbers.num w' x' y' z' : ℝ)) :
    w = w' ∧ x = x' ∧ y = y' ∧ z = z' := by
  have h := Complex.ofReal_injective h
  obtain ⟨h0, h1, h2, h3⟩ := FourNumbers.compare (w := w - w') (x := x - x') (y := y - y')
    (z := z - z') (by simp only [FourNumbers.num] at h ⊢; push_cast; linear_combination h)
  exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3⟩

theorem root6 : ((√6 : ℝ) : ℂ) = (√2 : ℝ) * (√3 : ℝ) := by
  rw [FourNumbers.root6, Complex.ofReal_mul]

/-- The images of the three numbers under the embedding with the signs `ε, δ`. -/
theorem images {τ : EgCount.L →ₐ[ℚ] ℂ} {ε δ : ℤˣ} (h2 : τ s2 = ((ε : ℤ) : ℂ) * (√2 : ℝ))
    (h3 : τ s3 = ((δ : ℤ) : ℂ) * (√3 : ℝ)) :
    τ (s2 + s3) = (FourNumbers.num 0 (ε : ℤ) (δ : ℤ) 0 : ℝ) ∧
    τ (1 + s2 + s6) = (FourNumbers.num 1 (ε : ℤ) 0 ((ε : ℤ) * (δ : ℤ)) : ℝ) ∧
    τ s6 = (FourNumbers.num 0 0 0 ((ε : ℤ) * (δ : ℤ)) : ℝ) := by
  simp only [FourNumbers.num, map_add, map_mul, map_one, h2, h3]
  push_cast
  rw [root6]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem sign_ext {ε ε' : ℤˣ} (h : ((ε : ℤ) : ℚ) = ((ε' : ℤ) : ℚ)) : ε = ε' :=
  Units.ext (Int.cast_injective h)

/-- An element of `L` generates `L` exactly if its images are different, by (a). -/
theorem criterion (a : EgCount.L) :
    ℚ⟮(a : ℝ)⟯ = EgCount.L ↔ Function.Injective fun τ : EgCount.L →ₐ[ℚ] ℂ => τ a := by
  have h : ℚ⟮(a : ℝ)⟯ = EgCount.L ↔ ℚ⟮a⟯ = ⊤ := by
    rw [← lift_adjoin_simple]
    conv_lhs => rhs; rw [← lift_top (F := ℚ) EgCount.L]
    exact (lift_injective EgCount.L).eq_iff
  rw [h]
  exact ⟨step1, step2 (card_L.trans degree_L.symm)⟩

/-- Step 3, `√2 + √3`: the four images `ε√2 + δ√3` are different. -/
theorem first : ℚ⟮√(2 : ℝ) + √3⟯ = EgCount.L := by
  refine (criterion (s2 + s3)).mpr fun τ τ' h => ?_
  obtain ⟨⟨ε, δ⟩, h2, h3⟩ := signs τ
  obtain ⟨⟨ε', δ'⟩, h2', h3'⟩ := signs τ'
  have h : τ (s2 + s3) = τ' (s2 + s3) := h
  rw [(images h2 h3).1, (images h2' h3').1] at h
  obtain ⟨-, e, d, -⟩ := compare h
  refine EgCount.determined ?_ ?_
  · rw [h2, h2', sign_ext e]
  · rw [h3, h3', sign_ext d]

/-- Step 3, `1 + √2 + √6`: the four images `1 + ε√2 + εδ√6` are different. -/
theorem second : ℚ⟮1 + √(2 : ℝ) + √6⟯ = EgCount.L := by
  have e6 : 1 + √(2 : ℝ) + √6 = ((1 + s2 + s6 : EgCount.L) : ℝ) := by
    rw [FourNumbers.root6]; rfl
  rw [e6]
  refine (criterion _).mpr fun τ τ' h => ?_
  obtain ⟨⟨ε, δ⟩, h2, h3⟩ := signs τ
  obtain ⟨⟨ε', δ'⟩, h2', h3'⟩ := signs τ'
  have h : τ (1 + s2 + s6) = τ' (1 + s2 + s6) := h
  rw [(images h2 h3).2.1, (images h2' h3').2.1] at h
  obtain ⟨-, e, -, d⟩ := compare h
  have e := sign_ext e
  have d : δ = δ' := by
    have hε : ((ε' : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ε'.ne_zero
    rw [e] at d
    exact sign_ext (mul_left_cancel₀ hε d)
  refine EgCount.determined ?_ ?_
  · rw [h2, h2', e]
  · rw [h3, h3', d]

/-- Step 3, `√6`: the only images are `√6` and `-√6`. -/
theorem third_images : (Set.range fun τ : EgCount.L →ₐ[ℚ] ℂ => τ s6) =
    {((√6 : ℝ) : ℂ), -((√6 : ℝ) : ℂ)} := by
  ext z
  constructor
  · rintro ⟨τ, rfl⟩
    obtain ⟨⟨ε, δ⟩, h2, h3⟩ := signs τ
    change τ s6 = _ ∨ τ s6 = _
    rw [map_mul, h2, h3, root6]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
      simp
  · rintro (rfl | rfl)
    · obtain ⟨τ, ⟨h2, h3⟩, -⟩ := all_signs 1 1
      exact ⟨τ, by change τ s6 = _; rw [map_mul, h2, h3, root6]; simp⟩
    · obtain ⟨τ, ⟨h2, h3⟩, -⟩ := all_signs (-1) 1
      exact ⟨τ, by change τ s6 = _; rw [map_mul, h2, h3, root6]; simp⟩

/-- Step 3. So `√6` does not generate `L`. -/
theorem third : ℚ⟮√(6 : ℝ)⟯ ≠ EgCount.L := by
  have e6 : √(6 : ℝ) = ((s6 : EgCount.L) : ℝ) := FourNumbers.root6
  rw [e6]
  intro h
  have hc := Nat.card_range_of_injective ((criterion s6).mp h)
  rw [third_images, card_L, Nat.card_coe_set_eq] at hc
  have := Set.ncard_insert_le ((√6 : ℝ) : ℂ) {-((√6 : ℝ) : ℂ)}
  rw [Set.ncard_singleton] at this
  omega

/-- `x.fld.embeddings.generator.solution`. For a finite extension with exactly `[L : K]` embeddings
into `Ω` over `K`: the criterion (a) and the number of different images; then (b). -/
theorem generator :
    (∀ (K L Ω : Type*) [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
      [FiniteDimensional K L], Nat.card (L →ₐ[K] Ω) = finrank K L → ∀ a : L,
      (K⟮a⟯ = ⊤ ↔ Function.Injective fun σ : L →ₐ[K] Ω => σ a) ∧
      Nat.card (Set.range fun σ : L →ₐ[K] Ω => σ a) = finrank K K⟮a⟯) ∧
    ℚ⟮√(2 : ℝ) + √3⟯ = adjoin ℚ {√(2 : ℝ), √3} ∧
    ℚ⟮√(6 : ℝ)⟯ ≠ adjoin ℚ {√(2 : ℝ), √3} ∧
    ℚ⟮1 + √(2 : ℝ) + √6⟯ = adjoin ℚ {√(2 : ℝ), √3} ∧
    (Set.range fun τ : EgCount.L →ₐ[ℚ] ℂ => τ s6) = {((√6 : ℝ) : ℂ), -((√6 : ℝ) : ℂ)} :=
  ⟨fun _ _ _ _ _ _ _ _ _ hn a => ⟨⟨step1, step2 hn⟩, number hn a⟩, first, third, second,
    third_images⟩

end Arche.Lessons.First.W7Embeddings.Generator
