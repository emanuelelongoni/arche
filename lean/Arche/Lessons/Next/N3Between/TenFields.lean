import Arche.Lessons.First.W7Symmetry.Square
import Arche.Lessons.Next.N3Between.SharedB
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Ten subgroups and ten fields

Certifies `fld.between.eg-ten-fields`: all fields between `ℚ` and `L = ℚ(c, i)` with `c = ⁴√2`.
The group is known from `fld.symmetry.eg-square`.
-/

namespace Arche.Lessons.Next.N3Between.TenFields

open Polynomial IntermediateField Module SharedB
open Arche.Lessons.First.W7Embeddings Arche.Lessons.First.W7Symmetry.Square
open Complex (I)
open FourthRoot (quartic s)
open DihedralGroup (r sr)

noncomputable section

/-! ### The group and its ten subgroups -/

/-- The symmetries of the square as permutations of the corners: `r j` is `j` quarter turns, and
`sr j` is the reflection after `j` quarter turns. -/
def corners : DihedralGroup 4 →* Equiv.Perm (Fin 4) where
  toFun
    | r j => Equiv.addRight (show Fin 4 from j)
    | sr j => (Equiv.addRight (show Fin 4 from j)).trans (Equiv.neg _)
  map_one' := by decide
  map_mul' := by decide

theorem corners_injective : Function.Injective corners := by
  have : ∀ a b, corners a = corners b → a = b := by decide
  exact fun a b => this a b

theorem corners_range (π : Equiv.Perm (Fin 4)) : (∃ e, corners e = π) ↔ IsSymmetry π := by
  revert π; decide

/-- The ten subgroups. With `ρ = r 1` and `κ = sr 0` we have `ρκ = sr 3`, `ρ²κ = sr 2` and
`ρ³κ = sr 1`. -/
def T : Fin 10 → Finset (DihedralGroup 4) :=
  ![{1}, {1, r 2}, {1, sr 0}, {1, sr 2}, {1, sr 3}, {1, sr 1}, {1, r 1, r 2, r 3},
    {1, r 2, sr 0, sr 2}, {1, r 2, sr 3, sr 1}, Finset.univ]

theorem T_sub : ∀ i, IsSub (T i) := by decide

theorem T_inj : ∀ i j, T i = T j → i = j := by decide

theorem T_all : ∀ S ∈ (Finset.univ : Finset (DihedralGroup 4)).powerset, IsSub S →
    ∃ i, S = T i := by
  decide +kernel

variable {c : ℝ} (hpos : 0 < c) (hc : c ^ 4 = 2)

/-- The group of `L` is the group of the symmetries of the square. -/
def Φ : (L c ≃ₐ[ℚ] L c) ≃* DihedralGroup 4 :=
  (MonoidHom.ofInjective (perm_injective hpos hc)).trans
    ((MulEquiv.subgroupCongr (by
      ext π
      rw [MonoidHom.mem_range, MonoidHom.mem_range, corners_range]
      exact ⟨by rintro ⟨σ, rfl⟩; exact forbidden hpos hc σ, allowed hpos hc π⟩)).trans
      (MonoidHom.ofInjective corners_injective).symm)

theorem corners_Φ (σ : L c ≃ₐ[ℚ] L c) : corners (Φ hpos hc σ) = perm hpos hc σ :=
  congrArg Subtype.val ((MonoidHom.ofInjective corners_injective).apply_symm_apply _)

theorem Φ_apply (σ : L c ≃ₐ[ℚ] L c) (k : Fin 4) :
    σ (corner c k) = corner c (corners (Φ hpos hc σ) k) := by
  rw [corners_Φ, perm_apply hpos hc]

/-- The quarter turn. -/
def ρ : L c ≃ₐ[ℚ] L c := (Φ hpos hc).symm (r 1)

/-- The complex conjugation. -/
def κ : L c ≃ₐ[ℚ] L c := (Φ hpos hc).symm (sr 0)

theorem ρ_corner (k : Fin 4) : ρ hpos hc (corner c k) = corner c (k + 1) := by
  rw [Φ_apply hpos hc, ρ, MulEquiv.apply_symm_apply]; rfl

theorem κ_corner (k : Fin 4) : κ hpos hc (corner c k) = corner c (-k) := by
  rw [Φ_apply hpos hc, κ, MulEquiv.apply_symm_apply]
  revert k
  have : ∀ k, corners (sr 0) k = -k := by decide
  exact fun k => by rw [this]

theorem ρ_c : ρ hpos hc (cL c) = iL c * cL c := ρ_corner hpos hc 0

theorem κ_c : κ hpos hc (cL c) = cL c := κ_corner hpos hc 0

include hpos in
theorem iL_mul_cL_ne : iL c * cL c ≠ 0 := mul_ne_zero
  (fun h => by simpa [h] using iL_sq c) (cL_ne hpos)

theorem ρ_i : ρ hpos hc (iL c) = iL c := by
  have h : ρ hpos hc (iL c * cL c) = -cL c := ρ_corner hpos hc 1
  rw [map_mul, ρ_c] at h
  apply mul_right_cancel₀ (iL_mul_cL_ne hpos)
  linear_combination h - cL c * iL_sq c

theorem κ_i : κ hpos hc (iL c) = -iL c := by
  have h : κ hpos hc (iL c * cL c) = -(iL c * cL c) := κ_corner hpos hc 1
  rw [map_mul, κ_c] at h
  apply mul_right_cancel₀ (cL_ne hpos)
  linear_combination h

/-- `κ` is the complex conjugation. -/
theorem κ_conj (x : L c) : (κ hpos hc x : ℂ) = (starRingEnd ℂ) x := by
  obtain ⟨s, ⟨⟨h1, h2⟩, h3, -⟩, -⟩ := reflection hpos hc
  rw [determined ((κ_c hpos hc).trans h1.symm) ((κ_i hpos hc).trans h2.symm)]
  exact h3 x

theorem conj_relation : κ hpos hc * ρ hpos hc * κ hpos hc = (ρ hpos hc)⁻¹ := by
  rw [κ, ρ, ← map_mul, ← map_mul, ← map_inv]
  exact congrArg _ (by decide)

/-! The products in terms of the dihedral group, and their values at `c` and `i`. -/

theorem word (n : ℕ) : (Φ hpos hc).symm (r n) = ρ hpos hc ^ n := by
  rw [ρ, ← map_pow, DihedralGroup.r_one_pow]

theorem word' (n : ℕ) : (Φ hpos hc).symm (sr (-n)) = ρ hpos hc ^ n * κ hpos hc := by
  rw [← word, κ, ← map_mul, DihedralGroup.r_mul_sr, zero_sub]

theorem ρ2_c : (ρ hpos hc ^ 2) (cL c) = -cL c := by
  change ρ hpos hc (ρ hpos hc (cL c)) = _
  rw [ρ_c, map_mul, ρ_i, ρ_c]
  linear_combination cL c * iL_sq c

theorem ρ3_c : (ρ hpos hc ^ 3) (cL c) = -(iL c * cL c) := by
  change ρ hpos hc ((ρ hpos hc ^ 2) (cL c)) = _
  rw [ρ2_c, map_neg, ρ_c]

theorem ρn_i (n : ℕ) : (ρ hpos hc ^ n) (iL c) = iL c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    change (ρ hpos hc ^ n) (ρ hpos hc (iL c)) = _
    rw [ρ_i, ih]

theorem refl_c (n : ℕ) : (ρ hpos hc ^ n * κ hpos hc) (cL c) = (ρ hpos hc ^ n) (cL c) := by
  change (ρ hpos hc ^ n) (κ hpos hc (cL c)) = _
  rw [κ_c]

theorem refl_i (n : ℕ) : (ρ hpos hc ^ n * κ hpos hc) (iL c) = -iL c := by
  change (ρ hpos hc ^ n) (κ hpos hc (iL c)) = _
  rw [κ_i, map_neg, ρn_i]

/-- The ten subgroups of the group of `L`. -/
def S (i : Fin 10) : Subgroup (L c ≃ₐ[ℚ] L c) := pull (Φ hpos hc) (T i) (T_sub i)

theorem S_all (H : Subgroup (L c ≃ₐ[ℚ] L c)) : ∃! i, H = S hpos hc i :=
  all_subgroups (Φ hpos hc) T T_sub T_all T_inj H

/-- The left column of the table. -/
def list (ρ κ : L c ≃ₐ[ℚ] L c) : Fin 10 → Set (L c ≃ₐ[ℚ] L c) :=
  ![{1}, {1, ρ ^ 2}, {1, κ}, {1, ρ ^ 2 * κ}, {1, ρ * κ}, {1, ρ ^ 3 * κ}, {1, ρ, ρ ^ 2, ρ ^ 3},
    {1, ρ ^ 2, κ, ρ ^ 2 * κ}, {1, ρ ^ 2, ρ * κ, ρ ^ 3 * κ}, Set.univ]

theorem S_carrier (i : Fin 10) :
    (S hpos hc i : Set (L c ≃ₐ[ℚ] L c)) = list (ρ hpos hc) (κ hpos hc) i := by
  have e (σ : L c ≃ₐ[ℚ] L c) (g : DihedralGroup 4) : Φ hpos hc σ = g ↔ σ = (Φ hpos hc).symm g :=
    ((Φ hpos hc).toEquiv.eq_symm_apply (x := g) (y := σ)).symm
  have h1 : (Φ hpos hc).symm (r 1) = ρ hpos hc := rfl
  have h2 : (Φ hpos hc).symm (r 2) = ρ hpos hc ^ 2 := word hpos hc 2
  have h3 : (Φ hpos hc).symm (r 3) = ρ hpos hc ^ 3 := word hpos hc 3
  have k0 : (Φ hpos hc).symm (sr 0) = κ hpos hc := rfl
  have k1 : (Φ hpos hc).symm (sr 3) = ρ hpos hc * κ hpos hc := by
    have := word' hpos hc 1
    rwa [pow_one, show (-((1 : ℕ) : ZMod 4)) = 3 by decide] at this
  have k2 : (Φ hpos hc).symm (sr 2) = ρ hpos hc ^ 2 * κ hpos hc := by
    have := word' hpos hc 2
    rwa [show (-((2 : ℕ) : ZMod 4)) = 2 by decide] at this
  have k3 : (Φ hpos hc).symm (sr 1) = ρ hpos hc ^ 3 * κ hpos hc := by
    have := word' hpos hc 3
    rwa [show (-((3 : ℕ) : ZMod 4)) = 1 by decide] at this
  ext σ
  change Φ hpos hc σ ∈ T i ↔ _
  fin_cases i <;> simp [T, list, e, h1, h2, h3, k0, k1, k2, k3]

theorem S_index (i : Fin 10) : (S hpos hc i).index * (T i).card = 8 := by
  rw [← card_pull (Φ hpos hc) (T i) (T_sub i), S, Subgroup.index_mul_card, card_aut hpos hc]

/-! ### The ten fields -/

/-- The right column of the table. -/
def F (c : ℝ) : Fin 10 → IntermediateField ℚ ℂ :=
  ![ℚ⟮(c : ℂ), I⟯, ℚ⟮((√2 : ℝ) : ℂ), I⟯, ℚ⟮(c : ℂ)⟯, ℚ⟮I * c⟯, ℚ⟮(1 + I) * c⟯, ℚ⟮(1 - I) * c⟯, ℚ⟮I⟯,
    ℚ⟮((√2 : ℝ) : ℂ)⟯, ℚ⟮I * (√2 : ℝ)⟯, ⊥]

include hpos hc in
theorem fin_gal : FiniteDimensional ℚ (L c) ∧ IsGalois ℚ (L c) := by
  have := FourthRoot.splitting hpos hc
  exact ⟨IsSplittingField.finiteDimensional _ quartic,
    IsGalois.of_separable_splitting_field (p := quartic) FourthRoot.quartic_irreducible.separable⟩

theorem ne_neg {x : L c} (h : x ≠ 0) : x ≠ -x := fun h' => h (self_eq_neg.mp h')

theorem i_ne : iL c ≠ 0 := fun h => by simpa [h] using iL_sq c

theorem ρn_apply {x : L c} (hx : ρ hpos hc x = iL c * x) (n : ℕ) :
    (ρ hpos hc ^ n) x = iL c ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change (ρ hpos hc ^ n) (ρ hpos hc x) = _
    rw [hx, map_mul, ρn_i, ih]
    ring

/-- If `ρ(x) = ix`, the four images of `x` under the powers of `ρ` are different. -/
theorem four_images {x : L c} (h0 : x ≠ 0) (hx : ρ hpos hc x = iL c * x) (a b : Fin 4)
    (h : (ρ hpos hc ^ (a : ℕ)) x = (ρ hpos hc ^ (b : ℕ)) x) : a = b := by
  rw [ρn_apply hpos hc hx, ρn_apply hpos hc hx] at h
  have h := congrArg Subtype.val (mul_right_cancel₀ h0 h)
  exact Fin.ext (Complex.isPrimitiveRoot_I.pow_inj a.2 b.2 h)

/-- The field of a group of order 2 that fixes such an `x`: the degree 4 is the index. -/
theorem field_two (i : Fin 10) (h2 : (T i).card = 2) {x : L c} (h0 : x ≠ 0)
    (hx : ρ hpos hc x = iL c * x) (fix : ∀ σ ∈ S hpos hc i, σ x = x) :
    fixedField (S hpos hc i) = ℚ⟮x⟯ := by
  obtain ⟨_, _⟩ := fin_gal hpos hc
  have hi : (S hpos hc i).index = 4 := by
    have := S_index hpos hc i
    rw [h2] at this
    omega
  refine (entry (S hpos hc i) {x} ?_ hi (fun j => ρ hpos hc ^ (j : ℕ)) ?_).1
  · rintro σ hσ _ rfl
    exact fix σ hσ
  · exact fun a b h => four_images hpos hc h0 hx a b (h _ rfl)

/-- The field of a group of order 4 that fixes `x`, if some `τ` moves `x`: the degree 2 is the
index. -/
theorem field_four (i : Fin 10) (h4 : (T i).card = 4) {x : L c} (τ : L c ≃ₐ[ℚ] L c)
    (hx : τ x ≠ x) (fix : ∀ σ ∈ S hpos hc i, σ x = x) :
    fixedField (S hpos hc i) = ℚ⟮x⟯ := by
  obtain ⟨_, _⟩ := fin_gal hpos hc
  have hi : (S hpos hc i).index = 2 := by
    have := S_index hpos hc i
    rw [h4] at this
    omega
  refine (entry (S hpos hc i) {x} ?_ hi ![1, τ] ?_).1
  · rintro σ hσ _ rfl
    exact fix σ hσ
  · intro a b h
    have h := h _ rfl
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h.symm hx
    · exact absurd h hx
    · rfl

theorem mem_S {i : Fin 10} {σ : L c ≃ₐ[ℚ] L c} :
    σ ∈ S hpos hc i ↔ σ ∈ list (ρ hpos hc) (κ hpos hc) i := by
  rw [← S_carrier]; rfl

/-- The field `ℚ(√2, i)` of `{1, ρ²}`, with `√2 = c²`. -/
theorem field_1 : fixedField (S hpos hc 1) = adjoin ℚ {cL c ^ 2, iL c} := by
  obtain ⟨_, _⟩ := fin_gal hpos hc
  have hi : (S hpos hc 1).index = 4 := by
    have := S_index hpos hc 1
    rw [show (T 1).card = 2 by decide] at this
    omega
  refine (entry (S hpos hc 1) {cL c ^ 2, iL c} ?_ hi
    ![1, ρ hpos hc, κ hpos hc, ρ hpos hc * κ hpos hc] ?_).1
  · rintro σ hσ x hx
    rcases (mem_S hpos hc).mp hσ with rfl | rfl
    · rfl
    · rcases hx with rfl | rfl
      · rw [map_pow, ρ2_c, neg_sq]
      · exact ρn_i hpos hc 2
  · intro a b h
    have h1 := h _ (Or.inl rfl)
    have h2 := h _ (Or.inr rfl)
    have n1 := ne_neg (pow_ne_zero 2 (cL_ne hpos))
    have n2 := ne_neg (i_ne (c := c))
    have e1 : ρ hpos hc (cL c ^ 2) = -cL c ^ 2 := by
      rw [map_pow, ρ_c]; linear_combination cL c ^ 2 * iL_sq c
    have e2 : κ hpos hc (cL c ^ 2) = cL c ^ 2 := by rw [map_pow, κ_c]
    have e3 : (ρ hpos hc * κ hpos hc) (cL c ^ 2) = -cL c ^ 2 := by
      change ρ hpos hc (κ hpos hc (cL c ^ 2)) = _
      rw [e2, e1]
    have e4 : (ρ hpos hc * κ hpos hc) (iL c) = -iL c := by
      simpa using refl_i hpos hc 1
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (exfalso
         simp [e1, e2, e3, e4, ρ_i, κ_i, n1, n2, n1.symm, n2.symm] at h1 h2)

theorem fields (i : Fin 10) : lift (fixedField (S hpos hc i)) = F c i := by
  obtain ⟨_, _⟩ := fin_gal hpos hc
  have hI := iL_sq c
  have hs : ((√2 : ℝ) : ℂ) = (c : ℂ) ^ 2 := FourthRoot.s_eq hpos hc
  have c0 := cL_ne (c := c) hpos
  have ρc := ρ_c hpos hc
  have ρi := ρ_i hpos hc
  have i0 : (1 + iL c) ≠ 0 := fun h => by
    have : iL c = -1 := by linear_combination h
    rw [this] at hI; norm_num at hI
  have i1 : (1 - iL c) ≠ 0 := fun h => by
    have : iL c = 1 := by linear_combination -h
    rw [this] at hI; norm_num at hI
  -- the values of `ρκ` and `ρ³κ`
  have a1 : (ρ hpos hc * κ hpos hc) (cL c) = iL c * cL c := by
    simpa [ρ_c] using refl_c hpos hc 1
  have a2 : (ρ hpos hc * κ hpos hc) (iL c) = -iL c := by simpa using refl_i hpos hc 1
  have b1 : (ρ hpos hc ^ 3 * κ hpos hc) (cL c) = -(iL c * cL c) :=
    (refl_c hpos hc 3).trans (ρ3_c hpos hc)
  have b2 := refl_i hpos hc 3
  have d1 : (ρ hpos hc ^ 2 * κ hpos hc) (cL c) = -cL c := (refl_c hpos hc 2).trans (ρ2_c hpos hc)
  have d2 := refl_i hpos hc 2
  have e1 := ρ2_c hpos hc
  have e2 := ρn_i hpos hc 2
  fin_cases i
  · change lift (fixedField (S hpos hc 0)) = L c
    have : S hpos hc 0 = ⊥ := by
      ext σ; rw [mem_S, Subgroup.mem_bot]; rfl
    rw [this, fixedField_bot, lift_top]
  · change lift (fixedField (S hpos hc 1)) = ℚ⟮((√2 : ℝ) : ℂ), I⟯
    rw [field_1, lift_adjoin, Set.image_pair, hs]
    rfl
  · change lift (fixedField (S hpos hc 2)) = ℚ⟮(c : ℂ)⟯
    rw [field_two hpos hc 2 (by decide) c0 ρc, lift_adjoin_simple]
    · rfl
    · intro σ hσ
      rcases (mem_S hpos hc).mp hσ with rfl | rfl
      exacts [rfl, κ_c hpos hc]
  · change lift (fixedField (S hpos hc 3)) = ℚ⟮I * (c : ℂ)⟯
    rw [field_two hpos hc 3 (by decide) (x := iL c * cL c) (mul_ne_zero i_ne c0)
      (by rw [map_mul, ρc, ρi]), lift_adjoin_simple]
    · rfl
    · intro σ hσ
      rcases (mem_S hpos hc).mp hσ with rfl | rfl
      · rfl
      · rw [map_mul, d1, d2, neg_mul_neg]
  · change lift (fixedField (S hpos hc 4)) = ℚ⟮(1 + I) * (c : ℂ)⟯
    rw [field_two hpos hc 4 (by decide) (x := (1 + iL c) * cL c) (mul_ne_zero i0 c0)
      (by rw [map_mul, map_add, map_one, ρc, ρi]; ring), lift_adjoin_simple]
    · rfl
    · intro σ hσ
      rcases (mem_S hpos hc).mp hσ with rfl | rfl
      · rfl
      · rw [map_mul, map_add, map_one, a1, a2]
        linear_combination -cL c * hI
  · change lift (fixedField (S hpos hc 5)) = ℚ⟮(1 - I) * (c : ℂ)⟯
    rw [field_two hpos hc 5 (by decide) (x := (1 - iL c) * cL c) (mul_ne_zero i1 c0)
      (by rw [map_mul, map_sub, map_one, ρc, ρi]; ring), lift_adjoin_simple]
    · rfl
    · intro σ hσ
      rcases (mem_S hpos hc).mp hσ with rfl | rfl
      · rfl
      · rw [map_mul, map_sub, map_one, b1, b2]
        linear_combination -cL c * hI
  · change lift (fixedField (S hpos hc 6)) = ℚ⟮I⟯
    rw [field_four hpos hc 6 (by decide) (x := iL c) (κ hpos hc)
      (by rw [κ_i]; exact (ne_neg i_ne).symm), lift_adjoin_simple]
    · rfl
    · intro σ hσ
      rcases (mem_S hpos hc).mp hσ with rfl | rfl | rfl | rfl
      exacts [rfl, ρi, e2, ρn_i hpos hc 3]
  · change lift (fixedField (S hpos hc 7)) = ℚ⟮((√2 : ℝ) : ℂ)⟯
    rw [field_four hpos hc 7 (by decide) (x := cL c ^ 2) (ρ hpos hc) (by
        rw [map_pow, ρc, mul_pow, hI, neg_one_mul]
        exact (ne_neg (pow_ne_zero 2 c0)).symm), lift_adjoin_simple, hs]
    · rfl
    · intro σ hσ
      rcases (mem_S hpos hc).mp hσ with rfl | rfl | rfl | rfl
      · rfl
      · rw [map_pow, e1, neg_sq]
      · rw [map_pow, κ_c]
      · rw [map_pow, d1, neg_sq]
  · change lift (fixedField (S hpos hc 8)) = ℚ⟮I * ((√2 : ℝ) : ℂ)⟯
    rw [field_four hpos hc 8 (by decide) (x := iL c * cL c ^ 2) (ρ hpos hc) (by
        rw [map_mul, map_pow, ρc, ρi, mul_pow, hI, neg_one_mul, mul_neg]
        exact (ne_neg (mul_ne_zero i_ne (pow_ne_zero 2 c0))).symm), lift_adjoin_simple, hs]
    · rfl
    · intro σ hσ
      rcases (mem_S hpos hc).mp hσ with rfl | rfl | rfl | rfl
      · rfl
      · rw [map_mul, map_pow, e1, e2, neg_sq]
      · rw [map_mul, map_pow, a1, a2]
        linear_combination -iL c * cL c ^ 2 * hI
      · rw [map_mul, map_pow, b1, b2]
        linear_combination -iL c * cL c ^ 2 * hI
  · change lift (fixedField (S hpos hc 9)) = ⊥
    have top : S hpos hc 9 = ⊤ := by
      ext σ; rw [mem_S]; exact ⟨fun _ => trivial, fun _ => trivial⟩
    have h := Arche.Lessons.Galois.Correspondence.correspondence.2.1
      (⊥ : IntermediateField ℚ (L c))
    rw [fixingSubgroup_bot] at h
    rw [top, h, lift_bot]

include hc in
theorem fourth_powers : ((1 + I) * (c : ℂ)) ^ 4 = -8 ∧ ((1 - I) * (c : ℂ)) ^ 4 = -8 := by
  have h : (c : ℂ) ^ 4 = 2 := FourthRoot.c_root hc
  have hI : I ^ 2 = -1 := Complex.I_sq
  have h1 : (1 + I) ^ 4 = -4 := by linear_combination (I ^ 2 + 4 * I + 5) * hI
  have h2 : (1 - I) ^ 4 = -4 := by linear_combination (I ^ 2 - 4 * I + 5) * hI
  exact ⟨by rw [mul_pow, h1, h]; norm_num, by rw [mul_pow, h2, h]; norm_num⟩

/-- `fld.between.eg-ten-fields`, for the positive real `c` with `c⁴ = 2` and `L = ℚ(c, i) ⊆ ℂ`.
There are the quarter turn `ρ` and the complex conjugation `κ`; the table `list ρ κ` contains each
subgroup exactly once; the field of the `j`-th subgroup is the `j`-th entry of `F c`; and each field
between `ℚ` and `L` is exactly one entry of `F c`. -/
theorem ten_fields (c : ℝ) (hpos : 0 < c) (hc : c ^ 4 = 2) :
    ∃ ρ κ : L c ≃ₐ[ℚ] L c,
      -- the group
      ((ρ (cL c) = iL c * cL c ∧ ρ (iL c) = iL c) ∧ (∀ x, (κ x : ℂ) = (starRingEnd ℂ) x) ∧
        κ * ρ * κ = ρ⁻¹ ∧ Nat.card (L c ≃ₐ[ℚ] L c) = 8) ∧
      -- the reflections `ρκ` and `ρ³κ` exchange neighbouring corners
      ((ρ * κ) (cL c) = iL c * cL c ∧ (ρ * κ) (iL c * cL c) = cL c ∧ (ρ * κ) (iL c) = -iL c ∧
        (ρ ^ 3 * κ) (cL c) = -(iL c * cL c) ∧ (ρ ^ 3 * κ) (-(iL c * cL c)) = cL c) ∧
      -- the four images of `(1 + i)c` and of `(1 - i)c`, and the fourth powers
      (Function.Injective (fun j : Fin 4 => (ρ ^ (j : ℕ)) ((1 + iL c) * cL c)) ∧
        Function.Injective (fun j : Fin 4 => (ρ ^ (j : ℕ)) ((1 - iL c) * cL c)) ∧
        ((1 + I) * (c : ℂ)) ^ 4 = -8 ∧ ((1 - I) * (c : ℂ)) ^ 4 = -8) ∧
      -- the table
      (∃ S : Fin 10 → Subgroup (L c ≃ₐ[ℚ] L c),
        (∀ j, (S j : Set (L c ≃ₐ[ℚ] L c)) =
          (![{1}, {1, ρ ^ 2}, {1, κ}, {1, ρ ^ 2 * κ}, {1, ρ * κ}, {1, ρ ^ 3 * κ},
            {1, ρ, ρ ^ 2, ρ ^ 3}, {1, ρ ^ 2, κ, ρ ^ 2 * κ}, {1, ρ ^ 2, ρ * κ, ρ ^ 3 * κ},
            Set.univ] : Fin 10 → Set (L c ≃ₐ[ℚ] L c)) j) ∧
        (∀ j, Nat.card (S j) = (![1, 2, 2, 2, 2, 2, 4, 4, 4, 8] : Fin 10 → ℕ) j) ∧
        (∀ H, ∃! j, H = S j) ∧
        ∀ j, lift (fixedField (S j)) = F c j ∧ finrank ℚ (F c j) = (S j).index) ∧
      -- there is no other field
      (F c = ![ℚ⟮(c : ℂ), I⟯, ℚ⟮((√2 : ℝ) : ℂ), I⟯, ℚ⟮(c : ℂ)⟯, ℚ⟮I * c⟯, ℚ⟮(1 + I) * c⟯,
          ℚ⟮(1 - I) * c⟯, ℚ⟮I⟯, ℚ⟮((√2 : ℝ) : ℂ)⟯, ℚ⟮I * (√2 : ℝ)⟯, ⊥] ∧
        (∀ j, F c j ≤ L c) ∧ ∀ M : IntermediateField ℚ ℂ, M ≤ L c → ∃! j, M = F c j) := by
  obtain ⟨_, _⟩ := fin_gal hpos hc
  have hI := iL_sq c
  have a1 : (ρ hpos hc * κ hpos hc) (cL c) = iL c * cL c := by
    simpa [ρ_c] using refl_c hpos hc 1
  have a2 : (ρ hpos hc * κ hpos hc) (iL c) = -iL c := by simpa using refl_i hpos hc 1
  have b1 : (ρ hpos hc ^ 3 * κ hpos hc) (cL c) = -(iL c * cL c) :=
    (refl_c hpos hc 3).trans (ρ3_c hpos hc)
  have b2 := refl_i hpos hc 3
  have i0 : (1 + iL c) ≠ 0 := fun h => by
    have : iL c = -1 := by linear_combination h
    rw [this] at hI; norm_num at hI
  have i1 : (1 - iL c) ≠ 0 := fun h => by
    have : iL c = 1 := by linear_combination -h
    rw [this] at hI; norm_num at hI
  refine ⟨ρ hpos hc, κ hpos hc,
    ⟨⟨ρ_c hpos hc, ρ_i hpos hc⟩, κ_conj hpos hc, conj_relation hpos hc, card_aut hpos hc⟩,
    ⟨a1, ?_, a2, b1, ?_⟩, ⟨fun a b h => ?_, fun a b h => ?_, fourth_powers hc⟩,
    ⟨S hpos hc, S_carrier hpos hc, fun j => ?_, S_all hpos hc, fun j => ⟨fields hpos hc j, ?_⟩⟩,
    rfl, all_fields (S hpos hc) (S_all hpos hc) (F c) (fields hpos hc)⟩
  · rw [map_mul, a1, a2]; linear_combination -cL c * hI
  · rw [map_neg, map_mul, b1, b2]; linear_combination -cL c * hI
  · exact four_images hpos hc (mul_ne_zero i0 (cL_ne hpos))
      (by rw [map_mul, map_add, map_one, ρ_c, ρ_i]; ring) a b h
  · exact four_images hpos hc (mul_ne_zero i1 (cL_ne hpos))
      (by rw [map_mul, map_sub, map_one, ρ_c, ρ_i]; ring) a b h
  · rw [S, card_pull]
    revert j
    decide
  · rw [← fields hpos hc j]
    exact (liftAlgEquiv _).toLinearEquiv.finrank_eq.symm.trans
      (Arche.Lessons.Galois.Correspondence.correspondence.2.2.2.2 _).2.2

end

end Arche.Lessons.Next.N3Between.TenFields
