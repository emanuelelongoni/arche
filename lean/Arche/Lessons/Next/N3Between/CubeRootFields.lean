import Arche.Lessons.First.W7Embeddings.NormalLattice
import Arche.Lessons.First.W7Symmetry.Roots
import Arche.Lessons.Next.N3Between.MeetJoin
import Arche.Lessons.Next.N3Between.SharedB

/-!
# All fields under a cube root and a cube root of one

Certifies `x.fld.between.cube-root.solution`. Here `α` is the real cube root of 2 and
`ω = e^{2πi/3}`; both are complex numbers. The roots `ω^k α` are numbered by `k : Fin 3`.
-/

namespace Arche.Lessons.Next.N3Between.CubeRootFields

open Polynomial IntermediateField Module SharedB
open Arche.Lessons.First.W7Embeddings Arche.Lessons.First.W7Embeddings.NormalLattice
open Arche.Lessons.First.W7Symmetry
open Equiv (swap Perm)

noncomputable section

/-- The real cube root of 2 as a complex number. -/
abbrev α : ℂ := NormalLattice.c

/-- The field `L = ℚ(α, ω)`. -/
abbrev L : IntermediateField ℚ ℂ := ℚ⟮α, ω⟯

theorem α_mem : α ∈ L := subset_adjoin ℚ _ (by simp)
theorem ω_mem : ω ∈ L := subset_adjoin ℚ _ (by simp)

theorem α_ne : α ≠ 0 := fun h => by
  have := c_cube
  rw [show NormalLattice.c = 0 from h] at this
  norm_num at this

def αL : L := ⟨α, α_mem⟩
def ωL : L := ⟨ω, ω_mem⟩

theorem ωL_eq : ωL ^ 2 + ωL + 1 = 0 := Subtype.ext ω_eq
theorem ωL_cube : ωL ^ 3 = 1 := Subtype.ext ω_cube
theorem αL_ne : αL ≠ 0 := fun h => α_ne (congrArg Subtype.val h)

theorem ωL_ne_one : ωL ≠ 1 := fun h => by
  have := ωL_eq
  rw [h] at this
  norm_num at this

/-- The three roots `α`, `ωα`, `ω²α`. -/
def r (k : Fin 3) : L := ωL ^ (k : ℕ) * αL

theorem pow_inj {j k : Fin 3} (h : ωL ^ (j : ℕ) = ωL ^ (k : ℕ)) : j = k := by
  have hp : IsPrimitiveRoot ω 3 := ω_primitive
  exact Fin.ext (hp.pow_inj j.2 k.2 (congrArg Subtype.val h))

theorem r_inj : Function.Injective r := fun _ _ h => pow_inj (mul_right_cancel₀ αL_ne h)

theorem range_r : Set.range (fun k => (r k : ℂ)) = cubic.rootSet ℂ := by
  ext x
  rw [mem_roots]
  constructor
  · rintro ⟨k, rfl⟩
    change (ω ^ (k : ℕ) * α) ^ 3 = 2
    rw [mul_pow, ← pow_mul, mul_comm, mul_comm (k : ℕ) 3, pow_mul, ω_cube, one_pow, c_cube]
    norm_num
  · intro hx
    have h : (x - α) * ((x - ω * α) * (x - ω ^ 2 * α)) = 0 := by
      linear_combination hx - ω ^ 3 * c_cube - 2 * ω_cube +
        (-(α * x ^ 2) + ω * α ^ 2 * x) * ω_eq
    rcases mul_eq_zero.mp h with h | h
    · exact ⟨0, by simp [r, αL, sub_eq_zero.mp h]⟩
    rcases mul_eq_zero.mp h with h | h
    · exact ⟨1, by simp [r, αL, ωL, sub_eq_zero.mp h]⟩
    · exact ⟨2, by simp [r, αL, ωL, sub_eq_zero.mp h]⟩

/-- `L` is the splitting field of `X³ - 2`. -/
theorem splitting : IsSplittingField ℚ L cubic := by
  refine isSplittingField_iff.mpr ⟨splits_of_splits (IsAlgClosed.splits _) ?_, le_antisymm ?_ ?_⟩
  · rw [← range_r]
    rintro _ ⟨k, rfl⟩
    exact (r k).2
  · have m (k : Fin 3) : (r k : ℂ) ∈ adjoin ℚ (cubic.rootSet ℂ) :=
      subset_adjoin ℚ _ (range_r ▸ ⟨k, rfl⟩)
    have h0 : α ∈ adjoin ℚ (cubic.rootSet ℂ) := by simpa [r, αL] using m 0
    have h1 : ω * α ∈ adjoin ℚ (cubic.rootSet ℂ) := by simpa [r, αL, ωL] using m 1
    refine adjoin_le_iff.mpr ?_
    rintro x (rfl | rfl)
    · exact h0
    · have := div_mem h1 h0
      rwa [mul_div_cancel_right₀ _ α_ne] at this
  · rw [← range_r]
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact (r k).2

instance : FiniteDimensional ℚ L :=
  have := splitting
  IsSplittingField.finiteDimensional _ cubic

instance : IsGalois ℚ L :=
  have := splitting
  IsGalois.of_separable_splitting_field (p := cubic) cubic_irreducible.separable

theorem α_degree : finrank ℚ ℚ⟮α⟯ = 3 :=
  (Arche.Lessons.First.W7Extensions.FalseFinite.finrank_root (F := ℂ) (n := 3) Nat.prime_two
    (by norm_num) (by exact_mod_cast c_cube)).2

/-- As 3 does not divide 2, `α` is not in `ℚ(ω)`. -/
theorem α_notMem : α ∉ ℚ⟮ω⟯ := fun h => by
  have hd := finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr h)
  rw [ω_degree, α_degree] at hd
  omega

/-- The degree is a multiple of 2 and of 3. -/
theorem six_le : 6 ≤ finrank ℚ L := by
  have h2 := finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr ω_mem)
  have h3 := finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr α_mem)
  rw [ω_degree] at h2
  rw [α_degree] at h3
  exact Nat.le_of_dvd finrank_pos (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 h3)

theorem range_r' : Set.range r = cubic.rootSet L := by
  ext x
  have hx : x ∈ cubic.rootSet L ↔ (x : ℂ) ∈ cubic.rootSet ℂ := by
    have h : aeval x cubic = x ^ 3 - 2 := by simp [cubic]
    rw [mem_roots, mem_rootSet, and_iff_right cubic_irreducible.ne_zero, h, sub_eq_zero]
    exact Subtype.ext_iff
  rw [hx, ← range_r]
  exact ⟨fun ⟨k, h⟩ => ⟨k, congrArg Subtype.val h⟩, fun ⟨k, h⟩ => ⟨k, Subtype.ext h⟩⟩

def numbering : Fin 3 ≃ cubic.rootSet L :=
  (Equiv.ofInjective _ r_inj).trans (Equiv.subtypeEquivRight fun x => Set.ext_iff.mp range_r' x)

/-- The permutation of the roots that belongs to an automorphism. -/
def perm : (L ≃ₐ[ℚ] L) →* Perm (Fin 3) :=
  (numbering.symm.permCongrHom.toMonoidHom).comp (Roots.action cubic)

theorem perm_apply (σ : L ≃ₐ[ℚ] L) (k : Fin 3) : σ (r k) = r (perm σ k) := by
  have : numbering (perm σ k) = Roots.action cubic σ (numbering k) :=
    numbering.apply_symm_apply _
  exact (congrArg Subtype.val this).symm

theorem perm_bijective : Function.Bijective perm := by
  have inj : Function.Injective perm :=
    (numbering.symm.permCongrHom.injective).comp (Roots.faithful splitting)
  refine inj.bijective_of_nat_card_le ?_
  rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  exact six_le

/-- The group of `L` consists of all six permutations of the roots. -/
def Φ : (L ≃ₐ[ℚ] L) ≃* Perm (Fin 3) := MulEquiv.ofBijective perm perm_bijective

theorem Φ_apply (σ : L ≃ₐ[ℚ] L) (k : Fin 3) : σ (r k) = r (Φ σ k) := perm_apply σ k

theorem r_zero : r 0 = αL := by simp [r]
theorem r_one : r 1 = ωL * αL := by simp [r]
theorem r_two : r 2 = ωL ^ 2 * αL := by simp [r]

/-- `σ(ω)` is the quotient of the images of `ωα` and `α`. -/
theorem image_ω (σ : L ≃ₐ[ℚ] L) : σ ωL * r (Φ σ 0) = r (Φ σ 1) := by
  rw [← Φ_apply, ← Φ_apply, ← map_mul, r_zero, r_one]

/-! ### Step 1: the six subgroups and the six fields -/

/-- The six subgroups: the trivial one, three with two elements, one with three, and all. -/
def T : Fin 6 → Finset (Perm (Fin 3)) :=
  ![{1}, {1, swap 1 2}, {1, swap 0 2}, {1, swap 0 1}, {1, finRotate 3, finRotate 3 ^ 2},
    Finset.univ]

theorem T_sub : ∀ i, IsSub (T i) := by decide

theorem T_inj : ∀ i j, T i = T j → i = j := by decide

set_option maxRecDepth 4000 in
theorem T_all : ∀ S ∈ (Finset.univ : Finset (Perm (Fin 3))).powerset, IsSub S → ∃ i, S = T i := by
  decide +kernel

/-- The subgroups of the group of `L`. -/
def H (i : Fin 6) : Subgroup (L ≃ₐ[ℚ] L) := pull Φ (T i) (T_sub i)

theorem H_all (S : Subgroup (L ≃ₐ[ℚ] L)) : ∃! i, S = H i := all_subgroups Φ T T_sub T_all T_inj S

theorem H_index (i : Fin 6) : (H i).index * (T i).card = 6 := by
  rw [← card_pull Φ (T i) (T_sub i), H, Subgroup.index_mul_card, Nat.card_congr Φ.toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

/-- The six fields. -/
def F : Fin 6 → IntermediateField ℚ ℂ := ![L, ℚ⟮α⟯, ℚ⟮ω * α⟯, ℚ⟮ω ^ 2 * α⟯, ℚ⟮ω⟯, ⊥]

/-- The field of the group with two elements that exchanges two of the roots has degree 3 and
contains the third root, so it is generated by it. -/
theorem field_two (k : Fin 3) (i : Fin 6) (h2 : (T i).card = 2) (hk : ∀ p ∈ T i, p k = k) :
    fixedField (H i) = ℚ⟮r k⟯ := by
  have hi : (H i).index = 3 := by
    have := H_index i
    rw [h2] at this
    omega
  refine (entry (H i) {r k} ?_ hi (fun j => Φ.symm (finRotate 3 ^ (j : ℕ))) ?_).1
  · rintro σ hσ _ rfl
    rw [Φ_apply, hk _ hσ]
  · intro a b h
    have h := h _ rfl
    rw [Φ_apply, Φ_apply, Φ.apply_symm_apply, Φ.apply_symm_apply] at h
    have h := r_inj h
    have dec : ∀ k a b : Fin 3, (finRotate 3 ^ (a : ℕ)) k = (finRotate 3 ^ (b : ℕ)) k → a = b := by
      decide
    exact dec k a b h

/-- The subgroup with three elements has a field of degree 2, and it fixes `ω`. -/
theorem field_three : fixedField (H 4) = ℚ⟮ωL⟯ := by
  have hi : (H 4).index = 2 := by
    have := H_index 4
    rw [show (T 4).card = 3 by decide] at this
    omega
  refine (entry (H 4) {ωL} ?_ hi ![1, Φ.symm (swap 1 2)] ?_).1
  · rintro σ hσ _ rfl
    have hr : ∀ p ∈ T 4, p 1 = p 0 + 1 := by decide
    have next (k : Fin 3) : r (k + 1) = ωL * r k := by
      have := ωL_cube
      fin_cases k
      · simp [r]
      · simp [r]; ring
      · simp [r]; linear_combination -αL * this
    have h := image_ω σ
    rw [hr _ hσ, next] at h
    exact mul_right_cancel₀ (fun h0 => αL_ne (by
      simpa [r, show ωL ≠ 0 from fun h => by simpa [h] using ωL_cube] using h0)) h
  · have key : (Φ.symm (swap 1 2)) ωL ≠ ωL := fun h => by
      have h' := image_ω (Φ.symm (swap 1 2))
      rw [Φ.apply_symm_apply, h, show swap (1 : Fin 3) 2 0 = 0 by decide,
        show swap (1 : Fin 3) 2 1 = 2 by decide, r_zero, r_two] at h'
      have h' := mul_right_cancel₀ αL_ne h'
      have := pow_inj (j := 1) (k := 2) (by simpa using h')
      exact absurd this (by decide)
    intro a b h
    have h := h _ rfl
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h.symm key
    · exact absurd h key
    · rfl

theorem fields (i : Fin 6) : lift (fixedField (H i)) = F i := by
  have bot : H 0 = ⊥ := by
    ext σ
    rw [H, mem_pull, Subgroup.mem_bot]
    simp [T]
  have top : H 5 = ⊤ := by
    ext σ
    rw [H, mem_pull]
    simp [T]
  fin_cases i
  · change lift (fixedField (H 0)) = L
    rw [bot, fixedField_bot, lift_top]
  · change lift (fixedField (H 1)) = ℚ⟮α⟯
    rw [field_two 0 1 (by decide) (by decide), lift_adjoin_simple]
    simp [r, αL]
  · change lift (fixedField (H 2)) = ℚ⟮ω * α⟯
    rw [field_two 1 2 (by decide) (by decide), lift_adjoin_simple]
    simp [r, αL, ωL]
  · change lift (fixedField (H 3)) = ℚ⟮ω ^ 2 * α⟯
    rw [field_two 2 3 (by decide) (by decide), lift_adjoin_simple]
    simp [r, αL, ωL]
  · change lift (fixedField (H 4)) = ℚ⟮ω⟯
    rw [field_three, lift_adjoin_simple]
    rfl
  · change lift (fixedField (H 5)) = ⊥
    have h := Arche.Lessons.Galois.Correspondence.correspondence.2.1 (⊥ : IntermediateField ℚ L)
    rw [fixingSubgroup_bot] at h
    rw [top, h, lift_bot]

/-! ### Step 2: the two fields `ℚ(α)` and `ℚ(ωα)` -/

/-- The two groups have only the identity in common, and they generate the whole group. -/
theorem groups : H 1 ⊓ H 2 = H 0 ∧ H 1 ⊔ H 2 = H 5 := by
  constructor
  · ext σ
    have : ∀ p, p ∈ T 1 ∧ p ∈ T 2 ↔ p ∈ T 0 := by decide
    exact this (Φ σ)
  · obtain ⟨j, hj, -⟩ := H_all (H 1 ⊔ H 2)
    have h (i : Fin 6) (hi : H i ≤ H j) : ∀ p ∈ T i, p ∈ T j := fun p hp => by
      have := hi (show Φ.symm p ∈ H i by rw [H, mem_pull, Φ.apply_symm_apply]; exact hp)
      rwa [H, mem_pull, Φ.apply_symm_apply] at this
    have fin : ∀ j, (∀ p ∈ T 1, p ∈ T j) → (∀ p ∈ T 2, p ∈ T j) → j = 5 := by decide
    rw [hj, fin j (h 1 (hj ▸ le_sup_left)) (h 2 (hj ▸ le_sup_right))]

theorem step2 : ℚ⟮α⟯ ⊓ ℚ⟮ω * α⟯ = ⊥ ∧ ℚ⟮α⟯ ⊔ ℚ⟮ω * α⟯ = L := by
  have corr (i : Fin 6) : MeetJoin.Corresponds (H i) (fixedField (H i)) :=
    ⟨rfl, Arche.Lessons.Galois.Correspondence.correspondence.1 (H i)⟩
  obtain ⟨⟨a, -⟩, b, -⟩ := MeetJoin.meet_join _ _ _ _ (corr 1) (corr 2)
  rw [groups.1] at a
  rw [groups.2] at b
  have h1 := fields 1
  have h2 := fields 2
  have h0 := fields 0
  have h5 := fields 5
  change _ = ℚ⟮α⟯ at h1
  change _ = ℚ⟮ω * α⟯ at h2
  change _ = L at h0
  change _ = ⊥ at h5
  rw [← h1, ← h2]
  constructor
  · rw [← h5, b]
    exact (map_inf _ _ L.val).symm
  · refine Eq.trans ?_ h0
    rw [a]
    exact (map_sup _ _ L.val).symm

/-! ### Step 3: the number `α + ω` -/

/-- An automorphism that fixes `α + ω` is the identity. -/
theorem fixes_sum (σ : L ≃ₐ[ℚ] L) (h : σ (αL + ωL) = αL + ωL) : σ = 1 := by
  -- `σ(α) = ω^j α`, and `σ(ω)` is `ω` or `ω⁻¹ = ω²`
  set j := Φ σ 0
  have hα : σ αL = ωL ^ (j : ℕ) * αL := by rw [← r_zero, Φ_apply, r, r_zero]
  have hω : σ ωL = ωL ∨ σ ωL = ωL ^ 2 := by
    have h1 : σ ωL ^ 2 + σ ωL + 1 = 0 := by
      have := congrArg σ ωL_eq
      simpa using this
    have h2 : (σ ωL - ωL) * (σ ωL - ωL ^ 2) = 0 := by
      linear_combination h1 - σ ωL * ωL_eq + ωL_cube
    exact (mul_eq_zero.mp h2).imp sub_eq_zero.mp sub_eq_zero.mp
  have key : (ωL ^ (j : ℕ) - 1) * αL = ωL - σ ωL := by
    rw [map_add, hα] at h
    linear_combination h
  -- the right side lies in `ℚ(ω)`, and `α` does not
  have hj : ωL ^ (j : ℕ) = 1 := by
    by_contra hne
    apply α_notMem
    have m : ω ∈ ℚ⟮ω⟯ := mem_adjoin_simple_self ℚ ω
    have hr : ((ωL - σ ωL : L) : ℂ) ∈ ℚ⟮ω⟯ := by
      rcases hω with h | h <;> rw [h]
      · exact sub_mem m m
      · exact sub_mem m (pow_mem m 2)
    have hl : ((ωL ^ (j : ℕ) - 1 : L) : ℂ) ∈ ℚ⟮ω⟯ := sub_mem (pow_mem m _) (one_mem _)
    have e : α = ((ωL - σ ωL : L) : ℂ) / ((ωL ^ (j : ℕ) - 1 : L) : ℂ) := by
      rw [eq_div_iff fun h0 => sub_ne_zero.mpr hne (Subtype.ext h0), ← key, mul_comm]
      rfl
    rw [e]
    exact div_mem hr hl
  have h1 : σ ωL = ωL := by
    rw [hj, sub_self, zero_mul] at key
    exact (sub_eq_zero.mp key.symm).symm
  have h2 : σ αL = αL := by rw [hα, hj, one_mul]
  apply Φ.injective
  ext k
  have : r (Φ σ k) = r k := by rw [← Φ_apply, r, map_mul, map_pow, h1, h2]
  rw [r_inj this, map_one]
  rfl

theorem step3 : ℚ⟮α + ω⟯ = L := by
  have h : (ℚ⟮αL + ωL⟯).fixingSubgroup = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    exact fixes_sum σ ((IntermediateField.mem_fixingSubgroup_iff _ σ).mp hσ _
      (mem_adjoin_simple_self ℚ _))
  have h' := Arche.Lessons.Galois.Correspondence.correspondence.2.1 ℚ⟮αL + ωL⟯
  rw [h, fixedField_bot] at h'
  have := congrArg lift h'
  rw [lift_top, lift_adjoin_simple] at this
  exact this.symm

/-- `x.fld.between.cube-root.solution`, for the real cube root `α` of 2, `ω = e^{2πi/3}` and
`L = ℚ(α, ω)`. The group of `L` consists of all six permutations of `α, ωα, ω²α`.
(a) The fields between `ℚ` and `L` are exactly the six different fields of the list.
(b) `ℚ(α) ∩ ℚ(ωα) = ℚ`, and the two fields generate `L`. (c) `α + ω` generates `L`. -/
theorem cube_root :
    ((∃ x : ℝ, (x : ℂ) = α) ∧ α ^ 3 = 2 ∧ ω = Complex.exp (2 * Real.pi * Complex.I / 3)) ∧
    (∃ Ψ : (L ≃ₐ[ℚ] L) ≃* Perm (Fin 3), ∀ σ k,
      (σ (r k) = r (Ψ σ k) ∧ (r k : ℂ) = ω ^ (k : ℕ) * α)) ∧
    ({M : IntermediateField ℚ ℂ | M ≤ L} =
        {⊥, ℚ⟮ω⟯, ℚ⟮α⟯, ℚ⟮ω * α⟯, ℚ⟮ω ^ 2 * α⟯, ℚ⟮α, ω⟯} ∧
      {M : IntermediateField ℚ ℂ | M ≤ L}.ncard = 6) ∧
    (ℚ⟮α⟯ ⊓ ℚ⟮ω * α⟯ = ⊥ ∧ ℚ⟮α⟯ ⊔ ℚ⟮ω * α⟯ = L) ∧
    ℚ⟮α + ω⟯ = L := by
  obtain ⟨le, all⟩ := all_fields H H_all F fields
  have range : {M : IntermediateField ℚ ℂ | M ≤ L} = Set.range F := by
    ext M
    exact ⟨fun h => (all M h).exists.imp fun _ h => h.symm, by rintro ⟨i, rfl⟩; exact le i⟩
  have inj : Function.Injective F := fun i j h => (all (F i) (le i)).unique rfl h
  refine ⟨⟨⟨_, rfl⟩, c_cube, rfl⟩, ⟨Φ, fun σ k => ⟨Φ_apply σ k, rfl⟩⟩, ⟨?_, ?_⟩, step2, step3⟩
  · rw [range]
    ext M
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [F]
    · rintro (h | h | h | h | h | h)
      exacts [⟨5, h.symm⟩, ⟨4, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩, ⟨0, h.symm⟩]
  · rw [range, ← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]

end

end Arche.Lessons.Next.N3Between.CubeRootFields
