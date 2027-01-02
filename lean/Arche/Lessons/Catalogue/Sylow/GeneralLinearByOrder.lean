import Arche.Lessons.Catalogue.Sylow.SharedS08Flags

/-!
# The Sylow `p`-subgroups of `GL_n(𝔽_q)`, first proof: count bases, then read the flag off `U`

The order comes from the count of the bases. The normaliser of `U` is `B`, because the products of
`j` strictly upper triangular matrices reach exactly the subspace `V_{n-j}`.
-/

namespace Arche.Lessons.Catalogue.Sylow.GeneralLinearByOrder

open Matrix Module Subgroup SharedS08Flags

variable {F : Type*} [Field F] {n : ℕ}

/-- `∏ (q ^ n - q ^ i) = q ^ (n (n - 1) / 2) ∏ (q ^ j - 1)`. -/
theorem prod_eq (q n : ℕ) : ∏ i ∈ Finset.range n, (q ^ n - q ^ i) =
    q ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.range n, (q ^ (i + 1) - 1) := by
  have h1 : ∀ i ∈ Finset.range n, q ^ n - q ^ i = q ^ i * (q ^ (n - 1 - i + 1) - 1) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [Nat.mul_sub, mul_one, ← pow_add]
    congr 2
    omega
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.sum_range_id, Finset.prod_range_reflect (fun i => q ^ (i + 1) - 1)]

/-- The order of `GL_n(𝔽_q)`, from the count of the bases. -/
theorem card_GL [Finite F] : Nat.card (GL (Fin n) F) =
    Nat.card F ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.range n, (Nat.card F ^ (i + 1) - 1) := by
  have : Fintype F := Fintype.ofFinite F
  rw [card_GL_field, ← Nat.card_eq_fintype_card, ← prod_eq,
    Fin.prod_univ_eq_prod_range (fun i => Nat.card F ^ n - Nat.card F ^ i)]

/-- Strictly upper triangular matrices: the matrices `u - 1` with `u` in `U`. -/
def Strict (N : Matrix (Fin n) (Fin n) F) : Prop := ∀ i j, j ≤ i → N i j = 0

theorem strict_iff {N : Matrix (Fin n) (Fin n) F} : Strict N ↔ ∃ u ∈ U F n, N = u.1 - 1 := by
  constructor
  · intro h
    have hu : (1 + N).IsUpperTriangular := fun i j (hij : j < i) => by
      rw [Matrix.add_apply, h i j (le_of_lt hij), Matrix.one_apply_ne (ne_of_gt hij), add_zero]
    have hd : ∀ i, (1 + N) i i = 1 := fun i => by
      rw [Matrix.add_apply, h i i le_rfl, Matrix.one_apply_eq, add_zero]
    have hdet : (1 + N).det ≠ 0 := by
      rw [det_of_isUpperTriangular hu]
      simp only [hd, Finset.prod_const_one]
      exact one_ne_zero
    refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hdet, ⟨fun i j h => hu h, hd⟩, ?_⟩
    change N = 1 + N - 1
    rw [add_sub_cancel_left]
  · rintro ⟨u, hu, rfl⟩ i j hij
    rw [Matrix.sub_apply]
    rcases hij.lt_or_eq with h | rfl
    · rw [hu.1 i j h, Matrix.one_apply_ne h.ne', sub_zero]
    · rw [hu.2, Matrix.one_apply_eq, sub_self]

/-- The set `X_j` of the vectors `N₁ N₂ ⋯ N_j v` with strictly upper triangular `N_i`. -/
def reach (F : Type*) [Field F] (n : ℕ) : ℕ → Set (Fin n → F)
  | 0 => Set.univ
  | j + 1 => {w | ∃ N : Matrix (Fin n) (Fin n) F, Strict N ∧ ∃ v ∈ reach F n j, w = N *ᵥ v}

/-- `X_j = V_{n-j}`. -/
theorem reach_eq (j : ℕ) : reach F n j = stdSpace F n (n - j) := by
  induction j with
  | zero =>
    refine (Set.eq_univ_of_forall fun v => ?_).symm
    exact mem_stdSpace.2 fun i hi => absurd i.2 (by omega)
  | succ j ih =>
    ext w
    constructor
    · rintro ⟨N, hN, v, hv, rfl⟩
      rw [ih] at hv
      refine mem_stdSpace.2 fun i hi => ?_
      change ∑ k, N i k * v k = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases le_or_gt k i with hk | hk
      · rw [hN i k hk, zero_mul]
      · have hk' : i.val < k.val := hk
        rw [mem_stdSpace.1 hv k (by omega), mul_zero]
    · intro hw
      have hw' := mem_stdSpace.1 hw
      change ∃ N : Matrix (Fin n) (Fin n) F, Strict N ∧ ∃ v ∈ reach F n j, w = N *ᵥ v
      rw [ih]
      by_cases hj : j + 1 ≤ n
      · -- The matrix whose column with the (zero-based) number `n - j - 1` is `w`.
        let c : Fin n := ⟨n - (j + 1), by omega⟩
        refine ⟨Matrix.of fun i k => if k = c then w i else 0, fun i k hik => ?_,
          Pi.single c 1, single_mem_stdSpace (show n - (j + 1) < n - j by omega), ?_⟩
        · by_cases hk : k = c
          · rw [Matrix.of_apply, ite_eq_left hk]
            exact hw' i (by rw [hk] at hik; exact hik)
          · rw [Matrix.of_apply, ite_eq_right hk]
        · rw [mulVec_single_one]
          funext i
          exact (ite_eq_left rfl).symm
      · refine ⟨0, fun _ _ _ => rfl, 0, Submodule.zero_mem _, ?_⟩
        rw [zero_mulVec]
        funext i
        exact hw' i (by omega)

/-- If `g` normalises `U`, then `g X_j ⊆ X_j`. -/
theorem mulVec_mem_reach {g : GL (Fin n) F} (hg : ∀ u ∈ U F n, g * u * g⁻¹ ∈ U F n) (j : ℕ) :
    ∀ v ∈ reach F n j, g.1 *ᵥ v ∈ reach F n j := by
  induction j with
  | zero => exact fun _ _ => Set.mem_univ _
  | succ j ih =>
    rintro _ ⟨N, hN, v, hv, rfl⟩
    obtain ⟨u, hu, rfl⟩ := strict_iff.1 hN
    refine ⟨(g * u * g⁻¹).1 - 1, strict_iff.2 ⟨_, hg u hu, rfl⟩, g.1 *ᵥ v, ih v hv, ?_⟩
    have h1 : ((g * u * g⁻¹).1 - 1) * g.1 = g.1 * (u.1 - 1) := by
      rw [sub_mul, mul_sub, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, one_mul, mul_one]
    rw [mulVec_mulVec, mulVec_mulVec, h1]

/-- The normaliser of `U` is `B`. -/
theorem normalizer_U : normalizer (U F n : Set (GL (Fin n) F)) = B F n := by
  apply le_antisymm
  · intro g hg
    have hg' : ∀ u ∈ U F n, g * u * g⁻¹ ∈ U F n := fun u hu => (mem_normalizer_iff.1 hg u).1 hu
    refine smul_std_iff.1 (smul_eq_of_le fun j v hv => ?_)
    have h1 := mulVec_mem_reach hg' (n - j)
    have hj : n - (n - j.val) = j.val := by have := j.2; omega
    rw [reach_eq, hj] at h1
    exact h1 v hv
  · intro g hg
    refine mem_normalizer_iff.2 fun u => ⟨conj_mem_U hg, fun hu => ?_⟩
    have h3 := conj_mem_U ((B F n).inv_mem hg) hu
    simpa [mul_assoc] using h3

/-- `[G : B] = ∏ (q ^ j - 1) / (q - 1)`. -/
theorem index_B [Finite F] : (B F n).index =
    ∏ i ∈ Finset.range n, (Nat.card F ^ (i + 1) - 1) / (Nat.card F - 1) := by
  have h1 := (B F n).card_mul_index
  rw [card_GL, card_B, mul_comm ((Nat.card F - 1) ^ n), mul_assoc] at h1
  have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos Nat.card_pos _) h1
  have hq : 0 < Nat.card F - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have h3 : ∏ i ∈ Finset.range n, (Nat.card F ^ (i + 1) - 1) = (Nat.card F - 1) ^ n *
      ∏ i ∈ Finset.range n, (Nat.card F ^ (i + 1) - 1) / (Nat.card F - 1) := by
    rw [← Finset.card_range n, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => (Nat.mul_div_cancel' ?_).symm
    simpa using Nat.sub_dvd_pow_sub_pow (Nat.card F) 1 (i + 1)
  rw [h3] at h2
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hq n) h2

/-- `U` fixes only the standard flag: if it fixes `h F₀`, it lies in `h B h⁻¹`, where `h U h⁻¹` is
the only Sylow `p`-subgroup. -/
theorem fixes_only [Finite F] {p : ℕ} [Fact p.Prime] (S : Sylow p (GL (Fin n) F))
    (hS : (S : Subgroup _) = U F n) (W : CompleteFlag F (Fin n → F) n) (hW : Fixes (U F n) W) :
    W = std F n := by
  obtain ⟨h, rfl⟩ := exists_smul_std W
  rw [smul_std_iff]
  have hSB : (S : Subgroup _) ≤ B F n := hS ▸ U_le_B
  -- `U` is a normal Sylow `p`-subgroup of `B`, so it is the only one.
  have hn : ((S.subtype hSB : Sylow p (B F n)) : Subgroup (B F n)).Normal := by
    rw [Sylow.coe_subtype, hS, ← ker_diagonal]
    infer_instance
  -- The conjugate `h⁻¹ U h` lies in `B`.
  have hle : ((h⁻¹ • S : Sylow p _) : Subgroup (GL (Fin n) F)) ≤ B F n := by
    rintro _ ⟨u, hu, rfl⟩
    have hu' : u ∈ U F n := hS ▸ hu
    have h1 := hW u hu'
    rw [← smul_std_iff]
    change (h⁻¹ * u * h⁻¹⁻¹) • std F n = std F n
    rw [inv_inv, mul_smul, mul_smul, h1, inv_smul_smul]
  have h1 : (h⁻¹ • S).subtype hle = S.subtype hSB := by
    have : Unique (Sylow p (B F n)) := Sylow.unique_of_normal _ hn
    exact Subsingleton.elim _ _
  have h2 : h⁻¹ ∈ normalizer ((S : Subgroup (GL (Fin n) F)) : Set (GL (Fin n) F)) :=
    Sylow.smul_eq_iff_mem_normalizer.1 (Sylow.subtype_injective h1)
  rw [hS, normalizer_U] at h2
  exact inv_mem_iff.1 h2

/-- Atom: `grp.sylow.sylow-of-gl.proof-order-count`. -/
theorem sylow_of_gl (F : Type*) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p] (n : ℕ) :
    SylowOfGL F n p := by
  obtain ⟨S, hS⟩ := exists_sylow_U (F := F) (n := n) (p := p) card_GL
  have h1 := flags_of_sylow S hS
    (fun P => by obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (GL (Fin n) F) S P; exact ⟨g, hg.symm⟩)
    (fixes_only S hS)
  -- The number of the Sylow `p`-subgroups is `[G : N(U)] = [G : B]`.
  have hcount : Nat.card (Sylow p (GL (Fin n) F)) =
      ∏ i ∈ Finset.range n, (Nat.card F ^ (i + 1) - 1) / (Nat.card F - 1) := by
    rw [S.card_eq_index_normalizer, ← index_B, ← normalizer_U, ← hS]
    rfl
  exact
    { card_GL := card_GL
      not_dvd := not_dvd_prod
      card_U := card_U
      sylow_U := ⟨S, hS⟩
      normalizer_U := normalizer_U
      fixes_one := h1.1
      U_fixes := U_fixes_std
      bijection := h1.2
      card_sylow := hcount
      card_sylow_sum := hcount.trans (Finset.prod_congr rfl fun i _ => quotient_eq_sum i)
      card_flags := by obtain ⟨φ, -⟩ := h1.2; exact (Nat.card_congr φ).symm }

end Arche.Lessons.Catalogue.Sylow.GeneralLinearByOrder
