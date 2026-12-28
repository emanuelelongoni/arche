import Mathlib

/-!
Worked solutions of the exercises `x.tech.count-two-ways.04` to `.08` and `.10` to `.12`.
-/

namespace Arche.Lessons.Sol.L8.B64

open Equiv Equiv.Perm Matrix
open scoped Nat Pointwise

/-! ### 04: invertible matrices over the field with five elements -/

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- x.tech.count-two-ways.04.solution -/
theorem countInvertibleMatrices :
    Nat.card (GL (Fin 2) (ZMod 5)) = 480 ∧
    Nat.card {M : Matrix (Fin 2) (Fin 2) (ZMod 5) // IsUnit M ∧ M 1 0 = 0} = 80 ∧
    (∀ M : Matrix (Fin 2) (Fin 2) (ZMod 5), IsUnit M ↔ LinearIndependent (ZMod 5) M.row) ∧
    Nat.card {v : Fin 2 → ZMod 5 // v ≠ 0} = 24 ∧
    (∀ v : Fin 2 → ZMod 5, v ≠ 0 →
      (Finset.univ.image fun c : ZMod 5 => c • v).card = 5 ∧
      (Finset.univ \ Finset.univ.image fun c : ZMod 5 => c • v).card = 20) ∧
    (∀ a b d : ZMod 5, (!![a, b; 0, d]).det = a * d ∧
      (IsUnit (!![a, b; 0, d]) ↔ a ≠ 0 ∧ d ≠ 0)) := by
  have hdet : ∀ a b d : ZMod 5, (!![a, b; 0, d]).det = a * d := by
    intro a b d; simp [det_fin_two_of]
  have hu : ∀ a b d : ZMod 5, IsUnit (!![a, b; 0, d]) ↔ a ≠ 0 ∧ d ≠ 0 := by
    intro a b d
    rw [isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero, mul_ne_zero_iff]
  refine ⟨?_, ?_, fun M => linearIndependent_row_iff_isUnit.symm, ?_, ?_,
    fun a b d => ⟨hdet a b d, hu a b d⟩⟩
  · rw [card_GL_field]
    simp [Fin.prod_univ_two, ZMod.card]
  · let e : {t : ZMod 5 × ZMod 5 × ZMod 5 // t.1 ≠ 0 ∧ t.2.2 ≠ 0} ≃
        {M : Matrix (Fin 2) (Fin 2) (ZMod 5) // IsUnit M ∧ M 1 0 = 0} :=
      { toFun := fun t => ⟨!![t.1.1, t.1.2.1; 0, t.1.2.2], (hu _ _ _).2 t.2, by simp⟩
        invFun := fun M => ⟨(M.1 0 0, M.1 0 1, M.1 1 1), by
          have h : M.1 = !![M.1 0 0, M.1 0 1; 0, M.1 1 1] := by
            conv_lhs => rw [eta_fin_two M.1, M.2.2]
          exact (hu _ _ _).1 (h ▸ M.2.1)⟩
        left_inv := fun t => by
          apply Subtype.ext
          simp
        right_inv := fun M => by
          apply Subtype.ext
          conv_rhs => rw [eta_fin_two M.1, M.2.2] }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  · rw [Nat.card_eq_fintype_card]
    decide
  · decide

/-! ### 05: the elements of type (3, 3) in the symmetric group on six points -/

/-- The three-cycle `(1 2 3)` of the atom, on the points `0, …, 5`. -/
def cycA : Perm (Fin 6) := swap 0 2 * swap 0 1
/-- The three-cycle `(4 5 6)`. -/
def cycB : Perm (Fin 6) := swap 3 5 * swap 3 4
/-- The exchange `(1 4)(2 5)(3 6)`. -/
def exch : Perm (Fin 6) := swap 0 3 * swap 1 4 * swap 2 5
/-- `(1 2 3)(4 5 6)`. -/
def perm33 : Perm (Fin 6) := cycA * cycB

lemma perm33_type : perm33.cycleType = {3, 3} := by
  have hA : IsThreeCycle cycA :=
    isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have hB : IsThreeCycle cycB :=
    isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have hd : Perm.Disjoint cycA cycB := by
    unfold Perm.Disjoint cycA cycB; decide
  rw [perm33, hd.cycleType_mul, hA.cycleType, hB.cycleType]
  rfl

lemma card_type33 :
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = {3, 3}).card = 40 := by
  rw [card_of_cycleType]
  rfl

lemma card_cent33 : Nat.card (Subgroup.centralizer {perm33}) = 18 := by
  rw [nat_card_centralizer, perm33_type]
  rfl

def word (t : Fin 3 × Fin 3 × Fin 2) : Perm (Fin 6) :=
  cycA ^ t.1.val * cycB ^ t.2.1.val * exch ^ t.2.2.val

lemma word_injective : Function.Injective word := by
  unfold Function.Injective; decide

lemma gens_commute : ∀ g ∈ ({cycA, cycB, exch} : Set (Perm (Fin 6))), g * perm33 = perm33 * g := by
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl <;> decide

lemma closure_eq_cent :
    Subgroup.closure {cycA, cycB, exch} = Subgroup.centralizer {perm33} ∧
    ∀ σ, σ ∈ Subgroup.centralizer {perm33} ↔ ∃ t, σ = word t := by
  have hle : Subgroup.closure {cycA, cycB, exch} ≤ Subgroup.centralizer {perm33} := by
    rw [Subgroup.closure_le]
    intro g hg
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
    exact gens_commute g hg
  have hw : ∀ t, word t ∈ Subgroup.closure {cycA, cycB, exch} := by
    intro t
    refine mul_mem (mul_mem (pow_mem ?_ _) (pow_mem ?_ _)) (pow_mem ?_ _) <;>
      exact Subgroup.subset_closure (by simp)
  have himg : (Set.range word) = (Subgroup.centralizer {perm33} : Set (Perm (Fin 6))) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ ⟨t, rfl⟩; exact hle (hw t)
    · rw [Set.ncard_range_of_injective word_injective, ← Nat.card_coe_set_eq]
      change Nat.card (Subgroup.centralizer {perm33}) ≤ _
      rw [card_cent33, Nat.card_eq_fintype_card]
      decide
  have hmem : ∀ σ, σ ∈ Subgroup.centralizer {perm33} ↔ ∃ t, σ = word t := by
    intro σ
    rw [← SetLike.mem_coe, ← himg]
    exact ⟨fun ⟨t, h⟩ => ⟨t, h.symm⟩, fun ⟨t, h⟩ => ⟨t, h.symm⟩⟩
  refine ⟨le_antisymm hle ?_, hmem⟩
  intro σ hσ
  obtain ⟨t, rfl⟩ := (hmem σ).1 hσ
  exact hw t

/-- The normalised choices: the first cycle starts at the first point, the second at its least. -/
def choices : Finset (Perm (Fin 6)) :=
  Finset.univ.filter fun σ => σ 0 = 0 ∧ σ 3 < σ 4 ∧ σ 3 < σ 5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma card_choices : choices.card = 40 := by decide

lemma choices_word (σ : Perm (Fin 6)) (hσ : σ ∈ choices) (t) (hσ' : σ * word t ∈ choices) :
    word t = 1 := by
  simp only [choices, Finset.mem_filter, Finset.mem_univ, true_and] at hσ hσ'
  obtain ⟨h0, h34, h35⟩ := hσ
  obtain ⟨h0', h34', h35'⟩ := hσ'
  simp only [Perm.mul_apply] at h0' h34' h35'
  have key : ∀ t, word t 0 = 0 → word t = 1 ∨
      (word t 3 = 4 ∧ word t 5 = 3) ∨ (word t 3 = 5 ∧ word t 4 = 3) := by decide
  have h : word t 0 = 0 := σ.injective (h0'.trans h0.symm)
  rcases key t h with h | ⟨a, b⟩ | ⟨a, b⟩
  · exact h
  · rw [a, b] at h35'
    exact absurd h34 (lt_asymm h35')
  · rw [a, b] at h34'
    exact absurd h35 (lt_asymm h34')

/-- x.tech.count-two-ways.05.solution -/
theorem countTypeThreeThree :
    (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = {3, 3}).card = 40 ∧
    Nat.card (Subgroup.centralizer {perm33}) = 18 ∧
    perm33.cycleType = {3, 3} ∧
    -- successive choices
    (Finset.univ.filter fun p : Fin 6 × Fin 6 => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2).card = 20 ∧
    choices.card = 40 ∧
    Set.InjOn (fun σ => σ * perm33 * σ⁻¹) choices ∧
    choices.image (fun σ => σ * perm33 * σ⁻¹) =
      Finset.univ.filter (fun g : Perm (Fin 6) => g.cycleType = {3, 3}) ∧
    -- sorting the whole group by the conjugate
    (∀ τ : Perm (Fin 6), (∃ σ, σ * perm33 * σ⁻¹ = τ) ↔ τ.cycleType = {3, 3}) ∧
    (∀ σ₀ : Perm (Fin 6),
      {σ | σ * perm33 * σ⁻¹ = σ₀ * perm33 * σ₀⁻¹} =
        σ₀ • (Subgroup.centralizer {perm33} : Set (Perm (Fin 6))) ∧
      Nat.card {σ : Perm (Fin 6) // σ * perm33 * σ⁻¹ = σ₀ * perm33 * σ₀⁻¹} = 18) ∧
    Nat.card (Perm (Fin 6)) = 720 ∧ 720 = 40 * 18 ∧
    -- the direct check and the generators
    (∀ σ : Perm (Fin 6), σ * perm33 * σ⁻¹ = perm33 ↔
      ∃ t : Fin 3 × Fin 3 × Fin 2, σ = cycA ^ t.1.val * cycB ^ t.2.1.val * exch ^ t.2.2.val) ∧
    Function.Injective (fun t : Fin 3 × Fin 3 × Fin 2 =>
      cycA ^ t.1.val * cycB ^ t.2.1.val * exch ^ t.2.2.val) ∧
    Subgroup.closure {cycA, cycB, exch} = Subgroup.centralizer {perm33} := by
  have hconj : ∀ σ : Perm (Fin 6),
      σ * perm33 * σ⁻¹ = perm33 ↔ σ ∈ Subgroup.centralizer {perm33} := by
    intro σ
    rw [Subgroup.mem_centralizer_singleton_iff, mul_inv_eq_iff_eq_mul]
    rfl
  have htype : ∀ σ : Perm (Fin 6), (σ * perm33 * σ⁻¹).cycleType = {3, 3} := by
    intro σ; rw [cycleType_conj, perm33_type]
  have hinj : Set.InjOn (fun σ => σ * perm33 * σ⁻¹) (choices : Set (Perm (Fin 6))) := by
    intro σ hσ σ' hσ' h
    have h' : σ⁻¹ * σ' ∈ Subgroup.centralizer {perm33} := by
      rw [← hconj]
      have : σ⁻¹ * σ' * perm33 * (σ⁻¹ * σ')⁻¹ = σ⁻¹ * (σ' * perm33 * σ'⁻¹) * σ := by group
      rw [this]
      simp only at h
      rw [← h]; group
    obtain ⟨t, ht⟩ := (closure_eq_cent.2 _).1 h'
    have e : σ' = σ * word t := by rw [← ht, mul_inv_cancel_left]
    have h1 := choices_word σ hσ t (e ▸ hσ')
    rw [e, h1, mul_one]
  refine ⟨card_type33, card_cent33, perm33_type, by decide, card_choices, hinj, ?_, ?_, ?_,
    ?_, by norm_num, ?_, word_injective, closure_eq_cent.1⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro g hg
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.1 hg
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, htype σ⟩
    · rw [card_type33, Finset.card_image_of_injOn hinj, card_choices]
  · intro τ
    constructor
    · rintro ⟨σ, rfl⟩; exact htype σ
    · intro h
      have : IsConj perm33 τ := isConj_iff_cycleType_eq.2 (by rw [perm33_type, h])
      exact isConj_iff.1 this
  · intro σ₀
    have hset : {σ | σ * perm33 * σ⁻¹ = σ₀ * perm33 * σ₀⁻¹} =
        σ₀ • (Subgroup.centralizer {perm33} : Set (Perm (Fin 6))) := by
      ext σ
      rw [Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe, smul_eq_mul, ← hconj,
        Set.mem_ofPred_eq]
      have : σ₀⁻¹ * σ * perm33 * (σ₀⁻¹ * σ)⁻¹ = σ₀⁻¹ * (σ * perm33 * σ⁻¹) * σ₀ := by group
      rw [this]
      constructor
      · intro h; rw [h]; group
      · intro h
        have := congrArg (fun x => σ₀ * x * σ₀⁻¹) h
        simpa [mul_assoc] using this
    refine ⟨hset, ?_⟩
    change Nat.card ({σ | σ * perm33 * σ⁻¹ = σ₀ * perm33 * σ₀⁻¹} : Set (Perm (Fin 6))) = 18
    rw [hset, Nat.card_coe_set_eq, Set.ncard_smul_set, ← Nat.card_coe_set_eq]
    exact card_cent33
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  · intro σ
    rw [hconj, closure_eq_cent.2]
    rfl

/-! ### 06: groups of order 12 -/

universe u

theorem orderTwelve (G : Type u) [Group G] (hG : Nat.card G = 12)
    (h3 : ∀ Q : Sylow 3 G, ¬ (Q : Subgroup G).Normal) :
    Nat.card (Sylow 3 G) = 4 ∧
    (∀ Q : Sylow 3 G, Nat.card Q = 3 ∧ Nat.card {x : G // x ∈ Q ∧ orderOf x = 3} = 2) ∧
    (∀ x : G, orderOf x = 3 → ∃! Q : Sylow 3 G, x ∈ Q) ∧
    Nat.card {p : G × Sylow 3 G // p.1 ∈ p.2 ∧ orderOf p.1 = 3} = 8 ∧
    Nat.card {x : G // orderOf x = 3} = 8 ∧
    (∀ P : Sylow 2 G, Nat.card P = 4 ∧ (∀ x ∈ P, orderOf x ≠ 3) ∧
      (P : Set G) = {x | orderOf x ≠ 3} ∧ (P : Subgroup G).Normal) ∧
    Nat.card (Sylow 2 G) = 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have f12 : (12 : ℕ).factorization 3 = 1 ∧ (12 : ℕ).factorization 2 = 2 := by
    have e : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
    rw [e, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow Nat.prime_two, Nat.prime_three.factorization]
    simp
  have hQ : ∀ Q : Sylow 3 G, Nat.card Q = 3 := by
    intro Q
    rw [Q.card_eq_multiplicity, hG, f12.1, pow_one]
  have hP : ∀ P : Sylow 2 G, Nat.card P = 4 := by
    intro P
    rw [P.card_eq_multiplicity, hG, f12.2]; rfl
  have hn3 : Nat.card (Sylow 3 G) = 4 := by
    obtain ⟨Q⟩ : Nonempty (Sylow 3 G) := inferInstance
    have hidx : (Q : Subgroup G).index = 4 := by
      have := (Q : Subgroup G).card_mul_index
      rw [hG, show Nat.card (Q : Subgroup G) = 3 from hQ Q] at this
      omega
    have hd : Nat.card (Sylow 3 G) ∣ 4 := hidx ▸ Q.card_dvd_index
    have hm : Nat.card (Sylow 3 G) % 3 = 1 := card_sylow_modEq_one 3 G
    have h1 : Nat.card (Sylow 3 G) ≠ 1 := by
      intro h
      have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.1 h).1
      exact h3 Q (Sylow.normal_of_subsingleton Q)
    have hle : Nat.card (Sylow 3 G) ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    interval_cases h : Nat.card (Sylow 3 G) <;> omega
  have hgen : ∀ x : G, orderOf x = 3 → ∀ Q : Sylow 3 G, x ∈ Q →
      (Q : Subgroup G) = Subgroup.zpowers x := by
    intro x hx Q hxQ
    symm
    apply Subgroup.eq_of_le_of_card_ge
    · rwa [Subgroup.zpowers_le]
    · rw [Nat.card_zpowers, hx]; exact (hQ Q).le
  have huniq : ∀ x : G, orderOf x = 3 → ∃! Q : Sylow 3 G, x ∈ Q := by
    intro x hx
    have hp : IsPGroup 3 (Subgroup.zpowers x) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
    obtain ⟨Q, hle⟩ := hp.exists_le_sylow
    refine ⟨Q, hle (Subgroup.mem_zpowers x), fun R hR => ?_⟩
    apply Sylow.ext
    rw [hgen x hx R hR, hgen x hx Q (hle (Subgroup.mem_zpowers x))]
  have htwo : ∀ Q : Sylow 3 G, Nat.card {x : G // x ∈ Q ∧ orderOf x = 3} = 2 := by
    intro Q
    have hset : {x : G | x ∈ Q ∧ orderOf x = 3} = (Q : Set G) \ {1} := by
      ext x
      constructor
      · rintro ⟨h, ho⟩
        refine ⟨h, fun h1 => ?_⟩
        rw [Set.mem_singleton_iff] at h1
        rw [h1, orderOf_one] at ho
        omega
      · rintro ⟨h, h1⟩
        refine ⟨h, ?_⟩
        have hd : orderOf (⟨x, h⟩ : (Q : Subgroup G)) ∣ Nat.card (Q : Subgroup G) :=
          orderOf_dvd_natCard _
        rw [Subgroup.orderOf_mk, show Nat.card (Q : Subgroup G) = 3 from hQ Q] at hd
        rcases (Nat.dvd_prime Nat.prime_three).1 hd with h' | h'
        · exact absurd (orderOf_eq_one_iff.1 h') h1
        · exact h'
    change Nat.card ({x : G | x ∈ Q ∧ orderOf x = 3} : Set G) = 2
    rw [Nat.card_coe_set_eq, hset, Set.ncard_sdiff_singleton_of_mem (s := (Q : Set G)) (one_mem Q),
      ← Nat.card_coe_set_eq]
    change Nat.card Q - 1 = 2
    rw [hQ]
  have hpairs : Nat.card {p : G × Sylow 3 G // p.1 ∈ p.2 ∧ orderOf p.1 = 3} = 8 := by
    have := Fintype.ofFinite (Sylow 3 G)
    let e : {p : G × Sylow 3 G // p.1 ∈ p.2 ∧ orderOf p.1 = 3} ≃
        Σ Q : Sylow 3 G, {x : G // x ∈ Q ∧ orderOf x = 3} :=
      { toFun := fun p => ⟨p.1.2, p.1.1, p.2⟩
        invFun := fun s => ⟨(s.2.1, s.1), s.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    simp only [htwo, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hn3]
    rfl
  have h8 : Nat.card {x : G // orderOf x = 3} = 8 := by
    rw [← hpairs]
    symm
    apply Nat.card_congr
    refine Equiv.ofBijective (fun p => ⟨p.1.1, p.2.2⟩) ⟨?_, ?_⟩
    · rintro ⟨⟨x, Q⟩, hx, ho⟩ ⟨⟨y, R⟩, hy, _⟩ h
      have hxy : x = y := congrArg Subtype.val h
      subst hxy
      have : Q = R := (huniq x ho).unique hx hy
      subst this; rfl
    · rintro ⟨x, ho⟩
      obtain ⟨Q, hQx, _⟩ := huniq x ho
      exact ⟨⟨(x, Q), hQx, ho⟩, rfl⟩
  have hno : ∀ P : Sylow 2 G, ∀ x ∈ P, orderOf x ≠ 3 := by
    intro P x hx h
    have hd : orderOf (⟨x, hx⟩ : (P : Subgroup G)) ∣ Nat.card (P : Subgroup G) :=
      orderOf_dvd_natCard _
    rw [Subgroup.orderOf_mk, h, show Nat.card (P : Subgroup G) = 4 from hP P] at hd
    omega
  have hcompl : {x : G | orderOf x ≠ 3}.ncard = 4 := by
    have h := Set.ncard_add_ncard_compl {x : G | orderOf x = 3}
    rw [hG, ← Nat.card_coe_set_eq] at h
    change Nat.card {x : G // orderOf x = 3} + {x : G | orderOf x ≠ 3}.ncard = 12 at h
    omega
  have hPset : ∀ P : Sylow 2 G, (P : Set G) = {x | orderOf x ≠ 3} := by
    intro P
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · exact fun x hx => hno P x hx
    · rw [hcompl, ← Nat.card_coe_set_eq]
      exact (hP P).ge
  have hsub : Subsingleton (Sylow 2 G) :=
    ⟨fun P R => Sylow.ext (SetLike.coe_injective ((hPset P).trans (hPset R).symm))⟩
  exact ⟨hn3, fun Q => ⟨hQ Q, htwo Q⟩, huniq, hpairs, h8,
    fun P => ⟨hP P, hno P, hPset P, Sylow.normal_of_subsingleton P⟩,
    Nat.card_eq_one_iff_unique.2 ⟨hsub, inferInstance⟩⟩

/-- x.tech.count-two-ways.06.solution -/
theorem sylowElementCount :
    (∀ (G : Type u) [Group G], Nat.card G = 12 →
      (∀ Q : Sylow 3 G, ¬ (Q : Subgroup G).Normal) →
      Nat.card (Sylow 3 G) = 4 ∧
      (∀ Q : Sylow 3 G, Nat.card Q = 3 ∧ Nat.card {x : G // x ∈ Q ∧ orderOf x = 3} = 2) ∧
      (∀ x : G, orderOf x = 3 → ∃! Q : Sylow 3 G, x ∈ Q) ∧
      Nat.card {p : G × Sylow 3 G // p.1 ∈ p.2 ∧ orderOf p.1 = 3} = 8 ∧
      Nat.card {x : G // orderOf x = 3} = 8 ∧
      (∀ P : Sylow 2 G, Nat.card P = 4 ∧ (∀ x ∈ P, orderOf x ≠ 3) ∧
        (P : Set G) = {x | orderOf x ≠ 3} ∧ (P : Subgroup G).Normal) ∧
      Nat.card (Sylow 2 G) = 1) ∧
    Nat.card (alternatingGroup (Fin 4)) = 12 ∧
    (∀ Q : Sylow 3 (alternatingGroup (Fin 4)), ¬ (Q : Subgroup (alternatingGroup (Fin 4))).Normal) ∧
    Nat.card (Sylow 3 (alternatingGroup (Fin 4))) = 4 ∧
    Nat.card {x : alternatingGroup (Fin 4) // (x : Perm (Fin 4)).IsThreeCycle} = 8 ∧
    (∀ x : alternatingGroup (Fin 4), (x : Perm (Fin 4)).IsThreeCycle →
      ∃! Q : Sylow 3 (alternatingGroup (Fin 4)), x ∈ Q) ∧
    ∃ V : Subgroup (alternatingGroup (Fin 4)), V.Normal ∧ Nat.card V = 4 ∧
      (∀ x ∈ V, x * x = 1) ∧
      (V : Set (alternatingGroup (Fin 4))) = {x : alternatingGroup (Fin 4) | ¬ (x : Perm (Fin 4)).IsThreeCycle} := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have hord : ∀ x : alternatingGroup (Fin 4),
      orderOf x = 3 ↔ (x : Perm (Fin 4)).IsThreeCycle := by
    have key : ∀ x : alternatingGroup (Fin 4),
        (x ^ 3 = 1 ∧ x ≠ 1) ↔ (x : Perm (Fin 4)).supportFinset.card = 3 := by decide
    intro x
    rw [orderOf_eq_prime_iff, key, card_supportFinset_eq_three_iff]
  have h8 : Nat.card {x : alternatingGroup (Fin 4) // orderOf x = 3} = 8 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x => orderOf_eq_prime_iff),
      Nat.card_eq_fintype_card]
    decide
  have hnn : ∀ Q : Sylow 3 (alternatingGroup (Fin 4)), ¬ (Q : Subgroup (alternatingGroup (Fin 4))).Normal := by
    intro Q hn
    have := Sylow.unique_of_normal Q hn
    have hin : ∀ x : alternatingGroup (Fin 4), orderOf x = 3 → x ∈ Q := by
      intro x hx
      have hp : IsPGroup 3 (Subgroup.zpowers x) :=
        IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
      obtain ⟨R, hle⟩ := hp.exists_le_sylow
      rw [Subsingleton.elim Q R]
      exact hle (Subgroup.mem_zpowers x)
    have hle : {x : alternatingGroup (Fin 4) | orderOf x = 3}.ncard ≤
        (Q : Set (alternatingGroup (Fin 4))).ncard :=
      Set.ncard_le_ncard hin
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hle
    change Nat.card {x : alternatingGroup (Fin 4) // orderOf x = 3} ≤ Nat.card Q at hle
    have f : (12 : ℕ).factorization 3 = 1 := by
      have e : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
      rw [e, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization_pow Nat.prime_two, Nat.prime_three.factorization]
      simp
    rw [h8, Q.card_eq_multiplicity, hA, f] at hle
    omega
  obtain ⟨hn3, _, huniq, _, _, hsyl, _⟩ := orderTwelve _ hA hnn
  refine ⟨?_, hA, hnn, hn3, ?_, fun x hx => huniq x ((hord x).2 hx), ?_⟩
  · intro G _ hG h3
    exact orderTwelve G hG h3
  · rw [← h8]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => (hord x).symm)
  · obtain ⟨P⟩ : Nonempty (Sylow 2 (alternatingGroup (Fin 4))) := inferInstance
    obtain ⟨hc, _, hs, hn⟩ := hsyl P
    have hs' : ((P : Subgroup (alternatingGroup (Fin 4))) : Set (alternatingGroup (Fin 4))) =
        {x : alternatingGroup (Fin 4) | ¬ (x : Perm (Fin 4)).IsThreeCycle} := by
      rw [Sylow.coe_coe, hs]
      ext x
      exact not_congr (hord x)
    refine ⟨P, hn, hc, fun x hx => ?_, hs'⟩
    have key : ∀ y : alternatingGroup (Fin 4),
        (y : Perm (Fin 4)).supportFinset.card ≠ 3 → y * y = 1 := by decide
    have hx' : x ∈ {x : alternatingGroup (Fin 4) | ¬ (x : Perm (Fin 4)).IsThreeCycle} :=
      hs' ▸ hx
    exact key x (fun h => hx' (card_supportFinset_eq_three_iff.1 h))

/-! ### 07 -/

/-- x.tech.count-two-ways.07.solution -/
theorem mutualConjugationTrivial {G : Type*} [Group G] (a b : G)
    (h1 : a * b * a⁻¹ = b ^ 2) (h2 : b * a * b⁻¹ = a ^ 2) : a = 1 ∧ b = 1 := by
  have e1 : a * b * a⁻¹ * b⁻¹ = b := by
    rw [h1, pow_two, mul_inv_cancel_right]
  have e2 : a * b * a⁻¹ * b⁻¹ = a⁻¹ := by
    have : b * a⁻¹ * b⁻¹ = (a ^ 2)⁻¹ := by rw [← h2]; group
    calc a * b * a⁻¹ * b⁻¹ = a * (b * a⁻¹ * b⁻¹) := by group
      _ = a⁻¹ := by rw [this, pow_two]; group
  have hb : b = a⁻¹ := e1.symm.trans e2
  rw [hb] at h1
  have h3 : a⁻¹ = a⁻¹ * a⁻¹ := by
    rw [mul_inv_cancel, one_mul, pow_two] at h1
    exact h1
  have ha : a = 1 := by
    have := left_eq_mul.1 h3
    exact inv_eq_one.1 this
  exact ⟨ha, by rw [hb, ha, inv_one]⟩

/-! ### 08: the class equation of a non-abelian group of order 21 -/

theorem classes21 (G : Type*) [Group G] (hG : Nat.card G = 21)
    (hna : ¬ ∀ a b : G, a * b = b * a) [Fintype (ConjClasses G)] :
    Subgroup.center G = ⊥ ∧
    Fintype.card (ConjClasses G) = 5 ∧
    (Finset.univ : Finset (ConjClasses G)).val.map (fun c => c.carrier.ncard) = {1, 3, 3, 7, 7} := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype G := Fintype.ofFinite G
  have hZ : Subgroup.center G = ⊥ := by
    have hd : Nat.card (Subgroup.center G) ∣ 21 := hG ▸ Subgroup.card_subgroup_dvd_card _
    have hmem : Nat.card (Subgroup.center G) ∈ Nat.divisors 21 :=
      Nat.mem_divisors.2 ⟨hd, by norm_num⟩
    rw [show Nat.divisors 21 = {1, 3, 7, 21} by decide] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hci := (Subgroup.center G).card_mul_index
    rw [hG] at hci
    have hcyc : ∀ p : ℕ, p.Prime → (Subgroup.center G).index = p → False := by
      intro p hp h
      have : Fact p.Prime := ⟨hp⟩
      have : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card (p := p) h
      exact hna fun a b => ((QuotientGroup.mk' (Subgroup.center G)).isMulCommutative_of_isCyclic_of_ker_le_center
        (by rw [QuotientGroup.ker_mk'])).is_comm.comm a b
    rcases hmem with h | h | h | h
    · exact Subgroup.eq_bot_of_card_eq _ h
    · rw [h] at hci
      exact (hcyc 7 (by norm_num) (by omega)).elim
    · rw [h] at hci
      exact (hcyc 3 (by norm_num) (by omega)).elim
    · have : Subgroup.center G = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [h, hG])
      refine (hna fun a b => ?_).elim
      exact (Subgroup.mem_center_iff.1 (this ▸ Subgroup.mem_top b)) a
  let s : ConjClasses G → ℕ := fun c => c.carrier.ncard
  have hdvd : ∀ c, s c ∣ 21 := by
    intro c
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    change (ConjClasses.mk x).carrier.ncard ∣ 21
    rw [← ConjAct.orbit_eq_carrier_conjClasses, ← MulAction.index_stabilizer, ← hG]
    exact Subgroup.index_dvd_card _
  have h1 : ∀ c, s c = 1 ↔ c = ConjClasses.mk 1 := by
    intro c
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    constructor
    · intro h
      obtain ⟨y, hy⟩ := Set.ncard_eq_one.1 h
      have hx : x ∈ Subgroup.center G := by
        rw [Subgroup.mem_center_iff]
        intro g
        have a : x ∈ (ConjClasses.mk x).carrier := ConjClasses.mem_carrier_mk
        have b : g * x * g⁻¹ ∈ (ConjClasses.mk x).carrier := by
          rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
          exact (isConj_iff.2 ⟨g, rfl⟩).symm
        rw [hy, Set.mem_singleton_iff] at a b
        exact mul_inv_eq_iff_eq_mul.1 (b.trans a.symm)
      rw [hZ, Subgroup.mem_bot] at hx
      rw [hx]
    · intro h
      change (ConjClasses.mk x).carrier.ncard = 1
      rw [h, Set.ncard_eq_one]
      refine ⟨1, ?_⟩
      ext z
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
        Set.mem_singleton_iff, isConj_one_left]
  have hne21 : ∀ c, s c ≠ 21 := by
    intro c h
    have htop : c.carrier = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rw [Set.ncard_univ, hG]; exact h.ge
    have : c = ConjClasses.mk 1 := by
      have : (1 : G) ∈ c.carrier := htop ▸ Set.mem_univ _
      exact (ConjClasses.mem_carrier_iff_mk_eq.1 this).symm
    have := (h1 c).2 this
    omega
  have hval : ∀ c, s c = if c = ConjClasses.mk 1 then 1 else if s c = 3 then 3 else 7 := by
    intro c
    split_ifs with ha hb
    · exact (h1 c).2 ha
    · exact hb
    · have hmem : s c ∈ Nat.divisors 21 := Nat.mem_divisors.2 ⟨hdvd c, by norm_num⟩
      rw [show Nat.divisors 21 = {1, 3, 7, 21} by decide] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h
      · exact absurd ((h1 c).1 h) ha
      · exact absurd h hb
      · exact h
      · exact absurd h (hne21 c)
  have hsum : ∑ c : ConjClasses G, s c = 21 := by
    have := sum_conjClasses_card_eq_card G
    rw [← hG, Nat.card_eq_fintype_card, ← this]
    exact Finset.sum_congr rfl fun c _ => by
      change c.carrier.ncard = _
      rw [Set.ncard_eq_toFinset_card']
  set R := (Finset.univ : Finset (ConjClasses G)).erase (ConjClasses.mk 1) with hR
  set A := R.filter (fun c => s c = 3) with hA
  set B := R.filter (fun c => ¬ s c = 3) with hB
  have hs3 : ∀ c ∈ A, s c = 3 := fun c hc => (Finset.mem_filter.1 hc).2
  have hs7 : ∀ c ∈ B, s c = 7 := by
    intro c hc
    obtain ⟨hcR, h3⟩ := Finset.mem_filter.1 hc
    have := hval c
    rwa [ite_eq_right (Finset.mem_erase.1 hcR).1, ite_eq_right h3] at this
  have hsplit : (Finset.univ : Finset (ConjClasses G)).val =
      ConjClasses.mk 1 ::ₘ (A.val + B.val) := by
    rw [hA, hB, Finset.filter_val, Finset.filter_val, Multiset.filter_add_not, hR,
      Finset.erase_val, Multiset.cons_erase]
    exact Finset.mem_univ_val _
  have hmap : (Finset.univ : Finset (ConjClasses G)).val.map s =
      1 ::ₘ (Multiset.replicate A.card 3 + Multiset.replicate B.card 7) := by
    have ha : A.val.map s = Multiset.replicate A.card 3 := by
      rw [Multiset.map_congr rfl hs3, Multiset.map_const']; rfl
    have hb : B.val.map s = Multiset.replicate B.card 7 := by
      rw [Multiset.map_congr rfl hs7, Multiset.map_const']; rfl
    rw [hsplit, Multiset.map_cons, Multiset.map_add, ha, hb, (h1 _).2 rfl]
  have heq : 1 + (A.card * 3 + B.card * 7) = 21 := by
    rw [← hsum, Finset.sum_eq_multiset_sum, hmap]
    simp
  have hAB : A.card = 2 ∧ B.card = 2 := by
    have : B.card ≤ 2 := by omega
    interval_cases h : B.card <;> omega
  refine ⟨hZ, ?_, ?_⟩
  · have := congrArg Multiset.card hsplit
    simp only [Multiset.card_cons, Multiset.card_add, Finset.card_val] at this
    rw [← Finset.card_univ, this, hAB.1, hAB.2]
  · change (Finset.univ : Finset (ConjClasses G)).val.map s = _
    rw [hmap, hAB.1, hAB.2]
    rfl

/-- The map `x ↦ 2^k x + v` of `ℤ/7`. -/
def aff (k : Fin 3) (v : ZMod 7) : Perm (ZMod 7) where
  toFun x := 2 ^ k.val * x + v
  invFun x := 4 ^ k.val * (x - v)
  left_inv x := by
    have h : (4 : ZMod 7) ^ k.val * 2 ^ k.val = 1 := by
      rw [← mul_pow, show (4 : ZMod 7) * 2 = 1 by decide, one_pow]
    change 4 ^ k.val * (2 ^ k.val * x + v - v) = x
    rw [add_sub_cancel_right, ← mul_assoc, h, one_mul]
  right_inv x := by
    have h : (2 : ZMod 7) ^ k.val * 4 ^ k.val = 1 := by
      rw [← mul_pow, show (2 : ZMod 7) * 4 = 1 by decide, one_pow]
    change 2 ^ k.val * (4 ^ k.val * (x - v)) + v = x
    rw [← mul_assoc, h, one_mul, sub_add_cancel]

lemma aff_mul (k l : Fin 3) (v w : ZMod 7) :
    aff k v * aff l w = aff (k + l) (2 ^ k.val * w + v) := by
  have h : (2 : ZMod 7) ^ (k + l).val = 2 ^ k.val * 2 ^ l.val := by
    revert k l; decide
  ext x
  change 2 ^ k.val * (2 ^ l.val * x + w) + v = 2 ^ (k + l).val * x + (2 ^ k.val * w + v)
  rw [h]; ring

def affGroup : Subgroup (Perm (ZMod 7)) where
  carrier := Set.range fun p : Fin 3 × ZMod 7 => aff p.1 p.2
  one_mem' := ⟨(0, 0), by ext x; change 2 ^ 0 * x + 0 = x; simp⟩
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨(_, _), (aff_mul _ _ _ _).symm⟩
  inv_mem' := by
    rintro _ ⟨p, rfl⟩
    refine ⟨(-p.1, -(2 ^ (-p.1).val * p.2)), ?_⟩
    refine eq_inv_of_mul_eq_one_left ?_
    change aff _ _ * aff p.1 p.2 = 1
    rw [aff_mul, neg_add_cancel, add_neg_cancel]
    ext x; change 2 ^ 0 * x + 0 = x; simp

/-- x.tech.count-two-ways.08.solution -/
theorem classEquationTwentyOne :
    (∀ (G : Type u) [Group G] [Fintype (ConjClasses G)], Nat.card G = 21 →
      (¬ ∀ a b : G, a * b = b * a) →
      Subgroup.center G = ⊥ ∧
      Fintype.card (ConjClasses G) = 5 ∧
      (Finset.univ : Finset (ConjClasses G)).val.map (fun c => c.carrier.ncard) =
        {1, 3, 3, 7, 7}) ∧
    ∃ H : Subgroup (Perm (ZMod 7)),
      (∀ f, f ∈ H ↔ ∃ u ∈ ({1, 2, 4} : Finset (ZMod 7)), ∃ v, ∀ x, f x = u * x + v) ∧
      Nat.card H = 21 ∧ ¬ ∀ a b : H, a * b = b * a := by
  refine ⟨fun G _ _ h hna => classes21 G h hna, affGroup, ?_, ?_, ?_⟩
  · intro f
    constructor
    · rintro ⟨⟨k, v⟩, rfl⟩
      refine ⟨2 ^ k.val, ?_, v, fun x => rfl⟩
      revert k; decide
    · rintro ⟨u, hu, v, h⟩
      have : ∀ u ∈ ({1, 2, 4} : Finset (ZMod 7)), ∃ k : Fin 3, 2 ^ k.val = u := by decide
      obtain ⟨k, hk⟩ := this u hu
      refine ⟨(k, v), ?_⟩
      ext x
      change 2 ^ k.val * x + v = f x
      rw [hk, h]
  · have hinj : Function.Injective fun p : Fin 3 × ZMod 7 => aff p.1 p.2 := by
      rintro ⟨k, v⟩ ⟨l, w⟩ h
      have h0 := Equiv.congr_fun h 0
      have h1 := Equiv.congr_fun h 1
      change 2 ^ k.val * 0 + v = 2 ^ l.val * 0 + w at h0
      change 2 ^ k.val * 1 + v = 2 ^ l.val * 1 + w at h1
      simp only [mul_zero, zero_add, mul_one] at h0 h1
      subst h0
      have h2 := add_right_cancel h1
      have key : ∀ k l : Fin 3, (2 : ZMod 7) ^ k.val = 2 ^ l.val → k = l := by decide
      rw [key k l h2]
    change Nat.card (Set.range fun p : Fin 3 × ZMod 7 => aff p.1 p.2) = 21
    rw [Nat.card_range_of_injective hinj, Nat.card_prod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, ZMod.card]
  · intro h
    have := h ⟨aff 1 0, (1, 0), rfl⟩ ⟨aff 0 1, (0, 1), rfl⟩
    have := Equiv.congr_fun (congrArg Subtype.val this) 0
    change (2 : ZMod 7) ^ 1 * (2 ^ 0 * 0 + 1) + 0 = 2 ^ 0 * (2 ^ 1 * 0 + 0) + 1 at this
    revert this; decide

/-! ### 10: a transitive action has an element without fixed points -/

theorem exists_fixedPointFree (G : Type*) [Group G] [Finite G] (X : Type*) [MulAction G X]
    [MulAction.IsPretransitive G X] [Finite X] (hX : 2 ≤ Nat.card X) :
    (∑ᶠ g : G, Nat.card (MulAction.fixedBy X g)) = Nat.card G ∧
    ∃ g : G, ∀ x : X, g • x ≠ x := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite X
  have : Nonempty X := by
    have : 0 < Nat.card X := by omega
    exact (Nat.card_pos_iff.1 this).1
  have horb : Subsingleton (MulAction.orbitRel.Quotient G X) :=
    (MulAction.pretransitive_iff_subsingleton_quotient G X).1 inferInstance
  have hne : Nonempty (MulAction.orbitRel.Quotient G X) :=
    ⟨Quotient.mk'' (Classical.arbitrary X)⟩
  have : Fintype (MulAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  have h1 : Fintype.card (MulAction.orbitRel.Quotient G X) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨Classical.choice hne, fun y => Subsingleton.elim _ _⟩
  have hB : ∑ g : G, Nat.card (MulAction.fixedBy X g) = Nat.card G := by
    simp only [Nat.card_eq_fintype_card]
    rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group, h1, one_mul]
  refine ⟨by rw [finsum_eq_sum_of_fintype, hB], ?_⟩
  by_contra hc
  push Not at hc
  have hpos : ∀ g : G, 1 ≤ Nat.card (MulAction.fixedBy X g) := by
    intro g
    obtain ⟨x, hx⟩ := hc g
    have : Nonempty (MulAction.fixedBy X g) := ⟨⟨x, hx⟩⟩
    exact Nat.card_pos
  have hone : Nat.card (MulAction.fixedBy X (1 : G)) = Nat.card X := by
    apply Nat.card_congr
    exact Equiv.subtypeUnivEquiv fun x => one_smul G x
  have : ∑ g : G, 1 < ∑ g : G, Nat.card (MulAction.fixedBy X g) :=
    Finset.sum_lt_sum (fun g _ => hpos g) ⟨1, Finset.mem_univ _, by omega⟩
  rw [hB, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Nat.card_eq_fintype_card] at this
  exact lt_irrefl _ this

/-- The unit sphere of space. -/
def Sphere : Set (Fin 3 → ℝ) := {v | v ⬝ᵥ v = 1}

noncomputable def hh (a : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := 1 - (2 / (a ⬝ᵥ a)) • vecMulVec a a

lemma hh_mulVec (a v : Fin 3 → ℝ) : hh a *ᵥ v = v - (2 / (a ⬝ᵥ a) * (a ⬝ᵥ v)) • a := by
  rw [hh, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

lemma hh_transpose (a : Fin 3 → ℝ) : (hh a)ᵀ = hh a := by
  rw [hh, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

lemma hh_mul_self (a : Fin 3 → ℝ) (ha : a ⬝ᵥ a ≠ 0) : hh a * hh a = 1 := by
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, one_mulVec, hh_mulVec a (hh a *ᵥ _), hh_mulVec]
  set v : Fin 3 → ℝ := Pi.single i 1
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have : 2 / (a ⬝ᵥ a) * (a ⬝ᵥ a) = 2 := div_mul_cancel₀ _ ha
  have e : a ⬝ᵥ v - 2 / (a ⬝ᵥ a) * (a ⬝ᵥ v) * (a ⬝ᵥ a) = -(a ⬝ᵥ v) := by
    rw [mul_right_comm, this]; ring
  rw [e, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

lemma hh_det (a : Fin 3 → ℝ) (ha : a ⬝ᵥ a ≠ 0) : (hh a).det = -1 := by
  have e : hh a = 1 + replicateCol Unit a * replicateRow Unit (-(2 / (a ⬝ᵥ a)) • a) := by
    rw [← vecMulVec_eq, hh, vecMulVec_smul, neg_smul, sub_eq_add_neg]
  rw [e, det_one_add_replicateCol_mul_replicateRow, smul_dotProduct, smul_eq_mul, neg_mul,
    div_mul_cancel₀ _ ha]
  norm_num

lemma so3_mem (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A ∈ specialOrthogonalGroup (Fin 3) ℝ ↔ Aᵀ * A = 1 ∧ A.det = 1 := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']

lemma so3_transitive (u w : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ w = 1) :
    ∃ A ∈ specialOrthogonalGroup (Fin 3) ℝ, A *ᵥ u = w := by
  by_cases h : u = w
  · exact ⟨1, one_mem _, by rw [one_mulVec, h]⟩
  have ha : (u - w) ⬝ᵥ (u - w) ≠ 0 := by
    rw [Ne, dotProduct_self_eq_zero, sub_eq_zero]; exact h
  obtain ⟨b, hb, hbw⟩ : ∃ b : Fin 3 → ℝ, b ⬝ᵥ b ≠ 0 ∧ b ⬝ᵥ w = 0 := by
    by_cases h0 : w 0 = 0 ∧ w 1 = 0
    · refine ⟨![1, 0, 0], ?_, ?_⟩
      · simp [dotProduct, Fin.sum_univ_three]
      · simp [dotProduct, Fin.sum_univ_three, h0.1]
    · refine ⟨![w 1, -w 0, 0], ?_, ?_⟩
      · rw [Ne, dotProduct_self_eq_zero]
        intro hz
        have z0 := congrFun hz 0
        have z1 := congrFun hz 1
        simp at z0 z1
        exact h0 ⟨z1, z0⟩
      · simp [dotProduct, Fin.sum_univ_three]; ring
  have h1 : hh (u - w) *ᵥ u = w := by
    rw [hh_mulVec]
    have e : (u - w) ⬝ᵥ (u - w) = 2 * ((u - w) ⬝ᵥ u) := by
      simp only [sub_dotProduct, dotProduct_sub, hu, hw, dotProduct_comm w u]; ring
    have : 2 / ((u - w) ⬝ᵥ (u - w)) * ((u - w) ⬝ᵥ u) = 1 := by
      rw [div_mul_eq_mul_div, ← e, div_self ha]
    rw [this, one_smul, sub_sub_cancel]
  refine ⟨hh b * hh (u - w), (so3_mem _).2 ⟨?_, ?_⟩, ?_⟩
  · rw [transpose_mul, hh_transpose, hh_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (hh b), hh_mul_self b hb, Matrix.one_mul, hh_mul_self _ ha]
  · rw [det_mul, hh_det b hb, hh_det _ ha]; norm_num
  · rw [← mulVec_mulVec, h1, hh_mulVec, hbw, mul_zero, zero_smul, sub_zero]

lemma so3_fixes (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ v ∈ Sphere, A *ᵥ v = v ∧ A *ᵥ (-v) = -v ∧ v ≠ -v := by
  obtain ⟨ho, hd⟩ := (so3_mem A).1 hA
  have ho' : A * Aᵀ = 1 := mul_eq_one_comm.1 ho
  have h0 : (A - 1).det = 0 := by
    have e : A - 1 = A * (1 - A)ᵀ := by
      rw [transpose_sub, transpose_one, Matrix.mul_sub, Matrix.mul_one, ho']
    have : (A - 1).det = -(A - 1).det := by
      conv_lhs => rw [e, det_mul, hd, one_mul, det_transpose, ← neg_sub, det_neg]
      simp [Fintype.card_fin, pow_succ]
    linarith
  obtain ⟨v, hv, hz⟩ := exists_mulVec_eq_zero_iff.2 h0
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hz
  have hpos : 0 < v ⬝ᵥ v := by
    refine lt_of_le_of_ne ?_ (Ne.symm ?_)
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    · rwa [Ne, dotProduct_self_eq_zero]
  set c := (Real.sqrt (v ⬝ᵥ v))⁻¹ with hc
  have hS : (c • v) ⬝ᵥ (c • v) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc,
      ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  refine ⟨c • v, hS, by rw [mulVec_smul, hz], by rw [mulVec_neg, mulVec_smul, hz], ?_⟩
  intro h
  have h2 : c • v = 0 := by
    funext i
    have := congrFun h i
    simp only [Pi.neg_apply] at this
    change (c • v) i = 0
    linarith
  rw [h2, zero_dotProduct] at hS
  exact zero_ne_one hS

lemma sphere_infinite : Sphere.Infinite := by
  have hinj : Set.InjOn (fun t : ℝ => ![Real.cos t, Real.sin t, 0]) (Set.Icc 0 Real.pi) := by
    intro s hs t ht h
    exact Real.injOn_cos hs ht (by simpa using congrFun h 0)
  refine ((Set.Icc_infinite Real.pi_pos).image hinj).mono ?_
  rintro _ ⟨t, _, rfl⟩
  have := Real.sin_sq_add_cos_sq t
  simp only [Sphere, Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_three, cons_val_zero,
    cons_val_one, cons_val_two, tail_cons, head_cons]
  nlinarith

/-- x.tech.count-two-ways.10.solution -/
theorem transitiveHasFixedPointFree :
    (∀ (G : Type*) [Group G] [Finite G] (X : Type*) [MulAction G X]
      [MulAction.IsPretransitive G X] [Finite X], 2 ≤ Nat.card X →
      (∑ᶠ g : G, Nat.card (MulAction.fixedBy X g)) = Nat.card G ∧
      ∃ g : G, ∀ x : X, g • x ≠ x) ∧
    (∀ (G : Type*) [Group G] [Finite G] (X : Type*) [MulAction G X]
      [MulAction.IsPretransitive G X] (x : X),
      Finite X ∧ Nat.card X = (MulAction.stabilizer G x).index ∧
        (MulAction.stabilizer G x).index ≤ Nat.card G) ∧
    (∀ (G : Type*) [Group G] (X : Type*) [MulAction G X]
      [MulAction.IsPretransitive G X] [Finite X], 2 ≤ Nat.card X →
      ∃ g : G, ∀ x : X, g • x ≠ x) ∧
    (Sphere.Infinite ∧
      (specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)).Infinite ∧
      (∀ A ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ v ∈ Sphere, A *ᵥ v ∈ Sphere) ∧
      (∀ u ∈ Sphere, ∀ w ∈ Sphere, ∃ A ∈ specialOrthogonalGroup (Fin 3) ℝ, A *ᵥ u = w) ∧
      ∀ A ∈ specialOrthogonalGroup (Fin 3) ℝ,
        ∃ v ∈ Sphere, A *ᵥ v = v ∧ A *ᵥ (-v) = -v ∧ v ≠ -v) := by
  refine ⟨fun G _ _ X _ _ _ h => exists_fixedPointFree G X h, ?_, ?_, sphere_infinite, ?_, ?_,
    fun u hu w hw => so3_transitive u w hu hw, so3_fixes⟩
  · intro G _ _ X _ _ x
    have : Finite X := Finite.of_surjective (fun g : G => g • x)
      (fun y => MulAction.exists_smul_eq G x y)
    refine ⟨this, (MulAction.index_stabilizer_of_transitive G x).symm,
      Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card _)⟩
  · intro G _ X _ _ _ h
    let f := MulAction.toPermHom G X
    have : MulAction.IsPretransitive f.range X := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
      exact ⟨⟨f g, g, rfl⟩, hg⟩
    obtain ⟨⟨_, g, rfl⟩, hg⟩ := (exists_fixedPointFree f.range X h).2
    exact ⟨g, hg⟩
  · intro hfin
    obtain ⟨u, hu⟩ := sphere_infinite.nonempty
    refine sphere_infinite ((hfin.image fun A => A *ᵥ u).subset fun w hw => ?_)
    exact so3_transitive u w hu hw
  · intro A hA v hv
    obtain ⟨ho, _⟩ := (so3_mem A).1 hA
    change (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = 1
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ho, one_mulVec]
    exact hv

/-! ### 11: colourings of the corners of a square -/

/-- The quarter-turn powers `i ↦ i + k` of the corners, numbered in cyclic order. -/
def rot (k : Fin 4) : Fin 4 → Fin 4 := fun i => i + k
/-- The reflections `i ↦ k - i`: diagonal for `k = 0, 2`, through side midpoints for `k = 1, 3`. -/
def refl4 (k : Fin 4) : Fin 4 → Fin 4 := fun i => k - i

def dih : Finset (Fin 4 → Fin 4) := Finset.univ.image rot ∪ Finset.univ.image refl4

def fixCount (g : Fin 4 → Fin 4) : ℕ := (Finset.univ.filter fun c : Fin 4 → Bool => c ∘ g = c).card

def orb (c : Fin 4 → Bool) : Finset (Fin 4 → Bool) := dih.image fun g => c ∘ g

def reps : List (Fin 4 → Bool) :=
  [![false, false, false, false], ![true, false, false, false], ![true, true, false, false],
    ![true, false, true, false], ![true, true, true, false], ![true, true, true, true]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- x.tech.count-two-ways.11.solution -/
theorem squareColourings :
    dih.card = 8 ∧
    (∀ σ : Perm (Fin 4), (⇑σ ∈ dih) ↔ ∀ i, σ (i + 1) = σ i + 1 ∨ σ (i + 1) = σ i - 1) ∧
    (∀ g ∈ dih, Function.Bijective g) ∧
    fixCount (rot 0) = 16 ∧ fixCount (rot 1) = 2 ∧ fixCount (rot 3) = 2 ∧ fixCount (rot 2) = 4 ∧
    fixCount (refl4 0) = 8 ∧ fixCount (refl4 2) = 8 ∧
    fixCount (refl4 1) = 4 ∧ fixCount (refl4 3) = 4 ∧
    (∀ c : Fin 4 → Bool, c ∘ refl4 0 = c ↔ c 1 = c 3) ∧
    (∀ c : Fin 4 → Bool, c ∘ refl4 2 = c ↔ c 0 = c 2) ∧
    ∑ g ∈ dih, fixCount g = 48 ∧
    (Finset.univ.image orb).card = 6 ∧ 48 / 8 = 6 ∧
    (Finset.univ.image orb).card * dih.card = ∑ g ∈ dih, fixCount g ∧
    (∀ c, ∃ r ∈ reps, c ∈ orb r) ∧ reps.Pairwise (fun r s => orb r ≠ orb s) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by norm_num,
    by decide, by decide, by decide⟩

/-! ### 12: the index is multiplicative -/

/-- x.tech.count-two-ways.12.solution -/
theorem indexTower {G : Type*} [Group G] (K H : Subgroup G) (hle : K ≤ H) (m n : ℕ)
    (hm : H.index = m) (hn : K.relIndex H = n) (hm0 : m ≠ 0) (hn0 : n ≠ 0) :
    K.index = m * n ∧ K.index ≠ 0 ∧
    (∀ g : G, Subgroup.quotientMapOfLE hle (g : G ⧸ K) = (g : G ⧸ H)) ∧
    ∀ g : G, Nat.card {q : G ⧸ K // Subgroup.quotientMapOfLE hle q = (g : G ⧸ H)} = n := by
  have h : K.index = m * n := by
    rw [← Subgroup.relIndex_mul_index hle, hm, hn, mul_comm]
  refine ⟨h, h ▸ mul_ne_zero hm0 hn0, fun g => rfl, fun g => ?_⟩
  rw [← hn]
  symm
  change Nat.card (H ⧸ K.subgroupOf H) = _
  have wd : ∀ a b : H, QuotientGroup.leftRel (K.subgroupOf H) a b ↔
      ((g * a : G) : G ⧸ K) = ((g * b : G) : G ⧸ K) := by
    intro a b
    rw [QuotientGroup.leftRel_apply, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simp [mul_assoc]
  have hin : ∀ a : H, Subgroup.quotientMapOfLE hle ((g * a : G) : G ⧸ K) = (g : G ⧸ H) := by
    intro a
    change ((g * a : G) : G ⧸ H) = (g : G ⧸ H)
    exact QuotientGroup.mk_mul_of_mem g a.2
  let f : H ⧸ K.subgroupOf H →
      {q : G ⧸ K // Subgroup.quotientMapOfLE hle q = (g : G ⧸ H)} :=
    Quotient.lift (fun a : H => ⟨((g * a : G) : G ⧸ K), hin a⟩)
      (fun a b hab => Subtype.ext ((wd a b).1 hab))
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b => exact Quotient.sound ((wd a b).2 (congrArg Subtype.val hxy))
  · rintro ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with
    | H x =>
      change (x : G ⧸ H) = (g : G ⧸ H) at hq
      have hx : g⁻¹ * x ∈ H := QuotientGroup.eq.1 hq.symm
      refine ⟨Quotient.mk'' ⟨g⁻¹ * x, hx⟩, Subtype.ext ?_⟩
      change ((g * (g⁻¹ * x) : G) : G ⧸ K) = (x : G ⧸ K)
      rw [mul_inv_cancel_left]

end Arche.Lessons.Sol.L8.B64
