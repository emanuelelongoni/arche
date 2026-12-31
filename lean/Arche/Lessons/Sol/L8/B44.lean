import Mathlib
import Arche.Lessons.Astra.AbelianSmithNormalForm1.Corner
import Arche.Lessons.Astra.AbelianSmithNormalForm1.Diagonal
import Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Polyhedral

/-!
Worked solutions of exercises 12 to 15 on abelianising and 1 to 4 on the modular law.
-/

namespace Arche.Lessons.Sol.L8.B44

open Equiv Matrix
open Arche.Lessons.Next.N2Obey

/-! ### A factorisation passes to an intermediate subgroup -/

section Factor
variable {G : Type*} [Group G]

/-- If `H ≤ L` and every element of `L` is `h k` with `h ∈ H`, `k ∈ K`, then
`|L| |H ∩ K| = |H| |K ∩ L|`. -/
lemma card_factor (H K L : Subgroup G) (hHL : H ≤ L)
    (h : ∀ l ∈ L, ∃ a ∈ H, ∃ k ∈ K, l = a * k) :
    Nat.card L * Nat.card (H ⊓ K : Subgroup G) = Nat.card H * Nat.card (K ⊓ L : Subgroup G) := by
  have key (M : Subgroup G) : Nat.card (K ⊓ M : Subgroup G) * K.relIndex M = Nat.card M := by
    have e : Nat.card (K.subgroupOf M) = Nat.card (K ⊓ M : Subgroup G) := by
      rw [← Subgroup.inf_subgroupOf_right]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
    rw [← e]
    exact (K.subgroupOf M).card_mul_index
  have rel : K.relIndex H = K.relIndex L := by
    refine Nat.card_congr (Equiv.ofBijective (Subgroup.quotientSubgroupOfEmbeddingOfLE K hHL)
      ⟨(Subgroup.quotientSubgroupOfEmbeddingOfLE K hHL).injective, ?_⟩)
    intro q
    obtain ⟨⟨l, hl⟩, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨a, ha, k, hk, e⟩ := h l hl
    refine ⟨QuotientGroup.mk ⟨a, ha⟩, ?_⟩
    change QuotientGroup.mk (⟨a, hHL ha⟩ : L) = QuotientGroup.mk (⟨l, hl⟩ : L)
    apply QuotientGroup.eq.mpr
    change a⁻¹ * l ∈ K
    rw [e, inv_mul_cancel_left]
    exact hk
  have h1 := key H
  have h2 := key L
  rw [inf_comm] at h1
  rw [← h1, ← h2, rel]
  ring
end Factor

/-! ### The dihedral group of order 8 inside `S₄` -/

/-- The permutations of `Fin 4` that keep the pairs `{0,2}`, `{1,3}`. -/
def E : Subgroup (Perm (Fin 4)) where
  carrier := {σ | ∀ i : Fin 4, σ (i + 2) = σ i + 2}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb i
    simp only [Perm.mul_apply]
    rw [hb, ha]
  inv_mem' := by
    intro a ha i
    apply a.injective
    rw [ha]
    simp

instance : DecidablePred (· ∈ E) := fun σ =>
  inferInstanceAs (Decidable (∀ i : Fin 4, σ (i + 2) = σ i + 2))

lemma card_E : Nat.card E = 8 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- `(1 2 3 4)` -/
def c4 : Perm (Fin 4) := finRotate 4
/-- `(1 3)` -/
def t13 : Perm (Fin 4) := Equiv.swap 0 2

lemma closure_eq_E : Subgroup.closure {c4, t13} = E := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · show ∀ i : Fin 4, c4 (i + 2) = c4 i + 2
      decide
    · show ∀ i : Fin 4, t13 (i + 2) = t13 i + 2
      decide
  · intro σ hσ
    have h : ∀ σ : Perm (Fin 4), σ ∈ E → σ = 1 ∨ σ = c4 ∨ σ = c4 * c4 ∨ σ = c4 * c4 * c4 ∨
        σ = t13 ∨ σ = c4 * t13 ∨ σ = c4 * c4 * t13 ∨ σ = c4 * c4 * c4 * t13 := by decide
    have hc : c4 ∈ Subgroup.closure {c4, t13} := Subgroup.subset_closure (by simp)
    have ht : t13 ∈ Subgroup.closure {c4, t13} := Subgroup.subset_closure (by simp)
    rcases h σ hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact one_mem _
        | exact hc
        | exact ht
        | exact mul_mem hc hc
        | exact mul_mem (mul_mem hc hc) hc
        | exact mul_mem hc ht
        | exact mul_mem (mul_mem hc hc) ht
        | exact mul_mem (mul_mem (mul_mem hc hc) hc) ht

/-! ### Dedekind, exercise 1 -/

lemma dedekind_one_general (G : Type*) [Group G] (H K L : Subgroup G) (hG : Nat.card G = 72)
    (hH : Nat.card H = 8) (hK : Nat.card K = 18) (hf : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
    (hL : Nat.card L = 24) (hHL : H ≤ L) :
    Nat.card (H ⊓ K : Subgroup G) = 2 ∧ Nat.card (K ⊓ L : Subgroup G) = 6 := by
  have a := card_factor H K ⊤ le_top (fun l _ => hf l)
  rw [Subgroup.card_top, hG, hH, inf_top_eq, hK] at a
  have i : Nat.card (H ⊓ K : Subgroup G) = 2 := by omega
  have b := card_factor H K L hHL (fun l _ => hf l)
  rw [hL, hH, i] at b
  exact ⟨i, by omega⟩

/-- `x.tech.apply-dedekind-modular-law.01.solution` -/
theorem dedekind_one :
    (∀ (G : Type*) [Group G] (H K L : Subgroup G), Nat.card G = 72 → Nat.card H = 8 →
      Nat.card K = 18 → (∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) → Nat.card L = 24 → H ≤ L →
      Nat.card (H ⊓ K : Subgroup G) = 2 ∧ Nat.card (K ⊓ L : Subgroup G) = 6) ∧
    (∃ H K L : Subgroup (Multiplicative (ZMod 3) × Perm (Fin 4)),
      H = Subgroup.prod ⊥ (Subgroup.closure {c4, t13}) ∧
      K = Subgroup.prod ⊤ (MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4)) ∧
      L = Subgroup.prod ⊤ (Subgroup.closure {c4, t13}) ∧
      Nat.card (Multiplicative (ZMod 3) × Perm (Fin 4)) = 72 ∧ Nat.card H = 8 ∧ Nat.card K = 18 ∧
      (∀ g, ∃ h ∈ H, ∃ k ∈ K, g = h * k) ∧ Nat.card L = 24 ∧ H ≤ L ∧
      Nat.card (H ⊓ K : Subgroup _) = 2 ∧ Nat.card (K ⊓ L : Subgroup _) = 6) := by
  refine ⟨fun G _ H K L => dedekind_one_general G H K L, _, _, _, rfl, rfl, rfl, ?_⟩
  rw [closure_eq_E]
  have cprod (A : Subgroup (Multiplicative (ZMod 3))) (B : Subgroup (Perm (Fin 4))) :
      Nat.card (A.prod B) = Nat.card A * Nat.card B := by
    rw [Nat.card_congr (Subgroup.prodEquiv A B).toEquiv, Nat.card_prod]
  have c3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have hG : Nat.card (Multiplicative (ZMod 3) × Perm (Fin 4)) = 72 := by
    rw [Nat.card_prod, c3, Nat.card_perm, Nat.card_fin]; decide
  have hT : Nat.card (MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4)) = 6 := by
    change Nat.card {σ : Perm (Fin 4) // σ 3 = 3} = 6
    rw [Nat.card_eq_fintype_card]; decide
  have hH : Nat.card (Subgroup.prod (⊥ : Subgroup (Multiplicative (ZMod 3))) E) = 8 := by
    rw [cprod, Subgroup.card_bot, card_E]
  have hK : Nat.card (Subgroup.prod (⊤ : Subgroup (Multiplicative (ZMod 3)))
      (MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4))) = 18 := by
    rw [cprod, Subgroup.card_top, c3, hT]
  have hL : Nat.card (Subgroup.prod (⊤ : Subgroup (Multiplicative (ZMod 3))) E) = 24 := by
    rw [cprod, Subgroup.card_top, c3, card_E]
  have hf : ∀ g : Multiplicative (ZMod 3) × Perm (Fin 4),
      ∃ h ∈ Subgroup.prod (⊥ : Subgroup (Multiplicative (ZMod 3))) E,
      ∃ k ∈ Subgroup.prod (⊤ : Subgroup (Multiplicative (ZMod 3)))
        (MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4)), g = h * k := by
    rintro ⟨z, σ⟩
    have key : ∀ σ : Perm (Fin 4), ∃ d : Perm (Fin 4), d ∈ E ∧ (d⁻¹ * σ) 3 = 3 := by decide
    obtain ⟨d, hd, e⟩ := key σ
    refine ⟨(1, d), ⟨one_mem _, hd⟩, (z, d⁻¹ * σ), ⟨Subgroup.mem_top _, e⟩, ?_⟩
    simp
  have hle : Subgroup.prod (⊥ : Subgroup (Multiplicative (ZMod 3))) E ≤ Subgroup.prod ⊤ E :=
    Subgroup.prod_mono bot_le le_rfl
  exact ⟨hG, hH, hK, hf, hL, hle, dedekind_one_general _ _ _ _ hG hH hK hf hL hle⟩

/-! ### Dedekind, exercise 2 -/

/-- In `C₄ × C₂` the subgroup generated by the square of the generator of `C₄` has no
complement. -/
lemma no_complement_of_sq {G : Type*} [CommGroup G] (x : G) (M : Subgroup G)
    (hM : ∀ m, m ∈ M ↔ m = 1 ∨ m = x ^ 2) (h2 : x ^ 2 ≠ 1) (h4 : x ^ 4 = 1) :
    ¬ ∃ C : Subgroup G, M ⊓ C = ⊥ ∧ ∀ g : G, ∃ m ∈ M, ∃ c ∈ C, g = m * c := by
  rintro ⟨C, hi, hf⟩
  obtain ⟨m, hm, c, hc, e⟩ := hf x
  have m2 : m ^ 2 = 1 := by
    rcases (hM m).mp hm with rfl | rfl
    · simp
    · rw [← pow_mul]; exact h4
  have c2 : c ^ 2 = x ^ 2 := by
    rw [e, mul_pow, m2, one_mul]
  have : x ^ 2 ∈ M ⊓ C := ⟨(hM _).mpr (Or.inr rfl), c2 ▸ pow_mem hc 2⟩
  rw [hi] at this
  exact h2 this

/-- `x.tech.apply-dedekind-modular-law.02.solution` -/
theorem dedekind_two :
    (∀ (G : Type*) [Group G] (N H : Subgroup G) [N.Normal], N ⊓ H = ⊥ →
      (∀ g : G, ∃ n ∈ N, ∃ h ∈ H, g = n * h) → ∀ L : Subgroup G,
      (N ≤ L → N ⊓ (H ⊓ L) = ⊥ ∧ ∀ l ∈ L, ∃ n ∈ N, ∃ c ∈ H ⊓ L, l = n * c) ∧
      (H ≤ L → ((N ⊓ L).subgroupOf L).Normal ∧ (N ⊓ L) ⊓ H = ⊥ ∧
        ∀ l ∈ L, ∃ n ∈ N ⊓ L, ∃ h ∈ H, l = n * h)) ∧
    (∃ N H M : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)),
      N.Normal ∧ N ⊓ H = ⊥ ∧ (∀ g, ∃ n ∈ N, ∃ h ∈ H, g = n * h) ∧ M.Normal ∧ M ≤ N ∧
      ¬ ∃ C : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)),
        M ⊓ C = ⊥ ∧ ∀ g, ∃ m ∈ M, ∃ c ∈ C, g = m * c) ∧
    (∃ M : Subgroup (Multiplicative (ZMod 4)), M.Normal ∧ M ≤ ⊤ ∧
      (⊤ : Subgroup (Multiplicative (ZMod 4))) ⊓ ⊥ = ⊥ ∧
      (∀ g : Multiplicative (ZMod 4), ∃ n ∈ (⊤ : Subgroup (Multiplicative (ZMod 4))),
        ∃ h ∈ (⊥ : Subgroup (Multiplicative (ZMod 4))), g = n * h) ∧
      Nat.card M = 2 ∧ (∀ M' : Subgroup (Multiplicative (ZMod 4)), Nat.card M' = 2 → M' = M) ∧
      ¬ ∃ C : Subgroup (Multiplicative (ZMod 4)), M ⊓ C = ⊥ ∧ ∀ g, ∃ m ∈ M, ∃ c ∈ C, g = m * c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ N H _ hi hf L
    constructor
    · intro hNL
      refine ⟨le_bot_iff.mp ((inf_le_inf_left N inf_le_left).trans hi.le), fun l hl => ?_⟩
      obtain ⟨n, hn, h, hh, e⟩ := hf l
      refine ⟨n, hn, h, ⟨hh, ?_⟩, e⟩
      have : h = n⁻¹ * l := by rw [e, inv_mul_cancel_left]
      rw [this]
      exact L.mul_mem (L.inv_mem (hNL hn)) hl
    · intro hHL
      refine ⟨?_, le_bot_iff.mp ((inf_le_inf_right H inf_le_left).trans hi.le), fun l hl => ?_⟩
      · rw [Subgroup.inf_subgroupOf_right]
        infer_instance
      · obtain ⟨n, hn, h, hh, e⟩ := hf l
        refine ⟨n, ⟨hn, ?_⟩, h, hh, e⟩
        have : n = l * h⁻¹ := by rw [e, mul_inv_cancel_right]
        rw [this]
        exact L.mul_mem hl (L.inv_mem (hHL hh))
  · let x : Multiplicative (ZMod 4) × Multiplicative (ZMod 2) := (Multiplicative.ofAdd 1, 1)
    let M : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) :=
      { carrier := {m | m = 1 ∨ m = x ^ 2}
        one_mem' := Or.inl rfl
        mul_mem' := by
          have : x ^ 2 * x ^ 2 = 1 := by decide
          rintro a b (rfl | rfl) (rfl | rfl) <;> simp [this]
        inv_mem' := by
          have : (x ^ 2)⁻¹ = x ^ 2 := by decide
          rintro a (rfl | rfl) <;> simp [this] }
    refine ⟨Subgroup.prod ⊤ ⊥, Subgroup.prod ⊥ ⊤, M, inferInstance, ?_, ?_, inferInstance, ?_, ?_⟩
    · rw [eq_bot_iff]
      rintro ⟨a, b⟩ ⟨⟨-, hb⟩, ⟨ha, -⟩⟩
      exact Subgroup.mem_bot.mpr (Prod.ext (Subgroup.mem_bot.mp ha) (Subgroup.mem_bot.mp hb))
    · rintro ⟨a, b⟩
      exact ⟨(a, 1), ⟨Subgroup.mem_top _, one_mem _⟩, (1, b), ⟨one_mem _, Subgroup.mem_top _⟩, by simp⟩
    · rintro m (rfl | rfl)
      · exact one_mem _
      · exact pow_mem (show x ∈ Subgroup.prod ⊤ ⊥ from ⟨Subgroup.mem_top _, one_mem _⟩) 2
    · exact no_complement_of_sq x M (fun _ => Iff.rfl) (by decide) (by decide)
  · let x : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
    let M : Subgroup (Multiplicative (ZMod 4)) :=
      { carrier := {m | m = 1 ∨ m = x ^ 2}
        one_mem' := Or.inl rfl
        mul_mem' := by
          have : x ^ 2 * x ^ 2 = 1 := by decide
          rintro a b (rfl | rfl) (rfl | rfl) <;> simp [this]
        inv_mem' := by
          have : (x ^ 2)⁻¹ = x ^ 2 := by decide
          rintro a (rfl | rfl) <;> simp [this] }
    have card2 : Nat.card M = 2 := by
      change Nat.card ({1, x ^ 2} : Set (Multiplicative (ZMod 4))) = 2
      rw [Nat.card_coe_set_eq]
      exact Set.ncard_pair (by decide)
    refine ⟨M, inferInstance, le_top, by simp, fun g => ⟨g, Subgroup.mem_top _, 1, one_mem _, by simp⟩,
      card2, ?_, no_complement_of_sq x M (fun _ => Iff.rfl) (by decide) (by decide)⟩
    intro M' h'
    have sub : M' ≤ M := by
      intro m hm
      have h1 : (⟨m, hm⟩ : M') ^ 2 = 1 := by rw [← h']; exact pow_card_eq_one'
      have h2 : m ^ 2 = 1 := by simpa using congrArg Subtype.val h1
      have : ∀ m : Multiplicative (ZMod 4), m ^ 2 = 1 → m = 1 ∨ m = x ^ 2 := by decide
      exact this m h2
    exact Subgroup.eq_of_le_of_card_ge sub (by rw [card2, h'])

/-! ### Dedekind, exercise 3 -/

/-- `x.tech.apply-dedekind-modular-law.03.solution` -/
theorem dedekind_three (G : Type*) [Group G] (hG : Nat.card G = 105) (N H : Subgroup G)
    [N.Normal] (hN : Nat.card N = 5) (hH : Nat.card H = 21) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 7 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have p7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := H) 7 (by rw [hH]; decide)
  let P : Subgroup G := Subgroup.zpowers (y : G)
  have oy : orderOf (y : G) = 7 := by rw [Subgroup.orderOf_coe, hy]
  have cP : Nat.card P = 7 := by rw [Nat.card_zpowers, oy]
  have pP : IsPGroup 7 P := IsPGroup.of_card (n := 1) (by rw [cP, pow_one])
  obtain ⟨Q, hQ⟩ := pP.exists_le_sylow
  have cQ : Nat.card Q = 7 := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp Q.isPGroup
    have d : 7 ^ k ∣ 105 := by
      rw [← hk, ← hG]; exact (Q : Subgroup G).card_subgroup_dvd_card
    have k2 : k < 2 := by
      by_contra h
      have := (pow_dvd_pow 7 (not_lt.mp h)).trans d
      omega
    have le := Subgroup.card_le_of_le hQ
    change Nat.card P ≤ Nat.card Q at le
    rw [cP, hk] at le
    interval_cases k
    · simp at le
    · simpa using hk
  have eQ : (Q : Subgroup G) = P := (Subgroup.eq_of_le_of_card_ge hQ (cQ.trans cP.symm).le).symm
  have central : N ≤ Subgroup.normalizer (P : Set G) := by
    have conj : MulAut.conjNormal (H := N) (y : G) = 1 := by
      have d1 : orderOf (MulAut.conjNormal (H := N) (y : G)) ∣ 7 :=
        oy ▸ orderOf_map_dvd _ _
      have c5 : IsCyclic N := isCyclic_of_prime_card (p := 5) (hp := ⟨by norm_num⟩) hN
      have d2 : orderOf (MulAut.conjNormal (H := N) (y : G)) ∣ 4 := by
        have := orderOf_dvd_natCard (MulAut.conjNormal (H := N) (y : G))
        rwa [IsCyclic.card_mulAut, hN, show Nat.totient 5 = 4 by decide] at this
      have := Nat.dvd_gcd d1 d2
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp this)
    intro n hn
    have c : (y : G) * n * (y : G)⁻¹ = n := by
      have := DFunLike.congr_fun conj ⟨n, hn⟩
      simpa using congrArg Subtype.val this
    have comm : Commute n (y : G) := by
      have := mul_inv_eq_iff_eq_mul.mp c
      exact this.symm
    have fix : ∀ z ∈ P, n * z * n⁻¹ = z := by
      intro z hz
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      rw [(comm.zpow_right k).eq, mul_inv_cancel_right]
    rw [Subgroup.mem_normalizer_iff]
    intro z
    constructor
    · intro hz; rwa [fix z hz]
    · intro hz
      have e := fix _ hz
      have : n * z * n⁻¹ = z := mul_left_cancel (mul_right_cancel e)
      rwa [this] at hz
  have dvd35 : 35 ∣ Nat.card (Subgroup.normalizer (P : Set G)) := by
    have a := Subgroup.card_dvd_of_le central
    have b := Subgroup.card_dvd_of_le (Subgroup.le_normalizer (H := P))
    rw [hN] at a
    rw [cP] at b
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 5 7 by decide) a b
  have idx : (Subgroup.normalizer (P : Set G)).index ∣ 3 := by
    obtain ⟨k, hk⟩ := dvd35
    have m := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [hk, hG, mul_assoc] at m
    exact Dvd.intro_left k (by omega)
  have n7 : Nat.card (Sylow 7 G) = (Subgroup.normalizer (P : Set G)).index := by
    rw [Q.card_eq_index_normalizer]
    change (Subgroup.normalizer ((Q : Subgroup G) : Set G)).index = _
    rw [eQ]
  have mod := card_sylow_modEq_one 7 G
  have one : Nat.card (Sylow 7 G) = 1 := by
    rw [← n7] at idx
    have le := Nat.le_of_dvd (by decide) idx
    unfold Nat.ModEq at mod
    interval_cases h : Nat.card (Sylow 7 G) <;> omega
  refine ⟨P, ?_, cP⟩
  rw [← Subgroup.normalizer_eq_top_iff, ← Subgroup.index_eq_one, ← n7, one]

/-! ### Dedekind, exercise 4 -/

/-- `x.tech.apply-dedekind-modular-law.04.solution`, the general claim. -/
lemma orbit_general (G : Type*) [Group G] (X : Type*) [MulAction G X] (hG : Nat.card G = 24)
    (hX : Nat.card X = 8) [MulAction.IsPretransitive G X] (K : Subgroup G) (hK : Nat.card K = 8)
    [MulAction.IsPretransitive K X] (x : X) (L : Subgroup G) (hL : Nat.card L = 12)
    (hs : MulAction.stabilizer G x ≤ L) :
    Nat.card (MulAction.orbit L x) = 4 ∧ Nat.card (K ⊓ L : Subgroup G) = 4 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have os (M : Type _) [Group M] [MulAction M X] :
      Nat.card (MulAction.orbit M x) * Nat.card (MulAction.stabilizer M x) = Nat.card M := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup M x)
  have full (M : Type _) [Group M] [MulAction M X] [MulAction.IsPretransitive M X] :
      Nat.card (MulAction.orbit M x) = 8 := by
    rw [MulAction.orbit_eq_univ, Nat.card_univ, hX]
  have sG : Nat.card (MulAction.stabilizer G x) = 3 := by
    have := os G
    rw [full G, hG] at this
    omega
  have sK : Nat.card (MulAction.stabilizer K x) = 1 := by
    have := os K
    rw [full K, hK] at this
    omega
  have inter : MulAction.stabilizer G x ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    rintro g ⟨g1, g2⟩
    have m : (⟨g, g2⟩ : K) ∈ MulAction.stabilizer K x := g1
    rw [Subgroup.card_eq_one.mp sK, Subgroup.mem_bot] at m
    exact congrArg Subtype.val m
  have sL : Nat.card (MulAction.stabilizer L x) = 3 := by
    rw [← sG]
    exact Nat.card_congr
      { toFun := fun g => ⟨g.1.1, g.2⟩
        invFun := fun g => ⟨⟨g.1, hs g.2⟩, g.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  refine ⟨?_, ?_⟩
  · have := os L
    rw [sL, hL] at this
    omega
  · have f : ∀ l ∈ L, ∃ a ∈ MulAction.stabilizer G x, ∃ k ∈ K, l = a * k := by
      intro l hl
      -- `l⁻¹ = k s`, so `l = s⁻¹ k⁻¹`
      obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K x (l⁻¹ • x)
      have hk' : (k : G) • x = l⁻¹ • x := hk
      refine ⟨l * (k : G), ?_, (k : G)⁻¹, inv_mem k.2, by rw [mul_inv_cancel_right]⟩
      rw [MulAction.mem_stabilizer_iff, mul_smul, hk', smul_inv_smul]
    have b := card_factor _ K L hs f
    rw [inter, Subgroup.card_bot, hL, sG] at b
    omega

/-- `x.tech.apply-dedekind-modular-law.04.solution` -/
theorem dedekind_four :
    (∀ (G : Type*) [Group G] (X : Type*) [MulAction G X], Nat.card G = 24 → Nat.card X = 8 →
      MulAction.IsPretransitive G X → ∀ K : Subgroup G, Nat.card K = 8 →
      MulAction.IsPretransitive K X → ∀ (x : X) (L : Subgroup G), Nat.card L = 12 →
      MulAction.stabilizer G x ≤ L →
      Nat.card (MulAction.orbit L x) = 4 ∧ Nat.card (K ⊓ L : Subgroup G) = 4) ∧
    (∃ (C K L : Subgroup (Perm (Fin 4))) (x : Perm (Fin 4) ⧸ C),
      C = Subgroup.zpowers (Equiv.swap 0 1 * Equiv.swap 1 2) ∧
      K = Subgroup.closure {c4, t13} ∧ L = alternatingGroup (Fin 4) ∧ x = QuotientGroup.mk 1 ∧
      Nat.card (Perm (Fin 4)) = 24 ∧ Nat.card (Perm (Fin 4) ⧸ C) = 8 ∧
      MulAction.IsPretransitive (Perm (Fin 4)) (Perm (Fin 4) ⧸ C) ∧ Nat.card K = 8 ∧
      MulAction.IsPretransitive K (Perm (Fin 4) ⧸ C) ∧ MulAction.stabilizer (Perm (Fin 4)) x = C ∧
      Nat.card L = 12 ∧ C ≤ L ∧ Nat.card (MulAction.orbit L x) = 4 ∧
      MulAction.orbit L x = QuotientGroup.mk '' (L : Set (Perm (Fin 4))) ∧
      Nat.card (K ⊓ L : Subgroup (Perm (Fin 4))) = 4 ∧
      (∀ g ∈ K ⊓ L, g ^ 2 = 1)) := by
  refine ⟨fun G _ X _ hG hX tr K hK trK x L hL hs => by
    exact orbit_general G X hG hX K hK x L hL hs, ?_⟩
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
  rw [closure_eq_E]
  set c : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 with hc
  have oc : orderOf c = 3 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by rw [hc]; decide) (by rw [hc]; decide)
  have cC : Nat.card (Subgroup.zpowers c) = 3 := by rw [Nat.card_zpowers, oc]
  have hG : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hX : Nat.card (Perm (Fin 4) ⧸ Subgroup.zpowers c) = 8 := by
    have := (Subgroup.zpowers c).card_eq_card_quotient_mul_card_subgroup
    rw [hG, cC] at this
    omega
  have hL : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have stab : MulAction.stabilizer (Perm (Fin 4))
      (QuotientGroup.mk 1 : Perm (Fin 4) ⧸ Subgroup.zpowers c) = Subgroup.zpowers c :=
    MulAction.stabilizer_quotient _
  have CL : Subgroup.zpowers c ≤ alternatingGroup (Fin 4) := by
    rw [Subgroup.zpowers_le, Perm.mem_alternatingGroup, hc]; decide
  have trK : MulAction.IsPretransitive E (Perm (Fin 4) ⧸ Subgroup.zpowers c) := by
    let x : Perm (Fin 4) ⧸ Subgroup.zpowers c := QuotientGroup.mk 1
    have sK : MulAction.stabilizer E x = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      have m : (g : Perm (Fin 4)) ∈ Subgroup.zpowers c := stab ▸ (show (g : Perm (Fin 4)) • x = x from hg)
      have co : E ⊓ Subgroup.zpowers c = ⊥ :=
        disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard (by rw [card_E, cC]; decide))
      have : (g : Perm (Fin 4)) ∈ E ⊓ Subgroup.zpowers c := ⟨g.2, m⟩
      rw [co, Subgroup.mem_bot] at this
      exact Subgroup.mem_bot.mpr (Subtype.ext this)
    have o8 : Nat.card (MulAction.orbit E x) = 8 := by
      have := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup E x)
      rwa [Nat.card_prod, sK, Subgroup.card_bot, mul_one, card_E] at this
    have univ : MulAction.orbit E x = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _) _ (Set.toFinite _)
      rw [Set.ncard_univ, hX, ← Nat.card_coe_set_eq, o8]
    constructor
    intro a b
    have ha : a ∈ MulAction.orbit E x := univ ▸ Set.mem_univ a
    have hb : b ∈ MulAction.orbit E x := univ ▸ Set.mem_univ b
    rw [← MulAction.orbit_eq_iff.mpr ha] at hb
    exact hb
  have main := orbit_general (Perm (Fin 4)) (Perm (Fin 4) ⧸ Subgroup.zpowers c) hG hX E card_E
    (QuotientGroup.mk 1) (alternatingGroup (Fin 4)) hL (stab.le.trans CL)
  refine ⟨hG, hX, inferInstance, card_E, trK, stab, hL, CL, main.1, ?_, main.2, ?_⟩
  · ext q
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g.1, g.2, by
        change _ = (g.1 : Perm (Fin 4)) • (QuotientGroup.mk 1 : Perm (Fin 4) ⧸ Subgroup.zpowers c)
        rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]⟩
    · rintro ⟨g, hg, rfl⟩
      refine ⟨⟨g, hg⟩, ?_⟩
      change (g : Perm (Fin 4)) • (QuotientGroup.mk 1 : Perm (Fin 4) ⧸ Subgroup.zpowers c) = _
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  · have : ∀ g : Perm (Fin 4), g ∈ E → Perm.sign g = 1 → g ^ 2 = 1 := by decide
    rintro g ⟨h1, h2⟩
    exact this g h1 (Perm.mem_alternatingGroup.mp h2)

/-! ### Abelianise, exercise 14 -/

lemma sign_regular {G : Type*} [Group G] [Fintype G] [DecidableEq G] (u : G) (d m : ℕ)
    (hu : orderOf u = d) (hd : Even d) (hm : Odd m) (hG : Fintype.card G = d * m) :
    Perm.sign (MulAction.toPermHom G G u) = -1 := by
  set σ := MulAction.toPermHom G G u with hσ
  have oσ : orderOf σ = d := by
    rw [hσ, orderOf_injective _ MulAction.toPerm_injective, hu]
  have pow (k : ℕ) (x : G) (h : (σ ^ k) x = x) : d ∣ k := by
    rw [hσ, ← map_pow] at h
    change u ^ k * x = x at h
    rw [← hu]
    exact orderOf_dvd_of_pow_eq_one (mul_eq_right.mp h)
  have dpos : 0 < d := hu ▸ orderOf_pos u
  have d2 : 2 ≤ d := by
    obtain ⟨k, hk⟩ := hd; omega
  have all : ∀ c ∈ σ.cycleType, c = d := by
    intro c hc
    have cd : c ∣ d := oσ ▸ Perm.dvd_of_mem_cycleType hc
    have c2 := Perm.two_le_of_mem_cycleType hc
    rw [Perm.cycleType_def, Multiset.mem_map] at hc
    obtain ⟨f, hf, fc⟩ := hc
    obtain ⟨cyc, agree⟩ := Perm.mem_cycleFactorsFinset_iff.mp hf
    obtain ⟨x, hx, -⟩ := id cyc
    have mem : ∀ k, (f ^ k) x ∈ f.supportFinset := fun k =>
      Perm.pow_apply_mem_supportFinset.mpr (Perm.mem_supportFinset_iff.mpr hx)
    have same : ∀ k, (σ ^ k) x = (f ^ k) x := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, agree _ (mem k)]
    have fc1 : f ^ c = 1 := by
      have : orderOf f = c := by
        rw [cyc.orderOf]; exact fc
      rw [← this, pow_orderOf_eq_one]
    have : d ∣ c := pow c x (by rw [same, fc1]; rfl)
    exact Nat.dvd_antisymm cd this
  have rep : σ.cycleType = Multiset.replicate σ.cycleType.card d :=
    Multiset.eq_replicate_card.mpr all
  have supp : σ.supportFinset = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rw [Perm.mem_supportFinset_iff]
    intro h
    have := pow 1 x (by rwa [pow_one])
    have := Nat.le_of_dvd one_pos this
    omega
  have sum : σ.cycleType.sum = d * m := by
    rw [Perm.sum_cycleType, supp, Finset.card_univ, hG]
  have cnt : σ.cycleType.card = m := by
    have := sum
    rw [rep, Multiset.sum_replicate, smul_eq_mul, mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_left dpos this
  rw [Perm.sign_of_cycleType, sum, cnt]
  exact Odd.neg_one_pow (Even.add_odd (hd.mul_right m) hm)

/-- `x.tech.abelianise.14.solution` -/
theorem abelianise_fourteen (G : Type*) [Group G] (m : ℕ) (hm : Odd m)
    (hG : Nat.card G = 4 * m) (u : G) (hu : orderOf u = 4) :
    ∃ K : Subgroup G, K.Normal ∧ Nat.card K = 2 * m ∧
      ∃ L : Subgroup K, Nat.card L = m ∧ L.index = 2 ∧
        (∀ L' : Subgroup K, L'.index = 2 → L' = L) ∧ L.Characteristic ∧
        (L.map K.subtype).Normal := by
  classical
  have m0 : 0 < m := hm.pos
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite G
  let f : G →* ℤˣ := Perm.sign.comp (MulAction.toPermHom G G)
  have fu : f u = -1 := sign_regular u 4 m hu (by decide) hm
    (by rw [← Nat.card_eq_fintype_card, hG])
  have two (M : Type _) [Group M] (g : M →* ℤˣ) (x : M) (hx : g x = -1) : g.ker.index = 2 := by
    have sur : Function.Surjective g := by
      intro z
      rcases Int.units_eq_one_or z with rfl | rfl
      exacts [⟨1, map_one g⟩, ⟨x, hx⟩]
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr sur, Subgroup.card_top,
      Nat.card_eq_fintype_card]
    rfl
  set K := f.ker with hK
  have iK : K.index = 2 := two G f u fu
  have cK : Nat.card K = 2 * m := by
    have := K.card_mul_index
    rw [iK, hG] at this
    omega
  have := Fintype.ofFinite K
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 (by rw [cK]; exact dvd_mul_right _ _)
  let g : K →* ℤˣ := Perm.sign.comp (MulAction.toPermHom K K)
  have gv : g v = -1 := sign_regular v 2 m hv (by decide) hm
    (by rw [← Nat.card_eq_fintype_card, cK])
  set L := g.ker with hL
  have iL : L.index = 2 := two K g v gv
  have cL : Nat.card L = m := by
    have := L.card_mul_index
    rw [iL, cK] at this
    omega
  -- in a group of order `2 m` an element of order dividing `m` lies in every subgroup of index 2
  have odd_mem (M : Subgroup K) (iM : M.index = 2) (x : K) (hx : x ^ m = 1) : x ∈ M := by
    obtain ⟨j, hj⟩ := hm
    have h2 : (x ^ 2) ^ (j + 1) ∈ M := pow_mem (Subgroup.sq_mem_of_index_two iM x) _
    have : (x ^ 2) ^ (j + 1) = x := by
      rw [← pow_mul, show 2 * (j + 1) = m + 1 by omega, pow_succ, hx, one_mul]
    rwa [this] at h2
  have ordm (M : Subgroup K) (cM : Nat.card M = m) (x : K) (hx : x ∈ M) : x ^ m = 1 := by
    have : (⟨x, hx⟩ : M) ^ m = 1 := by rw [← cM]; exact pow_card_eq_one'
    simpa using congrArg Subtype.val this
  have uniq : ∀ L' : Subgroup K, L'.index = 2 → L' = L := by
    intro L' i'
    have c' : Nat.card L' = m := by
      have := L'.card_mul_index
      rw [i', cK] at this
      omega
    exact Subgroup.eq_of_le_of_card_ge (fun x hx => odd_mem L iL x (ordm L' c' x hx))
      (by rw [cL, c'])
  have char : L.Characteristic := by
    rw [Subgroup.characteristic_iff_comap_eq]
    intro φ
    apply uniq
    rw [Subgroup.index_comap_of_surjective _ (f := φ.toMonoidHom) φ.surjective, iL]
  have Kn : K.Normal := by rw [hK]; infer_instance
  refine ⟨K, Kn, cK, L, cL, iL, uniq, char, inferInstance⟩

/-! ### Abelianise, exercise 13 -/

/-- `⟨x, y | x² = y²⟩` -/
abbrev Sq : Type := PresentedGroup
  ({FreeGroup.of (0 : Fin 2) ^ 2 * (FreeGroup.of 1 ^ 2)⁻¹} : Set (FreeGroup (Fin 2)))

/-- `x.tech.abelianise.13.solution` -/
theorem abelianise_thirteen :
    (PresentedGroup.of 0 : Sq) ≠ PresentedGroup.of 1 ∧
    orderOf (Group.Abelianization.of ((PresentedGroup.of 0 : Sq) * (PresentedGroup.of 1)⁻¹)) = 2 ∧
    orderOf ((PresentedGroup.of 0 : Sq) * (PresentedGroup.of 1)⁻¹) = 0 ∧
    (PresentedGroup.of 0 : Sq) * PresentedGroup.of 1 ≠
      PresentedGroup.of 1 * PresentedGroup.of 0 := by
  set x : Sq := PresentedGroup.of 0 with hx
  set y : Sq := PresentedGroup.of 1 with hy
  have rel : x ^ 2 = y ^ 2 := by
    have := PresentedGroup.one_of_mem
      (rels := ({FreeGroup.of (0 : Fin 2) ^ 2 * (FreeGroup.of 1 ^ 2)⁻¹} : Set (FreeGroup (Fin 2))))
      (Set.mem_singleton _)
    rw [map_mul, map_inv, map_pow, map_pow] at this
    exact mul_inv_eq_one.mp this
  have hom {H : Type} [Group H] (X Y : H) (h : X ^ 2 = Y ^ 2) :
      ∃ φ : Sq →* H, φ x = X ∧ φ y = Y := by
    have r : ∀ r ∈ ({FreeGroup.of (0 : Fin 2) ^ 2 * (FreeGroup.of 1 ^ 2)⁻¹} :
        Set (FreeGroup (Fin 2))), FreeGroup.lift ![X, Y] r = 1 := by
      rintro r rfl
      simp [h]
    exact ⟨PresentedGroup.toGroup r, PresentedGroup.toGroup.of r, PresentedGroup.toGroup.of r⟩
  obtain ⟨p, px, py⟩ := hom (Multiplicative.ofAdd (1 : ZMod 2)) 1 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [h, py] at px
    exact absurd px (by decide)
  · have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    apply orderOf_eq_prime
    · rw [← map_pow]
      have e : Group.Abelianization.of ((x * y⁻¹) ^ 2) = Group.Abelianization.of (x ^ 2 * (y ^ 2)⁻¹) := by
        simp only [map_pow, map_mul, map_inv]
        rw [mul_pow, inv_pow]
      rw [e, rel, mul_inv_cancel, map_one]
    · intro h
      have := congrArg (Group.Abelianization.lift p) h
      have e : p x * (p y)⁻¹ = 1 := by simpa using this
      rw [px, py, inv_one, mul_one] at e
      exact absurd (congrArg Multiplicative.toAdd e) one_ne_zero
  · let X : Perm (ℤ × ℤ) :=
      { toFun := fun q => (q.1 + 1, -q.2)
        invFun := fun q => (q.1 - 1, -q.2)
        left_inv := fun q => by ext <;> simp
        right_inv := fun q => by ext <;> simp }
    let Y : Perm (ℤ × ℤ) :=
      { toFun := fun q => (q.1 + 1, 1 - q.2)
        invFun := fun q => (q.1 - 1, 1 - q.2)
        left_inv := fun q => by ext <;> simp
        right_inv := fun q => by ext <;> simp }
    have XY2 : X ^ 2 = Y ^ 2 := by
      apply Equiv.ext
      intro q
      rw [sq, sq]
      change (q.1 + 1 + 1, - -q.2) = (q.1 + 1 + 1, 1 - (1 - q.2))
      rw [neg_neg, sub_sub_cancel]
    obtain ⟨φ, φx, φy⟩ := hom X Y XY2
    have tr (s t : ℤ) : (X * Y⁻¹) (s, t) = (s, t - 1) := by
      change (s - 1 + 1, -(1 - t)) = (s, t - 1)
      rw [sub_add_cancel, neg_sub]
    have it (k : ℕ) : ((X * Y⁻¹) ^ k) (0, 0) = (0, -(k : ℤ)) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, ih, tr]
        push_cast
        ring_nf
    refine ⟨?_, ?_⟩
    · rw [orderOf_eq_zero_iff']
      intro k k0 h
      have := congrArg (fun z => (φ z) (0, 0)) h
      simp only [map_pow, map_mul, map_inv, φx, φy, map_one, it, Perm.one_apply, Prod.mk.injEq] at this
      omega
    · intro h
      have := congrArg (fun z => (φ z) (0, 0)) h
      simp only [map_mul, φx, φy] at this
      exact absurd this (by decide)

/-! ### Abelianise, exercise 15: the abelianisation of a triangle group -/

open Arche.Lessons.Astra.AbelianSmithNormalForm1 in
open ThreeOrders in
/-- The abelianisation of `T(l, m, n)`. -/
lemma abelianisation (l m n : ℕ) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) :
    Nonempty (Group.Abelianization (T l m n) ≃*
      Multiplicative (ZMod (Nat.gcd (Nat.gcd l m) n) ×
        ZMod (Nat.gcd (Nat.gcd (l * m) (l * n)) (m * n) / Nat.gcd (Nat.gcd l m) n))) ∧
    Nat.gcd (Nat.gcd l m) n ∣
      Nat.gcd (Nat.gcd (l * m) (l * n)) (m * n) / Nat.gcd (Nat.gcd l m) n ∧
    Nat.card (Group.Abelianization (T l m n)) = Nat.gcd (Nat.gcd (l * m) (l * n)) (m * n) := by
  set g := Nat.gcd (Nat.gcd l m) n with hg
  set D := Nat.gcd (Nat.gcd (l * m) (l * n)) (m * n) with hD
  let M : Matrix (Fin 3) (Fin 2) ℤ := !![(l : ℤ), 0; 0, (m : ℤ); (n : ℤ), (n : ℤ)]
  obtain ⟨P, Q, S, r, hp, hq, -, -, eS, -, hs, -⟩ := Corner.smallestEntryToTheCorner M
  let d : Fin 2 → ℤ := ![S 0 0, S 1 1]
  have diag : ∀ i j, (P * M * Q) i j = if i.val = j.val then d j else 0 := by
    intro i j
    rw [← eS]
    split
    · rename_i h
      have : ∀ (i : Fin 3) (j : Fin 2), i.val = j.val → S i j = ![S 0 0, S 1 1] j := by
        intro i j h
        fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
      exact this i j h
    · rename_i h
      by_contra ne
      exact h ((hs.support i j).mp ne).1
  obtain ⟨e⟩ := Diagonal.readOff M P Q d hp hq (fun j h => by omega) diag
  -- the product of the diagonal entries is the gcd of the 2 by 2 minors
  have prod : (d 0).natAbs * (d 1).natAbs = D := by
    have inv := Gcd.invariant M P Q hp hq
    rw [Gcd.diagonal (P * M * Q) d (by omega) diag, Fin.prod_univ_two] at inv
    rw [← inv]
    have minor (f : Fin 2 → Fin 3) : (M.submatrix f id).det =
        M (f 0) 0 * M (f 1) 1 - M (f 0) 1 * M (f 1) 0 := by
      rw [det_fin_two]; rfl
    have vec (f : Fin 2 → Fin 3) : f = ![f 0, f 1] := by
      funext i; fin_cases i <;> rfl
    apply Nat.dvd_antisymm
    · have get (a b : Fin 3) : Gcd.delta M ∣ (M a 0 * M b 1 - M a 1 * M b 0).natAbs := by
        have : Gcd.delta M ∣ (M.submatrix ![a, b] id).det.natAbs :=
          Finset.gcd_dvd (Finset.mem_univ _)
        rwa [minor] at this
      have a := get 0 1
      have b := get 0 2
      have c := get 2 1
      simp [M, Int.natAbs_mul] at a b c
      rw [Nat.mul_comm n m] at c
      exact Nat.dvd_gcd (Nat.dvd_gcd a b) c
    · apply Finset.dvd_gcd
      intro f _
      rw [minor]
      have h1 : D ∣ l * m := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
      have h2 : D ∣ l * n := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
      have h3 : D ∣ m * n := Nat.gcd_dvd_right _ _
      rw [← Int.natCast_dvd]
      have z1 : (D : ℤ) ∣ (l : ℤ) * m := by exact_mod_cast h1
      have z2 : (D : ℤ) ∣ (l : ℤ) * n := by exact_mod_cast h2
      have z3 : (D : ℤ) ∣ (m : ℤ) * n := by exact_mod_cast h3
      generalize f 0 = a
      generalize f 1 = b
      have z1' : (D : ℤ) ∣ (m : ℤ) * l := by rw [mul_comm]; exact z1
      have z2' : (D : ℤ) ∣ (n : ℤ) * l := by rw [mul_comm]; exact z2
      have z3' : (D : ℤ) ∣ (n : ℤ) * m := by rw [mul_comm]; exact z3
      fin_cases a <;> fin_cases b <;> simp [M, z1, z2, z3, z1', z2', z3']
  have first : (d 0).natAbs = g := by
    have dS : ∀ i j, d 0 ∣ S i j := by
      intro i j
      by_cases h : S i j = 0
      · rw [h]; exact dvd_zero _
      have ij := (hs.support i j).mp h
      exact hs.chain 0 0 i j rfl ij.1 (Fin.zero_le _)
    have hp' := (Matrix.isUnit_iff_isUnit_det P).mp hp
    have hq' := (Matrix.isUnit_iff_isUnit_det Q).mp hq
    have back : M = P⁻¹ * S * Q⁻¹ := by
      rw [eS, Matrix.mul_assoc P, Matrix.nonsing_inv_mul_cancel_left _ _ hp',
        Matrix.mul_nonsing_inv_cancel_right _ _ hq']
    have mul_dvd {a b c : ℕ} (k : ℤ) (A : Matrix (Fin a) (Fin b) ℤ) (B : Matrix (Fin b) (Fin c) ℤ)
        (h : (∀ i j, k ∣ A i j) ∨ (∀ i j, k ∣ B i j)) : ∀ i j, k ∣ (A * B) i j := by
      intro i j
      rw [Matrix.mul_apply]
      apply Finset.dvd_sum
      intro t _
      rcases h with h | h
      exacts [(h _ _).mul_right _, (h _ _).mul_left _]
    have dM : ∀ i j, d 0 ∣ M i j := by
      intro i j
      rw [back]
      exact mul_dvd _ _ _ (Or.inl (mul_dvd _ _ _ (Or.inr dS))) i j
    have gM : ∀ i j, (g : ℤ) ∣ M i j := by
      have h1 : (g : ℤ) ∣ l := by
        exact_mod_cast (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left l m)
      have h2 : (g : ℤ) ∣ m := by
        exact_mod_cast (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right l m)
      have h3 : (g : ℤ) ∣ n := by exact_mod_cast Nat.gcd_dvd_right _ _
      intro i j
      fin_cases i <;> fin_cases j <;> simp [M, h1, h2, h3]
    have gS : (g : ℤ) ∣ d 0 := by
      change (g : ℤ) ∣ S 0 0
      rw [eS]
      exact mul_dvd _ _ _ (Or.inl (mul_dvd _ _ _ (Or.inr gM))) 0 0
    apply Nat.dvd_antisymm
    · have a := Int.natAbs_dvd_natAbs.mpr (dM 0 0)
      have b := Int.natAbs_dvd_natAbs.mpr (dM 1 1)
      have c := Int.natAbs_dvd_natAbs.mpr (dM 2 0)
      simp [M] at a b c
      exact Nat.dvd_gcd (Nat.dvd_gcd a b) c
    · exact Int.natCast_dvd.mp gS
  have gpos : 0 < g := Nat.gcd_pos_of_pos_right _ hn
  have second : (d 1).natAbs = D / g := by
    rw [← prod, first, Nat.mul_div_cancel_left _ gpos]
  have divides : g ∣ D / g := by
    rw [← second, ← first]
    refine Int.natAbs_dvd_natAbs.mpr ?_
    by_cases h : S 1 1 = 0
    · change S 0 0 ∣ S 1 1
      rw [h]; exact dvd_zero _
    · exact hs.chain 0 0 1 1 rfl rfl (Fin.zero_le _)
  -- the abelianisation is the quotient of `ℤ²` by the rows
  set R := LinearMap.range M.vecMulLinear with hR
  let π : (Fin 2 → ℤ) → Multiplicative ((Fin 2 → ℤ) ⧸ R) :=
    fun v => Multiplicative.ofAdd (Submodule.Quotient.mk v)
  have zero (w : Fin 3 → ℤ) : π (w ᵥ* M) = 1 := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    exact congrArg _ ((Submodule.Quotient.mk_eq_zero R).mpr ⟨w, rfl⟩)
  have pw (k : ℕ) (v : Fin 2 → ℤ) : π v ^ k = π (k • v) := rfl
  have ml (v w : Fin 2 → ℤ) : π v * π w = π (v + w) := rfl
  let e0 : Fin 2 → ℤ := ![1, 0]
  let e1 : Fin 2 → ℤ := ![0, 1]
  have r0 : π e0 ^ l = 1 := by
    rw [pw, show l • e0 = ![1, 0, 0] ᵥ* M from ?_]
    · exact zero _
    · funext j; fin_cases j <;> simp [e0, M, vecMul, dotProduct, Fin.sum_univ_three]
  have r1 : π e1 ^ m = 1 := by
    rw [pw, show m • e1 = ![0, 1, 0] ᵥ* M from ?_]
    · exact zero _
    · funext j; fin_cases j <;> simp [e1, M, vecMul, dotProduct, Fin.sum_univ_three]
  have r2 : (π e0 * π e1) ^ n = 1 := by
    rw [ml, pw, show n • (e0 + e1) = ![0, 0, 1] ᵥ* M from ?_]
    · exact zero _
    · funext j; fin_cases j <;> simp [e0, e1, M, vecMul, dotProduct, Fin.sum_univ_three]
  let F := Group.Abelianization.lift (toGroup (π e0) (π e1) r0 r1 r2)
  let A := Group.Abelianization.of (a l m n)
  let B := Group.Abelianization.of (b l m n)
  have Al : A ^ l = 1 := by rw [← map_pow, a_pow, map_one]
  have Bm : B ^ m = 1 := by rw [← map_pow, b_pow, map_one]
  have ABn : A ^ n * B ^ n = 1 := by
    rw [← mul_pow, ← map_mul, ← map_pow, ab_pow, map_one]
  let lin : (Fin 2 → ℤ) →ₗ[ℤ] Additive (Group.Abelianization (T l m n)) :=
    (LinearMap.toSpanSingleton ℤ _ (Additive.ofMul A)).comp (LinearMap.proj 0) +
    (LinearMap.toSpanSingleton ℤ _ (Additive.ofMul B)).comp (LinearMap.proj 1)
  have linv (v : Fin 2 → ℤ) : lin v = Additive.ofMul (A ^ v 0 * B ^ v 1) := rfl
  have kill : R ≤ LinearMap.ker lin := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, linv]
    change A ^ ((w ᵥ* M) 0) * B ^ ((w ᵥ* M) 1) = 1
    have c0 : (w ᵥ* M) 0 = (l : ℤ) * w 0 + (n : ℤ) * w 2 := by
      simp [M, vecMul, dotProduct, Fin.sum_univ_three, mul_comm]
    have c1 : (w ᵥ* M) 1 = (m : ℤ) * w 1 + (n : ℤ) * w 2 := by
      simp [M, vecMul, dotProduct, Fin.sum_univ_three, mul_comm]
    rw [c0, c1]
    simp only [_root_.zpow_add, _root_.zpow_mul, zpow_natCast, Al, Bm, _root_.one_zpow, one_mul]
    rw [← _root_.mul_zpow, ABn, _root_.one_zpow]
  let G' : Multiplicative ((Fin 2 → ℤ) ⧸ R) →* Group.Abelianization (T l m n) :=
    AddMonoidHom.toMultiplicativeLeft (R.liftQ lin kill).toAddMonoidHom
  have G'π (v : Fin 2 → ℤ) : G' (π v) = A ^ v 0 * B ^ v 1 := rfl
  have Fa : F A = π e0 := by simp [F, A]
  have Fb : F B = π e1 := by simp [F, B]
  have GF : G'.comp F = MonoidHom.id _ := by
    apply Group.Abelianization.hom_ext
    apply PresentedGroup.ext
    intro i
    fin_cases i
    · change G' (F A) = A
      rw [Fa, G'π]; simp [e0]
    · change G' (F B) = B
      rw [Fb, G'π]; simp [e1]
  have FG : F.comp G' = MonoidHom.id _ := by
    ext q
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective R (Multiplicative.toAdd q)
    have : q = π v := by
      change q = Multiplicative.ofAdd (Submodule.Quotient.mk v)
      rw [hv]; rfl
    subst this
    change F (G' (π v)) = π v
    rw [G'π, map_mul, map_zpow, map_zpow, Fa, Fb]
    change Multiplicative.ofAdd (v 0 • Submodule.Quotient.mk e0 + v 1 • Submodule.Quotient.mk e1 :
      (Fin 2 → ℤ) ⧸ R) = Multiplicative.ofAdd (Submodule.Quotient.mk v)
    congr 1
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
    congr 1
    funext j
    fin_cases j <;> simp [e0, e1]
  let iso : Group.Abelianization (T l m n) ≃* Multiplicative ((Fin 2 → ℤ) ⧸ R) :=
    MonoidHom.toMulEquiv F G' GF FG
  let pair : ((j : Fin 2) → ZMod (d j).natAbs) ≃+ ZMod g × ZMod (D / g) :=
    (LinearEquiv.piFinTwo ℤ fun j => ZMod (d j).natAbs).toAddEquiv.trans
      (AddEquiv.prodCongr (ZMod.ringEquivCongr first).toAddEquiv
        (ZMod.ringEquivCongr second).toAddEquiv)
  let final := iso.trans (e.toAddEquiv.trans pair).toMultiplicative
  refine ⟨⟨final⟩, divides, ?_⟩
  rw [Nat.card_congr final.toEquiv]
  change Nat.card (ZMod g × ZMod (D / g)) = D
  rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  exact Nat.mul_div_cancel' (by
    rw [← prod, first]
    exact dvd_mul_right _ _)

/-! ### Permutation images of triangle groups -/

/-- A permutation of seven points written in base 7. -/
def code (σ : Perm (Fin 7)) : ℕ :=
  (σ 0).val + 7 * (σ 1).val + 49 * (σ 2).val + 343 * (σ 3).val + 2401 * (σ 4).val +
    16807 * (σ 5).val + 117649 * (σ 6).val

/-- The code of `g * σ`, from the code of `σ`. -/
def act (g : Perm (Fin 7)) (c : ℕ) : ℕ :=
  let d (k : ℕ) : ℕ := (g ⟨c / k % 7, Nat.mod_lt _ (by omega)⟩).val
  d 1 + 7 * d 7 + 49 * d 49 + 343 * d 343 + 2401 * d 2401 + 16807 * d 16807 + 117649 * d 117649

lemma code_mul (g σ : Perm (Fin 7)) : code (g * σ) = act g (code σ) := by
  have dig (i : Fin 7) : (⟨code σ / 7 ^ i.val % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = σ i := by
    apply Fin.ext
    have h0 := (σ 0).isLt
    have h1 := (σ 1).isLt
    have h2 := (σ 2).isLt
    have h3 := (σ 3).isLt
    have h4 := (σ 4).isLt
    have h5 := (σ 5).isLt
    have h6 := (σ 6).isLt
    unfold code
    fin_cases i <;> simp <;> omega
  have e0 := dig 0
  have e1 := dig 1
  have e2 := dig 2
  have e3 := dig 3
  have e4 := dig 4
  have e5 := dig 5
  have e6 := dig 6
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 7).val) = 3 from rfl,
    show ((4 : Fin 7).val) = 4 from rfl, show ((5 : Fin 7).val) = 5 from rfl,
    show ((6 : Fin 7).val) = 6 from rfl] at e0 e1 e2 e3 e4 e5 e6
  unfold act
  simp only [e0, e1, e2, e3, e4, e5, e6]
  rfl

lemma code_inj : Function.Injective code := by
  intro σ τ h
  have key (ρ : Perm (Fin 7)) : act 1 (code ρ) = code ρ := by rw [← code_mul, one_mul]
  have dig : ∀ i : Fin 7, σ i = τ i := by
    have h0 := (σ 0).isLt
    have h1 := (σ 1).isLt
    have h2 := (σ 2).isLt
    have h3 := (σ 3).isLt
    have h4 := (σ 4).isLt
    have h5 := (σ 5).isLt
    have h6 := (σ 6).isLt
    have k0 := (τ 0).isLt
    have k1 := (τ 1).isLt
    have k2 := (τ 2).isLt
    have k3 := (τ 3).isLt
    have k4 := (τ 4).isLt
    have k5 := (τ 5).isLt
    have k6 := (τ 6).isLt
    unfold code at h
    intro i
    apply Fin.ext
    fin_cases i <;> simp <;> omega
  exact Equiv.ext dig

/-- `(1 4)(2 7)` -/
def x7 : Perm (Fin 7) := Equiv.swap 0 3 * Equiv.swap 1 6
/-- `(1 2 3)(4 5 6)` -/
def y7 : Perm (Fin 7) :=
  (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 3 4 * Equiv.swap 4 5)

/-- The codes of the 168 elements, each after one from which a generator reaches it. -/
def codes : List ℕ := [800667, 211431, 769707, 298113, 131193, 782091, 249519, 75213, 261225, 186909, 26283, 421167, 338073, 44505, 323085, 454347, 163173, 557343, 104547, 396453, 333819, 56925, 574773, 749721, 570129, 644109, 384435, 224847, 483135, 65307, 359211, 502761, 694047, 718761, 654543, 595179, 519141, 728913, 535089, 613179, 357543, 199995, 489243, 636441, 610929, 180795, 730137, 592143, 436305, 371943, 508707, 603555, 741297, 664797, 689979, 494289, 776361, 580455, 625323, 367929, 388029, 309819, 219753, 376305, 71535, 108519, 641955, 160479, 709455, 656127, 448743, 456453, 576735, 623997, 794937, 699729, 55113, 42495, 474855, 303885, 94107, 340179, 107535, 505329, 207753, 228819, 425235, 246237, 182607, 440367, 32505, 629727, 756921, 614847, 467229, 192003, 129279, 537243, 88125, 268131, 511743, 287379, 733173, 348219, 73347, 555141, 295419, 30495, 317313, 99201, 526125, 167193, 363567, 127173, 399147, 778515, 321567, 767697, 265437, 670923, 452811, 174909, 49893, 598509, 244131, 751731, 203247, 563907, 79719, 307167, 476523, 743307, 251625, 60801, 499725, 263919, 47883, 478773, 790773, 326913, 786255, 658041, 712491, 390723, 133299, 650379, 382767, 28293, 164499, 713715, 798513, 290073, 434343, 209619, 91113, 606567, 197007, 584523, 346113, 521961, 758931, 442329, 723867, 113613, 465123, 170403, 697767, 225831]

def reached (seen : List ℕ) : List ℕ → Bool
  | [] => true
  | c :: rest => ((seen.contains (act x7⁻¹ c) && act x7 (act x7⁻¹ c) == c) ||
      (seen.contains (act y7⁻¹ c) && act y7 (act y7⁻¹ c) == c)) && reached (c :: seen) rest

lemma codes_closed : (codes.all fun c => codes.contains (act x7 c) && codes.contains (act y7 c)) = true := by
  decide +kernel

lemma codes_reached : codes.head? = some (code 1) ∧ reached [code 1] codes.tail = true := by
  decide +kernel

lemma codes_nodup : codes.Nodup ∧ codes.length = 168 := by decide +kernel

lemma card168 : Nat.card (Subgroup.closure {x7, y7}) = 168 := by
  set H := Subgroup.closure {x7, y7} with hH
  have hx : x7 ∈ H := Subgroup.subset_closure (by simp)
  have hy : y7 ∈ H := Subgroup.subset_closure (by simp)
  have got : ∀ (rest seen : List ℕ), (∀ c ∈ seen, ∃ σ ∈ H, code σ = c) → reached seen rest = true →
      ∀ c ∈ rest, ∃ σ ∈ H, code σ = c := by
    intro rest
    induction rest with
    | nil => simp
    | cons c rest ih =>
      intro seen hs h
      simp only [reached, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at h
      have step (g : Perm (Fin 7)) (hg : g ∈ H) (m : act g⁻¹ c ∈ seen ∧ act g (act g⁻¹ c) = c) :
          ∃ σ ∈ H, code σ = c := by
        obtain ⟨σ, hσ, e⟩ := hs _ m.1
        exact ⟨g * σ, mul_mem hg hσ, by rw [code_mul, e, m.2]⟩
      have hc : ∃ σ ∈ H, code σ = c := h.1.elim (step x7 hx) (step y7 hy)
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc
      · exact ih (c :: seen) (fun d hd => by
          rcases List.mem_cons.mp hd with rfl | hd
          exacts [hc, hs d hd]) h.2 d hd
  have all : ∀ c ∈ codes, ∃ σ ∈ H, code σ = c := by
    obtain ⟨h0, h1⟩ := codes_reached
    have split : codes = code 1 :: codes.tail := by
      cases hc : codes with
      | nil => rw [hc] at h0; simp at h0
      | cons a t => rw [hc] at h0; simp at h0; simp [h0]
    intro c hc
    rw [split] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨1, one_mem _, rfl⟩
    · exact got _ _ (fun d hd => ⟨1, one_mem _, (List.mem_singleton.mp hd).symm⟩) h1 c hc
  have closed : ∀ σ ∈ H, code σ ∈ codes := by
    have cl : ∀ c ∈ codes, act x7 c ∈ codes ∧ act y7 c ∈ codes := by
      intro c hc
      have := List.all_eq_true.mp codes_closed c hc
      simpa [Bool.and_eq_true, List.contains_iff_mem] using this
    have one : code 1 ∈ codes := List.mem_of_mem_head? codes_reached.1
    intro σ hσ
    have fin : H.toSubmonoid = Submonoid.closure {x7, y7} :=
      Subgroup.closure_toSubmonoid_of_isOfFinOrder (fun _ _ => isOfFinOrder_of_finite _)
    have hm : σ ∈ Submonoid.closure {x7, y7} := fin ▸ hσ
    induction hm using Submonoid.closure_induction_left with
    | one => exact one
    | mul_left g hg τ _ ih =>
      have hτ : τ ∈ H := by
        have : τ ∈ Submonoid.closure {x7, y7} := by assumption
        rw [← fin] at this; exact this
      rw [code_mul]
      rcases hg with rfl | rfl
      · exact (cl _ (ih hτ)).1
      · exact (cl _ (ih hτ)).2
  have img : code '' (H : Set (Perm (Fin 7))) = (codes.toFinset : Set ℕ) := by
    ext c
    rw [List.coe_toFinset]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact closed σ hσ
    · exact fun hc => all c hc
  have := Set.ncard_image_of_injective (H : Set (Perm (Fin 7))) code_inj
  rw [img, Set.ncard_coe_finset, List.toFinset_card_of_nodup codes_nodup.1, codes_nodup.2] at this
  rw [this]
  rfl

/-- A subgroup of `S_d` with even generators that contains elements of orders 4 and 5 and two
commuting elements of order 3 spanning nine elements is large. -/
lemma nine {G : Type*} [Group G] [Finite G] (H : Subgroup G) (u v : G) (hu : u ∈ H) (hv : v ∈ H)
    (u3 : u ^ 3 = 1) (v3 : v ^ 3 = 1) (c : Commute u v)
    (inj : Function.Injective fun p : Fin 3 × Fin 3 => u ^ p.1.val * v ^ p.2.val) :
    9 ∣ Nat.card H := by
  have ou : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one u3
  have ov : orderOf v ∣ 3 := orderOf_dvd_of_pow_eq_one v3
  have red (w : G) (w3 : w ^ 3 = 1) (i j : Fin 3) : w ^ (i + j).val = w ^ i.val * w ^ j.val := by
    rw [← pow_add, Fin.val_add, ← pow_mod_orderOf w (i.val + j.val),
      ← pow_mod_orderOf w ((i.val + j.val) % 3),
      Nat.mod_mod_of_dvd _ (orderOf_dvd_of_pow_eq_one w3)]
  let f : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) →* H :=
    MonoidHom.mk' (fun p => ⟨u ^ (show Fin 3 from p.1.toAdd).val * v ^ (show Fin 3 from p.2.toAdd).val,
      mul_mem (pow_mem hu _) (pow_mem hv _)⟩) (by
      intro p q
      apply Subtype.ext
      change u ^ ((show Fin 3 from p.1.toAdd) + (show Fin 3 from q.1.toAdd)).val *
        v ^ ((show Fin 3 from p.2.toAdd) + (show Fin 3 from q.2.toAdd)).val = _
      rw [red u u3, red v v3]
      exact (c.pow_pow _ _).mul_mul_mul_comm _ _)
  have fi : Function.Injective f := by
    intro p q h
    have := @inj (show Fin 3 × Fin 3 from (p.1.toAdd, p.2.toAdd))
      (show Fin 3 × Fin 3 from (q.1.toAdd, q.2.toAdd)) (congrArg Subtype.val h)
    exact this
  have := Subgroup.card_dvd_of_injective f fi
  have e : Nat.card (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) = 9 := by
    rw [Nat.card_prod]
    have : Nat.card (Multiplicative (ZMod 3)) = 3 := by rw [Nat.card_eq_fintype_card]; rfl
    rw [this]
  rwa [e] at this

open Arche.Lessons.Astra.FreePresentationsOfStandardGroups1 in
lemma alternating_of {d k : ℕ} (x y : Perm (Fin d)) (ex : Perm.sign x = 1) (ey : Perm.sign y = 1)
    (card : Nat.card (alternatingGroup (Fin d)) = 2 * k)
    (hk : k ∣ Nat.card (Subgroup.closure {x, y})) :
    Subgroup.closure {x, y} = alternatingGroup (Fin d) := by
  have le : Subgroup.closure {x, y} ≤ alternatingGroup (Fin d) := by
    rw [Subgroup.closure_le]
    rintro z (rfl | rfl)
    exacts [Perm.mem_alternatingGroup.mpr ex, Perm.mem_alternatingGroup.mpr ey]
  have top := Polyhedral.altGen ((Subgroup.closure {x, y}).subgroupOf (alternatingGroup (Fin d)))
    card (by rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le).toEquiv])
  exact le_antisymm le (Subgroup.subgroupOf_eq_top.mp top)

/-- `(1 7)(2 5)` -/
def x57 : Perm (Fin 7) := Equiv.swap 0 6 * Equiv.swap 1 4
/-- `(3 7 4 5 6)` -/
def y57 : Perm (Fin 7) := Equiv.swap 2 6 * Equiv.swap 6 3 * Equiv.swap 3 4 * Equiv.swap 4 5
/-- `(1 3 2)(4 5 6)` -/
def x45 : Perm (Fin 6) := (Equiv.swap 0 2 * Equiv.swap 2 1) * (Equiv.swap 3 4 * Equiv.swap 4 5)
/-- `(1 4)(2 3 5 6)` -/
def y45 : Perm (Fin 6) := Equiv.swap 0 3 * (Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 4 5)

lemma order_dvd {G : Type*} [Group G] (H : Subgroup G) {g : G} (hg : g ∈ H) {k : ℕ}
    (hk : orderOf g = k) : k ∣ Nat.card H := by
  rw [← hk, ← Subgroup.orderOf_mk g hg]
  exact orderOf_dvd_natCard _

lemma a7 : Subgroup.closure {x57, y57} = alternatingGroup (Fin 7) := by
  apply alternating_of (k := 1260) x57 y57 (by decide +kernel) (by decide +kernel)
    (by rw [nat_card_alternatingGroup, Nat.card_fin]; decide)
  set H := Subgroup.closure {x57, y57} with hH
  have x : x57 ∈ H := Subgroup.subset_closure (by simp)
  have y : y57 ∈ H := Subgroup.subset_closure (by simp)
  have d5 : 5 ∣ Nat.card H := order_dvd H y
    (have : Fact (Nat.Prime 5) := ⟨by norm_num⟩; orderOf_eq_prime (by decide +kernel) (by decide +kernel))
  have d7 : 7 ∣ Nat.card H := order_dvd H (mul_mem y x)
    (have : Fact (Nat.Prime 7) := ⟨by norm_num⟩; orderOf_eq_prime (by decide +kernel) (by decide +kernel))
  have d4 : 4 ∣ Nat.card H := by
    refine order_dvd H (g := y57 * y57 * y57 * x57 * y57 * y57 * x57 * y57 * x57)
      (by repeat' first | with_reducible exact x | with_reducible exact y | apply mul_mem) ?_
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide +kernel) (by decide +kernel)
  have d9 : 9 ∣ Nat.card H := by
    apply nine H (y57 * y57 * x57 * y57 * y57 * x57 * y57 * x57)
      (y57 * x57 * y57 * x57 * y57 * x57 * y57 * y57 * y57)
    · repeat' first | with_reducible exact x | with_reducible exact y | apply mul_mem
    · repeat' first | with_reducible exact x | with_reducible exact y | apply mul_mem
    · decide +kernel
    · decide +kernel
    · show _ = _; decide +kernel
    · decide +kernel
  omega

lemma a6 : Subgroup.closure {x45, y45} = alternatingGroup (Fin 6) := by
  apply alternating_of (k := 180) x45 y45 (by decide +kernel) (by decide +kernel)
    (by rw [nat_card_alternatingGroup, Nat.card_fin]; decide)
  set H := Subgroup.closure {x45, y45} with hH
  have x : x45 ∈ H := Subgroup.subset_closure (by simp)
  have y : y45 ∈ H := Subgroup.subset_closure (by simp)
  have d4 : 4 ∣ Nat.card H := order_dvd H y
    (orderOf_eq_prime_pow (p := 2) (n := 1) (by decide +kernel) (by decide +kernel))
  have d5 : 5 ∣ Nat.card H := order_dvd H (mul_mem y x)
    (have : Fact (Nat.Prime 5) := ⟨by norm_num⟩; orderOf_eq_prime (by decide +kernel) (by decide +kernel))
  have d9 : 9 ∣ Nat.card H := by
    apply nine H x45 (y45 * x45 * y45 * y45 * y45 * x45 * y45) x
    · repeat' first | with_reducible exact x | with_reducible exact y | apply mul_mem
    · decide +kernel
    · decide +kernel
    · show _ = _; decide +kernel
    · decide +kernel
  omega

/-! ### Abelianise, exercise 15 and exercise 12 -/

open ThreeOrders Arche.Lessons.Astra.FreePresentationsOfStandardGroups1 in
/-- `x.tech.abelianise.15.solution` -/
theorem abelianise_fifteen :
    -- (b)
    (∀ l m n : ℕ, 2 ≤ l → 2 ≤ m → 2 ≤ n →
      Nonempty (Group.Abelianization (T l m n) ≃*
        Multiplicative (ZMod (Nat.gcd (Nat.gcd l m) n) ×
          ZMod (Nat.gcd (Nat.gcd (l * m) (l * n)) (m * n) / Nat.gcd (Nat.gcd l m) n))) ∧
      Nat.gcd (Nat.gcd l m) n ∣
        Nat.gcd (Nat.gcd (l * m) (l * n)) (m * n) / Nat.gcd (Nat.gcd l m) n ∧
      Nat.card (Group.Abelianization (T l m n)) = Nat.gcd (Nat.gcd (l * m) (l * n)) (m * n) ∧
      (∀ (A : Type*) [CommGroup A] (f : T l m n →* A), Function.Surjective f →
        ∃ g : Group.Abelianization (T l m n) →* A, Function.Surjective g ∧ ∀ x, g (Group.Abelianization.of x) = f x)) ∧
    -- (a)
    (Nat.card (Group.Abelianization (T 2 3 2)) = 2 ∧ Nat.card (Group.Abelianization (T 2 3 3)) = 3 ∧
      Nat.card (Group.Abelianization (T 2 3 4)) = 2 ∧ Nat.card (Group.Abelianization (T 2 3 5)) = 1 ∧
      Nat.card (Group.Abelianization (T 2 3 6)) = 6 ∧ Nat.card (Group.Abelianization (T 2 3 7)) = 1) ∧
    (Nonempty (T 2 3 2 ≃* Perm (Fin 3)) ∧ Nonempty (T 2 3 3 ≃* alternatingGroup (Fin 4)) ∧
      Nonempty (T 2 3 4 ≃* Perm (Fin 4)) ∧ Nonempty (T 2 3 5 ≃* alternatingGroup (Fin 5)) ∧
      Infinite (T 2 3 6) ∧ Nontrivial (T 2 3 7)) ∧
    -- (c)
    (∀ l m n : ℕ, 2 ≤ l → 2 ≤ m → 2 ≤ n →
      ((∀ (A : Type) [CommGroup A] (f : T l m n →* A), f = 1) ↔
        Nat.Coprime l m ∧ Nat.Coprime l n ∧ Nat.Coprime m n)) ∧
    ((∃ f : T 2 3 7 →* Perm (Fin 7), f (a 2 3 7) = x7 ∧ f (b 2 3 7) = y7 ∧
        orderOf x7 = 2 ∧ orderOf y7 = 3 ∧ orderOf (x7 * y7) = 7 ∧ f.range = Subgroup.closure {x7, y7} ∧
        Nat.card f.range = 168) ∧
      (∃ f : T 2 5 7 →* Perm (Fin 7), f (a 2 5 7) = x57 ∧ f (b 2 5 7) = y57 ∧
        orderOf x57 = 2 ∧ orderOf y57 = 5 ∧ orderOf (x57 * y57) = 7 ∧
        f.range = Subgroup.closure {x57, y57} ∧ Nat.card f.range = 2520) ∧
      (∃ f : T 3 4 5 →* Perm (Fin 6), f (a 3 4 5) = x45 ∧ f (b 3 4 5) = y45 ∧
        orderOf x45 = 3 ∧ orderOf y45 = 4 ∧ orderOf (x45 * y45) = 5 ∧
        f.range = Subgroup.closure {x45, y45} ∧ Nat.card f.range = 360)) ∧
    -- the two other families
    (∀ n : ℕ, 2 ≤ n →
      (Odd n → Nonempty (Group.Abelianization (T 2 2 n) ≃* Multiplicative (ZMod 2))) ∧
      (Even n → Nonempty (Group.Abelianization (T 2 2 n) ≃* Multiplicative (ZMod 2 × ZMod 2)))) ∧
    Nonempty (Group.Abelianization (T 3 3 3) ≃* Multiplicative (ZMod 3 × ZMod 3)) := by
  have card (l m n : ℕ) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) :=
    (abelianisation l m n hl hm hn).2.2
  have p2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have p3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have p5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have p7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have ox7 : orderOf x7 = 2 := orderOf_eq_prime (by decide +kernel) (by decide +kernel)
  have oy7 : orderOf y7 = 3 := orderOf_eq_prime (by decide +kernel) (by decide +kernel)
  have oxy7 : orderOf (x7 * y7) = 7 := orderOf_eq_prime (by decide +kernel) (by decide +kernel)
  have range {l m n d : ℕ} (x y : Perm (Fin d)) (hx : x ^ l = 1) (hy : y ^ m = 1)
      (hxy : (x * y) ^ n = 1) : (toGroup x y hx hy hxy).range = Subgroup.closure {x, y} := by
    rw [MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of, MonoidHom.map_closure]
    congr 1
    rw [← Set.range_comp]
    have : (toGroup x y hx hy hxy) ∘ (PresentedGroup.of (rels := rels l m n)) = ![x, y] := by
      funext i
      exact PresentedGroup.toGroup.of _
    rw [this]
    simp [Matrix.range_cons, Set.pair_comm]
  have h237 : ∃ f : T 2 3 7 →* Perm (Fin 7), f (a 2 3 7) = x7 ∧ f (b 2 3 7) = y7 ∧
      orderOf x7 = 2 ∧ orderOf y7 = 3 ∧ orderOf (x7 * y7) = 7 ∧ f.range = Subgroup.closure {x7, y7} ∧
      Nat.card f.range = 168 := by
    have hx : x7 ^ 2 = 1 := by decide +kernel
    have hy : y7 ^ 3 = 1 := by decide +kernel
    have hxy : (x7 * y7) ^ 7 = 1 := by decide +kernel
    refine ⟨toGroup x7 y7 hx hy hxy, toGroup_a _ _ _ _ _, toGroup_b _ _ _ _ _, ox7, oy7, oxy7,
      range _ _ hx hy hxy, ?_⟩
    rw [range, card168]
  refine ⟨?_, ?_, ?_, ?_, ⟨h237, ?_, ?_⟩, ?_, ?_⟩
  · intro l m n hl hm hn
    obtain ⟨h1, h2, h3⟩ := abelianisation l m n (by omega) (by omega) (by omega)
    refine ⟨h1, h2, h3, fun A _ f sur => ⟨Group.Abelianization.lift f, ?_, fun x => rfl⟩⟩
    intro z
    obtain ⟨x, hx⟩ := sur z
    exact ⟨Group.Abelianization.of x, hx⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [card _ _ _ (by omega) (by omega) (by omega)] <;> decide
  · obtain ⟨⟨-, e2, -⟩, ⟨-, e3, -⟩, ⟨-, e4, -⟩, ⟨-, e5, -⟩, inf⟩ := Polyhedral.certificate
    refine ⟨⟨e2⟩, ⟨e3⟩, ⟨e4⟩, ⟨e5⟩, inf, ?_⟩
    obtain ⟨f, fa, -⟩ := h237
    refine ⟨⟨a 2 3 7, 1, fun h => ?_⟩⟩
    rw [h, map_one] at fa
    exact absurd fa (by decide +kernel)
  · intro l m n hl hm hn
    have c := card l m n (by omega) (by omega) (by omega)
    set D := Nat.gcd (Nat.gcd (l * m) (l * n)) (m * n) with hD
    have Dpos : 0 < D := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have : Finite (Group.Abelianization (T l m n)) := Nat.finite_of_card_ne_zero (by omega)
    have one : (∀ (A : Type) [CommGroup A] (f : T l m n →* A), f = 1) ↔ D = 1 := by
      constructor
      · intro h
        have triv := h (Group.Abelianization (T l m n)) Group.Abelianization.of
        rw [← c, Nat.card_eq_one_iff_unique]
        refine ⟨⟨fun p q => ?_⟩, ⟨1⟩⟩
        obtain ⟨p', rfl⟩ := QuotientGroup.mk_surjective p
        obtain ⟨q', rfl⟩ := QuotientGroup.mk_surjective q
        change Group.Abelianization.of p' = Group.Abelianization.of q'
        rw [triv]; rfl
      · intro h A _ f
        rw [h, Nat.card_eq_one_iff_unique] at c
        have := c.1
        ext x
        have e : Group.Abelianization.of (PresentedGroup.of (rels := rels l m n) x) = 1 :=
          Subsingleton.elim _ _
        have := congrArg (Group.Abelianization.lift f) e
        rwa [Group.Abelianization.lift_apply_of, map_one] at this
    rw [one]
    constructor
    · intro h
      have key (p q : ℕ) (h1 : Nat.gcd p q ∣ l * m) (h2 : Nat.gcd p q ∣ l * n)
          (h3 : Nat.gcd p q ∣ m * n) : Nat.Coprime p q := by
        have : Nat.gcd p q ∣ D := Nat.dvd_gcd (Nat.dvd_gcd h1 h2) h3
        rw [h] at this
        exact Nat.dvd_one.mp this
      exact ⟨key l m ((Nat.gcd_dvd_left _ _).mul_right _) ((Nat.gcd_dvd_left _ _).mul_right _)
          ((Nat.gcd_dvd_right _ _).mul_right _),
        key l n ((Nat.gcd_dvd_left _ _).mul_right _) ((Nat.gcd_dvd_left _ _).mul_right _)
          ((Nat.gcd_dvd_right _ _).mul_left _),
        key m n ((Nat.gcd_dvd_left _ _).mul_left _) ((Nat.gcd_dvd_right _ _).mul_left _)
          ((Nat.gcd_dvd_left _ _).mul_right _)⟩
    · rintro ⟨hlm, hln, hmn⟩
      by_contra ne
      obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd ne
      have d1 : p ∣ l * m := pd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
      have d2 : p ∣ l * n := pd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      have d3 : p ∣ m * n := pd.trans (Nat.gcd_dvd_right _ _)
      have no {s t : ℕ} (c : Nat.Coprime s t) (hs : p ∣ s) (ht : p ∣ t) : False := by
        have := Nat.dvd_gcd hs ht
        rw [c] at this
        exact pp.one_lt.ne' (Nat.dvd_one.mp this)
      rcases pp.dvd_mul.mp d1 with h | h
      · rcases pp.dvd_mul.mp d3 with h' | h'
        exacts [no hlm h h', no hln h h']
      · rcases pp.dvd_mul.mp d2 with h' | h'
        exacts [no hlm h' h, no hmn h h']
  · have hx : x57 ^ 2 = 1 := by decide +kernel
    have hy : y57 ^ 5 = 1 := by decide +kernel
    have hxy : (x57 * y57) ^ 7 = 1 := by decide +kernel
    refine ⟨toGroup x57 y57 hx hy hxy, toGroup_a _ _ _ _ _, toGroup_b _ _ _ _ _,
      orderOf_eq_prime hx (by decide +kernel), orderOf_eq_prime hy (by decide +kernel),
      orderOf_eq_prime hxy (by decide +kernel), range _ _ hx hy hxy, ?_⟩
    rw [range, a7, nat_card_alternatingGroup, Nat.card_fin]; decide
  · have hx : x45 ^ 3 = 1 := by decide +kernel
    have hy : y45 ^ 4 = 1 := by decide +kernel
    have hxy : (x45 * y45) ^ 5 = 1 := by decide +kernel
    refine ⟨toGroup x45 y45 hx hy hxy, toGroup_a _ _ _ _ _, toGroup_b _ _ _ _ _,
      orderOf_eq_prime hx (by decide +kernel), orderOf_eq_prime_pow (p := 2) (n := 1) (by decide +kernel) hy,
      orderOf_eq_prime hxy (by decide +kernel), range _ _ hx hy hxy, ?_⟩
    rw [range, a6, nat_card_alternatingGroup, Nat.card_fin]; decide
  · intro n hn
    obtain ⟨⟨e⟩, -, -⟩ := abelianisation 2 2 n (by omega) (by omega) (by omega)
    have D : Nat.gcd (Nat.gcd (2 * 2) (2 * n)) (2 * n) = 2 * Nat.gcd 2 n := by
      rw [Nat.gcd_assoc, Nat.gcd_self, show 2 * 2 = 2 * 2 from rfl, Nat.gcd_mul_left]
    rw [D, show Nat.gcd (Nat.gcd 2 2) n = Nat.gcd 2 n by rw [Nat.gcd_self]] at e
    constructor
    · intro odd
      have g : Nat.gcd 2 n = 1 := Nat.coprime_two_left.mpr odd
      have q : 2 * Nat.gcd 2 n / Nat.gcd 2 n = 2 := by rw [g]
      refine ⟨e.trans (AddEquiv.toMultiplicative ?_)⟩
      have : Unique (ZMod (Nat.gcd 2 n)) := by rw [g]; exact inferInstanceAs (Unique (ZMod 1))
      exact AddEquiv.uniqueProd.trans (ZMod.ringEquivCongr q).toAddEquiv
    · intro even
      have g : Nat.gcd 2 n = 2 := Nat.gcd_eq_left even.two_dvd
      have q : 2 * Nat.gcd 2 n / Nat.gcd 2 n = 2 := by rw [g]
      exact ⟨e.trans (AddEquiv.toMultiplicative
        (AddEquiv.prodCongr (ZMod.ringEquivCongr g).toAddEquiv (ZMod.ringEquivCongr q).toAddEquiv))⟩
  · obtain ⟨⟨e⟩, -, -⟩ := abelianisation 3 3 3 (by omega) (by omega) (by omega)
    exact ⟨e.trans (AddEquiv.toMultiplicative (AddEquiv.prodCongr
      (ZMod.ringEquivCongr (by decide +kernel)).toAddEquiv (ZMod.ringEquivCongr (by decide +kernel)).toAddEquiv))⟩

open ThreeOrders in
/-- `x.tech.abelianise.12.solution` -/
theorem abelianise_twelve :
    Infinite (T 3 3 3) ∧
    orderOf (a 3 3 3 * (b 3 3 3)⁻¹) = 0 ∧
    Nonempty (Group.Abelianization (T 3 3 3) ≃* Multiplicative (ZMod 3 × ZMod 3)) := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ, IsPrimitiveRoot w 3 := ⟨_, Complex.isPrimitiveRoot_exp 3 (by decide)⟩
  have w3 : w ^ 3 = 1 := hw.pow_eq_one
  have sum : 1 + w + w ^ 2 = 0 := by
    have := hw.geom_sum_eq_zero (by decide)
    simpa [Finset.sum_range_succ] using this
  have w0 : w ≠ 0 := by
    rintro rfl; simp at w3
  have w1 : w - 1 ≠ 0 := sub_ne_zero.mpr (hw.ne_one (by decide))
  let rot (u c : ℂ) (u0 : u ≠ 0) : Perm ℂ :=
    { toFun := fun z => u * z + c
      invFun := fun z => u⁻¹ * (z - c)
      left_inv := fun z => by field_simp; ring
      right_inv := fun z => by field_simp; ring }
  let A := rot w 0 w0
  let B := rot w (1 - w) w0
  have cube (u c : ℂ) (u0 : u ≠ 0) (u3 : u ^ 3 = 1) (s : (u ^ 2 + u + 1) * c = 0) :
      rot u c u0 ^ 3 = 1 := by
    apply Equiv.ext
    intro z
    change u * (u * (u * z + c) + c) + c = z
    linear_combination z * u3 + s
  have A3 : A ^ 3 = 1 := cube w 0 w0 w3 (by simp)
  have B3 : B ^ 3 = 1 := cube w (1 - w) w0 w3 (by linear_combination (1 - w) * sum)
  have AB : A * B = rot (w ^ 2) (w - w ^ 2) (pow_ne_zero _ w0) := by
    apply Equiv.ext
    intro z
    change w * (w * z + (1 - w)) + 0 = w ^ 2 * z + (w - w ^ 2)
    ring
  have AB3 : (A * B) ^ 3 = 1 := by
    rw [AB]
    refine cube (w ^ 2) (w - w ^ 2) (pow_ne_zero _ w0)
      (by rw [← pow_mul, mul_comm, pow_mul, w3, one_pow]) ?_
    linear_combination (w - w ^ 2) * sum + (w - w ^ 2) * w * w3
  let φ := toGroup A B A3 B3 AB3
  have tr (z : ℂ) : (A * B⁻¹) z = z + (w - 1) := by
    change w * (w⁻¹ * (z - (1 - w))) + 0 = _
    rw [mul_inv_cancel_left₀ w0]; ring
  have it (k : ℕ) : ((A * B⁻¹) ^ k) 0 = (k : ℂ) * (w - 1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Perm.mul_apply, ih, tr]; push_cast; ring
  have ord : orderOf (a 3 3 3 * (b 3 3 3)⁻¹) = 0 := by
    rw [orderOf_eq_zero_iff']
    intro k k0 h
    have := congrArg (fun g => (φ g) 0) h
    simp only [φ, map_pow, map_mul, map_inv, toGroup_a, toGroup_b, map_one, Perm.one_apply, it] at this
    rcases mul_eq_zero.mp this with h | h
    · exact k0.ne' (by exact_mod_cast h)
    · exact w1 h
  refine ⟨?_, ord, abelianise_fifteen.{0}.2.2.2.2.2.2⟩
  rw [← not_finite_iff_infinite]
  intro _
  exact (orderOf_pos (a 3 3 3 * (b 3 3 3)⁻¹)).ne' ord

end Arche.Lessons.Sol.L8.B44
