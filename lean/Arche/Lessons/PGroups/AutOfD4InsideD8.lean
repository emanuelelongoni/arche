import Arche.Lessons.PGroups.AutActsOnASquare
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic

/-! # The eight automorphisms of `D₄` are the conjugations by `D₈`

`D₄` and `D₈` are the groups `DihedralGroup 4` and `DihedralGroup 8`, of orders `8` and `16`, with
elements `r i = rⁱ` and `sr i = s rⁱ`. -/

namespace Arche.Lessons.PGroups.AutOfD4InsideD8

open Subgroup DihedralGroup
open Arche.Lessons.PGroups.InnerAutomorphismsOfOrderFour
open Arche.Lessons.PGroups.AutActsOnASquare (ext_D4 image_r image_sr inner_D4)

/-- The embedding of `D₄` in `D₈` with `r ↦ ϱ²` and `s ↦ t`. -/
def ι : DihedralGroup 4 →* DihedralGroup 8 where
  toFun
    | r i => r (2 * i.val : ℕ)
    | sr i => sr (2 * i.val : ℕ)
  map_one' := rfl
  map_mul' := by decide

theorem ι_injective : Function.Injective ι := by
  have : ∀ g, ι g = 1 → g = 1 := by decide
  exact (injective_iff_map_eq_one ι).2 this

/-- The copy `H` of `D₄` has index `2` in `D₈`, so it is normal. -/
instance range_normal : ι.range.Normal := by
  refine normal_of_index_eq_two ?_
  have h := ι.range.card_mul_index
  rw [← Nat.card_congr (MonoidHom.ofInjective ι_injective).toEquiv, DihedralGroup.nat_card,
    DihedralGroup.nat_card] at h
  omega

/-- Conjugation by `g ∈ D₈`, as an automorphism of `D₄`. -/
noncomputable def γ : DihedralGroup 8 →* MulAut (DihedralGroup 4) :=
  (MulAut.congr (MonoidHom.ofInjective ι_injective).symm).toMonoidHom.comp MulAut.conjNormal

theorem ι_γ (g : DihedralGroup 8) (x : DihedralGroup 4) : ι (γ g x) = g * ι x * g⁻¹ := by
  let e := MonoidHom.ofInjective ι_injective
  have h (y : ι.range) : ι (e.symm y) = y := congrArg Subtype.val (e.apply_symm_apply y)
  change ι (e.symm (MulAut.conjNormal g (e x))) = _
  rw [h, MulAut.conjNormal_apply]
  rfl

/-- Conjugation by `ϱᵃ` fixes `r` and sends `s` to `rᵃ s`. -/
theorem γ_r (a : ZMod 8) : γ (r a) (r 1) = r 1 ∧ γ (r a) (sr 0) = r (a.val : ℕ) * sr 0 := by
  have h : ∀ a : ZMod 8, r a * ι (r 1) * (r a)⁻¹ = ι (r 1) ∧
      r a * ι (sr 0) * (r a)⁻¹ = ι (r (a.val : ℕ) * sr 0) := by decide
  exact ⟨ι_injective (by rw [ι_γ, (h a).1]), ι_injective (by rw [ι_γ, (h a).2])⟩

/-- Conjugation by `t` inverts `r` and fixes `s`. -/
theorem γ_t : γ (sr 0) (r 1) = r 3 ∧ γ (sr 0) (sr 0) = sr 0 :=
  ⟨ι_injective (by rw [ι_γ]; decide), ι_injective (by rw [ι_γ]; decide)⟩

/-- All candidates `f_{i,j}` occur: `γ` is onto `Aut(D₄)`. -/
theorem γ_surjective : Function.Surjective γ := by
  intro α
  obtain ⟨j, hj⟩ := image_sr α 0
  -- `α(s) = rᵃ s`
  have hs : ∀ j : ZMod 4, ∃ a : ZMod 8, (sr j : DihedralGroup 4) = r (a.val : ℕ) * sr 0 := by decide
  obtain ⟨a, ha⟩ := hs j
  rcases image_r α with h | h
  · exact ⟨r a, ext_D4 (by rw [(γ_r a).1, h]) (by rw [(γ_r a).2, hj, ha])⟩
  · refine ⟨r a * sr 0, ext_D4 ?_ ?_⟩
    · have h3 : (r 3 : DihedralGroup 4) = r 1 ^ 3 := by decide
      rw [map_mul, MulAut.mul_apply, γ_t.1, h3, map_pow, (γ_r a).1, h, h3]
    · rw [map_mul, MulAut.mul_apply, γ_t.2, (γ_r a).2, hj, ha]

/-- The kernel, the centraliser of `H`, is `⟨ϱ⁴⟩`. -/
theorem γ_ker (g : DihedralGroup 8) : γ g = 1 ↔ g = 1 ∨ g = r 4 := by
  have h : ∀ g : DihedralGroup 8, (g * ι (r 1) * g⁻¹ = ι (r 1) ∧ g * ι (sr 0) * g⁻¹ = ι (sr 0)) ↔
      g = 1 ∨ g = r 4 := by decide
  rw [← h, ← ι_γ, ← ι_γ, ι_injective.eq_iff, ι_injective.eq_iff]
  exact ⟨fun e => by rw [e]; exact ⟨rfl, rfl⟩, fun e => ext_D4 e.1 e.2⟩

theorem ker_eq : γ.ker = zpowers (r 4) := by
  refine le_antisymm (fun g hg => ?_) (zpowers_le.2 (MonoidHom.mem_ker.2 ((γ_ker _).2 (.inr rfl))))
  rcases (γ_ker g).1 (MonoidHom.mem_ker.1 hg) with rfl | rfl
  · exact one_mem _
  · exact mem_zpowers _

/-- `Aut(D₄) ≅ D₈/⟨ϱ⁴⟩`, of order `16/2 = 8`. -/
theorem card_aut : Nat.card (MulAut (DihedralGroup 4)) = 8 := by
  have h := γ.ker.card_mul_index
  rw [index_ker, MonoidHom.range_eq_top.2 γ_surjective, card_top, ker_eq, Nat.card_zpowers,
    DihedralGroup.nat_card, show orderOf (r 4 : DihedralGroup 8) = 2 from
      orderOf_eq_prime (by decide) (by decide)] at h
  omega

/-- The map `rᵃ ↦ τᵃ`, `s rᵃ ↦ σ τᵃ`, where `τ` is conjugation by `ϱ` and `σ` conjugation by `t`. -/
noncomputable def words : DihedralGroup 4 → MulAut (DihedralGroup 4)
  | r a => γ (r 1) ^ a.val
  | sr a => γ (sr 0) * γ (r 1) ^ a.val

/-- The element `ϱᵃ` or `t ϱᵃ` of `D₈`, with `0 ≤ a ≤ 3`. -/
def lift : DihedralGroup 4 → DihedralGroup 8
  | r a => r (a.val : ℕ)
  | sr a => sr (a.val : ℕ)

theorem words_eq (x : DihedralGroup 4) : words x = γ (lift x) := by
  rcases x with a | a
  · change γ (r 1) ^ a.val = γ (r (a.val : ℕ))
    rw [← map_pow, r_one_pow]
  · change γ (sr 0) * γ (r 1) ^ a.val = γ (sr (a.val : ℕ))
    rw [← map_pow, ← map_mul, r_one_pow, sr_mul_r, zero_add]

/-- The words multiply as the elements of `D₄`, because `τ⁴ = 1`. -/
theorem words_mul (x y : DihedralGroup 4) : words (x * y) = words x * words y := by
  have h : ∀ x y : DihedralGroup 4, (lift x * lift y) * (lift (x * y))⁻¹ = 1 ∨
      (lift x * lift y) * (lift (x * y))⁻¹ = r 4 := by decide
  have := (γ_ker _).2 (h x y)
  rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at this
  rw [words_eq, words_eq, words_eq, this]

/-- `rᵃ ↦ τᵃ`, `s rᵃ ↦ σ τᵃ` is an isomorphism from `D₄` onto `Aut(D₄)`. -/
theorem words_bijective : Function.Bijective words := by
  let F : DihedralGroup 4 →* MulAut (DihedralGroup 4) := MonoidHom.mk' words words_mul
  have hF : Function.Injective F := (injective_iff_map_eq_one F).2 fun x hx => by
    have h : ∀ x : DihedralGroup 4, lift x = 1 ∨ lift x = r 4 → x = 1 := by decide
    exact h x ((γ_ker _).1 ((words_eq x).symm.trans hx))
  exact (Nat.bijective_iff_injective_and_card F).2 ⟨hF, by
    rw [card_aut, DihedralGroup.nat_card]⟩

/-- The inner automorphisms are `id, τ², σ, σ τ²`: `c_r = τ²` and `c_s = σ`. -/
theorem conj_generators : MulAut.conj (r 1 : DihedralGroup 4) = γ (r 1) ^ 2 ∧
    MulAut.conj (sr 0 : DihedralGroup 4) = γ (sr 0) := by
  have h2 : γ (r 1) ^ 2 = γ (r 2) := by rw [← map_pow]; rfl
  rw [h2]
  constructor
  · refine ext_D4 ?_ ?_
    · rw [(γ_r 2).1]; decide
    · rw [(γ_r 2).2]; decide
  · refine ext_D4 ?_ ?_
    · rw [γ_t.1]; decide
    · rw [γ_t.2]; decide

/-- `grp.pgroups.aut-of-small-p-groups.proof-d4-images-of-generators`: `Aut(D₄) ≅ D₄`, `Inn(D₄)` is
a normal subgroup of index two isomorphic to `V₄`, and `Out(D₄)` has order two. The isomorphism is
`rᵃ ↦ τᵃ`, `s rᵃ ↦ σ τᵃ`, with `τ` and `σ` the conjugations by generators of `D₈`. -/
theorem images_of_generators :
    (∃ e : DihedralGroup 4 ≃* MulAut (DihedralGroup 4), ∀ a : ZMod 4,
      e (r a) = γ (r 1) ^ a.val ∧ e (sr a) = γ (sr 0) * γ (r 1) ^ a.val) ∧
    (Inn (DihedralGroup 4)).Normal ∧
    Nonempty (Inn (DihedralGroup 4) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
    (Inn (DihedralGroup 4)).index = 2 ∧
    Nat.card (MulAut (DihedralGroup 4) ⧸ Inn (DihedralGroup 4)) = 2 :=
  ⟨⟨MulEquiv.ofBijective (MonoidHom.mk' words words_mul) words_bijective, fun _ => ⟨rfl, rfl⟩⟩,
    inferInstance, inner_D4 card_aut⟩

end Arche.Lessons.PGroups.AutOfD4InsideD8
