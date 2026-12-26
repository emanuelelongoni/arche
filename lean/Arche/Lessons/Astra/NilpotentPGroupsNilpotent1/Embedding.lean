import Arche.Lessons.Catalogue.Sylow.ExistenceByMatrices
import Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Delete

namespace Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Embedding

open Subgroup Pointwise Matrix Shared
open Arche.Lessons.Catalogue.Sylow.ExistenceByMatrices
open Arche.Developments.SylowFlagsWhatEachOneBelongsTo

variable {G : Type*} [Group G] [Finite G] {p n : ℕ} [Fact p.Prime]

/-- Use the regular permutation representation on the basis indexed by G,
then conjugate its image into the distinguished Sylow subgroup. -/
theorem embedding (hG : Nat.card G = p ^ n) :
    ∃ f : G →* U (ZMod p) (p ^ n), Function.Injective f := by
  obtain ⟨ρ, hρ⟩ : ∃ f : G →* GL (Fin (p ^ n)) (ZMod p), Function.Injective f := by
    rw [← hG]
    exact embed G (Fact.out : p.Prime)
  have hcard : Nat.card ρ.range = p ^ n :=
    (Nat.card_congr (MonoidHom.ofInjective hρ).toEquiv).symm.trans hG
  obtain ⟨S, hS⟩ := (IsPGroup.of_card hcard).exists_le_sylow
  let N := p ^ n
  have hU : IsPGroup p (Claim04.U N p) := IsPGroup.of_card (Claim04.card_U N)
  let T := hU.toSylow (Claim04.index_U N)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (GL (Fin N) (ZMod p)) S T
  let σ := (MulAut.conj g).toMonoidHom.comp ρ
  have hσ (x : G) : σ x ∈ U (ZMod p) N := by
    have hx : σ x ∈ T := by
      rw [← hg]
      exact smul_mem_pointwise_smul (ρ x) (MulAut.conj g) S.toSubgroup
        (hS ⟨x, rfl⟩)
    have hu := Claim04.mem_U.mp (show σ x ∈ Claim04.U N p from hx)
    exact ⟨hu.2, hu.1⟩
  exact ⟨σ.codRestrict _ hσ, fun _ _ h =>
    hρ ((MulAut.conj g).injective (congrArg Subtype.val h))⟩

omit [Finite G] in
private theorem pullback {H : Type*} [Group H] (f : G →* H)
    (hf : Function.Injective f) {k : ℕ}
    (h : lowerCentralSeries (⊤ : Subgroup H) k = ⊥) :
    Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ k := by
  have hG : lowerCentralSeries (⊤ : Subgroup G) k = ⊥ := by
    rw [← map_eq_bot_iff_of_injective _ hf, map_lowerCentralSeries, ← le_bot_iff]
    exact (lowerCentralSeries_mono k le_top).trans h.le
  have hnil : Group.IsNilpotent G := nilpotent_iff_lowerCentralSeries.mpr ⟨k, hG⟩
  exact ⟨hnil, lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hG⟩

/-- A group of order p^n embeds in the upper unitriangular matrices of size
p^n. Its lower central series therefore terminates by step p^n - 1. -/
theorem certificate (hG : Nat.card G = p ^ n) :
    (∃ f : G →* U (ZMod p) (p ^ n), Function.Injective f) ∧
    Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ p ^ n - 1 := by
  obtain ⟨f, hf⟩ := embedding hG
  exact ⟨⟨f, hf⟩, pullback f hf (Delete.upper (ZMod p) (p ^ n))⟩

end Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Embedding
