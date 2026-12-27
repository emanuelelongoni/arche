import Arche.Lessons.Catalogue.Sylow.SharedS08Flags
import Arche.Lessons.Astra.LinearProjectiveSpace1.Duality
namespace Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Hyperplanes
open Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Arche.Lessons.Astra.LinearProjectiveSpace1.Duality
open Module (finrank)
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V] {n : ℕ}

/-- The penultimate subspace is a hyperplane when the dimension is n+1. -/
def penultimate (W : CompleteFlag K V (n+1)) :
    {H : Submodule K V // finrank K H = n} :=
  ⟨W.space (Fin.last n).castSucc,W.finrank_space _⟩

lemma last_top (hv : finrank K V = n) (W : CompleteFlag K V n) :
    W.space (Fin.last n) = ⊤ :=
  Submodule.eq_top_of_finrank_eq ((W.finrank_space _).trans hv.symm)

variable (H : {H : Submodule K V // finrank K H = n})

def grow (hv : finrank K V = n+1) (W : CompleteFlag K H.val n) :
    CompleteFlag K V (n+1) where
  space := Fin.snoc (fun i => (W.space i).map H.val.subtype) ⊤
  mono := by
    intro i j le
    cases j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact le_top
    | cast j =>
      rw [Fin.snoc_castSucc]
      cases i using Fin.lastCases with
      | last => exact False.elim ((Fin.castSucc_lt_last j).not_ge le)
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact Submodule.map_mono (W.mono (Fin.castSucc_le_castSucc_iff.mp le))
  finrank_space := by
    intro i
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last,finrank_top]; exact hv
    | cast j =>
      rw [Fin.snoc_castSucc]
      exact (Submodule.equivMapOfInjective _ H.val.subtype_injective _).finrank_eq.symm.trans
        (W.finrank_space j)

lemma grow_last (hv : finrank K V = n+1) (W : CompleteFlag K H.val n) :
    penultimate (grow H hv W) = H := by
  apply Subtype.ext
  simp only [penultimate,grow,Fin.snoc_castSucc,last_top H.property,Submodule.map_subtype_top]

omit [Finite V] in
lemma below (F : {W : CompleteFlag K V (n+1) // penultimate W = H}) (i : Fin (n+1)) :
    F.val.space i.castSucc ≤ H.val := by
  rw [← congrArg Subtype.val F.property]
  exact F.val.mono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))

def cut (F : {W : CompleteFlag K V (n+1) // penultimate W = H}) : CompleteFlag K H.val n where
  space i := (F.val.space i.castSucc).comap H.val.subtype
  mono _ _ h := Submodule.comap_mono (F.val.mono (Fin.castSucc_le_castSucc_iff.mpr h))
  finrank_space i := by
    rw [(Submodule.equivMapOfInjective _ H.val.subtype_injective _).finrank_eq,
      Submodule.map_comap_subtype, inf_eq_right.mpr (below H F i)]
    exact F.val.finrank_space _

def fiber (hv : finrank K V = n+1) :
    {W : CompleteFlag K V (n+1) // penultimate W = H} ≃ CompleteFlag K H.val n where
  toFun := cut H
  invFun W := ⟨grow H hv W,grow_last H hv W⟩
  left_inv F := by
    apply Subtype.ext
    apply CompleteFlag.ext
    funext i
    cases i using Fin.lastCases with
    | last => simp only [last_top hv]
    | cast j =>
      simp only [grow,cut,Fin.snoc_castSucc,Submodule.map_comap_subtype,
        inf_eq_right.mpr (below H F j)]
  right_inv W := by
    apply CompleteFlag.ext
    funext i
    simp only [cut,grow,Fin.snoc_castSucc,Submodule.comap_map_eq_of_injective H.val.subtype_injective]

variable {p : ℕ} [Fact p.Prime]

lemma planes {A : Type*} [AddCommGroup A] [Module (ZMod p) A] [Finite A]
    (hv : finrank (ZMod p) A = n+1) :
    Nat.card {H : Submodule (ZMod p) A // finrank (ZMod p) H = n} =
      (p^(n+1)-1)/(p-1) := by
  let e : A ≃ₗ[ZMod p] Vec (n+1) (ZMod p) :=
    (Module.finBasisOfFinrankEq (ZMod p) A hv).equivFun
  let E : {H : Submodule (ZMod p) A // finrank (ZMod p) H = n} ≃ Hyper (n+1) (ZMod p) :=
    (Submodule.orderIsoMapComap e).toEquiv.subtypeEquiv (by
      intro S
      change finrank (ZMod p) S = n ↔ finrank (ZMod p) (S.map e.toLinearMap) + 1 = n + 1
      rw [← (e.submoduleMap S).finrank_eq,Nat.add_right_cancel_iff])
  rw [Nat.card_congr (E.trans delta),Point,Projectivization.card'',Vec,Nat.card_fun,
    Nat.card_zmod,Nat.card_fin]

universe u
theorem count_aux (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∀ (A : Type u) [AddCommGroup A] [Module (ZMod p) A] [Finite A],
      finrank (ZMod p) A = n → Nat.card (CompleteFlag (ZMod p) A n) =
        ∏ i ∈ Finset.range n, ((p^(i+1)-1)/(p-1)) := by
  induction n with
  | zero =>
    intro A _ _ _ hv
    rw [Finset.range_zero,Finset.prod_empty,Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩,⟨⟨fun _ => ⊤,monotone_const,?_⟩⟩⟩
    · apply CompleteFlag.ext
      funext i
      rw [show i = Fin.last 0 by omega, last_top hv,last_top hv]
    · intro i
      rw [finrank_top,hv]
      exact (Fin.val_eq_zero i).symm
  | succ n ih =>
    intro A _ _ _ hv
    let M := {H : Submodule (ZMod p) A // finrank (ZMod p) H = n}
    let : Fintype M := Fintype.ofFinite M
    let f : CompleteFlag (ZMod p) A (n+1) → M := penultimate
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma,
      Finset.prod_range_succ,mul_comm,← planes hv]
    have eq (H : M) : Nat.card {W // f W = H} =
        ∏ i ∈ Finset.range n, ((p^(i+1)-1)/(p-1)) :=
      (Nat.card_congr (fiber H hv)).trans (ih H.val H.property)
    simp_rw [eq]
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card]

theorem count (p n : ℕ) [Fact p.Prime] :
    Nat.card (CompleteFlag (ZMod p) (Fin n → ZMod p) n) =
      ∏ i ∈ Finset.range n, ((p^(i+1)-1)/(p-1)) :=
  count_aux p n _ (by simp)

end
end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Hyperplanes
