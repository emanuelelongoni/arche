import Arche.Lessons.Astra.SeriesFittingLemma1.Chains
import Arche.Lessons.Cosets.SubgroupProducts
import Mathlib
namespace Arche.Lessons.Astra.SeriesFittingLemma2.Count
open Arche.Lessons.GroupSeries.Defs
open Arche.Lessons.GroupSeries.NormalEndomorphismDichotomy
open Arche.Lessons.Astra.SeriesFittingLemma1.Chains
open Arche.Lessons.Cosets.SubgroupProducts
open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] (f : G →* G)

theorem certificate (hf : NormalEnd f) :
    (∃ n, ∀ m ≥ n, I f m = I f n) ∧
    ∀ n, I f n = I f (n+1) → IsDirectProduct (I f n) (K f n) := by
  constructor
  · let size (j : ℕ) := Nat.card (I f j)
    classical
    have ex : ∃ t, t ∈ Set.range size := Set.range_nonempty _
    obtain ⟨i,hi⟩ := Nat.find_spec ex
    have lower : size i ≤ size (i+1) := hi.trans_le (Nat.find_min' ex (Set.mem_range_self _))
    exact ⟨i,imageStable f (eq_of_le_of_card_ge (imageAnti f (Nat.le_succ i))
      lower).symm⟩
  intro n he
  let r : I f n → I f n := fun x => ⟨iter f n x, x, rfl⟩
  have onto : Function.Surjective r := by
    intro y
    have hy : y.val ∈ I f (n+n) := by rw [imageStable f he _ (by omega)]; exact y.property
    obtain ⟨x,hx⟩ := hy
    exact ⟨⟨iter f n x,x,rfl⟩,Subtype.ext ((iter_add f n n x).symm.trans hx)⟩
  have inj := Finite.injective_iff_surjective.mpr onto
  have dis : I f n ⊓ K f n = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    have h : r ⟨x,hx.1⟩ = r 1 := Subtype.ext
      ((MonoidHom.mem_ker.mp hx.2).trans (map_one (iter f n)).symm)
    exact congrArg Subtype.val (inj h)
  have order : Nat.card (K f n) * Nat.card (I f n) = Nat.card G :=
    Subgroup.card_ker_mul_card_range (iter f n)
  have full : (I f n : Set G) * (K f n : Set G) = Set.univ := by
    apply (Set.eq_univ_iff_ncard _).mpr
    rw [(productCountByMultiplicationFibres (I f n) (K f n)).2, dis, Subgroup.card_bot,
      Nat.div_one, mul_comm, order]
  refine ⟨range_normal (iter_normal hf n),MonoidHom.normal_ker _,eq_top_iff.mpr ?_,dis⟩
  intro x _
  have hx : x ∈ (I f n : Set G) * (K f n : Set G) := by rw [full]; trivial
  exact mem_sup_of_normal_right.mpr (Set.mem_mul.mp hx)
end Arche.Lessons.Astra.SeriesFittingLemma2.Count
