import Arche.Lessons.Fractals.Box
import Arche.Lessons.Fractals.Cantor

open Set Metric Filter
open scoped Topology ENNReal NNReal
open Arche.Lessons.Fractals Box Words
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight2.Boxes

theorem compare_dimensions (E : Set ℝ) (hb : Bornology.IsBounded E)
    (_hne : E.Nonempty) (l : lowerBox E = ((1/3:ℝ) : EReal))
    (_u : upperBox E = ((1/3:ℝ) : EReal)) : dimH E ≠ ENNReal.ofReal (1/2) := by
  intro eq
  have h := dim_le_lower (fun _ hd => covers_of_bounded hb hd)
  rw [l,eq,EReal.coe_ennreal_ofReal,EReal.coe_le_coe_iff] at h
  norm_num at h

def HasBox {X : Type*} [MetricSpace X] (E : Set X) (d : ℝ) : Prop :=
  lowerBox E = (d:EReal) ∧ upperBox E = (d:EReal)

lemma positive {X : Type*} [MetricSpace X] {E : Set X} (hne : E.Nonempty)
    (fin : ∀ δ, 0 < δ → ∃ n, Covers δ E n) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < N δ E := by
  filter_upwards [self_mem_nhdsWithin] with δ hd
  obtain ⟨U,cov,_⟩ := covers_N (fin δ hd)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,_⟩ := mem_iUnion.mp (cov hx)
  exact lt_of_le_of_lt (Nat.zero_le _) i.isLt

lemma sandwich {X : Type*} [MetricSpace X] {E : Set X} {d : ℝ}
    (a : (d:EReal) ≤ lowerBox E) (b : upperBox E ≤ d) : HasBox E d :=
  ⟨le_antisymm ((lower_le_upper _).trans b) a,le_antisymm b (a.trans (lower_le_upper _))⟩

lemma ten {X : Type*} [MetricSpace X] (E : Finset X) (h : E.card = 10) :
    HasBox (E : Set X) 0 := by
  have cover (δ : ℝ) : Covers δ (E : Set X) 10 := by
    rw [← h,← Fintype.card_coe]
    refine covers_of_index (fun i : E => ({i.val} : Set X)) ?_ (by simp)
    exact fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,rfl⟩
  have ne : (E : Set X).Nonempty := Finset.card_pos.mp (by omega)
  refine sandwich (by simpa [lowerBox] using le_liminf_of_le (h := ratio_nonneg (E : Set X)))
    (upper_le (K := 10) (by norm_num) ?_ (positive ne (fun δ _ => ⟨_,cover δ⟩)))
  exact Eventually.of_forall fun δ => by simpa using (show (N δ (E : Set X) : ℝ) ≤ 10 by
    exact_mod_cast N_le (cover δ))

end Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight2.Boxes
end
