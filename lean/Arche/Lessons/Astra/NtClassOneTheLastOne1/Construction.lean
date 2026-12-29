import Arche.Lessons.Astra.NtClassOneTheLastOne1.Signs
import Arche.Lessons.Astra.NtClassOneTheLastOne1.Radicals
import Arche.Lessons.Astra.NtClassOneTheLastOne1.Descent

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Construction
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open PeriodPair IntermediateField Arche.Lessons.Astra.NtClassOneTheLastOne1.Differences Arche.Lessons.Astra.NtClassOneTheLastOne1.Residues Arche.Lessons.Astra.NtClassOneTheLastOne1.Halves
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Motion Arche.Lessons.Astra.NtClassOneTheLastOne1.Signs Arche.Lessons.Astra.NtClassOneTheLastOne1.Radicals

variable {p : ℕ} {c x y z : ℂ} {L : PeriodPair} {j : ℤ}

lemma radicals (h : PrimeData p) (l : Laws L) (s : Scaled p c L)
    (hx : x = c/2) (hy : y = c*om p/2) (hz : z = c*om p^2/2)
    (ng : L.g₂ ≠ 0) (nk : L.g₃ ≠ 0)
    (action : ∀ σ : Sym, σ (om p) = om p → σ L.g₂ = L.g₂ ∧ ∃ u ∈ ints p, Acts L σ u) :
    ∃ w : ℂ, w^4 = mark (℘[L] x) (℘[L] y) (℘[L] z) ∧
      Fixed (om p) (mark (℘[L] x) (℘[L] y) (℘[L] z)) w := by
  have ht : Triple L x y z := by rw [hx,hy,hz]; exact frame h s
  have n₁ := sub_ne_zero.mpr (l.distinct ht.two.out ht.three ht.turn.ne)
  have n₂ := sub_ne_zero.mpr (l.distinct ht.three.out ht.one ht.turn.turn.ne)
  have n₃ := sub_ne_zero.mpr (l.distinct ht.one.out ht.two ht.ne)
  refine extract (B := F L y (y/4)) (C := F L z (z/4))
    n₁ n₂ n₃ rfl (A_sq l ht.three ht.two) (A_sq l ht.one ht.three)
    (A_sq l ht.two ht.one) ((A_sq l ht.two ht.three).trans (neg_sub _ _).symm)
    ?_ ?_ ?_ ?_
  · rw [B_four l ht.turn]; ring
  · rw [B_four l ht.turn.turn]; ring
  · intro σ hω he
    obtain ⟨hg,u,hu,a⟩ := action σ hω
    obtain ⟨⟨v,hv,eu⟩,ex,ey,ez⟩ := stabilize h l s hx hy hz ng nk hu a he
    exact (table h l s hx hy hz a hg ex ey ez hv eu).1
  · intro σ hω he hi
    obtain ⟨hg,u,hu,a⟩ := action σ hω
    obtain ⟨⟨v,hv,eu⟩,ex,ey,ez⟩ := stabilize h l s hx hy hz ng nk hu a he
    exact eighth_product h l s hx hy hz a hg ey ez eu ((table h l s hx hy hz a hg ex ey ez hv eu).2 hi)


/-- The order-eight action restricts on the half periods to a cyclic
permutation. Hence every symmetry over K carries M into itself. -/
lemma stable (h : PrimeData p) (s : Scaled p c L) (hx : x = c/2)
    (hy : y = c*om p/2) (hz : z = c*om p^2/2)
    (action : ∀ σ : Sym, σ (om p) = om p → σ L.g₂ = L.g₂ ∧ ∃ u ∈ ints p, Acts L σ u)
    (σ : Sym) (hd : σ (delta p) = delta p) :
    ∀ w ∈ Fields.Values p (℘[L] x) (℘[L] y) (℘[L] z),
      σ w ∈ Fields.Values p (℘[L] x) (℘[L] y) (℘[L] z) := by
  let M := Fields.Values p (℘[L] x) (℘[L] y) (℘[L] z)
  have ex : ℘[L] x ∈ M := IntermediateField.subset_adjoin _ _ (by simp)
  have ey : ℘[L] y ∈ M := IntermediateField.subset_adjoin _ _ (by simp)
  have ez : ℘[L] z ∈ M := IntermediateField.subset_adjoin _ _ (by simp)
  have ht : Triple L x y z := by rw [hx,hy,hz]; exact frame h s
  obtain ⟨_,u,hu,a⟩ := action σ (by simp [om,map_ofNat,hd])
  have images : σ (℘[L] x) ∈ M ∧ σ (℘[L] y) ∈ M ∧ σ (℘[L] z) ∈ M := by
    rcases times h s hu hx hy hz with ⟨_,d⟩|⟨_,d⟩|d|d
    · exact ((a.half ht.one).1 (by simpa using d.1)).elim
    · rw [a.send ht.one d.1,a.send ht.two d.2.1,a.send ht.three d.2.2]
      exact ⟨ex,ey,ez⟩
    · rw [a.send ht.one d.1,a.send ht.two d.2.1,a.send ht.three d.2.2]
      exact ⟨ey,ez,ex⟩
    · rw [a.send ht.one d.1,a.send ht.two d.2.1,a.send ht.three d.2.2]
      exact ⟨ez,ex,ey⟩
  intro w hw
  change σ w ∈ M
  unfold Fields.Values at hw
  induction hw using IntermediateField.adjoin_induction with
  | mem w hw =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl
    · exact images.1
    · exact images.2.1
    · exact images.2.2
  | algebraMap u =>
    have e : σ (algebraMap (quad p) ℂ u) = algebraMap (quad p) ℂ u :=
      Fields.fixes_adjoin (F := ℚ) σ (fun q => by simp)
        (by rintro _ (rfl : _ = delta p); exact hd) u.property
    rw [e];exact M.algebraMap_mem _
  | add x y _ _ hx hy => rw [map_add]; exact M.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact M.mul_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact M.inv_mem hx

lemma splitting (h : PrimeData p) (l : Laws L) (s : Scaled p c L)
    (hx : x = c/2) (hy : y = c*om p/2) (hz : z = c*om p^2/2)
    (ng : L.g₂ ≠ 0) (nk : L.g₃ ≠ 0)
    (action : ∀ σ : Sym, σ (om p) = om p → σ L.g₂ = L.g₂ ∧ ∃ u ∈ ints p, Acts L σ u) :
    Fields.Values p (℘[L] x) (℘[L] y) (℘[L] z) =
    Fields.RootField p (mark (℘[L] x) (℘[L] y) (℘[L] z)) := by
  have hh (σ : Sym) (ho : σ (om p) = om p)
      (he : σ (mark (℘[L] x) (℘[L] y) (℘[L] z)) = mark (℘[L] x) (℘[L] y) (℘[L] z)) :
      σ (℘[L] x) = ℘[L] x ∧ σ (℘[L] y) = ℘[L] y ∧ σ (℘[L] z) = ℘[L] z := by
    obtain ⟨_,u,hu,a⟩ := action σ ho
    exact (stabilize h l s hx hy hz ng nk hu a he).2
  exact Fields.values_eq rfl (fun σ ho he => (hh σ ho he).1)
    (fun σ ho he => (hh σ ho he).2.1) (fun σ ho he => (hh σ ho he).2.2)

theorem solve (h : PrimeData p) (l : Laws L) (s : Scaled p c L)
    (ng : L.g₂ ≠ 0) (nk : L.g₃ ≠ 0) (hi : invariant L = (j:ℂ)) (hj : (j:ℝ) < -15^3)
    (action : ∀ σ : Sym, σ (om p) = om p → σ L.g₂ = L.g₂ ∧ ∃ u ∈ ints p, Acts L σ u) :
    ∃ t : ℝ, (t-16)^3 = (j:ℝ)*t ∧ 0 < t ∧ t < 1 ∧
      (∀ y : ℝ, (y-16)^3 = (j:ℝ)*y → y = t) ∧ Module.finrank ℚ ℚ⟮(t:ℂ)⟯ = 3 ∧
      ∃ w ∈ ℚ⟮(t:ℂ)⟯, w^4 = (t:ℂ) := by
  have ht := frame h s
  have hroot := Differences.root (l.distinct ht.one.out ht.two ht.ne)
    (l.distinct ht.two.out ht.three ht.turn.ne) (l.distinct ht.three.out ht.one ht.turn.turn.ne)
    (l.sum ht) (l.pair ht.one ht.two ht.ne) (j := (j:ℂ)) (by rw [← hi, invariant, l.discr ht])
  have hM := splitting h l s rfl rfl rfl ng nk action
  obtain ⟨w,hw,hf⟩ := radicals h l s rfl rfl rfl ng nk action
  exact Descent.descend h hj hroot _ hM (stable h s rfl rfl rfl action)
    ⟨w,by rw [hM];exact Fields.mem_fixed hf,hw⟩
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Construction

