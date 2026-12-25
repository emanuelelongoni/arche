import Arche.Developments.OneProof.Pictures
import Mathlib.Analysis.Normed.Affine.MazurUlam

set_option autoImplicit false

namespace Arche.Developments.OneProof.Claim15

/-!
Certificate for the claim `m15` of `dev.ana.contract.banach.one-proof-many-spaces`, the problem
"Symmetry for nothing".
-/

open Set Metric Pictures

/-- The picture has every symmetry that permutes the maps. -/
theorem symmetric {m : ℕ} [NeZero m] {S : Fin m → Plane → Plane} {q : ℝ} (hq : 0 ≤ q)
    (hq1 : q < 1) (h : Shorten q S) {K : Picture} (hK : (K : Set Plane) = ⋃ i, S i '' K)
    (g : Plane ≃ᵢ Plane) (s : Equiv.Perm (Fin m)) (hg : ∀ i, g ∘ S i ∘ g.symm = S (s i)) :
    g '' K = (K : Set Plane) := by
  let L : Picture := K.map g g.continuous
  have hL : (L : Set Plane) = g '' K := rfl
  -- `g(K)` is the union of its copies, in another order
  have fix : copies S (L : Set Plane) = L := by
    ext x
    rw [mem_copies, hL]
    constructor
    · rintro ⟨i, _, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨S (s.symm i) a, ?_, ?_⟩
      · rw [hK]; exact mem_iUnion.2 ⟨_, a, ha, rfl⟩
      · have := congrFun (hg (s.symm i)) (g a)
        simpa using this
    · rintro ⟨y, hy, rfl⟩
      rw [hK] at hy
      obtain ⟨i, a, ha, rfl⟩ := mem_iUnion.1 hy
      refine ⟨s i, g a, ⟨a, ha, rfl⟩, ?_⟩
      rw [← hg]; simp
  have : L = K := round_unique hq hq1 h (TopologicalSpace.NonemptyCompacts.ext fix)
    (TopologicalSpace.NonemptyCompacts.ext hK.symm)
  rw [← hL, this]

/-- The claim `m15`. For the second part the three points need not form a triangle. -/
theorem certificate :
    (∀ (m : ℕ) [NeZero m] (S : Fin m → Plane → Plane) (q : ℝ), 0 ≤ q → q < 1 →
      (∀ i x y, ‖S i x - S i y‖ ≤ q * ‖x - y‖) →
      ∀ K : Picture, (K : Set Plane) = ⋃ i, S i '' K →
      ∀ (g : Plane ≃ᵢ Plane) (s : Equiv.Perm (Fin m)), (∀ i, g ∘ S i ∘ g.symm = S (s i)) →
        g '' K = (K : Set Plane)) ∧
    ∀ (c : Fin 3 → Plane) (g : Plane ≃ᵢ Plane) (s : Equiv.Perm (Fin 3)),
      (∀ i, g (c i) = c (s i)) →
      (∀ i, g ∘ (fun x => (1 / 2 : ℝ) • (x + c i)) ∘ g.symm =
        fun x => (1 / 2 : ℝ) • (x + c (s i))) ∧
      -- so the picture of the three maps has the symmetry `g`
      ∀ K : Picture, (K : Set Plane) = ⋃ i, (fun x => (1 / 2 : ℝ) • (x + c i)) '' K →
        g '' K = (K : Set Plane) := by
  refine ⟨fun m _ S q hq hq1 h K hK g s hg =>
    symmetric hq hq1 (fun i x y => by simpa only [dist_eq_norm] using h i x y) hK g s hg,
    fun c g s hc => ?_⟩
  have mid (x y : Plane) : (1 / 2 : ℝ) • (x + y) = midpoint ℝ x y := by
    rw [midpoint_eq_smul_add]; norm_num
  have conj (i) : g ∘ (fun x => (1 / 2 : ℝ) • (x + c i)) ∘ g.symm =
      fun x => (1 / 2 : ℝ) • (x + c (s i)) := by
    funext x
    simp only [Function.comp_apply, mid]
    rw [g.map_midpoint, hc, g.apply_symm_apply]
  refine ⟨conj, fun K hK => symmetric (q := 1 / 2) (by norm_num) (by norm_num)
    (fun i x y => le_of_eq ?_) hK g s conj⟩
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, add_sub_add_right_eq_sub]
  norm_num

end Arche.Developments.OneProof.Claim15
