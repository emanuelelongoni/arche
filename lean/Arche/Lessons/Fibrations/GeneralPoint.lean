import Arche.Lessons.Fibrations.Pieces
import Arche.Lessons.Fibrations.LowSpheres

/-! Step 1 of top.fibrations.pi-n.proof: a general point `q` has finitely many inverse images, and
near each of them the map is a linear isomorphism, in suitable coordinates. So each map of a cube
is homotopic to a family of finitely many linear pieces. -/

namespace Arche.Lessons.Fibrations.GeneralPoint
open Set Topology Shared Boundary Normalise AffineApproximation Pieces Module
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {n : ℕ}

/-- The part of a vector that does not belong to the direction `(q, -1)`. -/
def part (q : V n) : (V n × ℝ) →ₗ[ℝ] V n :=
  LinearMap.fst ℝ _ _ + (LinearMap.snd ℝ _ _).smulRight q

lemma part_apply (q : V n) (z : V n × ℝ) : part q z = z.1 + z.2 • q := rfl

lemma part_zero {q : V n} {z : V n × ℝ} (h : part q z = 0) : z = -z.2 • (q, -1) :=
  Prod.ext (by simpa using eq_neg_of_add_eq_zero_left h) (by simp)

/-- A subspace that is spanned by a vector and the image of a space of dimension less than `n` is
proper. -/
lemma proper {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (h : finrank ℝ U < n) (b : V n × ℝ) (L : U →ₗ[ℝ] V n × ℝ) :
    Submodule.span ℝ {b} ⊔ L.range ≠ ⊤ := by
  intro top
  have h1 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℝ {b}) L.range
  rw [top, finrank_top] at h1
  have h2 := (finrank_span_le_card (R := ℝ) ({b} : Set (V n × ℝ))).trans (by simp : _ ≤ 1)
  have h3 := L.finrank_range_le
  simp at h1
  omega

/-- A general point: it is not in the finitely many proper subspaces that belong to the simplices
and to the walls. If a simplex contains an inverse image, then this is not on a wall, and the map is
there an isomorphism in the coordinates that belong to `q`. -/
theorem general {𝒯 : Triangulation n} {G : (Fin n → I) → V n × ℝ} (ag : AffineOn 𝒯 G)
    (h0 : ∀ x, G x ≠ 0) : ∃ q : V n, ∀ (i : 𝒯.ι) (x), real x ∈ 𝒯.T i → part q (G x) = 0 →
      𝒯.T i ∈ 𝓝 (real x) ∧ ∃ B : (Fin n → ℝ) →ₗ[ℝ] V n, Function.Injective B ∧
        ∀ y, real y ∈ 𝒯.T i → part q (G y) = B (real y - real x) := by
  classical
  choose b L hL using ag
  have := 𝒯.finι
  have := 𝒯.finκ
  have := Fintype.ofFinite 𝒯.ι
  have := Fintype.ofFinite 𝒯.κ
  have sur (w : 𝒯.κ) : ∃ y, 𝒯.wall w y = 𝒯.level w :=
    LinearMap.surjective (𝒯.wall_ne w) (𝒯.level w)
  choose y₀ hy₀ using sur
  -- the subspaces
  let P : 𝒯.ι → Submodule ℝ (V n × ℝ) := fun i => Submodule.span ℝ {b i} ⊔ (L i).range
  let Q : 𝒯.ι → Submodule ℝ (V n × ℝ) := fun i => (L i).range
  let R : 𝒯.ι × 𝒯.κ → Submodule ℝ (V n × ℝ) := fun p =>
    Submodule.span ℝ {b p.1 + L p.1 (y₀ p.2)} ⊔
      ((L p.1).comp (LinearMap.ker (𝒯.wall p.2)).subtype).range
  have hQ (i) : Q i ≠ ⊤ := fun top => by
    have := (L i).finrank_range_le
    rw [show (L i).range = ⊤ from top, finrank_top] at this
    simp at this
  have hR (p) : R p ≠ ⊤ := by
    refine proper ?_ _ _
    have h1 := LinearMap.finrank_range_add_finrank_ker (𝒯.wall p.2)
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective (𝒯.wall_ne p.2)), finrank_top,
      finrank_fin_fun, finrank_self] at h1
    omega
  have hS : LinearMap.ker (LinearMap.snd ℝ (V n) ℝ) ≠ ⊤ := fun top => by
    have : ((0, 1) : V n × ℝ) ∈ LinearMap.ker (LinearMap.snd ℝ (V n) ℝ) := top ▸ Submodule.mem_top
    simp at this
  let F : Finset (Submodule ℝ (V n × ℝ)) := ((Finset.univ.image P).filter (· ≠ ⊤)) ∪
    (Finset.univ.image Q ∪ (Finset.univ.image R ∪ {LinearMap.ker (LinearMap.snd ℝ (V n) ℝ)}))
  have hF : ⊤ ∉ F := by
    simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_singleton, not_or, not_and, not_not, not_exists]
    exact ⟨fun _ => trivial, hQ, hR, hS.symm⟩
  obtain ⟨r, hr⟩ := (ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem hF)
  have out (W) (hW : W ∈ F) : r ∉ W := fun h => hr (mem_biUnion hW h)
  have hr2 : r.2 ≠ 0 := out (LinearMap.ker (LinearMap.snd ℝ (V n) ℝ)) (by simp [F])
  let q : V n := -r.2⁻¹ • r.1
  have hq : ((q, -1) : V n × ℝ) = -r.2⁻¹ • r := Prod.ext rfl (by simp [hr2])
  -- a value of the map in the direction of `q` is not in the subspaces
  have key {z : V n × ℝ} (hz : z ≠ 0) (h : part q z = 0) (W) (hW : W ∈ F) : z ∉ W := by
    intro hm
    have hz2 : z.2 ≠ 0 := fun h2 => hz (by rw [part_zero h, h2, neg_zero, zero_smul])
    have h1 : z = (-z.2 * -r.2⁻¹) • r := by rw [mul_smul, ← hq, ← part_zero h]
    rw [h1] at hm
    exact out W hW ((W.smul_mem_iff
      (mul_ne_zero (neg_ne_zero.2 hz2) (neg_ne_zero.2 (inv_ne_zero hr2)))).1 hm)
  refine ⟨q, fun i x hx hz => ⟨𝒯.inner i _ hx fun w hw => ?_, ?_⟩⟩
  · refine key (h0 x) hz (R (i, w)) (by simp [F]) ?_
    have : G x = (b i + L i (y₀ w)) + L i (real x - y₀ w) := by
      rw [hL i x hx, map_sub]
      abel
    rw [this]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
      ⟨⟨real x - y₀ w, by rw [LinearMap.mem_ker, map_sub, hw, hy₀, sub_self]⟩, rfl⟩
  · have top : P i = ⊤ := by
      by_contra h
      refine key (h0 x) hz (P i) (by simp [F, h]) ?_
      rw [hL i x hx]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) ⟨_, rfl⟩
    have inj : Function.Injective (L i) := by
      rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero (R := ℝ)]
      have h1 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℝ {b i}) (L i).range
      rw [show Submodule.span ℝ {b i} ⊔ (L i).range = ⊤ from top, finrank_top] at h1
      have h2 := (finrank_span_le_card (R := ℝ) ({b i} : Set (V n × ℝ))).trans (by simp : _ ≤ 1)
      have h3 := (L i).finrank_range_add_finrank_ker
      simp at h1 h3
      omega
    refine ⟨part q ∘ₗ L i, (injective_iff_map_eq_zero _).2 fun v hv => ?_, fun y hy => ?_⟩
    · by_contra hne
      exact key (fun h => hne (inj (h.trans (map_zero _).symm))) hv (Q i) (by simp [F]) ⟨v, rfl⟩
    · have : G y = G x + L i (real y - real x) := by
        rw [hL i x hx, hL i y hy, map_sub]
        abel
      rw [this, map_add, hz, zero_add]
      rfl

end
end Arche.Lessons.Fibrations.GeneralPoint
