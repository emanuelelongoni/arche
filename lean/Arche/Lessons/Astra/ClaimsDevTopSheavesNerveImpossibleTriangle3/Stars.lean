import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle3.Stars

open Set Topology
variable {V : Type*} [Fintype V]
noncomputable section

def support (x : V → ℝ) : Finset V := Finset.univ.filter fun v => 0 < x v

@[simp] lemma mem_support (x : V → ℝ) (v : V) : v ∈ support x ↔ 0 < x v := by
  simp [support]

def drawing (K : Finset V → Prop) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v) = 1 ∧ K (support x)}

abbrev Drawing (K : Finset V → Prop) := ↥(drawing K)

def star (K : Finset V → Prop) (v : V) : Set (Drawing K) := {x | 0 < x.val v}

def patch (K : Finset V → Prop) (s : Finset V) : Set (Drawing K) := ⋂ v ∈ s, star K v

lemma mem_patch {K : Finset V → Prop} {s : Finset V} {x : Drawing K} :
    x ∈ patch K s ↔ s ⊆ support x.val := by
  simp [patch, star, Finset.subset_iff]

def Cover (K : Finset V → Prop) : Prop :=
  (∀ v, IsOpen (star K v) ∧ IsConnected (star K v)) ∧
  (⋃ v, star K v) = Set.univ ∧
  ∀ s : Finset V, s.Nonempty → ((patch K s).Nonempty ↔ K s) ∧
    (IsConnected (patch K s) ∨ patch K s = ∅)

theorem connected (K : Finset V → Prop)
    (down : ∀ s t : Finset V, s ⊆ t → K t → K s)
    (s : Finset V) (hs : s.Nonempty) (hK : K s) : IsConnected (patch K s) := by
  classical
  let z (v : V) : ℝ := if v ∈ s then (s.card : ℝ)⁻¹ else 0
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hz0 : ∀ v, 0 ≤ z v := by intro v; unfold z; split <;> positivity
  have hz1 : ∑ v, z v = 1 := by
    unfold z
    rw [← Finset.sum_filter, show Finset.univ.filter (fun v => v ∈ s) = s by ext; simp,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have hzs : support z = s := by
    ext v
    by_cases hv : v ∈ s <;> simp [z, hv, hc]
  let S : Set (V → ℝ) := {x | x ∈ drawing K ∧ s ⊆ support x}
  have image_eq : Subtype.val '' patch K s = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, mem_patch.mp hy⟩
    · rintro ⟨hx, hxs⟩
      exact ⟨⟨x, hx⟩, mem_patch.mpr hxs, rfl⟩
  have hz : z ∈ S := ⟨⟨hz0, hz1, by rwa [hzs]⟩, hzs.ge⟩
  have convex : StarConvex ℝ z S := by
    rintro y ⟨⟨hy0, hy1, hyK⟩, hsy⟩ a b ha hb hab
    refine ⟨⟨?_, ?_, down _ _ ?_ hyK⟩, ?_⟩
    · intro v
      exact add_nonneg (mul_nonneg ha (hz0 v)) (mul_nonneg hb (hy0 v))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hz1, hy1, mul_one, hab]
    · intro v hv
      by_contra hn
      have nz : v ∉ support z := fun e => hn (hsy (hzs ▸ e))
      have ez : z v = 0 := le_antisymm (not_lt.mp (mt (mem_support z v).mpr nz)) (hz0 v)
      have ey : y v = 0 := le_antisymm (not_lt.mp (mt (mem_support y v).mpr hn)) (hy0 v)
      simpa [ez, ey] using (mem_support _ _).mp hv
    · intro v hv
      have pz := (mem_support z v).mp (hzs.symm ▸ hv)
      have py := (mem_support y v).mp (hsy hv)
      have hp : 0 < a ∨ 0 < b := by by_contra! h; linarith
      simp only [mem_support, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases hp with h | h <;> positivity
  suffices IsPathConnected (patch K s) from this.isConnected
  rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, image_eq]
  exact convex.isPathConnected hz

theorem cover (K : Finset V → Prop) (down : ∀ s t : Finset V, s ⊆ t → K t → K s)
    (single : ∀ v : V, K {v}) : Cover K := by
  refine ⟨fun v => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtypeVal)
  · simpa [patch] using connected K down _ (Finset.singleton_nonempty v) (single v)
  · apply Set.eq_univ_of_forall
    intro x
    change x ∈ ⋃ v, {y : Drawing K | 0 < y.val v}
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    by_contra! hn
    have ez : ∀ v, x.val v = 0 := fun v => le_antisymm (hn v) (x.property.1 v)
    have hy := x.property.2.1
    simp [ez] at hy
  · intro s hs
    have iffK : (patch K s).Nonempty ↔ K s :=
      ⟨fun ⟨x, hx⟩ => down _ _ (mem_patch.mp hx) x.property.2.2,
       fun h => (connected K down s hs h).nonempty⟩
    refine ⟨iffK, ?_⟩
    by_cases h : K s
    · exact Or.inl (connected K down s hs h)
    · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp (mt iffK.mp h))

end
end Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle3.Stars
