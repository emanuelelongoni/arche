import Arche.Lessons.CoveringDimension.Shared
import Arche.Lessons.CoveringDimension.Zero

/-!
# Separation outside a set of dimension zero

Certifies `top.dimension.separation.proof`. The condition `dim Z ≤ 0` is `CovLE Z 1`.
-/

noncomputable section
namespace Arche.Lessons.CoveringDimension.Separation
open Set Basic Shared

variable {X : Type*} [MetricSpace X]

/-- Step 1. The sets `{g < -1/2}` and `{g > 1/2}` for the quotient
`g = (d(x,A) - d(x,B)) / (d(x,A) + d(x,B))`. -/
theorem neighbourhoods {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ A₁ B₁ : Set X, IsOpen A₁ ∧ IsOpen B₁ ∧ A ⊆ A₁ ∧ B ⊆ B₁ ∧
      Disjoint (closure A₁) (closure B₁) := by
  have pos : ∀ x, 0 < dst A x + dst B x := fun x => by
    by_cases hx : x ∈ A
    · have : 0 < dst B x := dst_pos.2 (by rw [hB.closure_eq]; exact disjoint_left.1 hAB hx)
      linarith [dst_nonneg A x]
    · have : 0 < dst A x := dst_pos.2 (by rwa [hA.closure_eq])
      linarith [dst_nonneg B x]
  let g : X → ℝ := fun x => (dst A x - dst B x) / (dst A x + dst B x)
  have gc : Continuous g := ((dst_continuous A).sub (dst_continuous B)).div
    ((dst_continuous A).add (dst_continuous B)) fun x => (pos x).ne'
  have gA : ∀ x ∈ A, g x = -1 := fun x hx => by
    have h0 : dst A x = 0 := dst_eq_zero.2 (subset_closure hx)
    have := pos x
    simp only [g, h0] at *
    rw [div_eq_iff this.ne']; ring
  have gB : ∀ x ∈ B, g x = 1 := fun x hx => by
    have h0 : dst B x = 0 := dst_eq_zero.2 (subset_closure hx)
    have := pos x
    simp only [g, h0] at *
    rw [div_eq_iff this.ne']; ring
  refine ⟨{x | g x < -(1 / 2)}, {x | 1 / 2 < g x}, isOpen_lt gc continuous_const,
    isOpen_lt continuous_const gc, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [mem_ofPred_eq, gA x hx]; norm_num
  · rw [mem_ofPred_eq, gB x hx]; norm_num
  · refine disjoint_left.2 fun x h1 h2 => ?_
    have h1' := closure_lt_subset_le gc continuous_const h1
    have h2' := closure_lt_subset_le continuous_const gc h2
    simp only [mem_ofPred_eq] at h1' h2'
    linarith

/-- Step 2. Cut `Z` in two disjoint parts that are open in `Z`. -/
theorem cut {Z P Q : Set X} (hZ : CovLE Z 1) (hP : IsClosed P) (hQ : IsClosed Q)
    (hPQ : Disjoint P Q) : ∃ C D : Set X, Z = C ∪ D ∧ Disjoint C D ∧
      (∃ O, IsOpen O ∧ C = O ∩ Z) ∧ (∃ O, IsOpen O ∧ D = O ∩ Z) ∧ Disjoint C Q ∧ Disjoint D P := by
  obtain ⟨C, D, hC, hD, hd, hu, h1, h2⟩ := Zero.two_sets hZ
    (hQ.isOpen_compl.preimage (continuous_subtypeVal (p := (· ∈ Z))))
    (hP.isOpen_compl.preimage continuous_subtypeVal) fun x => by
      by_cases hx : (x : X) ∈ Q
      · exact Or.inr fun hx' => disjoint_left.1 hPQ hx' hx
      · exact Or.inl hx
  have trace : ∀ E : Set Z, IsOpen E → ∃ O, IsOpen O ∧ Subtype.val '' E = O ∩ Z := fun E hE => by
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hE
    exact ⟨O, hO, by rw [Subtype.image_preimage_coe, inter_comm]⟩
  refine ⟨Subtype.val '' C, Subtype.val '' D, ?_, ?_, trace C hC, trace D hD, ?_, ?_⟩
  · rw [← image_union, hu, image_univ, Subtype.range_coe]
  · exact (disjoint_image_iff Subtype.val_injective).2 hd
  · rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩; exact h1 hx
  · rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩; exact h2 hx

/-- Step 3, one half: no point of `A ∪ C` is in the closure of `B ∪ D`. -/
theorem not_mem_closure {Z A B C D A₁ B₁ : Set X} (hB : IsClosed B) (hAB : Disjoint A B)
    (hA₁ : IsOpen A₁) (hAA : A ⊆ A₁) (hBB : B ⊆ B₁) (hCD : Disjoint C D) (hDZ : D ⊆ Z)
    (hC : ∃ O, IsOpen O ∧ C = O ∩ Z) (hCB : Disjoint C B₁) (hDA : Disjoint D A₁) :
    ∀ x ∈ A ∪ C, x ∉ closure (B ∪ D) := by
  intro x hx
  rw [closure_union, hB.closure_eq]
  rintro (h | h)
  · rcases hx with hx | hx
    · exact disjoint_left.1 hAB hx h
    · exact disjoint_left.1 hCB hx (hBB h)
  · rcases hx with hx | hx
    · obtain ⟨y, hy, hyD⟩ := mem_closure_iff.1 h A₁ hA₁ (hAA hx)
      exact disjoint_left.1 hDA hyD hy
    · obtain ⟨O, hO, rfl⟩ := hC
      obtain ⟨y, hy, hyD⟩ := mem_closure_iff.1 h O hO hx.1
      exact disjoint_left.1 hCD ⟨hy, hDZ hyD⟩ hyD

/-- `top.dimension.separation.proof`. For disjoint closed sets `A`, `B` and a subset `Z` with
`dim Z ≤ 0` (that is `CovLE Z 1`) there are disjoint open sets `V ⊇ A` and `W ⊇ B` with
`Z ⊆ V ∪ W`. So the wall `X ∖ (V ∪ W)` is closed and does not meet `Z`, and for `Z = X` it is
empty and `V` is clopen. -/
theorem separation {A B Z : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hZ : CovLE Z 1) : ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ Disjoint V W ∧ A ⊆ V ∧ B ⊆ W ∧
      Z ⊆ V ∪ W ∧ IsClosed (V ∪ W)ᶜ ∧ Disjoint (V ∪ W)ᶜ Z ∧
      (Z = univ → (V ∪ W)ᶜ = ∅ ∧ IsClopen V) := by
  obtain ⟨A₁, B₁, hA₁, hB₁, hAA, hBB, h1⟩ := neighbourhoods hA hB hAB
  obtain ⟨C, D, hCD, hd, hC, hD, hCB, hDA⟩ := cut hZ isClosed_closure isClosed_closure h1
  have hCZ : C ⊆ Z := hCD ▸ subset_union_left
  have hDZ : D ⊆ Z := hCD ▸ subset_union_right
  have hCB' := hCB.mono_right subset_closure
  have hDA' := hDA.mono_right subset_closure
  have ca := dst_continuous (A ∪ C)
  have cb := dst_continuous (B ∪ D)
  let V : Set X := {x | dst (A ∪ C) x < dst (B ∪ D) x}
  let W : Set X := {x | dst (B ∪ D) x < dst (A ∪ C) x}
  have oV : IsOpen V := isOpen_lt ca cb
  have oW : IsOpen W := isOpen_lt cb ca
  have dVW : Disjoint V W := disjoint_left.2 fun x hx hx' => by
    simp only [V, W, mem_ofPred_eq] at hx hx'
    exact lt_asymm hx hx'
  have sV : A ∪ C ⊆ V := fun x hx => by
    change dst _ x < dst _ x
    rw [dst_eq_zero.2 (subset_closure hx), dst_pos]
    exact not_mem_closure hB hAB hA₁ hAA hBB hd hDZ hC hCB' hDA' x hx
  have sW : B ∪ D ⊆ W := fun x hx => by
    change dst _ x < dst _ x
    rw [dst_eq_zero.2 (subset_closure hx), dst_pos]
    exact not_mem_closure hA hAB.symm hB₁ hBB hAA hd.symm hCZ hD hDA' hCB' x hx
  have sZ : Z ⊆ V ∪ W := hCD ▸ union_subset_union (subset_union_right.trans sV)
    (subset_union_right.trans sW)
  refine ⟨V, W, oV, oW, dVW, subset_union_left.trans sV, subset_union_left.trans sW, sZ,
    (oV.union oW).isClosed_compl, disjoint_left.2 fun x hx hz => hx (sZ hz), ?_⟩
  rintro rfl
  have hu : V ∪ W = univ := univ_subset_iff.1 sZ
  refine ⟨by rw [hu, compl_univ], ?_, oV⟩
  have : Vᶜ = W := (IsCompl.of_eq (disjoint_iff_inter_eq_empty.1 dVW) hu).compl_eq
  exact ⟨this ▸ oW⟩

end Arche.Lessons.CoveringDimension.Separation
