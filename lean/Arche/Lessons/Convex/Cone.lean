import Mathlib
import Arche.Lessons.Convex.Hull
import Arche.Lessons.Convex.Separation

open Matrix Set
namespace Arche.Lessons.Convex.Cone
variable {I J : Type} [Fintype I] [Fintype J]

-- Coordinates on the span give a closed embedding of coefficient space.
omit [Fintype I] in
private lemma independent (a : J → I → ℝ) (h : LinearIndependent ℝ a) :
    IsClosed ((fun w : J → ℝ => ∑ j, w j • a j) '' Ici 0) := by
  let f : (J → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun w => ∑ j, w j • a j
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, smul_smul] }
  have hk : f.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    exact funext (Fintype.linearIndependent_iff.mp h w hw)
  exact (LinearMap.isClosedEmbedding_of_injective hk).isClosedMap _ isClosed_Ici

omit [Fintype I] in
lemma columns (A : Matrix I J ℝ) (x : J → ℝ) :
    A *ᵥ x = ∑ j, x j • A.col j := by
  ext i
  simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

omit [Fintype I] in
/-- geo.convex.cone-closed.proof -/
theorem closed (A : Matrix I J ℝ) : IsClosed (A.mulVec '' Ici 0) := by
  classical
  let D := {s : Finset J // LinearIndepOn ℝ A.col s}
  let C := fun s : D =>
    (fun w : (↥s.val → ℝ) => ∑ j, w j • A.col j.val) '' Ici 0
  have unionEq : A.mulVec '' Ici 0 = ⋃ s : D, C s := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨s,_,w,hw,e,hi⟩ := Hull.cone A.col Finset.univ x (fun j _ => hx j)
      apply mem_iUnion.mpr
      refine ⟨⟨s,hi⟩, fun j => w j.val, fun j => hw _ j.property, ?_⟩
      rw [columns, ← e]
      exact s.sum_attach (fun j => w j • A.col j)
    · intro h
      obtain ⟨s,w,hw,rfl⟩ := mem_iUnion.mp h
      let x : J → ℝ := fun j => if hj : j ∈ s.val then w ⟨j,hj⟩ else 0
      refine ⟨x, fun j => ?_, ?_⟩
      · change 0 ≤ x j
        unfold x
        split
        · exact hw _
        · exact le_rfl
      rw [columns, ← Finset.sum_subset (Finset.subset_univ s.val)
        (fun j _ hj => by simp [x,hj]), ← s.val.sum_attach]
      simp [x]
  rw [unionEq]
  exact isClosed_iUnion_of_finite fun s => independent (fun j : ↥s.val => A.col j.val) s.property

-- Transport strict separation to ordinary coordinate columns.
lemma separate {C : Set (I → ℝ)} {b : I → ℝ} (hc : IsClosed C) (hn : C.Nonempty)
    (cv : Convex ℝ C) (hb : b ∉ C) :
    ∃ u : I → ℝ, u ≠ 0 ∧ ∃ c : ℝ, ∀ z ∈ C, u ⬝ᵥ z < c ∧ c < u ⬝ᵥ b := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm
  have h : e b ∉ e '' C := by simpa [e.injective.mem_set_image] using hb
  obtain ⟨u,hu,c,k⟩ := Separation.strictSep (e.toHomeomorph.isClosedMap C hc)
    (hn.image e) (cv.linear_image e.toLinearEquiv.toLinearMap) h
  refine ⟨e.symm u, by simpa using hu, c, fun z hz => ?_⟩
  have f := k (e z) ⟨z,hz,rfl⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at f
  rw [dotProduct_comm, dotProduct_comm _ b]
  simp only [star_trivial] at f
  exact f

/-- geo.convex.farkas.proof-by-separation -/
theorem farkas (A : Matrix I J ℝ) (b : I → ℝ) :
    (¬ ∃ x, 0 ≤ x ∧ A *ᵥ x = b) ↔ ∃ y, 0 ≤ Aᵀ *ᵥ y ∧ y ⬝ᵥ b < 0 := by
  classical
  have exclude : (∃ y, 0 ≤ Aᵀ *ᵥ y ∧ y ⬝ᵥ b < 0) → ¬ ∃ x, 0 ≤ x ∧ A *ᵥ x = b := by
    rintro ⟨y,hy,k⟩ ⟨x,hx,e⟩
    rw [← e, ← dotProduct_transpose_mulVec] at k
    exact k.not_ge (dotProduct_nonneg_of_nonneg hx hy)
  refine ⟨fun h => ?_, exclude⟩
  have hz : (0 : I → ℝ) ∈ A.mulVec '' Ici 0 := ⟨0,mem_Ici.mpr le_rfl, mulVec_zero _⟩
  have cv : Convex ℝ (A.mulVec '' Ici 0) :=
    (convex_Ici (0 : J → ℝ)).linear_image A.mulVecLin
  obtain ⟨u,_,c,k⟩ := separate (closed A) ⟨0,hz⟩ cv (b := b) h
  have cp : 0 < c := by simpa using (k 0 hz).1
  have nonpos : ∀ z ∈ A.mulVec '' Ici 0, u ⬝ᵥ z ≤ 0 := by
    rintro _ ⟨x,hx,rfl⟩
    by_contra! hp
    let r := c / (u ⬝ᵥ (A *ᵥ x))
    have f := (k _ ⟨r • x, mem_Ici.mpr (smul_nonneg (div_nonneg cp.le hp.le) (mem_Ici.mp hx)), rfl⟩).1
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, show r = c / (u ⬝ᵥ (A *ᵥ x)) from rfl,
      div_mul_cancel₀ _ hp.ne'] at f
    exact lt_irrefl _ f
  refine ⟨-u, fun j => ?_, by rw [neg_dotProduct]; exact neg_neg_of_pos (cp.trans (k 0 hz).2)⟩
  have m : (0 : J → ℝ) ≤ Pi.single j 1 := by
    intro i
    simp [Pi.single_apply]; split <;> norm_num
  have f := nonpos _ ⟨_,m,rfl⟩
  rw [← dotProduct_transpose_mulVec, single_dotProduct, one_mul] at f
  rw [mulVec_neg, Pi.neg_apply]
  exact neg_nonneg.mpr f

end Arche.Lessons.Convex.Cone
