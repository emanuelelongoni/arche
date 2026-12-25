import Arche.Developments.ThreePentagons.Claim4

set_option autoImplicit false

namespace Arche.Developments.ThreePentagons.Claim7

/-!
Certificate for the centres of the faces of the five solids, stated in the section "The five exist"
of `dev.geo.motions.solids.three-pentagons` ("the centres of the faces of one are the corners of the
other", "the tetrahedron goes to a tetrahedron") and in the section "Five solids, three groups" ("the
centres of the faces of the octahedron are the corners of a smaller cube").

The solids, their faces and the numbers `a + b φ` are those of the certificate `Claim4`.
-/

open Claim4 Claim4.Z3
open scoped Pointwise RealInnerProductSpace

/-- The centre of a face: the average of its corners. -/
noncomputable def mean (t : Set V) : V := (t.ncard : ℝ)⁻¹ • ∑ᶠ x ∈ t, x

/-- The centres of all faces of the solid with the corners `X`. -/
noncomputable def centres (X : Set V) : Set V := mean '' {t | IsFace X t}

/-- The sum of a list of points. -/
def sumL : List Z3 → Z3
  | [] => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | u :: L => u + sumL L

theorem sum_κ (c : ℝ) (L : List Z3) : (L.map (κ c)).sum = κ c (sumL L) := by
  induction L with
  | nil => simp [sumL, κ, ι_zero]
  | cons u L ih => rw [List.map_cons, List.sum_cons, ih, sumL, κ, κ, κ, ι_add, smul_add]

theorem mean_pts {c : ℝ} (hc : 0 < c) {L : List Z3} (h : L.Nodup) :
    mean (pts c L) = (L.length : ℝ)⁻¹ • κ c (sumL L) := by
  have e : pts c L = κ c '' (L.toFinset : Set Z3) := by simp [pts]
  rw [mean, ncard_pts hc h, e, finsum_mem_image (κ_inj hc).injOn, finsum_mem_coe_finset,
    List.sum_toFinset _ h, sum_κ]

/-- If each face in the list has `N` corners with the sum `k n`, where `n` is the normal of the face in
the list, the centres of the faces are the multiples `(c k / N) n` of the normals. -/
theorem centres_pts {c : ℝ} (hc : 0 < c) {L : List Z3} {F : List (Z3 × Gold)} (hF : Faces L F)
    (hL : L.Nodup) {N : ℕ} {k : Gold}
    (h : ∀ f ∈ F, (on L f).length = N ∧ sumL (on L f) = smul k f.1) :
    centres (pts c L) = (fun f : Z3 × Gold => (c * k.r / N) • ι f.1) '' {f | f ∈ F} := by
  have key : ∀ f ∈ F, mean (pts c (on L f)) = (c * k.r / N) • ι f.1 := fun f hf => by
    rw [mean_pts hc (show (on L f).Nodup from hL.filter _), (h f hf).1, (h f hf).2, κ, ι_smul, smul_smul, smul_smul]
    congr 1
    ring
  ext m
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨f, hf, rfl⟩ := (face_iff hc hF t).1 ht
    exact ⟨f, hf, (key f hf).symm⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨_, (face_iff hc hF _).2 ⟨f, hf, rfl⟩, key f hf⟩

/-- The multiples of the normals are a multiple of the solid whose corners are the normals. -/
theorem normals {d : ℝ} {M : List Z3} (h : Gold) :
    (fun f : Z3 × Gold => d • ι f.1) '' {f | f ∈ M.map fun n => (n, h)} = d • pts 1 M := by
  ext m
  simp [pts, κ_one, Set.mem_smul_set]

/-- The twelve pentagons are all the faces of the dodecahedron. -/
theorem dodFaces : Faces dodL dodF := by
  refine ⟨dodSupport, ?_, dodNodup⟩
  decide +kernel

theorem cubeSums : ∀ f ∈ cubeF, (on cubeL f).length = 4 ∧
    sumL (on cubeL f) = smul ⟨4, 0⟩ f.1 := by decide +kernel
theorem octaSums : ∀ f ∈ octaF, (on octaL f).length = 3 ∧
    sumL (on octaL f) = smul ⟨1, 0⟩ f.1 := by decide +kernel
theorem tetraSums : ∀ f ∈ tetraF, (on tetraL f).length = 3 ∧
    sumL (on tetraL f) = smul ⟨1, 0⟩ f.1 := by decide +kernel
theorem icoSums : ∀ f ∈ icoF, (on icoL f).length = 3 ∧
    sumL (on icoL f) = smul ⟨1, 0⟩ f.1 := by decide +kernel
theorem dodSums' : ∀ f ∈ dodF, (on dodL f).length = 5 ∧
    sumL (on dodL f) = smul ⟨3, 4⟩ f.1 := by decide +kernel

theorem centres_cube : centres cube = octa := by
  rw [cube_eq, octa_eq, centres_pts one_pos cubeFaces nodups.2.2.1 cubeSums, cubeF, normals]
  norm_num [Gold.r]

theorem centres_octa : centres octa = (1 / 3 : ℝ) • cube := by
  rw [cube_eq, octa_eq, centres_pts one_pos octaFaces nodups.2.2.2.2 octaSums, octaF, normals]
  norm_num [Gold.r]

theorem centres_tetra : centres tetra = (-1 / 3 : ℝ) • tetra := by
  rw [tetra_eq, centres_pts one_pos tetraFaces nodups.2.2.2.1 tetraSums]
  ext m
  simp [tetraF, pts, κ_one, Set.mem_smul_set, Gold.r, ι_neg, neg_div, neg_eq_iff_eq_neg]

theorem centres_ico : centres ico = dod := by
  rw [ico_eq, dod_eq, centres_pts one_pos icoFaces nodups.1 icoSums, icoF, normals]
  ext m
  simp [pts, κ, Set.mem_smul_set, Gold.r]

theorem centres_dod : centres dod = ((3 + 4 * Real.goldenRatio) / 15) • ico := by
  rw [ico_eq, dod_eq, centres_pts third dodFaces nodups.2.1 dodSums', dodF, normals]
  congr 1
  simp only [Gold.r]
  push_cast
  ring

theorem dod_faces : {t | IsFace dod t} = pent '' ico := by
  rw [pent_image, dod_eq]
  ext t
  exact face_iff third dodFaces t

/-- The certificate for the centres of the faces. -/
theorem certificate :
    -- the centres of the faces of the cube are the corners of the octahedron
    centres cube = octa ∧
    -- those of the octahedron are the corners of a smaller cube, the points `(±1/3, ±1/3, ±1/3)`
    centres octa = (1 / 3 : ℝ) • cube ∧
    centres octa = {p | ∀ i, p i = 1 / 3 ∨ p i = -(1 / 3)} ∧
    -- those of the tetrahedron are the corners of a tetrahedron, three times as small and on the
    -- opposite side of 0: four points, all distances between them equal
    centres tetra = (-1 / 3 : ℝ) • tetra ∧ (centres tetra).ncard = 4 ∧
    (∀ x ∈ centres tetra, ∀ y ∈ centres tetra, x ≠ y → dist x y = √8 / 3) ∧
    -- those of the icosahedron are the corners of the dodecahedron
    centres ico = dod ∧
    -- the faces of the dodecahedron are the twelve pentagons and no others, and their centres are the
    -- corners of an icosahedron, a multiple of the first one
    {t | IsFace dod t} = pent '' ico ∧ {t | IsFace dod t}.ncard = 12 ∧
    0 < (3 + 4 * Real.goldenRatio) / 15 ∧
    centres dod = ((3 + 4 * Real.goldenRatio) / 15) • ico ∧
    -- the centre of the pentagon around the corner `p` is this multiple of `p`
    ∀ p ∈ ico, mean (pent p) = ((3 + 4 * Real.goldenRatio) / 15) • p := by
  refine ⟨centres_cube, centres_octa, ?_, centres_tetra, ?_, ?_, centres_ico, dod_faces, ?_, ?_,
    centres_dod, ?_⟩
  · rw [centres_octa]
    ext p
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num)]
    refine forall_congr' fun i => ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    constructor <;> rintro (h | h)
    · left; linarith
    · right; linarith
    · left; rw [h]; norm_num
    · right; rw [h]; norm_num
  · rw [centres_tetra, ← Set.image_smul,
      Set.ncard_image_of_injective _ (smul_right_injective V (by norm_num : (-1 / 3 : ℝ) ≠ 0)),
      tetra_eq]
    exact ncard_pts one_pos nodups.2.2.2.1
  · rw [centres_tetra]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have h := (tetra_edges.1 x hx y hy fun h => hxy (by rw [h])).1
    simp only [dist_smul₀, h, Real.norm_eq_abs]
    rw [show |(-1 / 3 : ℝ)| = 1 / 3 by rw [abs_of_neg] <;> norm_num]
    ring
  · rw [dod_faces]; exact pent_count.1
  · have := Real.goldenRatio_pos
    positivity
  · intro p hp
    rw [ico_eq] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    have hf : (p, (⟨2, 3⟩ : Gold)) ∈ dodF := List.mem_map.2 ⟨p, hp, rfl⟩
    rw [pent_on hp, mean_pts third (show (on dodL _).Nodup from nodups.2.1.filter _), (dodSums' _ hf).1, (dodSums' _ hf).2, κ,
      κ_one, ι_smul, smul_smul, smul_smul]
    congr 1
    simp only [Gold.r]
    push_cast
    ring

end Arche.Developments.ThreePentagons.Claim7
