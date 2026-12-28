import Arche.Lessons.SurfaceWords.VanKampen
import Arche.Lessons.Loops.Sphere

/-! The fundamental group of the complement of a finite set. -/

namespace Arche.Lessons.Astra.TopCellsPSurfacesOnTrust1.Loops

open Topology Set Arche.Lessons.SurfaceWords.VanKampen

private theorem join {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hu : IsOpen U) (hv : IsOpen V) (cover : U ∪ V = univ)
    (su : IsSimplyConnected U) (sv : IsSimplyConnected V)
    (pc : IsPathConnected (U ∩ V)) : SimplyConnectedSpace X := by
  obtain ⟨x, hx⟩ := pc.nonempty
  have pu := su.isPathConnected
  have pv := sv.isPathConnected
  have cu := su.simplyConnectedSpace
  have cv := sv.simplyConnectedSpace
  have whole := pu.union pv pc.nonempty
  rw [cover] at whole
  have conn : PathConnectedSpace X := by
    exact ⟨whole.nonempty.to_subtype.map Subtype.val,
      fun a b => (whole.joinedIn a (mem_univ _) b (mem_univ _)).joined⟩
  let G := FundamentalGroup X x
  have vk := van_kampen (G := G) hu hv cover pu pv pc hx 1 1 (by intro; rfl)
  have he : MonoidHom.id G = (1 : G →* G) := by
    apply vk.unique
    · constructor <;> intro a <;> rw [Subsingleton.elim a 1] <;> simp
    · constructor <;> intro <;> rfl
  have hs : Subsingleton G := by
    have e (a : G) : a = 1 := DFunLike.congr_fun he a
    exact ⟨fun a b => (e a).trans (e b).symm⟩
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨conn, fun y γ => ?_⟩
  have : Subsingleton (FundamentalGroup X y) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y).surjective.subsingleton
  exact cls_eq.mp (Subsingleton.elim _ _)

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

/-- The one-point case of take-out, using the radial coordinates of the
punctured space after translation. -/
private theorem one (hn : 3 ≤ n) (p : E n) : IsSimplyConnected ({p}ᶜ : Set (E n)) := by
  have hs := Arche.Lessons.Loops.Sphere.sphereSimply hn
  have hi := (convex_Ioi (0 : ℝ)).contractibleSpace Set.nonempty_Ioi
  let e := (homeomorphUnitSphereProd (E n)).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl _).prodCongr
      (ContractibleSpace.hequiv (Ioi (0 : ℝ)) Unit).some).trans
      (Homeomorph.prodUnique _ Unit).toHomotopyEquiv)
  have ho : IsSimplyConnected ({0}ᶜ : Set (E n)) := e.simplyConnectedSpace
  have h := (Homeomorph.subRight p).isSimplyConnected_preimage.mpr ho
  rwa [show Homeomorph.subRight p ⁻¹' ({0}ᶜ : Set (E n)) = {p}ᶜ by
    ext; simp [sub_eq_zero]] at h

/-- Stretch the coordinate normal to a wall to identify the open
half-space with the whole space. -/
private noncomputable def stretch (f : E n →L[ℝ] ℝ) (v : E n) (hv : f v = 1) (b : ℝ) :
    {x : E n // f x < b} ≃ₜ E n where
  toFun x := x.val + (Real.log (b - f x.val) - f x.val) • v
  invFun x := ⟨x + (b - Real.exp (f x) - f x) • v, by
    simp only [map_add, map_smul, hv, smul_eq_mul, mul_one]
    linarith [Real.exp_pos (f x)]⟩
  left_inv x := by
    apply Subtype.ext
    have e := Real.exp_log (sub_pos.mpr x.property)
    simp only [map_add, map_smul, hv, smul_eq_mul, mul_one, add_sub_cancel]
    rw [add_assoc, ← add_smul]
    ring_nf
    simp [e]
  right_inv x := by
    simp only [map_add, map_smul, hv, smul_eq_mul, mul_one, add_sub_cancel]
    rw [add_assoc, ← add_smul]
    ring_nf
    simp
  continuous_toFun := by
    have pos (x : {x : E n // f x < b}) : b - f x.val ≠ 0 := (sub_pos.mpr x.property).ne'
    fun_prop (disch := exact pos)
  continuous_invFun := by fun_prop

/-- Transfer the induction hypothesis to an open side of the wall. -/
private theorem side (P D : Set (E n)) (hp : P.Finite)
    (ih : ∀ Q : Set (E n), Q.Finite → Q.ncard < P.ncard → IsSimplyConnected Qᶜ)
    (e : D ≃ₜ E n) (miss : ∃ p ∈ P, p ∉ D) :
    IsSimplyConnected ((Subtype.val : ↥(Pᶜ : Set (E n)) → E n) ⁻¹' D) := by
  let S := (Subtype.val : D → E n) ⁻¹' P
  have hs : S.Finite := hp.preimage Subtype.val_injective.injOn
  have lt : S.ncard < P.ncard := by
    rw [← ncard_image_of_injective S Subtype.val_injective]
    unfold S
    rw [image_preimage_eq_inter_range, Subtype.range_val]
    obtain ⟨p, h, h'⟩ := miss
    exact ncard_lt_ncard ⟨inter_subset_left, fun H => h' (H h).2⟩ hp
  have good := ih (e '' S) (hs.image e) ((ncard_image_le hs).trans_lt lt)
  rw [← image_compl_eq e.bijective, e.isSimplyConnected_image] at good
  rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, image_preimage_eq_inter_range,
    Subtype.range_val, inter_comm]
  rw [← IsEmbedding.subtypeVal.isSimplyConnected_image] at good
  change IsSimplyConnected ((Subtype.val : D → E n) '' (Subtype.val ⁻¹' Pᶜ)) at good
  rwa [image_preimage_eq_inter_range, Subtype.range_val] at good

private theorem wall (P : Set (E n)) (hp : P.Finite) (h : P.Nontrivial) :
    ∃ (f : E n →L[ℝ] ℝ) (v : E n) (a b : ℝ), f v = 1 ∧ a < b ∧
      (∃ p ∈ P, f p ≤ a) ∧ (∃ p ∈ P, b ≤ f p) ∧
      ∀ p ∈ P, f p < b → f p ≤ a := by
  obtain ⟨p, hp', q, hq, ne⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by
    by_contra! h
    exact ne (by ext i; exact h i)
  let f : E n →L[ℝ] ℝ := EuclideanSpace.proj i
  obtain ⟨y, hy, max⟩ := hp.isCompact.exists_isMaxOn ⟨p, hp'⟩ f.continuous.continuousOn
  let L := P ∩ {z | f z < f y}
  have lower : L.Nonempty := by
    change f p ≠ f q at hi
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact ⟨p, hp', hlt.trans_le (max hq)⟩
    · exact ⟨q, hq, hgt.trans_le (max hp')⟩
  obtain ⟨z, hz, mz⟩ := (hp.inter_of_left _).isCompact.exists_isMaxOn lower
    f.continuous.continuousOn
  exact ⟨f, EuclideanSpace.single i 1, f z, f y, by simp [f], hz.2,
    ⟨z, hz.1, le_rfl⟩, ⟨y, hy, le_rfl⟩, fun p h₁ h₂ => mz ⟨h₁,h₂⟩⟩

/-- Step 1. Split off a highest layer by a wall. It suffices to choose
a coordinate separating two points: both open sides then have strictly
fewer punctures, even when several points share the highest coordinate. -/
theorem simple {n : ℕ} (hn : 3 ≤ n) (P : Set (EuclideanSpace ℝ (Fin n))) (hp : P.Finite) :
    SimplyConnectedSpace ↥(Pᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
  change IsSimplyConnected Pᶜ
  induction count : P.ncard using Nat.strong_induction_on generalizing P with
  | ind k ih =>
    by_cases h : P.Subsingleton
    · rcases h.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
      · rw [compl_empty]
        exact (Homeomorph.Set.univ (E n)).toHomotopyEquiv.simplyConnectedSpace
      · exact one hn p
    have smaller (Q : Set (E n)) (hq : Q.Finite) (lt : Q.ncard < P.ncard) :
        IsSimplyConnected Qᶜ := ih Q.ncard (lt.trans_eq count) Q hq rfl
    obtain ⟨f, v, a, b, hv, hab, ⟨p, hp', low⟩, ⟨q, hq, high⟩, gap⟩ :=
      wall P hp (not_subsingleton_iff.mp h)
    let X := ↥(Pᶜ : Set (E n))
    let U : Set X := {x | f x.val < b}
    let V : Set X := {x | a < f x.val}
    have hf : Continuous (fun x : X => f x.val) := f.continuous.comp continuous_subtypeVal
    have u : IsSimplyConnected U :=
      side P {x | f x < b} hp smaller (stretch f v hv b) ⟨q, hq, not_lt.mpr high⟩
    have w := side P {x | (-f) x < -a} hp smaller (stretch (-f) (-v) (by simp [hv]) (-a))
      ⟨p, hp', by simp [low]⟩
    have w' : IsSimplyConnected V := by
      simpa [V, preimage] using w
    refine join (isOpen_lt hf continuous_const) (isOpen_lt continuous_const hf) ?_ u w' ?_
    · refine eq_univ_of_forall fun x => ?_
      exact (lt_or_ge (f x.val) b).imp_right (fun h => hab.trans_le h)
    · let S : Set (E n) := {x | f x < b} ∩ {x | a < f x}
      have conv : Convex ℝ S := (convex_halfSpace_lt f.toLinearMap.isLinear b).inter
        (convex_halfSpace_gt f.toLinearMap.isLinear a)
      obtain ⟨c, hc, hc'⟩ := exists_between hab
      have ne : S.Nonempty := ⟨c • v, by simp [S, hv, hc, hc']⟩
      have hs := conv.contractibleSpace ne
      apply IsSimplyConnected.isPathConnected
      rw [← IsEmbedding.subtypeVal.isSimplyConnected_image]
      have eq : Subtype.val '' (U ∩ V) = S := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · intro hx
          exact ⟨⟨x, fun H => (not_lt.mpr (gap x H hx.1)) hx.2⟩, hx, rfl⟩
      rw [eq]
      exact SimplyConnectedSpace.ofContractible _

end Arche.Lessons.Astra.TopCellsPSurfacesOnTrust1.Loops

