import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight1.Stretched
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev I := Fin 6

def points (r s t : ℝ) : I → E := ![
  !₂[r,0,t], !₂[r/2,s,-t], !₂[-r/2,s,t],
  !₂[-r,0,-t], !₂[-r/2,-s,t], !₂[r/2,-s,-t]]

def P (r t : ℝ) := points r (Real.sqrt 3 * r / 2) t

def adj (i j : I) : Prop := j = i+1 ∨ j = i-1
instance (i j : I) : Decidable (adj i j) := by unfold adj; infer_instance

def Matching (m : I → I) := Function.Involutive m ∧ ∀ i, adj i (m i)
def Keeps (r t : ℝ) (m : I → I) (F : E ≃ᵢ E) := ∃ σ : Equiv.Perm I,
  (∀ i, F (P r t i) = P r t (σ i)) ∧ ∀ i, σ (m i) = m (σ i)

def direction (F : E ≃ᵢ E) := LinearMap.det F.toRealLinearIsometryEquiv.toLinearEquiv.toLinearMap

lemma dir_comp (F G : E ≃ᵢ E) : direction (F.trans G) = direction G * direction F := by
  have e : (F.trans G).toRealLinearIsometryEquiv =
      F.toRealLinearIsometryEquiv.trans G.toRealLinearIsometryEquiv := by
    ext x : 1
    rw [LinearIsometryEquiv.trans_apply, IsometryEquiv.toRealLinearIsometryEquiv_apply F,
      map_sub,IsometryEquiv.toRealLinearIsometryEquiv_apply,IsometryEquiv.toRealLinearIsometryEquiv_apply,
      IsometryEquiv.toRealLinearIsometryEquiv_apply]
    simp [IsometryEquiv.trans_apply]
  unfold direction
  rw [e]
  exact LinearMap.det_comp _ _

set_option maxHeartbeats 1200000 in
lemma edge_dist {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (h : 2*t^2 ≠ r^2) (i j : I) :
    dist (P r t i) (P r t j) ^ 2 = r^2 + 4*t^2 ↔ adj i j := by
  generalize hs : Real.sqrt 3 * r / 2 = s
  have e : 4*s^2 = 3*r^2 := by rw [← hs,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]; ring
  unfold P
  rw [hs,dist_eq_norm_sub,EuclideanSpace.norm_sq_eq]
  have a := sq_pos_of_pos hr
  have b := sq_pos_of_pos ht
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [points,Fin.sum_univ_succ] <;> first | linarith | (intro q; apply h; linarith)

def orient (r s t : ℝ) (i j k : I) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![points r s t i,points r s t j,points r s t k]

def walks (i j k : I) :=
  (i=0 ∧ j=1 ∧ k=2) ∨ (i=2 ∧ j=3 ∧ k=4) ∨ (i=4 ∧ j=5 ∧ k=0) ∨
  (i=1 ∧ j=0 ∧ k=5) ∨ (i=3 ∧ j=2 ∧ k=1) ∨ (i=5 ∧ j=4 ∧ k=3)

lemma sign (r s t : ℝ) {i j k : I} (w : walks i j k) : orient r s t i j k = 3*r*s*t := by
  rcases w with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp [orient,Module.Basis.det_apply,Matrix.det_fin_three,Module.Basis.toMatrix_apply,points] <;> ring

lemma alternating {m : I → I} (hm : Matching m) (i : I) :
    (m (i+1) = i+1+1) ↔ m i ≠ i+1 := by
  obtain ⟨inv,adjacent⟩ := hm
  have back : m (i+1) = i ↔ m i = i+1 := by
    constructor
    · intro h; exact (congrArg m h.symm).trans (inv _)
    · intro h; rw [← h,inv]
  have a := adjacent (i+1)
  rw [adj,add_sub_cancel_right] at a
  rw [Ne,← back]
  exact ⟨fun h g => (by decide : ∀ i : I, i+1+1 ≠ i) i (h.symm.trans g),a.resolve_right⟩

lemma legal {m : I → I} (hm : Matching m) {i j k : I}
    (a : adj i j) (b : adj j k) (c : i ≠ k) (e : m 0 = 1 ↔ m i = j) : walks i j k := by
  have d (l : I) : m l = l+1 ↔ (m 0 = 1 ↔ l.val % 2 = 0) := by
    have d1 : m 1 = 2 ↔ m 0 ≠ 1 := alternating hm 0
    have d2 : m 2 = 3 ↔ m 1 ≠ 2 := alternating hm 1
    have d3 : m 3 = 4 ↔ m 2 ≠ 3 := alternating hm 2
    have d4 : m 4 = 5 ↔ m 3 ≠ 4 := alternating hm 3
    have d5 : m 5 = 0 ↔ m 4 ≠ 5 := alternating hm 4
    fin_cases l <;> norm_num <;> tauto
  have w : (j = i+1 ↔ i.val % 2 = 0) := by
    have x := d i
    rcases a with rfl|rfl
    · tauto
    · have y := hm.2 i
      unfold adj at y
      have q : i-1 ≠ i+1 := (by decide : ∀ i : I, i-1 ≠ i+1) i
      grind
  exact (by unfold walks adj; decide : ∀ i j k : I, adj i j → adj j k → i ≠ k →
     (j = i+1 ↔ i.val % 2 = 0) → walks i j k) i j k a b c w

lemma rotations {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (h : 2*t^2 ≠ r^2)
    {m : I → I} (hm : Matching m) (F : E ≃ᵢ E) (hf : Keeps r t m F) :
    F 0 = 0 ∧ direction F = 1 := by
  obtain ⟨σ,perm,pairs⟩ := hf
  have adjσ (i j : I) (a : adj i j) : adj (σ i) (σ j) := by
    rw [← edge_dist hr ht h,← perm,← perm,F.dist_eq]
    exact (edge_dist hr ht h i j).mpr a
  have w := legal hm (adjσ 0 1 (by decide)) (adjσ 1 2 (by decide))
    (σ.injective.ne (by decide)) (by rw [← pairs,σ.injective.eq_iff])
  have ctr : F 0 = 0 := by
    have z : ∑ i, P r t i = 0 := by
      ext j; fin_cases j <;> simp [P,points,Fin.sum_univ_succ]; ring
    have e := map_sum F.toRealLinearIsometryEquiv (P r t) Finset.univ
    rw [z,map_zero] at e
    simp_rw [IsometryEquiv.toRealLinearIsometryEquiv_apply,perm] at e
    rw [Finset.sum_sub_distrib,Equiv.sum_comp σ,z,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,zero_sub,eq_neg_iff_add_eq_zero,zero_add,← Nat.cast_smul_eq_nsmul ℝ] at e
    exact (smul_eq_zero.mp e).resolve_left (by norm_num)
  refine ⟨ctr,?_⟩
  let s := Real.sqrt 3 * r / 2
  let L := F.toRealLinearIsometryEquiv.toLinearEquiv.toLinearMap
  let v : Fin 3 → E := ![P r t 0,P r t 1,P r t 2]
  have e : L ∘ v = ![P r t (σ 0),P r t (σ 1),P r t (σ 2)] := by
    have f (i) : L (P r t i) = P r t (σ i) := by
      change F.toRealLinearIsometryEquiv _ = _
      rw [IsometryEquiv.toRealLinearIsometryEquiv_apply,perm,ctr,sub_zero]
    funext i
    fin_cases i
    · exact f 0
    · exact f 1
    · exact f 2
  have d := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det_comp L v
  rw [e] at d
  change orient r s t (σ 0) (σ 1) (σ 2) = direction F * orient r s t 0 1 2 at d
  rw [sign r s t w,sign r s t (by unfold walks; decide : walks 0 1 2)] at d
  exact mul_right_cancel₀ (show 3*r*s*t ≠ 0 by unfold s; positivity)
    (d.symm.trans (one_mul _).symm)

/-- Coordinates are centred on the hexagon. A matching is the fixed-point-free
involution taking each place to its clamped neighbour. -/
theorem certificate (r t : ℝ) (hr : 0 < r) (ht : 0 < t) (h : 2*t^2 ≠ r^2)
    (m : I → I) (hm : Matching m) :
    (∀ F : E ≃ᵢ E, Keeps r t m F → F 0 = 0 ∧ direction F = 1) ∧
    ∀ M T : E ≃ᵢ E, direction M = -1 → direction T = 1 → ¬ Keeps r t m (M.trans T) := by
  refine ⟨rotations hr ht h hm,fun M T dm dt e => ?_⟩
  have q := (rotations hr ht h hm _ e).2
  rw [dir_comp,dm,dt] at q
  norm_num at q

end Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight1.Stretched
