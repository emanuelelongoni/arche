import Mathlib

open Filter Topology Function Set

namespace Arche.Lessons.Contractions.Perturbation

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

local notation "Op" => V →L[𝕜] V

def Inverts (A D : Op) := (∀ x, D (A x) = x) ∧ (∀ y, A (D y) = y)

def domain (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] :
    Set (V →L[𝕜] V) := {A | ∃ D, Inverts A D}

noncomputable def inverse (A : domain 𝕜 V) : Op := Classical.choose A.property

private lemma spec (A : domain 𝕜 V) : Inverts A.val (inverse A) :=
  Classical.choose_spec A.property

variable [CompleteSpace V]

/-- ana.contract.perturbation.proof, the contraction, inverse norm and difference estimate. -/
theorem perturb (A D B : Op) (hD : Inverts A D) (small : ‖D‖ * ‖B-A‖ < 1) :
    ∃ C : Op, Inverts B C ∧ ‖C‖ ≤ ‖D‖ / (1-‖D‖ * ‖B-A‖) ∧
      ‖C-D‖ ≤ ‖D‖^2 * ‖B-A‖ / (1-‖D‖ * ‖B-A‖) := by
  let q := ‖D‖ * ‖B-A‖
  have pq : 0 ≤ q := by unfold q; positivity
  have pos : 0 < 1-q := sub_pos.mpr small
  let L := D.comp (A-B)
  have bound : ‖L‖ ≤ q := by
    unfold L q
    rw [norm_sub_rev B A]
    exact D.opNorm_comp_le _
  have est (x : V) : ‖L x‖ ≤ q * ‖x‖ :=
    (L.le_opNorm x).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  let T := fun y x => D y + L x
  have equiv (y x : V) : T y x = x ↔ B x = y := by
    change D y + D (A x - B x) = x ↔ _
    rw [map_sub,hD.1 x]
    constructor
    · intro he
      have e : D (B x) = D y := by
        calc
          _ = D y + x - (D y + (x-D (B x))) := by abel
          _ = D y := by rw [he]; abel
      exact (hD.2 _).symm.trans ((congrArg A e).trans (hD.2 _))
    · intro he
      rw [he]
      abel
  have solve (y : V) : ∃! x, B x = y := by
    have hc : ContractingWith ⟨q,pq⟩ (T y) := by
      refine ⟨small,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
      intro x z
      unfold T
      rw [dist_eq_norm,add_sub_add_left_eq_sub,← map_sub,dist_eq_norm]
      exact est _
    exact ⟨_,(equiv y _).mp hc.fixedPoint_isFixedPt,
      fun x hx => hc.fixedPoint_unique ((equiv y x).mpr hx)⟩
  have bij : Bijective B :=
    ⟨fun x z h => (solve (B z)).unique h rfl,fun y => (solve y).exists⟩
  let E := LinearEquiv.ofBijective B.toLinearMap bij
  have right (y : V) : B (E.symm y) = y := E.apply_symm_apply y
  have estimate (y : V) : ‖E.symm y‖ ≤ ‖D‖ / (1-q) * ‖y‖ := by
    have h := norm_add_le (D y) (L (E.symm y))
    rw [show D y + L (E.symm y) = E.symm y from (equiv _ _).mpr (right y)] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ pos]
    nlinarith [D.le_opNorm y,est (E.symm y)]
  let C := E.symm.toLinearMap.mkContinuous (‖D‖ / (1-q)) estimate
  have inv : Inverts B C := ⟨fun x => E.symm_apply_apply x,right⟩
  have cb : ‖C‖ ≤ ‖D‖ / (1-q) := C.opNorm_le_bound (by positivity) estimate
  have identity : C-D = L.comp C := by
    ext y
    change C y - D y = D (A (C y) - B (C y))
    rw [map_sub,hD.1,inv.2]
  refine ⟨C,inv,cb,?_⟩
  rw [identity]
  refine (L.opNorm_comp_le C).trans ((mul_le_mul bound cb (norm_nonneg _) pq).trans ?_)
  unfold q
  exact le_of_eq (by ring)

/-- ana.contract.perturbation.proof, openness and continuity from the local bound. -/
theorem openContinuous (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [CompleteSpace V] :
    IsOpen (domain 𝕜 V) ∧ Continuous (inverse (𝕜 := 𝕜) (V := V)) := by
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro A hA
    obtain ⟨D,hD⟩ := hA
    have hc : Continuous (fun B : V →L[𝕜] V => ‖D‖ * ‖B-A‖) := by fun_prop
    have near := hc.continuousAt (x := A) |>.eventually
      (gt_mem_nhds (show ‖D‖ * ‖A-A‖ < 1 by simp))
    filter_upwards [near] with B hB
    obtain ⟨C,hC,_⟩ := perturb A D B hD hB
    exact ⟨C,hC⟩
  · apply continuous_iff_continuousAt.mpr
    intro A
    let D := inverse A
    let r := fun B : domain 𝕜 V => ‖B.val-A.val‖
    have lim : Tendsto r (𝓝 A) (𝓝 0) := by
      have hc : Continuous r := by unfold r; fun_prop
      simpa [r] using hc.tendsto A
    have qi := lim.const_mul ‖D‖
    rw [mul_zero] at qi
    have major := (lim.const_mul (‖D‖^2)).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub qi) (by norm_num)
    rw [mul_zero,zero_div] at major
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ major
    filter_upwards [qi.eventually (gt_mem_nhds zero_lt_one)] with B hb
    obtain ⟨C,hC,_,est⟩ := perturb A.val D B.val (spec A) hb
    have eq : inverse B = C := by
      ext y
      exact ((spec B).1 (C y)).symm ▸ (by rw [hC.2])
    rw [dist_eq_norm,eq]
    exact est

/-- ana.contract.perturbation.proof, quantitative and topological conclusions. -/
theorem stability (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [CompleteSpace V] :
    (∀ A D B : V →L[𝕜] V, Inverts A D → ‖D‖ * ‖B-A‖ < 1 →
      ∃ C : V →L[𝕜] V, Inverts B C ∧ ‖C‖ ≤ ‖D‖ / (1-‖D‖ * ‖B-A‖) ∧
        ‖C-D‖ ≤ ‖D‖^2 * ‖B-A‖ / (1-‖D‖ * ‖B-A‖)) ∧
    IsOpen (domain 𝕜 V) ∧ Continuous (inverse (𝕜 := 𝕜) (V := V)) :=
  ⟨perturb,openContinuous 𝕜 V⟩
