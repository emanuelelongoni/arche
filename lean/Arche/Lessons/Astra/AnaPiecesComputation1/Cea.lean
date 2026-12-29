import Mathlib

namespace Arche.Lessons.Astra.AnaPiecesComputation1.Cea
noncomputable section
open InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Bounds (a : H →L[ℝ] H →L[ℝ] ℝ) (c C : ℝ) : Prop where
  pos : 0 < c
  le : c ≤ C
  upper : ∀ x y, |a x y| ≤ C*‖x‖*‖y‖
  lower : ∀ x, c*‖x‖^2 ≤ a x x

def Galerkin (a : H →L[ℝ] H →L[ℝ] ℝ) (f : H →L[ℝ] ℝ) (V : Submodule ℝ H) (p : H) :=
  p ∈ V ∧ ∀ v ∈ V, a p v = f v

def energy (a : H →L[ℝ] H →L[ℝ] ℝ) (v : H) := Real.sqrt (a v v)

variable {a : H →L[ℝ] H →L[ℝ] ℝ} {f : H →L[ℝ] ℝ} {c C : ℝ} {V : Submodule ℝ H} {u p : H}

lemma solve [CompleteSpace H] (ha : IsCoercive a) (f : H →L[ℝ] ℝ) :
    ∃! u : H, ∀ v, a u v = f v := by
  let z := (toDual ℝ H).symm f
  let L := ha.continuousLinearEquivOfBilin
  refine ⟨L.symm z, ?_, ?_⟩
  · intro v
    rw [← ha.continuousLinearEquivOfBilin_apply]
    change inner ℝ (L (L.symm z)) v = _
    rw [L.apply_symm_apply]
    exact toDual_symm_apply
  · intro y hy
    apply L.injective
    rw [L.apply_symm_apply]
    symm
    apply ha.unique_continuousLinearEquivOfBilin
    intro w
    rw [hy]
    exact toDual_symm_apply

lemma unique (ha : Bounds a c C) (f : H →L[ℝ] ℝ) (V : Submodule ℝ H)
    [FiniteDimensional ℝ V] : ∃! p, Galerkin a f V p := by
  let b := a.bilinearComp V.subtypeL V.subtypeL
  have hb : IsCoercive b := by
    refine ⟨c,ha.pos,fun x => ?_⟩
    rw [mul_assoc, ← sq]
    exact ha.lower x
  obtain ⟨x,hx,hy⟩ := solve hb (f.comp V.subtypeL)
  refine ⟨x,⟨x.property,fun v hv => hx ⟨v,hv⟩⟩,?_⟩
  intro y h
  exact congrArg Subtype.val (hy ⟨y,h.1⟩ (fun v => h.2 v v.property))

lemma orthogonal (hu : ∀ v, a u v = f v) (hp : Galerkin a f V p)
    (v : H) (hv : v ∈ V) : a (u-p) v = 0 := by
  simp [map_sub,hu,hp.2 v hv]

lemma estimate (ha : Bounds a c C) (hu : ∀ v, a u v = f v) (hp : Galerkin a f V p)
    (v : H) (hv : v ∈ V) : ‖u-p‖ ≤ C/c * ‖u-v‖ := by
  have hc := ha.pos
  have hC := hc.trans_le ha.le
  by_cases he : u-p = 0
  · rw [he,norm_zero]; positivity
  have ht : a (u-p) (u-p) = a (u-p) (u-v) := by
    conv => lhs; arg 2; rw [show u-p = (u-v)+(v-p) by abel]
    rw [map_add,orthogonal hu hp _ (V.sub_mem hv hp.1),add_zero]
  have h := (ha.lower (u-p)).trans (ht.le.trans ((le_abs_self _).trans (ha.upper _ _)))
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr he)).mp
  linarith

lemma nonneg (ha : Bounds a c C) (x : H) : 0 ≤ a x x :=
  (mul_nonneg ha.pos.le (sq_nonneg _)).trans (ha.lower x)

lemma vanish (ha : Bounds a c C) (x : H) (hx : a x x = 0) : x = 0 := by
  by_contra h
  exact (mul_pos ha.pos (pow_pos (norm_pos_iff.mpr h) 2)).not_ge ((ha.lower x).trans hx.le)

lemma symmetric (ha : Bounds a c C) (hu : ∀ v, a u v = f v) (hp : Galerkin a f V p)
    (hs : ∀ x y, a x y = a y x) (v : H) (hv : v ∈ V) :
    energy a (u-p) ≤ energy a (u-v) ∧ (energy a (u-p) = energy a (u-v) → v = p) ∧
    ‖u-p‖ ≤ Real.sqrt (C/c) * ‖u-v‖ := by
  have h := orthogonal hu hp (p-v) (V.sub_mem hp.1 hv)
  have h' := (hs (p-v) (u-p)).trans h
  have py : a (u-v) (u-v) = a (u-p) (u-p) + a (p-v) (p-v) := by
    rw [show u-v = (u-p)+(p-v) by abel]
    simp only [map_add,add_apply,h,h',add_zero,zero_add]
  have le : a (u-p) (u-p) ≤ a (u-v) (u-v) := by rw [py]; exact le_add_of_nonneg_right (nonneg ha _)
  refine ⟨Real.sqrt_le_sqrt le, ?_, ?_⟩
  · intro he
    have eq := congrArg (fun t : ℝ => t^2) he
    simp only [energy, Real.sq_sqrt (nonneg ha _)] at eq
    exact (sub_eq_zero.mp (vanish ha (p-v) (by linarith))).symm
  · have hc := ha.pos
    have hC := hc.trans_le ha.le
    have ht : ‖u-p‖^2 ≤ C/c * ‖u-v‖^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hc]
      linarith [ha.lower (u-p), (le_abs_self _).trans (ha.upper (u-v) (u-v))]
    have hsq := Real.sqrt_le_sqrt ht
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at hsq

theorem certificate (ha : Bounds a c C) (hu : ∀ v, a u v = f v) (V : Submodule ℝ H)
    [FiniteDimensional ℝ V] :
    (∃! p, Galerkin a f V p) ∧ ∀ p, Galerkin a f V p →
      (∀ v ∈ V, a (u-p) v = 0) ∧ (∀ v ∈ V, ‖u-p‖ ≤ C/c * ‖u-v‖) ∧
      ((∀ x y, a x y = a y x) → ∀ v ∈ V, energy a (u-p) ≤ energy a (u-v) ∧
        (energy a (u-p) = energy a (u-v) → v = p) ∧
        ‖u-p‖ ≤ Real.sqrt (C/c) * ‖u-v‖) :=
  ⟨unique ha f V,fun _ hp => ⟨orthogonal hu hp,estimate ha hu hp,symmetric ha hu hp⟩⟩

end
end Arche.Lessons.Astra.AnaPiecesComputation1.Cea
