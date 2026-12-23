import Mathlib
import Arche.Lessons.Loops.Sphere
import Arche.Lessons.Loops.BorsukUlam
noncomputable section
namespace Arche.Lessons.Loops.PlaneAndSpace
open scoped unitInterval
open Sphere Degree BorsukUlam NormedSpace
abbrev P (X : Type) [Zero X] := {x : X // x ≠ 0}
def base : P ℂ := ⟨1,one_ne_zero⟩
def turn : Path base base where
  toFun s := ⟨lap s,Circle.coe_ne_zero _⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [base])
  target' := Subtype.ext (by simp [base])

lemma nontrivialTurn : ¬ turn.Homotopic (Path.refl base) := by
  rintro ⟨H⟩
  let r (x : P ℂ) := direction x.val x.property
  have cr : Continuous r := by
    unfold r direction
    fun_prop (disch := simp)
  have rt (s) : r (turn s) = lap s := by
    apply Subtype.ext
    change (lap s : ℂ) / (‖(lap s : ℂ)‖ : ℂ) = _
    simp
  let u (p : I × I) := r (H p)
  obtain ⟨v,hv⟩ := descend (fun p : I × I => (p.1,lap p.2)) (by fun_prop)
    (fun ⟨t,z⟩ => by obtain ⟨s,rfl⟩ := onto z; exact ⟨(t,s),rfl⟩) u (by unfold u; fun_prop)
    (by rintro ⟨t,s⟩ ⟨t',s'⟩ h; obtain ⟨rfl,hh⟩ := Prod.mk.inj h
        exact ends (fun i => u (t,i)) (by simp [u]) s s' hh)
  let i := ContinuousMap.id Circle
  let k := ContinuousMap.const Circle (r base)
  have hom : i.Homotopic k := by
    refine ⟨⟨v,?_,?_⟩⟩
    · intro z; obtain ⟨s,rfl⟩ := onto z
      exact (hv (0,s)).trans (by simp [u,rt,i])
    · intro z; obtain ⟨s,rfl⟩ := onto z
      exact (hv (1,s)).trans (by simp [u,k])
  have a := compute i (a := fun s => s.val) continuous_subtypeVal (fun _ => rfl)
  have b := (extension_iff k).mp ⟨ContinuousMap.const _ (r base),fun _ => rfl⟩
  rw [invariant i k hom,b] at a
  simp at a

variable {n : ℕ}
def radial (x : P (E n)) : Sphere.S n :=
  ⟨NormedSpace.normalize x.val, by simp [norm_normalize x.property]⟩
def incl (x : Sphere.S n) : P (E n) :=
  ⟨x.val,norm_ne_zero_iff.mp (by rw [Sphere.unit]; norm_num)⟩

lemma contract (hn : 3 ≤ n) (x : P (E n)) (hx : ‖x.val‖ = 1) (a : Path x x) :
    a.Homotopic (Path.refl x) := by
  have cr : Continuous (radial (n := n)) := by
    unfold radial NormedSpace.normalize
    fun_prop (disch := exact fun x => norm_ne_zero_iff.mpr x.property)
  have ci : Continuous (incl (n := n)) := by unfold incl; fun_prop
  have he : x = incl (radial x) := Subtype.ext (normalize_eq_self_of_norm_eq_one hx).symm
  let b := a.map cr
  let c := (b.map ci).cast he he
  let k (p : I × I) := (1-p.1.val) + p.1.val * ‖(a p.2).val‖⁻¹
  have pos (p) : 0 < k p := by
    have h := norm_pos_iff.mpr (a p.2).property
    unfold k
    rcases p.1.property.2.eq_or_lt with e|e
    · rw [e]; simp [h]
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr e) (mul_nonneg p.1.property.1 (by positivity))
  have H : a.Homotopic c := by
    exact ⟨{
      toFun := fun p => ⟨k p • (a p.2).val,smul_ne_zero (pos p).ne' (a p.2).property⟩
      continuous_toFun := by
        unfold k
        fun_prop (disch := exact fun p => norm_ne_zero_iff.mpr (a p.2).property)
      map_zero_left := by intro s; apply Subtype.ext; simp [k]
      map_one_left := by intro s; apply Subtype.ext; simp [k]; rfl
      prop' := by
        intro t s hs
        apply Subtype.ext
        rcases hs with rfl | hs
        · simp [k,hx]
        obtain rfl : s = 1 := hs
        simp [k,hx] }⟩
  have h := (simply_connected_iff_loops_nullhomotopic.mp (sphereSimply hn)).2 _ b
  have h' := (h.map ⟨incl,ci⟩).pathCast he he
  apply H.trans
  convert h' using 1
  apply Path.ext; funext s
  exact he

/-- top.loops.plane-and-space.proof -/
theorem noHomeo (hn : 3 ≤ n) (f : ℂ ≃ₜ E n) : False := by
  let d := ‖f 1 - f 0‖
  have hd : d ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (f.injective.ne one_ne_zero))
  let F : C(P ℂ,P (E n)) := ⟨fun z => ⟨d⁻¹ • (f z.val - f 0),
    smul_ne_zero (inv_ne_zero hd) (sub_ne_zero.mpr (f.injective.ne z.property))⟩,by fun_prop⟩
  let G : C(P (E n),P ℂ) := ⟨fun y => ⟨f.symm (d • y.val + f 0),by
    intro he
    have h := congrArg f he
    rw [f.apply_symm_apply,add_eq_right] at h
    exact smul_ne_zero hd y.property h⟩,by fun_prop⟩
  have inv (z) : G (F z) = z := by
    apply Subtype.ext
    simp [F,G,smul_smul,hd]
  have len : ‖(F base).val‖ = 1 := by
    change ‖d⁻¹ • (f 1 - f 0)‖ = 1
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ d from norm_nonneg _)]
    exact inv_mul_cancel₀ hd
  have h := ((contract hn _ len (turn.map F.continuous)).map G).pathCast
    (inv base).symm (inv base).symm
  apply nontrivialTurn
  convert h using 1
  · ext s
    exact congrArg Subtype.val (inv (turn s)).symm
  · ext s
    exact congrArg Subtype.val (inv base).symm
end Arche.Lessons.Loops.PlaneAndSpace
