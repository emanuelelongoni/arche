import Mathlib
import Arche.Lessons.Loops.BorsukUlam
open scoped unitInterval ComplexConjugate
noncomputable section
namespace Arche.Lessons.Loops.HairyBall
open Degree BorsukUlam Lifting

def dot (u z : ℂ) := u.re*z.re + u.im*z.im
def rot (u z : ℂ) (b c : ℝ) := u - ((b / (1+c) : ℝ) : ℂ)*z

lemma length_rot (u z : ℂ) (b c : ℝ) (hc : 0 ≤ c)
    (hs : ‖z‖^2+c^2=1) (ht : dot u z + b*c = 0) :
    ‖rot u z b c‖^2 = ‖u‖^2 + b^2 := by
  have hn : 1+c ≠ 0 := by positivity
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, rot, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero] at hs ⊢
  unfold dot at ht
  field_simp
  linear_combination b^2 * hs - 2*b*(1+c)*ht

def side (r : ℝ) (d : Disc) : S :=
  if r = 1 then cap d else ⟨(d.val,-(cap d).val.2), by
    simp only [neg_sq]; exact (cap d).property⟩
lemma side_cont (r : ℝ) : Continuous (side r) := by
  unfold side
  split_ifs <;> fun_prop

def raw (v : S → ℂ × ℝ) (r : ℝ) (d : Disc) :=
  rot (v (side r d)).1 d.val (r*(v (side r d)).2) (cap d).val.2

lemma rim_raw (v : S → ℂ × ℝ) (r : ℝ) (z : Circle) :
    raw v r (boundary z) = (v (cap (boundary z))).1 -
      ((r*(v (cap (boundary z))).2 : ℝ) : ℂ)*z := by
  have h : side r (boundary z) = cap (boundary z) := by
    unfold side
    split <;> simp [cap, boundary]
  rw [raw,h,rot]
  simp [cap,boundary]

lemma degrees (p m w : C(Circle,Circle)) (hp : ∀ z, p z = z*w z)
    (hm : ∀ z, m z = -(z / w z)) :
    degree p = 1 + degree w ∧ degree m = 1 - degree w := by
  have a := compute p (a := fun s => s.val + angle w s) (by fun_prop)
    (fun s => by rw [eadd,angle_spec,hp]; rfl)
  have b := compute m (a := fun s => ell (-1) + (s.val - angle w s)) (by fun_prop)
    (fun s => by rw [eadd,sectionE,esub,angle_spec,hm,neg_one_mul]; rfl)
  simp at a b
  constructor <;> apply Int.cast_injective (α := ℝ) <;> push_cast <;> linarith [delta w]

/-- top.loops.hairy-ball.proof -/
theorem hairy (v : S → ℂ × ℝ) (cv : Continuous v)
    (tan : ∀ x, dot (v x).1 x.val.1 + (v x).2*x.val.2 = 0)
    (nz : ∀ x, v x ≠ 0) : False := by
  have good (r : ℝ) (hr : r = 1 ∨ r = -1) (d : Disc) :
      ‖raw v r d‖^2 = ‖(v (side r d)).1‖^2 + (v (side r d)).2^2 := by
    have ht := tan (side r d)
    unfold raw
    rw [length_rot _ d.val _ (cap d).val.2 (Real.sqrt_nonneg _) (cap d).property]
    · rcases hr with rfl | rfl <;> simp
    · rcases hr with rfl | rfl <;> simpa [side,cap,show (-1:ℝ) ≠ 1 by norm_num] using ht
  have nonzero (r : ℝ) (hr : r = 1 ∨ r = -1) (d : Disc) : raw v r d ≠ 0 := by
    intro he
    have h := good r hr d
    rw [he,norm_zero] at h
    apply nz (side r d)
    apply Prod.ext
    · apply norm_eq_zero.mp
      nlinarith [sq_nonneg (v (side r d)).2]
    · change _ = (0:ℝ)
      nlinarith [sq_nonneg ‖(v (side r d)).1‖]
  have cont (r : ℝ) : Continuous (raw v r) := by
    have cs := side_cont r
    have hn (d : Disc) : 1 + (cap d).val.2 ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _))
    unfold raw rot
    fun_prop (disch := exact hn _)
  let F (r : ℝ) (h : r = 1 ∨ r = -1) : C(Disc,Circle) :=
    ⟨fun d => direction _ (nonzero r h d),
      Continuous.subtype_mk ((cont r).div (by fun_prop) (by simp [nonzero r h])) _⟩
  let p : C(Circle,Circle) := ⟨_, (F 1 (.inl rfl)).continuous.comp cb⟩
  let m : C(Circle,Circle) := ⟨_, (F (-1) (.inr rfl)).continuous.comp cb⟩
  have hp := (extension_iff p).mp ⟨F 1 (.inl rfl), fun _ => rfl⟩
  have hm := (extension_iff m).mp ⟨F (-1) (.inr rfl), fun _ => rfl⟩
  let w : C(Circle,Circle) := ⟨fun z => p z / z, by fun_prop⟩
  have plus (z) : p z = z*w z := by simp [w]
  have minus (z) : m z = -(z / w z) := by
    have eq : ‖raw v (-1) (boundary z)‖ = ‖raw v 1 (boundary z)‖ := by
      have g := good (-1) (.inr rfl) (boundary z)
      have j := good 1 (.inl rfl) (boundary z)
      have he : side (-1) (boundary z) = side 1 (boundary z) := by simp [side,cap,boundary]
      rw [he] at g
      nlinarith [norm_nonneg (raw v (-1) (boundary z)), norm_nonneg (raw v 1 (boundary z))]
    have t := tan (cap (boundary z))
    simp [cap,boundary,dot] at t
    have rel : raw v (-1) (boundary z) * conj (z:ℂ) =
        -(conj (raw v 1 (boundary z) * conj (z:ℂ))) := by
      rw [rim_raw,rim_raw]
      apply Complex.ext <;> simp [cap,boundary] <;> linarith
    have H : m z / z = -(w z)⁻¹ := by
      apply Subtype.ext
      change (m z : ℂ) * (↑(z⁻¹) : ℂ) = -(↑((w z)⁻¹) : ℂ)
      rw [Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj]
      change raw v (-1) (boundary z) / _ * _ =
        -(conj (raw v 1 (boundary z) / (‖raw v 1 (boundary z)‖:ℂ) * (↑(z⁻¹) : ℂ)))
      rw [Circle.coe_inv_eq_conj, eq, div_mul_eq_mul_div, div_mul_eq_mul_div, rel,
        map_div₀, Complex.conj_ofReal, neg_div]
    rw [div_eq_iff_eq_mul] at H
    rw [H,neg_mul,mul_comm,div_eq_mul_inv]
  obtain ⟨a,b⟩ := degrees p m w plus minus
  omega
end Arche.Lessons.Loops.HairyBall
