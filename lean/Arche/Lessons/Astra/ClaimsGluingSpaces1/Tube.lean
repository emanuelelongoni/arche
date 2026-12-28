import Arche.Lessons.Astra.ClaimsGluingSpaces1.Fork

namespace Arche.Lessons.Astra.ClaimsGluingSpaces1.Tube
open Complex
noncomputable section

abbrev Ival := Set.Icc (-(1/2):ℝ) (1/2)

def y (r : Ival) := Real.sqrt (1 - r.val^2/4)
def part (r : Ival) (b : Bool) := Complex.mk (r.val/2) (if b then y r else -y r)

lemma ypos (r : Ival) : 0 < 1 - r.val^2/4 := by
  nlinarith [r.property.1,r.property.2]

lemma part_unit (r : Ival) (b : Bool) : ‖part r b‖ = 1 := by
  have hy : y r ^ 2 = 1 - r.val^2/4 := Real.sq_sqrt (ypos r).le
  have hs : ‖part r b‖ ^ 2 = 1 := by
    rw [Complex.sq_norm,normSq_apply]
    cases b <;> simp [part] <;> nlinarith
  nlinarith [norm_nonneg (part r b)]

def tube (q : Circle × Ival) : Circle × Circle :=
  (⟨(q.1 : ℂ) * part q.2 true, mem_sphere_zero_iff_norm.mpr (by simp [part_unit])⟩,
   ⟨(q.1 : ℂ) * part q.2 false, mem_sphere_zero_iff_norm.mpr (by simp [part_unit])⟩)

lemma cont : Continuous tube := by
  unfold tube
  simp only [part,y,mk_eq_add_mul_I,Bool.false_eq_true, ↓reduceIte]
  fun_prop

lemma total_tube (q : Circle × Ival) : Fork.total (tube q) = (q.2.val:ℂ) * q.1 := by
  change (q.1:ℂ) * part q.2 true + q.1 * part q.2 false = _
  rw [← mul_add,mul_comm]
  congr 1
  apply Complex.ext <;> simp [part]

lemma length (q : Circle × Ival) : ‖Fork.total (tube q)‖ = |q.2.val| := by
  simp [total_tube]

lemma inj : Function.Injective tube := by
  intro p q h
  have ha : |p.2.val| = |q.2.val| := by rw [← length, h, length]
  have hy : y p.2 = y q.2 := by
    unfold y
    rw [← sq_abs,ha,sq_abs]
  have hs := congrArg Fork.total h
  rw [total_tube,total_tube] at hs
  have he : (p.1 : ℂ) * part p.2 true = q.1 * part q.2 true :=
    congrArg (fun z : Circle × Circle => (z.1 : ℂ)) h
  have hp : (p.1 : ℂ) = q.1 := by
    simp only [part,↓reduceIte,mk_eq_add_mul_I,hy] at he
    push_cast at he
    apply mul_right_cancel₀ (show (↑(y q.2) : ℂ)*I ≠ 0 from mul_ne_zero
      (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ypos _)).ne') I_ne_zero)
    linear_combination he - hs/2
  rw [hp] at hs
  exact Prod.ext (Circle.ext hp)
    (Subtype.ext (ofReal_injective (mul_right_cancel₀ (Circle.coe_ne_zero _) hs)))

private lemma same (p q : Circle × Circle) (h : Fork.total p = Fork.total q)
    (hf : (p.1:ℂ) = q.1) : p = q := by
  unfold Fork.total at h
  rw [hf] at h
  exact Prod.ext (Circle.ext hf) (Circle.ext (add_left_cancel h))

lemma sheet (q : Circle × Ival) (b : Bool)
    (h : if b then 0 < q.2.val else q.2.val < 0) :
    tube q = Fork.pt ((q.2.val:ℂ)*q.1) b := by
  let z : ℂ := (q.2.val:ℂ)*q.1
  have hn : ‖z‖ = |q.2.val| := by simp [z]
  have hp : 0 < ‖z‖ := by
    rw [hn,abs_pos]
    split at h <;> linarith
  have hu : ‖z‖ ≤ 2 := by
    rw [hn,abs_le]
    constructor <;> linarith [q.2.property.1,q.2.property.2]
  refine same _ _ ((total_tube q).trans (Fork.total_pt z b hp hu).symm) ?_
  have hh : |q.2.val| * Fork.ht z = y q.2 := by
    apply (sq_eq_sq₀ (by unfold Fork.ht; positivity) (by unfold y; positivity)).mp
    rw [mul_pow,Fork.sq z hp hu,← hn,y,Real.sq_sqrt (ypos _).le]
    rw [mul_sub, mul_one_div_cancel (by positivity),hn,sq_abs]
    ring
  change _ = ((Fork.pt z b).1:ℂ)
  rw [Fork.pt, dite_eq_left ⟨hp,hu⟩]
  change (q.1 : ℂ) * part q.2 true = Fork.arm z b
  rw [Fork.arm]
  unfold z at *
  rw [mul_comm (↑q.2.val:ℂ) (q.1:ℂ),mul_assoc]
  rw [mul_comm (q.1:ℂ) (↑q.2.val:ℂ)]
  congr 1
  cases b
  · simp at h
    rw [abs_of_neg h] at hh
    apply Complex.ext <;> simp [part] <;> linarith
  · simp at h
    rw [abs_of_pos h] at hh
    apply Complex.ext <;> simp [part] <;> linarith

lemma pos (q : Circle × Ival) (h : 0 < q.2.val) :
    tube q = Fork.pt ((q.2.val:ℂ)*q.1) true := sheet q true h

lemma neg (q : Circle × Ival) (h : q.2.val < 0) :
    tube q = Fork.pt ((q.2.val:ℂ)*q.1) false := sheet q false h

lemma covers (p : Circle × Circle) (h : ‖Fork.total p‖ ≤ 1/2) : ∃ q, tube q = p := by
  by_cases hp : Fork.total p = 0
  · let r : Ival := ⟨0, by norm_num⟩
    let u : Circle := ⟨(p.1:ℂ) / I, mem_sphere_zero_iff_norm.mpr (by simp)⟩
    refine ⟨(u,r),same _ _ ?_ ?_⟩
    · rw [total_tube,hp]
      simp [r]
    · change (p.1:ℂ)/I * part r true = _
      rw [show part r true = I by apply Complex.ext <;> simp [part,y,r]]
      exact div_mul_cancel₀ _ I_ne_zero
  obtain ⟨b,hb⟩ := Fork.cover p hp
  have hn := norm_pos_iff.mpr hp
  let r : Ival := ⟨if b then ‖Fork.total p‖ else -‖Fork.total p‖,
    by cases b <;> simp <;> constructor <;> linarith⟩
  have ha : |r.val| = ‖Fork.total p‖ := by cases b <;> simp [r]
  have nz : (r.val:ℂ) ≠ 0 := by
    exact ofReal_ne_zero.mpr (abs_pos.mp (ha.symm ▸ hn))
  let u : Circle := ⟨Fork.total p / r.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,ha,div_self hn.ne'])⟩
  refine ⟨(u,r),?_⟩
  rw [sheet (u,r) b (by cases b <;> simp [r,hn])]
  change Fork.pt ((r.val:ℂ)*(Fork.total p / r.val)) b = p
  rw [mul_div_cancel₀ _ nz,hb]

end
end Arche.Lessons.Astra.ClaimsGluingSpaces1.Tube
