import Mathlib
import Arche.Lessons.Next.N11Portraits.Corners
import Arche.Lessons.GroupProofs.ProductsSemidirect2.Polygon

namespace Arche.Lessons.Astra.ZooDihedralGroups1.Geometry
open DihedralGroup Subgroup Real
open Arche.Lessons.Next.N11Portraits.PolygonGroup Arche.Lessons.Next.N11Portraits.Corners
open Arche.Lessons.GroupProofs.ProductsSemidirect2.Polygon hiding r
noncomputable section

variable {n : ℕ}

abbrev ρ (n : ℕ) := (r 1 : DihedralGroup n)
abbrev σ (n : ℕ) := (sr 0 : DihedralGroup n)

lemma twist (k b : ℤ) :
    ρ n ^ k * σ n ^ b = σ n ^ b * ρ n ^ (if Even b then k else -k) := by
  have two : σ n ^ (2 : ℤ) = 1 := by rw [zpow_ofNat,pow_two,sr_mul_self]
  split
  · next hb =>
      obtain ⟨m,hm⟩ := hb
      rw [hm,← two_mul,zpow_mul,two,one_zpow,mul_one,one_mul]
  · next hb =>
      obtain ⟨m,hm⟩ := Int.not_even_iff_odd.mp hb
      rw [hm,zpow_add,zpow_mul,two,one_zpow,zpow_one,one_mul]
      simp [ρ,σ]

lemma rule (a b k l : ℤ) : (σ n ^ a * ρ n ^ k) * (σ n ^ b * ρ n ^ l) =
    σ n ^ (a+b) * ρ n ^ ((if Even b then k else -k) + l) := by
  rw [zpow_add,zpow_add,← mul_assoc,mul_assoc (σ n ^ a),twist]
  simp only [mul_assoc]

lemma rotations (k : ZMod n) : r k ∈ zpowers (ρ n) := by
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective k
  exact ⟨j,r_one_zpow j⟩

lemma outside (k : ZMod n) : sr k ∉ zpowers (ρ n) := by
  rintro ⟨j,h⟩
  simp [ρ] at h

lemma generated (k : ZMod n) : Subgroup.closure {ρ n,sr k} = ⊤ := by
  let H := Subgroup.closure {ρ n,sr k}
  have hr : zpowers (ρ n) ≤ H := zpowers_le.mpr (subset_closure (by simp))
  apply eq_top_iff.mpr
  rintro (j | j) _
  · exact hr (rotations j)
  · simpa using H.mul_mem (subset_closure (show sr k ∈ ({ρ n,sr k} : Set _) by simp))
      (hr (rotations (j-k)))

variable [NeZero n]

lemma complement :
    (zpowers (ρ n)).index = 2 ∧ (zpowers (ρ n)).Normal ∧
    IsComplement' (zpowers (ρ n)) (zpowers (σ n)) := by
  have hi : (zpowers (ρ n)).index = 2 := by
    have h := (zpowers (ρ n)).index_mul_card
    rw [Nat.card_zpowers,ρ,orderOf_r_one,DihedralGroup.nat_card] at h
    exact mul_right_cancel₀ (NeZero.ne n) h
  refine ⟨hi,normal_of_index_eq_two hi,isComplement'_of_card_mul_and_disjoint ?_ ?_⟩
  · rw [Nat.card_zpowers,Nat.card_zpowers,ρ,σ,orderOf_r_one,orderOf_sr,
      DihedralGroup.nat_card,mul_comm]
  · rw [Subgroup.disjoint_def]
    rintro g hg ⟨m,rfl⟩
    have two : σ n ^ (2 : ℤ) = 1 := by rw [zpow_ofNat,pow_two,sr_mul_self]
    change σ n ^ m ∈ zpowers (ρ n) at hg
    change σ n ^ m = 1
    rcases Int.even_or_odd m with ⟨a,ha⟩ | ⟨a,ha⟩
    · rw [ha,← two_mul,zpow_mul,two,one_zpow]
    · rw [ha,zpow_add,zpow_mul,two,one_zpow,zpow_one,one_mul] at hg
      exact False.elim (outside 0 hg)

/-- The plane is represented by y + ix for the point (x,y). -/
def plane (n : ℕ) [NeZero n] : DihedralGroup n →* (ℂ ≃ᵢ ℂ) where
  toFun
    | .r i => rot i
    | .sr i => ref * rot i
  map_one' := by
    apply IsometryEquiv.ext
    intro z
    change v (0 : ZMod n) * z = z
    rw [v_zero,one_mul]
  map_mul' := by
    rintro (i | i) (j | j) <;> apply IsometryEquiv.ext <;> intro z <;>
      simp [IsometryEquiv.mul_apply,rot_apply,ref_apply,sub_eq_add_neg,v_add,v_neg] <;> ring

lemma plane_injective : Function.Injective (plane n) := by
  apply (injective_iff_map_eq_one _).mpr
  rintro (i | i) h
  · have h1 := DFunLike.congr_fun h (1 : ℂ)
    change v i * 1 = 1 at h1
    rw [mul_one] at h1
    rw [v_injective (h1.trans v_zero.symm),r_zero]
  · have h1 := DFunLike.congr_fun h (1 : ℂ)
    have hI := DFunLike.congr_fun h Complex.I
    change starRingEnd ℂ (v i * 1) = 1 at h1
    change starRingEnd ℂ (v i * Complex.I) = Complex.I at hI
    rw [mul_one] at h1
    rw [map_mul,h1,one_mul] at hI
    have := congrArg Complex.im hI
    norm_num at this

lemma plane_range (hn : 3 ≤ n) : (plane n).range = D n := by
  have : Finite (D n) := Nat.finite_of_card_ne_zero (by rw [card_D hn]; positivity)
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨i | i,rfl⟩
    · exact rot_mem i
    · exact (D n).mul_mem ref_mem (rot_mem i)
  · rw [card_D hn,← Nat.card_congr (MonoidHom.ofInjective plane_injective).toEquiv,
      DihedralGroup.nat_card]

abbrev Vec := Fin 2 → ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
def xy (z : ℂ) : Vec := ![z.im,z.re]
def theta (n : ℕ) (k : ℤ) := 2 * π * k / n
def cw (t : ℝ) : Mat := !![cos t,sin t;-sin t,cos t]
def mirrorMat (t : ℝ) : Mat := !![-cos t,-sin t;-sin t,cos t]
def u (a : ℝ) : Vec := ![-sin a,cos a]
def w (a : ℝ) : Vec := ![cos a,sin a]

open Matrix

lemma vertex_int (k : ℤ) :
    xy (v (k : ZMod n)) = ![sin (theta n k),cos (theta n k)] := by
  have aux (j : ℕ) : v (j : ZMod n) = Complex.exp (theta n j * Complex.I) := by
    rw [v_natCast,ζ,← Complex.exp_natCast_mul]
    congr 1
    unfold theta
    push_cast
    ring
  cases k with
  | ofNat j =>
    rw [show (Int.ofNat j : ZMod n) = (j : ZMod n) from Int.cast_natCast _,aux]
    simp [xy,Complex.exp_mul_I]
    exact ⟨rfl,rfl⟩
  | negSucc j =>
    rw [show Int.negSucc j = -(↑(j+1) : ℤ) by omega,Int.cast_neg,Int.cast_natCast,v_neg,aux]
    have neg : theta n (-(↑(j+1) : ℤ)) = - theta n (j+1 : ℕ) := by
      unfold theta
      push_cast
      ring
    rw [neg]
    simp [xy,Complex.exp_mul_I]
    exact ⟨rfl,rfl⟩

lemma matrices (k : ℤ) (z : ℂ) :
    xy (plane n (ρ n ^ k) z) = cw (theta n k) *ᵥ xy z ∧
    xy (plane n (σ n * ρ n ^ k) z) = mirrorMat (theta n k) *ᵥ xy z := by
  have h := vertex_int (n := n) k
  have hi : (v (k : ZMod n)).im = sin (theta n k) := congrFun h 0
  have hr : (v (k : ZMod n)).re = cos (theta n k) := congrFun h 1
  rw [ρ,r_one_zpow,σ,sr_mul_r,zero_add]
  change xy (v (k : ZMod n) * z) = _ ∧ xy (starRingEnd ℂ (v (k : ZMod n) * z)) = _
  constructor <;> ext i <;> fin_cases i <;>
    simp [xy,cw,mirrorMat,mulVec,dotProduct,Fin.sum_univ_two,hi,hr] <;> ring

lemma cw_mul (a b : ℝ) : cw a * cw b = cw (a+b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cw,Matrix.mul_apply,Fin.sum_univ_two,sin_add,cos_add] <;> ring

lemma cw_pow (n k : ℕ) : cw (theta n 1)^k = cw (theta n k) := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [theta,cw]
  | succ k ih =>
    rw [pow_succ,ih,cw_mul]
    congr 1
    unfold theta
    push_cast
    ring

lemma reflection (a : ℝ) :
    mirrorMat (2*a) = !![-1,0;0,1] * cw (2*a) ∧
    (mirrorMat (2*a))ᵀ = mirrorMat (2*a) ∧
    (cw (2*a)).det = 1 ∧ (mirrorMat (2*a)).det = -1 ∧
    u a = cw (-a) *ᵥ ![0,1] ∧
    (∀ x y : ℝ, mirrorMat (2*a) *ᵥ (x • u a + y • w a) = x • u a - y • w a) ∧
    (∀ v : Vec, mirrorMat (2*a) *ᵥ v = v ↔ ∃ x : ℝ, v = x • u a) := by
  have t := sin_sq_add_cos_sq a
  have action (x y : ℝ) :
      mirrorMat (2*a) *ᵥ (x • u a + y • w a) = x • u a - y • w a := by
    ext i
    fin_cases i <;>
      simp [mirrorMat,u,w,mulVec,dotProduct,Fin.sum_univ_two,two_mul,sin_add,cos_add]
    · linear_combination (-x*sin a-y*cos a) * t
    · linear_combination (x*cos a-y*sin a) * t
  refine ⟨?_,?_,?_,?_,?_,action,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mirrorMat,cw,Matrix.mul_apply,Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · simp [cw,det_fin_two]
    nlinarith [sin_sq_add_cos_sq (2*a)]
  · simp [mirrorMat,det_fin_two]
    nlinarith [sin_sq_add_cos_sq (2*a)]
  · ext i
    fin_cases i <;> simp [u,cw,mulVec,dotProduct,Fin.sum_univ_two]
  intro v
  constructor
  · intro h
    let x := -sin a*v 0 + cos a*v 1
    let y := cos a*v 0 + sin a*v 1
    have d : v = x • u a + y • w a := by
      ext i
      fin_cases i <;> simp [x,y,u,w]
      · linear_combination -v 0*t
      · linear_combination -v 1*t
    rw [d,action] at h
    have e := congrFun h 0
    have f := congrFun h 1
    simp [u,w] at e f
    have hy : y = 0 := by
      linear_combination - (cos a / 2) * e - (sin a / 2) * f - y*t
    exact ⟨x,by simpa [hy] using d⟩
  · rintro ⟨x,rfl⟩
    simpa using action x 0

def list (n : ℕ) (b : Bool) (k : ZMod n) : DihedralGroup n :=
  if b then σ n * ρ n ^ k.val else ρ n ^ k.val

lemma listing : Function.Bijective (fun p : Bool × ZMod n => list n p.1 p.2) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [Nat.card_prod,Nat.card_zmod,DihedralGroup.nat_card]; simp⟩
  rintro ⟨b,i⟩ ⟨d,j⟩
  cases b <;> cases d <;> simp [list,ρ,σ]

def AngleFacts (n : ℕ) (k : ℤ) : Prop :=
  let t := theta n k
  let a := t/2
  mirrorMat t = !![-1,0;0,1] * cw t ∧
  (mirrorMat t)ᵀ = mirrorMat t ∧ (cw t).det = 1 ∧ (mirrorMat t).det = -1 ∧
  u a = cw (-a) *ᵥ ![0,1] ∧
  (∀ x y : ℝ, mirrorMat t *ᵥ (x • u a + y • w a) = x • u a - y • w a) ∧
  (∀ v : Vec, mirrorMat t *ᵥ v = v ↔ ∃ x : ℝ, v = x • u a)

omit [NeZero n] in
lemma facts (k : ℤ) : AngleFacts n k := by
  simpa only [AngleFacts,two_mul,add_halves] using reflection (theta n k / 2)

theorem normal_form (n : ℕ) [NeZero n] :
    orderOf (ρ n) = n ∧ orderOf (σ n) = 2 ∧ σ n * ρ n * σ n = (ρ n)⁻¹ ∧
    Function.Bijective (fun p : Bool × ZMod n => list n p.1 p.2) ∧
    (∀ a b k l : ℤ, (σ n ^ a * ρ n ^ k) * (σ n ^ b * ρ n ^ l) =
      σ n ^ (a+b) * ρ n ^ ((if Even b then k else -k) + l)) ∧
    (∀ k : ℤ, ρ n ^ k * σ n = σ n * ρ n ^ (-k) ∧ orderOf (σ n * ρ n ^ k) = 2) ∧
    (∀ i j : ℤ, (σ n * ρ n ^ i) * (σ n * ρ n ^ j) = ρ n ^ (j-i) ∧
      theta n (j-i) = 2 * (π * (j-i : ℝ) / n)) ∧
    ((zpowers (ρ n)).index = 2 ∧ (zpowers (ρ n)).Normal ∧
      IsComplement' (zpowers (ρ n)) (zpowers (σ n))) ∧
    Function.Injective (plane n) ∧ (3 ≤ n → (plane n).range = D n) ∧
    (∀ k : ℕ, cw (theta n 1)^k = cw (theta n k)) ∧
    (∀ k : ℤ, AngleFacts n k ∧ ∀ z : ℂ,
      xy (plane n (ρ n ^ k) z) = cw (theta n k) *ᵥ xy z ∧
      xy (plane n (σ n * ρ n ^ k) z) = mirrorMat (theta n k) *ᵥ xy z) ∧
    cw (theta 1 1) = 1 ∧ cw (theta 2 1) = -1 ∧
    mirrorMat (theta 2 1) = !![1,0;0,-1] := by
  refine ⟨orderOf_r_one,orderOf_sr _,by simp [σ,ρ],listing,rule,?_,?_,complement,
    plane_injective,plane_range,cw_pow n,fun k => ⟨facts k,matrices k⟩,?_,?_,?_⟩
  · intro k
    simp [ρ,σ,orderOf_sr]
  · intro i j
    simp [ρ,σ,theta]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [cw,theta]
  · rw [show theta 2 1 = π by norm_num [theta]]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [cw]
  · rw [show theta 2 1 = π by norm_num [theta]]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mirrorMat]

end
end Arche.Lessons.Astra.ZooDihedralGroups1.Geometry
