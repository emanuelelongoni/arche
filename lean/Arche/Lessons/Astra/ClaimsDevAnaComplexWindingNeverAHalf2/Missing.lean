import Mathlib
import Arche.Lessons.CStarAlgebras.Coburn

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf2.Missing
open Arche.Lessons.CStarAlgebras.Coburn Module
noncomputable section

def headPair : Seq →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun x i := x i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma head_onto : Function.Surjective headPair := by
  intro v
  refine ⟨v 0 • e 0 + v 1 • e 1, ?_⟩
  ext i
  change (v 0 • e 0 + v 1 • e 1 : Seq) i = v i
  fin_cases i <;> simp [e_apply]

def square := shift * shift

lemma square_range : LinearMap.range square.toLinearMap = LinearMap.ker headPair := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨y,rfl⟩
    ext i
    change shift (shift y) i = 0
    fin_cases i <;> rfl
  · intro h
    refine ⟨star shift (star shift x),?_⟩
    change shift (shift _) = x
    ext i
    match i with
    | 0 => exact (congrFun h 0).symm
    | 1 => exact (congrFun h 1).symm
    | i+2 => rw [shift_succ,shift_succ,star_shift_apply,star_shift_apply]

def mid : ℂ := 1/2

lemma mid_small : ‖mid‖ < 1 := by norm_num [mid]

lemma conv (x : Seq) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => x n * z ^ n) := by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left ‖x‖)
  intro n
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by simp) x n) (by positivity)

def ev (z : ℂ) (hz : ‖z‖ < 1) : Seq →ₗ[ℂ] ℂ where
  toFun x := ∑' n : ℕ, x n * z ^ n
  map_add' x y := by
    simp only [FunLike.coe_add, Pi.add_apply,add_mul]
    exact (conv x hz).tsum_add (conv y hz)
  map_smul' c x := by
    simp only [FunLike.coe_smul, Pi.smul_apply,smul_eq_mul, RingHom.id_apply,mul_assoc]
    exact tsum_mul_left

lemma ev_shift (x : Seq) {z : ℂ} (hz : ‖z‖ < 1) :
    ev z hz (shift x) = z * ev z hz x := by
  change ∑' n : ℕ, shift x n * z ^ n = z * ∑' n : ℕ, x n * z ^ n
  rw [(conv (shift x) hz).tsum_eq_zero_add,shift_zero,zero_mul,zero_add,← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [shift_succ,pow_succ]
  ring

lemma ev_basis {z : ℂ} (hz : ‖z‖ < 1) : ev z hz (e 0) = 1 := by
  change ∑' n : ℕ, e 0 n * z ^ n = 1
  rw [tsum_eq_single 0 (fun n hn => by simp [e_apply,hn])]
  simp [e_apply]

lemma ev_onto : Function.Surjective (ev mid mid_small) := by
  intro z
  exact ⟨z • e 0, by rw [map_smul,ev_basis,smul_eq_mul,mul_one]⟩

lemma small : ‖shift‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [shift_norm,one_mul]

lemma onto_of_unit (L : Seq →L[ℂ] Seq) (h : IsUnit L) : Function.Surjective L := by
  obtain ⟨u,rfl⟩ := h
  intro x
  refine ⟨u.inv x,?_⟩
  change (u.val * u.inv) x = x
  rw [u.val_inv]
  rfl

def outer := shift - (3:ℂ) • (1 : Seq →L[ℂ] Seq)
def innerFactor := (2:ℂ) • shift - (1 : Seq →L[ℂ] Seq)
def product := innerFactor * outer

lemma outer_onto : Function.Surjective outer := by
  have b : ‖(1/3:ℂ) • shift‖ < 1 := by
    rw [norm_smul]
    norm_num
    linarith [small]
  intro x
  obtain ⟨y,hy⟩ := onto_of_unit _ (isUnit_one_sub_of_norm_lt_one b) ((-1/3:ℂ) • x)
  change y - (1/3:ℂ) • shift y = _ at hy
  refine ⟨y,?_⟩
  change shift y - (3:ℂ) • y = x
  linear_combination (norm := module) (-3:ℂ) • hy

lemma mul_inner (x : Seq) {z : ℂ} (hz : ‖z‖ < 1) :
    ev z hz (innerFactor x) = (2*z-1)*ev z hz x := by
  change ev z hz ((2:ℂ) • shift x - x) = _
  rw [map_sub,map_smul,ev_shift,smul_eq_mul]
  ring

lemma mul_product (x : Seq) {z : ℂ} (hz : ‖z‖ < 1) :
    ev z hz (product x) = (2*z-1)*(z-3)*ev z hz x := by
  change ev z hz (innerFactor (outer x)) = _
  rw [mul_inner]
  change (2*z-1)*ev z hz (shift x - (3:ℂ) • x) = _
  rw [map_sub,map_smul,ev_shift,smul_eq_mul]
  ring

lemma product_range : LinearMap.range product.toLinearMap = LinearMap.ker (ev mid mid_small) := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨y,rfl⟩
    change ev mid mid_small (product y) = 0
    rw [mul_product]
    unfold mid
    ring
  intro hx
  have b : ‖(1/2:ℂ) • star shift‖ < 1 := by
    rw [norm_smul,show ‖star shift‖ = ‖shift‖ from ContinuousLinearMap.adjoint.norm_map shift]
    norm_num
    linarith [small]
  obtain ⟨y,hy⟩ := onto_of_unit _ (isUnit_one_sub_of_norm_lt_one b) ((1/2:ℂ) • star shift x)
  change y - (1/2:ℂ) • star shift y = _ at hy
  have e : star shift (innerFactor y - x) = 0 := by
    change star shift ((2:ℂ) • shift y - y - x) = 0
    rw [map_sub,map_sub,map_smul,show star shift (shift y) = y by
      ext i
      rw [star_shift_apply,shift_succ]]
    linear_combination (norm := module) (2:ℂ) • hy
  let r := innerFactor y - x
  have rc : r = r 0 • Arche.Lessons.CStarAlgebras.Coburn.e 0 := by
    ext i
    change r i = r 0 * Arche.Lessons.CStarAlgebras.Coburn.e 0 i
    cases i with
    | zero => simp [e_apply]
    | succ i =>
      have hr : r (i+1) = 0 := by
        rw [← star_shift_apply]
        change star shift (innerFactor y - x) i = 0
        rw [e]
        rfl
      simp [hr,e_apply]
  have rz : ev mid mid_small r = 0 := by
    unfold r
    rw [map_sub,mul_inner,hx]
    unfold mid
    ring
  rw [rc,map_smul,ev_basis,smul_eq_mul,mul_one] at rz
  rw [rz,zero_smul] at rc
  obtain ⟨v,hv⟩ := outer_onto y
  refine ⟨v,?_⟩
  change innerFactor (outer v) = x
  rw [hv]
  exact sub_eq_zero.mp rc

theorem certificate :
    (∀ (z : ℂ) (hz : ‖z‖ < 1) (x : Seq),
      HasSum (fun n : ℕ => x n * z^n) (ev z hz x) ∧
      ev z hz (square x) = z^2 * ev z hz x ∧
      ev z hz (product x) = (2*z-1)*(z-3)*ev z hz x) ∧
    Function.Surjective outer ∧
    (∀ x : Seq, x ∈ LinearMap.range square.toLinearMap ↔ x 0 = 0 ∧ x 1 = 0) ∧
    (∀ x : Seq, x ∈ LinearMap.range product.toLinearMap ↔ ev mid mid_small x = 0) ∧
    finrank ℂ (Seq ⧸ LinearMap.range square.toLinearMap) = 2 ∧
    finrank ℂ (Seq ⧸ LinearMap.range product.toLinearMap) = 1 := by
  refine ⟨fun z hz x => ⟨(conv x hz).hasSum,?_,mul_product x hz⟩,outer_onto,?_,?_,?_,?_⟩
  · change ev z hz (shift (shift x)) = _
    rw [ev_shift,ev_shift,sq,mul_assoc]
  · intro x
    rw [square_range,LinearMap.mem_ker]
    refine ⟨fun h => ⟨congrFun h 0,congrFun h 1⟩,fun h => ?_⟩
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  · intro x
    rw [product_range,LinearMap.mem_ker]
  · rw [square_range,(headPair.quotKerEquivOfSurjective head_onto).finrank_eq,
      Module.finrank_fin_fun]
  · rw [product_range,((ev mid mid_small).quotKerEquivOfSurjective ev_onto).finrank_eq,
      Module.finrank_self]
end
end Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf2.Missing
