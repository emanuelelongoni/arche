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
    simp only [lp.coeFn_add, Pi.add_apply,add_mul]
    exact (conv x hz).tsum_add (conv y hz)
  map_smul' c x := by
    simp only [lp.coeFn_smul, Pi.smul_apply,smul_eq_mul, RingHom.id_apply,mul_assoc]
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
