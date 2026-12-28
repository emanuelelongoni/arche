import Mathlib

open Set
noncomputable section
namespace Arche.Lessons.Astra.PhysForce1.TwoBodies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def center (m n : ℝ) (x y : E) := (m+n)⁻¹ • (m • x + n • y)
def μ (m n : ℝ) := m*n/(m+n)

variable {m n : ℝ} (hm : 0 < m) (hn : 0 < n)

include hm hn

lemma recover (x y : E) :
    center m n x y + (n/(m+n)) • (x-y) = x ∧
    center m n x y - (m/(m+n)) • (x-y) = y := by
  have h := (add_pos hm hn).ne'
  unfold center
  rw [div_eq_inv_mul,div_eq_inv_mul, mul_smul,mul_smul,← smul_add,← smul_sub,
    show m • x + n • y + n • (x-y) = (m+n) • x by module,
    show m • x + n • y - m • (x-y) = (m+n) • y by module]
  simp [inv_smul_smul₀ h]

def coordinates (hm : 0 < m) (hn : 0 < n) : (E × E) ≃ₗ[ℝ] (E × E) where
  toFun p := (center m n p.1 p.2, p.1-p.2)
  invFun q := (q.1 + (n/(m+n)) • q.2, q.1 - (m/(m+n)) • q.2)
  left_inv p := Prod.ext (recover hm hn p.1 p.2).1 (recover hm hn p.1 p.2).2
  right_inv q := by
    have h := (add_pos hm hn).ne'
    apply Prod.ext
    · change center m n (q.1 + (n/(m+n)) • q.2) (q.1 - (m/(m+n)) • q.2) = q.1
      unfold center
      rw [smul_add m,smul_sub n,smul_smul m,smul_smul n,
        show m*(n/(m+n)) = n*(m/(m+n)) by ring]
      rw [show m • q.1 + (n * (m / (m + n))) • q.2 + (n • q.1 - (n * (m / (m + n))) • q.2) =
        (m+n) • q.1 by module,inv_smul_smul₀ h]
    · change q.1 + (n/(m+n)) • q.2 - (q.1 - (m/(m+n)) • q.2) = q.2
      rw [add_sub_sub_cancel,← add_smul,← add_div,add_comm n m,div_self h,one_smul]
  map_add' a b := by
    ext <;> simp only [center, Prod.fst_add, Prod.snd_add] <;> module
  map_smul' c a := by
    ext <;> simp only [center, Prod.smul_fst, Prod.smul_snd,RingHom.id_apply] <;> module

lemma acceleration (a b F : E) :
    (m • a = F ∧ n • b = -F) ↔ center m n a b = 0 ∧ μ m n • (a-b) = F := by
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨by simp [center,ha,hb],?_⟩
    have diff : a - b = (m⁻¹+n⁻¹) • F := by
      rw [add_smul,← ha,inv_smul_smul₀ hm.ne',ha,← neg_neg F,← hb,smul_neg,inv_smul_smul₀ hn.ne',sub_eq_add_neg]
    rw [diff,smul_smul,show μ m n * (m⁻¹+n⁻¹) = 1 by
      unfold μ
      field_simp [hm.ne',hn.ne',(add_pos hm hn).ne']
      ring,one_smul]
  · rintro ⟨hc,hr⟩
    obtain ⟨ax,by'⟩ := recover hm hn a b
    rw [hc,zero_add] at ax
    rw [hc,zero_sub] at by'
    constructor
    · calc
        m • a = m • ((n/(m+n)) • (a-b)) := congrArg (m • ·) ax.symm
        _ = F := by rw [smul_smul,← mul_div_assoc]; exact hr
    · calc
        n • b = n • (-((m/(m+n)) • (a-b))) := congrArg (n • ·) by'.symm
        _ = -F := by rw [smul_neg,smul_smul,← mul_div_assoc,mul_comm n]; exact congrArg Neg.neg hr

def Twice (I : Set ℝ) (x v a : ℝ → E) :=
  ∀ t ∈ I, HasDerivWithinAt x (v t) I t ∧ HasDerivWithinAt v (a t) I t

theorem attraction (γ : ℝ) (r a : E) :
    μ m n • a = (-γ*m*n/‖r‖^3) • r ↔ a = (-γ*(m+n)/‖r‖^3) • r := by
  have hp : 0 < μ m n := div_pos (mul_pos hm hn) (add_pos hm hn)
  have he : μ m n * (-γ*(m+n)/‖r‖^3) = -γ*m*n/‖r‖^3 := by
    unfold μ
    rw [← mul_div_assoc,div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (add_pos hm hn).ne']
    ring
  rw [← he,mul_smul,smul_right_inj hp.ne']

theorem two_bodies {I : Set ℝ} {x y v w a b : ℝ → E}
    (hx : Twice I x v a) (hy : Twice I y w b)
    {U : Set E} (F : U → E) (hu : ∀ t ∈ I, x t - y t ∈ U) :
    (∀ p : E × E, coordinates hm hn p = (center m n p.1 p.2,p.1-p.2)) ∧
    (∀ γ : ℝ, ∀ r d : E, μ m n • d = (-γ*m*n/‖r‖^3) • r ↔ d = (-γ*(m+n)/‖r‖^3) • r) ∧
    Twice I (fun t => center m n (x t) (y t)) (fun t => center m n (v t) (w t))
      (fun t => center m n (a t) (b t)) ∧
    Twice I (fun t => x t - y t) (fun t => v t - w t) (fun t => a t - b t) ∧
    ((∀ t, ∀ ht : t ∈ I, m • a t = F ⟨x t - y t,hu t ht⟩ ∧ n • b t = -F ⟨x t - y t,hu t ht⟩) ↔
      (∀ t, ∀ ht : t ∈ I, center m n (a t) (b t) = 0 ∧
        μ m n • (a t - b t) = F ⟨x t - y t,hu t ht⟩)) := by
  refine ⟨fun _ => rfl,attraction hm hn,fun t ht => ?_,fun t ht => ?_,forall_congr' fun t => forall_congr' fun ht =>
    acceleration hm hn _ _ _⟩
  · exact ⟨(((hx t ht).1.const_smul m).add ((hy t ht).1.const_smul n)).const_smul _,
      (((hx t ht).2.const_smul m).add ((hy t ht).2.const_smul n)).const_smul _⟩
  · exact ⟨(hx t ht).1.sub (hy t ht).1,(hx t ht).2.sub (hy t ht).2⟩

end Arche.Lessons.Astra.PhysForce1.TwoBodies
