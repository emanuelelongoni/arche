import Mathlib
import Arche.Lessons.Quivers.Roots

namespace Arche.Lessons.Astra.LevelsAboveTreatises.Ends
open Finset Metric Arche.Lessons.Quivers
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] (G : Quiv I A)
variable {R : Type} [CommRing R] [LinearOrder R]

/-- Count a neighbouring value once for every connecting wire, regardless
of its orientation. -/
def beside (x : I → R) (v : I) := ∑ e,
  ((if G.src e = v then x (G.tgt e) else 0) +
    if G.tgt e = v then x (G.src e) else 0)

def number (a x : I → R) (v : I) := a v + 2*x v - beside G x v

def raised (x : I → R) (v : I) (t : R) := fun i => x i + if i = v then t else 0

/-- Play records the total amount raised at each knot and the number
of presses. Any negative knot may be chosen at each step. -/
inductive Play (a : I → R) : ℕ → (I → R) → Prop
  | start : Play a 0 0
  | press {n : ℕ} {x : I → R} (p : Play a n x)
      (v : I) (t : R) (ht : 0 < t) (h : number G a x v = -t) :
      Play a (n+1) (raised x v t)

omit [Fintype I] [LinearOrder R] in
lemma change (a x : I → R) (v i : I) (t : R) :
    number G a (raised x v t) i = number G a x i +
      (if i = v then 2*t else 0) - beside G (fun j => if j = v then t else 0) i := by
  have e : beside G (raised x v t) i =
      beside G x i + beside G (fun j => if j = v then t else 0) i := by
    unfold beside raised
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro e _
    dsimp only
    split_ifs <;> ring
  unfold number
  rw [e]
  unfold raised
  split_ifs <;> ring

omit [LinearOrder R] in
lemma increase (nl : ∀ e, G.src e ≠ G.tgt e) (a x : I → R) (v : I) (t : R) :
    form G (raised x v t) + ∑ i, a i * raised x v t i =
      form G x + (∑ i, a i * x i) + (t^2 + t * number G a x v) := by
  have one : (∑ i, (raised x v t i)^2) = (∑ i, (x i)^2) + (t^2 + 2*t*x v) := by
    rw [←sub_eq_iff_eq_add',←sum_sub_distrib,sum_eq_single_of_mem v (mem_univ _)]
    · simp [raised]; ring
    · intro i _ ne
      simp [raised,ne]
  have two : (∑ i, a i * raised x v t i) = (∑ i, a i * x i) + a v*t := by
    rw [←sub_eq_iff_eq_add',←sum_sub_distrib,sum_eq_single_of_mem v (mem_univ _)]
    · simp [raised]; ring
    · intro i _ ne
      simp [raised,ne]
  have edge : (∑ e, raised x v t (G.src e) * raised x v t (G.tgt e)) =
      (∑ e, x (G.src e) * x (G.tgt e)) + t * beside G x v := by
    unfold beside
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro e _
    unfold raised
    split_ifs with h k k
    · exact (nl e (h.trans k.symm)).elim
    all_goals ring
  unfold form number
  rw [one,two,edge]
  ring

theorem invariant (nl : ∀ e, G.src e ≠ G.tgt e) (a : I → R) (n : ℕ) (x : I → R)
    (play : Play G a n x) : form G x + ∑ i, a i * x i = 0 := by
  induction play with
  | start => simp [form]
  | press p v t ht h ih => rw [increase G nl,ih,h]; ring

abbrev eu (x : I → ℝ) : EuclideanSpace ℝ I := WithLp.toLp 2 x

omit [DecidableEq I] in
lemma coercive [Nonempty I] (hp : ∀ x : I → ℝ, x ≠ 0 → 0 < form G x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : I → ℝ, m * ‖eu x‖ ^ 2 ≤ form G x := by
  let f := fun u : EuclideanSpace ℝ I => form G (fun i => u i)
  have hc : Continuous f := by unfold f form; fun_prop
  obtain ⟨u,hu,low⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ I) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  have pos : 0 < f u := hp _ (by
    intro h
    have hz : u = 0 := by ext i; exact congrFun h i
    rw [hz] at hu
    simp at hu)
  refine ⟨f u,pos,?_⟩
  intro x
  by_cases hx : x = 0
  · subst x
    simp [eu,form]
  have nz : ‖eu x‖ ≠ 0 := norm_ne_zero_iff.mpr (by
    intro h; exact hx (funext fun i => congrArg (fun z : EuclideanSpace ℝ I => z i) h))
  have h : f u ≤ f (‖eu x‖⁻¹ • eu x) := low (by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ nz])
  have scale (c : ℝ) : f (c • eu x) = c^2 * form G x := by
    change form G (fun i => c*x i) = _
    unfold form
    rw [mul_sub,mul_sum,mul_sum]
    congr 1 <;> refine sum_congr rfl fun _ _ => ?_ <;> ring
  rw [scale] at h
  apply (mul_le_mul_of_nonneg_right h (sq_nonneg ‖eu x‖)).trans_eq
  field_simp

omit [DecidableEq I] in
lemma ballBound {m : ℝ} (hm : 0 < m) (low : ∀ y : I → ℝ, m * ‖eu y‖^2 ≤ form G y)
    (a x : I → ℝ) (hz : form G x + ∑ i, a i * x i = 0) : ‖eu x‖ ≤ ‖eu a‖ / m := by
  have cs : (∑ i, a i * x i)^2 ≤ ‖eu a‖^2 * ‖eu x‖^2 := by
    simpa [EuclideanSpace.norm_sq_eq,eu] using sum_mul_sq_le_sq_mul_sq univ a x
  have hi : form G x ≤ ‖eu a‖ * ‖eu x‖ := by
    have e : form G x = -(∑ i, a i * x i) := by linarith
    have h : (form G x)^2 ≤ (‖eu a‖ * ‖eu x‖)^2 := by rw [e,neg_sq,mul_pow]; exact cs
    exact le_of_sq_le_sq h (by positivity)
  by_cases he : ‖eu x‖ = 0
  · rw [he]; positivity
  rw [le_div_iff₀ hm]
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm he))
  nlinarith [low x]

theorem termination [Nonempty I] (hp : ∀ x : I → ℝ, x ≠ 0 → 0 < form G x)
    (a : I → ℤ) : ∃ N : ℕ, ∀ n x, Play G a n x → n < N := by
  have hz : ∀ x : I → ℤ, x ≠ 0 → 0 < form G x := by
    intro x hx
    have h := hp (fun i => (x i : ℝ)) (by
      intro h; exact hx (funext fun i => by simpa using congrFun h i))
    have cast : ((form G x : ℤ) : ℝ) = form G fun i => (x i : ℝ) := by
      unfold form; push_cast; rfl
    rw [←cast] at h
    exact_mod_cast h
  obtain ⟨m,hm,low⟩ := coercive G hp
  let b := fun i => (a i : ℝ)
  obtain ⟨N,hN⟩ := exists_nat_gt (∑ _ : I, ‖eu b‖ / m)
  refine ⟨N,?_⟩
  intro n x play
  have grow : (n : ℤ) ≤ ∑ i, x i := by
    induction play with
    | start => simp
    | @press n y p v t ht h ih =>
      simp only [raised,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
      omega
  have eq := invariant G (Roots.no_loop hz) a n x play
  let y := fun i => (x i : ℝ)
  have e : form G y + ∑ i, b i * y i = 0 := by
    unfold form at eq ⊢
    unfold b y
    exact_mod_cast eq
  have lim := ballBound G hm low b y e
  have growth : (n : ℝ) ≤ ∑ i, y i := by unfold y; exact_mod_cast grow
  have h : (n : ℝ) < N := lt_of_le_of_lt (growth.trans (sum_le_sum fun i _ =>
    (le_abs_self (y i)).trans ((PiLp.norm_apply_le (eu y) i).trans lim))) hN
  exact_mod_cast h

end
end Arche.Lessons.Astra.LevelsAboveTreatises.Ends
