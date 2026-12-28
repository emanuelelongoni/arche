import Arche.Lessons.Astra.FldFormulas4.Shared

/-! The fifth Chebyshev polynomial. We use both half-sums and angles.
For the two small loops the parameter will have a continuously varying
angle, even though no single-valued inverse cosine exists on the loop. -/

namespace Arche.Lessons.Astra.FldFormulas4.Chebyshev

open Arche.Lessons.Astra.FldFormulas4.Shared
open Set hiding pi
open Polynomial Complex Topology
open Real (pi)

local notation "J" => unitInterval

noncomputable section

def P (x : ℂ) := 16*x^5 - 20*x^3 + 5*x

lemma five (z : ℂ) : P (cos z) = cos (5*z) := by
  have h := cos_add_cos (5*z) z
  rw [show (5*z+z)/2 = 3*z by ring, show (5*z-z)/2 = 2*z by ring,
    cos_three_mul, cos_two_mul] at h
  unfold P
  linear_combination -h

lemma value (t d v : ℂ) (e : d^2 = t^2-1) (h : v^5 = t+d) :
    t+d ≠ 0 ∧ v ≠ 0 ∧ P ((v+1/v)/2) = t := by
  have inv : (t+d)*(t-d) = 1 := by linear_combination -e
  have ht := left_ne_zero_of_mul_eq_one inv
  have hv : v ≠ 0 := by rintro rfl; exact ht (by rw [← h]; norm_num)
  refine ⟨ht, hv, ?_⟩
  have k : P ((v+1/v)/2) = (v^5 + 1/v^5)/2 := by
    unfold P
    field_simp
    ring
  rw [k, h, show 1/(t+d) = t-d from (div_eq_iff ht).mpr (by rw [mul_comm, inv])]
  ring

lemma formula (t : ℂ) :
    (∃ d v : ℂ, d^2 = t^2-1 ∧ v^5 = t+d) ∧
    ∀ d v : ℂ, d^2 = t^2-1 → v^5 = t+d → t+d ≠ 0 ∧ v ≠ 0 ∧ P ((v+1/v)/2) = t := by
  obtain ⟨d,h⟩ := IsAlgClosed.exists_pow_nat_eq (t^2-1) (by decide : 0 < 2)
  obtain ⟨v,e⟩ := IsAlgClosed.exists_pow_nat_eq (t+d) (by decide : 0 < 5)
  exact ⟨⟨d,v,h,e⟩, value t⟩

lemma analytic (z : ℂ) : AnalyticAt ℂ P z :=
  ((analyticAt_const.mul (analyticAt_id.pow _)).sub
    (analyticAt_const.mul (analyticAt_id.pow _))).add (analyticAt_const.mul analyticAt_id)

lemma slope (z : ℂ) : deriv P z = 5 * (16*z^4 - 12*z^2 + 1) := by
  have h := (((hasDerivAt_pow 5 z).const_mul (16:ℂ)).sub
    ((hasDerivAt_pow 3 z).const_mul (20:ℂ))).add ((hasDerivAt_id' z).const_mul (5:ℂ))
  change deriv (((fun w : ℂ => 16*w^5) - fun w : ℂ => 20*w^3) + fun w : ℂ => 5*w) z = _
  rw [h.deriv]
  norm_num
  ring

lemma relate (z : ℂ) : P z ^ 2 - 1 = (z^2-1) * (deriv P z / 5)^2 := by
  rw [slope, P]; ring

/-- Injectively enumerating as many roots as the degree allows gives the
entire fibre. -/
lemma exhaust {n : ℕ} (p : ℂ[X]) (hp : p ≠ 0) (hd : p.natDegree ≤ n)
    (f : Fin n → ℂ) (inj : Function.Injective f) (hf : ∀ i, p.eval (f i) = 0) :
    {z | p.eval z = 0} = range f := by
  classical
  have e : {z | p.eval z = 0} = (p.roots.toFinset : Set ℂ) := by
    ext z
    simp only [mem_ofPred, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
  refine (eq_of_subset_of_ncard_le (by rintro _ ⟨i,rfl⟩; exact hf i) ?_ ?_).symm
  · rw [e, ncard_coe_finset, ncard_range_of_injective inj, Nat.card_fin]
    exact (p.roots.toFinset_card_le.trans p.card_roots').trans hd
  · rw [e]; exact Finset.finite_toSet _

def c (i : Fin 4) := cos (((i.val:ℂ)+1)*pi/5)

lemma cVal (i : Fin 4) : P (c i) = (-1:ℂ)^(i.val+1) := by
  rw [c, five, show 5 * (((i.val:ℂ)+1)*pi/5) = i.val*(pi:ℂ) + pi by ring, cos_add_pi]
  have e (k : ℕ) : cos (k*(pi:ℂ)) = (-1:ℂ)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, cos_add_pi, ih, pow_succ, mul_neg_one]
  rw [e, pow_succ, mul_neg_one]

lemma cRegular (i : Fin 4) : c i ≠ 1 ∧ c i ≠ -1 := by
  have h : (i.val:ℝ) < 4 := by exact_mod_cast i.isLt
  have b : ((i.val:ℝ)+1)*pi/5 < pi := by nlinarith [Real.pi_pos]
  have a : 0 < ((i.val:ℝ)+1)*pi/5 := by positivity
  have l := Real.cos_lt_cos_of_nonneg_of_le_pi a.le le_rfl b
  have r := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl b.le a
  rw [Real.cos_pi] at l
  rw [Real.cos_zero] at r
  have hr : (Real.cos (((i.val:ℝ)+1)*pi/5) : ℂ) = c i := by
    rw [ofReal_cos, c]; push_cast; rfl
  rw [← hr]
  exact ⟨by exact_mod_cast r.ne, by exact_mod_cast l.ne'⟩

lemma cInj : Function.Injective c := by
  have e (i : Fin 4) : c i = Real.cos (((i.val:ℝ)+1)*pi/5) := by
    rw [ofReal_cos, c]; push_cast; rfl
  have h (i : Fin 4) : ((i.val:ℝ)+1)*pi/5 ∈ Icc 0 pi := by
    have : (i.val:ℝ) < 4 := by exact_mod_cast i.isLt
    exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  intro i j eq
  rw [e,e] at eq
  have a := Real.strictAntiOn_cos.injOn (h i) (h j) (ofReal_injective eq)
  have f := mul_right_cancel₀ Real.pi_ne_zero ((div_left_inj₀ (by norm_num : (5:ℝ) ≠ 0)).mp a)
  exact Fin.ext (by exact_mod_cast add_right_cancel f)

lemma criticalRoots : {x | deriv P x = 0} = range c := by
  let p : ℂ[X] := C 16 * X^4 - C 12 * X^2 + 1
  have ep (z : ℂ) : deriv P z = 5 * p.eval z := by simp [p, slope]
  have pn : p ≠ 0 := by
    intro e
    have h := congrArg (Polynomial.eval (0:ℂ)) e
    norm_num [p] at h
  have hd : p.natDegree ≤ 4 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  have iff (z) : deriv P z = 0 ↔ p.eval z = 0 := by rw [ep]; simp
  simp_rw [iff]
  apply exhaust p pn hd c cInj
  intro i
  rw [← iff]
  have eq := relate (c i)
  have h : P (c i)^2 = 1 := by rw [cVal]; fin_cases i <;> norm_num
  rw [h, sub_self, eq_comm, mul_eq_zero] at eq
  have hh : c i ^ 2 ≠ 1 := by
    rw [Ne, sq_eq_one_iff]
    exact not_or.mpr (cRegular i)
  exact (div_eq_zero_iff.mp (eq_zero_of_pow_eq_zero
    (eq.resolve_left (sub_ne_zero.mpr hh)))).resolve_right (by norm_num)

lemma critical (t : ℂ) :
    (∃ z, P z = t ∧ deriv P z = 0) ↔ t = 1 ∨ t = -1 := by
  constructor
  · rintro ⟨z,rfl,hz⟩
    exact sq_eq_one_iff.mp (sub_eq_zero.mp (by simpa [hz] using relate z))
  · have h (i : Fin 4) : deriv P (c i) = 0 := by
      change c i ∈ {x | deriv P x = 0}
      rw [criticalRoots]
      exact ⟨i,rfl⟩
    rintro (rfl|rfl)
    · exact ⟨c 1, by rw [cVal]; norm_num, h 1⟩
    · exact ⟨c 0, by rw [cVal]; norm_num, h 0⟩


/-- The answer in (a) is an actual formula on a disc, for any choices at any
regular parameter. -/
lemma radical {m : ℕ} (hm : 0 < m) {f : ℂ → ℂ} {t v : ℂ} (ha : AnalyticAt ℂ f t)
    (e : v^m = f t) (hn : v ≠ 0) :
    ∃ g, AnalyticAt ℂ g t ∧ g t = v ∧ ∀ᶠ z in 𝓝 t, g z ^ m = f z := by
  have hd : deriv (fun z : ℂ => z ^ m) v ≠ 0 := by
    rw [(hasDerivAt_pow m v).deriv]
    exact mul_ne_zero (by exact_mod_cast hm.ne') (pow_ne_zero _ hn)
  obtain ⟨k, h⟩ := branch (analyticAt_id.pow m) hd e
  exact ⟨_, h.1.comp ha, h.2.1, ha.continuousAt.eventually h.2.2⟩

lemma onDisc (t d v : ℂ) (ht : t^2 ≠ 1) (hd : d^2 = t^2-1) (hv : v^5 = t+d) :
    ∃ (r : ℝ) (D V : ℂ → ℂ), 0 < r ∧ D t = d ∧ V t = v ∧
      ∀ z ∈ Metric.ball t r, AnalyticAt ℂ D z ∧ AnalyticAt ℂ V z ∧
        D z ^ 2 = z^2-1 ∧ V z ^ 5 = z+D z ∧ V z ≠ 0 ∧ P ((V z+1/V z)/2) = z := by
  have dn : d ≠ 0 := fun h => (sub_ne_zero.mpr ht) (hd.symm.trans (by simp [h]))
  obtain ⟨D, a, h, e⟩ := radical (by decide : 0 < 2)
    (f := fun z => z^2-1) ((analyticAt_id.pow 2).sub analyticAt_const) hd dn
  obtain ⟨V, b, k, l⟩ := radical (by decide : 0 < 5) (f := fun z => z+D z)
    (analyticAt_id.add a) (by rwa [h]) (value t d v hd hv).2.1
  obtain ⟨r, hr, s⟩ := Metric.eventually_nhds_iff_ball.mp
    (a.eventually_analyticAt.and (b.eventually_analyticAt.and (e.and l)))
  refine ⟨r, D, V, hr, h, k, fun z hz => ?_⟩
  obtain ⟨a', b', e', l'⟩ := s z hz
  exact ⟨a', b', e', l', (value z _ _ e' l').2⟩

def safe (t : ℂ) := t ≠ 1 ∧ t ≠ -1

lemma simple {t z : ℂ} (ht : safe t) (e : P z = t) : AnalyticAt ℂ P z ∧ deriv P z ≠ 0 :=
  ⟨analytic z, fun h => (not_or.mpr ht) ((critical t).mp ⟨z,e,h⟩)⟩

lemma zeroFibre {f : Fin 5 → ℂ} (inj : Function.Injective f) (hf : ∀ i, P (f i) = 0) :
    {z | P z = 0} = range f := by
  let p : ℂ[X] := C 16 * X^5 - C 20 * X^3 + C 5 * X
  have ep : P = fun z => p.eval z := by funext z; simp [P,p]
  have pn : p ≠ 0 := by
    intro e
    have h := congrArg (Polynomial.eval (1:ℂ)) e
    norm_num [p] at h
  have hd : p.natDegree ≤ 5 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (by simp)))
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  rw [ep] at hf ⊢
  exact exhaust p pn hd f inj hf

end
end Arche.Lessons.Astra.FldFormulas4.Chebyshev
