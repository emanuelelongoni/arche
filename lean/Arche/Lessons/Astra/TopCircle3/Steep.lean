import Arche.Lessons.CircleMaps.Degree
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false

namespace Arche.Lessons.Astra.TopCircle3.Steep
open Arche.Lessons.CircleMaps.Degree Set Filter Topology Function Real
noncomputable section

def F (x : ℝ) : ℝ := 2*x + (1/10)*sin (2*π*x)

lemma deriv_F (x : ℝ) : HasDerivAt F (2 + π/5*cos (2*π*x)) x := by
  have a := ((hasDerivAt_id x).const_mul (2*π)).sin.const_mul (1/10)
  refine (((hasDerivAt_id x).const_mul 2).add a).congr_deriv ?_
  simp only [id,mul_one]
  ring

lemma zero : F 0 = 0 := by simp [F]

lemma at_zero : HasDerivAt F (2 + π/5) 0 := by simpa using deriv_F 0

lemma near : ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 < x → x < δ → 5/2*x ≤ F x ∧ F x ≤ 3*x := by
  have D := hasDerivAt_iff_tendsto_slope.mp at_zero
  have E := D.eventually (Ioo_mem_nhds (show (5/2 : ℝ) < 2+π/5 by linarith [pi_gt_three])
    (show 2+π/5 < 3 by linarith [pi_lt_four]))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at E
  obtain ⟨r,r0,hr⟩ := E
  refine ⟨r,r0,fun x p l => ?_⟩
  have q := hr (y := x) (by rwa [Real.dist_eq,sub_zero,abs_of_pos p]) p.ne'
  rw [slope_def_field,zero,sub_zero,sub_zero,lt_div_iff₀ p,div_lt_iff₀ p] at q
  exact ⟨q.1.le,q.2.le⟩

/-- Track the first crossing of δ. For x small enough to stay below δ
through time N, the last point before crossing lies in [δ/3, δ). -/
lemma last_step {δ : ℝ} (growth : ∀ x, 0 < x → x < δ → 5/2*x ≤ F x ∧ F x ≤ 3*x)
    {x : ℝ} (p : 0 < x) (N : ℕ) (small : 3^N*x < δ) :
    ∃ n : ℕ, N ≤ n ∧ δ/3 ≤ F^[n] x ∧ (5/2)^n*x ≤ F^[n] x ∧ F^[n] x < δ := by
  have bounds (n : ℕ) (b : ∀ i < n, F^[i] x < δ) :
      (5/2)^n*x ≤ F^[n] x ∧ F^[n] x ≤ 3^n*x := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨l,u⟩ := ih (fun i hi => b i (by omega))
      obtain ⟨l',u'⟩ := growth _ (lt_of_lt_of_le (by positivity) l) (b n (by omega))
      rw [iterate_succ_apply',pow_succ',pow_succ' (3:ℝ),mul_assoc,mul_assoc]
      exact ⟨le_trans (by gcongr) l',u'.trans (by gcongr)⟩
  have exit : ∃ j : ℕ, δ ≤ F^[j] x := by
    by_contra! h
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (δ/x) (by norm_num : (1:ℝ) < 5/2)
    exact (h k).not_ge (((div_lt_iff₀ p).mp hk).le.trans (bounds k (fun i _ => h i)).1)
  let j := Nat.find exit
  have ej : δ ≤ F^[j] x := Nat.find_spec exit
  have before : ∀ i < j, F^[i] x < δ := fun _ hi => lt_of_not_ge (Nat.find_min exit hi)
  have late : N < j := by
    by_contra! hj
    exact small.not_ge (ej.trans ((bounds j before).2.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) p.le)))
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [en,iterate_succ_apply'] at ej
  have l := (bounds n (fun i hi => before i (by omega))).1
  have u := before n (by omega)
  refine ⟨n,by omega,?_,l,u⟩
  linarith [(growth _ (lt_of_lt_of_le (by positivity) l) u).2]

lemma steep {h : ℝ → ℝ} (mono : StrictMono h) (e : ∀ x, h (F x) = 2*h x) :
    Tendsto (fun x => h x/x) (𝓝[>] 0) atTop := by
  obtain ⟨δ,pδ,growth⟩ := near
  have h0 : h 0 = 0 := by have a := e 0; rw [zero] at a; linarith
  have pm : 0 < h (δ/3) := by simpa [h0] using mono (show 0 < δ/3 by positivity)
  refine tendsto_atTop.2 fun B => ?_
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (max B 0 * δ / h (δ/3)) (by norm_num : (1:ℝ) < 5/4)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < δ/3^N by positivity))] with x px hx
  change 0 < x at px
  change x < δ/3^N at hx
  rw [lt_div_iff₀ (by positivity),mul_comm] at hx
  obtain ⟨n,hn,lo,gr,hi⟩ := last_step growth px N hx
  have it (k : ℕ) : h (F^[k] x) = 2^k*h x := by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply',e,ih,pow_succ',mul_assoc]
  apply (le_max_left B 0).trans
  rw [le_div_iff₀ px, ← mul_le_mul_iff_right₀ (show 0 < (5/2:ℝ)^n by positivity)]
  calc
    _ = max B 0 * ((5/2)^n*x) := by ring
    _ ≤ max B 0 * δ := mul_le_mul_of_nonneg_left (gr.trans hi.le) (le_max_right _ _)
    _ ≤ (5/4)^n*h (δ/3) := ((div_lt_iff₀ pm).mp hN).le.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) pm.le)
    _ ≤ (5/4)^n*h (F^[n] x) := mul_le_mul_of_nonneg_left (mono.monotone lo) (by positivity)
    _ = _ := by rw [it,← mul_assoc,← mul_pow]; norm_num

/-- The chain rule would identify the two multipliers if c were nonzero. -/
lemma mismatch {h : ℝ → ℝ} (e : ∀ x, h (F x) = 2*h x)
    {c : ℝ} (d : HasDerivAt h c 0) : c = 0 := by
  have a := (show HasDerivAt h c (F 0) by rwa [zero]).comp 0 at_zero
  rw [show h ∘ F = (fun x => 2*h x) from funext e] at a
  have eq := a.unique (d.const_mul 2)
  exact (mul_eq_zero.mp (show c * π = 0 by linarith)).resolve_right pi_ne_zero

/-- x.top.circle.steep-names.solution. The homeomorphism induced by the
unique continuous lift conjugates f to doubling. -/
theorem steep_names :
    ∃ f : C → C, Continuous f ∧ (∀ x : ℝ, f x = F x) ∧
    (∀ n : ℕ, 1 ≤ n → {x | f^[n] x = x}.ncard = 2^n-1) ∧
    ∃ h : ℝ → ℝ, Continuous h ∧ (∀ x, h (x+1) = h x + 1) ∧ (∀ x, h (F x) = 2*h x) ∧
    (∀ k : ℝ → ℝ, Continuous k → (∀ x, k (x+1) = k x + 1) → (∀ x, k (F x) = 2*k x) → k = h) ∧
    (∃ φ : C ≃ₜ C, (∀ x : ℝ, φ x = h x) ∧ ∀ x, φ (f x) = 2 • φ x) ∧
    Tendsto (fun x => h x/x) (𝓝[>] 0) atTop ∧
    ∀ c : ℝ, HasDerivAt h c 0 → c = 0 := by
  have hp (x : ℝ) : F (x+1) = F x + ((2:ℤ):ℝ) := by
    unfold F
    rw [show 2*π*(x+1) = 2*π*x+2*π by ring,sin_add_two_pi]
    push_cast
    ring
  obtain ⟨f,cf,hf,⟨h,⟨ch,h1,h2⟩,uniq,_,_,conj⟩,count,crit⟩ :=
    degree 2 (by norm_num) F (by unfold F; fun_prop) hp
  have ex : Expands F := by
    refine crit ⟨_,?_,deriv_F,fun x => ?_⟩
    · fun_prop
    · apply lt_of_lt_of_le _ (le_abs_self _)
      nlinarith [mul_nonneg pi_pos.le (show 0 ≤ 1 + cos (2*π*x) by linarith [neg_one_le_cos (2*π*x)]),pi_lt_four]
  obtain ⟨mono,⟨φ,hφ,eφ⟩,_⟩ := conj ex
  push_cast at h2 uniq
  refine ⟨f,cf,hf,?_,h,ch,h1,h2,uniq,⟨φ,hφ,?_⟩,steep mono h2,fun _ => mismatch h2⟩
  · intro n hn
    have eq := count ex n hn
    rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2)))] at eq
    have le : 1 ≤ (2:ℕ)^n := Nat.one_le_pow n _ (by decide)
    apply (Nat.cast_injective (R := ℤ))
    rw [Int.ofNat_sub le]
    simpa using eq
  · simpa [two_smul] using eφ

end
end Arche.Lessons.Astra.TopCircle3.Steep
