import Mathlib
open Polynomial PadicInt Filter Topology
namespace Arche.Lessons.Padic.Hensel
variable {p : ℕ} [Fact p.Prime]

lemma red (x : ℤ_[p]) : toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

lemma residue (x y : ℤ_[p]) : toZMod x = toZMod y ↔ (p : ℤ_[p]) ∣ x-y := by
  rw [← red, map_sub, sub_eq_zero]

lemma modPow (n : ℕ) (x y : ℤ_[p]) :
    toZModPow n x = toZModPow n y ↔ (p : ℤ_[p])^n ∣ x-y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton]

lemma ultra (x y z : ℤ_[p]) : ‖x-z‖ ≤ max ‖x-y‖ ‖y-z‖ := by
  simpa using nonarchimedean (x-y) (y-z)

lemma tailBound (s : ℕ → ℤ_[p]) (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ≥ n, ‖s (i+1)-s i‖ ≤ r) (m : ℕ) (hm : n ≤ m) : ‖s m-s n‖ ≤ r := by
  induction m, hm using Nat.le_induction with
  | base => simpa
  | succ i hi ih => exact (ultra _ (s i) _).trans (max_le (h i hi) ih)

lemma converge (s : ℕ → ℤ_[p]) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ i, ‖s (i+1)-s i‖ ≤ r i) : ∃ b, Tendsto s atTop (𝓝 b) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε he
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds (half_pos he)))
  exact ⟨n, fun m hm => by
    rw [dist_eq_norm]
    exact (tailBound s n (half_pos he).le (fun i hi => (h i).trans (hn i hi).le) m hm).trans_lt
      (half_lt_self he)⟩

lemma boundDvd (n : ℕ) (x : ℤ_[p]) :
    ‖x‖ ≤ ‖(p : ℤ_[p])‖^n ↔ (p : ℤ_[p])^n ∣ x := by
  rw [← norm_pow, norm_p_pow, norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

lemma compatible (s : ℕ → ℤ_[p]) (h : ∀ i, (p : ℤ_[p])^(i+1) ∣ s (i+1)-s i) :
    ∃ b, Tendsto s atTop (𝓝 b) ∧ ∀ i, (p : ℤ_[p])^(i+1) ∣ b-s i := by
  have hp : ‖(p : ℤ_[p])‖ < 1 := by rw [norm_lt_one_iff_dvd]
  obtain ⟨b,hb⟩ := converge s _ ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (norm_nonneg _) hp).comp (tendsto_add_atTop_nat 1)) (fun i => (boundDvd _ _).mpr (h i))
  refine ⟨b,hb, fun i => (boundDvd _ _).mp ?_⟩
  apply le_of_tendsto (hb.sub tendsto_const_nhds).norm
  exact (eventually_ge_atTop i).mono fun m hm => tailBound s i (by positivity)
    (fun j hj => (boundDvd _ _).mpr ((pow_dvd_pow _ (Nat.succ_le_succ hj)).trans (h j))) m hm

variable (f : ℤ_[p][X]) (a : ℤ_[p])

lemma digit (c : ℤ_[p]) (n : ℕ) (hn : 1 ≤ n) (hc : (p : ℤ_[p])^n ∣ f.eval c)
    (hd : toZMod (f.derivative.eval c) ≠ 0) :
    ∃! t : ZMod p, ∀ z : ℤ_[p], toZMod z = t ↔
      (p : ℤ_[p])^(n+1) ∣ f.eval (c+(p : ℤ_[p])^n*z) := by
  obtain ⟨u,hu⟩ := hc
  have iffDigit (z : ℤ_[p]) : toZMod z = -toZMod u / toZMod (f.derivative.eval c) ↔
      (p : ℤ_[p])^(n+1) ∣ f.eval (c+(p : ℤ_[p])^n*z) := by
    obtain ⟨k,hk⟩ := f.binomExpansion c ((p : ℤ_[p])^n*z)
    have h2 : (p : ℤ_[p])^(n+1) ∣ k*((p : ℤ_[p])^n*z)^2 := by
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
    rw [hk, dvd_add_left h2, hu, show (p : ℤ_[p])^n*u + f.derivative.eval c*((p : ℤ_[p])^n*z)
      = (p : ℤ_[p])^n*(z*f.derivative.eval c+u) by ring, pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero _ (prime_p (p := p)).ne_zero), ← red, map_add, map_mul,
      eq_div_iff hd, eq_neg_iff_add_eq_zero]
  refine ⟨_, iffDigit, fun t ht => ?_⟩
  simpa using ((ht t.val).trans (iffDigit t.val).symm).mp (by simp)

def Good (i : ℕ) (x : ℤ_[p]) := toZMod x = toZMod a ∧ (p : ℤ_[p])^(i+1) ∣ f.eval x

/-- nt.padic.simple-root.proof-one-digit-at-a-time. Classes are given by all their representatives. -/
theorem simple (hf : toZMod (f.eval a) = 0) (hd : toZMod (f.derivative.eval a) ≠ 0) :
    (∀ i, ∃! t : ZMod (p^(i+1)), ∃ x, Good f a i x ∧ toZModPow (i+1) x = t) ∧
    ∃! b, f.eval b = 0 ∧ toZMod b = toZMod a := by
  have lower (i) (x) (h : Good f a (i+1) x) : Good f a i x :=
    ⟨h.1, (pow_dvd_pow _ (Nat.le_succ _)).trans h.2⟩
  have classes (i : ℕ) : ∃ c, Good f a i c ∧ ∀ x, Good f a i x → (p : ℤ_[p])^(i+1) ∣ x-c := by
    induction i with
    | zero =>
      exact ⟨a, ⟨rfl, by simpa using (red _).mp hf⟩, fun x h => by
        simpa using (residue _ _).mp h.1⟩
    | succ i ih =>
      obtain ⟨c,hc,uniq⟩ := ih
      have dc : toZMod (f.derivative.eval c) ≠ 0 := by
        rw [← eval₂_at_apply, hc.1, eval₂_at_apply]
        exact hd
      obtain ⟨t,ht,_⟩ := digit f c (i+1) (by omega) hc.2 dc
      let z : ℤ_[p] := t.val
      have hz : toZMod z = t := by simp [z]
      refine ⟨c+(p : ℤ_[p])^(i+1)*z, ⟨?_, (ht z).mp hz⟩, fun x hx => ?_⟩
      · simp [hc.1]
      obtain ⟨w, hw⟩ := uniq x (lower i x hx)
      have ex : x = c+(p : ℤ_[p])^(i+1)*w := by rw [← hw]; ring
      have ew := (ht w).mpr (ex ▸ hx.2 : (p : ℤ_[p])^(i+1+1) ∣ f.eval (c+(p : ℤ_[p])^(i+1)*w))
      rw [ex, add_sub_add_left_eq_sub, ← mul_sub, pow_succ _ (i+1)]
      exact mul_dvd_mul_left _ ((residue w z).mp (ew.trans hz.symm))
  choose s hs hu using classes
  constructor
  · intro i
    refine ⟨_, ⟨_,hs i,rfl⟩, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (modPow _ _ _).mpr (hu i x hx)
  obtain ⟨b,_,hb⟩ := compatible s (fun i => hu i _ (lower i _ (hs _)))
  have allPow (x : ℤ_[p]) (h : ∀ i : ℕ, (p : ℤ_[p])^(i+1) ∣ x) : x = 0 := by
    apply ext_of_toZModPow.mp
    rintro (_|i)
    · rw [modPow]; simp
    rw [modPow, sub_zero]; exact h i
  have fb := allPow (f.eval b) fun i => by
    simpa using ((hb i).trans (f.sub_dvd_eval_sub b (s i))).add (hs i).2
  refine ⟨b, ⟨fb, ((residue _ _).mpr (by simpa using hb 0)).trans (hs 0).1⟩, ?_⟩
  exact fun x hx => sub_eq_zero.mp (allPow _ fun i => by
    simpa using (hu i x ⟨hx.2, by rw [hx.1]; exact dvd_zero _⟩).sub (hb i))

/-- nt.padic.simple-root.proof-one-digit-at-a-time, with integer starting value. -/
theorem integerLift (z : ℤ) (hf : toZMod (f.eval z) = 0)
    (hd : toZMod (f.derivative.eval z) ≠ 0) :
    (∀ i, ∃! t : ZMod (p^(i+1)), ∃ x, Good f z i x ∧ toZModPow (i+1) x = t) ∧
    ∃! b, f.eval b = 0 ∧ toZMod b = toZMod (z : ℤ_[p]) :=
  simple f z hf hd

/-- nt.padic.false-any-root.witness -/
theorem witness (p : ℕ) [Fact p.Prime] :
    (0 : ZMod p)^2 - p = 0 ∧ (X^2-C (p : ℤ_[p])).derivative.eval 0 = 0 ∧ (∀ b : ℤ_[p], b^2 ≠ p) ∧
      ∀ b : ℤ, ¬ (p : ℤ)^2 ∣ b^2-p := by
  refine ⟨by simp, by simp, fun b h => ?_, fun b h => ?_⟩
  · have e := congrArg PadicInt.valuation h
    rw [valuation_pow, valuation_p] at e
    omega
  · have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
    have d : (p : ℤ) ∣ b^2 := by
      simpa using ((dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans h).add (dvd_refl (p : ℤ))
    have bad : (p : ℤ)^2 ∣ p := by simpa using (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow d) 2).sub h
    rw [sq] at bad
    exact hp.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left hp.ne_zero).mp (by simpa using bad)))

lemma lip (x y : ℤ_[p]) : ‖f.eval x-f.eval y‖ ≤ ‖x-y‖ := by
  obtain ⟨z,hz⟩ := f.sub_dvd_eval_sub x y
  rw [hz,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one z)

lemma stable {x y : ℤ_[p]} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  simpa using norm_eq_of_norm_add_lt_right (z1 := x) (z2 := -y) (by simpa [sub_eq_add_neg] using h)

lemma taylorSize (x y : ℤ_[p]) (h : ‖x-y‖ < ‖f.derivative.eval y‖) :
    ‖f.eval x-f.eval y‖ = ‖x-y‖*‖f.derivative.eval y‖ := by
  obtain ⟨k,hk⟩ := f.binomExpansion y (x-y)
  rw [add_sub_cancel] at hk
  have e : f.eval x-f.eval y = (x-y)*(f.derivative.eval y+k*(x-y)) := by rw [hk]; ring
  rw [e,norm_mul,stable (x := f.derivative.eval y+k*(x-y)) (y := f.derivative.eval y)]
  rw [add_sub_cancel_left,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one k)).trans_lt h

def Lifted := ∃ b, (f.eval b = 0 ∧ ‖b-a‖ < ‖f.derivative.eval a‖) ∧
  ‖b-a‖ = ‖f.eval a‖ / ‖f.derivative.eval a‖ ∧
  ∀ c, f.eval c = 0 → ‖c-a‖ < ‖f.derivative.eval a‖ → c = b

lemma step (x : ℤ_[p]) (η : ℝ) (he : η < 1) (hd : 0 < ‖f.derivative.eval x‖)
    (hx : ‖f.eval x‖ ≤ η*‖f.derivative.eval x‖^2) :
    ∃ y : ℤ_[p], (y : ℚ_[p]) = x - (↑(f.eval x) : ℚ_[p]) / f.derivative.eval x ∧
      ‖y-x‖ = ‖f.eval x‖ / ‖f.derivative.eval x‖ ∧ ‖y-x‖ ≤ η*‖f.derivative.eval x‖ ∧
      ‖f.derivative.eval y‖ = ‖f.derivative.eval x‖ ∧ ‖f.eval y‖ ≤ η^2*‖f.derivative.eval x‖^2 := by
  let q := (↑(f.eval x) : ℚ_[p]) / f.derivative.eval x
  have nq : ‖q‖ = ‖f.eval x‖ / ‖f.derivative.eval x‖ := norm_div (↑(f.eval x) : ℚ_[p]) (↑(f.derivative.eval x))
  have small : ‖q‖ ≤ η*‖f.derivative.eval x‖ := by
    rw [nq, div_le_iff₀ hd,mul_assoc,← sq]; exact hx
  have lt := small.trans_lt (mul_lt_of_lt_one_left hd he)
  let z := q.lift (lt.le.trans (norm_le_one _))
  have cancel : f.derivative.eval x * z = f.eval x := by
    apply PadicInt.ext
    have ne : (↑(f.derivative.eval x) : ℚ_[p]) ≠ 0 := norm_pos_iff.mp hd
    simp [z,q,mul_div_cancel₀ _ ne]
  refine ⟨x-z,rfl,by simpa using (show ‖z‖ = _ from nq),by simpa using
    (show ‖z‖ ≤ _ from small), stable ((lip _ _ _).trans_lt (by simpa using
      (show ‖z‖ < _ from lt))), ?_⟩
  obtain ⟨k,hk⟩ := f.binomExpansion x (-z)
  rw [← sub_eq_add_neg,mul_neg,cancel,add_neg_cancel,zero_add,neg_sq] at hk
  rw [hk,norm_mul,norm_pow,← mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) (norm_le_one k)).trans
    (pow_le_pow_left₀ (norm_nonneg _) small 2)

/-- nt.padic.hensel.proof-by-newtons-method -/
theorem newton (h : ‖f.eval a‖ < ‖f.derivative.eval a‖^2) : Lifted f a := by
  let d := ‖f.derivative.eval a‖
  have hd : 0 < d := lt_of_le_of_ne (norm_nonneg _) (by
    intro e; change ‖f.eval a‖ < d^2 at h; rw [← e] at h; nlinarith [norm_nonneg (f.eval a)])
  let e := ‖f.eval a‖ / d^2
  have he : e < 1 := (div_lt_one (by positivity : 0 < d^2)).mpr h
  have ep : 0 ≤ e := by unfold e; positivity
  let r (n : ℕ) := e^(2^n)
  have rlt (n) : r n < 1 := pow_lt_one₀ ep he (by positivity)
  have rt : Tendsto r atTop (𝓝 0) := (tendsto_pow_atTop_nhds_zero_of_lt_one ep he).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  let P (n : ℕ) (x : ℤ_[p]) := ‖f.derivative.eval x‖ = d ∧ ‖f.eval x‖ ≤ r n*d^2
  have init : P 0 a := ⟨rfl, by simp [r,e,hd.ne']⟩
  have nextPt (n) (x : {x // P n x}) : ∃ y : {y // P (n+1) y},
      ‖y.val-x.val‖ = ‖f.eval x.val‖ / d ∧ ‖y.val-x.val‖ ≤ r n*d := by
    obtain ⟨y,_,eq,le,der,err⟩ := step f x.val _ (rlt n) (x.property.1.symm ▸ hd)
      (by rw [x.property.1]; exact x.property.2)
    rw [x.property.1] at eq le der err
    exact ⟨⟨y,der,by simpa [r,pow_succ,pow_mul] using err⟩,eq,le⟩
  let u : ∀ n, {x // P n x} := Nat.rec ⟨a,init⟩ fun n x => (nextPt n x).choose
  let s (n) := (u n).val
  have inc (n) : ‖s (n+1)-s n‖ = ‖f.eval (s n)‖ / d ∧ ‖s (n+1)-s n‖ ≤ r n*d :=
    (nextPt n (u n)).choose_spec
  obtain ⟨b,hb⟩ := converge s (fun n => r n*d) (by simpa using rt.mul_const d) (fun i => (inc i).2)
  have fb : f.eval b = 0 := norm_eq_zero.mp (tendsto_nhds_unique
    ((f.continuous.tendsto b).comp hb).norm (squeeze_zero (fun i => norm_nonneg _)
      (fun i => (u i).property.2) (by simpa using rt.mul_const (d^2))))
  have tail : ‖b-s 1‖ ≤ e^2*d := by
    apply le_of_tendsto (hb.sub tendsto_const_nhds).norm
    exact (eventually_ge_atTop 1).mono fun m hm => tailBound s 1 (by positivity)
      (fun j hj => (inc j).2.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one ep he.le (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj)) hd.le)) m hm
  have first : ‖s 1-a‖ = e*d := (inc 0).1.trans (by change ‖f.eval a‖ / d = e*d; unfold e; field_simp)
  have dist : ‖b-a‖ = e*d := by
    by_cases hz : e = 0
    · apply le_antisymm ((ultra b (s 1) a).trans (max_le (by simpa [hz] using tail) first.le))
      simp [hz]
    rw [← first]
    apply stable
    rw [sub_sub_sub_cancel_right,first]
    exact tail.trans_lt (mul_lt_mul_of_pos_right (by nlinarith [lt_of_le_of_ne ep (Ne.symm hz)]) hd)
  have near : ‖b-a‖ < d := dist.trans_lt (mul_lt_of_lt_one_left hd he)
  refine ⟨b,⟨fb,near⟩,dist.trans (first.symm.trans (inc 0).1),fun c fc hc => ?_⟩
  have db := stable ((lip f.derivative b a).trans_lt near)
  have size := taylorSize f c b (by rw [db]; exact (ultra c a b).trans_lt (max_lt hc (by rw [norm_sub_rev]; exact near)))
  rw [fc,fb,sub_zero,norm_zero,db] at size
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp size.symm).resolve_right hd.ne'))

lemma secant (x y : ℤ_[p]) {r : ℝ} (hx : ‖x-a‖ ≤ r) (hy : ‖y-a‖ ≤ r) :
    ∃ g : ℤ_[p], f.eval x-f.eval y = (x-y)*g ∧ ‖g-f.derivative.eval a‖ ≤ r := by
  induction f using Polynomial.induction_on with
  | C c => exact ⟨0,by simp,by simpa using (norm_nonneg _).trans hx⟩
  | add u v hu hv =>
    obtain ⟨g,hg,bg⟩ := hu
    obtain ⟨k,hk,bk⟩ := hv
    refine ⟨g+k,by rw [eval_add,eval_add,mul_add,← hg,← hk]; ring,?_⟩
    rw [map_add,eval_add,add_sub_add_comm]
    exact (nonarchimedean _ _).trans (max_le bg bk)
  | monomial n c ih =>
    let u : ℤ_[p][X] := C c * X^n
    obtain ⟨g,hg,bg⟩ := ih
    rw [pow_succ,← mul_assoc]
    change ∃ k, (u*X).eval x - (u*X).eval y = (x-y)*k ∧ _
    refine ⟨g*x+u.eval y,?_,?_⟩
    · simp only [eval_mul,eval_X]
      change u.eval x-u.eval y = _ at hg
      rw [show u.eval x = (x-y)*g+u.eval y from sub_eq_iff_eq_add.mp hg]; ring
    rw [derivative_mul,derivative_X,mul_one,eval_add,eval_mul (x := a),eval_X,add_sub_add_comm]
    apply (nonarchimedean _ _).trans
    refine max_le ?_ ((lip u _ _).trans hy)
    rw [show g*x-u.derivative.eval a*a = g*(x-a)+(g-u.derivative.eval a)*a by ring]
    apply (nonarchimedean _ _).trans
    rw [norm_mul,norm_mul]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) (norm_le_one _)).trans hx)
      ((mul_le_of_le_one_right (norm_nonneg _) (norm_le_one _)).trans bg)

lemma intBall (x y : ℚ_[p]) (h : ‖x-y‖ ≤ 1) (k : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
  simpa using (Padic.nonarchimedean (x-y) y).trans (max_le h k)

set_option maxHeartbeats 650000 in
/-- nt.padic.hensel.proof-by-contraction -/
theorem contraction (h : ‖f.eval a‖ < ‖f.derivative.eval a‖^2) : Lifted f a := by
  let D : ℚ_[p] := ↑(f.derivative.eval a)
  let d := ‖f.derivative.eval a‖
  have hd : 0 < d := lt_of_le_of_ne (norm_nonneg _) (by
    intro e; change ‖f.eval a‖ < d^2 at h; rw [← e] at h; nlinarith [norm_nonneg (f.eval a)])
  have nz : D ≠ 0 := norm_pos_iff.mp hd
  let e := ‖f.eval a‖ / d^2
  have he : e < 1 := (div_lt_one (by positivity : 0 < d^2)).mpr h
  have ep : 0 ≤ e := by unfold e; positivity
  have rad : e*d = ‖f.eval a‖ / d := by unfold e; field_simp
  have small := mul_lt_of_lt_one_left hd he
  let T (x : ℤ_[p]) : ℚ_[p] := x - (↑(f.eval x) : ℚ_[p])/D
  let B := Metric.closedBall a (e*d)
  have mem (x) : x ∈ B ↔ ‖x-a‖ ≤ e*d := by simp [B,Metric.mem_closedBall,dist_eq_norm]
  have ha := (mem a).mpr (by simp; positivity)
  have lips (x y : B) : ‖T x-T y‖ ≤ e*‖x.val-y.val‖ := by
    obtain ⟨g,hg,bg⟩ := secant f a x y ((mem _).mp x.property) ((mem _).mp y.property)
    have eq : T x-T y = (↑(x.val-y.val) : ℚ_[p]) * (↑(f.derivative.eval a-g) : ℚ_[p])/D := by
      unfold T
      rw [PadicInt.coe_sub (f.derivative.eval a), ← show D = (↑(f.derivative.eval a) : ℚ_[p]) from rfl]
      have hh := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hg
      simp only [PadicInt.coe_sub,PadicInt.coe_mul] at hh
      rw [PadicInt.coe_sub]
      field_simp
      linear_combination -hh
    rw [eq,norm_div,norm_mul,norm_coe,norm_coe,norm_sub_rev (f.derivative.eval a)]
    apply (div_le_iff₀ hd).mpr
    exact (mul_le_mul_of_nonneg_left bg (norm_nonneg _)).trans_eq (by ring)
  have inside (x : B) : ‖T x-a‖ ≤ e*d := by
    have base : ‖T a-a‖ = e*d := by simp [T,rad,D,d]
    simpa using (Padic.nonarchimedean (T x-T a) (T a-a)).trans (max_le
      ((lips x ⟨a,ha⟩).trans ((mul_le_of_le_one_left (norm_nonneg _) he.le).trans
        ((mem _).mp x.property))) base.le)
  have integral (x : B) : ‖T x‖ ≤ 1 := by
    exact intBall (T x) a ((inside x).trans (small.le.trans (norm_le_one _))) (norm_le_one a)
  let S (x : B) : B := ⟨(T x).lift (integral x), (mem _).mpr (inside x)⟩
  have fixed (x : B) : Function.IsFixedPt S x ↔ f.eval x.val = 0 := by
    rw [Function.IsFixedPt,Subtype.ext_iff,← PadicInt.coe_inj]
    change T x = x.val ↔ _
    simp [T,nz]
  have ct : ContractingWith ⟨e,ep⟩ S := ⟨he,LipschitzWith.of_dist_le_mul fun x y => by
    rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]; exact lips x y⟩
  let : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  obtain ⟨b,hb,_⟩ := ct.exists_fixedPoint ⟨a,ha⟩ (edist_ne_top _ _)
  have size (x) (fx : f.eval x = 0) (near : ‖x-a‖ < d) : ‖x-a‖ = ‖f.eval a‖ / d := by
    have t := taylorSize f x a near
    rw [fx,zero_sub,norm_neg] at t
    exact (eq_div_iff hd.ne').mpr t.symm
  have near := ((mem _).mp b.property).trans_lt small
  have fb := (fixed b).mp hb
  refine ⟨b,⟨fb,near⟩,size _ fb near, fun c fc hc => ?_⟩
  let z : B := ⟨c,(mem _).mpr ((size _ fc hc).trans rad.symm).le⟩
  exact congrArg Subtype.val (ct.fixedPoint_unique' ((fixed z).mpr fc) hb)

end Arche.Lessons.Padic.Hensel
