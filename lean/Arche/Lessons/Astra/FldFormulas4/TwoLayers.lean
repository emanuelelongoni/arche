import Arche.Lessons.Astra.FldFormulas4.Shared

/-! A logarithm of √t − 1. Its value w is a local inverse of
w ↦ (exp w + 1)². This describes both germs at the same time. -/

namespace Arche.Lessons.Astra.FldFormulas4.TwoLayers

open Arche.Lessons.Astra.FldFormulas4.Shared
open Arche.Lessons.MissingAlgebra.Parameters.NoFormula (comm)
open Complex Topology
open Real (pi)

local notation "J" => unitInterval

noncomputable section

def H (w : ℂ) := (exp w + 1)^2
def period : ℂ := 2*pi*I
def first : ℂ := (Real.log 3 : ℂ) + pi*I

def alpha : Path (4:ℂ) 4 :=
  ⟨⟨fun s => 4 * half s ^ 2, by fun_prop⟩, by simp, by simp⟩

def stem (e : ℝ) : Path (4:ℂ) (1+e) :=
  ⟨⟨fun s => 1 + (3 * (1-s.val) + e*s.val : ℝ), by fun_prop⟩, by norm_num, by simp⟩

def circle (e : ℝ) : Path (1+(e:ℂ)) (1+e) :=
  ⟨⟨fun s => 1 + e * half s ^ 2, by fun_prop⟩, by simp, by simp⟩

def beta (e : ℝ) := ((stem e).trans (circle e)).trans (stem e).symm

def Goes (p : Path (4:ℂ) 4) (v w : ℂ) := Trip H p v w ∧ ∀ t, p t ≠ 0

variable {p q : Path (4:ℂ) 4} {v w y : ℂ} {e : ℝ}

lemma Goes.join (h : Goes p v w) (k : Goes q w y) : Goes (p.trans q) v y := by
  refine ⟨h.1.trans k.1, fun t => ?_⟩
  rw [Path.trans_apply]
  split_ifs
  · exact h.2 _
  · exact k.2 _

lemma Goes.rev (h : Goes p v w) : Goes p.symm w v :=
  ⟨h.1.reverse, fun _ => h.2 _⟩

lemma Goes.shift (h : Goes p v w) (a : ℂ) (ha : exp a = 1) : Goes p (v+a) (w+a) :=
  ⟨h.1.transform (φ := fun z => z+a) (by fun_prop)
    (fun z => by simp [H, exp_add, ha]) rfl rfl, h.2⟩

lemma positive_ne {z : ℂ} (h : 0 < z.re) : z ≠ 0 :=
  fun hz => by subst z; simp at h

lemma ep : exp period = 1 := exp_two_pi_mul_I

lemma efirst : exp first = -3 := by
  rw [first, ofReal_log (by norm_num), exp_add, exp_pi_mul_I, exp_log (by norm_num)]
  norm_num

/-- Write u = 2 exp(c + πis). Then u−1 is exp(c + πis) times a number
in the right half-plane. The choices c = 0 and c = πi give the two traversals. -/
lemma around (c : ℂ) (hc : (exp c)^2 = 1) :
    Goes alpha (c + log (2 - (exp c)⁻¹)) (c + pi*I + log (2 + (exp c)⁻¹)) := by
  let a := fun s : J => c + pi*I*s.val
  let f := fun s : J => 2 - (exp (a s))⁻¹
  have ha : Continuous a := by unfold a; fun_prop
  have hf : Continuous f :=
    continuous_const.sub ((continuous_exp.comp ha).inv₀ (fun _ => exp_ne_zero _))
  have h (s : J) : 0 < (f s).re := by
    have hu : ‖exp c‖ = 1 := by
      have hh := congrArg norm hc
      rw [norm_pow, norm_one] at hh
      nlinarith [norm_nonneg (exp c)]
    have hl := re_le_norm ((exp (a s))⁻¹)
    have he : exp (a s) = exp c * half s := exp_add _ _
    rw [norm_inv, he, norm_mul, hu, norm_half, one_mul, inv_one] at hl
    simp only [f, he, sub_re, show (2:ℂ).re = 2 by norm_num]
    linarith
  have hlog : Continuous (fun s => log (f s)) :=
    continuous_iff_continuousAt.mpr fun s => hf.continuousAt.clog (.inl (h s))
  let l := fun s => a s + log (f s)
  refine ⟨⟨⟨⟨l, ha.add hlog⟩, by simp [l,a,f], ?_⟩, fun s => ?_⟩,
    fun s => mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) (pow_ne_zero _ (half_ne s))⟩
  · simp [l, a, f, exp_add, exp_pi_mul_I, sub_neg_eq_add]
  · change (exp (a s + log (f s)) + 1)^2 = 4 * half s ^ 2
    rw [exp_add, exp_log (positive_ne (h s))]
    unfold f
    rw [mul_sub, mul_inv_cancel₀ (exp_ne_zero _), sub_add_cancel,
      show exp (a s) = exp c * half s from exp_add _ _, mul_pow, mul_pow, hc]
    ring

lemma alphaMoves : Goes alpha 0 first ∧ Goes (alpha.trans alpha) 0 period := by
  have a : Goes alpha 0 first := by
    have h := around 0 (by simp)
    rw [exp_zero, inv_one, show (2:ℂ) - 1 = 1 by norm_num, log_one, zero_add, zero_add,
      show (2:ℂ)+1=3 by norm_num, add_comm _ (log 3)] at h
    simpa [first, ofReal_log (by norm_num : (0:ℝ) ≤ 3)] using h
  have b : Goes alpha first period := by
    have h := around (pi*I) (by rw [exp_pi_mul_I]; norm_num)
    rw [exp_pi_mul_I, inv_neg, inv_one, show (2:ℂ)- -1=3 by norm_num,
      show (2:ℂ)+ -1=1 by norm_num, log_one, add_zero, add_comm _ (log 3),
      ← two_mul, ← mul_assoc] at h
    simpa [first, period, ofReal_log (by norm_num : (0:ℝ) ≤ 3)] using h
  exact ⟨a, a.join b⟩

lemma distance (he : 0 < e) (s : J) : 0 < 3 * (1-s.val) + e*s.val := by
  rcases s.2.1.eq_or_lt with h | h
  · rw [← h]; norm_num
  exact add_pos_of_nonneg_of_pos (by have := s.2.2; linarith) (mul_pos he h)

lemma right (he : 0 < e) (h1 : e < 1) (s : J) : 0 < (beta e s).re := by
  have hs (r : J) : 0 < (stem e r).re := by simp [stem]; linarith [distance he r]
  have hc (r : J) : 0 < (circle e r).re := by
    have h := (neg_le_abs (half r ^ 2).re).trans (abs_re_le_norm _)
    rw [norm_pow, norm_half, one_pow] at h
    simp [circle]
    linarith [mul_le_mul_of_nonneg_left h he.le]
  simp only [beta, Path.trans_apply]
  split_ifs
  exacts [hs _, hc _, hs _]

/-- Lift t−1 first. The outgoing and incoming real stems differ by one
full period, since the small circle between them has made one turn. -/
lemma winding (he : 0 < e) :
    Trip (fun w => exp w + 1) (beta e) (log 3) (log 3 + period) := by
  let d := fun s : J => ((3 * (1-s.val) + e*s.val : ℝ):ℂ)
  have hc : Continuous d := by unfold d; fun_prop
  have h : Continuous (fun s => log (d s)) :=
    continuous_iff_continuousAt.mpr fun s => hc.continuousAt.clog (.inl (distance he s))
  have a : Trip (fun w => exp w + 1) (stem e) (log 3) (log e) := by
    refine ⟨⟨⟨_, h⟩, by simp [d], by simp [d]⟩, fun s => ?_⟩
    change exp (log (d s)) + 1 = 1 + d s
    rw [exp_log (positive_ne (distance he s)), add_comm]
  have b : Trip (fun w => exp w + 1) (circle e) (log e) (log e + period) := by
    refine ⟨⟨⟨fun s => log e + period*s.val, by fun_prop⟩, by simp, by simp⟩, fun s => ?_⟩
    change exp (log e + period*s.val) + 1 = 1 + e * half s ^ 2
    rw [exp_add, exp_log (by exact_mod_cast he.ne'), half, ← exp_ofNat_mul,
      period, mul_assoc (2:ℂ), mul_assoc (2:ℂ), add_comm]
  exact (a.trans b).trans (a.reverse.transform (φ := fun z => z + period)
    (by fun_prop) (fun z => by simp [exp_add, ep]) rfl rfl)


lemma sqrtFour : (4:ℂ).sqrt = 2 := by
  have hs : (4:ℂ).sqrt ^ 2 = 4 := by simp [Complex.sqrt]
  have h : 0 < (4:ℂ).sqrt.re := by
    rw [sqrt_eq_real_add_ite]
    split <;> norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (4:ℂ).sqrt^2 = (2:ℂ)^2 by rw [hs]; norm_num)
    with hh | hh
  · exact hh
  rw [hh] at h
  norm_num at h

lemma betaMoves (he : 0 < e) (h1 : e < 1) :
    Goes (beta e) 0 period ∧ ∀ v, exp v = -3 → Goes (beta e) v v := by
  let u := fun s => (beta e s).sqrt
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun s =>
    (Complex.continuousAt_sqrt (.inl (right he h1 s).le)).comp (beta e).continuous.continuousAt
  have hs (s) : u s ^ 2 = beta e s := by simp [u, Complex.sqrt]
  have pos (s) : 0 < (u s + 1).re := by
    have hh := right he h1 s
    have : 0 < (u s).re := by
      unfold u
      rw [sqrt_eq_real_add_ite]
      split <;> simp <;> positivity
    simp; linarith
  let b := fun s => log (u s + 1)
  have hc : Continuous b := continuous_iff_continuousAt.mpr fun s =>
    (hu.add continuous_const).continuousAt.clog (.inl (pos s))
  have b0 : b 0 = log 3 := by norm_num [b, u, sqrtFour]
  have b1 : b 1 = log 3 := by norm_num [b, u, sqrtFour]
  have eb (s) : exp (b s) = u s + 1 := exp_log (positive_ne (pos s))
  have nz (s) := positive_ne (right he h1 s)
  constructor
  · obtain ⟨l, hl⟩ := winding he
    refine ⟨⟨⟨⟨fun s => l s - b s, l.continuous.sub hc⟩, by simp [b0],
      by simp [b1]⟩, fun s => ?_⟩, nz⟩
    change (exp (l s - b s) + 1)^2 = beta e s
    have ratio : exp (l s) / (u s + 1) = u s - 1 := by
      rw [div_eq_iff (positive_ne (pos s))]
      linear_combination hl s - hs s
    rw [exp_sub, eb, ratio, sub_add_cancel, hs]
  · intro v ev
    refine ⟨⟨⟨⟨fun s => v + b s - log 3, by fun_prop⟩, by simp [b0],
      by simp [b1]⟩, fun s => ?_⟩, nz⟩
    change (exp (v + b s - log 3) + 1)^2 = beta e s
    rw [exp_sub, exp_add, ev, eb, exp_log (by norm_num), ← hs s]
    ring


lemma words (he : 0 < e) (h1 : e < 1) :
    Goes (comm alpha (beta e)) 0 (-period) ∧ Goes (comm (alpha.trans alpha) (beta e)) 0 0 := by
  obtain ⟨a, a₂⟩ := alphaMoves
  obtain ⟨b, b'⟩ := betaMoves he h1
  have inv : Goes (beta e).symm 0 (-period) := by
    simpa using b.rev.shift (-period) (by rw [exp_neg, ep, inv_one])
  have u : Goes (alpha.trans alpha) period (period+period) := by
    simpa using a₂.shift period ep
  have l : Goes (beta e) period (period+period) := by simpa using b.shift period ep
  exact ⟨((a.join (b' _ efirst)).join a.rev).join inv, ((a₂.join l).join u.rev).join b.rev⟩

open Filter

def Pair (a b : ℂ) (u v : ℂ → ℂ) :=
  Branch (· ^ 2) 4 a u ∧ AnalyticAt ℂ v 4 ∧ v 4 = b ∧
    ∀ᶠ z in 𝓝 (4:ℂ), exp (v z) = u z - 1

variable {a b : ℂ} {u U V W : ℂ → ℂ}

lemma Pair.inverse (h : Pair a b u V) : Branch H 4 b V := by
  refine ⟨h.2.1, h.2.2.1, ?_⟩
  filter_upwards [h.1.2.2, h.2.2.2] with z hz eq
  rw [H, eq, sub_add_cancel, hz]

lemma Pair.constant (h : Pair a b u V) (w : ℂ) (hw : exp w = 1) :
    Pair a (b+w) u (fun z => V z + w) := by
  refine ⟨h.1, h.2.1.add analyticAt_const, by simp [h.2.2.1], ?_⟩
  filter_upwards [h.2.2.2] with z hz
  rw [exp_add, hw, mul_one, hz]

lemma regular {z : ℂ} (h : H z ≠ 0) : AnalyticAt ℂ H z ∧ deriv H z ≠ 0 := by
  have d : HasDerivAt H (2*(exp z+1)*exp z) z := by
    unfold H
    simpa using ((Complex.hasDerivAt_exp z).add_const 1).fun_pow 2
  have n : exp z + 1 ≠ 0 := by intro e; exact h (by simp [H,e])
  exact ⟨(analyticAt_cexp.add analyticAt_const).pow 2, by rw [d.deriv]; exact mul_ne_zero (mul_ne_zero two_ne_zero n) (exp_ne_zero _)⟩

lemma pairAt (a b : ℂ) (ha : a^2 = 4) (hb : exp b = a - 1) : ∃ u v, Pair a b u v := by
  have e : H b = 4 := by rw [H, hb, sub_add_cancel, ha]
  obtain ⟨an, hd⟩ := regular (z := b) (by rw [e]; norm_num)
  obtain ⟨v, h⟩ := branch an hd e
  refine ⟨fun z => exp (v z) + 1, v, ⟨(analyticAt_cexp.comp h.1).add analyticAt_const,
    by simp [h.2.1, hb], h.2.2⟩, h.1, h.2.1, ?_⟩
  exact Eventually.of_forall fun _ => (add_sub_cancel_right _ _).symm

lemma Goes.pair (h : Goes p v w) (s : Pair a v u V) (t : Pair b w U W) :
    Continues p u U ∧ Continues p V W := by
  have trip : Trip (· ^ 2) p a b := by
    apply h.1.transform (φ := fun z => exp z + 1) (by fun_prop) (fun _ => rfl)
    · rw [← s.2.2.1, s.2.2.2.self_of_nhds, sub_add_cancel, s.1.2.1]
    · rw [← t.2.2.1, t.2.2.2.self_of_nhds, sub_add_cancel, t.1.2.1]
  refine ⟨trip.continues (fun r z hz => ?_) s.1 t.1,
    h.1.continues (fun r z hz => regular (hz.symm ▸ h.2 r)) s.inverse t.inverse⟩
  have nz : z ≠ 0 := by rintro rfl; exact h.2 r (hz.symm.trans (by norm_num))
  exact ⟨analyticAt_id.pow _, by rw [(hasDerivAt_pow 2 z).deriv]; simp [nz]⟩

/-- All four parts, including *every* logarithm on the sheet above −2.
The final two comparisons are identities of germs, and the changed germ in
(c) is also proved different from the starting one. -/
theorem solution (he : 0 < e) (h1 : e < 1) :
    (∃ u v, Pair 2 0 u v) ∧
    (∀ a f g, Pair (-2) a f g → Continues (beta e) f f ∧ Continues (beta e) g g) ∧
    ∀ f g, Pair 2 0 f g →
    (∃ f' g', Pair (-2) first f' g' ∧ Continues alpha f f' ∧ Continues alpha g g') ∧
    (Continues (beta e) f f ∧ Continues (beta e) g (fun z => g z + period)) ∧
    (Continues (comm alpha (beta e)) f f ∧
      Continues (comm alpha (beta e)) g (fun z => g z - period) ∧
      ¬ Continues (comm alpha (beta e)) g g) ∧
    (Continues (alpha.trans alpha) f f ∧
      Continues (alpha.trans alpha) g (fun z => g z + period)) ∧
    (Continues (comm (alpha.trans alpha) (beta e)) f f ∧
      Continues (comm (alpha.trans alpha) (beta e)) g g) := by
  obtain ⟨a, a₂⟩ := alphaMoves
  obtain ⟨b, b'⟩ := betaMoves he h1
  obtain ⟨l, r⟩ := words he h1
  refine ⟨pairAt 2 0 (by norm_num) (by norm_num), ?_, fun f g h => ?_⟩
  · intro c f g h
    apply (b' c ?_).pair h h
    rw [← h.2.2.1, h.2.2.2.self_of_nhds, h.1.2.1]
    norm_num
  obtain ⟨f', g', h'⟩ := pairAt (-2) first (by norm_num) (by rw [efirst]; norm_num)
  have plus : Pair 2 period f (fun z => g z + period) := by simpa using h.constant _ ep
  have minus : Pair 2 (-period) f (fun z => g z - period) := by
    simpa [sub_eq_add_neg] using h.constant (-period) (by rw [exp_neg, ep, inv_one])
  obtain ⟨u, v⟩ := l.pair h minus
  refine ⟨⟨f', g', h', a.pair h h'⟩, b.pair h plus, ⟨u, v, ?_⟩, a₂.pair h plus, r.pair h h⟩
  intro k
  have h0 : period = 0 := sub_eq_self.mp (v.unique k).self_of_nhds
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero two_ne_zero hπ) I_ne_zero h0

end
end Arche.Lessons.Astra.FldFormulas4.TwoLayers
