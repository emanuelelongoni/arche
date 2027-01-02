import Arche.Lessons.Astra.AnaEndsTwoEnds2.PowerFormal

namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.PowerRadius
open PowerFormal PowerSeries Filter Finset
noncomputable section

def wt (a : S) (ρ : ℝ) (n : ℕ) := ‖coeff n a‖ * ρ^n
def Good (R : ℝ) (a : S) : Prop := ∀ ρ : ℝ, 0 ≤ ρ → ρ < R → Summable (wt a ρ)
variable {a b c d : S} {r t : ℂ} {R ρ : ℝ}

lemma wtpos (h : 0 ≤ ρ) (a : S) (n : ℕ) : 0 ≤ wt a ρ n := by unfold wt; positivity

private lemma reversed (w : ℕ → ℝ) (pos : ∀ i, 0 ≤ w i) (su : Summable w) (n : ℕ) :
    ∑ k ∈ range n, w (n-k) ≤ ∑' i, w i := by
  have inj : Set.InjOn (fun k => n-k) (range n : Set ℕ) := by
    intro i hi j hj
    simp only [mem_coe,mem_range] at hi hj
    dsimp; omega
  rw [← sum_image inj]
  exact su.sum_le_tsum _ (fun i _ => pos i)

private lemma estimate (r : ℂ) (a b c : S) (hρ : 0 ≤ ρ) (n k : ℕ) (hk : k < n)
    {K : ℝ} (ha : wt a ρ k ≤ K) :
    ‖entry b c r n k * coeff k a‖ * ρ^n ≤
      ((‖r‖ + n + 1)*K) * (wt b ρ (n-k) + wt c ρ (n-k)) := by
  have hk' : ‖r + k‖ ≤ ‖r‖ + n + 1 := by
    have : (k:ℝ) ≤ n := by exact_mod_cast hk.le
    have h := norm_add_le r (k:ℂ)
    rw [Complex.norm_natCast] at h
    linarith
  have u : 0 ≤ K := (wtpos hρ _ _).trans ha
  rw [norm_mul]
  calc
    _ = ‖entry b c r n k‖ * ρ^(n-k) * wt a ρ k := by
      unfold wt; rw [show ρ^n = ρ^(n-k)*ρ^k by rw [←pow_add,Nat.sub_add_cancel hk.le]]; ring
    _ ≤ ((‖r‖+n+1) * (‖coeff (n-k) b‖ + ‖coeff (n-k) c‖)) * ρ^(n-k) * K := by
      have := wtpos hρ a k
      gcongr
      unfold entry
      apply (norm_add_le _ _).trans
      rw [norm_mul,mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hk' (norm_nonneg _))
        (le_mul_of_one_le_left (norm_nonneg _) (by simp; positivity))
    _ = _ := by unfold wt; ring

lemma growing (roots : ∀ z, ind b c z = (z-r)*(z-t)) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < ‖ind b c (r+n)‖ ∧ (‖r‖+n+1)*M + M ≤ ‖ind b c (r+n)‖ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*‖r-t‖)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (‖r‖+2)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*M))] with n a e f
  rw [roots,add_sub_cancel_left,norm_mul,Complex.norm_natCast,
    show r + n - t = (n:ℂ) - (t-r) by ring]
  have h : (n:ℝ)/2 ≤ ‖(n:ℂ) - (t-r)‖ := by
    have h := norm_sub_norm_le (n:ℂ) (t-r)
    rw [Complex.norm_natCast,norm_sub_rev t r] at h
    linarith
  have v : (0:ℝ) < n := by linarith [norm_nonneg r]
  refine ⟨mul_pos v (by linarith),?_⟩
  calc
    _ = (‖r‖+n+2)*M := by ring
    _ ≤ (‖r‖+n+2)*((n:ℝ)/4) := by gcongr; linarith
    _ ≤ (2*n)*((n:ℝ)/4) := by gcongr; linarith
    _ = (n:ℝ)*(n/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h v.le


private lemma bounded (grow : ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, 0 < ‖ind b c (r+n)‖ ∧
    (‖r‖+n+1)*M + M ≤ ‖ind b c (r+n)‖)
    (hρ : 0 ≤ ρ) (hb : Summable (wt b ρ)) (hc : Summable (wt c ρ))
    (hd : Summable (wt d ρ))
    (eq : ∀ᶠ n in atTop, coeff n (L b c r a) = coeff n d) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n, wt a ρ n ≤ K := by
  let w := fun n => wt b ρ n + wt c ρ n
  have sw : Summable w := hb.add hc
  have pos (n) : 0 ≤ w n := add_nonneg (wtpos hρ _ _) (wtpos hρ _ _)
  let M := (∑' n, w n) + ∑' n, wt d ρ n
  have em (n) : wt d ρ n ≤ M := by
    exact (hd.le_tsum n (fun i _ => wtpos hρ d i)).trans (le_add_of_nonneg_left (tsum_nonneg pos))
  have wm : (∑' n, w n) ≤ M := le_add_of_nonneg_right (tsum_nonneg (wtpos hρ d))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((grow M).and eq)
  let K := 1 + ∑ i ∈ range N, wt a ρ i
  have kp : 1 ≤ K := le_add_of_nonneg_right (sum_nonneg fun i _ => wtpos hρ a i)
  have kp' : 0 ≤ K := by linarith
  refine ⟨K,kp,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < N
    · exact (single_le_sum (f := wt a ρ) (fun i _ => wtpos hρ a i) (mem_range.mpr hn)).trans
        (le_add_of_nonneg_left zero_le_one)
    obtain ⟨⟨ip,ig⟩,e⟩ := hN n (by omega)
    rw [coeffL,← eq_sub_iff_add_eq] at e
    have subtotal :
        ‖∑ k ∈ range n, entry b c r n k * coeff k a‖ * ρ^n ≤ ((‖r‖+n+1)*K) * M := by
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ ρ^n)).trans ?_
      rw [sum_mul]
      refine (sum_le_sum fun k hk => estimate r a b c hρ n k (mem_range.mp hk)
        (ih k (mem_range.mp hk))).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((reversed w pos sw n).trans wm) (by positivity)
    apply le_of_mul_le_mul_left _ ip
    calc
      _ = ‖ind b c (r+n)*coeff n a‖ * ρ^n := by rw [norm_mul,wt,mul_assoc]
      _ ≤ wt d ρ n + ‖∑ k ∈ range n, entry b c r n k * coeff k a‖ * ρ^n := by
        rw [e,wt,← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
      _ ≤ M*K + ((‖r‖+n+1)*K)*M := add_le_add
        ((em n).trans (le_mul_of_one_le_right ((wtpos hρ d n).trans (em n)) kp)) subtotal
      _ = ((‖r‖+n+1)*M+M)*K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ig kp'

private lemma geom {x : ℝ} (hx : 0 ≤ x) (lt : x < ρ) (n : ℕ) :
    wt a x n = wt a ρ n * (x/ρ)^n := by
  unfold wt
  rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ (hx.trans_lt lt).ne']

theorem radius (roots : ∀ z, ind b c z = (z-r)*(z-t))
    (hb : Good R b) (hc : Good R c) (hd : Good R d)
    (eq : ∀ᶠ n in atTop, coeff n (L b c r a) = coeff n d) : Good R a := by
  intro x hx hxr
  obtain ⟨ρ,lt,hr⟩ := exists_between hxr
  have hp := hx.trans_lt lt
  obtain ⟨K,_,major⟩ := bounded (growing roots) hp.le (hb _ hp.le hr) (hc _ hp.le hr)
    (hd _ hp.le hr) eq
  apply Summable.of_nonneg_of_le (wtpos hx a) _
    ((summable_geometric_of_lt_one (div_nonneg hx hp.le)
      ((div_lt_one hp).mpr lt)).mul_left K)
  intro n
  rw [geom hx lt]
  exact mul_le_mul_of_nonneg_right (major n) (by positivity)

lemma Good.euler (ha : Good R a) : Good R (D a) := by
  intro x hx hxr
  obtain ⟨ρ,lt,hr⟩ := exists_between hxr
  have hp := hx.trans_lt lt
  have u := ha _ hp.le hr
  have q : ‖x/ρ‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hx hp.le)]
    exact (div_lt_one hp).mpr lt
  apply Summable.of_nonneg_of_le (wtpos hx (D a)) _
    ((summable_pow_mul_geometric_of_norm_lt_one 1 q).mul_left (∑' n, wt a ρ n))
  intro n
  have b := u.le_tsum n (fun i _ => wtpos hp.le a i)
  rw [geom hx lt, wt, coeffD, norm_mul, Complex.norm_natCast, pow_one]
  calc
    _ = wt a ρ n * ((n:ℝ) * (x/ρ)^n) := by unfold wt; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right b (by positivity)

/-- Ordinary convergence on the complex disc, equivalent to the majorant
form by passing to a slightly larger radius. -/
def Conv (R : ℝ) (a : S) := ∀ z : ℂ, ‖z‖ < R →
    ∃ l : ℂ, Tendsto (fun n => ∑ k ∈ range n, coeff k a * z^k) atTop (nhds l)

lemma Conv.good (h : Conv R a) : Good R a := by
  intro x hx hxr
  obtain ⟨ρ,lt,hr⟩ := exists_between hxr
  have hp := hx.trans_lt lt
  obtain ⟨l,hl⟩ := h ρ (by simpa [Real.norm_of_nonneg hp.le] using hr)
  have t := (hl.comp (tendsto_add_atTop_nat 1)).sub hl
  simp only [Function.comp_def,sum_range_succ,sub_self] at t
  obtain ⟨M,hM⟩ := t.norm.bddAbove_range
  apply Summable.of_nonneg_of_le (wtpos hx a) _
    ((summable_geometric_of_lt_one (div_nonneg hx hp.le)
      ((div_lt_one hp).mpr lt)).mul_left M)
  intro n
  rw [geom hx lt]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa [wt,norm_mul,norm_pow,Real.norm_of_nonneg hp.le] using hM (Set.mem_range_self n)

def term (a : S) (z : ℂ) (n : ℕ) := coeff n a * z^n

lemma Good.abs (ha : Good R a) {z : ℂ} (hz : ‖z‖ < R) :
    Summable (fun n => ‖term a z n‖) := by
  simpa [term,norm_mul,norm_pow] using (show Summable (fun n => ‖coeff n a‖ * ‖z‖^n)
    from ha _ (norm_nonneg _) hz)

lemma Good.conv (ha : Good R a) : Conv R a :=
  fun _z hz => ⟨_,(ha.abs hz).of_norm.tendsto_sum_tsum_nat⟩

lemma of_terms (h : ∀ z : ℂ, ‖z‖ < R → Summable (term a z)) : Good R a :=
  Conv.good (fun z hz => ⟨_,(h z hz).tendsto_sum_tsum_nat⟩)

lemma Good.add (ha : Good R a) (hb : Good R b) : Good R (a+b) := by
  apply of_terms
  intro z hz
  exact ((ha.abs hz).of_norm.add (hb.abs hz).of_norm).congr
    (fun n => by simp [term,add_mul])

lemma Good.neg (ha : Good R a) : Good R (-a) := by
  apply of_terms
  intro z hz
  exact (ha.abs hz).of_norm.neg.congr (fun n => by simp [term])

lemma Good.sub (ha : Good R a) (hb : Good R b) : Good R (a-b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

lemma convolution (a b : S) (z : ℂ) (n : ℕ) :
    term (a*b) z n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      term a z p.1 * term b z p.2 := by
  rw [term, coeff_mul,sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp,pow_add]
  unfold term
  ring

lemma Good.mul (ha : Good R a) (hb : Good R b) : Good R (a*b) := by
  apply of_terms
  intro z hz
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm
    (ha.abs hz) (hb.abs hz)).of_norm.congr fun n => (convolution a b z n).symm

lemma constGood (R : ℝ) (k : ℂ) : Good R (C k) := by
  apply of_terms
  intro z _
  exact summable_of_ne_finset_zero (s := {0}) (fun n h => by simp [term,coeff_C,show n ≠ 0 by simpa using h])

lemma zeroGood (R : ℝ) : Good R 0 := by simpa using constGood R 0

lemma monoGood (R : ℝ) (k : ℂ) (m : ℕ) : Good R (C k * X^m) := by
  apply of_terms
  intro z _
  exact summable_of_ne_finset_zero (s := {m}) (fun n h => by
    simp [term,show n ≠ m by simpa using h])

lemma Good.E (ha : Good R a) (r : ℂ) : Good R (PowerFormal.E r a) :=
  ha.euler.add ((constGood R r).mul ha)

lemma Good.extra (ha : Good R a) (hb : Good R b) (r : ℂ) :
    Good R (PowerFormal.extra b r a) := by
  have h₁ : Good R 1 := by simpa using constGood R 1
  have h₂ : Good R 2 := by rw [show (2:S) = 1+1 by ring]; exact h₁.add h₁
  exact (h₂.mul (ha.E r)).add ((hb.sub h₁).mul ha)

end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.PowerRadius
