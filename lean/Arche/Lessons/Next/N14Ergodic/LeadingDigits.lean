import Arche.Lessons.Next.N14Ergodic.ArcsUniformly

open Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.LeadingDigits
open ArcsUniformly

/-- The decimal digit of `y ≥ 0` at the place `10^m`, where `m` may be negative. -/
def digit (m : ℤ) (y : ℝ) : ℕ := ⌊y / (10:ℝ)^m⌋₊ % 10

/-- `d` is the first digit of `y`: the first one from the left that is not `0`. -/
def First (d : ℕ) (y : ℝ) : Prop :=
  d ≠ 0 ∧ ∃ m : ℤ, digit m y = d ∧ ∀ m' > m, digit m' y = 0

lemma First.unique {d e : ℕ} {y : ℝ} (hd : First d y) (he : First e y) : d = e := by
  obtain ⟨d0,m,hm,hz⟩ := hd
  obtain ⟨e0,l,hl,hw⟩ := he
  rcases lt_trichotomy m l with h | h | h
  · exact absurd (hl.symm.trans (hz l h)) e0
  · subst h; exact hm.symm.trans hl
  · exact absurd (hm.symm.trans (hw m h)) d0

/-- `y` begins with `d` exactly if `d·10^m ≤ y < (d+1)·10^m` for some integer `m`. -/
lemma first_iff {d : ℕ} (h1 : 1 ≤ d) (h9 : d ≤ 9) {y : ℝ} (hy : 0 < y) :
    First d y ↔ ∃ m : ℤ, d * (10:ℝ)^m ≤ y ∧ y < (d+1) * (10:ℝ)^m := by
  have p (m : ℤ) : (0:ℝ) < 10^m := by positivity
  constructor
  · rintro ⟨_,m,hm,hz⟩
    have step (l : ℤ) : ⌊y/(10:ℝ)^(l+1)⌋₊ = ⌊y/(10:ℝ)^l⌋₊/10 := by
      rw [zpow_add_one₀ (by norm_num), ← div_div]
      exact Nat.floor_div_ofNat _ 10
    -- all the floors to the left of the place m are 0
    have big : ∃ j : ℕ, ⌊y/(10:ℝ)^(m+1+j)⌋₊ = 0 := by
      obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (y/(10:ℝ)^(m+1)) (by norm_num : (1:ℝ) < 10)
      refine ⟨j, Nat.floor_eq_zero.mpr ?_⟩
      rw [zpow_add₀ (by norm_num), zpow_natCast, ← div_div, div_lt_one (by positivity)]
      exact hj
    have zero : ⌊y/(10:ℝ)^(m+1)⌋₊ = 0 := by
      obtain ⟨j,hj⟩ := big
      induction j with
      | zero => simpa using hj
      | succ j ih =>
        apply ih
        have a := hz (m+1+j) (by omega)
        rw [show m+1+((j+1:ℕ):ℤ) = m+1+j+1 by push_cast; ring, step] at hj
        unfold digit at a
        omega
    have f : ⌊y/(10:ℝ)^m⌋₊ = d := by
      rw [step] at zero
      unfold digit at hm
      omega
    rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ (p m), div_lt_iff₀ (p m)] at f
    exact ⟨m,f⟩
  · rintro ⟨m,hl,hu⟩
    refine ⟨by omega,m,?_,fun l hm => ?_⟩
    · have : ⌊y/(10:ℝ)^m⌋₊ = d := by
        rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ (p m), div_lt_iff₀ (p m)]
        exact ⟨hl,hu⟩
      unfold digit; omega
    · have : ⌊y/(10:ℝ)^l⌋₊ = 0 := by
        rw [Nat.floor_eq_zero, div_lt_one (p l)]
        have a : (10:ℝ)^(m+1) ≤ 10^l := zpow_le_zpow_right₀ (by norm_num) (by omega)
        rw [zpow_add_one₀ (by norm_num)] at a
        have b : ((d:ℝ)+1) ≤ 10 := by exact_mod_cast (by omega : d+1 ≤ 10)
        nlinarith [p m]
      unfold digit; rw [this]

/-- The arc `J_d` from `log₁₀ d` to `log₁₀ (d+1)`. -/
def arc (d : ℕ) : Set S :=
  (fun t : ℝ => (t:S)) '' Set.Ico (Real.logb 10 d) (Real.logb 10 (d+1))

lemma log_add {d : ℕ} (h1 : 1 ≤ d) :
    Real.logb 10 d + Real.logb 10 (1+1/d) = Real.logb 10 (d+1) := by
  have : (0:ℝ) < d := by exact_mod_cast h1
  rw [← Real.logb_mul this.ne' (by positivity)]
  congr 1; field_simp

lemma isArc {d : ℕ} (h1 : 1 ≤ d) : IsArc (arc d) (Real.logb 10 (1+1/d)) := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast h1
  have q : 1/(d:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hd
  have q0 : 0 < 1/(d:ℝ) := by positivity
  refine ⟨Real.logb_nonneg (by norm_num) (by linarith), ?_, Real.logb 10 d, ?_, ?_⟩
  · rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
    norm_num at q ⊢; linarith
  · rw [log_add h1]; exact Set.image_mono Set.Ioo_subset_Ico_self
  · rw [log_add h1]; exact Set.image_mono Set.Ico_subset_Icc_self

/-- The first digit of `10^t` is `d` exactly if `t` lies modulo `1` in `J_d`. -/
lemma first_arc {d : ℕ} (h1 : 1 ≤ d) (h9 : d ≤ 9) {y : ℝ} (hy : 0 < y) :
    First d y ↔ ((Real.logb 10 y : ℝ) : S) ∈ arc d := by
  have hd : (0:ℝ) < d := by exact_mod_cast h1
  have key (m : ℤ) : (d * (10:ℝ)^m ≤ y ∧ y < (d+1) * (10:ℝ)^m) ↔
      Real.logb 10 y - m ∈ Set.Ico (Real.logb 10 d) (Real.logb 10 (d+1)) := by
    have e (c : ℝ) (hc : 0 < c) : Real.logb 10 (c*(10:ℝ)^m) = Real.logb 10 c + m := by
      rw [Real.logb_mul hc.ne' (by positivity), ← Real.rpow_intCast,
        Real.logb_rpow (by norm_num) (by norm_num)]
    rw [Set.mem_Ico, le_sub_iff_add_le, sub_lt_iff_lt_add, ← e d hd, ← e (d+1) (by positivity),
      Real.logb_le_logb (by norm_num) (by positivity) hy,
      Real.logb_lt_logb_iff (by norm_num) hy (by positivity)]
  rw [first_iff h1 h9 hy]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨_,(key m).mp hm,?_⟩
    change ((Real.logb 10 y - m : ℝ) : S) = _
    rw [AddCircle.coe_sub, sub_eq_self]
    exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨m,by simp⟩
  · rintro ⟨t,ht,e⟩
    have e : ((t:ℝ):S) = ((Real.logb 10 y : ℝ) : S) := e
    have z : ((Real.logb 10 y - t : ℝ) : S) = 0 := by rw [AddCircle.coe_sub, e, sub_self]
    obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp z
    refine ⟨m,(key m).mpr ?_⟩
    have : Real.logb 10 y - m = t := by simp at hm; linarith
    rwa [this]

/-- `log₁₀ 2` is irrational. -/
lemma irrational_log : Irrational (Real.logb 10 2) := by
  rintro ⟨q,hq⟩
  have pos : 0 < Real.logb 10 2 := Real.logb_pos (by norm_num) (by norm_num)
  have hn : 0 < q.num := by
    rw [← hq] at pos; exact Rat.num_pos.mpr (by exact_mod_cast pos)
  obtain ⟨a,ha⟩ := Int.eq_ofNat_of_zero_le hn.le
  have e : (q.den:ℝ) * Real.logb 10 2 = a := by
    rw [← hq]
    have := Rat.den_mul_eq_num q
    rw [ha] at this
    exact_mod_cast this
  have f : (2:ℝ)^q.den = 10^a := by
    rw [← Real.logb_pow] at e
    have := Real.rpow_logb (b := 10) (x := (2:ℝ)^q.den) (by norm_num) (by norm_num) (by positivity)
    rw [e, Real.rpow_natCast] at this
    exact this.symm
  have f : 2^q.den = 10^a := by exact_mod_cast f
  have : 5 ∣ 2^q.den := f ▸ dvd_pow (by norm_num : 5 ∣ 10) (by omega)
  have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) this)
  omega

lemma share_congr {Y Z : Type*} {u : ℕ → Y} {v : ℕ → Z} {J : Set Y} {K : Set Z}
    (h : ∀ k, u k ∈ J ↔ v k ∈ K) (n : ℕ) : share u J n = share v K n := by
  classical
  unfold share
  congr 3
  exact Finset.filter_congr fun k _ => h k

/-! ### Exact counts -/

/-- The first digit of `2^e` in whole numbers, if the guess `⌊0.3010…·e⌋` of the place is right. -/
def lead (e : ℕ) : ℕ := 2^e / 10^(e*30102999566398119521/100000000000000000000)

lemma lead_iff {e : ℕ} (h : 1 ≤ lead e ∧ lead e ≤ 9) (d : ℕ) : First d ((2:ℝ)^e) ↔ lead e = d := by
  have f : First (lead e) ((2:ℝ)^e) := by
    rw [first_iff h.1 h.2 (by positivity)]
    refine ⟨((e*30102999566398119521/100000000000000000000 : ℕ) : ℤ),?_,?_⟩
    · rw [zpow_natCast]
      exact_mod_cast Nat.div_mul_le_self (2^e) (10^(e*30102999566398119521/100000000000000000000))
    · rw [zpow_natCast]
      exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self (lead e))
        (by positivity : 0 < 10^(e*30102999566398119521/100000000000000000000))
  exact ⟨fun g => f.unique g, fun g => g ▸ f⟩

open Classical in
lemma count {s : Finset ℕ} {d c : ℕ} (h : ∀ k ∈ s, 1 ≤ lead k ∧ lead k ≤ 9)
    (hc : (s.filter fun k => lead k = d).card = c) :
    (s.filter fun k => First d ((2:ℝ)^k)).card = c := by
  rw [← hc]
  congr 1
  exact Finset.filter_congr fun k hk => lead_iff (h k hk) d

lemma valid : ∀ k ∈ range 1001, 1 ≤ lead k ∧ lead k ≤ 9 := by decide +kernel

/-- `10^r·b^K ≤ a^K` gives `r/K ≤ log₁₀(a/b)`. -/
lemma log_lower {a b r K : ℕ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K) (h : 10^r*b^K ≤ a^K) :
    (r:ℝ)/K ≤ Real.logb 10 (a/b) := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have h : (10:ℝ)^r ≤ ((a:ℝ)/b)^K := by
    rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast h
  have := Real.logb_le_logb_of_le (b := 10) (by norm_num) (by positivity) h
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
  rw [div_le_iff₀ hK']; linarith

lemma log_upper {a b r K : ℕ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K) (h : a^K < 10^r*b^K) :
    Real.logb 10 (a/b) < (r:ℝ)/K := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have h : ((a:ℝ)/b)^K < (10:ℝ)^r := by
    rw [div_pow, div_lt_iff₀ (by positivity)]; exact_mod_cast h
  have := Real.logb_lt_logb (b := 10) (by norm_num) (by positivity) h
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
  rw [lt_div_iff₀ hK']; linarith

/-- The limits `0.0579…` and `0.0511…`. -/
lemma values : (0.0579 ≤ Real.logb 10 (1+1/(7:ℕ)) ∧ Real.logb 10 (1+1/(7:ℕ)) < 0.0580) ∧
    0.0511 ≤ Real.logb 10 (1+1/(8:ℕ)) ∧ Real.logb 10 (1+1/(8:ℕ)) < 0.0512 := by
  have a := log_lower (a := 8) (b := 7) (r := 579) (K := 10000) (by simp) (by simp) (by simp)
    (by decide +kernel)
  have b := log_upper (a := 8) (b := 7) (r := 580) (K := 10000) (by simp) (by simp) (by simp)
    (by decide +kernel)
  have c := log_lower (a := 9) (b := 8) (r := 511) (K := 10000) (by simp) (by simp) (by simp)
    (by decide +kernel)
  have d := log_upper (a := 9) (b := 8) (r := 512) (K := 10000) (by simp) (by simp) (by simp)
    (by decide +kernel)
  norm_num at a b c d ⊢
  exact ⟨⟨a,b⟩,c,d⟩

open Classical in
/-- ana.orbit-means.eg-leading-digits. The shares of the first digits of `c·2^k`, uniformly in
`c > 0`; the counts among the first `46` and the first `1000` powers of two. -/
theorem leadingDigits :
    (∀ d : ℕ, 1 ≤ d → d ≤ 9 → ∀ ε > 0, ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ c : ℝ, 0 < c →
      |share (fun k => c * 2^k) {y | First d y} n - Real.logb 10 (1+1/d)| ≤ ε) ∧
    (∀ d : ℕ, 1 ≤ d → d ≤ 9 → ∀ c : ℝ, 0 < c → ∀ k : ℕ, First d (c * 2^k) ↔
      ((Real.logb 10 c + k * Real.logb 10 2 : ℝ) : S) ∈ arc d) ∧
    Irrational (Real.logb 10 2) ∧
    ((range 46).filter fun k => First 8 ((2:ℝ)^k)).card = 5 ∧
    ((range 46).filter fun k => First 7 ((2:ℝ)^k)).card = 0 ∧
    2^46 = 70368744177664 ∧ First 7 ((2:ℝ)^46) ∧
    ((0.0579 ≤ Real.logb 10 (1+1/(7:ℕ)) ∧ Real.logb 10 (1+1/(7:ℕ)) < 0.0580) ∧
      0.0511 ≤ Real.logb 10 (1+1/(8:ℕ)) ∧ Real.logb 10 (1+1/(8:ℕ)) < 0.0512) ∧
    ((range 1000).filter fun k => First 7 ((2:ℝ)^k)).card = 56 ∧
    ((range 1000).filter fun k => First 8 ((2:ℝ)^k)).card = 52 := by
  have pt (d : ℕ) (h1 : 1 ≤ d) (h9 : d ≤ 9) (c : ℝ) (hc : 0 < c) (k : ℕ) : First d (c * 2^k) ↔
      ((Real.logb 10 c + k * Real.logb 10 2 : ℝ) : S) ∈ arc d := by
    rw [first_arc h1 h9 (by positivity), Real.logb_mul hc.ne' (by positivity), Real.logb_pow]
  have v46 : ∀ k ∈ range 46, 1 ≤ lead k ∧ lead k ≤ 9 :=
    fun k hk => valid k (by simp at hk ⊢; omega)
  have v1000 : ∀ k ∈ range 1000, 1 ≤ lead k ∧ lead k ≤ 9 :=
    fun k hk => valid k (by simp at hk ⊢; omega)
  refine ⟨fun d h1 h9 ε hε => ?_, pt, irrational_log, count v46 (by decide +kernel),
    count v46 (by decide +kernel), by norm_num,
    (lead_iff (valid 46 (by simp)) 7).mpr (by decide +kernel), values,
    count v1000 (by decide +kernel), count v1000 (by decide +kernel)⟩
  obtain ⟨n₀,hp,h⟩ := arcsUniformly irrational_log (isArc h1) hε
  refine ⟨n₀,hp,fun n hn c hc => ?_⟩
  have := h n hn ((Real.logb 10 c : ℝ) : S)
  have e (k : ℕ) : ((Real.logb 10 c : ℝ) : S) + ((k * Real.logb 10 2 : ℝ) : S) ∈ arc d ↔
      c * 2^k ∈ {y | First d y} := by
    rw [← AddCircle.coe_add]; exact (pt d h1 h9 c hc k).symm
  rwa [share_congr e] at this

end Arche.Lessons.Next.N14Ergodic.LeadingDigits
