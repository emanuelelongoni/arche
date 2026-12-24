import Mathlib
open Real Finset
namespace Arche.Lessons.GraphSpectra.Cycle

/-- comb.spectra.eg-cycle. Both trigonometric recurrences at a lifted vertex. -/
theorem modes (θ x : ℝ) :
    2 * cos (θ*x) - cos (θ*(x-1)) - cos (θ*(x+1)) =
      (2-2*cos θ)*cos (θ*x) ∧
    2 * sin (θ*x) - sin (θ*(x-1)) - sin (θ*(x+1)) =
      (2-2*cos θ)*sin (θ*x) := by
  rw [mul_sub, mul_add, mul_one, cos_sub, cos_add, sin_sub, sin_add]
  constructor <;> ring

/-- comb.spectra.eg-cycle. Counting cut edges by the index of the first end,
a proper nonempty set has both an exit and an entrance. -/
theorem boundary {n : ℕ} [NeZero n] (S : Finset (ZMod n))
    (hs : S.Nonempty) (hp : S ≠ univ) :
    2 ≤ (univ.filter fun i : ZMod n => ¬ (i ∈ S ↔ i+1 ∈ S)).card := by
  have step (T : Finset (ZMod n)) (ht : T.Nonempty) (hu : T ≠ univ) :
      ∃ i ∈ T, i+1 ∉ T := by
    by_contra! h
    obtain ⟨x, hx⟩ := ht
    have walk (k : ℕ) : x + k ∈ T := by
      induction k with
      | zero => simpa
      | succ k ih => simpa [add_assoc] using h _ ih
    apply hu
    apply eq_univ_of_forall
    intro y
    simpa using walk (y-x).val
  obtain ⟨x, hx, hx'⟩ := step S hs hp
  obtain ⟨y, hy, hy'⟩ := step Sᶜ ⟨x+1, mem_compl.mpr hx'⟩
    (by intro h; have : x ∈ Sᶜ := h ▸ mem_univ x; exact mem_compl.mp this hx)
  simp only [mem_compl, not_not] at hy hy'
  have ne : x ≠ y := by rintro rfl; contradiction
  have sub : ({x,y} : Finset (ZMod n)) ⊆
      univ.filter fun i : ZMod n => ¬ (i ∈ S ↔ i+1 ∈ S) := by
    intro i hi
    simp at hi
    rcases hi with rfl | rfl <;> simp_all
  simpa [ne] using card_le_card sub

/-- comb.spectra.eg-cycle. The initial half of the cyclic ordering attains two. -/
theorem arc {n m : ℕ} [NeZero n] (hn : n = 2*m) (hm : 2 ≤ m) :
    ∃ S : Finset (ZMod n), S.card = m ∧
      (univ.filter fun i : ZMod n => ¬ (i ∈ S ↔ i+1 ∈ S)).card = 2 := by
  let S := (range m).image (fun k : ℕ => (k : ZMod n))
  have small (k : ℕ) (hk : k < n) : (k : ZMod n).val = k := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  have size : S.card = m := by
    unfold S
    rw [card_image_of_injOn, card_range]
    intro x hx y hy eq
    simp at hx hy
    have := congrArg ZMod.val eq
    rwa [small x (by omega), small y (by omega)] at this
  have mem (i : ZMod n) : i ∈ S ↔ i.val < m := by
    constructor
    · intro h
      obtain ⟨k, hk, rfl⟩ := mem_image.mp h
      rw [mem_range] at hk
      rwa [small k (by omega)]
    · intro h
      exact mem_image.mpr ⟨i.val, mem_range.mpr h, ZMod.natCast_zmod_val i⟩
  refine ⟨S, size, le_antisymm ?_ (boundary S (card_pos.mp (by omega)) ?_)⟩
  · have sub : (univ.filter fun i : ZMod n => ¬ (i ∈ S ↔ i+1 ∈ S)) ⊆
        ({↑(m-1 : ℕ), ↑(n-1 : ℕ)} : Finset (ZMod n)) := by
      intro i hi
      have h := (mem_filter.mp hi).2
      rw [mem, mem] at h
      have lt := i.val_lt
      by_cases last : i.val + 1 < n
      · rw [ZMod.val_add_of_lt (by rw [ZMod.val_one'' (by omega)]; exact last),
          ZMod.val_one'' (by omega)] at h
        exact mem_insert.mpr (.inl (by rw [show m-1 = i.val by omega, ZMod.natCast_zmod_val]))
      · exact mem_insert.mpr (.inr (mem_singleton.mpr (by
          rw [show n-1 = i.val by omega, ZMod.natCast_zmod_val])))
    exact (card_le_card sub).trans (card_insert_le _ _ |>.trans (by simp))
  · intro h
    rw [h, card_univ, ZMod.card] at size
    omega

/-- comb.spectra.eg-cycle. Estimate the first frequency and the Cheeger upper bound. -/
theorem bounds (n : ℝ) (hn : 0 < n) :
    1 - cos (2*π/n) ≤ 2*π^2/n^2 ∧
    √(2*(1-cos (2*π/n))) ≤ π*(2/n) := by
  have h : 1 - cos (2*π/n) ≤ 2*π^2/n^2 := by
    calc
      _ ≤ (2*π/n)^2 / 2 := by linarith [one_sub_sq_div_two_le_cos (x := 2*π/n)]
      _ = _ := by ring
  refine ⟨h, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  convert mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2) using 1
  ring

noncomputable section
open ZMod AddChar
variable {n m : ℕ} [NeZero n]
def wave (k x : ZMod n) := stdAddChar (k*x)
def angle (k : ZMod n) := 2*π*k.val/n
def mu (k : ZMod n) := 2-2*cos (angle k)

lemma trig (k x : ZMod n) :
    wave k x = (cos (angle k*x.val) : ℂ) + sin (angle k*x.val) * Complex.I := by
  have a := stdAddChar_coe (N := n) ((k.val:ℤ)*x.val)
  push_cast at a
  rw [natCast_zmod_val,natCast_zmod_val] at a
  unfold wave
  rw [a,Complex.ofReal_sin,Complex.ofReal_cos,← Complex.exp_mul_I]
  congr 1
  unfold angle
  push_cast
  ring

lemma negative (k x : ZMod n) : wave (-k) x = star (wave k x) := by
  simp [wave,neg_mul,map_neg_eq_inv,stdAddChar_apply,← Circle.coe_inv_eq_conj]

lemma recurrence (k x : ZMod n) :
    2*wave k x - wave k (x-1) - wave k (x+1) = mu k * wave k x := by
  have s : wave k (x-1) = wave k x * wave (-k) 1 := by
    simp [wave,sub_eq_add_neg,mul_add,map_add_eq_mul]
  have t : wave k (x+1) = wave k x * wave k 1 := by
    simp [wave,mul_add,map_add_eq_mul]
  rw [s,t,negative]
  have a : wave k 1 = (cos (angle k):ℂ) + sin (angle k)*Complex.I := by
    have h := stdAddChar_coe (N := n) (k.val:ℤ)
    push_cast at h
    rw [natCast_zmod_val] at h
    unfold wave
    rw [mul_one,h,Complex.ofReal_sin,Complex.ofReal_cos,← Complex.exp_mul_I]
    congr 1
    unfold angle
    push_cast
    ring
  rw [a]
  simp [mu, -Complex.ofReal_cos,-Complex.ofReal_sin]
  ring

lemma reflect (hn : n = 2*m) (k : ZMod n) :
    ∃ j : ZMod n, j.val ≤ m ∧ (k = j ∨ k = -j) := by
  by_cases h : k.val ≤ m
  · exact ⟨k,h,.inl rfl⟩
  have : NeZero k := ⟨by intro e; simp [e] at h⟩
  exact ⟨-k,by rw [val_neg_of_ne_zero]; omega,.inr (neg_neg _).symm⟩

/-- comb.spectra.eg-cycle. Fourier synthesis with real sine and cosine
coefficients, reflecting frequencies above the midpoint. -/
theorem spanning (hn : n = 2*m) (f : ZMod n → ℝ) :
    ∃ (j : ZMod n → ZMod n) (a b : ZMod n → ℝ), (∀ k, (j k).val ≤ m) ∧
    ∀ x, f x = ∑ k, (a k*cos (angle (j k)*x.val) + b k*sin (angle (j k)*x.val)) := by
  classical
  obtain ⟨c,h⟩ := dft.surjective (fun i => (f i:ℂ))
  choose j hj he using fun k : ZMod n => reflect hn (-k)
  refine ⟨j,fun k => (c k).re,fun k => if -k = j k then -(c k).im else (c k).im,hj,?_⟩
  intro x
  have e := congrArg Complex.re (congrFun h x)
  rw [dft_apply,Complex.re_sum] at e
  refine e.symm.trans (sum_congr rfl ?_)
  intro k _
  rw [smul_eq_mul,← neg_mul,← wave]
  dsimp only
  split_ifs with a
  · rw [a,trig]; simp [-Complex.ofReal_cos,-Complex.ofReal_sin]; ring
  · rw [(he k).resolve_left a,negative,trig]; simp [-Complex.ofReal_cos,-Complex.ofReal_sin]; ring

def eigen (r : ℝ) : Prop := ∃ f : ZMod n → ℝ, f ≠ 0 ∧
  ∀ x, 2*f x - f (x-1) - f (x+1) = r*f x

lemma frequency {r : ℝ} (h : eigen (n := n) r) : ∃ k : ZMod n, r = mu k := by
  obtain ⟨f,ne,hf⟩ := h
  obtain ⟨c,hc⟩ := dft.surjective (fun i => (f i:ℂ))
  have a : dft (fun k => (mu (-k):ℂ)*c k) = dft (fun k => (r:ℂ)*c k) := by
    funext x
    have eq (y : ZMod n) : ∑ k, wave (-k) y * c k = (f y:ℂ) := by
      simpa only [dft_apply,wave,neg_mul,smul_eq_mul] using congrFun hc y
    simp only [dft_apply,smul_eq_mul,← neg_mul,← wave.eq_def]
    calc
      _ = 2*(f x:ℂ) - f (x-1) - f (x+1) := by
        rw [← eq,← eq,← eq,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
        apply sum_congr rfl
        intro k _
        linear_combination -c k * recurrence (-k) x
      _ = (r:ℂ)*f x := by exact_mod_cast hf x
      _ = _ := by
        rw [← eq,mul_sum]
        apply sum_congr rfl
        intro k _
        ring
  by_contra! no
  apply ne
  funext x
  have z : c = 0 := by
    funext k
    exact (mul_eq_mul_right_iff.mp (congrFun (dft.injective a) k)).resolve_left
      (by exact_mod_cast (no (-k)).symm)
  rw [z,map_zero] at hc
  simpa using (congrFun hc x).symm

lemma mu_neg (k : ZMod n) : mu (-k) = mu k := by
  have h := recurrence (-k) 0
  simp only [negative] at h
  have e := congrArg star (recurrence k 0)
  simp [show wave k 0 = 1 by simp [wave]] at h e
  exact_mod_cast h.symm.trans e

/-- comb.spectra.eg-cycle. The two real modes on the quotient. -/
theorem realModes (k x : ZMod n) :
    (2*(wave k x).re - (wave k (x-1)).re - (wave k (x+1)).re = mu k*(wave k x).re) ∧
    (2*(wave k x).im - (wave k (x-1)).im - (wave k (x+1)).im = mu k*(wave k x).im) := by
  constructor
  · simpa using congrArg Complex.re (recurrence k x)
  · simpa using congrArg Complex.im (recurrence k x)

/-- comb.spectra.eg-cycle. The first positive eigenvalue. -/
theorem second (hn : n = 2*m) (hm : 2 ≤ m) :
    IsLeast {r : ℝ | 0 < r ∧ eigen (n := n) r} (2-2*cos (2*π/n)) := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have top (k : ZMod n) (hk : k.val ≤ m) : angle k ≤ π := by
    apply (div_le_iff₀ np).mpr
    have a : (2:ℝ)*k.val ≤ n := by exact_mod_cast (show 2*k.val ≤ n by omega)
    nlinarith [mul_le_mul_of_nonneg_left a pi_pos.le]
  have one : (1 : ZMod n).val = 1 := val_one'' (by omega)
  have e : angle (1 : ZMod n) = 2*π/n := by simp [angle,one]
  constructor
  · constructor
    · have h := top 1 (by omega)
      rw [e] at h
      have a := strictAntiOn_cos (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
        (show 2*π/n ∈ Set.Icc 0 π from ⟨by positivity,h⟩) (by positivity)
      rw [cos_zero] at a
      linarith
    · refine ⟨fun x => (wave (1 : ZMod n) x).re,?_,fun x => ?_⟩
      · intro a; simpa [wave] using congrFun a 0
      · simpa only [mu,e] using (realModes 1 x).1
  · rintro r ⟨hr,he⟩
    obtain ⟨k,rfl⟩ := frequency he
    obtain ⟨j,hj,h⟩ := reflect hn k
    have eq : mu k = mu j := by rcases h with rfl|rfl; rfl; exact mu_neg _
    rw [eq] at hr ⊢
    have pos : 1 ≤ j.val := by
      by_contra! h
      simp [mu,angle,show j.val = 0 by omega] at hr
    have low : 2*π/n ≤ angle j := by
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
        (by exact_mod_cast pos)) np.le
    unfold mu
    linarith [cos_le_cos_of_nonneg_of_le_pi (by positivity) (top j hj) low]

/-- comb.spectra.eg-cycle. Exact minimum boundary ratio and comparison
of both bounds with that minimum. -/
theorem conductance (hn : n = 2*m) (hm : 2 ≤ m) :
    IsLeast {r : ℝ | ∃ S : Finset (ZMod n), S.Nonempty ∧ S.card ≤ m ∧
      r = ((univ.filter fun i : ZMod n => ¬ (i ∈ S ↔ i+1 ∈ S)).card:ℝ)/(2*S.card)}
      (2/n) ∧
    2/(n:ℝ) ≤ √(2*(1-cos (2*π/n))) ∧
    √(2*(1-cos (2*π/n))) ≤ π*(2/n) ∧
    (1-cos (2*π/n))/2 ≤ (π^2/(2*n))*(2/n) := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have mp : (2:ℝ)*m = n := by exact_mod_cast hn.symm
  obtain ⟨lo,up⟩ := bounds n np
  refine ⟨⟨?_,?_⟩,?_,up,?_⟩
  · obtain ⟨S,hs,h⟩ := arc hn hm
    exact ⟨S,card_pos.mp (by omega),hs.le,by rw [h,hs,mp]; norm_num⟩
  · rintro r ⟨S,hS,hs,rfl⟩
    have b := boundary S hS (by intro a; rw [a,card_univ,ZMod.card] at hs; omega)
    apply div_le_div₀ (by positivity) (by exact_mod_cast b) (by have := card_pos.mpr hS; positivity) (by exact_mod_cast (show 2*S.card ≤ n by omega))
  · have a : π/n ≤ π/2 := div_le_div_of_nonneg_left pi_pos.le (by norm_num)
      (by exact_mod_cast (show 2 ≤ n by omega))
    have b := Real.mul_le_sin (show 0 ≤ π/n by positivity) a
    rw [show 2*π/(n:ℝ) = 2*(π/n) by ring,cos_two_mul_eq_one_sub]
    rw [Real.le_sqrt (by positivity) (by nlinarith [sq_nonneg (sin (π/n))])]
    have c : 2/(n:ℝ) ≤ sin (π/n) := by
      convert b using 1
      field_simp
    nlinarith [sq_le_sq₀ (by positivity : (0:ℝ) ≤ 2/n) ((show (0:ℝ) ≤ 2/n by positivity).trans c) |>.mpr c,show (0:ℝ) < 2/n by positivity]
  · convert div_le_div_of_nonneg_right lo (by norm_num : (0:ℝ) ≤ 2) using 1
    ring

lemma constants (f : ZMod n → ℝ) (h : ∀ x, 2*f x - f (x-1) - f (x+1) = 0) :
    ∃ c, ∀ x, f x = c := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ f univ_nonempty
  have step (k : ℕ) : f (i+k) = f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,← add_assoc]
      linarith [hi (i+k-1) (mem_univ _),hi (i+k+1) (mem_univ _),h (i+k)]
  exact ⟨f i,fun x => by simpa using step (x-i).val⟩

/-- comb.spectra.eg-cycle. The cyclic difference operator has only
constants at zero, and its spectral gap controls the exact cut ratio. -/
theorem longCycle (hn : n = 2*m) (hm : 2 ≤ m) :
    (∀ r, eigen (n := n) r → 0 ≤ r) ∧
    (∀ f : ZMod n → ℝ, (∀ x, 2*f x - f (x-1) - f (x+1) = 0) ↔ ∃ c, ∀ x, f x = c) ∧
    IsLeast {r : ℝ | 0 < r ∧ eigen (n := n) r} (2-2*cos (2*π/n)) ∧
    (2-2*cos (2*π/n))/2 = 1-cos (2*π/n) ∧
    1-cos (2*π/n) ≤ 2*π^2/n^2 ∧
    IsLeast {r : ℝ | ∃ S : Finset (ZMod n), S.Nonempty ∧ S.card ≤ m ∧
      r = ((univ.filter fun i : ZMod n => ¬ (i ∈ S ↔ i+1 ∈ S)).card:ℝ)/(2*S.card)}
      (2/n) ∧
    2/(n:ℝ) ≤ √(2*(1-cos (2*π/n))) ∧
    √(2*(1-cos (2*π/n))) ≤ π*(2/n) ∧
    (1-cos (2*π/n))/2 ≤ (π^2/(2*n))*(2/n) := by
  refine ⟨?_,fun f => ⟨constants f,?_⟩,second hn hm,by ring,
    (bounds n (by exact_mod_cast (show 0 < n by omega))).1,conductance hn hm⟩
  · intro r hr
    obtain ⟨k,rfl⟩ := frequency hr
    unfold mu
    linarith [cos_le_one (angle k)]
  · rintro ⟨c,h⟩ x
    rw [h,h,h]; ring

end
end Arche.Lessons.GraphSpectra.Cycle
