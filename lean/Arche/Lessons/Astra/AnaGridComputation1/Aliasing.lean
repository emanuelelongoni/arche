import Mathlib

namespace Arche.Lessons.Astra.AnaGridComputation1.Aliasing
open Complex
open scoped Real
noncomputable section

def coeff (f : ℝ → ℂ) := AddCircle.fourierCoeffOn (by positivity : 0 < 2*π) f
def N (n : ℕ) := 2*n+1
def grid (n l : ℕ) : ℝ := 2*π*l/N n
def wave (j : ℤ) (x : ℝ) : ℂ := cexp (j * (x * I))
def band (n : ℕ) := Finset.Icc (-(n:ℤ)) (n:ℤ)
def gamma (n : ℕ) (f : ℝ → ℂ) (j : ℤ) : ℂ :=
  (∑ l ∈ Finset.range (N n), f (grid n l) * wave (-j) (grid n l)) / N n
def poly (n : ℕ) (a : ℤ → ℂ) (x : ℝ) := ∑ j ∈ band n, a j * wave j x
def F (n : ℕ) (f : ℝ → ℂ) := poly n (gamma n f)

lemma series (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f (2*π))
    (hc : Summable (fun j => ‖coeff f j‖)) (x : ℝ) :
    HasSum (fun j => coeff f j * wave j x) (f x) := by
  let T := 2*π - 0
  let _ : Fact (0 < T) := ⟨by unfold T; rw [sub_zero]; positivity⟩
  have ht : Function.Periodic f T := by simpa [T] using hp
  let g : C(AddCircle T, ℂ) := ⟨AddCircle.liftIoc T 0 f,
    AddCircle.liftIoc_continuous (ht 0).symm hf.continuousOn⟩
  have h := AddCircle.hasSum_fourier_series_apply_of_summable (f := g) (Summable.of_norm hc) (x : AddCircle T)
  rw [show g (x : AddCircle T) = f x from AddCircle.liftIoc_coe_apply_of_periodic ht 0 x] at h
  refine h.congr_fun fun j => ?_
  change coeff f j * wave j x = coeff f j * AddCircle.fourier j (x : AddCircle T)
  rw [wave, AddCircle.fourier_coe_apply]
  congr 2
  unfold T
  push_cast
  have hn : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

lemma size (j : ℤ) (x : ℝ) : ‖wave j x‖ = 1 := by simp [wave, norm_exp]

lemma mulWave (i j : ℤ) (x : ℝ) : wave i x * wave (-j) x = wave (i-j) x := by
  rw [wave, wave, wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma npos (n : ℕ) : 0 < N n := by unfold N; omega

private lemma root (n : ℕ) (j : ℤ) :
    wave j (grid n 1) = 1 ↔ (N n : ℤ) ∣ j := by
  have hn : (N n : ℂ) ≠ 0 := by exact_mod_cast (npos n).ne'
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [wave, grid, Complex.exp_eq_one_iff]
  push_cast
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k, ?_⟩
    field_simp at h
    norm_cast at h
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    field_simp

private lemma power (n l : ℕ) (j : ℤ) :
    wave j (grid n l) = wave j (grid n 1)^l := by
  rw [wave,wave,← Complex.exp_natCast_mul,grid,grid]
  congr 1
  push_cast
  ring

lemma orth (n : ℕ) (j : ℤ) :
    (∑ l ∈ Finset.range (N n), wave j (grid n l)) / N n =
      if (N n : ℤ) ∣ j then 1 else 0 := by
  have hn : (N n : ℂ) ≠ 0 := by exact_mod_cast (npos n).ne'
  rw [Finset.sum_congr rfl (fun l _ => power n l j)]
  split_ifs with h
  · simp [(root n j).mpr h, hn]
  · have hz : wave j (grid n 1)^N n = 1 := by
      rw [← power, wave, grid]
      push_cast
      rw [mul_div_cancel_right₀ _ hn]
      exact exp_int_mul_two_pi_mul_I j
    have he := geom_sum_mul (wave j (grid n 1)) (N n)
    rw [hz, sub_self] at he
    rw [(mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (mt (root n j).mp h)), zero_div]

private def rep (n : ℕ) (i : ℤ) := (i+n) % (N n : ℤ) - n

private lemma inside (n : ℕ) (i : ℤ) : rep n i ∈ band n := by
  rw [band,Finset.mem_Icc,rep]
  have hp : 0 < (N n:ℤ) := by exact_mod_cast npos n
  have a := Int.emod_nonneg (i+n) hp.ne'
  have b := Int.emod_lt_of_pos (i+n) hp
  unfold N at *
  omega

private lemma same (n : ℕ) (i : ℤ) : (N n:ℤ) ∣ i - rep n i := by
  rw [rep, show i - ((i+n) % (N n:ℤ) - n) = (i+n) - (i+n) % (N n:ℤ) by ring]
  exact Int.dvd_self_sub_emod

private lemma unique {n : ℕ} {i j : ℤ} (hi : i ∈ band n) (hj : j ∈ band n)
    (h : (N n:ℤ) ∣ i-j) : i = j := by
  by_contra he
  have e := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr he)) (show (N n:ℤ) ∣ |i-j| by rcases abs_choice (i-j) with e|e <;> rw [e] <;> simp only [dvd_neg, h])
  simp only [band, Finset.mem_Icc, N] at *
  rcases abs_choice (i-j) with heq | heq <;> omega

private lemma equivRep {n : ℕ} {j : ℤ} (hj : j ∈ band n) (i : ℤ) :
    (N n:ℤ) ∣ i-j ↔ rep n i = j := by
  constructor
  · intro h
    apply unique (inside n i) hj
    rw [show rep n i - j = (i-j) - (i-rep n i) by ring]
    exact dvd_sub h (same n i)
  · rintro rfl; exact same n i

variable {f : ℝ → ℂ}

def expansion (f : ℝ → ℂ) := ∀ x, HasSum (fun j => coeff f j * wave j x) (f x)

private lemma proj (n : ℕ) (hf : expansion f) (j : ℤ) :
    HasSum (fun i => if (N n:ℤ) ∣ i-j then coeff f i else 0) (gamma n f j) := by
  have h := hasSum_sum (s := Finset.range (N n))
    (fun l _ => (hf (grid n l)).mul_right (wave (-j) (grid n l)))
  refine (h.div_const (N n : ℂ)).congr_fun fun i => ?_
  simp only [mul_assoc, mulWave, ← Finset.mul_sum, mul_div_assoc, orth]
  split <;> simp

lemma aliases (n : ℕ) (hf : expansion f) (j : ℤ) :
    HasSum (fun m : ℤ => coeff f (j + m * N n)) (gamma n f j) := by
  let g (m : ℤ) := j + m * N n
  have hn : (N n:ℤ) ≠ 0 := by exact_mod_cast (npos n).ne'
  have hi : Function.Injective g := by
    intro a b h
    exact mul_right_cancel₀ hn (add_left_cancel h)
  have he : ∀ i ∉ Set.range g, (if (N n:ℤ) ∣ i-j then coeff f i else 0) = 0 := by
    intro i h
    apply ite_eq_right
    rintro ⟨m, hm⟩
    exact h ⟨m, by unfold g; linarith⟩
  refine ((hi.hasSum_iff he).mpr (proj n hf j)).congr_fun fun m => ?_
  simp [g]

private lemma folded (n : ℕ) (hf : expansion f) (x : ℝ) :
    HasSum (fun i => coeff f i * wave (rep n i) x) (F n f x) := by
  have h := hasSum_sum (s := band n) (fun j _ => (proj n hf j).mul_right (wave j x))
  refine h.congr_fun fun i => ?_
  rw [Finset.sum_eq_single_of_mem _ (inside n i)]
  · simp [same]
  · intro j hj hj'
    rw [ite_eq_right (mt (equivRep hj i).mp (Ne.symm hj')), zero_mul]

lemma interpolate (n : ℕ) (hf : expansion f) (l : ℕ) : F n f (grid n l) = f (grid n l) := by
  apply (folded n hf _).unique
  refine (hf _).congr_fun fun i => ?_
  have e : wave (i-rep n i) (grid n l) = 1 := by
    rw [power, (root n _).mpr (same n i), one_pow]
  have q : wave i (grid n l) = wave (rep n i) (grid n l) := by
    rw [wave, wave, Complex.exp_eq_exp_iff_exp_sub_eq_one, ← sub_mul, ← Int.cast_sub]
    exact e
  rw [q]

lemma recover (n : ℕ) (a : ℤ → ℂ) {j : ℤ} (hj : j ∈ band n) :
    gamma n (poly n a) j = a j := by
  unfold gamma poly
  simp_rw [Finset.sum_mul, mul_assoc, mulWave]
  rw [Finset.sum_comm, Finset.sum_div]
  simp_rw [← Finset.mul_sum, mul_div_assoc, orth]
  rw [Finset.sum_eq_single_of_mem _ hj]
  · simp
  · intro i hi he
    rw [ite_eq_right (mt (unique hi hj) he), mul_zero]

private lemma small (n : ℕ) (i : ℤ) (hi : |i| ≤ (n:ℤ)) : rep n i = i :=
  unique (inside n i) (Finset.mem_Icc.mpr (abs_le.mp hi)) (by
    rw [← neg_sub, dvd_neg]; exact same n i)

private lemma tailBound (n : ℕ) {w : ℤ → ℂ} {a b : ℂ} {u : ℤ → ℝ}
    (ha : HasSum w a) (v : ℤ → ℂ) (hb : HasSum v b) (hs : Summable u)
    (hi : ∀ i, |i| ≤ (n:ℤ) → w i = v i)
    (h : ∀ i, ‖w i‖ ≤ u i ∧ ‖v i‖ ≤ u i) :
    ‖a-b‖ ≤ 2 * ∑' i : ℤ, if (n : ℤ) < |i| then u i else 0 := by
  have ht : Summable (fun i => if (n:ℤ) < |i| then u i else 0) :=
    by
      convert hs.indicator {i | (n:ℤ) < |i|} using 1
      funext i
      simp [Set.indicator]
  apply (ha.sub hb).norm_le_of_bounded (ht.hasSum.mul_left 2)
  intro i
  split
  · linarith [(h i).1, (h i).2, norm_sub_le (w i) (v i)]
  · next he => simp [hi i (le_of_not_gt he)]

theorem error (n : ℕ) (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f (2*π))
    (hc : Summable (fun j => ‖coeff f j‖)) (x : ℝ) :
    ‖f x - F n f x‖ ≤ 2 * ∑' j : ℤ, if (n : ℤ) < |j| then ‖coeff f j‖ else 0 := by
  have h := series f hf hp hc
  exact tailBound n (h x) _ (folded n h x) hc (fun i hi => by rw [small n i hi])
    (fun i => by simp [size])

private def dw (j : ℤ) (x : ℝ) := wave j x * (j * I)

private lemma dwSize (j : ℤ) (x : ℝ) : ‖dw j x‖ = |(j:ℝ)| := by
  simp [dw, size]

private lemma dwHas (c : ℂ) (j : ℤ) (x : ℝ) :
    HasDerivAt (fun t => c * wave j t) (c * dw j x) x := by
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := ofRealCLM.hasDerivAt
  simpa only [wave, dw, one_mul] using (((h.mul_const I).const_mul (j:ℂ)).cexp.const_mul c)

private lemma smaller (n : ℕ) (j : ℤ) : |(rep n j:ℝ)| ≤ |(j:ℝ)| := by
  by_cases h : |j| ≤ (n:ℤ)
  · rw [small n j h]
  have hi : |rep n j| ≤ (n:ℤ) := abs_le.mpr (Finset.mem_Icc.mp (inside n j))
  exact_mod_cast hi.trans (le_of_not_ge h)

private lemma derive {q : ℤ → ℤ} {g : ℝ → ℂ}
    (h : ∀ x, HasSum (fun j => coeff f j * wave (q j) x) (g x))
    (hq : ∀ j, |(q j:ℝ)| ≤ |(j:ℝ)|)
    (hd : Summable (fun j : ℤ => |(j:ℝ)| * ‖coeff f j‖)) :
    Differentiable ℝ g ∧ Continuous (deriv g) ∧
    ∀ x, HasSum (fun j => coeff f j * dw (q j) x) (deriv g x) := by
  have hb (j : ℤ) (x : ℝ) : ‖coeff f j * dw (q j) x‖ ≤ |(j:ℝ)| * ‖coeff f j‖ := by
    rw [norm_mul, dwSize, mul_comm]
    exact mul_le_mul_of_nonneg_right (hq j) (norm_nonneg _)
  have he : (fun x => ∑' j, coeff f j * wave (q j) x) = g := funext fun x => (h x).tsum_eq
  have H := hasDerivAt_tsum hd (fun j x => dwHas (coeff f j) (q j) x) hb (h 0).summable
  rw [he] at H
  have e : deriv g = fun x => ∑' j, coeff f j * dw (q j) x := funext fun x => (H x).deriv
  refine ⟨fun x => (H x).differentiableAt, ?_, ?_⟩
  · rw [e]
    exact continuous_tsum (fun j => by unfold dw wave; fun_prop) hd hb
  · intro x
    rw [(H x).deriv]
    exact (Summable.of_norm_bounded hd (fun j => hb j x)).hasSum

theorem certificate (n : ℕ) (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f (2*π))
    (hc : Summable (fun j => ‖coeff f j‖)) :
    (∀ j : ℤ, HasSum (fun m : ℤ => coeff f (j + m * N n)) (gamma n f j)) ∧
    (∀ l : ℕ, l < N n → F n f (grid n l) = f (grid n l)) ∧
    (∀ a : ℤ → ℂ, (∀ l : ℕ, l < N n → poly n a (grid n l) = f (grid n l)) →
      (∀ j ∈ band n, a j = gamma n f j) ∧ poly n a = F n f) ∧
    (∀ x : ℝ, ‖f x - F n f x‖ ≤ 2 * ∑' j : ℤ, if (n:ℤ) < |j| then ‖coeff f j‖ else 0) ∧
    (Summable (fun j : ℤ => |(j:ℝ)| * ‖coeff f j‖) →
      Differentiable ℝ f ∧ Continuous (deriv f) ∧ Differentiable ℝ (F n f) ∧
      ∀ x : ℝ, ‖deriv f x - deriv (F n f) x‖ ≤
        2 * ∑' j : ℤ, if (n:ℤ) < |j| then |(j:ℝ)| * ‖coeff f j‖ else 0) := by
  have h := series f hf hp hc
  refine ⟨aliases n h, fun l _ => interpolate n h l, ?_, error n f hf hp hc, ?_⟩
  · intro a ha
    have he (j : ℤ) (hj : j ∈ band n) : a j = gamma n f j := by
      rw [← recover n a hj]
      unfold gamma
      congr 1
      exact Finset.sum_congr rfl fun l hl => by rw [ha l (Finset.mem_range.mp hl)]
    refine ⟨he, ?_⟩
    funext x
    exact Finset.sum_congr rfl fun j hj => by rw [he j hj]
  · intro hd
    obtain ⟨d,c,H⟩ := derive (q := id) h (fun _ => le_rfl) hd
    obtain ⟨d',_,H'⟩ := derive (folded n h) (smaller n) hd
    refine ⟨d,c,d', fun x => tailBound n (H x) _ (H' x) hd ?_ ?_⟩
    · intro i hi
      rw [small n i hi]; rfl
    · intro i
      simp only [norm_mul, dwSize, id_eq]
      constructor
      · exact (mul_comm _ _).le
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (smaller n i) (norm_nonneg _)

end
end Arche.Lessons.Astra.AnaGridComputation1.Aliasing
