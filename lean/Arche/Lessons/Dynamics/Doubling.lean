import Mathlib
namespace Arche.Lessons.Dynamics.Doubling
open Set Real Function
noncomputable section
abbrev C := AddCircle (1:ℝ)
abbrev Seq2 := ℕ → Fin 2
def D (x : C) := x+x
def S (a : Seq2) : Seq2 := fun i => a (i+1)
def code (a : Seq2) : C := ↑(ofDigits a)
lemma splitDigit (a : Seq2) : 2*ofDigits a = (a 0).val + ofDigits (S a) := by
  have h := ofDigits_eq_sum_add_ofDigits a 1
  norm_num [ofDigitsTerm] at h
  unfold S
  linarith
lemma reps (x : C) : ∃ r ∈ Ico (0:ℝ) 1, (r : C) = x := AddCircle.eq_coe_Ico x
lemma liftD (x : ℝ) (n : ℕ) : D^[n] (x : C) = ↑((2:ℝ)^n*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,D,← AddCircle.coe_add,pow_succ]
    congr 1
    ring

/-- Binary coding. -/
theorem factor : Continuous code ∧ Surjective code ∧ Semiconj code S D := by
  refine ⟨?_,?_,?_⟩
  · exact (AddCircle.continuous_mk' (1:ℝ)).comp continuous_ofDigits
  · intro x
    obtain ⟨r,h,rfl⟩ := reps x
    exact ⟨_,congrArg (fun y : ℝ => (y : C)) (ofDigits_digits (b := 2) (by decide) h)⟩
  · intro a
    unfold code D
    rw [← AddCircle.coe_add, ← two_mul,splitDigit,AddCircle.coe_add]
    have h : (↑((a 0).val : ℝ) : C) = 0 := (AddCircle.coe_eq_zero_iff _).mpr
      ⟨(a 0).val,by simp⟩
    rw [h,zero_add]


def grid (N k : ℕ) : C := ↑((k:ℝ)/N)
def fixed (n : ℕ) := {x | D^[n] x = x}
lemma gridIco {N k : ℕ} (h : k < N) : (k:ℝ)/N ∈ Ico (0:ℝ) (0+1) := by
  have P : 0 < N := by omega
  rw [zero_add]
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast h)⟩
lemma criterion (n : ℕ) (r : ℝ) :
    (r:C) ∈ fixed n ↔ ∃ k : ℤ, (k:ℝ) = ((2:ℝ)^n-1)*r := by
  change D^[n] (r:C) = (r:C) ↔ _
  rw [liftD,← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff,sub_mul,one_mul]
  simp
lemma scale {n : ℕ} (hn : 0 < n) :
    0 < 2^n-1 ∧ (((2^n-1:ℕ):ℝ)) = 2^n-1 := by
  have h : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) hn.ne'
  exact ⟨Nat.sub_pos_of_lt h,by rw [Nat.cast_sub h.le]; norm_num⟩
lemma hit {n : ℕ} (hn : 0 < n) (k : ℕ) : grid (2^n-1) k ∈ fixed n := by
  rw [grid,criterion,← (scale hn).2]
  have := (scale hn).1
  refine ⟨k,?_⟩
  rw [Int.cast_natCast]
  field_simp

/-- top.dynamics.doubling.proof, grid count. -/
theorem count (n : ℕ) (hn : 0 < n) : (fixed n).ncard = 2^n-1 := by
  let N := 2^n-1
  have P : 0 < N := (scale hn).1
  suffices (Iio N).ncard = (fixed n).ncard by simpa [N] using this.symm
  apply ncard_congr (fun k _ => grid N k) (fun k _ => hit hn k)
  · intro i j hi hj e
    have := AddCircle.injOn_coe_Ico (1:ℝ) 0 (gridIco hi) (gridIco hj) e
    exact_mod_cast (div_left_inj₀ (by positivity : (N:ℝ) ≠ 0)).mp this
  intro x hx
  obtain ⟨r,⟨a,b⟩,rfl⟩ := reps x
  rw [criterion,← (scale hn).2] at hx
  obtain ⟨k,hk⟩ := hx
  change (k:ℝ) = N*r at hk
  have p : 0 < (N:ℝ) := by positivity
  have z : 0 ≤ k := by exact_mod_cast (show 0 ≤ (k:ℝ) by rw [hk]; positivity)
  have l : k < N := by exact_mod_cast (show (k:ℝ) < N by rw [hk]; nlinarith)
  refine ⟨k.toNat,show k.toNat < N by omega,?_⟩
  unfold grid
  congr 1
  rw [← Int.cast_natCast,Int.toNat_of_nonneg z]
  field_simp
  linarith

lemma large (x : ℝ) : ∃ n : ℕ, 0 < n ∧ x < (2:ℝ)^n :=
  ((Filter.eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (Filter.eventually_gt_atTop x))).exists

/-- top.dynamics.doubling.proof, density by rounding down to the grid. -/
theorem periodic : Dense {x | ∃ n : ℕ, 0 < n ∧ D^[n] x = x} := by
  rw [Metric.dense_iff]
  intro x ε he
  obtain ⟨r,⟨a,_⟩,rfl⟩ := reps x
  obtain ⟨δ,p,h⟩ := Metric.continuousAt_iff.mp
    ((AddCircle.continuous_mk' (1:ℝ)).continuousAt (x := r)) ε he
  obtain ⟨n,hn,b⟩ := large (1/δ+1)
  let N := 2^n-1
  have P : 0 < N := (scale hn).1
  have l : 1/δ < (N:ℝ) := by unfold N; rw [(scale hn).2]; linarith
  have t := (div_lt_iff₀ p).mp l
  let k := ⌊N*r⌋₊
  refine ⟨grid N k,h ?_,n,hn,hit hn k⟩
  rw [Real.dist_eq, abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
    lt_div_iff₀ (by positivity : 0 < (N:ℝ)),div_lt_iff₀ (by positivity : 0 < (N:ℝ))]
  have m : (k:ℝ) ≤ N*r := Nat.floor_le (by positivity)
  have g : (N:ℝ)*r < k+1 := Nat.lt_floor_add_one _
  constructor <;> linarith

/-- top.dynamics.doubling.proof, any arc containing an open subarc. -/
theorem covers (I : Set C) (a b : ℝ) (ab : a < b)
    (sub : ∀ t ∈ Ioo a b, (t:C) ∈ I) : ∃ n : ℕ, D^[n] '' I = univ := by
  obtain ⟨n,_,h⟩ := large (1/(b-a))
  have w := (div_lt_iff₀ (sub_pos.mpr ab)).mp h
  refine ⟨n,eq_univ_of_forall fun x => ?_⟩
  obtain ⟨r,_,rfl⟩ := reps x
  let k := ⌊2^n*a-r⌋+1
  have bound : 2^n*a-r < (k:ℝ) ∧ (k:ℝ) ≤ 2^n*a-r+1 := by
    unfold k
    push_cast
    exact ⟨Int.lt_floor_add_one _,add_le_add_left (Int.floor_le _) _⟩
  refine ⟨(↑((r+k)/2^n):C),sub _ ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith [bound.1]),
    (div_lt_iff₀ (by positivity)).mpr (by linarith [bound.2])⟩,?_⟩
  rw [liftD,mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0),AddCircle.coe_add,
    (AddCircle.coe_eq_zero_iff (1:ℝ) (x := (k:ℝ))).mpr ⟨k,by simp⟩,add_zero]

abbrev Word := Σ n : ℕ, Fin n → Fin 2
def start (w : ℕ → Word) : ℕ → ℕ
  | 0 => 0
  | n+1 => start w n + (w n).1

lemma universal : ∃ a : Seq2, ∀ b : Seq2, ∀ n : ℕ, ∃ m : ℕ, ∀ i < n, S^[m] a i = b i := by
  classical
  have : Nonempty Word := ⟨⟨0,fun _ => 0⟩⟩
  obtain ⟨w,hw⟩ := exists_surjective_nat Word
  have mono : Monotone (start w) := monotone_nat_of_le_succ (by intro i; rw [start]; omega)
  let idx : (Σ j : ℕ, Fin (w j).1) → ℕ := fun p => start w p.1 + p.2.val
  have inj : Injective idx := by
    rintro ⟨j,i⟩ ⟨l,k⟩ e
    change start w j + i.val = start w l + k.val at e
    rcases lt_trichotomy j l with h|rfl|h
    · have := mono (show j+1 ≤ l from h)
      rw [start] at this
      omega
    · have : i = k := Fin.ext (by omega)
      rw [this]
    · have := mono (show l+1 ≤ j from h)
      rw [start] at this
      omega
  let a := extend idx (fun p => (w p.1).2 p.2) (fun _ => (0:Fin 2))
  refine ⟨a,fun b n => ?_⟩
  obtain ⟨j,hj⟩ := hw ⟨n,fun i => b i.val⟩
  refine ⟨start w j,fun i hi => ?_⟩
  have it (m i : ℕ) : S^[m] a i = a (m+i) := by
    induction m generalizing i with
    | zero => simp
    | succ m ih => rw [iterate_succ_apply',S,ih]; congr 1; omega
  rw [it]
  have lt : i < (w j).1 := by rwa [hj]
  change a (idx ⟨j,⟨i,lt⟩⟩) = _
  unfold a
  rw [inj.extend_apply]
  change (w j).2 ⟨i,lt⟩ = b i
  generalize w j = y at *
  subst y
  rfl

/-- top.dynamics.doubling.proof, dense orbit from concatenated words. -/
theorem orbit : ∃ x : C, Dense (range fun m : ℕ => D^[m] x) := by
  obtain ⟨a,ha⟩ := universal
  refine ⟨code a,Metric.dense_iff.mpr fun x ε he => ?_⟩
  obtain ⟨b,rfl⟩ := factor.2.1 x
  obtain ⟨δ,p,h⟩ := Metric.continuousAt_iff.mp
    ((AddCircle.continuous_mk' (1:ℝ)).continuousAt (x := ofDigits b)) ε he
  obtain ⟨n,_,hn⟩ := large (1/δ)
  obtain ⟨m,hm⟩ := ha b n
  refine ⟨code (S^[m] a),h ?_,m,(factor.2.2.iterate_right m a).symm⟩
  rw [Real.dist_eq]
  have e := abs_ofDigits_sub_ofDigits_le hm
  norm_num at e
  exact e.trans_lt ((inv_lt_comm₀ (by positivity) p).mpr (by simpa [one_div] using hn))

/-- top.dynamics.doubling.proof, all three assertions. -/
theorem doubling :
    (∀ n : ℕ, 0 < n → (fixed n).ncard = 2^n-1) ∧
    Dense {x | ∃ n : ℕ, 0 < n ∧ D^[n] x = x} ∧
    (∀ I : Set C, ∀ a b : ℝ, a < b → (∀ t ∈ Ioo a b, (t:C) ∈ I) →
      ∃ n : ℕ, D^[n] '' I = univ) ∧
    ∃ x : C, Dense (range fun m : ℕ => D^[m] x) :=
  ⟨count,periodic,covers,orbit⟩
