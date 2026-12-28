import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared

/-! Pairing successive roofs gives a flat central half. Every point
of maximum height has a new such point after one digit is stripped. -/
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Highest
noncomputable section
open Finset Filter Topology
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared

open Arche.Lessons.Derivatives.Nowhere (s T)
open Set (Icc)

def g (x : ℝ) := s x + s (2*x)/2
def peaks := {x : ℝ | x ∈ Icc (0:ℝ) 1 ∧ T x = 2/3}

lemma flat {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    g x ≤ 1/2 ∧ (g x = 1/2 ↔ x ∈ Icc (1/4:ℝ) (3/4)) := by
  obtain ⟨l,u⟩ := h
  unfold g
  simp only [Set.mem_Icc]
  rcases le_total x (1/2) with a|a
  · rw [up l a]
    rcases le_total x (1/4) with b|b
    · rw [up (by linarith) (by linarith)]
      constructor
      · linarith
      constructor
      · intro e; constructor <;> linarith
      · intro e; linarith [e.1]
    · rw [down (by linarith) (by linarith)]
      exact ⟨by linarith,iff_of_true (by linarith) ⟨b,by linarith⟩⟩
  · rw [down a u, show 2*x = (2*x-1) + (↑(1:ℤ):ℝ) by simp, s_add]
    rcases le_total x (3/4) with b|b
    · rw [up (by linarith) (by linarith)]
      exact ⟨by linarith,iff_of_true (by linarith) ⟨by linarith,b⟩⟩
    · rw [down (by linarith) (by linarith)]
      constructor
      · linarith
      constructor
      · intro e; constructor <;> linarith
      · intro e; linarith [e.2]

lemma small (x : ℝ) : g x ≤ 1/2 := by
  have p := (flat (x := Int.fract x) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).1
  have eq (z : ℝ) (i : ℤ) : g (z+i) = g z := by
    unfold g
    rw [s_add,mul_add,show 2*(i:ℝ) = ((2*i:ℤ):ℝ) by push_cast; rfl, s_add]
  rwa [← Int.fract_add_floor x, eq]

lemma quarter (x : ℝ) : T x = g x + T (4*x)/4 := by
  have h := twice (r := 1/2) (by norm_num) (by norm_num)
  rw [← ridge, h x, h (2*x), show (2:ℝ)*(2*x) = 4*x by ring, ridge,g]
  ring

lemma crude (x : ℝ) : T x ∈ Icc (0:ℝ) 1 := by
  rw [← ridge]
  convert ht (r := 1/2) (by norm_num) (by norm_num) x using 2
  norm_num

lemma upper (x : ℝ) : T x ≤ 2/3 := by
  have bound (n : ℕ) (y : ℝ) : T y ≤ 2/3+(1/4:ℝ)^n := by
    induction n generalizing y with
    | zero => linarith [(crude y).2]
    | succ n ih =>
      rw [quarter,pow_succ]
      linarith [small y,ih (4*y)]
  by_contra! h
  obtain ⟨n,k⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h) (by norm_num : (1/4:ℝ) < 1)
  linarith [bound n x]

def digit (b : Bool) : ℝ := if b then 2 else 1

lemma digit_range (b : Bool) : 1 ≤ digit b ∧ digit b ≤ 2 := by
  cases b <;> norm_num [digit]

lemma period (y : ℝ) (b : Bool) : T (digit b+y) = T y := by
  have e (i : ℤ) : T ((i:ℝ)+y) = T y := by
    rw [add_comm,← ridge,← ridge, periodic]
  cases b
  · simpa [digit] using e 1
  · simpa [digit] using e 2

lemma strip_digit (x : peaks) :
    ∃ b : Bool, ∃ y : peaks, x.val = (digit b+y.val)/4 := by
  have eq := quarter x
  have a := (flat x.property.1).1
  have u := upper (4*x)
  have f := x.property.2
  have mid : g x = 1/2 := by linarith
  have tail : T (4*x) = 2/3 := by linarith
  obtain ⟨l,r⟩ := (flat x.property.1).2.mp mid
  let b := decide (1 < 2*x.val)
  let y := 4*x.val - digit b
  have hy : y ∈ Icc (0:ℝ) 1 := by
    by_cases h : 1 < 2*x.val
    · simp [y,b,digit,h]; constructor <;> linarith
    · simp [y,b,digit,h]; constructor <;> linarith
  have he : T y = 2/3 := by
    rw [← period y b, show digit b+y = 4*x.val by unfold y; ring,tail]
  refine ⟨b,⟨y,hy,he⟩,?_⟩
  change x.val = (digit b+y)/4
  unfold y
  ring

abbrev Digits := ℕ → Bool
def value (d : Digits) := ∑' n : ℕ, digit (d n) / 4^(n+1)
def shift (d : Digits) (n : ℕ) := d (n+1)

lemma geom (b : ℝ) : HasSum (fun n : ℕ => b/4^(n+1)) (b/3) := by
  convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left
    (b/4) using 1
  · funext n
    rw [pow_succ, one_div, inv_pow]
    ring
  · ring

lemma series (d : Digits) : Summable (fun n => digit (d n)/4^(n+1)) :=
  Summable.of_nonneg_of_le (fun n => div_nonneg
    (zero_le_one.trans (digit_range (d n)).1) (by positivity))
    (fun n => div_le_div_of_nonneg_right (digit_range (d n)).2 (by positivity))
    (geom 2).summable

lemma limits (d : Digits) : value d ∈ Icc (1/3:ℝ) (2/3) := by
  constructor
  · rw [← (geom 1).tsum_eq]
    exact (geom 1).summable.tsum_le_tsum (fun n =>
      div_le_div_of_nonneg_right (digit_range (d n)).1 (by positivity)) (series d)
  · rw [← (geom 2).tsum_eq]
    exact (series d).tsum_le_tsum (fun n =>
      div_le_div_of_nonneg_right (digit_range (d n)).2 (by positivity)) (geom 2).summable

lemma radix (d : Digits) : value d = (digit (d 0)+value (shift d))/4 := by
  rw [value,(series d).tsum_eq_zero_add,add_div,value,← tsum_div_const]
  congr 1
  · norm_num
  apply tsum_congr
  intro n
  rw [shift,pow_succ _ (n+1)]
  ring

lemma inside (d : Digits) : value d ∈ Icc (1/4:ℝ) (3/4) := by
  obtain ⟨l,u⟩ := limits d
  constructor <;> linarith

lemma closed_digit (d : Digits) : T (value d) = 1/2+T (value (shift d))/4 := by
  obtain ⟨l,u⟩ := limits d
  have t := (flat (x := value d) ⟨by linarith, by linarith⟩).2.mpr (inside d)
  have he : 4*value d = digit (d 0)+value (shift d) := by linarith [radix d]
  rw [quarter,t,he,period]

lemma unique {X : Type*} (F : X → ℝ) (next : X → X)
    (b : ∀ x, |F x| ≤ 1) (eq : ∀ x, F x = F (next x)/4) (x : X) : F x = 0 := by
  have h (n : ℕ) (y : X) : |F y| ≤ (1/4:ℝ)^n := by
    induction n generalizing y with
    | zero => simpa using b y
    | succ n ih =>
      rw [eq y,abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4),pow_succ]
      linarith [ih (next y)]
  by_contra hn
  obtain ⟨n,k⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr hn) (by norm_num : (1/4:ℝ) < 1)
  exact k.not_ge (h n x)

lemma attains (d : Digits) : value d ∈ peaks := by
  obtain ⟨l,u⟩ := limits d
  refine ⟨⟨by linarith, by linarith⟩,sub_eq_zero.mp ?_⟩
  apply unique (fun e => T (value e)-2/3) shift _ _ d
  · intro e
    obtain ⟨a,b⟩ := crude (value e)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro e
    linarith [closed_digit e]

lemma expand (x : peaks) : ∃ d : Digits, value d = x.val := by
  choose b next h using strip_digit
  let code : peaks → Digits := fun z n => b (next^[n] z)
  have step (z : peaks) : shift (code z) = code (next z) :=
    funext fun n => congrArg b (Function.iterate_succ_apply next n z)
  refine ⟨code x,sub_eq_zero.mp ?_⟩
  apply unique (fun z : peaks => value (code z)-z.val) next _ _ x
  · intro z
    obtain ⟨l,u⟩ := limits (code z)
    obtain ⟨a,c⟩ := z.property.1
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro z
    have e := radix (code z)
    rw [step,show code z 0 = b z from rfl] at e
    linarith [h z]

lemma separate {d e : Digits} (h : value d = value e) :
    d 0 = e 0 ∧ value (shift d) = value (shift e) := by
  have t := (radix d).symm.trans (h.trans (radix e))
  obtain ⟨l,u⟩ := limits (shift d)
  obtain ⟨a,b⟩ := limits (shift e)
  have f : d 0 = e 0 := by
    cases i : d 0 <;> cases j : e 0 <;> first | rfl | (simp [digit,i,j] at t; linarith)
  rw [f] at t
  exact ⟨f,by linarith⟩

lemma injective : Function.Injective value := by
  intro d e h
  funext n
  induction n generalizing d e with
  | zero => exact (separate h).1
  | succ n ih => exact ih (separate h).2

lemma many : ¬peaks.Countable := by
  intro h
  have k := h.preimage injective
  have e : value ⁻¹' peaks = Set.univ := Set.eq_univ_of_forall attains
  rw [e,Set.countable_univ_iff] at k
  obtain ⟨e,he⟩ := exists_surjective_nat Digits
  obtain ⟨i,hi⟩ := he (fun n => !(e n n))
  exact (Bool.not_eq_self _).mp (congrFun hi i).symm

lemma description (x : ℝ) :
    x ∈ peaks ↔ ∃ d : ℕ → ℝ, (∀ n, d n = 1 ∨ d n = 2) ∧
      x = ∑' n : ℕ, d n / 4^(n+1) := by
  constructor
  · intro h
    obtain ⟨e,k⟩ := expand ⟨x,h⟩
    refine ⟨digit ∘ e,fun n => ?_,k.symm⟩
    cases j : e n <;> simp [j,digit]
  · rintro ⟨d,h,rfl⟩
    let e := fun n => decide (d n = 2)
    have k : d = digit ∘ e := by
      funext n
      rcases h n with a|a <;> norm_num [e,digit,a]
    rw [k]
    exact attains e

/-- Here d 0 is the first digit after the point, of weight 1/4. -/
theorem highest :
    (∀ x : ℝ, T x ≤ 2/3) ∧
    (∀ x : ℝ, x ∈ Icc (0:ℝ) 1 → (T x = 2/3 ↔
      ∃ d : ℕ → ℝ, (∀ n, d n = 1 ∨ d n = 2) ∧ x = ∑' n : ℕ, d n / 4^(n+1))) ∧
    ¬peaks.Countable ∧ IsLeast peaks (1/3) ∧ IsGreatest peaks (2/3) := by
  have h (x) (hx : x ∈ peaks) : x ∈ Icc (1/3:ℝ) (2/3) := by
    obtain ⟨d,e⟩ := expand ⟨x,hx⟩
    change value d = x at e
    exact e ▸ limits d
  refine ⟨upper,fun x hx => ?_,many,⟨?_,fun _ k => (h _ k).1⟩,⟨?_,fun _ k => (h _ k).2⟩⟩
  · rw [← description]
    exact (and_iff_right hx).symm
  · exact (description _).mpr ⟨fun _ => 1,fun _ => .inl rfl,(geom 1).tsum_eq.symm⟩
  · exact (description _).mpr ⟨fun _ => 2,fun _ => .inr rfl,(geom 2).tsum_eq.symm⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Highest



