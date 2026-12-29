import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Cos

open Real

/-- Integer approximations at scale 10^50, checked below by doubling the angle. -/
def entry : ℕ → ℤ
  | 0 => 100000000000000000000000000000000000000000000000000
  | 1 => 99879545620517239271477160475910069444320361470461
  | 2 => 99518472667219688624483695310947992157547486872986
  | 3 => 98917650996478097345167373801624306398368953333691
  | 4 => 98078528040323044912618223613423903697393373089334
  | 5 => 97003125319454399260398420728610025145686596224807
  | 6 => 95694033573220886493579788698026996948284920563004
  | 7 => 94154406518302077841250940259950235718558979582518
  | 8 => 92387953251128675612818318939678828682241662586364
  | 9 => 90398929312344333158620029723053704871013202505061
  | 10 => 88192126434835502971275686366038834950844262067473
  | 11 => 85772861000027206990226998428477013704249079943373
  | 12 => 83146961230254523707878837761790575673856081198725
  | 13 => 80320753148064490980667651296314192387956942717046
  | 14 => 77301045336273696081090660975846980097104129290081
  | 15 => 74095112535495909117561689749516272972895530930909
  | 16 => 70710678118654752440084436210484903928483593768847
  | 17 => 67155895484701840062537685042742180322875063219979
  | 18 => 63439328416364549821517161322549337067568709484172
  | 19 => 59569930449243334346703652882996988951192633843750
  | 20 => 55557023301960222474283081394853287437493719075480
  | 21 => 51410274419322172659369383896881577260804912041622
  | 22 => 47139673682599764855638762590525437765746031893248
  | 23 => 42755509343028209432096685688879853430457862934246
  | 24 => 38268343236508977172845998403039886676134456248563
  | 25 => 33688985339222005068925321261914757047776677967122
  | 26 => 29028467725446236763619237581739527469147627832415
  | 27 => 24298017990326388994827416207747111832099078328383
  | 28 => 19509032201612826784828486847702224092769161775195
  | 29 => 14673047445536175165885012964671781970621531652939
  | 30 => 9801714032956060199419556388864184586113667316750
  | 31 => 4906767432741801425495497694268265831474536302575
  | 32 => 0
  | _ => 0

def g (i : ℕ) : ℤ := if i ≤ 32 then entry i else -entry (64-i)

def err (i : ℕ) : ℤ := if 32 ∣ i then 0 else if 16 ∣ i then 10 else
  if 8 ∣ i then 100 else if 4 ∣ i then 1000 else if 2 ∣ i then 10000 else 100000

def c (i : ℕ) : ℤ := (g i + 5000000000) / 10000000000

set_option maxHeartbeats 1000000 in
lemma check : ∀ i : Fin 32,
    0 ≤ g i - err i ∧ 0 ≤ g i + err i ∧
    2 * (g i - err i)^2 ≤ 10^50 * (10^50 + (g (2*i.val) - err (2*i.val))) ∧
    10^50 * (10^50 + (g (2*i.val) + err (2*i.val))) ≤ 2 * (g i + err i)^2 := by
  decide +kernel

lemma rounding : ∀ i : Fin 65,
    (c i - 1) * 10^10 ≤ g i - err i ∧ g i + err i ≤ (c i + 1) * 10^10 := by
  decide +kernel

def Good (i : ℕ) : Prop :=
  (g i : ℝ) - err i ≤ 10^50 * cos (π * i / 64) ∧
  10^50 * cos (π * i / 64) ≤ (g i : ℝ) + err i

lemma advance (i : ℕ) (hi : i < 32) (prev : Good (2*i)) : Good i := by
  obtain ⟨_, hp, hl, hu⟩ := check ⟨i,hi⟩
  have hp' : (0 : ℝ) ≤ g i + err i := by exact_mod_cast hp
  have hl' : 2 * ((g i : ℝ) - err i)^2 ≤ 10^50 * (10^50 + ((g (2*i) : ℝ) - err (2*i))) := by
    exact_mod_cast hl
  have hu' : 10^50 * (10^50 + ((g (2*i) : ℝ) + err (2*i))) ≤ 2 * ((g i : ℝ) + err i)^2 := by
    exact_mod_cast hu
  have pos : 0 ≤ 10^50 * cos (π * i / 64) := by
    apply mul_nonneg (by norm_num)
    apply cos_nonneg_of_mem_Icc
    have h : (i : ℝ) < 32 := by exact_mod_cast hi
    constructor
    · exact le_trans (by linarith [pi_pos]) (show 0 ≤ π * i / 64 by positivity)
    · nlinarith [pi_pos]
  unfold Good at prev ⊢
  rw [show π * ((2*i : ℕ) : ℝ) / 64 = 2 * (π * i / 64) by push_cast; ring, cos_two_mul] at prev
  constructor
  · apply le_of_sq_le_sq _ pos
    linarith [prev.1]
  · apply le_of_sq_le_sq _ hp'
    linarith [prev.2]

lemma reflect (i : ℕ) (hl : 32 < i) (hu : i ≤ 64) (h : Good (64-i)) : Good i := by
  have he : err (64-i) = err i := by
    unfold err
    simp only [show 32 ∣ 64-i ↔ 32 ∣ i by omega, show 16 ∣ 64-i ↔ 16 ∣ i by omega,
      show 8 ∣ 64-i ↔ 8 ∣ i by omega, show 4 ∣ 64-i ↔ 4 ∣ i by omega,
      show 2 ∣ 64-i ↔ 2 ∣ i by omega]
  have hg : g (64-i) = -g i := by simp [g, not_le.mpr hl, show 64-i ≤ 32 by omega]
  unfold Good at h ⊢
  rw [hg, Int.cast_neg, he, Nat.cast_sub hu,
    show π * ((64 : ℕ) - (i : ℝ)) / 64 = π - π * i / 64 by push_cast; ring, cos_pi_sub] at h
  constructor <;> linarith [h.1, h.2]

lemma base : Good 32 := by
  have hg : g 32 = 0 := by decide +kernel
  have he : err 32 = 0 := by decide +kernel
  unfold Good
  rw [hg, he, show π * (32 : ℕ) / 64 = π / 2 by push_cast; ring, cos_pi_div_two]
  norm_num

lemma grid (n i : ℕ) (hu : i ≤ 64) (hd : 64 ∣ i * 2^n) : Good i := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero, mul_one] at hd
    have h : Good 0 := by
      have hg : g 0 = 10^50 := by decide +kernel
      have he : err 0 = 0 := by decide +kernel
      norm_num [Good, hg, he]
    rcases (show i = 0 ∨ i = 64 by omega) with rfl | rfl
    · exact h
    · exact reflect 64 (by decide) le_rfl h
  | succ n ih =>
    have small (j : ℕ) (hj : j < 32) (hdj : 64 ∣ j * 2^(n+1)) : Good j := by
      apply advance j hj
      apply ih _ (by omega)
      rwa [show 2*j*2^n = j*2^(n+1) by ring]
    rcases lt_trichotomy i 32 with lt | eq | gt
    · exact small i lt hd
    · exact eq.symm ▸ base
    · apply reflect i gt hu
      apply small _ (by omega)
      rw [Nat.sub_mul]
      exact Nat.dvd_sub (dvd_mul_right _ _) hd

theorem bound (i : ℕ) (hi : i ≤ 64) :
    |(c i : ℝ) - 10^40 * Real.cos (Real.pi * i / 64)| ≤ 1 := by
  have h := grid 6 i hi (by exact dvd_mul_left _ _)
  obtain ⟨hl,hu⟩ := rounding ⟨i,by omega⟩
  have hl' : ((c i : ℝ) - 1) * 10^10 ≤ (g i : ℝ) - err i := by exact_mod_cast hl
  have hu' : (g i : ℝ) + err i ≤ ((c i : ℝ) + 1) * 10^10 := by exact_mod_cast hu
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

end Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Cos
