import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable2.Dials

noncomputable section

abbrev Note := Fin 3 → Fin 10
abbrev Hands := Fin 3 → ℝ

/-- Angles and speeds are measured in turns and turns per time unit. -/
def arc (x : ℝ) : Fin 10 := ⟨⌊10 * Int.fract x⌋₊, by
  rw [Nat.floor_lt (by positivity)]
  push_cast
  linarith [Int.fract_lt_one x]⟩

lemma bounds (x : ℝ) :
    (arc x).val / (10:ℝ) ≤ Int.fract x ∧ Int.fract x < ((arc x).val + 1 : ℝ)/10 := by
  simp only [arc]
  constructor
  · rw [div_le_iff₀ (by norm_num),mul_comm]
    exact Nat.floor_le (by positivity)
  · rw [lt_div_iff₀ (by norm_num),mul_comm]
    exact Nat.lt_floor_add_one _

def note (start speed : Hands) (t : ℕ) : Note :=
  fun i => arc (start i + t * speed i)

def Near (speed : Hands) (d : ℕ) : Prop :=
  ∀ i, ∃ z : ℤ, |(d:ℝ) * speed i - z| < 1/10

lemma close {start speed : Hands} {j k : ℕ} (jk : j ≤ k)
    (e : note start speed j = note start speed k) : Near speed (k-j) := by
  intro i
  let x := start i + j * speed i
  let y := start i + k * speed i
  have eq : arc x = arc y := congrFun e i
  have hx := bounds x
  rw [eq] at hx
  have hy := bounds y
  refine ⟨⌊y⌋ - ⌊x⌋,?_⟩
  have diff : ((k-j:ℕ):ℝ)*speed i - ↑(⌊y⌋ - ⌊x⌋) = Int.fract y - Int.fract x := by
    rw [Nat.cast_sub jk,Int.cast_sub,Int.fract,Int.fract]
    unfold x y
    ring
  rw [diff,abs_lt]
  constructor <;> linarith

lemma repeat_note (start speed : Hands) :
    ∃ j k : ℕ, 1 ≤ j ∧ j < k ∧ k ≤ 1001 ∧ note start speed j = note start speed k := by
  obtain ⟨u,v,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin 1001 => note start speed (t.val+1)) (by simp [Note])
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨u.val+1,v.val+1,by omega,by omega,by omega,e⟩
  · exact ⟨v.val+1,u.val+1,by omega,by omega,by omega,e.symm⟩

def decimal : Hands := ![1/10,1/100,1/1000]

/-- At these speeds even a simultaneous approximate return forces the
elapsed time to be divisible by 1000, one decimal digit at a time. -/
lemma sharp (d : ℕ) (h : Near decimal d) : (1000:ℤ) ∣ d := by
  have digit (x y : ℤ) (e : |(x:ℝ)/10 - y| < 1/10) : x = 10*y := by
    rw [abs_lt] at e
    have low : 10*y-1 < x := by exact_mod_cast (show 10*(y:ℝ)-1 < x by linarith)
    have high : x < 10*y+1 := by exact_mod_cast (show (x:ℝ) < 10*y+1 by linarith)
    omega
  obtain ⟨a,ha⟩ := h 0
  obtain ⟨b,hb⟩ := h 1
  obtain ⟨c,hc⟩ := h 2
  change |(d:ℝ) * (1/10) - a| < 1/10 at ha
  change |(d:ℝ) * (1/100) - b| < 1/10 at hb
  change |(d:ℝ) * (1/1000) - c| < 1/10 at hc
  have e := digit d a (by push_cast; rwa [mul_one_div] at ha)
  have f : a = 10*b := by
    apply digit
    rw [abs_lt] at hb ⊢
    have : (d:ℝ) = 10*a := by exact_mod_cast e
    constructor <;> linarith
  have g : b = 10*c := by
    apply digit
    rw [abs_lt] at hc ⊢
    have : (d:ℝ) = 100*b := by exact_mod_cast (show (d:ℤ) = 100*b by omega)
    constructor <;> linarith
  exact ⟨c,by omega⟩

theorem certificate :
    Fintype.card Note = 1000 ∧
    (∀ start speed : Hands, ∃ j k : ℕ, 1 ≤ j ∧ j < k ∧ k ≤ 1001 ∧
      note start speed j = note start speed k) ∧
    (∀ (start speed : Hands) (j k : ℕ), j ≤ k →
      note start speed j = note start speed k → Near speed (k-j)) ∧
    (∀ start : Hands, Function.Bijective (fun t : Fin 1000 => note start decimal (t.val+1))) := by
  refine ⟨by simp [Note],repeat_note,fun _ _ _ _ => close,?_⟩
  intro start
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [Note]⟩
  intro s t e
  apply Fin.ext
  rcases le_total s.val t.val with st|ts
  · have := sharp _ (close (by omega : s.val+1 ≤ t.val+1) e)
    omega
  · have := sharp _ (close (by omega : t.val+1 ≤ s.val+1) e.symm)
    omega

end
end Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable2.Dials
