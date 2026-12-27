import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms2.Jumps
noncomputable section
def flux (u : ℝ) := u^2/2
def traffic (u : ℝ) := u*(1-u)
def balance (f : ℝ → ℝ) (a b c : ℝ) := c * (b-a) = f b - f a

lemma speed {a b c : ℝ} (h : a ≠ b) : balance flux a b c ↔ c = (a+b)/2 := by
  unfold balance flux
  constructor
  · intro e
    apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm h))
    linarith
  · rintro rfl
    ring

theorem steps :
    (∀ c, balance flux 2 1 c ↔ c = 3/2) ∧
    (∀ c, balance flux 1 0 c ↔ c = 1/2) ∧
    (∀ t : ℝ, 1+(1/2)*t - (3/2)*t = 1-t) ∧
    (∀ t : ℝ, (3/2)*t = 1+(1/2)*t ↔ t = 1) ∧
    (∀ c, balance flux 2 0 c ↔ c = 1) := by
  refine ⟨?_,?_,fun _ => by ring,fun _ => by constructor <;> intro <;> linarith,?_⟩
  all_goals intro c; rw [speed (by norm_num)]; norm_num

theorem other :
    traffic (1/4) = 3/16 ∧ traffic 1 = 0 ∧ traffic (3/4) = 3/16 ∧ traffic (1/2) = 1/4 ∧
    (∀ c, balance traffic (1/4) 1 c ↔ c = -1/4) ∧
    (∀ c, balance traffic (1/4) (3/4) c ↔ c = 0) ∧
    (∀ c, balance traffic (1/4) (1/2) c ↔ c = 1/4) := by
  norm_num [traffic,balance]
  constructor <;> intro c <;> constructor <;> intro e <;> linarith

def flow (u : ℝ) := u^3/3
def gain (a b c : ℝ) := c*(flux a - flux b)
def loss (a b c : ℝ) := flow a - flow b - gain a b c

theorem energy :
    (∀ a b c, balance flux a b c → loss a b c = (a-b)^3/12) ∧
    (balance flux 2 0 1 ∧ gain 2 0 1 = 2 ∧ flow 2 = 8/3 ∧ loss 2 0 1 = 2/3) ∧
    (balance flux 1 (-1) 0 ∧ flow 1 = 1/3 ∧ flow (-1) = -1/3 ∧ loss 1 (-1) 0 = 2/3) ∧
    (balance flux 3 2 (5/2) ∧ gain 3 2 (5/2) = 25/4 ∧ flow 3 - flow 2 = 19/3 ∧
      loss 3 2 (5/2) = 1/12) := by
  constructor
  · intro a b c h
    by_cases e : a = b
    · subst a; simp [loss,gain]
    rw [(speed e).mp h]
    unfold loss flow gain flux
    ring
  norm_num [balance,loss,gain,flow,flux]
end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms2.Jumps
