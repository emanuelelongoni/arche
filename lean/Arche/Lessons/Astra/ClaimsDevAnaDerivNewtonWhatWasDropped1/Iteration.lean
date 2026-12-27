import Arche.Lessons.Astra.ClaimsDevAnaDerivNewtonWhatWasDropped1.Initial
import Arche.Lessons.Astra.ClaimsDevAnaDerivNewtonWhatWasDropped1.Reduced
import Arche.Lessons.Astra.ClaimsDevAnaDerivNewtonWhatWasDropped1.Residue
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaDerivNewtonWhatWasDropped1.Iteration

def x (s : ℕ) : ℕ → ℚ
  | 0 => s
  | k+1 => (x s k + 2 / x s k)/2

def M (s : ℕ) : ℤ := if Even s then ((s:ℤ)^2 - 2)/2 else (s:ℤ)^2 - 2

example : x 4 1 = 9/4 ∧ M 4 = 7 := by norm_num [x, M, Nat.even_iff]

lemma pos (s : ℕ) (hs : 1 ≤ s) (k : ℕ) : 0 < x s k := by
  induction k with
  | zero => rw [x]; positivity
  | succ k ih => rw [x]; positivity

lemma core (s : ℕ) (hs : 1 ≤ s) (k : ℕ) (hk : 1 ≤ k) :
    Odd (x s k).num ∧ (x s k).num^2 - 2*((x s k).den:ℤ)^2 = M s ^ (2^k) := by
  induction k, hk using Nat.le_induction with
  | base => exact Initial.first s hs
  | succ k _ ih =>
    obtain ⟨o,a,b⟩ := Reduced.update _ (pos s hs k) ih.1
    rw [x]
    refine ⟨o, ?_⟩
    rw [a,b,pow_succ 2 k,pow_mul,←ih.2]
    ring

lemma residual (q : ℚ) : (q^2-2).num = q.num^2 - 2*(q.den:ℤ)^2 := by
  have h := Rat.sub_num_den' (q^2) 2
  have hd := q.pos
  apply mul_right_cancel₀ (show (q.den:ℤ)^2 ≠ 0 by positivity)
  simpa using h


lemma divides (s : ℕ) (hs : 1 ≤ s) (k : ℕ) (a : ℤ) (h : a ∣ M s) :
    a^(2^k) ∣ (x s k).num^2 - 2*((x s k).den:ℤ)^2 := by
  by_cases hk : 1 ≤ k
  · rw [(core s hs k hk).2]
    exact pow_dvd_pow_of_dvd h _
  have : k = 0 := by omega
  simp [this,x]
  unfold M at h
  split at h
  · rename_i he
    obtain ⟨t,rfl⟩ := he
    apply h.trans
    use 2
    push_cast
    rw [Int.ediv_mul_cancel]
    use 2*(t:ℤ)^2 - 1
    ring
  · exact h

theorem certificate (s : ℕ) (hs : 1 ≤ s) :
    (∀ k : ℕ, 1 ≤ k → (x s k ^ 2 - 2).num = M s ^ (2^k) ∧
      (x s k ^ 2 - 2).den = (x s k).den^2) ∧
    ∀ p : ℕ, p.Prime →
      ((p:ℤ) ∣ M s → ∀ k : ℕ, ¬ p ∣ (x s k).den ∧
        ∀ e : ℕ, (p:ℤ)^e ∣ M s →
          (∃ r : ℕ, r < p^(e*2^k) ∧ (r:ℤ)*(x s k).den ≡ (x s k).num [ZMOD (p:ℤ)^(e*2^k)]) ∧
          ∀ r : ℤ, r*(x s k).den ≡ (x s k).num [ZMOD (p:ℤ)^(e*2^k)] →
            r^2 ≡ 2 [ZMOD (p:ℤ)^(e*2^k)]) ∧
      (¬ (p:ℤ) ∣ M s → ∀ k : ℕ, 1 ≤ k → ¬ (p:ℤ) ∣ (x s k ^ 2 - 2).num) := by
  constructor
  · intro k hk
    rw [residual, (core s hs k hk).2]
    simp
  intro p hp
  constructor
  · intro h k
    have hd : ¬ p ∣ (x s k).den := by
      intro bad
      have hn : (p:ℤ) ∣ (x s k ^ 2 - 2).num := by
        rw [residual]
        exact (dvd_pow_self _ (by positivity)).trans (divides s hs k _ h)
      have hb : p ∣ (x s k ^ 2 - 2).den := by
        simp only [Rat.sub_ofNat_den, Rat.den_pow]
        exact bad.trans (dvd_pow_self _ (by decide))
      have g := Nat.dvd_gcd (Int.natCast_dvd.mp hn) hb
      have red : ((x s k ^ 2 - 2).num.natAbs).gcd (x s k ^ 2 - 2).den = 1 := (x s k ^ 2 - 2).reduced
      rw [red] at g
      exact hp.not_dvd_one g
    refine ⟨hd, fun e he => Residue.reduce _ _ _ hp ?_ hd⟩
    rw [pow_mul]
    exact divides s hs k _ he
  · intro h k hk
    rw [residual, (core s hs k hk).2]
    exact fun bad => h ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow bad)

end Arche.Lessons.Astra.ClaimsDevAnaDerivNewtonWhatWasDropped1.Iteration
