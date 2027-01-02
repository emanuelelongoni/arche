import Arche.Lessons.Astra.ClaimsOneArgument1.Prefix
import Arche.Lessons.Astra.ClaimsOneArgument1.DigitsProg
import Arche.Lessons.Astra.ClaimsOneArgument1.Threshold

namespace Arche.Lessons.Astra.ClaimsOneArgument1.Decimal
open DigitsProg Threshold

lemma eval_pair (r : Pair) (h : 0 < r.2) (l : List ℕ) :
    0 < (horner r l).2 ∧
    poly l ((r.1:ℝ)/r.2) = ((horner r l).1:ℝ)/(horner r l).2 := by
  induction l with
  | nil => simp [poly,horner]
  | cons a l ih =>
    have t := ih.1
    change 0 < r.2 * (horner r l).2 ∧
      (a:ℝ) + r.1 / (r.2:ℝ) * poly l ((r.1:ℝ)/r.2) =
        ((a * (r.2 * (horner r l).2) + r.1 * (horner r l).1 : ℕ) : ℝ) /
          ((r.2 * (horner r l).2 : ℕ) : ℝ)
    refine ⟨Nat.mul_pos h t,?_⟩
    rw [ih.2]
    push_cast
    field_simp

lemma test (r : Pair) (h : 0 < r.2) (u v : List ℕ) :
    selectDigit r (u,v) =
      if poly u ((r.1:ℝ)/r.2) < poly v ((r.1:ℝ)/r.2) then 1 else 2 := by
  obtain ⟨hu,eu⟩ := eval_pair r h u
  obtain ⟨hv,ev⟩ := eval_pair r h v
  rw [eu,ev]
  simp only [selectDigit,div_lt_div_iff₀ (show (0:ℝ) < (horner r u).2 by positivity) (show (0:ℝ) < (horner r v).2 by positivity), ← Nat.cast_mul, Nat.cast_lt]

/-- Each polynomial comparison is revisited arbitrarily late. A simple root
would eventually be close enough to the decimal cut for the sign to tell
which side it occupies. The next digit puts the constructed number on the other side. -/
theorem certificate : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ Transcendental ℤ x ∧
    Primrec (fun n => (Real.digits x 10 n).val) ∧
    ∀ n, (Real.digits x 10 n).val = 1 ∨ (Real.digits x 10 n).val = 2 := by
  have hd (n : ℕ) : digit n = 1 ∨ digit n = 2 := by
    unfold digit nextDigit selectDigit
    dsimp only
    split <;> simp
  have step (n : ℕ) : pref (n+1) = 10 * pref n + digit n := rfl
  obtain ⟨x,hx,hx',digits,box⟩ := Prefix.decimal pref digit rfl step hd
  refine ⟨x,hx,hx',?_,pd.of_eq (fun n => (digits n).symm),fun n => by rw [digits]; exact hd n⟩
  intro alg
  obtain ⟨u,v,δ,hδ,cmp⟩ := threshold x alg
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/δ) (by norm_num : (1:ℝ) < 10)
  obtain ⟨n,hn,hr⟩ := late (u,v) m
  have big : 1 < δ * (10:ℝ)^n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp (hm.trans_le (pow_le_pow_right₀ (by norm_num) hn))
  let t := (10 * (pref n:ℝ) + 2) / 10^(n+1)
  have near : |t-x| < δ := by
    obtain ⟨l,k⟩ := box n
    unfold t
    rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ (by positivity),
      div_lt_iff₀ (by positivity),pow_succ]
    constructor <;> linarith
  have e : digit n = if t < x then 1 else 2 := by
    unfold digit nextDigit
    rw [hr,test _ (by unfold cut; simp)]
    have et : ((cut n (pref n)).1:ℝ) / (cut n (pref n)).2 = t := by
      simp [cut,t]
    simp only [et,cmp t near]
  obtain ⟨l,k⟩ := box (n+1)
  rw [step] at l k
  push_cast at l k
  split at e
  · rename_i ht
    unfold t at ht
    rw [div_lt_iff₀ (by positivity)] at ht
    rw [e] at k
    norm_num at k
    linarith
  · rename_i ht
    unfold t at ht
    rw [not_lt, le_div_iff₀ (by positivity)] at ht
    rw [e] at l
    norm_num at l
    linarith
end Arche.Lessons.Astra.ClaimsOneArgument1.Decimal
