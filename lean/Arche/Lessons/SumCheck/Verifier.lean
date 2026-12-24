import Arche.Lessons.SumCheck.Clauses
import Arche.Lessons.SumCheck.IP

/-!
# The verifier for a system of clauses without solutions

The verifier gets a number `p` from the prover, chooses two numbers for the Miller-Rabin test, and
carries out the protocol for the number of solutions with the claim that it is 0. The prover sends
each coefficient in a message of its own. All tests of the rounds and the two Miller-Rabin tests are
done at the end of the conversation; this does not change whether the verifier accepts. Here
the verifier is defined, and it is proved that a machine computes his actions in polynomial time and
that every conversation is polynomially short.
-/

namespace Arche.Lessons.SumCheck.Verifier

open Arche.Lessons.Complexity Modular Clauses
open IP hiding Word
open Computability (encodeNat)

variable {α : Type} [Coded α]

/-! ### What the verifier computes -/

/-- The answer number `j`, read as a number. The answer number 0 is `p`. -/
def ans (ms : List Word) (j : ℕ) : ℕ := num (ms[2 * j + 1]?.getD [])

/-- The coefficient number `k` that was sent in round `i`. Rounds are counted from 0. -/
def co (F : Formula) (ms : List Word) (i k : ℕ) : ℕ := ans ms (1 + i * (F.length + 1) + k)

/-- The value of the polynomial of round `i` at `t` modulo `p`. -/
def ev (F : Formula) (ms : List Word) (i t : ℕ) : ℕ :=
  ((List.range (F.length + 1)).map fun k =>
    mulm (ans ms 0) (co F ms i k) (powm (ans ms 0) t k)).sum

/-- The claim before round `i`: 0 at the beginning, and then the value at the random number. The
random number of round `i` is the entry `i + 2` of the list `cs`. -/
def cl (F : Formula) (cs : List ℕ) (ms : List Word) (i : ℕ) : ℕ :=
  if decide (i = 0) then 0 else ev F ms (i - 1) (cs[i + 1]?.getD 0)

/-- Two numbers are equal modulo `p`. -/
def same (p x y : ℕ) : Bool := decide (mulm p 1 x = mulm p 1 y)

/-- The tests of all rounds and the last test. -/
def rounds (F : Formula) (cs : List ℕ) (ms : List Word) : Bool :=
  (List.range (vars F).length).all (fun i =>
    same (ans ms 0) (ev F ms i 0 + ev F ms i 1) (cl F cs ms i)) &&
  same (ans ms 0) (value (ans ms 0) (vars F) cs F) (cl F cs ms (vars F).length)

/-- All tests at the end, with the Miller-Rabin test for the first two random numbers. -/
def final (F : Formula) (cs : List ℕ) (ms : List Word) : Bool :=
  (passB (ans ms 0) (cs[0]?.getD 0) && passB (ans ms 0) (cs[1]?.getD 0)) && rounds F cs ms

/-- `K = n + m + 3`. -/
def size (F : Formula) : ℕ := (vars F).length + F.length + 3

/-- `p` is odd and `2^K < p < 2^(K+1)`. -/
def good (F : Formula) (p : ℕ) : Bool :=
  (decide (p % 2 = 1) && decide (2 ^ size F < p)) && decide (p < 2 ^ (size F + 1))

/-- The verifier tells the random number of the last round; before the first round he sends the
empty word. -/
def tell (cs : List ℕ) : Word :=
  if decide (cs.length ≤ 2) then [] else encodeNat (cs[cs.length - 1]?.getD 0)

/-- What the verifier does for the clauses `F`. -/
def step (F : Formula) (cs : List ℕ) (ms : List Word) : Action :=
  if decide (F = []) then .stop false else
  if decide ([] ∈ F) then .stop true else
  if decide (ms = []) then .send [] else
  if !good F (ans ms 0) then .stop false else
  if decide (cs.length < 2) then .choose (ans ms 0 - 1) else
  if decide (cs.length < 2 + (vars F).length) then
    if decide (ms.length < 2 * (1 + (cs.length - 1) * (F.length + 1))) then .send (tell cs)
    else .choose (ans ms 0)
  else .stop (final F cs ms)

/-! ### Polynomial time -/

section
variable {F : α → Formula} {cs : α → List ℕ} {ms : α → List Word}

lemma poly_ans (hm : Poly ms) {j : α → Word} (hj : Poly j) :
    Poly fun a => ans (ms a) (j a).length := by
  have h := (Poly.get hm (i := fun a => true :: (j a ++ j a)) (by fun_prop)).optElim
    (n := fun _ => ([] : Word)) (.const _) (s := fun _ w => w) (by fun_prop)
  have h := poly_num h
  convert h using 2 with a
  have e : (true :: (j a ++ j a)).length = 2 * (j a).length + 1 := by
    simp only [List.length_cons, List.length_append]; omega
  rw [ans, e]
  cases (ms a)[2 * (j a).length + 1]? <;> rfl

lemma poly_first (hm : Poly ms) : Poly fun a => ans (ms a) 0 := poly_ans hm (.const [])

lemma poly_co (hF : Poly F) (hm : Poly ms) {i k : α → Word} (hi : Poly i) (hk : Poly k) :
    Poly fun a => co (F a) (ms a) (i a).length (k a).length := by
  have h := poly_ans hm (j := fun a =>
    true :: (ones ((i a).length * (true :: List.replicate (F a).length true).length) ++ k a))
    (Poly.cons (.const _) ((poly_onesMul hi (Poly.cons (.const _) (Poly.ones hF))).append hk))
  convert h using 2 with a
  rw [co]
  congr 1
  simp only [List.length_cons, List.length_append, length_ones, List.length_replicate]
  omega

lemma poly_ev (hF : Poly F) (hm : Poly ms) {i : α → Word} {t : α → ℕ} (hi : Poly i) (ht : Poly t) :
    Poly fun a => ev (F a) (ms a) (i a).length (t a) := by
  have h := Poly.sum (poly_rangeMap (t := fun a => true :: List.replicate (F a).length true)
    (Poly.cons (.const _) (Poly.ones hF)) (f := fun a k =>
      mulm (ans (ms a) 0) (co (F a) (ms a) (i a).length k) (powm (ans (ms a) 0) (t a) k)) (by
      have h₁ : Poly fun q : α × Word => F q.1 := hF.comp (by fun_prop)
      have h₂ : Poly fun q : α × Word => ms q.1 := hm.comp (by fun_prop)
      have h₃ : Poly fun q : α × Word => i q.1 := hi.comp (by fun_prop)
      have h₄ : Poly fun q : α × Word => t q.1 := ht.comp (by fun_prop)
      exact poly_mulm (poly_first h₂) (poly_co h₁ h₂ h₃ (by fun_prop))
        (poly_powm (poly_first h₂) h₄ (poly_len (by fun_prop)))))
  simp only [List.length_cons, List.length_replicate] at h
  exact h

lemma poly_zero {i : α → Word} (hi : Poly i) : Poly fun a => decide ((i a).length = 0) := by
  have h := Poly.lengthLE (x := fun _ => []) (.const []) hi
  convert h using 2 with a
  simp

lemma poly_cl (hF : Poly F) (hc : Poly cs) (hm : Poly ms) {i : α → Word} (hi : Poly i) :
    Poly fun a => cl (F a) (cs a) (ms a) (i a).length := by
  have h := poly_ev hF hm (i := fun a => (i a).tail) (by fun_prop)
    (poly_getD hc (i := fun a => true :: i a) (by fun_prop))
  simp only [List.length_tail, List.length_cons] at h
  exact (poly_zero hi).ite (.const 0) h

lemma poly_same {p x y : α → ℕ} (hp : Poly p) (hx : Poly x) (hy : Poly y) :
    Poly fun a => same (p a) (x a) (y a) :=
  Poly.eq (poly_mulm hp (.const 1) hx) (poly_mulm hp (.const 1) hy)

lemma poly_rounds (hF : Poly F) (hc : Poly cs) (hm : Poly ms) :
    Poly fun a => rounds (F a) (cs a) (ms a) := by
  have hn := Poly.ones (poly_vars hF)
  have h₁ := poly_rangeAll hn (f := fun a i => same (ans (ms a) 0)
    (ev (F a) (ms a) i 0 + ev (F a) (ms a) i 1) (cl (F a) (cs a) (ms a) i)) (by
      have h₁ : Poly fun q : α × Word => F q.1 := hF.comp (by fun_prop)
      have h₂ : Poly fun q : α × Word => ms q.1 := hm.comp (by fun_prop)
      have h₃ : Poly fun q : α × Word => cs q.1 := hc.comp (by fun_prop)
      exact poly_same (poly_first h₂) ((poly_ev h₁ h₂ (by fun_prop) (.const 0)).add
        (poly_ev h₁ h₂ (by fun_prop) (.const 1))) (poly_cl h₁ h₃ h₂ (by fun_prop)))
  have h₂ := poly_same (poly_first hm) (poly_value (poly_first hm) (poly_vars hF) hc hF)
    (poly_cl hF hc hm hn)
  simp only [List.length_replicate] at h₁ h₂
  exact h₁.and h₂

lemma poly_final (hF : Poly F) (hc : Poly cs) (hm : Poly ms) :
    Poly fun a => final (F a) (cs a) (ms a) :=
  ((poly_passB (poly_first hm) (poly_getD hc (i := fun _ => []) (.const _))).and
    (poly_passB (poly_first hm) (poly_getD hc (i := fun _ => [true]) (.const _)))).and
      (poly_rounds hF hc hm)

lemma poly_lt' {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly fun a => decide (f a < g a) := by
  have h := poly_le hg (Poly.add hf (.const 1))
  convert h using 2

lemma poly_two {w : α → Word} (hw : Poly w) : Poly fun a => 2 ^ (w a).length := by
  have h := poly_num ((poly_mapNot (poly_ones hw)).append (.const [true]))
  convert h using 2 with a
  simp [ones, num_append, num_zeros]

lemma poly_good (hF : Poly F) {p : α → ℕ} (hp : Poly p) : Poly fun a => good (F a) (p a) := by
  have hK : Poly fun a => List.replicate (vars (F a)).length true ++
      (List.replicate (F a).length true ++ [true, true, true]) :=
    (Poly.ones (poly_vars hF)).append ((Poly.ones hF).append (.const _))
  have h₁ : Poly fun a => decide (p a % 2 = 1) := by
    have h := Poly.eq (poly_mulm (.const 2) (.const 1) hp) (.const 1)
    convert h using 2 with a
    rw [mulm_eq (by omega), one_mul]
  have h₂ := poly_two hK
  have h₃ := poly_two (Poly.cons (b := fun _ => true) (.const _) hK)
  have h := (h₁.and (poly_lt' h₂ hp)).and (poly_lt' hp h₃)
  simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil] at h
  exact h

lemma poly_tell (hc : Poly cs) : Poly fun a => tell (cs a) := by
  have h₁ := Poly.lengthLE (x := fun _ => [true, true]) (.const _) (Poly.ones hc)
  have h₂ := poly_getD hc (i := fun a => (List.replicate (cs a).length true).tail)
    (Poly.tail (Poly.ones hc))
  simp only [List.length_tail, List.length_replicate, List.length_cons, List.length_nil,
    Nat.reduceAdd] at h₁ h₂
  exact h₁.ite (.const []) h₂.digits

/-- The actions are computed in polynomial time. -/
theorem poly_step (hF : Poly F) (hc : Poly cs) (hm : Poly ms) :
    Poly fun a => step (F a) (cs a) (ms a) := by
  have hp := poly_first hm
  have hl := Poly.length hc
  have hr := poly_onesMul (Poly.tail (Poly.ones hc)) (Poly.cons (b := fun _ => true) (.const _)
    (Poly.ones hF))
  have hr := poly_len (Poly.append (Poly.cons (b := fun _ => true) (.const _) hr)
    (Poly.cons (b := fun _ => true) (.const _) hr))
  have h₁ : Poly fun a => decide ((ms a).length <
      2 * (1 + ((cs a).length - 1) * ((F a).length + 1))) := by
    have h := poly_lt' (Poly.length hm) hr
    convert h using 3 with a
    simp only [List.length_append, List.length_cons, length_ones, List.length_tail,
      List.length_replicate]
    omega
  have h₂ : Poly fun a => decide ([] ∈ F a) := by convert Poly.mem hF (.const [])
  exact Poly.ite (Poly.eq hF (.const [])) (poly_stop (.const _)) <|
    Poly.ite h₂ (poly_stop (.const _)) <|
    Poly.ite (Poly.eq hm (.const [])) (poly_send (.const _)) <|
    Poly.ite (poly_good hF hp).not (poly_stop (.const _)) <|
    Poly.ite (poly_lt' hl (.const 2)) (poly_choose (poly_sub hp (.const 1))) <|
    Poly.ite (poly_lt' hl (Poly.add (.const 2) (Poly.length (poly_vars hF))))
      (h₁.ite (poly_send (poly_tell hc)) (poly_choose hp)) (poly_stop (poly_final hF hc hm))
end

/-! ### The phases of the conversation -/

/-- The case with a protocol: there is a clause, and no clause is empty. -/
structure Proper (F : Formula) : Prop where
  ne : F ≠ []
  full : [] ∉ F

section
variable {F : Formula} (hF : Proper F) {cs : List ℕ} {ms : List Word}
include hF

lemma step_start : step F cs [] = .send [] := by simp [step, hF.ne, hF.full]

lemma step_bad (hm : ms ≠ []) (hp : good F (ans ms 0) = false) : step F cs ms = .stop false := by
  simp [step, hF.ne, hF.full, hm, hp]

lemma step_test (hm : ms ≠ []) (hp : good F (ans ms 0) = true) (hc : cs.length < 2) :
    step F cs ms = .choose (ans ms 0 - 1) := by
  simp [step, hF.ne, hF.full, hm, hp, hc]

lemma step_ask (hp : good F (ans ms 0) = true) {i e : ℕ} (hc : cs.length = 2 + i)
    (hi : i < (vars F).length) (hm : ms.length = 2 * (1 + i * (F.length + 1) + e))
    (he : e < F.length + 1) : step F cs ms = .send (tell cs) := by
  have h₀ : ms ≠ [] := by rintro rfl; simp at hm
  have h₁ : ¬ cs.length < 2 := by omega
  have h₂ : cs.length < 2 + (vars F).length := by omega
  have h₃ : ms.length < 2 * (1 + (cs.length - 1) * (F.length + 1)) := by
    rw [hm, hc, show 2 + i - 1 = i + 1 by omega, Nat.succ_mul i]; omega
  simp only [step, hF.ne, hF.full, h₀, hp, h₁, h₂, h₃, decide_true, decide_false, ite_true,
    Bool.false_eq_true, ite_false, Bool.not_true]

lemma step_choose (hp : good F (ans ms 0) = true) {i : ℕ} (hc : cs.length = 2 + i)
    (hi : i < (vars F).length) (hm : ms.length = 2 * (1 + i * (F.length + 1) + (F.length + 1))) :
    step F cs ms = .choose (ans ms 0) := by
  have h₀ : ms ≠ [] := by rintro rfl; simp at hm
  have h₁ : ¬ cs.length < 2 := by omega
  have h₂ : cs.length < 2 + (vars F).length := by omega
  have h₃ : ¬ ms.length < 2 * (1 + (cs.length - 1) * (F.length + 1)) := by
    rw [hm, hc, show 2 + i - 1 = i + 1 by omega, Nat.succ_mul i]; omega
  simp only [step, hF.ne, hF.full, h₀, hp, h₁, h₂, h₃, decide_true, decide_false, ite_true,
    Bool.false_eq_true, ite_false, Bool.not_true]

lemma step_end (hm : ms ≠ []) (hp : good F (ans ms 0) = true) (hc : cs.length = 2 + (vars F).length) :
    step F cs ms = .stop (final F cs ms) := by
  have h₁ : ¬ cs.length < 2 := by omega
  have h₂ : ¬ cs.length < 2 + (vars F).length := by omega
  simp only [step, hF.ne, hF.full, hm, hp, h₁, h₂, decide_false,
    Bool.false_eq_true, ite_false, Bool.not_true]
end

/-! ### The conversation is short -/

lemma good_spec {F : Formula} {p : ℕ} (h : good F p = true) :
    p % 2 = 1 ∧ 2 ^ size F < p ∧ p < 2 ^ (size F + 1) := by
  simpa [good, and_assoc] using h

lemma good_three {F : Formula} {p : ℕ} (h : good F p = true) : 9 ≤ p := by
  have h₁ := (good_spec h).2.1
  have h₂ : 2 ^ 3 ≤ 2 ^ size F := Nat.pow_le_pow_right (by omega) (by unfold size; omega)
  omega

lemma ans_append {ms : List Word} (hm : 2 ≤ ms.length) (l : List Word) :
    ans (ms ++ l) 0 = ans ms 0 := by
  rw [ans, ans, List.getElem?_append_left (by omega)]

variable {F : Formula} {B : ℕ}

lemma tell_length {p : ℕ} {cs : List ℕ} (hp : good F p = true) (hB : size F + 1 ≤ B)
    (hc : ∀ c ∈ cs, c ≤ p) : (tell cs).length ≤ B := by
  unfold tell
  split
  · simp
  · rw [TauCeti.Computability.length_encodeNat]
    refine le_trans (Nat.size_le.mpr ?_) hB
    refine lt_of_le_of_lt ?_ (good_spec hp).2.2
    cases h : cs[cs.length - 1]? with
    | none => simp
    | some c => exact hc c (List.mem_of_getElem? h)

/-- The rounds: `i` random numbers of the protocol have been chosen, and `e` coefficients of the
present round have been sent. -/
lemma ends_rounds {act : Known → Action} {x : Word} (hF : Proper F)
    (hact : ∀ cs ms, act (x, cs, ms) = step F cs ms) (hB : size F + 1 ≤ B) :
    ∀ (t i e : ℕ) (cs : List ℕ) (ms : List Word), good F (ans ms 0) = true → cs.length = 2 + i →
      ms.length = 2 * (1 + i * (F.length + 1) + e) → (∀ c ∈ cs, c ≤ ans ms 0) →
      (i < (vars F).length ∧ e ≤ F.length + 1 ∨ i = (vars F).length ∧ e = 0) →
      ((vars F).length - i) * (F.length + 2) + 1 ≤ t + e → Ends act B x t cs ms := by
  intro t
  induction t with
  | zero =>
    intro i e cs ms _ _ _ _ h ht
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain ⟨d, hd⟩ : ∃ d, (vars F).length - i = d + 1 := ⟨(vars F).length - i - 1, by omega⟩
      rw [hd, Nat.succ_mul] at ht
      omega
    · subst h h'; simp at ht
  | succ t ih =>
    intro i e cs ms hp hc hm hle h ht
    have h₂ : 2 ≤ ms.length := by omega
    have h₀ : ms ≠ [] := by rintro rfl; simp at h₂
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · rcases Nat.lt_or_ge e (F.length + 1) with he | he
      · rw [ends_send ((hact _ _).trans (step_ask hF hp hc h hm he))]
        refine ⟨tell_length hp hB hle, fun a _ => ih i (e + 1) _ _ ?_ hc ?_ ?_ (.inl ⟨h, he⟩) ?_⟩
        · rwa [ans_append h₂]
        · rw [List.length_append, hm]; simp only [List.length_cons, List.length_nil]; omega
        · rwa [ans_append h₂]
        · omega
      · obtain rfl : e = F.length + 1 := by omega
        rw [ends_choose ((hact _ _).trans (step_choose hF hp hc h hm))]
        have h₃ := good_three hp
        refine ⟨by omega, (Nat.size_le.mpr (good_spec hp).2.2).trans hB, fun r _ hr =>
          ih (i + 1) 0 _ _ hp (by simp [hc]; omega) (by rw [hm, Nat.succ_mul i]; omega) ?_ ?_ ?_⟩
        · intro c hc
          rcases List.mem_append.mp hc with h | h
          · exact hle c h
          · rw [List.mem_singleton.mp h]; exact hr
        · omega
        · obtain ⟨d, hd⟩ : ∃ d, (vars F).length - i = d + 1 := ⟨(vars F).length - i - 1, by omega⟩
          rw [hd, Nat.succ_mul] at ht
          rw [show (vars F).length - (i + 1) = d by omega]; omega
    · subst h
      exact ends_stop ((hact _ _).trans (step_end hF h₀ hp hc))

/-- Every conversation ends in time. -/
theorem ends_all {act : Known → Action} {x : Word} (hact : ∀ cs ms, act (x, cs, ms) = step F cs ms)
    (hB : size F + 1 ≤ B) {t : ℕ} (ht : (vars F).length * (F.length + 2) + 4 ≤ t) :
    Ends act B x t [] [] := by
  obtain ⟨t, rfl⟩ : ∃ s, t = s + 4 := ⟨t - 4, by omega⟩
  by_cases h₁ : F = []
  · exact ends_stop (b := false) ((hact _ _).trans (by simp [step, h₁]))
  by_cases h₂ : [] ∈ F
  · exact ends_stop (b := true) ((hact _ _).trans (by simp [step, h₁, h₂]))
  have hF : Proper F := ⟨h₁, h₂⟩
  rw [show t + 4 = t + 3 + 1 from rfl, ends_send ((hact _ _).trans (step_start hF))]
  refine ⟨by simp, fun a _ => ?_⟩
  change Ends act B x (t + 3) [] [[], a]
  by_cases hp : good F (ans [[], a] 0) = true
  · have h₃ := good_three hp
    have hs : (ans [[], a] 0 - 1).size ≤ B :=
      (Nat.size_le.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (good_spec hp).2.2)).trans hB
    rw [show t + 3 = t + 2 + 1 from rfl,
      ends_choose ((hact _ _).trans (step_test hF (by simp) hp (by simp)))]
    refine ⟨by omega, hs, fun r _ hr => ?_⟩
    rw [show t + 2 = t + 1 + 1 from rfl,
      ends_choose ((hact _ _).trans (step_test hF (by simp) hp (by simp)))]
    refine ⟨by omega, hs, fun r' _ hr' => ?_⟩
    refine ends_rounds hF hact hB (t + 1) 0 0 _ _ hp (by simp) (by simp) ?_
      (.inl ⟨vars_pos h₁ h₂, by omega⟩) (by simp; omega)
    simp; omega
  · exact ends_stop (b := false) ((hact _ _).trans (step_bad hF (by simp) (by simpa using hp)))

end Arche.Lessons.SumCheck.Verifier
