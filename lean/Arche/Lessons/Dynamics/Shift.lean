import Mathlib
namespace Arche.Lessons.Dynamics.Shift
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

/-- top.dynamics.shift.proof, step 1. -/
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

lemma integral {x y : ℝ} (h : (x:C) = (y:C)) : ∃ k : ℤ, (k:ℝ) = x-y := by
  have e : (↑(x-y):C) = 0 := by rw [AddCircle.coe_sub,h,sub_self]
  simpa using (AddCircle.coe_eq_zero_iff _).mp e

lemma sameTail {a b : Seq2} (h : code a = code b) (t : S a = S b) : a = b := by
  obtain ⟨k,hk⟩ := integral h
  have u := splitDigit a
  rw [t] at u
  have e : 2*k = ((a 0).val:ℤ)-(b 0).val := by
    exact_mod_cast (show 2*(k:ℝ) = (a 0).val-((b 0).val:ℝ) by linarith [splitDigit b])
  funext i
  cases i with
  | zero => apply Fin.ext; omega
  | succ i => exact congrFun t i

lemma liftTail (x : C) (b : Seq2) (h : D x = code b) :
    ∃ a, code a = x ∧ S a = b := by
  obtain ⟨r,⟨lo,hi⟩,rfl⟩ := reps x
  rw [D, ← AddCircle.coe_add] at h
  obtain ⟨k,hk⟩ := integral h
  have l : (-1:ℤ) ≤ k := by exact_mod_cast (show (-1:ℝ) ≤ k by linarith [ofDigits_le_one b])
  have u : k < 2 := by exact_mod_cast (show (k:ℝ) < 2 by linarith [ofDigits_nonneg b])
  let a : Seq2 := fun i => Nat.casesOn i (if k = 0 then 0 else 1) b
  have t : S a = b := rfl
  refine ⟨a,?_,t⟩
  have e := splitDigit a
  rw [t] at e
  have d : a 0 = if k = 0 then 0 else 1 := rfl
  rw [d] at e
  unfold code
  interval_cases k <;> norm_num at e hk
  · rw [show ofDigits a = r+1 by linarith,AddCircle.coe_add_period]
  · rw [show ofDigits a = r by linarith]
  · rw [show ofDigits a = r by linarith]

def fiber (x : C) := {a | code a = x}
lemma fiberStep (x : C) : (fiber x).ncard = (fiber (D x)).ncard := by
  apply ncard_congr (fun a _ => S a)
  · exact fun a h => (factor.2.2 a).trans (congrArg D h)
  · exact fun _ _ h k => sameTail (Eq.trans h (Eq.symm k))
  · intro b h
    obtain ⟨a,u,v⟩ := liftTail x b (Eq.symm h)
    exact ⟨a,u,v⟩

lemma endpoints (a : Seq2) (d : Fin 2) (h : ofDigits a = d.val) :
    a = fun _ => d := by
  funext i
  induction i generalizing a with
  | zero =>
    have e := splitDigit a
    have l := ofDigits_nonneg (S a)
    have u := ofDigits_le_one (S a)
    generalize a 0 = z at *
    fin_cases d <;> fin_cases z <;> norm_num at * <;> linarith
  | succ i ih =>
    apply ih (S a)
    have e := splitDigit a
    have l := ofDigits_nonneg (S a)
    have u := ofDigits_le_one (S a)
    generalize a 0 = z at *
    fin_cases d <;> fin_cases z <;> norm_num at * <;> linarith

lemma zeroFiber : fiber 0 = {(fun _ => 0),(fun _ => 1)} := by
  ext a
  change (↑(ofDigits a) : C) = 0 ↔ a = _ ∨ a = _
  constructor
  · intro h
    rcases (ofDigits_le_one a).eq_or_lt with e|e
    · exact Or.inr (endpoints a 1 (by simpa using e))
    · exact Or.inl (endpoints a 0 (by simpa using
        (AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨ofDigits_nonneg a,e⟩).mp h))
  · rintro (rfl|rfl)
    · simp [ofDigits,ofDigitsTerm]
    · have h : ofDigits (fun _ => (1:Fin 2)) = 1 := ofDigits_const_last_eq_one' (by decide)
      rw [h]; exact AddCircle.coe_period _

lemma uniqueDigit {a b : Seq2} (h : code a = code b) (nz : code (S a) ≠ 0) :
    a 0 = b 0 := by
  have interior (s : Seq2) (ne : code s ≠ 0) : 0 < ofDigits s ∧ ofDigits s < 1 := by
    refine ⟨(ofDigits_nonneg s).lt_of_ne ?_,(ofDigits_le_one s).lt_of_ne ?_⟩
    · intro e; exact ne (by rw [code,← e,AddCircle.coe_zero])
    · intro e; exact ne (by rw [code,e]; exact AddCircle.coe_period _)
  have nb : code (S b) ≠ 0 := by rwa [factor.2.2,← h,← factor.2.2]
  have na : code a ≠ 0 := fun e => nz (by rw [factor.2.2,e,D,zero_add])
  have eq : ofDigits a = ofDigits b := by
    apply (AddCircle.injOn_coe_Ico (1:ℝ) 0) _ _ h
    · simpa using (show ofDigits a ∈ Ico 0 1 from ⟨ofDigits_nonneg a,(interior a na).2⟩)
    · simpa using (show ofDigits b ∈ Ico 0 1 from ⟨ofDigits_nonneg b,(interior b (h ▸ na)).2⟩)
  obtain ⟨a₀,a₁⟩ := interior _ nz
  obtain ⟨b₀,b₁⟩ := interior _ nb
  have e := splitDigit a
  have g := splitDigit b
  generalize a 0 = i at *
  generalize b 0 = j at *
  fin_cases i <;> fin_cases j <;> norm_num at * <;> linarith

def dyadic (x : C) := ∃ (n : ℕ) (k : ℤ), x = ↑((k:ℝ)/2^n)
lemma dyadic_iff (x : C) : dyadic x ↔ ∃ n : ℕ, D^[n] x = 0 := by
  constructor
  · rintro ⟨n,k,rfl⟩
    refine ⟨n,?_⟩
    rw [liftD,mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨k,by simp⟩
  · rintro ⟨n,h⟩
    obtain ⟨r,_,rfl⟩ := reps x
    rw [liftD,AddCircle.coe_eq_zero_iff] at h
    obtain ⟨k,hk⟩ := h
    simp at hk
    exact ⟨n,k,congrArg (fun r : ℝ => (r:C)) ((eq_div_iff (by positivity)).mpr
      (by rw [hk,mul_comm]))⟩

/-- top.dynamics.shift.proof, step 2. -/
theorem multiplicity (x : C) :
    (dyadic x → (fiber x).ncard = 2) ∧ (¬ dyadic x → (fiber x).ncard = 1) := by
  rw [dyadic_iff]
  constructor
  · rintro ⟨n,h⟩
    induction n generalizing x with
    | zero =>
      change x = 0 at h
      rw [h,zeroFiber,ncard_pair (by intro e; have := congrFun e 0; simp at this)]
    | succ n ih => exact (fiberStep x).trans (ih (D x) h)
  intro no
  obtain ⟨a,ha⟩ := factor.2.1 x
  suffices fiber x = {a} by rw [this,ncard_singleton]
  ext b
  change code b = x ↔ b = a
  refine ⟨fun hb => ?_,fun h => h ▸ ha⟩
  have first (i : ℕ) : (S^[i] b) 0 = (S^[i] a) 0 := by
    apply uniqueDigit
    · rw [factor.2.2.iterate_right i,factor.2.2.iterate_right i,hb,ha]
    · rw [factor.2.2,factor.2.2.iterate_right i,hb]
      exact fun e => no ⟨i+1,by rw [iterate_succ_apply',e]⟩
  have it (s : Seq2) (i j : ℕ) : S^[i] s j = s (j+i) := by
    induction i generalizing j with
    | zero => simp
    | succ i ih => rw [iterate_succ_apply',S,ih]; congr 1; omega
  funext i
  simpa only [it,zero_add] using first i

/-- top.dynamics.shift.proof, step 3. Even an injective intertwiner is impossible. -/
theorem noConjugacy : ¬ ∃ g : Seq2 → C, Injective g ∧ Semiconj g S D := by
  rintro ⟨g,inj,h⟩
  have fix (d : Fin 2) : g (fun _ => d) = 0 := by
    have e := h (fun _ => d)
    change g (fun _ => d) = g (fun _ => d) + g (fun _ => d) at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  have := congrFun (inj ((fix 0).trans (fix 1).symm)) 0
  simp at this

/-- top.dynamics.shift.proof, all three assertions. -/
theorem coding :
    (Continuous code ∧ Surjective code ∧ Semiconj code S D) ∧
    (∀ x, (dyadic x → (fiber x).ncard = 2) ∧ (¬ dyadic x → (fiber x).ncard = 1)) ∧
    ¬ ∃ g : Seq2 → C, Injective g ∧ Semiconj g S D :=
  ⟨factor,multiplicity,noConjugacy⟩
