import Arche.Lessons.RealClosed.Closed

/-! # The chain of signed remainders and its changes of sign (logic.real.sturm) -/

open Polynomial
namespace Arche.Lessons.RealClosed.SturmChain
open Shared

noncomputable section

section Definitions
variable {K : Type*} [Field K]

open scoped Classical in
/-- The members after `p` of the chain that starts with `p, q`: divide with remainder,
`p = d q - r` with `deg r < deg q`, and go on with `q, r` until `0` appears. -/
def after (p q : K[X]) : List K[X] :=
  if _h : q = 0 then [] else q :: after q (-(p % q))
termination_by q.degree
decreasing_by rw [degree_neg]; exact degree_mod_lt p _h

/-- The chain `f₀ = f, f₁ = f' g, …, f_r`. -/
def chain (f g : K[X]) : List K[X] := f :: after f (derivative f * g)

variable [LinearOrder K]

/-- The number of changes of sign in the list `a, b, c, …`, where zeros are left out. -/
def changes (a : K) : List K → ℕ
  | [] => 0
  | b :: l => if b = 0 then changes a l else (if a * b < 0 then 1 else 0) + changes b l

/-- `V(x)`: the changes of sign in the list of the values at `x`. (The first member `0` does not
count.) -/
def V (f g : K[X]) (x : K) : ℕ := changes 0 ((chain f g).map (eval x))

/-- `V(∞)`, with the highest coefficients. -/
def VTop (f g : K[X]) : ℕ := changes 0 ((chain f g).map leadingCoeff)

/-- `V(-∞)`, with the highest coefficients times `(-1)^{deg}`. -/
def VBot (f g : K[X]) : ℕ :=
  changes 0 ((chain f g).map fun p => (-1) ^ p.natDegree * p.leadingCoeff)

/-- `Q(f, g) = V(-∞) - V(∞)`. -/
def Q (f g : K[X]) : ℤ := VBot f g - VTop f g

end Definitions

section Chains
variable {K : Type*} [Field K]

lemma after_zero (p : K[X]) : after p 0 = [] := by rw [after]; simp

lemma after_of_ne {p q : K[X]} (h : q ≠ 0) : after p q = q :: after q (-(p % q)) := by
  rw [after]; simp [h]

lemma ne_zero_of_mem_after (p q : K[X]) : ∀ r ∈ after p q, r ≠ 0 := by
  by_cases h : q = 0
  · subst h; simp [after_zero]
  · rw [after_of_ne h]
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact h
    · exact ne_zero_of_mem_after q (-(p % q)) r hr
termination_by q.degree
decreasing_by rw [degree_neg]; exact degree_mod_lt p h

lemma ne_zero_of_mem_chain {f : K[X]} (hf : f ≠ 0) (g : K[X]) : ∀ p ∈ chain f g, p ≠ 0 := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact hf
  · exact ne_zero_of_mem_after _ _ p hp

/-! ### Step 1: remove the common factor -/

/-- The lists `h₀, …, h_r` with `h_{i-1} = dᵢ hᵢ - h_{i+1}` and `h_r = 1`. -/
inductive Reduced : List K[X] → Prop
  | one : Reduced [1]
  | top (p : K[X]) : Reduced [p, 1]
  | step (p q r d : K[X]) (l : List K[X]) (h : p = d * q - r) (tail : Reduced (q :: r :: l)) :
      Reduced (p :: q :: r :: l)

/-- As in Euclid's algorithm the last member `G = f_r` divides all members, the quotients form a reduced
list, and each common divisor of the first two members divides `G`. -/
lemma exists_reduced (p q : K[X]) (hpq : p ≠ 0 ∨ q ≠ 0) : ∃ (G : K[X]) (H : List K[X]), G ≠ 0 ∧
    Reduced H ∧ p :: after p q = H.map (G * ·) ∧ ∀ d, d ∣ p → d ∣ q → d ∣ G := by
  by_cases h : q = 0
  · subst h
    exact ⟨p, [1], by simpa using hpq, .one, by simp [after_zero], fun d h _ => h⟩
  · obtain ⟨G, H, hG, hH, he, hd⟩ := exists_reduced q (-(p % q)) (Or.inl h)
    have hdiv : p = p / q * q - -(p % q) := by
      rw [sub_neg_eq_add, mul_comm]; exact (EuclideanDomain.div_add_mod p q).symm
    have hd' : ∀ d, d ∣ p → d ∣ q → d ∣ G := fun d h1 h2 => hd d h2 <| by
      have : -(p % q) = p / q * q - p := by linear_combination hdiv
      rw [this]
      exact dvd_sub (h2.mul_left _) h1
    rw [after_of_ne h]
    by_cases hr : -(p % q) = 0
    · rw [hr, after_zero] at he ⊢
      rw [hr, sub_zero] at hdiv
      cases hH with
      | one =>
        have hq : q = G := by simpa using he
        refine ⟨G, [p / q, 1], hG, .top _, ?_, hd'⟩
        simp only [List.map_cons, List.map_nil, mul_one, hq]
        rw [mul_comm, ← hq, ← hdiv]
      | top => simp at he
      | step => simp at he
    · rw [after_of_ne hr] at he ⊢
      cases hH with
      | one => simp at he
      | top h₁ =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq] at he
        refine ⟨G, [p / q * h₁ - 1, h₁, 1], hG, .step _ _ _ _ _ rfl (.top h₁), ?_, hd'⟩
        simp only [List.map_cons, List.map_nil, List.cons.injEq]
        refine ⟨?_, he⟩
        linear_combination hdiv + p / q * he.1 - he.2.1
      | step h₁ h₂ h₃ d l hl htail =>
        simp only [List.map_cons, List.cons.injEq] at he
        refine ⟨G, (p / q * h₁ - h₂) :: h₁ :: h₂ :: h₃ :: l, hG,
          .step _ _ _ _ _ rfl (.step _ _ _ _ _ hl htail), ?_, hd'⟩
        simp only [List.map_cons, List.cons.injEq]
        refine ⟨?_, he⟩
        linear_combination hdiv + p / q * he.1 - he.2.1
termination_by q.degree
decreasing_by rw [degree_neg]; exact degree_mod_lt p h

/-- Two consecutive members have no common root: it would be a root of `h_r = 1`. -/
lemma Reduced.adjacent {l : List K[X]} (hl : Reduced l) :
    ∀ {p q : K[X]} {l' : List K[X]}, l = p :: q :: l' → ∀ c, p.eval c = 0 → q.eval c ≠ 0 := by
  induction hl with
  | one => simp
  | top p => rintro _ _ _ ⟨⟩ c -; simp
  | step p q r d l h tail ih =>
    rintro _ _ _ ⟨⟩ c hp hq
    refine ih rfl c hq ?_
    rw [h, eval_sub, eval_mul, hq, mul_zero, zero_sub, neg_eq_zero] at hp
    exact hp

end Chains

section Signs
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
lemma changes_cons_zero (a : K) (l : List K) : changes a (0 :: l) = changes a l := by
  simp [changes]

omit [IsStrictOrderedRing K] in
lemma changes_cons (a : K) {b : K} (hb : b ≠ 0) (l : List K) :
    changes a (b :: l) = (if a * b < 0 then 1 else 0) + changes b l := by simp [changes, hb]

lemma mul_neg_iff_sign {K' : Type*} [Field K'] [LinearOrder K'] [IsStrictOrderedRing K']
    {a b : K} {a' b' : K'} (ha : SignType.sign a = SignType.sign a')
    (hb : SignType.sign b = SignType.sign b') : a * b < 0 ↔ a' * b' < 0 := by
  rw [← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff, sign_mul, sign_mul, ha, hb]

/-- The number of changes depends only on the signs. -/
lemma changes_congr {K' : Type*} [Field K'] [LinearOrder K'] [IsStrictOrderedRing K'] {ι : Type*}
    (l : List ι) (u : ι → K) (v : ι → K') (h : ∀ i ∈ l, SignType.sign (u i) = SignType.sign (v i)) :
    ∀ {a : K} {a' : K'}, SignType.sign a = SignType.sign a' →
      changes a (l.map u) = changes a' (l.map v) := by
  induction l with
  | nil => intro a a' _; rfl
  | cons i l ih =>
    intro a a' ha
    have hi := h i (by simp)
    have ih := @ih fun j hj => h j (by simp [hj])
    by_cases h0 : u i = 0
    · have h0' : v i = 0 := by rw [h0, sign_zero] at hi; exact sign_eq_zero_iff.1 hi.symm
      rw [List.map_cons, List.map_cons, h0, h0', changes_cons_zero, changes_cons_zero, ih ha]
    · have h0' : v i ≠ 0 := by
        intro h0'; rw [h0', sign_zero] at hi; exact h0 (sign_eq_zero_iff.1 hi)
      rw [List.map_cons, List.map_cons, changes_cons _ h0, changes_cons _ h0', ih hi]
      simp only [mul_neg_iff_sign ha hi]

/-- All signs multiplied by the same sign. -/
lemma changes_mul {e : K} (he : e ≠ 0) (l : List K) :
    ∀ a : K, changes (e * a) (l.map (e * ·)) = changes a l := by
  induction l with
  | nil => intro a; rfl
  | cons b l ih =>
    intro a
    by_cases hb : b = 0
    · rw [hb, List.map_cons, mul_zero, changes_cons_zero, changes_cons_zero, ih]
    · rw [List.map_cons, changes_cons _ (mul_ne_zero he hb), changes_cons _ hb, ih]
      have : e * a * (e * b) < 0 ↔ a * b < 0 := by
        rw [show e * a * (e * b) = e ^ 2 * (a * b) by ring]
        have : 0 < e ^ 2 := by positivity
        exact ⟨fun h => by by_contra! h'; nlinarith [mul_nonneg this.le h'],
          fun h => mul_neg_of_pos_of_neg this h⟩
      simp only [this]

omit [IsStrictOrderedRing K] in
lemma changes_zero_cons (b : K) (l : List K) : changes 0 (b :: l) = changes b l := by
  by_cases hb : b = 0
  · rw [hb, changes_cons_zero]
  · simp [changes_cons _ hb]

end Signs

section Maps
/-! ### The number `Q(f, g)` is computed in the field of the coefficients -/

variable {K R : Type*} [Field K] [Field R] (φ : K →+* R)

lemma after_map (p q : K[X]) : after (p.map φ) (q.map φ) = (after p q).map (Polynomial.map φ) := by
  by_cases h : q = 0
  · subst h; simp [after_zero]
  · rw [after_of_ne h, after_of_ne ((Polynomial.map_ne_zero_iff φ.injective).2 h), List.map_cons,
      ← after_map q (-(p % q)), Polynomial.map_neg, Polynomial.map_mod]
termination_by q.degree
decreasing_by rw [degree_neg]; exact degree_mod_lt p h

lemma chain_map (f g : K[X]) :
    chain (f.map φ) (g.map φ) = (chain f g).map (Polynomial.map φ) := by
  rw [chain, chain, List.map_cons, ← after_map, Polynomial.map_mul, derivative_map]

variable [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder R] [IsStrictOrderedRing R]

lemma Q_map (hφ : StrictMono φ) (f g : K[X]) : Q (f.map φ) (g.map φ) = Q f g := by
  have hs : ∀ a : K, SignType.sign (φ a) = SignType.sign a := by
    intro a
    rcases lt_trichotomy a 0 with h | h | h
    · rw [sign_neg h, sign_neg (by simpa using hφ h)]
    · rw [h, map_zero, sign_zero, sign_zero]
    · rw [sign_pos h, sign_pos (by simpa using hφ h)]
  have h1 : VBot (f.map φ) (g.map φ) = VBot f g := by
    rw [VBot, VBot, chain_map, List.map_map]
    refine changes_congr _ _ _ (fun p _ => ?_) (by simp)
    rw [Function.comp_apply, natDegree_map, leadingCoeff_map, ← hs]
    simp
  have h2 : VTop (f.map φ) (g.map φ) = VTop f g := by
    rw [VTop, VTop, chain_map, List.map_map]
    refine changes_congr _ _ _ (fun p _ => ?_) (by simp)
    rw [Function.comp_apply, leadingCoeff_map, hs]
  rw [Q, Q, h1, h2]

end Maps

end

end Arche.Lessons.RealClosed.SturmChain
