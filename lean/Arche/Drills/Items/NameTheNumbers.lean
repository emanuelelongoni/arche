import Arche.Lessons.First.W1Types.Heyting
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.NameTheNumbers

/-!
Certificates for the drills of
`library/drills/dev.logic.objects.evidence.name-the-numbers.yaml`.

`Has Γ t A` is the judgement "in the context `Γ` the term `t` has the type `A`", with the rules of
`logic.typed.types`, and `D ∅ x` says that the formula `x` has an intuitionistic proof without
assumptions. Both are those of the certificates of the atoms, in `Arche.Lessons.First.W1Types`. In a
term a variable is the number of binders between it and its own.
-/

open Arche.Lessons.Lambda.Kripke (F D neg)
open Arche.Lessons.First.W1Types.Terms
open Arche.Lessons.First.W1Types.Heyting
open TopologicalSpace (Opens)

/-! ### Proofs one can hold -/

/-- The term `λf. λp. f (π₂ p) (π₁ p)`. -/
def swapArgs : Tm := .lam (.lam (.app (.app (.var 1) (.snd (.var 0))) (.fst (.var 0))))

/-- The types of the term are exactly the types of the form `(A → B → C) → (B × A → C)`. -/
theorem swapArgs_types (T : Ty) :
    Has [] swapArgs T ↔ ∃ A B C : Ty, T = .arr (.arr A (.arr B C)) (.arr (.prod B A) C) := by
  constructor
  · intro h
    cases h with | lam h =>
    cases h with | lam h =>
    cases h with | app h h1 =>
    cases h with | app hf h2 =>
    cases hf with | var ef =>
    cases h1 with | fst h1 =>
    cases h2 with | snd h2 =>
    cases h1 with | var e1 =>
    cases h2 with | var e2 =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ef e1 e2
    subst ef e1
    cases e2
    exact ⟨_, _, _, rfl⟩
  · rintro ⟨A, B, C, rfl⟩
    exact .lam (.lam (.app (.app (.var rfl) (.snd (.var rfl))) (.fst (.var rfl))))

/-- No type is a part of itself. -/
theorem ne_part (A B C : Ty) : A ≠ .prod C (.prod A B) := by
  intro h
  have := congrArg sizeOf h
  simp only [Ty.prod.sizeOf_spec] at this
  omega

/-- Drill `dev.logic.objects.evidence.name-the-numbers/which-type`. The term has the type of option 1
for all types `A, B, C`, and it has no types of another form. It has the type of option 0 only if `A`
and `B` are the same type, that of option 2 never, and that of option 3 only if `C` is `B × A`. So
none of these three is a type of the term for all `A, B, C`, for instance not for three different basic
types. -/
theorem which_type :
    (∀ A B C : Ty,
      (Has [] swapArgs (.arr (.arr A (.arr B C)) (.arr (.prod A B) C)) ↔ A = B) ∧
      Has [] swapArgs (.arr (.arr A (.arr B C)) (.arr (.prod B A) C)) ∧
      ¬ Has [] swapArgs (.arr (.arr (.prod A B) C) (.arr A (.arr B C))) ∧
      (Has [] swapArgs (.arr (.arr A (.arr B C)) (.arr C (.prod B A))) ↔ C = .prod B A)) ∧
    (∀ T : Ty, Has [] swapArgs T →
      ∃ A B C : Ty, T = .arr (.arr A (.arr B C)) (.arr (.prod B A) C)) ∧
    ∀ i j k : ℕ, i ≠ j →
      ¬ Has [] swapArgs (.arr (.arr (.base i) (.arr (.base j) (.base k)))
          (.arr (.prod (.base i) (.base j)) (.base k))) ∧
      ¬ Has [] swapArgs (.arr (.arr (.base i) (.arr (.base j) (.base k)))
          (.arr (.base k) (.prod (.base j) (.base i)))) := by
  have key : ∀ A B C : Ty,
      (Has [] swapArgs (.arr (.arr A (.arr B C)) (.arr (.prod A B) C)) ↔ A = B) ∧
      Has [] swapArgs (.arr (.arr A (.arr B C)) (.arr (.prod B A) C)) ∧
      ¬ Has [] swapArgs (.arr (.arr (.prod A B) C) (.arr A (.arr B C))) ∧
      (Has [] swapArgs (.arr (.arr A (.arr B C)) (.arr C (.prod B A))) ↔ C = .prod B A) := by
    intro A B C
    simp only [swapArgs_types]
    refine ⟨⟨?_, ?_⟩, ⟨A, B, C, rfl⟩, ?_, ?_, ?_⟩
    · rintro ⟨A', B', C', h⟩
      cases h
      rfl
    · rintro rfl
      exact ⟨_, _, _, rfl⟩
    · rintro ⟨A', B', C', h⟩
      simp only [Ty.arr.injEq] at h
      obtain ⟨⟨h1, -⟩, h2, -⟩ := h
      exact ne_part A B B' (h1 ▸ h2)
    · rintro ⟨A', B', C', h⟩
      simp only [Ty.arr.injEq] at h
      obtain ⟨⟨rfl, rfl, rfl⟩, h, -⟩ := h
      exact h
    · rintro rfl
      exact ⟨_, _, _, rfl⟩
  refine ⟨key, fun T => (swapArgs_types T).1, fun i j k hij => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact hij (Ty.base.inj ((key _ _ _).1.1 h))
  · exact Ty.noConfusion ((key _ _ _).2.2.2.1 h)

/-- `case(c, x. t, y. u)`, where `t` and `u` are given as functions of `x` and of `y`. -/
def case {A B C : Type*} (c : A ⊕ B) (t : A → C) (u : B → C) : C :=
  match c with
  | .inl a => t a
  | .inr b => u b

/-- Drill `dev.logic.objects.evidence.name-the-numbers/compute`. The three values are `6`, `4` and `16`.
Before them the two rules for `case`, for all types, and after them the steps of the explanation. No
axiom is used: all this is computation. -/
theorem compute.{u, v, w} :
    ((∀ (A : Type u) (B : Type v) (C : Type w) (t : A → C) (u : B → C),
      (∀ a, case (.inl a) t u = t a) ∧ ∀ b, case (.inr b) t u = u b)) ∧
    (case (.inr 3 : ℕ ⊕ ℕ) (fun x => x + 1) (fun y => 2 * y) = 6 ∧
      ((fun x : ℕ => (x, x + 1)) 4).1 = 4 ∧
      (fun f : ℕ → ℕ => f (f 2)) (fun x => x * x) = 16) ∧
    (fun x : ℕ => (x, x + 1)) 4 = (4, 5) ∧
    (fun x : ℕ => x * x) 2 = 4 ∧ (fun x : ℕ => x * x) 4 = 16 :=
  ⟨fun _ _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- "Not `A`": a function that makes an element of the empty type from every proof of `A`. -/
abbrev Not' (A : Type*) := A → Empty

/-- From `n : ¬A` one makes `λp. n (π₁ p)`. -/
def fromLeft {A B : Type*} (n : Not' A) : Not' (A × B) := fun p => n p.1

/-- From `n : ¬B` one makes `λp. n (π₂ p)`. -/
def fromRight {A B : Type*} (n : Not' B) : Not' (A × B) := fun p => n p.2

/-- To have a function from `A` to `¬B` is the same as to refute the pair: the first is applied to the
first member and the result to the second, and one can go back. -/
def refutePair (A B : Type*) : (A → Not' B) ≃ Not' (A × B) where
  toFun f p := f p.1 p.2
  invFun g a b := g (a, b)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The same three functions as terms, `λn. λp. n (π₁ p)`, `λn. λp. n (π₂ p)` and
`λf. λp. f (π₁ p) (π₂ p)`, and the way back, `λg. λa. λb. g (a, b)`. They have their types for all types
`A` and `B`. The rules of `Has` contain no rule for the excluded middle, so these proofs do not use it. -/
theorem refuting_terms (A B : Ty) :
    Has [] (.lam (.lam (.app (.var 1) (.fst (.var 0))))) (.arr A.not (Ty.prod A B).not) ∧
    Has [] (.lam (.lam (.app (.var 1) (.snd (.var 0))))) (.arr B.not (Ty.prod A B).not) ∧
    Has [] (.lam (.lam (.app (.app (.var 1) (.fst (.var 0))) (.snd (.var 0)))))
      (.arr (.arr A B.not) (Ty.prod A B).not) ∧
    Has [] (.lam (.lam (.lam (.app (.var 2) (.pair (.var 1) (.var 0))))))
      (.arr (Ty.prod A B).not (.arr A B.not)) :=
  ⟨.lam (.lam (.app (.var rfl) (.fst (.var rfl)))), .lam (.lam (.app (.var rfl) (.snd (.var rfl)))),
    .lam (.lam (.app (.app (.var rfl) (.fst (.var rfl))) (.snd (.var rfl)))),
    .lam (.lam (.lam (.app (.var rfl) (.pair (.var rfl) (.var rfl)))))⟩

/-- A type with a closed term has the value `1` in every Heyting algebra. -/
theorem value_of_term {H : Type*} [HeytingAlgebra H] (v : ℕ → H) {t : Tm} {A : Ty}
    (h : Has [] t A) : val v (form A) = ⊤ :=
  sound_empty v (deduce h)

/-- Drill `dev.logic.objects.evidence.name-the-numbers/refute-both`. Options 0, 1 and 3 are enough, for
all types `A` and `B`: the functions are written down, and the last one can be undone, so that it is the
same as refuting the pair. They are also closed terms (`refuting_terms`). Option 2 is not enough: for a
basic type `P` and every `B` that has a proof, there is no proof of `P` without assumptions, and still
there is none of "not (`P` and `B`)"; and as soon as a proof `x` of `P` is given, there is one of `P`.
The proofs of the options 0, 1 and 3 are constructive: `fromLeft`, `fromRight` and `refutePair` use no
axiom of Lean at all. That something has *no* term is a statement about all terms, proved in the usual
mathematics. -/
theorem refute_both.{u, v} :
    (∀ (A : Type u) (B : Type v) (n : Not' A) (p : A × B), fromLeft n p = n p.1) ∧
    (∀ (A : Type u) (B : Type v) (n : Not' B) (p : A × B), fromRight n p = n p.2) ∧
    (∀ (A : Type u) (B : Type v) (f : A → Not' B) (p : A × B), refutePair A B f p = f p.1 p.2) ∧
    (∀ A B : Ty, (∃ t, Has [] t (.arr A.not (Ty.prod A B).not)) ∧
      (∃ t, Has [] t (.arr B.not (Ty.prod A B).not)) ∧
      (∃ t, Has [] t (.arr (.arr A B.not) (Ty.prod A B).not)) ∧
      ∃ t, Has [] t (.arr (Ty.prod A B).not (.arr A B.not))) ∧
    ∀ (i : ℕ) (b : Tm) (B : Ty), Has [] b B →
      (¬ ∃ t, Has [] t (.base i)) ∧ (¬ ∃ t, Has [] t (Ty.prod (.base i) B).not) ∧
      Has [.base i] (.var 0) (.base i) := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun A B => ?_,
    fun i b B hb => ⟨?_, ?_, .var rfl⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := refuting_terms A B
    exact ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩⟩
  · rintro ⟨t, h⟩
    have := value_of_term (fun _ => (⊥ : Prop)) h
    simp [form, val] at this
  · rintro ⟨t, h⟩
    have h1 := value_of_term (fun _ => (⊤ : Prop)) h
    have h2 := value_of_term (fun _ => (⊤ : Prop)) hb
    simp only [Ty.not, form, val, h2] at h1
    simp at h1

/-! ### More values than two -/

/-- `a → b` is `1` if `a ≤ b`, and `b` otherwise. -/
def imp (a b : ℚ) : ℚ := if a ≤ b then 1 else b

/-- `¬a` is `a → 0`. -/
def non (a : ℚ) : ℚ := imp a 0

/-- The five formulas of the options, computed with `max` for `∨`. -/
def five (p : ℚ) : Fin 5 → ℚ :=
  ![max p (non p), imp p (non (non p)), max (non p) (non (non p)), imp (non (non p)) p,
    non (non (max p (non p)))]

/-- The five formulas themselves, with the variable `p₀`. -/
def fiveFormulas : Fin 5 → F :=
  ![.disj (.p 0) (neg (.p 0)), .imp (.p 0) (neg (neg (.p 0))),
    .disj (neg (.p 0)) (neg (neg (.p 0))), .imp (neg (neg (.p 0))) (.p 0),
    neg (neg (.disj (.p 0) (neg (.p 0))))]

/-- Drill `dev.logic.objects.evidence.name-the-numbers/three-values`. Exactly the formulas 1, 2 and 4
have the value `1` for each of the three values of `p`. For `p = 0` and `p = 1` all five have the value
`1`, and for `p = 1/2` one has `¬p = 0`, `¬¬p = 1` and the five values of the explanation. The third
formula (option 2) has no intuitionistic proof, and in the algebra of the open sets of the line it does
not have the value `1` for `p = {x : x > 0}`. Of the five formulas, exactly options 1 and 4 have an
intuitionistic proof. -/
theorem three_values :
    (∀ i : Fin 5, (∀ p ∈ ({0, 1 / 2, 1} : Set ℚ), five p i = 1) ↔ i = 1 ∨ i = 2 ∨ i = 4) ∧
    ((∀ i, five 0 i = 1) ∧ ∀ i, five 1 i = 1) ∧
    (non (1 / 2) = 0 ∧ non (non (1 / 2)) = 1 ∧ imp 1 (1 / 2) = 1 / 2 ∧
      five (1 / 2) = ![1 / 2, 1, 1, 1 / 2, 1]) ∧
    (¬ D ∅ (fiveFormulas 2) ∧ val (fun _ => pos) (fiveFormulas 2) ≠ (⊤ : Opens ℝ)) ∧
    ∀ i : Fin 5, D ∅ (fiveFormulas i) ↔ i = 1 ∨ i = 4 := by
  have h0 : ∀ i, five 0 i = 1 := by
    intro i; fin_cases i <;> norm_num [five, non, imp]
  have h1 : ∀ i, five 1 i = 1 := by
    intro i; fin_cases i <;> norm_num [five, non, imp]
  have hh : five (1 / 2) = ![1 / 2, 1, 1, 1 / 2, 1] := by
    funext i; fin_cases i <;> norm_num [five, non, imp]
  obtain ⟨n0, n3, n2⟩ := heyting_complete.{0}.2.2.1 0
  have d1 : D ∅ (fiveFormulas 1) :=
    .intro (.intro (.mp (.hyp (Set.mem_insert _ _)) (.hyp (by simp))))
  have d4 : D ∅ (fiveFormulas 4) := deduce (terms_have_types [] (.base 0) (.base 0)).2.2
  refine ⟨fun i => ⟨fun h => ?_, fun h p hp => ?_⟩, ⟨h0, h1⟩, ⟨?_, ?_, ?_, hh⟩, ⟨n2, ?_⟩,
    fun i => ⟨fun h => ?_, ?_⟩⟩
  · have := h (1 / 2) (by simp)
    rw [hh] at this
    fin_cases i <;> first | (norm_num at this; done) | simp
  · rcases hp with rfl | rfl | rfl
    · exact h0 i
    · rw [hh]
      rcases h with rfl | rfl | rfl <;> rfl
    · exact h1 i
  · norm_num [non, imp]
  · norm_num [non, imp]
  · norm_num [imp]
  · exact fun h => halves_ne_top ((wem_value 0).symm.trans h)
  · fin_cases i
    · exact (n0 h).elim
    · simp
    · exact (n2 h).elim
    · exact (n3 h).elim
    · simp
  · rintro (rfl | rfl)
    · exact d1
    · exact d4

/-- A set of points of the line is open if with each of its points it contains a small interval around
it. -/
def IsOpenSet (S : Set ℝ) : Prop := ∀ x ∈ S, ∃ r > 0, Set.Ioo (x - r) (x + r) ⊆ S

/-- `N` is `¬U`: the largest open set that does not meet `U`. -/
def IsNot (U N : Set ℝ) : Prop := IsGreatest {V | IsOpenSet V ∧ V ∩ U = ∅} N

/-- Drill `dev.logic.objects.evidence.name-the-numbers/not-of-an-interval`. For `U = {x : 0 < x < 1}` the
set `¬U` is `{x : x < 0 or x > 1}`, and the union is the line without `0` and `1`. In each other option
both the set and the union are wrong. Then the notes and the explanation: the set of all points outside
`U` is not open, since no interval around `0` lies in it; there is a non-empty open set that misses `U`;
`{x : x > 1}` is open and misses `U`, but is not the largest such set; every interval around `0` or
around `1` meets `U`, and `0` and `1` lie neither in `U` nor in `¬U`; the points below `0` and above
`1` have an interval that misses `U`. -/
theorem not_of_an_interval (U : Set ℝ) (hU : U = {x | 0 < x ∧ x < 1}) :
    (∃ N, IsNot U N) ∧
    (∀ N, IsNot U N →
      (N ≠ Uᶜ ∧ U ∪ N ≠ Set.univ) ∧
      (N ≠ ∅ ∧ U ∪ N ≠ U) ∧
      (N = {x | x < 0} ∪ {x | x > 1} ∧ U ∪ N = {x | x ≠ 0 ∧ x ≠ 1}) ∧
      (N ≠ {x | x > 1} ∧ U ∪ N ≠ {x | x > 0 ∧ x ≠ 1}) ∧
      (0 ∉ U ∧ 0 ∉ N) ∧ 1 ∉ U ∧ 1 ∉ N) ∧
    (¬ IsOpenSet Uᶜ ∧ (¬ ∃ r > 0, Set.Ioo (0 - r) (0 + r) ⊆ Uᶜ)) ∧
    (∃ V, IsOpenSet V ∧ V ∩ U = ∅ ∧ V.Nonempty) ∧
    (IsOpenSet {x | x > 1} ∧ {x | x > 1} ∩ U = ∅ ∧ ¬ IsNot U {x | x > 1}) ∧
    (∀ r > 0, (Set.Ioo (0 - r) (0 + r) ∩ U).Nonempty ∧ (Set.Ioo (1 - r) (1 + r) ∩ U).Nonempty) ∧
    ∀ x : ℝ, x < 0 ∨ x > 1 → ∃ r > 0, Set.Ioo (x - r) (x + r) ∩ U = ∅ := by
  subst hU
  set U : Set ℝ := {x | 0 < x ∧ x < 1} with hU
  have near : ∀ r > 0, (Set.Ioo (0 - r) (0 + r) ∩ U).Nonempty ∧
      (Set.Ioo (1 - r) (1 + r) ∩ U).Nonempty := by
    intro r hr
    have hm : 0 < min r 1 := lt_min hr one_pos
    have h1 : min r 1 ≤ r := min_le_left _ _
    have h2 : min r 1 ≤ 1 := min_le_right _ _
    exact ⟨⟨min r 1 / 2, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      ⟨1 - min r 1 / 2, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
  have out : ∀ V, IsOpenSet V → V ∩ U = ∅ → 0 ∉ V ∧ 1 ∉ V := by
    intro V hV hd
    constructor
    · intro h
      obtain ⟨r, hr, hs⟩ := hV _ h
      obtain ⟨y, hy, hyU⟩ := (near r hr).1
      exact (Set.eq_empty_iff_forall_notMem.1 hd y) ⟨hs hy, hyU⟩
    · intro h
      obtain ⟨r, hr, hs⟩ := hV _ h
      obtain ⟨y, hy, hyU⟩ := (near r hr).2
      exact (Set.eq_empty_iff_forall_notMem.1 hd y) ⟨hs hy, hyU⟩
  have oR : IsOpenSet {x | x > 1} := fun x hx =>
    ⟨x - 1, sub_pos.2 hx, fun y hy => by
      have := hy.1
      change 1 < y
      linarith⟩
  have dR : {x : ℝ | x > 1} ∩ U = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun x hx => lt_asymm hx.1 hx.2.2
  have key : IsNot U ({x | x < 0} ∪ {x | x > 1}) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro x (hx | hx)
      · exact ⟨-x, neg_pos.2 hx, fun y hy => Or.inl (by
          have := hy.2
          change y < 0
          linarith)⟩
      · obtain ⟨r, hr, h⟩ := oR x hx
        exact ⟨r, hr, fun y hy => Or.inr (h hy)⟩
    · refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro x ⟨hx | hx, h0, h1⟩
      · exact lt_asymm hx h0
      · exact lt_asymm hx h1
    · rintro V ⟨hV, hd⟩ x hx
      obtain ⟨n0, n1⟩ := out V hV hd
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hn
      refine Set.eq_empty_iff_forall_notMem.1 hd x ⟨hx, ?_, ?_⟩
      · exact lt_of_le_of_ne hn.1 fun e => n0 (e ▸ hx)
      · exact lt_of_le_of_ne hn.2 fun e => n1 (e ▸ hx)
  have uni : U ∪ ({x | x < 0} ∪ {x | x > 1}) = {x | x ≠ 0 ∧ x ≠ 1} := by
    ext x
    simp only [hU, Set.mem_union, Set.mem_ofPred_eq]
    grind
  have no0 : ¬ ∃ r > 0, Set.Ioo (0 - r) (0 + r) ⊆ Uᶜ := by
    rintro ⟨r, hr, hs⟩
    obtain ⟨y, hy, hyU⟩ := (near r hr).1
    exact hs hy hyU
  have u0 : (0 : ℝ) ∉ U := fun h => lt_irrefl _ h.1
  have u1 : (1 : ℝ) ∉ U := fun h => lt_irrefl _ h.2
  have neR : ({x | x < 0} ∪ {x | x > 1} : Set ℝ) ≠ {x | x > 1} := by
    intro h
    have : (-1 : ℝ) ∈ {x : ℝ | x > 1} := h ▸ Or.inl (by norm_num : (-1 : ℝ) < 0)
    norm_num at this
  refine ⟨⟨_, key⟩, fun N hN => ?_, ⟨fun h => no0 (h 0 u0), no0⟩,
    ⟨_, oR, dR, 2, by norm_num⟩, ⟨oR, dR, fun h => neR (key.unique h)⟩, near, ?_⟩
  · obtain rfl := hN.unique key
    obtain ⟨n0, n1⟩ := out _ hN.1.1 hN.1.2
    have m : (-1 : ℝ) ∈ ({x | x < 0} ∪ {x | x > 1} : Set ℝ) := Or.inl (by norm_num)
    refine ⟨⟨fun h => n0 (h ▸ u0), fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨rfl, uni⟩,
      ⟨neR, fun h => ?_⟩, ⟨u0, n0⟩, u1, n1⟩
    · rcases h ▸ Set.mem_univ (0 : ℝ) with h | h
      · exact u0 h
      · exact n0 h
    · rw [h] at m
      exact m
    · have : (-1 : ℝ) ∈ U := h ▸ Or.inr m
      norm_num [hU] at this
    · have : (-1 : ℝ) ∈ {x : ℝ | x > 0 ∧ x ≠ 1} := h ▸ Or.inr m
      norm_num at this
  · intro x hx
    obtain ⟨r, hr, hs⟩ := key.1.1 x hx
    exact ⟨r, hr, Set.eq_empty_iff_forall_notMem.2 fun y hy =>
      Set.eq_empty_iff_forall_notMem.1 key.1.2 y ⟨hs hy.1, hy.2⟩⟩

/-! ### What is known -/

/-- Infinitely many numbers have the property `S`: above every bound there is one. -/
def Unbounded (S : ℕ → Prop) : Prop := ∀ n, ∃ p, n ≤ p ∧ S p

/-- Only finitely many numbers have the property `S`: all of them lie below some bound. -/
def Bounded (S : ℕ → Prop) : Prop := ∃ n, ∀ p, S p → p < n

/-- What the argument uses of the prime numbers: there are infinitely many, and every one except `2`
leaves the remainder `1` or `3`. -/
def Premises (P : ℕ → Prop) : Prop := Unbounded P ∧ ∀ p, P p → p ≠ 2 → p % 4 = 1 ∨ p % 4 = 3

/-- The members of `P` with the remainder `r`. -/
def Kind (P : ℕ → Prop) (r : ℕ) : ℕ → Prop := fun p => P p ∧ p % 4 = r

/-- The argument itself: from the premises follows that not both kinds are finite. No axiom is used, so
in particular not the excluded middle. -/
theorem not_both_finite (P : ℕ → Prop) (h : Premises P) :
    ¬ (Bounded (Kind P 1) ∧ Bounded (Kind P 3)) := by
  rintro ⟨⟨a, ha⟩, b, hb⟩
  obtain ⟨p, hp, hP⟩ := h.1 (a + b + 3)
  have h3 : 3 ≤ p := Nat.le_trans (Nat.le_add_left 3 (a + b)) hp
  have hab : a + b ≤ p := Nat.le_trans (Nat.le_add_right (a + b) 3) hp
  rcases h.2 p hP (fun e => by subst e; exact Nat.not_succ_le_self 2 h3) with e | e
  · exact Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_right a b) hab) (ha p ⟨hP, e⟩)
  · exact Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_left b a) hab) (hb p ⟨hP, e⟩)

/-- "Finitely many" by a bound is the usual one. -/
theorem bounded_iff (S : ℕ → Prop) : Bounded S ↔ {p | S p}.Finite := by
  constructor
  · rintro ⟨n, h⟩
    exact (Set.finite_lt_nat n).subset h
  · intro h
    obtain ⟨n, hn⟩ := h.bddAbove
    exact ⟨n + 1, fun p hp => Nat.lt_succ_of_le (hn hp)⟩

/-- "Infinitely many" is the usual one. -/
theorem unbounded_iff (S : ℕ → Prop) : Unbounded S ↔ {p | S p}.Infinite := by
  rw [Set.Infinite, ← bounded_iff]
  simp only [Unbounded, Bounded, not_exists, not_forall, not_lt]
  exact forall_congr' fun n => exists_congr fun p => by rw [and_comm, exists_prop]

/-- Drill `dev.logic.objects.evidence.name-the-numbers/what-is-known`. The prime numbers satisfy the
premises, and for all numbers `P` that satisfy them, not both kinds are finite; so option 1 holds and
option 2 does not. The premises do not say which kind is infinite: there are `P` with `2` and `3` in
them, `3` being the first odd one, of which only the kind with the remainder `1` is infinite, and others
of which only the kind with the remainder `3` is. This excludes the options 0 and 3 as results of this
argument alone. Also from "not both", for two sentences `p` and `q`, there is no intuitionistic proof of
"not `p` or not `q`". That both kinds of prime numbers are infinite is a theorem of its own. Finite and
infinite have their usual meaning. The argument for option 1 is `not_both_finite`, which uses no axiom;
the other parts are proved in the usual mathematics. -/
theorem what_is_known :
    Premises Nat.Prime ∧
    (∀ P, Premises P → ¬ (Bounded (Kind P 1) ∧ Bounded (Kind P 3))) ∧
    (∃ P, Premises P ∧ P 2 ∧ P 3 ∧ (∀ p, P p → Odd p → 3 ≤ p) ∧
      Unbounded (Kind P 1) ∧ Bounded (Kind P 3)) ∧
    (∃ P, Premises P ∧ P 2 ∧ P 3 ∧ (∀ p, P p → Odd p → 3 ≤ p) ∧
      Bounded (Kind P 1) ∧ Unbounded (Kind P 3)) ∧
    ¬ D ∅ (.imp (neg (.conj (.p 0) (.p 1))) (.disj (neg (.p 0)) (neg (.p 1)))) ∧
    (Unbounded (Kind Nat.Prime 1) ∧ Unbounded (Kind Nat.Prime 3)) ∧
    ∀ S, (Bounded S ↔ {p | S p}.Finite) ∧ (Unbounded S ↔ {p | S p}.Infinite) := by
  refine ⟨⟨fun n => ?_, fun p hp h2 => ?_⟩, not_both_finite, ?_, ?_, which_solution.2.2.2.2.1.2,
    ⟨fun n => ?_, fun n => ?_⟩, fun S => ⟨bounded_iff S, unbounded_iff S⟩⟩
  · exact Nat.exists_infinite_primes n
  · have := hp.eq_two_or_odd
    omega
  · refine ⟨fun p => p = 2 ∨ p = 3 ∨ (p % 4 = 1 ∧ 3 ≤ p),
      ⟨fun n => ⟨4 * n + 5, by omega, by omega⟩, by omega⟩, by omega, by omega, ?_,
      fun n => ⟨4 * n + 5, by omega, by omega, by omega⟩, 4, ?_⟩
    · rintro p hp ⟨k, rfl⟩
      omega
    · rintro p ⟨hp, h⟩
      omega
  · refine ⟨fun p => p = 2 ∨ p % 4 = 3,
      ⟨fun n => ⟨4 * n + 3, by omega, by omega⟩, by omega⟩, by omega, by omega, ?_,
      ⟨0, ?_⟩, fun n => ⟨4 * n + 3, by omega, by omega, by omega⟩⟩
    · rintro p hp ⟨k, rfl⟩
      omega
    · rintro p ⟨hp, h⟩
      omega
  · obtain ⟨p, hn, hp, h⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 4) (a := 1) isUnit_one n
    refine ⟨p, hn.le, hp, ?_⟩
    exact (ZMod.natCast_eq_natCast_iff' p 1 4).1 (by exact_mod_cast h)
  · obtain ⟨p, hn, hp, h⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 4) (a := 3)
      (by decide) n
    refine ⟨p, hn.le, hp, ?_⟩
    exact (ZMod.natCast_eq_natCast_iff' p 3 4).1 (by exact_mod_cast h)

end Arche.Drills.Items.NameTheNumbers
