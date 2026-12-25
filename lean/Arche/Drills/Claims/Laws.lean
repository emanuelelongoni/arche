import Mathlib.Algebra.Free
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Congruence.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/laws.yaml` assert. -/

namespace Arche.Drills.Claims.Laws

/-! ### Sixteen gates -/

section Gates

/-- A kind of gate with two wires leading in. -/
abbrev Kind := Bool → Bool → Bool

/-- A machine with `n` switches and one lamp. -/
abbrev Machine (n : ℕ) := (Fin n → Bool) → Bool

/-- The machines with `n` switches that can be built from the kinds in `K`. The lamp may be wired
directly to a switch, and a gate may be fed from machines that are already built. -/
inductive Built (K : Set Kind) (n : ℕ) : Machine n → Prop
  | switch (i : Fin n) : Built K n fun x => x i
  | gate {g : Kind} {p q : Machine n} : g ∈ K → Built K n p → Built K n q →
      Built K n fun x => g (p x) (q x)

/-- The kinds in `K` are enough for every machine with at least one switch. -/
def Enough (K : Set Kind) : Prop := ∀ n, 0 < n → ∀ f : Machine n, Built K n f

/-- "Not both". -/
def notBoth : Kind := fun x y => !(x && y)

/-- "Neither". -/
def neither : Kind := fun x y => !(x || y)

/-- The five properties of the note, for any number of wires: the lamp is off if all switches are off. -/
def KeepsOff {n : ℕ} (f : Machine n) : Prop := f (fun _ => false) = false
/-- The lamp is on if all switches are on. -/
def KeepsOn {n : ℕ} (f : Machine n) : Prop := f (fun _ => true) = true
/-- Turning on a switch never turns the lamp off. -/
def Rising {n : ℕ} (f : Machine n) : Prop :=
  ∀ x i, f x = true → f (Function.update x i true) = true
/-- Changing all switches at once always changes the lamp. -/
def Reversing {n : ℕ} (f : Machine n) : Prop := ∀ x, f (fun i => !x i) = !f x
/-- Each switch either always changes the lamp or never does. -/
def AllOrNever {n : ℕ} (f : Machine n) : Prop :=
  ∀ i, (∀ x, f (Function.update x i (!x i)) = !f x) ∨ (∀ x, f (Function.update x i (!x i)) = f x)

/-- A kind of gate as a machine with two switches. -/
def single (g : Kind) : Machine 2 := fun x => g (x 0) (x 1)

/-- Assignment `sixteen-gates`, question: there are 16 kinds. -/
theorem sixteen_kinds : Fintype.card Kind = 16 := by decide

/-- Assignment `sixteen-gates`, question: there are 16 machines with two switches. -/
theorem sixteen_machines : Fintype.card (Machine 2) = 16 := by simp [Machine]

lemma keepsOff_single (g : Kind) : KeepsOff (single g) ↔ g false false = false := Iff.rfl
lemma keepsOn_single (g : Kind) : KeepsOn (single g) ↔ g true true = true := Iff.rfl

lemma rising_single (g : Kind) : Rising (single g) ↔
    ∀ a b, g a b = true → g true b = true ∧ g a true = true := by
  constructor
  · intro h a b hg
    exact ⟨by simpa [single] using h ![a, b] 0 hg, by simpa [single] using h ![a, b] 1 hg⟩
  · intro h x i hx
    fin_cases i
    · simpa [single] using (h _ _ hx).1
    · simpa [single] using (h _ _ hx).2

lemma reversing_single (g : Kind) : Reversing (single g) ↔ ∀ a b, g (!a) (!b) = !g a b :=
  ⟨fun h a b => by simpa [single] using h ![a, b], fun h x => h _ _⟩

lemma allOrNever_single (g : Kind) : AllOrNever (single g) ↔
    ((∀ a b, g (!a) b = !g a b) ∨ ∀ a b, g (!a) b = g a b) ∧
    ((∀ a b, g a (!b) = !g a b) ∨ ∀ a b, g a (!b) = g a b) := by
  constructor
  · intro h
    refine ⟨(h 0).imp ?_ ?_, (h 1).imp ?_ ?_⟩ <;>
      exact fun h a b => by simpa [single] using h ![a, b]
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · exact h0.imp (fun h x => by simpa [single] using h (x 0) (x 1))
        (fun h x => by simpa [single] using h (x 0) (x 1))
    · exact h1.imp (fun h x => by simpa [single] using h (x 0) (x 1))
        (fun h x => by simpa [single] using h (x 0) (x 1))

/-- Assignment `sixteen-gates`, note, last sentence: a kind with the fourth property has the fifth. -/
theorem reversing_allOrNever (g : Kind) (h : Reversing (single g)) : AllOrNever (single g) := by
  rw [reversing_single] at h
  rw [allOrNever_single]
  revert g
  decide

variable {K : Set Kind} {n : ℕ}

/-- Assignment `sixteen-gates`, part 3 and note: each of the five properties belongs to a lamp wired
directly to a switch, and connecting does not destroy it. So it passes from the kinds of a choice to
everything built from them. -/
theorem properties_kept {f : Machine n} (hf : Built K n f) :
    ((∀ g ∈ K, KeepsOff (single g)) → KeepsOff f) ∧
    ((∀ g ∈ K, KeepsOn (single g)) → KeepsOn f) ∧
    ((∀ g ∈ K, Rising (single g)) → Rising f) ∧
    ((∀ g ∈ K, Reversing (single g)) → Reversing f) ∧
    ((∀ g ∈ K, AllOrNever (single g)) → AllOrNever f) := by
  induction hf with
  | switch i =>
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ x j h => ?_, fun _ _ => rfl, fun _ j => ?_⟩
    · by_cases e : i = j
      · subst e; simp
      · simpa [Function.update_of_ne e] using h
    · by_cases e : i = j
      · subst e; left; simp
      · right; intro x; simp [Function.update_of_ne e]
  | @gate g p q hg _ _ hp hq =>
    refine ⟨fun h => ?_, fun h => ?_, fun h x i hx => ?_, fun h x => ?_, fun h i => ?_⟩
    · have a := hp.1 h
      have b := hq.1 h
      have c := h g hg
      simp only [KeepsOff] at a b ⊢
      rw [a, b]; exact c
    · have a := hp.2.1 h
      have b := hq.2.1 h
      have c := h g hg
      simp only [KeepsOn] at a b ⊢
      rw [a, b]; exact c
    · have a := hp.2.2.1 h x i
      have b := hq.2.2.1 h x i
      have c := (rising_single g).1 (h g hg)
      change g (p x) (q x) = true at hx
      change g (p _) (q _) = true
      revert a b hx
      generalize p x = u, q x = v, p (Function.update x i true) = u',
        q (Function.update x i true) = v'
      intro a b hx
      have c1 := c u v hx
      have c2 := c u true c1.2
      cases u <;> cases v <;> cases u' <;> cases v' <;> simp_all
    · have a := hp.2.2.2.1 h x
      have b := hq.2.2.2.1 h x
      change g (p _) (q _) = !g (p x) (q x)
      rw [a, b]
      exact (reversing_single g).1 (h g hg) _ _
    · have c := (allOrNever_single g).1 (h g hg)
      have e : ∀ a b, g (!a) (!b) = g a b ∨ g (!a) (!b) = !g a b := fun a b => by
        cases g (!a) (!b) <;> cases g a b <;> simp
      rcases hp.2.2.2.2 h i with a | a <;> rcases hq.2.2.2.2 h i with b | b <;>
        rcases c.1 with c1 | c1 <;> rcases c.2 with c2 | c2 <;> simp [a, b, c1, c2]

lemma exists_machine (P : Machine 2 → Prop) (g : Kind) (h : ¬ P (single g))
    (hP : ∀ f, Built K 2 f → P f) : ¬ Enough K :=
  fun hK => h (hP _ (hK 2 (by norm_num) _))

/-- From "not" and "and" every machine with at least one switch is built. -/
lemma enough_of_not_and (hn : ∀ {n} {f : Machine n}, Built K n f → Built K n fun x => !f x)
    (ha : ∀ {n} {f g : Machine n}, Built K n f → Built K n g → Built K n fun x => f x && g x) :
    Enough K := by
  intro n pos f
  have ho : ∀ {f g : Machine n}, Built K n f → Built K n g → Built K n fun x => f x || g x := by
    intro f g hf hg
    simpa using hn (ha (hn hf) (hn hg))
  have hF : Built K n fun _ => false := by
    simpa using ha (.switch ⟨0, pos⟩) (hn (.switch ⟨0, pos⟩))
  have hT : Built K n fun _ => true := by simpa using hn hF
  have pt : ∀ (a : Fin n → Bool) (s : Finset (Fin n)),
      Built K n fun x => decide (∀ i ∈ s, x i = a i) := by
    intro a s
    induction s using Finset.induction with
    | empty => simpa using hT
    | insert i s _ ih =>
      have h1 : Built K n fun x => decide (x i = a i) := by
        cases h : a i
        · simpa using hn (.switch i)
        · simpa using Built.switch i
      simpa [Bool.decide_and] using ha h1 ih
  have all : ∀ s : Finset (Fin n → Bool), Built K n fun x => decide (x ∈ s) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using hF
    | insert a s _ ih =>
      have h1 := pt a Finset.univ
      have h2 : (fun x : Fin n → Bool => decide (∀ i ∈ Finset.univ, x i = a i)) =
          fun x => decide (x = a) := by
        funext x; simp [funext_iff]
      rw [h2] at h1
      simpa [Bool.decide_or] using ho h1 ih
  simpa using all (Finset.univ.filter fun x => f x = true)

/-- Assignment `sixteen-gates`, note, last two sentences: for the sixteen kinds four properties are
enough. A choice of kinds builds everything exactly if none of the first, second, third and fifth
property belongs to all its kinds. -/
theorem four_enough (K : Set Kind) : Enough K ↔
    (∃ g ∈ K, ¬ KeepsOff (single g)) ∧ (∃ g ∈ K, ¬ KeepsOn (single g)) ∧
    (∃ g ∈ K, ¬ Rising (single g)) ∧ (∃ g ∈ K, ¬ AllOrNever (single g)) := by
  constructor
  · intro hK
    refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra! h
    · exact exists_machine KeepsOff notBoth (by simp [keepsOff_single, notBoth])
        (fun f hf => (properties_kept hf).1 h) hK
    · exact exists_machine KeepsOn notBoth (by simp [keepsOn_single, notBoth])
        (fun f hf => (properties_kept hf).2.1 h) hK
    · exact exists_machine Rising notBoth (by rw [rising_single]; decide)
        (fun f hf => (properties_kept hf).2.2.1 h) hK
    · exact exists_machine AllOrNever notBoth (by rw [allOrNever_single]; decide)
        (fun f hf => (properties_kept hf).2.2.2.2 h) hK
  · rintro ⟨⟨g0, k0, h0⟩, ⟨g1, k1, h1⟩, ⟨g2, k2, h2⟩, ⟨g3, k3, h3⟩⟩
    rw [keepsOff_single] at h0
    rw [keepsOn_single] at h1
    rw [rising_single] at h2
    rw [allOrNever_single] at h3
    have hn : ∀ {n} {f : Machine n}, Built K n f → Built K n fun x => !f x := by
      intro n f hf
      have b0 := Built.gate k0 hf hf
      have b1 := Built.gate k1 hf hf
      by_cases c0 : g0 true true = false
      · convert b0 using 2 with x
        cases f x <;> simp_all
      by_cases c1 : g1 false false = true
      · convert b1 using 2 with x
        cases f x <;> simp_all
      have T : Built K n fun _ => true := by
        convert b0 using 2 with x
        cases f x <;> simp_all
      have F : Built K n fun _ => false := by
        convert b1 using 2 with x
        cases f x <;> simp_all
      have key : ∀ g : Kind, ¬ (∀ a b, g a b = true → g true b = true ∧ g a true = true) →
          ∃ c, (∀ y, g c y = !y) ∨ ∀ y, g y c = !y := by decide
      obtain ⟨c, hc⟩ := key g2 h2
      have C : Built K n fun _ => c := by cases c <;> assumption
      rcases hc with hc | hc
      · simpa [hc] using Built.gate k2 C hf
      · simpa [hc] using Built.gate k2 hf C
    refine enough_of_not_and hn ?_
    intro n p q hp hq
    have key : ∀ g : Kind, ¬ (((∀ a b, g (!a) b = !g a b) ∨ ∀ a b, g (!a) b = g a b) ∧
        ((∀ a b, g a (!b) = !g a b) ∨ ∀ a b, g a (!b) = g a b)) →
        ∃ a b c, ∀ x y, (x && y) = (c ^^ g (a ^^ x) (b ^^ y)) := by decide
    obtain ⟨a, b, c, h⟩ := key g3 h3
    have X : ∀ (c : Bool) {f : Machine n}, Built K n f → Built K n fun x => c ^^ f x := by
      intro c f hf
      cases c
      · simpa using hf
      · simpa using hn hf
    simp only [h]
    exact X c (.gate k3 (X a hp) (X b hq))

/-- Assignment `sixteen-gates`, part 2: exactly two kinds are enough, each for itself, to build every
machine with at least one switch, namely "not both" and "neither". -/
theorem alone_enough (g : Kind) : Enough {g} ↔ g = notBoth ∨ g = neither := by
  rw [four_enough]
  simp only [Set.mem_singleton_iff, exists_eq_left, keepsOff_single, keepsOn_single,
    rising_single, allOrNever_single]
  revert g
  decide

/-- Assignment `sixteen-gates`, part 2, for two switches only: "not both" and "neither" build all 16
machines, and no other kind builds them all. -/
theorem two_switches (g : Kind) : (∀ f, Built {g} 2 f) ↔ g = notBoth ∨ g = neither := by
  refine ⟨fun h => ?_, fun h => (alone_enough g).2 h 2 (by norm_num)⟩
  have b := h (single notBoth)
  have p := properties_kept b
  simp only [Set.mem_singleton_iff, forall_eq] at p
  have a1 := mt p.1 (by simp [keepsOff_single, notBoth])
  have a2 := mt p.2.1 (by simp [keepsOn_single, notBoth])
  have a3 := mt p.2.2.1 (by rw [rising_single]; decide)
  have a5 := mt p.2.2.2.2 (by rw [allOrNever_single]; decide)
  rw [← alone_enough, four_enough]
  simpa using ⟨a1, a2, a3, a5⟩

/-- "Exactly two": the two kinds are different. -/
theorem two_kinds : notBoth ≠ neither := by decide

end Gates

/-! ### Where repeating changes nothing -/

section Repeating

/-- Words with at least one letter from `α`. Two words are the same if this follows from `xx = x`. -/
def same (α : Type) : Con (FreeSemigroup α) := conGen fun u v => u = v * v

variable {α : Type}

lemma same_sq (x : FreeSemigroup α) : same α (x * x) x := ConGen.Rel.of _ _ rfl

/-- What the law does not change: the value of a word in an algebra with `xx = x`. -/
theorem same_value {S : Type} [Semigroup S] (idem : ∀ s : S, s * s = s) (f : α → S)
    {u v : FreeSemigroup α} (h : same α u v) : FreeSemigroup.lift f u = FreeSemigroup.lift f v := by
  induction h with
  | of x y h => rw [h, map_mul, idem]
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | mul _ _ h1 h2 => rw [map_mul, map_mul, h1, h2]

/-- First letter, last letter, and which letters occur: an algebra with `xx = x`. -/
structure Ends (α : Type) where
  first : α
  last : α
  letters : α → Bool

instance : Semigroup (Ends α) where
  mul u v := ⟨u.first, v.last, fun x => u.letters x || v.letters x⟩
  mul_assoc u v w := by
    change Ends.mk _ _ _ = Ends.mk _ _ _
    congr 1; funext x; exact Bool.or_assoc _ _ _

lemma Ends.idem (u : Ends α) : u * u = u := by
  change Ends.mk _ _ _ = _
  simp

/-- An algebra with `xx = x` that sees which of two letters comes first; `none` is neutral. -/
structure Lead where
  val : Option Bool
deriving DecidableEq

instance : Semigroup Lead where
  mul u v := ⟨u.val.or v.val⟩
  mul_assoc u v w := by
    change Lead.mk _ = Lead.mk _
    simp [HMul.hMul, Option.or_assoc]

lemma Lead.idem (u : Lead) : u * u = u := by
  change Lead.mk _ = _
  simp

/-- The letter as a word. -/
abbrev l (x : α) : FreeSemigroup α := FreeSemigroup.of x

/-- Assignment `repeating-changes-nothing`, question: `abab = ab` and `aab = ab`, for any letters. -/
theorem examples_same (a b : α) :
    same α (l a * l b * l a * l b) (l a * l b) ∧ same α (l a * l a * l b) (l a * l b) := by
  constructor
  · simpa [mul_assoc] using same_sq (l a * l b)
  · exact (same α).mul (same_sq _) ((same α).refl _)

/-- Assignment `repeating-changes-nothing`, question: `ab` and `ba` are different. -/
theorem ab_ne_ba (a b : α) (h : a ≠ b) : ¬ same α (l a * l b) (l b * l a) := by
  classical
  exact fun hs => h (congrArg Ends.first (same_value Ends.idem
    (fun a : α => (⟨a, a, fun x => decide (x = a)⟩ : Ends α)) hs))

/-- Assignment `repeating-changes-nothing`, part 2: `abcab` is not `ab`. -/
theorem abcab (a b c : α) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ same α (l a * l b * l c * l a * l b) (l a * l b) := by
  classical
  intro hs
  have := congrFun (congrArg Ends.letters (same_value Ends.idem
    (fun a : α => (⟨a, a, fun x => decide (x = a)⟩ : Ends α)) hs)) c
  have e : (((((decide (c = a) || decide (c = b)) || decide (c = c)) || decide (c = a)) ||
      decide (c = b)) = (decide (c = a) || decide (c = b))) := this
  simp [hac.symm, hbc.symm] at e

/-- Assignment `repeating-changes-nothing`, part 2: `abcacb` is not `acb`. -/
theorem abcacb (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ same α (l a * l b * l c * l a * l c * l b) (l a * l c * l b) := by
  classical
  intro hs
  have := same_value Lead.idem
    (fun x : α => (⟨if x = a then none else some (decide (x = b))⟩ : Lead)) hs
  simp only [map_mul, FreeSemigroup.lift_of, hab.symm, hac.symm, hbc.symm, ite_true, ite_false,
    decide_true, decide_false] at this
  revert this
  decide

/-- Assignment `repeating-changes-nothing`, part 2: `abcbabc` is `abc`. -/
theorem abcbabc (a b c : α) :
    same α (l a * l b * l c * l b * l a * l b * l c) (l a * l b * l c) := by
  have h : ∀ (Q : Type) [Semigroup Q] (_ : ∀ q : Q, q * q = q) (a b c : Q),
      a * b * c * b * a * b * c = a * b * c := by
    intro Q _ i a b c
    calc a * b * c * b * a * b * c = (a * b) * (a * b) * c * b * a * b * c := by rw [i (a * b)]
      _ = a * ((b * a * b * c) * (b * a * b * c)) := by simp only [mul_assoc]
      _ = (a * b) * (a * b) * c := by rw [i]; simp only [mul_assoc]
      _ = a * b * c := by rw [i]
  have i : ∀ q : (same α).Quotient, q * q = q := by
    intro q
    induction q using Con.induction_on with
    | H x => exact (Con.eq _).2 (same_sq x)
  exact (Con.eq _).1 (h (same α).Quotient i (l a : FreeSemigroup α) (l b : FreeSemigroup α)
    (l c : FreeSemigroup α))

/-- The six words `a`, `b`, `ab`, `ba`, `aba`, `bab`, with `a = false` and `b = true`. -/
def six : Fin 6 → FreeSemigroup Bool :=
  ![l false, l true, l false * l true, l true * l false, l false * l true * l false,
    l true * l false * l true]

/-- Assignment `repeating-changes-nothing`, part 1: the six words are really different. -/
theorem six_different (i j : Fin 6) (h : same Bool (six i) (six j)) : i = j := by
  have h1 := same_value Ends.idem
    (fun a : Bool => (⟨a, a, fun x => decide (x = a)⟩ : Ends Bool)) h
  have e : ∀ u v : Ends Bool, u = v → u.first = v.first ∧ u.last = v.last ∧
      u.letters false = v.letters false ∧ u.letters true = v.letters true := by
    rintro u _ rfl; simp
  have h2 := e _ _ h1
  revert h2
  clear h h1 e
  revert i j
  decide

/-- Assignment `repeating-changes-nothing`, part 1: every word in two letters is one of the six. -/
theorem six_all (w : FreeSemigroup Bool) : ∃ i, same Bool w (six i) := by
  have ab := same_sq (l false * l true)
  have ba := same_sq (l true * l false)
  have step : ∀ x : Bool, ∀ i, ∃ j, same Bool (l x * six i) (six j) := by
    have r := (same Bool).refl
    have m : ∀ (x : Bool) (w : FreeSemigroup Bool), same Bool (l x * (l x * w)) (l x * w) := by
      intro x w
      rw [← mul_assoc]
      exact (same Bool).mul (same_sq _) (r _)
    intro x i
    cases x <;> fin_cases i
    · exact ⟨0, same_sq _⟩
    · exact ⟨2, r _⟩
    · exact ⟨2, m _ _⟩
    · exact ⟨4, r _⟩
    · exact ⟨4, by simpa [six, mul_assoc] using m false (l true * l false)⟩
    · exact ⟨2, by simpa [six, mul_assoc] using ab⟩
    · exact ⟨3, r _⟩
    · exact ⟨1, same_sq _⟩
    · exact ⟨5, r _⟩
    · exact ⟨3, m _ _⟩
    · exact ⟨3, by simpa [six, mul_assoc] using ba⟩
    · exact ⟨5, by simpa [six, mul_assoc] using m true (l false * l true)⟩
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => cases x; exacts [⟨0, (same Bool).refl _⟩, ⟨1, (same Bool).refl _⟩]
  | ih2 x w _ ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := step x i
    exact ⟨j, (same Bool).trans ((same Bool).mul ((same Bool).refl _) hi) hj⟩

/-- Assignment `repeating-changes-nothing`, note: with two letters there are 6 different words. -/
theorem two_letters : Nat.card (same Bool).Quotient = 6 := by
  have b : Function.Bijective fun i : Fin 6 => (six i : (same Bool).Quotient) := by
    constructor
    · exact fun i j h => six_different i j ((Con.eq _).1 h)
    · intro q
      induction q using Con.induction_on with
      | H w =>
        obtain ⟨i, hi⟩ := six_all w
        exact ⟨i, ((Con.eq _).2 hi).symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ b)]
  simp

/-- Assignment `repeating-changes-nothing`, note: the numbers fit the quoted rule. If `c 1 = 1` and
`c k = k² (c (k - 1))²`, then the sums over the sets of letters are 6 and 159. That `c` counts the
words is not shown here. -/
theorem numbers_fit (c : ℕ → ℕ) (h1 : c 1 = 1) (h : ∀ k, 2 ≤ k → c k = k ^ 2 * c (k - 1) ^ 2) :
    2 * c 1 + c 2 = 6 ∧ 3 * c 1 + 3 * c 2 + c 3 = 159 := by
  have h2 := h 2 le_rfl
  have h3 := h 3 (by norm_num)
  norm_num [h1] at h2 h3
  norm_num [h2] at h3
  omega

end Repeating

/-! ### Subtraction alone -/

section Subtraction

/-- Assignment `only-subtraction`, part 1: `0`, `-y` and `x + y` with subtractions only. -/
theorem got_back {G : Type*} [AddCommGroup G] (x y : G) :
    x - x = 0 ∧ (x - x) - y = -y ∧ x - ((y - y) - y) = x + y := by
  refine ⟨?_, ?_, ?_⟩ <;> abel

/-- Assignment `only-subtraction`, note: the single law holds in every commutative group. -/
theorem single_law {G : Type*} [AddCommGroup G] (x y z : G) : x - (y - (z - (x - y))) = z := by
  abel

/-- Assignment `only-subtraction`, note: the single law is enough. If it holds for an operation `s` on
a set with at least one element, then `s` is the subtraction of a commutative group. -/
theorem single_law_enough {A : Type*} [Nonempty A] (s : A → A → A)
    (T : ∀ x y z, s x (s y (s z (s x y))) = z) :
    ∃ _ : AddCommGroup A, ∀ x y : A, x - y = s x y := by
  have twice : ∀ x y, s x (s x y) = y := by grind
  have swap : ∀ x y z, s x (s y z) = s z (s y x) := by
    intro x y z
    rw [← twice z (s x (s y z)), ← twice y (s z (s x (s y z))), T]
  have right : ∀ x y, s y (s x x) = y := fun x y => by rw [swap, twice]
  have self : ∀ x y, s x x = s y y := fun x y => by
    have h := twice y (s x x)
    rw [right] at h
    exact h.symm
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨o, ho⟩ : ∃ o, o = s a a := ⟨_, rfl⟩
  have so : ∀ x, s x o = x := fun x => by rw [ho, right]
  have ss : ∀ x, s x x = o := fun x => by rw [ho]; exact self _ _
  have comm : ∀ x y, s x (s o y) = s y (s o x) := fun x y => swap x o y
  have turn : ∀ x y, s o (s x y) = s y x := fun x y => by rw [swap, so]
  have move : ∀ x y z, s z (s o (s y (s o x))) = s y (s o (s z (s o x))) := fun x y z => by
    rw [turn, turn, swap]
  let _ : Zero A := ⟨o⟩
  let _ : Add A := ⟨fun x y => s x (s o y)⟩
  let _ : Neg A := ⟨fun x => s o x⟩
  refine ⟨
    { add := fun x y => s x (s o y)
      add_assoc := fun x y z => ?_
      zero := o
      zero_add := fun x => ?_
      add_zero := fun x => ?_
      nsmul := nsmulRec
      neg := fun x => s o x
      sub := s
      sub_eq_add_neg := fun x y => ?_
      zsmul := zsmulRec
      neg_add_cancel := fun x => ?_
      add_comm := comm }, fun _ _ => rfl⟩
  · change s (s x (s o y)) (s o z) = s x (s o (s y (s o z)))
    rw [comm (s x (s o y)) z, move y x z, comm z y]
  · change s o (s o x) = x
    exact twice _ _
  · change s x (s o o) = x
    rw [ss, so]
  · change s x y = s x (s o (s o y))
    rw [twice]
  · change s (s o x) (s o x) = o
    exact ss _

end Subtraction

end Arche.Drills.Claims.Laws
