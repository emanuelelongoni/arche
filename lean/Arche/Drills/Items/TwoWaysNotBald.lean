import Arche.Developments.TwoWaysNotBald.Claim3
import Arche.Developments.TwoWaysNotBald.Claim4
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace Arche.Drills.Items.TwoWaysNotBald

/-!
Certificates for the drills of `library/drills/dev.phil.absent.denial.two-ways-not-bald.yaml`.

`The F G` is "exactly one element is `F`, and it is `G`", `Narrow F G` is "exactly one element is `F`,
and it is not `G`", and `Wide F G` is "it is not so that exactly one element is `F` and that it is `G`".
They are defined in `Arche.Lessons.Descriptions`.
-/

open Arche.Lessons.Descriptions
open Arche.Developments.TwoWaysNotBald.Claim4 (not_exactlyOne_iff)

/-! ### Which are true? -/

/-- The integer `x` is a prime number: one of `2, 3, 5, 7, …`. -/
def IsPrimeNumber (x : ℤ) : Prop := ∃ p : ℕ, p.Prime ∧ (p : ℤ) = x

/-- The integer `x` is the smallest one greater than `0`. -/
def SmallestPositive (x : ℤ) : Prop := 0 < x ∧ ∀ y : ℤ, 0 < y → x ≤ y

/-- Drill `dev.phil.absent.denial.two-ways-not-bald/which-are-true`. In the integers the first and the
third sentence are true, the second and the fourth are false. The conjuncts after the four sentences are
the reasons that the explanation gives. -/
theorem which_are_true :
    (The (fun x => IsPrimeNumber x ∧ Even x) (fun x => x < 3) ∧
      ¬ The (fun x : ℤ => x * x = 9) (fun x => Odd x) ∧
      The SmallestPositive (fun x => Odd x) ∧
      ¬ The (fun x => IsPrimeNumber x ∧ 24 < x ∧ x < 28) (fun x => Odd x)) ∧
    (∀ x, IsPrimeNumber x ∧ Even x ↔ x = 2) ∧
    ((∀ x : ℤ, x * x = 9 ↔ x = 3 ∨ x = -3) ∧ (3 : ℤ) ≠ -3 ∧ Odd (3 : ℤ) ∧ Odd (-3 : ℤ)) ∧
    (∀ x, SmallestPositive x ↔ x = 1) ∧
    (∀ x : ℤ, 24 < x ∧ x < 28 ↔ x = 25 ∨ x = 26 ∨ x = 27) ∧
    ¬ IsPrimeNumber 25 ∧ ¬ IsPrimeNumber 26 ∧ ¬ IsPrimeNumber 27 := by
  have h1 : ∀ x, IsPrimeNumber x ∧ Even x ↔ x = 2 := by
    intro x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, he⟩
      have : p = 2 := hp.even_iff.1 (by exact_mod_cast he)
      exact_mod_cast this
    · rintro rfl
      exact ⟨⟨2, Nat.prime_two, rfl⟩, by decide⟩
  have h2 : ∀ x : ℤ, x * x = 9 ↔ x = 3 ∨ x = -3 := by
    intro x
    rw [← mul_self_eq_mul_self_iff]
    norm_num
  have h3 : ∀ x, SmallestPositive x ↔ x = 1 := by
    intro x
    constructor
    · rintro ⟨h, h'⟩
      have := h' 1 one_pos
      omega
    · rintro rfl
      exact ⟨one_pos, fun y hy => hy⟩
  have h4 : ∀ x : ℤ, 24 < x ∧ x < 28 ↔ x = 25 ∨ x = 26 ∨ x = 27 := fun x => by omega
  have np : ∀ n : ℕ, ¬ n.Prime → ¬ IsPrimeNumber n := by
    rintro n hn ⟨p, hp, h⟩
    exact hn (Int.natCast_inj.1 h ▸ hp)
  have n25 : ¬ IsPrimeNumber 25 := np 25 (by norm_num)
  have n26 : ¬ IsPrimeNumber 26 := np 26 (by norm_num)
  have n27 : ¬ IsPrimeNumber 27 := np 27 (by norm_num)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, h1, ⟨h2, by decide, by decide, by decide⟩, h3, h4, n25, n26, n27⟩
  · exact ⟨2, (h1 2).2 rfl, fun y => (h1 y).1, by norm_num⟩
  · exact fun h => not_exactlyOne_of_two (F := fun x : ℤ => x * x = 9) (x := 3) (y := -3)
      (by norm_num) (by norm_num) (by decide) h.exactlyOne
  · exact ⟨1, (h3 1).2 rfl, fun y => (h3 y).1, by decide⟩
  · rintro ⟨x, ⟨hp, hx⟩, -⟩
    rcases (h4 x).1 hx with rfl | rfl | rfl
    · exact n25 hp
    · exact n26 hp
    · exact n27 hp

/-! ### Three lamps -/

/-- The three states of a lamp. -/
inductive Lamp : Type
  | off
  | red
  | green
  deriving DecidableEq, Fintype

section Decide

variable {M : Type*} [Fintype M] [DecidableEq M] (F G : M → Prop) [DecidablePred F] [DecidablePred G]

/-- On a finite set one can go through all cases for "the `F` is `G`". -/
instance : Decidable (The F G) := by unfold The; infer_instance

/-- The same for the narrow denial. -/
instance : Decidable (Narrow F G) := by unfold Narrow; infer_instance

/-- The same for the wide denial. -/
instance : Decidable (Wide F G) := by unfold Wide; infer_instance

end Decide

set_option maxRecDepth 4000 in
/-- Drill `dev.phil.absent.denial.two-ways-not-bald/three-lamps`. A state of the row is a map from the
three places to the states of a lamp, and there are `3 * 3 * 3 = 27`. The three sentences are true in
`3`, `3` and `27 - 3 = 24` states. The first is true where one lamp is green and the others are off, the
second where one is red and the others are off, and the third exactly where the first is false. -/
theorem three_lamps :
    (Fintype.card (Fin 3 → Lamp) = 27 ∧ 3 * 3 * 3 = 27 ∧ 27 - 3 = 24) ∧
    (Finset.univ.filter fun s : Fin 3 → Lamp => The (fun i => s i ≠ .off) fun i => s i = .green).card
      = 3 ∧
    (Finset.univ.filter fun s : Fin 3 → Lamp =>
      Narrow (fun i => s i ≠ .off) fun i => s i = .green).card = 3 ∧
    (Finset.univ.filter fun s : Fin 3 → Lamp =>
      Wide (fun i => s i ≠ .off) fun i => s i = .green).card = 24 ∧
    ∀ s : Fin 3 → Lamp,
      (The (fun i => s i ≠ .off) (fun i => s i = .green) ↔
        ∃ i, s i = .green ∧ ∀ j, j ≠ i → s j = .off) ∧
      (Narrow (fun i => s i ≠ .off) (fun i => s i = .green) ↔
        ∃ i, s i = .red ∧ ∀ j, j ≠ i → s j = .off) ∧
      (Wide (fun i => s i ≠ .off) (fun i => s i = .green) ↔
        ¬ The (fun i => s i ≠ .off) fun i => s i = .green) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ### What follows? -/

/-- Drill `dev.phil.absent.denial.two-ways-not-bald/what-follows`. For all properties of the elements of
any set, what is known (the narrow denial is false and the wide one is true) holds if and only if no
element is `F` or at least two are, so the third option follows and nothing more does. The first option
is even excluded. The second and the fourth do not follow: there are cases in which the same is known and
the option is false. What is known can hold with no `F` and with several, and if no element is `F` it
holds for every `G`. -/
theorem what_follows.{u} :
    (∀ (M : Type u) (F G : M → Prop),
      (¬ Narrow F G ∧ Wide F G ↔ (∀ x, ¬ F x) ∨ ∃ x y, F x ∧ F y ∧ x ≠ y) ∧
      (¬ Narrow F G ∧ Wide F G → ¬ The F G) ∧
      ((∀ x, ¬ F x) → ¬ Narrow F G ∧ Wide F G)) ∧
    (∃ F G : Bool → Prop, (¬ Narrow F G ∧ Wide F G) ∧ ¬ ∀ x, ¬ F x) ∧
    (∃ F G : Bool → Prop, (¬ Narrow F G ∧ Wide F G) ∧ (∀ x, ¬ F x) ∧ ¬ ∀ x, ¬ G x) := by
  have key : ∀ (M : Type u) (F G : M → Prop),
      (¬ Narrow F G ∧ Wide F G ↔ (∀ x, ¬ F x) ∨ ∃ x y, F x ∧ F y ∧ x ≠ y) := by
    intro M F G
    rw [← not_exactlyOne_iff, ← (denials F G).2.2.2.2.2, not_or, and_comm]
    exact Iff.rfl
  refine ⟨fun M F G => ⟨key M F G, fun h => h.2, fun h => (key M F G).2 (.inl h)⟩,
    ⟨fun _ => True, fun _ => True, ?_, fun h => h true trivial⟩,
    ⟨fun _ => False, fun _ => True, ?_, fun _ => id, fun h => h true trivial⟩⟩
  · constructor
    · rintro ⟨x, -, -, h⟩
      exact h trivial
    · rintro ⟨x, -, h, -⟩
      exact absurd ((h true trivial).trans (h false trivial).symm) (by decide)
  · exact ⟨fun ⟨_, h, _⟩ => h, fun ⟨_, h, _⟩ => h⟩

/-! ### The false step -/

/-- The sentence `S` of the drill: exactly one real number `x` has the square `a`, and `x < 10`. -/
def S (a : ℝ) : Prop := The (fun x : ℝ => x ^ 2 = a) fun x => x < 10

/-- What the third line concludes: exactly one real number has the square `a`, and it is not smaller
than `10`. -/
def T (a : ℝ) : Prop := Narrow (fun x : ℝ => x ^ 2 = a) fun x => x < 10

/-- Drill `dev.phil.absent.denial.two-ways-not-bald/false-step`. The second line holds for every `a`.
The third line, "if `S` is false, then `T`", does not follow: it is false for `a = -1` and `a = 4`, where
it is not so that exactly one number has the square `a`. In fact it holds only for `a = 0`. The fourth
line does follow from the lines before it. What was to be proved is false. The last conjunct is what the
explanation says in general: if `S` is false, then not exactly one number has the square `a`, or exactly
one has and it is not smaller than `10`. -/
theorem false_step :
    (∀ a, S a ∨ ¬ S a) ∧
    (¬ ∀ a, ¬ S a → T a) ∧
    (∀ a, (S a ∨ ¬ S a) → (¬ S a → T a) → ExactlyOne fun x : ℝ => x ^ 2 = a) ∧
    (∀ a, a = -1 ∨ a = 4 → ¬ ExactlyOne (fun x : ℝ => x ^ 2 = a) ∧ ¬ S a ∧ ¬ T a) ∧
    (∀ a, (¬ S a → T a) ↔ a = 0) ∧
    (¬ ∀ a : ℝ, ExactlyOne fun x : ℝ => x ^ 2 = a) ∧
    ∀ a, ¬ S a → ¬ ExactlyOne (fun x : ℝ => x ^ 2 = a) ∨ T a := by
  have one := Arche.Developments.TwoWaysNotBald.Claim3.certificate.2.2.2.1
  have line4 : ∀ a, (S a ∨ ¬ S a) → (¬ S a → T a) → ExactlyOne fun x : ℝ => x ^ 2 = a :=
    fun a h h' => h.elim The.exactlyOne fun hS => (h' hS).exactlyOne
  have bad : ∀ a : ℝ, a ≠ 0 → ¬ ExactlyOne (fun x : ℝ => x ^ 2 = a) ∧ ¬ S a ∧ ¬ T a :=
    fun a ha => ⟨fun h => ha ((one a).1 h), fun h => ha ((one a).1 h.exactlyOne),
      fun h => ha ((one a).1 h.exactlyOne)⟩
  have b4 := bad 4 (by norm_num)
  refine ⟨fun a => Classical.em _, fun h => b4.2.2 (h 4 b4.2.1), line4, ?_, fun a => ⟨fun h => ?_, ?_⟩,
    fun h => b4.1 (h 4), fun a hS => ?_⟩
  · rintro a (rfl | rfl)
    · exact bad _ (by norm_num)
    · exact b4
  · exact (one a).1 (line4 a (Classical.em _) h)
  · rintro rfl hS
    exact absurd ⟨0, by norm_num, fun y hy => sq_eq_zero_iff.1 hy, by norm_num⟩ hS
  · by_cases h : ExactlyOne fun x : ℝ => x ^ 2 = a
    · exact .inr (((denials _ _).2.2.2.2.1.2 h).2 hS)
    · exact .inl h

/-! ### The director -/

/-- The three persons. -/
inductive Person : Type
  | alt
  | berg
  | cramer

/-- `p` is director at the time `t`, in years: Mr Alt before 2010, Mrs Berg from 2010 and before 2020,
Mrs Cramer from 2020 on. -/
def Director (p : Person) (t : ℝ) : Prop :=
  (t < 2010 ∧ p = .alt) ∨ (2010 ≤ t ∧ t < 2020 ∧ p = .berg) ∨ (2020 ≤ t ∧ p = .cramer)

/-- `p` is a woman at the time `t`: Mrs Berg and Mrs Cramer are at each time, Mr Alt at none. -/
def Woman (p : Person) (_t : ℝ) : Prop := p = .berg ∨ p = .cramer

/-- "The director has always been a woman", with the director looked for once, at the time `now`: the
director of now was a woman at each time of `always`. -/
def Once (now : ℝ) (always : Set ℝ) : Prop :=
  The (fun p => Director p now) fun p => ∀ t ∈ always, Woman p t

/-- The same words, with the director looked for anew: at each time of `always`, the director of that
time was a woman at that time. -/
def Anew (always : Set ℝ) : Prop :=
  ∀ t ∈ always, The (fun p => Director p t) fun p => Woman p t

/-- Drill `dev.phil.absent.denial.two-ways-not-bald/the-director`. The school has its first director from
some time `start` before 2010, and the sentence is said at a time `now` from 2020 on. "Always" means all
times from `start` to `now`. Looked for once the sentence is true, looked for anew it is false, so the
second option is right and the other three are wrong. Reasons: the only director now is Mrs Cramer, and
she was a woman at each time, whatever times "always" covers; at each time before 2010 the only director
is Mr Alt, who is not a woman. At each time there is exactly one director. -/
theorem the_director (start now : ℝ) (hs : start < 2010) (hn : 2020 ≤ now) :
    (Once now (Set.Icc start now) ∧ ¬ Anew (Set.Icc start now)) ∧
    (¬ (Once now (Set.Icc start now) ∧ Anew (Set.Icc start now)) ∧
      ¬ (¬ Once now (Set.Icc start now) ∧ Anew (Set.Icc start now)) ∧
      ¬ (¬ Once now (Set.Icc start now) ∧ ¬ Anew (Set.Icc start now))) ∧
    ((∀ p, Director p now ↔ p = .cramer) ∧ (∀ t, Woman .cramer t) ∧
      ∀ always : Set ℝ, Once now always) ∧
    (∀ t < 2010, (∀ p, Director p t ↔ p = .alt) ∧ ¬ Woman .alt t ∧
      ¬ The (fun p => Director p t) fun p => Woman p t) ∧
    ∀ t, ExactlyOne fun p => Director p t := by
  have late : ∀ t : ℝ, 2020 ≤ t → ∀ p, Director p t ↔ p = .cramer := by
    intro t ht p
    have h1 : ¬ t < 2010 := by linarith
    have h2 : ¬ t < 2020 := by linarith
    simp [Director, h1, h2, ht]
  have early : ∀ t : ℝ, t < 2010 → ∀ p, Director p t ↔ p = .alt := by
    intro t ht p
    have h1 : ¬ 2010 ≤ t := by linarith
    have h2 : ¬ 2020 ≤ t := by linarith
    simp [Director, h1, h2, ht]
  have middle : ∀ t : ℝ, 2010 ≤ t → t < 2020 → ∀ p, Director p t ↔ p = .berg := by
    intro t ht ht' p
    have h1 : ¬ t < 2010 := by linarith
    have h2 : ¬ 2020 ≤ t := by linarith
    simp [Director, h1, h2, ht, ht']
  have only : ∀ (t : ℝ) (q : Person), (∀ p, Director p t ↔ p = q) →
      ExactlyOne fun p => Director p t := fun t q h => ⟨q, (h q).2 rfl, fun p => (h p).1⟩
  have alt : ∀ t, ¬ Woman .alt t := by
    rintro t (h | h) <;> cases h
  have no : ∀ t < 2010, ¬ The (fun p => Director p t) fun p => Woman p t := by
    rintro t ht ⟨p, hp, -, hW⟩
    obtain rfl := (early t ht p).1 hp
    exact alt t hW
  have once : ∀ always : Set ℝ, Once now always := fun always =>
    ⟨.cramer, (late now hn _).2 rfl, fun p => (late now hn p).1, fun _ _ => .inr rfl⟩
  have anew : ¬ Anew (Set.Icc start now) := fun h =>
    no start hs (h start ⟨le_rfl, by linarith⟩)
  refine ⟨⟨once _, anew⟩, ⟨fun h => anew h.2, fun h => h.1 (once _), fun h => h.1 (once _)⟩,
    ⟨late now hn, fun _ => .inr rfl, once⟩, fun t ht => ⟨early t ht, alt t, no t ht⟩, fun t => ?_⟩
  rcases lt_or_ge t 2010 with h | h
  · exact only t _ (early t h)
  · rcases lt_or_ge t 2020 with h' | h'
    · exact only t _ (middle t h h')
    · exact only t _ (late t h')

end Arche.Drills.Items.TwoWaysNotBald
