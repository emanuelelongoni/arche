import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HatsInALine.Claim1

/-!
Certificate for the claim `m1` of `dev.set.maps.choice.hats-in-a-line`: the plan by which only
finitely many people are wrong. The set `{0, 1}` is `Fin 2`, with `0` for a white hat and `1` for a
black one.
-/

/-- The hats of all people: `u n` is the hat of person `n`. -/
abbrev Hats : Type := ℕ → Fin 2

/-- `u ∼ v`: the two sequences differ at only finitely many places. -/
def Near (u v : Hats) : Prop := {n | u n ≠ v n}.Finite

/-- A transversal of `∼`: a set with exactly one sequence of each class. -/
def IsTransversal (T : Set Hats) : Prop := ∀ u, ∃! t, t ∈ T ∧ Near u t

/-- What person `n` says depends only on the hats `m > n`: it is the same for any two sequences that
agree at these places. -/
def IsPlan (g : ℕ → Hats → Fin 2) : Prop :=
  ∀ n u v, (∀ m, n < m → u m = v m) → g n u = g n v

/-- Where `u` and `w` differ, `u` and `v` differ or `v` and `w` do. -/
theorem near_equivalence : Equivalence Near where
  refl u := by simp [Near]
  symm h := h.subset fun _ hn => Ne.symm hn
  trans {u v w} h k := (h.union k).subset fun n hn => by
    by_cases e : u n = v n
    · exact Or.inr fun e' => hn (e.trans e')
    · exact Or.inl e

/-- Sequences that agree from some place on lie in one class. -/
theorem near_of_agree {u v : Hats} (n : ℕ) (h : ∀ m, n < m → u m = v m) : Near u v :=
  (Set.finite_Iic n).subset fun m hm => not_lt.1 fun hnm => hm (h m hnm)

/-- What person `n` sees, with zeros at the places that they do not see. -/
def seen (n : ℕ) (u : Hats) : Hats := fun m => if n < m then u m else 0

theorem seen_near (n : ℕ) (u : Hats) : Near (seen n u) u :=
  near_of_agree n fun _ hm => ite_eq_left hm

theorem seen_eq {n : ℕ} {u v : Hats} (h : ∀ m, n < m → u m = v m) : seen n u = seen n v := by
  funext m
  unfold seen
  split_ifs with hm
  · exact h m hm
  · rfl

/-- The sequence of the transversal in the class of `u`. -/
noncomputable def rep {T : Set Hats} (hT : IsTransversal T) (u : Hats) : Hats := (hT u).choose

theorem rep_mem {T : Set Hats} (hT : IsTransversal T) (u : Hats) : rep hT u ∈ T :=
  (hT u).choose_spec.1.1

theorem near_rep {T : Set Hats} (hT : IsTransversal T) (u : Hats) : Near u (rep hT u) :=
  (hT u).choose_spec.1.2

/-- The only sequence of the transversal in the class of `u`. -/
theorem eq_rep {T : Set Hats} (hT : IsTransversal T) {u t : Hats} (ht : t ∈ T) (h : Near u t) :
    t = rep hT u := (hT u).unique ⟨ht, h⟩ ⟨rep_mem hT u, near_rep hT u⟩

/-- Sequences in one class have the same representative. -/
theorem rep_eq {T : Set Hats} (hT : IsTransversal T) {u v : Hats} (h : Near u v) :
    rep hT u = rep hT v :=
  eq_rep hT (rep_mem hT u) (near_equivalence.trans (near_equivalence.symm h) (near_rep hT u))

/-- With the axiom of choice there is a transversal: choose an element of each class. -/
theorem exists_transversal : ∃ T, IsTransversal T := by
  let S : Setoid Hats := ⟨Near, near_equivalence⟩
  refine ⟨Set.range fun C : Quotient S => C.out, fun u => ⟨(Quotient.mk S u).out,
    ⟨⟨_, rfl⟩, near_equivalence.symm (Quotient.exact (Quotient.out_eq (Quotient.mk S u)))⟩, ?_⟩⟩
  rintro _ ⟨⟨C, rfl⟩, h⟩
  have e : Quotient.mk S u = C := (Quotient.sound (s := S) h).trans (Quotient.out_eq C)
  rw [e]

/-- Person `n` fills the unseen places with zeros, finds the sequence `t` of the transversal in the
class of the result, and says `t n`. -/
theorem plan_of_transversal {T : Set Hats} (hT : IsTransversal T) :
    ∃ g, IsPlan g ∧ (∀ u, ∀ t ∈ T, Near u t → ∀ n, g n u = t n) ∧
      ∀ u, {n | g n u ≠ u n}.Finite := by
  have value : ∀ u n, rep hT (seen n u) = rep hT u := fun u n => rep_eq hT (seen_near n u)
  refine ⟨fun n u => rep hT (seen n u) n, fun n u v h => ?_, fun u t ht h n => ?_, fun u => ?_⟩
  · simp only [seen_eq h]
  · simp only [value, eq_rep hT ht h]
  · simp only [value]
    exact near_equivalence.symm (near_rep hT u)

/-- The claim `m1`. -/
theorem certificate :
    -- "different at only finitely many places" is an equivalence relation
    Equivalence (fun u v : ℕ → Fin 2 => {n | u n ≠ v n}.Finite) ∧
    -- a set `T` with exactly one sequence of each class gives a plan
    (∀ T : Set (ℕ → Fin 2), (∀ u : ℕ → Fin 2, ∃! t, t ∈ T ∧ {n | u n ≠ t n}.Finite) →
      ∃ g : ℕ → (ℕ → Fin 2) → Fin 2,
        -- what person `n` says depends only on the places `m > n`
        (∀ n u v, (∀ m, n < m → u m = v m) → g n u = g n v) ∧
        -- it is `t n`, for the sequence `t` of `T` in the class of `u`
        (∀ u, ∀ t ∈ T, {n | u n ≠ t n}.Finite → ∀ n, g n u = t n) ∧
        -- only finitely many people are wrong
        ∀ u, {n | g n u ≠ u n}.Finite) ∧
    -- with the axiom of choice there is such a set `T`
    (∃ T : Set (ℕ → Fin 2), ∀ u : ℕ → Fin 2, ∃! t, t ∈ T ∧ {n | u n ≠ t n}.Finite) ∧
    -- and so there is such a plan
    ∃ g : ℕ → (ℕ → Fin 2) → Fin 2,
      (∀ n u v, (∀ m, n < m → u m = v m) → g n u = g n v) ∧ ∀ u, {n | g n u ≠ u n}.Finite := by
  refine ⟨near_equivalence, fun T hT => plan_of_transversal hT, exists_transversal, ?_⟩
  obtain ⟨T, hT⟩ := exists_transversal
  obtain ⟨g, hg, -, h⟩ := plan_of_transversal hT
  exact ⟨g, hg, h⟩

end Arche.Developments.HatsInALine.Claim1
