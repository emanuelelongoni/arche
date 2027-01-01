import Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Shared
import Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Orbit
import Mathlib.Tactic

/-!
# Four and six in the permutation model with triples

All turns act on the extensional hierarchy in `Shared`. Functions inside
the world are sets of Kuratowski ordered pairs, including when the domain
is an arbitrary family of sets. Only the choice of orbit representatives
and fixed points in `Orbit` is made in the ambient world.
-/

noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Triples

open Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Shared

universe u

/-- Turns zero on D, with no restriction at all on the other coordinates. -/
def Vanishes (D : Finset ℕ) (z : Turn) : Prop := ∀ n ∈ D, z.toAdd n = 0

def Supported (D : Finset ℕ) (x : V) : Prop := ∀ z : Turn, Vanishes D z → z • x = x

/-- Finitely supported at every depth. An atom has the support {n} and no children. -/
inductive HS : V.{u} → Prop where
  | intro {x : V.{u}} (support : ∃ D, Supported D x)
      (children : ∀ y ∈ members x, HS y) : HS x

def unordered (x y : V) := small fun b : Bool => if b then y else x

def ordered (x y : V) := unordered (unordered x x) (unordered x y)

/-- The von Neumann natural numbers. -/
def number (n : ℕ) : V.{u} := small fun i : Fin n => number i.val
termination_by n
decreasing_by exact i.isLt

def graph (f : ℕ → V) := small fun n => ordered (number n) (f n)

def triple (n : ℕ) : V.{u} := small (atom n)

def six (n : ℕ) : V.{u} :=
  small fun t : ZMod 3 × Fin 2 => ordered (atom n t.1) (number t.2.val)

/-- The function is a set, has exactly the displayed domain, is single-valued
and makes a permitted choice at every argument. -/
def Selects (A : Set V) (R : V → V → Prop) (c : V) : Prop :=
  IsSet c ∧
  (∀ w ∈ members c, ∃ x ∈ A, ∃ y, R x y ∧ w = ordered x y) ∧
  ∀ x ∈ A, ∃! y, ordered x y ∈ members c

def ChoosesSix (c : V) : Prop :=
  Selects (Set.range number) (fun x y => ∃ n, x = number n ∧ y ∈ members (six n)) c

/-! ## Supports and internal pairs -/

theorem HS.support {x : V} (hx : HS x) : ∃ D, Supported D x := by
  cases hx with | intro h _ => exact h

theorem HS.child {x y : V} (hx : HS x) (h : y ∈ members x) : HS y := by
  cases hx with | intro _ down => exact down y h

/-- The subgroup which fixes all the names in D. -/
def fixing (D : Finset ℕ) : Subgroup Turn where
  carrier := {z | Vanishes D z}
  one_mem' := fun _ _ => rfl
  mul_mem' {g h} hg hh n hn := by
    change g.toAdd n + h.toAdd n = 0
    rw [hg n hn, hh n hn, zero_add]
  inv_mem' {g} hg n hn := by
    change -g.toAdd n = 0
    rw [hg n hn, neg_zero]

lemma cube (D : Finset ℕ) (g : fixing D) : g ^ 3 = 1 := by
  apply Subtype.ext
  rw [Subgroup.coe_pow, Subgroup.coe_one]
  apply Multiplicative.toAdd.injective
  exact ZModModule.char_nsmul_eq_zero 3 g.val.toAdd

lemma atom_hs (n : ℕ) (i : ZMod 3) : HS (atom.{u} n i) := by
  refine .intro ⟨{n}, fun z hz => ?_⟩ (by simp)
  rw [smul_atom, hz n (by simp), add_zero]

lemma mem_unordered {w x y : V} : w ∈ members (unordered x y) ↔ w = x ∨ w = y := by
  simp only [unordered, members_small, Set.mem_range]
  constructor
  · rintro ⟨(_ | _), rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

lemma unordered_eq {x y a b : V} :
    unordered x y = unordered a b ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  constructor
  · intro h
    have e (w : V) : w = x ∨ w = y ↔ w = a ∨ w = b := by
      rw [← mem_unordered, ← mem_unordered, h]
    have := e x
    have := e y
    have := e a
    have := e b
    grind
  · intro h
    apply set_ext (x := unordered x y) (y := unordered a b) (isSet_small _) (isSet_small _)
    ext w
    rw [mem_unordered, mem_unordered]
    grind

theorem ordered_inj {x y a b : V} : ordered x y = ordered a b ↔ x = a ∧ y = b := by
  simp only [ordered, unordered_eq]
  grind

lemma smul_unordered (z : Turn) (x y : V) :
    z • unordered x y = unordered (z • x) (z • y) := by
  rw [unordered, smul_small, unordered]
  apply congrArg small
  funext b
  cases b <;> rfl

lemma smul_ordered (z : Turn) (x y : V) :
    z • ordered x y = ordered (z • x) (z • y) := by
  simp only [ordered, smul_unordered]

lemma HS.upair {x y : V} (hx : HS x) (hy : HS y) : HS (unordered x y) := by
  obtain ⟨D, hD⟩ := hx.support
  obtain ⟨E, hE⟩ := hy.support
  refine .intro ⟨D ∪ E, fun z hz => ?_⟩ ?_
  · rw [smul_unordered, hD z (fun n hn => hz n (Finset.mem_union.mpr (.inl hn))),
      hE z (fun n hn => hz n (Finset.mem_union.mpr (.inr hn)))]
  · intro w hw
    rcases mem_unordered.mp hw with rfl | rfl <;> assumption

lemma HS.pair {x y : V} (hx : HS x) (hy : HS y) : HS (ordered x y) :=
  (hx.upair hx).upair (hx.upair hy)

/-- If a group of turns carries every member of a set into it,
then the group fixes the set itself. -/
lemma support_of_closed {D : Finset ℕ} {x : V} (hx : IsSet x)
    (h : ∀ g : fixing D, ∀ w ∈ members x, g • w ∈ members x) : Supported D x := by
  intro z hz
  let g : fixing D := ⟨z, hz⟩
  have hs : IsSet (z • x) := by
    obtain ⟨I, f, rfl⟩ := present hx
    rw [smul_mk]
    exact isSet_mk _
  apply set_ext hs hx
  ext w
  constructor
  · intro hw
    obtain ⟨y, rfl⟩ := MulAction.surjective z w
    exact h g y ((smul_mem z y x).mp hw)
  · intro hw
    have hm : z⁻¹ • w ∈ members x := h g⁻¹ w hw
    simpa only [smul_inv_smul] using (smul_mem z _ x).mpr hm

/-! ## The choice graph on an arbitrary family -/

/-- The graph over a set has a small presentation even though the universe has
arbitrary ranks. The presentation may repeat members. -/
lemma graph_on {F : V} (hF : IsSet F) (f : V → V) :
    ∃ c : V, IsSet c ∧ ∀ w, w ∈ members c ↔ ∃ x ∈ members F, w = ordered x (f x) := by
  obtain ⟨I, a, rfl⟩ := present hF
  refine ⟨mk (fun i => ordered (a i) (f (a i))), isSet_mk _, fun w => ?_⟩
  rw [members_mk, members_mk]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

theorem choice_four {F : V} (hF : IsSet F) (hs : HS F)
    (h4 : ∀ P ∈ members F, IsSet P ∧ (members P).ncard = 4) :
    ∃ c : V, HS c ∧ Selects (members F) (fun P y => y ∈ members P) c := by
  obtain ⟨D, hD⟩ := hs.support
  have closed (g : fixing D) (P : V) (hp : P ∈ members F) : g • P ∈ members F := by
    have h := (smul_mem g.val P F).mpr hp
    rw [hD g.val g.property] at h
    exact h
  obtain ⟨f, picks, equiv⟩ := Orbit.equivariant_choice (cube D) (members F) members closed
    (fun g x y => smul_mem g.val y x) (fun x hx => (h4 x hx).2)
  obtain ⟨c, hc, mem⟩ := graph_on hF f
  have sup : Supported D c := by
    apply support_of_closed hc
    intro g w hw
    obtain ⟨x, hx, rfl⟩ := (mem w).mp hw
    refine (mem _).mpr ⟨g • x, closed g x hx, ?_⟩
    rw [equiv g x hx]
    exact smul_ordered g.val x (f x)
  refine ⟨c, .intro ⟨D, sup⟩ ?_, hc, ?_, ?_⟩
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := (mem w).mp hw
    exact (hs.child hx).pair ((hs.child hx).child (picks x hx))
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := (mem w).mp hw
    exact ⟨x, hx, f x, picks x hx, rfl⟩
  · intro x hx
    refine ⟨f x, (mem _).mpr ⟨x, hx, rfl⟩, fun y hy => ?_⟩
    obtain ⟨x', _, e⟩ := (mem _).mp hy
    obtain ⟨rfl, rfl⟩ := ordered_inj.mp e
    rfl

/-! ## The sequence of products -/

lemma smaller {i j : ℕ} (h : i < j) : number.{u} i ∈ members (number j) := by
  rw [number.eq_1 j, members_small]
  exact ⟨⟨i, h⟩, rfl⟩

lemma number_injective : Function.Injective number.{u} := by
  have ne {i j : ℕ} (h : i < j) : number.{u} i ≠ number j := by
    intro e
    have hm := smaller.{u} h
    rw [e] at hm
    exact mem_wf.irrefl.irrefl _ hm
  intro i j h
  rcases lt_trichotomy i j with l | e | l
  · exact (ne l h).elim
  · exact e
  · exact (ne l h.symm).elim

lemma smul_number (z : Turn) (n : ℕ) : z • number.{u} n = number n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [number.eq_1 n, smul_small]
    exact congrArg small (funext fun i : Fin n => ih i.val i.isLt)

lemma number_hs (n : ℕ) : HS (number.{u} n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine .intro ⟨∅, fun z _ => smul_number z n⟩ ?_
    rw [number.eq_1 n, members_small]
    rintro _ ⟨i, rfl⟩
    exact ih i.val i.isLt

lemma mem_six {n : ℕ} {w : V} :
    w ∈ members (six n) ↔
      ∃ (i : ZMod 3) (j : Fin 2), w = ordered (atom n i) (number j.val) := by
  rw [six, members_small]
  constructor
  · rintro ⟨⟨i,j⟩, rfl⟩
    exact ⟨i, j, rfl⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨(i, j), rfl⟩

lemma product (n : ℕ) (w : V) :
    w ∈ members (six n) ↔ ∃ x ∈ members (triple n),
      ∃ i ∈ ({number 0, number 1} : Set V), w = ordered x i := by
  rw [mem_six, triple, members_small]
  constructor
  · rintro ⟨i, j, rfl⟩
    refine ⟨_, ⟨i, rfl⟩, number j.val, ?_, rfl⟩
    fin_cases j <;> simp
  · rintro ⟨x, ⟨i, rfl⟩, y, hy, rfl⟩
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact ⟨i, 0, rfl⟩
    · rw [Set.mem_singleton_iff.mp hy]
      exact ⟨i, 1, rfl⟩

lemma six_size (n : ℕ) : (members (six.{u} n)).ncard = 6 := by
  rw [six, members_small, Set.ncard_range_of_injective]
  · simp
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨ha, hn⟩ := ordered_inj.mp h
    exact Prod.ext (atom_inj.mp ha).2 (Fin.ext (number_injective hn))

lemma six_supported (n : ℕ) : Supported ∅ (six.{u} n) := by
  apply support_of_closed (by simp [six])
  intro g w hw
  obtain ⟨i, j, rfl⟩ := mem_six.mp hw
  change g.val • ordered _ _ ∈ _
  rw [smul_ordered, smul_atom, smul_number]
  exact mem_six.mpr ⟨_, j, rfl⟩

lemma six_hs (n : ℕ) : HS (six.{u} n) := by
  refine .intro ⟨∅, six_supported n⟩ ?_
  intro w hw
  obtain ⟨i, j, rfl⟩ := mem_six.mp hw
  exact (atom_hs n i).pair (number_hs j.val)

lemma sequence_hs : HS (graph six.{u}) := by
  refine .intro ⟨∅, fun z _ => ?_⟩ ?_
  · rw [graph, smul_small]
    apply congrArg small
    funext n
    rw [smul_ordered, smul_number, six_supported n z (by simp [Vanishes])]
  · rw [graph, members_small]
    rintro _ ⟨n, rfl⟩
    exact (number_hs n).pair (six_hs n)

/-- Forgetting the second coordinate of a choice of ordered pairs gives
a choice of atoms. The projected graph still belongs to the world. -/
lemma project_choice {c : V.{u}} (hs : HS c) (h : ChoosesSix c) :
    ∃ t : ℕ → V.{u}, HS (graph t) ∧ ∀ n, t n ∈ members (triple n) := by
  obtain ⟨D, sup⟩ := hs.support
  have pick (n : ℕ) : ∃ (i : ZMod 3) (j : Fin 2),
      ordered (number n) (ordered (atom n i) (number j.val)) ∈ members c := by
    obtain ⟨y, hy, _⟩ := h.2.2 _ ⟨n, rfl⟩
    obtain ⟨x, _, w, ⟨m, rfl, hm⟩, e⟩ := h.2.1 _ hy
    obtain ⟨en, rfl⟩ := ordered_inj.mp e
    obtain rfl : n = m := number_injective en
    obtain ⟨i, j, rfl⟩ := mem_six.mp hm
    exact ⟨i, j, hy⟩
  choose i j entry using pick
  have fixed (g : Turn) (hg : Vanishes D g) (n : ℕ) :
      g • atom.{u} n (i n) = atom n (i n) := by
    have hm := (smul_mem g _ _).mpr (entry n)
    rw [sup g hg, smul_ordered, smul_number, smul_ordered, smul_number] at hm
    exact (ordered_inj.mp ((h.2.2 _ ⟨n, rfl⟩).unique hm (entry n))).1
  refine ⟨fun n => atom n (i n), .intro ⟨D, fun g hg => ?_⟩ ?_, fun n => ?_⟩
  · rw [graph, smul_small]
    apply congrArg small
    funext n
    rw [smul_ordered, smul_number, fixed g hg n]
  · rw [graph, members_small]
    rintro _ ⟨n, rfl⟩
    exact (number_hs n).pair (atom_hs n (i n))
  · rw [triple, members_small]
    exact ⟨i n, rfl⟩

/-- Turn just one triple outside the finite support of the proposed graph. -/
lemma no_triple_choice : ¬ ∃ t : ℕ → V.{u}, HS (graph t) ∧
    ∀ n, t n ∈ members (triple n) := by
  rintro ⟨t, hs, ht⟩
  obtain ⟨D, sup⟩ := hs.support
  obtain ⟨n, hn⟩ := D.exists_notMem
  let z : Turn := Multiplicative.ofAdd fun k => if k = n then 1 else 0
  have hz : Vanishes D z := by
    intro k hk
    have h : k ≠ n := by rintro rfl; exact hn hk
    simp [z, h]
  have entry : ordered (number n) (t n) ∈ members (graph t) := by
    rw [graph, members_small]
    exact ⟨n, rfl⟩
  have hm := (smul_mem z _ _).mpr entry
  rw [sup z hz, smul_ordered, smul_number, graph, members_small] at hm
  obtain ⟨k, hk⟩ := hm
  obtain ⟨ek, e⟩ := ordered_inj.mp hk
  obtain rfl : k = n := number_injective ek
  have h := ht k
  rw [triple, members_small] at h
  obtain ⟨i, hi⟩ := h
  rw [← hi, smul_atom] at e
  simpa [z] using (atom_inj.mp e).2

/-- m9. The arbitrary family in the first assertion and the particular sequence
in the second assertion live in the same hereditary permutation model. -/
theorem four_and_six :
    (∀ F : V.{u}, IsSet F → HS F →
      (∀ P ∈ members F, IsSet P ∧ (members P).ncard = 4) →
      ∃ c : V.{u}, HS c ∧ Selects (members F) (fun P y => y ∈ members P) c) ∧
    (IsSet (graph six.{u}) ∧ HS (graph six.{u})) ∧
    (∀ n, IsSet (six.{u} n) ∧ HS (six.{u} n) ∧ (members (six.{u} n)).ncard = 6 ∧
      ∀ w, w ∈ members (six.{u} n) ↔
        ∃ x ∈ members (triple n), ∃ i ∈ ({number 0, number 1} : Set V.{u}), w = ordered x i) ∧
    ¬ ∃ c : V.{u}, HS c ∧ ChoosesSix c := by
  refine ⟨fun _ => choice_four, ⟨isSet_small _, sequence_hs⟩,
    fun n => ⟨isSet_small _, six_hs n, six_size n, product n⟩, ?_⟩
  rintro ⟨c, hc, h⟩
  exact no_triple_choice (project_choice hc h)

end Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Triples
