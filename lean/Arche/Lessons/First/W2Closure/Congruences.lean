import Arche.Lessons.First.W2Closure.Subalgebras

/-! # The complete lattice of congruences

Atom: `alg.closure.congruences.proof`. Congruences are ordered by inclusion. -/

namespace Arche.Lessons.First.W2Closure.Congruences
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Basic
open Subalgebras
universe s u v

variable {σ : Signature.{s}} {A : Alg.{s,u} σ}

/-- Inclusion of congruences is a partial order. -/
instance : PartialOrder (Cong A) where
  le_refl _ _ _ h := h
  le_trans _ _ _ h k a b r := k a b (h a b r)
  le_antisymm _ _ := cong_le_antisymm

/-! ## Step 1: intersections -/

/-- Step 1. The intersection of a set of congruences, which is the congruence `inter 𝓢`, is its
infimum. -/
lemma isGLB_inter (𝓢 : Set (Cong A)) : IsGLB 𝓢 (inter 𝓢) :=
  ⟨fun α hα _ _ h => h α hα, fun _ hβ a b h _ hα => hβ hα a b h⟩

/-- Step 1. As every set of congruences has an infimum, they form a complete lattice. -/
instance : CompleteLattice (Cong A) :=
  letI : InfSet (Cong A) := ⟨inter⟩
  { completeLatticeOfInf (Cong A) isGLB_inter with }

/-! ## Step 2: chains -/

section chains
variable {I : Type v} (α : I → Cong A)

/-- There is a chain `a = c₀, c₁, …, c_k = b` with `k ≥ 0` in which neighbours are related by one of
the `α i`. (The values `c j` with `j > k` play no role.) -/
def Chain (a b : A) : Prop :=
  ∃ (k : ℕ) (c : ℕ → A), c 0 = a ∧ c k = b ∧ ∀ j < k, ∃ i, (α i).rel (c j) (c (j + 1))

variable {α}

/-- Step 2. A chain may be empty. -/
lemma Chain.refl (a : A) : Chain α a a := ⟨0, fun _ => a, rfl, rfl, fun _ h => absurd h (by omega)⟩

/-- Step 2. A chain may be reversed. -/
lemma Chain.symm {a b : A} : Chain α a b → Chain α b a := by
  rintro ⟨k, c, rfl, rfl, h⟩
  refine ⟨k, fun j => c (k - j), rfl, by simp, fun j hj => ?_⟩
  obtain ⟨i, hi⟩ := h (k - (j + 1)) (by omega)
  rw [show k - (j + 1) + 1 = k - j by omega] at hi
  exact ⟨i, (α i).equiv.symm hi⟩

/-- Step 2. Chains may be joined. -/
lemma Chain.trans {a b d : A} : Chain α a b → Chain α b d → Chain α a d := by
  rintro ⟨k, c, rfl, rfl, h⟩ ⟨l, e, he, rfl, h'⟩
  refine ⟨k + l, fun j => if j ≤ k then c j else e (j - k), by simp, ?_, fun j hj => ?_⟩
  · by_cases hl : l = 0
    · subst hl
      simp [he]
    · simp [hl]
  · rcases lt_trichotomy j k with hjk | rfl | hjk
    · simpa [hjk.le, Nat.succ_le_of_lt hjk] using h j hjk
    · simpa [he] using h' 0 (by omega)
    · have := h' (j - k) (by omega)
      rw [show j - k + 1 = j + 1 - k by omega] at this
      simpa [show ¬ j ≤ k by omega, show ¬ j + 1 ≤ k by omega] using this

/-- Step 2. The members of a chain are put into one place of an operation. -/
lemma Chain.insert {a b : A} (h : Chain α a b) (t : σ.Sym) (p : Fin (σ.places t))
    (d : Fin (σ.places t) → A) :
    Chain α (A.op t (Function.update d p a)) (A.op t (Function.update d p b)) := by
  obtain ⟨k, c, rfl, rfl, h⟩ := h
  refine ⟨k, fun j => A.op t (Function.update d p (c j)), rfl, rfl, fun j hj => ?_⟩
  obtain ⟨i, hi⟩ := h j hj
  refine ⟨i, (α i).respects t _ _ fun q => ?_⟩
  by_cases hq : q = p
  · subst hq
    simpa using hi
  · simpa [hq] using (α i).equiv.refl (d q)

variable (α)

/-- Step 2. The relation `χ` is a congruence: it is respected in one place at a time. -/
def chi : Cong A where
  rel := Chain α
  equiv := ⟨Chain.refl, Chain.symm, Chain.trans⟩
  respects := (respects_iff_onePlace (r := ⟨Chain α, Chain.refl, Chain.symm, Chain.trans⟩)).mpr
    fun t p d _ _ h => Chain.insert h t p d

/-- Step 2. `χ` is the supremum of the `α i`. -/
lemma isLUB_chi : IsLUB (Set.range α) (chi α) := by
  constructor
  · rintro _ ⟨i, rfl⟩ a b h
    exact ⟨1, fun j => if j = 0 then a else b, rfl, rfl, fun j hj => ⟨i, by
      obtain rfl : j = 0 := by omega
      simpa using h⟩⟩
  · rintro β hβ _ _ ⟨k, c, rfl, rfl, h⟩
    -- `β` contains each step, and it is transitive
    induction k with
    | zero => exact β.equiv.refl _
    | succ k ih =>
      obtain ⟨i, hi⟩ := h k (by omega)
      exact β.equiv.trans (ih fun j hj => h j (by omega)) (hβ ⟨i, rfl⟩ _ _ hi)

end chains

/-! ## Step 3: an algebra of pairs -/

/-- The operations of `A`, an element `(a, a)` for each `a`, and two more operations. -/
inductive PairSym (A : Alg.{s,u} σ) : Type (max s u)
  | op (t : σ.Sym)
  | diag (a : A)
  | swap
  | comp

/-- The numbers of places. -/
def pairSig (A : Alg.{s,u} σ) : Signature.{max s u} where
  Sym := PairSym A
  places
    | .op t => σ.places t
    | .diag _ => 0
    | .swap => 1
    | .comp => 2

open Classical in
/-- `(x, y), (z, w) ↦ (x, w)` if `y = z`, and `(x, y)` otherwise. -/
noncomputable def join (p q : A × A) : A × A := if p.2 = q.1 then (p.1, q.2) else p

/-- Step 3. The operations on `A × A`. -/
noncomputable def pairOp (A : Alg.{s,u} σ) :
    ∀ t : (pairSig A).Sym, (Fin ((pairSig A).places t) → A × A) → A × A
  | .op t, x => (A.op t fun i => (x i).1, A.op t fun i => (x i).2)
  | .diag a, _ => (a, a)
  | .swap, x => (x (0 : Fin 1)).swap
  | .comp, x => join (x (0 : Fin 2)) (x (1 : Fin 2))

/-- Step 3. The algebra with the set `A × A`. -/
noncomputable def pairs (A : Alg.{s,u} σ) : Alg.{max s u, u} (pairSig A) := ⟨A × A, pairOp A⟩

/-- A congruence as a set of pairs. -/
def graph (α : Cong A) : Set (A × A) := {p | α.rel p.1 p.2}

/-- Step 3. A set of pairs is closed under the last three kinds of operations exactly if it is
reflexive, symmetric and transitive. -/
lemma equivalence_iff (R : Set (A × A)) :
    ((∀ a, (a, a) ∈ R) ∧ (∀ p ∈ R, p.swap ∈ R) ∧ ∀ p ∈ R, ∀ q ∈ R, join p q ∈ R) ↔
      Equivalence fun a b => (a, b) ∈ R := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 _ h, fun {x y z} h k => ?_⟩
    simpa [join] using h3 _ h _ k
  · intro h
    refine ⟨h.refl, fun p hp => h.symm hp, fun p hp q hq => ?_⟩
    unfold join
    split_ifs with e
    · exact h.trans (y := p.2) hp (e ▸ hq)
    · exact hp

/-- Step 3. It is closed under the operations of `A` exactly if it is respected by them. -/
lemma respects_iff (R : Set (A × A)) :
    (∀ (t : σ.Sym) (x : Fin (σ.places t) → A × A), (∀ i, x i ∈ R) →
      (A.op t fun i => (x i).1, A.op t fun i => (x i).2) ∈ R) ↔
    ∀ t (a b : Fin (σ.places t) → A), (∀ i, (a i, b i) ∈ R) → (A.op t a, A.op t b) ∈ R :=
  ⟨fun h t a b hab => h t (fun i => (a i, b i)) hab, fun h t _ hx => h t _ _ hx⟩

/-- Step 3. The subalgebras are the congruences. -/
lemma subalgebras_pairs (A : Alg.{s,u} σ) : subalgebras (pairs A) = Set.range (graph (A := A)) := by
  ext R
  constructor
  · rintro ⟨U, rfl⟩
    have e := (equivalence_iff (A := A) U.set).mp
      ⟨fun a => U.closed (.diag a) Fin.elim0 fun i => i.elim0,
        fun p hp => U.closed .swap (fun _ => p) fun _ => hp,
        fun p hp q hq => U.closed .comp ![p, q] (Fin.forall_fin_two.mpr ⟨hp, hq⟩)⟩
    exact ⟨⟨_, e, (respects_iff (A := A) U.set).mp fun t x hx => U.closed (.op t) x hx⟩, rfl⟩
  · rintro ⟨α, rfl⟩
    obtain ⟨h1, h2, h3⟩ := (equivalence_iff (graph α)).mpr α.equiv
    refine ⟨⟨graph α, ?_⟩, rfl⟩
    rintro (t | a | _ | _) x hx
    · exact (respects_iff (graph α)).mpr α.respects t x hx
    · exact h1 a
    · exact h2 _ (hx (0 : Fin 1))
    · exact h3 _ (hx (0 : Fin 2)) _ (hx (1 : Fin 2))

/-- `alg.closure.congruences.proof`. (a) The congruences form a complete lattice; the infimum of a
set of congruences is its intersection, which is `A × A` for the empty set. (b) The supremum of a
family is given by chains. (c) There is an algebra with the set `A × A` whose subalgebras are the
congruences; and there is an algebraic closure operator on `A × A` whose closed sets are the
congruences and which sends a set of pairs to the least congruence that contains it. -/
theorem congruences (A : Alg.{s,u} σ) :
    (∃ L : CompleteLattice (Cong A), (∀ α β : Cong A, L.le α β ↔ graph α ⊆ graph β) ∧
      (∀ 𝓢 : Set (Cong A), graph (L.sInf 𝓢) = ⋂ α ∈ 𝓢, graph α) ∧
      graph (L.sInf ∅) = Set.univ ∧
      ∀ (I : Type v) (α : I → Cong A) (a b : A), (L.sSup (Set.range α)).rel a b ↔ Chain α a b) ∧
    (∃ (τ : Signature.{max s u}) (op : ∀ t : τ.Sym, (Fin (τ.places t) → A × A) → A × A),
      subalgebras (⟨A × A, op⟩ : Alg.{max s u, u} τ) = Set.range graph) ∧
    ∃ c : ClosureOperator (Set (A × A)), Algebraic c ∧ closedSets c = Set.range graph ∧
      ∀ R, ∃ α : Cong A, c R = graph α ∧ R ⊆ graph α ∧ ∀ β : Cong A, R ⊆ graph β → α ≤ β := by
  refine ⟨⟨inferInstance, fun α β => ⟨fun h p hp => h _ _ hp, fun h a b r => h (a := (a, b)) r⟩,
    fun 𝓢 => ?_, ?_, fun I α a b => ?_⟩, ⟨pairSig A, pairOp A, subalgebras_pairs A⟩, ?_⟩
  · ext p
    simp only [Set.mem_iInter]
    exact Iff.rfl
  · exact Set.eq_univ_of_forall fun p α hα => absurd hα (Set.notMem_empty α)
  · have e : sSup (Set.range α) = chi α := (isLUB_sSup _).unique (isLUB_chi α)
    exact iff_of_eq (congrArg (fun β : Cong A => β.rel a b) e)
  · obtain ⟨c, hc, -, halg⟩ := generation (pairs A)
    rw [subalgebras_pairs] at hc
    refine ⟨c, halg, hc, fun R => ?_⟩
    obtain ⟨α, hα⟩ : c R ∈ Set.range (graph (A := A)) := hc ▸ c.idempotent R
    refine ⟨α, hα.symm, hα ▸ c.le_closure R, fun β hβ a b r => ?_⟩
    have hb : c (graph β) = graph β := by
      have : graph β ∈ closedSets c := hc ▸ ⟨β, rfl⟩
      exact this
    have : (a, b) ∈ c R := hα ▸ r
    exact (c.monotone hβ).trans_eq hb this

end Arche.Lessons.First.W2Closure.Congruences
