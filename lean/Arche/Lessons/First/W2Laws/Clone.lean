import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Basic
import Arche.Lessons.First.W2Laws.Shared

/-! # Clones and term operations

Operations with at least one place, projections, composites, clones and term operations as in
`alg.laws.clone`; the term operations of an algebra form the least clone around the basic
operations, and those with `n` places are the free algebra on `n` elements. The variables
`x₁, …, xₙ` are the elements of `Fin n`. -/

namespace Arche.Lessons.First.W2Laws.Clone
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Laws.Shared
universe s t u v

/-! ## Definitions -/

/-- A map `Mⁿ → M`. -/
abbrev Op (M : Type u) (n : ℕ) := (Fin n → M) → M

/-- The projection `pⁿᵢ`. -/
def proj (M : Type u) {n : ℕ} (i : Fin n) : Op M n := fun a => a i

/-- The composite `f(g₁, …, gₙ)`. -/
def comp {M : Type u} {n m : ℕ} (f : Op M n) (g : Fin n → Op M m) : Op M m :=
  fun a => f fun i => g i a

/-- A set of operations, given by its members with `n` places for each `n`, is a clone: each member
has at least one place, and all projections and all composites of members are members. -/
structure IsClone {M : Type u} (C : ∀ n, Set (Op M n)) : Prop where
  pos : ∀ n, ∀ f ∈ C n, 1 ≤ n
  proj_mem : ∀ (n : ℕ) (i : Fin n), proj M i ∈ C n
  comp_mem : ∀ (n m : ℕ), ∀ f ∈ C n, ∀ g : Fin n → Op M m, (∀ i, g i ∈ C m) → comp f g ∈ C m

variable {σ : Signature.{s}}

/-- The operation `t^A` of a term in `x₁, …, xₙ`. -/
def termOp (A : Alg.{s,u} σ) {n : ℕ} (t : Term σ (Fin n)) : Op A n := fun a => value a t

/-- The term operations of `A` with `n` places; they need `n ≥ 1`. -/
def termOps (A : Alg.{s,u} σ) (n : ℕ) : Set (Op A n) := {f | 1 ≤ n ∧ ∃ t, f = termOp A t}

/-- `C` contains the operations named in (a): the basic operations with at least one place, and for
each symbol with `0` places the constant operation with one place that has its value (`b` is the
empty family). -/
structure ContainsBasic (A : Alg.{s,u} σ) (C : ∀ n, Set (Op A n)) : Prop where
  op_mem : ∀ c, 1 ≤ σ.places c → A.op c ∈ C (σ.places c)
  const_mem : ∀ c, σ.places c = 0 → ∀ b, (fun _ => A.op c b : Op A 1) ∈ C 1

/-! ## The least clone -/

/-- Step 1. Inserting terms gives the composite of the operations. -/
lemma termOp_insert (A : Alg.{s,u} σ) {n m : ℕ} (t : Term σ (Fin n)) (w : Fin n → Term σ (Fin m)) :
    termOp A (value (A := T σ (Fin m)) w t) = comp (termOp A t) fun i => termOp A (w i) :=
  funext fun a => (evaluation a).map_value w t

/-- Step 1. The term operations form a clone. -/
lemma isClone_termOps (A : Alg.{s,u} σ) : IsClone (termOps A) where
  pos _ _ h := h.1
  proj_mem n i := ⟨i.pos, .var i, rfl⟩
  comp_mem n m f hf g hg := by
    obtain ⟨hn, t, rfl⟩ := hf
    choose hm w hw using hg
    refine ⟨hm ⟨0, hn⟩, value (A := T σ (Fin m)) w t, ?_⟩
    rw [termOp_insert]
    exact congrArg _ (funext hw)

/-- Step 2. A clone that contains the operations named in (a) contains all term operations. -/
lemma termOps_subset {A : Alg.{s,u} σ} {C : ∀ n, Set (Op A n)} (hC : IsClone C)
    (hb : ContainsBasic A C) (m : ℕ) : termOps A m ⊆ C m := by
  rintro _ ⟨hm, t, rfl⟩
  induction t with
  | var i => exact hC.proj_mem m i
  | app c t ih =>
    rcases Nat.eq_zero_or_pos (σ.places c) with h0 | h1
    · -- a symbol with `0` places: the composite `c(pᵐ₁)`
      have e : termOp A (.app c t) =
          comp (fun _ => A.op c fun i => (h0 ▸ i).elim0 : Op A 1) fun _ => proj A ⟨0, hm⟩ := by
        funext a
        exact congrArg (A.op c) (funext fun i => (h0 ▸ i).elim0)
      rw [e]
      exact hC.comp_mem 1 m _ (hb.const_mem c h0 _) _ fun _ => hC.proj_mem m _
    · exact hC.comp_mem _ m _ (hb.op_mem c h1) (fun i => termOp A (t i)) ih

/-- Step 2. The operations named in (a) are term operations. -/
lemma containsBasic_termOps (A : Alg.{s,u} σ) : ContainsBasic A (termOps A) where
  op_mem c h := ⟨h, .app c .var, rfl⟩
  const_mem c h _ := ⟨le_rfl, .app c fun i => (h ▸ i).elim0,
    funext fun _ => congrArg (A.op c) (funext fun i => (h ▸ i).elim0)⟩

/-! ## The free algebra -/

/-- The algebra of all maps `Aⁿ → A`: the product of copies of `A`, one for each element of `Aⁿ`. -/
def maps (A : Alg.{s,u} σ) (n : ℕ) : Alg.{s,u} σ := prod fun _ : Fin n → A => A

/-- The projections as elements of the algebra of maps. -/
def projs (A : Alg.{s,u} σ) (n : ℕ) : Fin n → maps A n := fun i => proj A i

/-- Step 3. The value of `t` at the projections is `t^A`, computed in each component. -/
lemma value_projs (A : Alg.{s,u} σ) {n : ℕ} (t : Term σ (Fin n)) :
    value (projs A n) t = termOp A t := by
  funext a
  let π : Hom (maps A n) A := ⟨fun f => f a, fun _ _ => rfl⟩
  exact π.map_value (projs A n) t

/-- A subalgebra contains the values of terms at its elements. -/
lemma value_mem {A : Alg.{s,u} σ} (U : Subalg A) {X : Type v} (a : X → A) (h : ∀ i, a i ∈ U.set)
    (t : Term σ X) : value a t ∈ U.set := by
  induction t with
  | var i => exact h i
  | app c t ih => exact U.closed c _ ih

/-- `alg.laws.values` for a family: the generated subalgebra is the set of values of terms. -/
lemma gen_range {A : Alg.{s,u} σ} {X : Type v} (a : X → A) :
    gen (Set.range a) = (evaluation a).range := by
  have h : (gen (Set.range a)).set = (evaluation a).range.set := by
    apply Set.Subset.antisymm
    · exact Set.iInter_subset (fun U : {U : Subalg A // Set.range a ⊆ U.set} => U.1.set)
        ⟨(evaluation a).range, by rintro _ ⟨i, rfl⟩; exact ⟨.var i, rfl⟩⟩
    · rintro _ ⟨t, rfl⟩
      exact Set.mem_iInter.mpr fun U => value_mem U.1 a (fun i => U.2 ⟨i, rfl⟩) t
  generalize gen (Set.range a) = U at h
  generalize (evaluation a).range = V at h
  cases U; cases V; cases h; rfl

/-- Step 4. The term operations with `n` places are the subalgebra that the projections generate. -/
lemma termOps_eq_gen (A : Alg.{s,u} σ) {n : ℕ} (hn : 1 ≤ n) :
    termOps A n = (gen (Set.range (projs A n))).set := by
  rw [gen_range]
  ext f
  constructor
  · rintro ⟨-, t, rfl⟩
    exact ⟨t, value_projs A t⟩
  · rintro ⟨t, rfl⟩
    exact ⟨hn, t, value_projs A t⟩

/-- Step 4. The kernel of `t ↦ t^A` is the relation that `t ≈ t'` holds in `A`, so the homomorphism
theorem gives the isomorphism. -/
lemma free_iso (A : Alg.{s,u} σ) (n : ℕ) :
    ∃ f : Hom (F (· = A) (Fin n)) (gen (Set.range (projs A n))).alg, Function.Bijective f ∧
      ∀ t, (f (cls (· = A) t)).1 = termOp A t := by
  have hker : sim (· = A) (Fin n) = ker (evaluation (projs A n)) := by
    refine cong_ext fun t t' => (sim_iff _ t t').trans ?_
    have e : value (projs A n) t = value (projs A n) t' ↔ termOp A t = termOp A t' :=
      Iff.of_eq (congrArg₂ _ (value_projs A t) (value_projs A t'))
    exact ⟨fun h => e.mpr (funext (h A rfl)), by rintro h _ rfl a; exact congrFun (e.mp h) a⟩
  rw [gen_range]
  obtain ⟨f, hf, h⟩ := iso_range hker
  exact ⟨f, hf, fun t => (h t).trans (value_projs A t)⟩

/-- Step 5. The number of elements of the free algebra. -/
lemma free_card (A : Alg.{s,u} σ) [Finite A] (n : ℕ) :
    Finite (F (· = A) (Fin n)) ∧
      Nat.card (F (· = A) (Fin n)) ≤ Nat.card A ^ Nat.card A ^ n := by
  obtain ⟨f, hf, -⟩ := free_iso A n
  have inj : Function.Injective (β := Op A n) (fun z => (f z).1) :=
    fun _ _ h => hf.1 (Subtype.ext h)
  have : Finite (Op A n) := inferInstanceAs (Finite ((Fin n → A) → A))
  refine ⟨Finite.of_injective (β := Op A n) _ inj, (Nat.card_le_card_of_injective _ inj).trans_eq ?_⟩
  -- the number of maps `Aⁿ → A`
  simp [Op, Nat.card_fun]

/-- Step 5. An algebra with `n` generators in which the identities of `A` hold is an image of the
free algebra. -/
lemma exists_surjective {A : Alg.{s,u} σ} {n : ℕ} {B : Alg.{s,v} σ} (b : Fin n → B)
    (hb : (gen (Set.range b)).set = Set.univ) (hB : Models (· = A) (Fin n) B) :
    ∃ f : Hom (F (· = A) (Fin n)) B, (∀ i, f (cls (· = A) (.var i)) = b i) ∧
      Function.Surjective f := by
  obtain ⟨f, hf, -, -⟩ := universal hB b
  refine ⟨f, hf, fun y => ?_⟩
  have hy : y ∈ (gen (Set.range b)).set := hb ▸ Set.mem_univ y
  -- the image is a subalgebra that contains the generators
  exact Set.mem_iInter.mp hy ⟨f.range, by rintro _ ⟨i, rfl⟩; exact ⟨_, hf i⟩⟩

/-- `alg.laws.term-operations.proof`. (a) The term operations form the least clone that contains the
basic operations, with constants as operations with one place; (b) those with `n ≥ 1` places are the
subalgebra of the algebra of all maps `Aⁿ → A` generated by the projections, and it is isomorphic to
the free algebra of the class `{A}` by `x̄ᵢ ↦ pⁿᵢ`; (c) the bound for a finite `A`. -/
theorem term_operations (A : Alg.{s,u} σ) :
    (IsClone (termOps A) ∧ ContainsBasic A (termOps A) ∧
      ∀ C, IsClone C → ContainsBasic A C → ∀ n, termOps A n ⊆ C n) ∧
    (∀ n, 1 ≤ n →
      termOps A n = (gen (Set.range (projs A n))).set ∧
      ∃ f : Hom (F (· = A) (Fin n)) (gen (Set.range (projs A n))).alg, Function.Bijective f ∧
        ∀ i, (f (cls (· = A) (.var i))).1 = proj A i) ∧
    (Finite A → ∀ n, 1 ≤ n →
      (Finite (F (· = A) (Fin n)) ∧
        Nat.card (F (· = A) (Fin n)) ≤ Nat.card A ^ Nat.card A ^ n) ∧
      ∀ (B : Alg.{s,v} σ) (b : Fin n → B), (gen (Set.range b)).set = Set.univ →
        (∀ t t' : Term σ (Fin n), Holds A t t' → Holds B t t') →
        Finite B ∧ Nat.card B ≤ Nat.card A ^ Nat.card A ^ n) := by
  refine ⟨⟨isClone_termOps A, containsBasic_termOps A, fun C => termOps_subset⟩, fun n hn => ?_,
    fun hA n _ => ⟨free_card A n, fun B b hb hB => ?_⟩⟩
  · obtain ⟨f, hf, h⟩ := free_iso A n
    exact ⟨termOps_eq_gen A hn, f, hf, fun i => h _⟩
  · obtain ⟨fin, le⟩ := free_card A n
    obtain ⟨f, -, hf⟩ := exists_surjective (A := A) b hb fun t t' h => hB t t' (h A rfl)
    exact ⟨Finite.of_surjective f hf, (Nat.card_le_card_of_surjective f hf).trans le⟩

/-! ## The claims in `alg.laws.clone` -/

/-- Two algebras on one set, perhaps of different signatures, with the same term operations. -/
def SameTermOps {τ : Signature.{t}} {M : Type u} (o : ∀ c : σ.Sym, Op M (σ.places c))
    (o' : ∀ c : τ.Sym, Op M (τ.places c)) : Prop :=
  ∀ n, termOps (⟨M, o⟩ : Alg σ) n = termOps (⟨M, o'⟩ : Alg τ) n

section
variable {τ : Signature.{t}} {M : Type u} {o : ∀ c : σ.Sym, Op M (σ.places c)}
  {o' : ∀ c : τ.Sym, Op M (τ.places c)}

/-- With the same term operations the nonempty subalgebras are the same. -/
lemma SameTermOps.subalg (h : SameTermOps o o') (U : Subalg (⟨M, o⟩ : Alg σ))
    (hU : U.set.Nonempty) : ∃ V : Subalg (⟨M, o'⟩ : Alg τ), V.set = U.set := by
  refine ⟨⟨U.set, fun c a ha => ?_⟩, rfl⟩
  have hb := containsBasic_termOps (⟨M, o'⟩ : Alg τ)
  rcases Nat.eq_zero_or_pos (τ.places c) with h0 | h1
  · obtain ⟨x, hx⟩ := hU
    obtain ⟨-, t, ht⟩ := (h 1).superset (hb.const_mem c h0 a)
    exact (congrFun ht fun _ => x).symm ▸ value_mem U _ (fun _ => hx) t
  · obtain ⟨-, t, ht⟩ := (h _).superset (hb.op_mem c h1)
    exact (congrFun ht a).symm ▸ value_mem U a ha t

/-- With the same term operations the congruences are the same. -/
lemma SameTermOps.cong (h : SameTermOps o o') (α : Cong (⟨M, o⟩ : Alg σ)) :
    ∃ β : Cong (⟨M, o'⟩ : Alg τ), β.rel = α.rel := by
  refine ⟨⟨α.rel, α.equiv, fun c a b hab => ?_⟩, rfl⟩
  rcases Nat.eq_zero_or_pos (τ.places c) with h0 | h1
  · have e : a = b := funext fun i => (h0 ▸ i).elim0
    exact e ▸ α.equiv.refl _
  · obtain ⟨-, t, ht⟩ :=
      (h _).superset ((containsBasic_termOps (⟨M, o'⟩ : Alg τ)).op_mem c h1)
    have key : ∀ t : Term σ (Fin (τ.places c)),
        α.rel (value (A := ⟨M, o⟩) a t) (value (A := ⟨M, o⟩) b t) := fun t => by
      induction t with
      | var i => exact hab i
      | app c t ih => exact α.respects c _ _ ih
    exact (congrFun ht a).symm ▸ (congrFun ht b).symm ▸ key t
end

/-- The symbols `·`, `⁻¹`, `1`. -/
inductive GroupSym | mul | inv | one
/-- The symbols `x · y⁻¹` and `1`. -/
inductive DivSym | div | one

def groupSig : Signature := ⟨GroupSym, fun | .mul => 2 | .inv => 1 | .one => 0⟩
def divSig : Signature := ⟨DivSym, fun | .div => 2 | .one => 0⟩

def groupOp (G : Type u) [Group G] : ∀ c : groupSig.Sym, Op G (groupSig.places c)
  | .mul => fun a : Fin 2 → G => a 0 * a 1
  | .inv => fun a : Fin 1 → G => (a 0)⁻¹
  | .one => fun _ => 1

def divOp (G : Type u) [Group G] : ∀ c : divSig.Sym, Op G (divSig.places c)
  | .div => fun a : Fin 2 → G => a 0 * (a 1)⁻¹
  | .one => fun _ => 1

/-- On a group `·`, `⁻¹`, `1` have the same term operations as `x · y⁻¹` together with `1`. -/
lemma group_div (G : Type u) [Group G] : SameTermOps (groupOp G) (divOp G) := by
  let one' {k : ℕ} : Term divSig (Fin k) := .app DivSym.one Fin.elim0
  let div' {k : ℕ} (p q : Term divSig (Fin k)) : Term divSig (Fin k) :=
    .app DivSym.div (![p, q] : Fin 2 → _)
  have h₁ := isClone_termOps (⟨G, groupOp G⟩ : Alg groupSig)
  have h₂ := isClone_termOps (⟨G, divOp G⟩ : Alg divSig)
  refine fun n => Set.Subset.antisymm (termOps_subset (A := ⟨G, groupOp G⟩) h₂ ⟨?_, ?_⟩ n)
    (termOps_subset (A := ⟨G, divOp G⟩) h₁ ⟨?_, ?_⟩ n)
  · rintro (_ | _ | _) h
    · -- `x · y = x · (1 · y⁻¹)⁻¹`
      refine ⟨h, div' (.var (0 : Fin 2)) (div' one' (.var (1 : Fin 2))), funext fun a => ?_⟩
      change a (0 : Fin 2) * a (1 : Fin 2) = a (0 : Fin 2) * (1 * (a (1 : Fin 2))⁻¹)⁻¹
      simp
    · refine ⟨h, div' one' (.var (0 : Fin 1)), funext fun a => ?_⟩
      change (a (0 : Fin 1))⁻¹ = 1 * (a (0 : Fin 1))⁻¹
      simp
    · exact absurd h (by decide)
  · rintro (_ | _ | _) h b
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact ⟨le_rfl, one', rfl⟩
  · rintro (_ | _) h
    · exact ⟨h, .app GroupSym.mul (![.var (0 : Fin 2),
        .app GroupSym.inv (fun _ => .var (1 : Fin 2))] : Fin 2 → _), rfl⟩
    · exact absurd h (by decide)
  · rintro (_ | _) h b
    · exact absurd h (by decide)
    · exact ⟨le_rfl, .app GroupSym.one Fin.elim0, rfl⟩

/-- The claims of `alg.laws.clone`: `x₁` as a term in `x₁, x₂` gives `p²₁`; two terms give the same
operation exactly if the identity holds; the operations of a group and `x · y⁻¹` with `1` have the
same term operations, the same subalgebras and the same congruences; and in general algebras with
the same term operations have the same nonempty subalgebras and the same congruences. -/
theorem clone :
    (∀ A : Alg.{s,u} σ, termOp A (.var (0 : Fin 2)) = proj A (0 : Fin 2)) ∧
    (∀ (A : Alg.{s,u} σ) (n : ℕ) (t t' : Term σ (Fin n)),
      termOp A t = termOp A t' ↔ Holds A t t') ∧
    (∀ (G : Type u) [Group G], SameTermOps (groupOp G) (divOp G) ∧
      (∀ S : Set G, (∃ U : Subalg (⟨G, groupOp G⟩ : Alg groupSig), U.set = S) ↔
        ∃ U : Subalg (⟨G, divOp G⟩ : Alg divSig), U.set = S) ∧
      ∀ r : G → G → Prop, (∃ α : Cong (⟨G, groupOp G⟩ : Alg groupSig), α.rel = r) ↔
        ∃ α : Cong (⟨G, divOp G⟩ : Alg divSig), α.rel = r) ∧
    ∀ (τ : Signature.{t}) (M : Type u) (o : ∀ c : σ.Sym, Op M (σ.places c))
      (o' : ∀ c : τ.Sym, Op M (τ.places c)), SameTermOps o o' →
      (∀ S : Set M, S.Nonempty → ((∃ U : Subalg (⟨M, o⟩ : Alg σ), U.set = S) ↔
        ∃ U : Subalg (⟨M, o'⟩ : Alg τ), U.set = S)) ∧
      ∀ r : M → M → Prop, (∃ α : Cong (⟨M, o⟩ : Alg σ), α.rel = r) ↔
        ∃ α : Cong (⟨M, o'⟩ : Alg τ), α.rel = r := by
  refine ⟨fun _ => rfl, fun A n t t' => funext_iff, fun G _ => ?_, fun τ M o o' h => ⟨?_, ?_⟩⟩
  · have h := group_div G
    have h' : SameTermOps (divOp G) (groupOp G) := fun n => (h n).symm
    refine ⟨h, fun S => ⟨?_, ?_⟩, fun r => ⟨?_, ?_⟩⟩
    · rintro ⟨U, rfl⟩
      exact h.subalg U ⟨_, U.closed GroupSym.one Fin.elim0 fun i => i.elim0⟩
    · rintro ⟨U, rfl⟩
      exact h'.subalg U ⟨_, U.closed DivSym.one Fin.elim0 fun i => i.elim0⟩
    · rintro ⟨α, rfl⟩; exact h.cong α
    · rintro ⟨α, rfl⟩; exact h'.cong α
  · have h' : SameTermOps o' o := fun n => (h n).symm
    rintro S hS
    exact ⟨by rintro ⟨U, rfl⟩; exact h.subalg U hS, by rintro ⟨U, rfl⟩; exact h'.subalg U hS⟩
  · have h' : SameTermOps o' o := fun n => (h n).symm
    exact fun r => ⟨by rintro ⟨α, rfl⟩; exact h.cong α, by rintro ⟨α, rfl⟩; exact h'.cong α⟩

end Arche.Lessons.First.W2Laws.Clone
