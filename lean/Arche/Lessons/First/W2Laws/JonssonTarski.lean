import Arche.Lessons.First.W2Laws.FreeAlgebra
import Arche.Lessons.UniversalAlgebra.Birkhoff
import Mathlib.Data.Nat.Pairing

/-! # Pairs coded by single elements

The class of Jónsson and Tarski: one symbol `m` with two places, two symbols `l`, `r` with one
place, and three identities which say that `m` is a bijection from pairs to elements. Its free
algebras on one and on two elements are isomorphic. -/

namespace Arche.Lessons.First.W2Laws.JonssonTarski
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.UniversalAlgebra.Birkhoff
open Arche.Lessons.First.W2Laws.Shared
open Arche.Lessons.First.W2Laws.FreeAlgebra

/-! ## The class -/

inductive Sym | m | l | r

def sig : Signature := ⟨Sym, fun | .m => 2 | .l => 1 | .r => 1⟩

/-- The operations of an algebra of this signature. -/
def m {A : Alg.{0,0} sig} (a b : A) : A := A.op .m ![a, b]
def l {A : Alg.{0,0} sig} (a : A) : A := A.op .l ![a]
def r {A : Alg.{0,0} sig} (a : A) : A := A.op .r ![a]

/-- The terms are an algebra, so the operations also build terms. The variables are `x`, `y`. -/
abbrev Terms : Alg.{0,0} sig := T sig (Fin 2)
def x : Terms := Term.var 0
def y : Terms := Term.var 1

/-- The identities `l(m(x,y)) ≈ x`, `r(m(x,y)) ≈ y` and `m(l(x),r(x)) ≈ x`. -/
def identities : Set (Term sig (Fin 2) × Term sig (Fin 2)) :=
  {(l (m x y), x), (r (m x y), y), (m (l x) (r x), x)}

/-- The algebras in which the three identities hold. -/
def JT (A : Alg.{0,0} sig) : Prop := ∀ p ∈ identities, Holds A p.1 p.2

section
variable {A B : Alg.{0,0} sig}

lemma map_m (f : Hom A B) (a b : A) : f (m a b) = m (f a) (f b) :=
  (f.map_op .m ![a, b]).trans (congrArg (B.op .m) (by funext i; fin_cases i <;> rfl))

lemma map_l (f : Hom A B) (a : A) : f (l a) = l (f a) :=
  (f.map_op .l ![a]).trans (congrArg (B.op .l) (by funext i; fin_cases i; rfl))

lemma map_r (f : Hom A B) (a : A) : f (r a) = r (f a) :=
  (f.map_op .r ![a]).trans (congrArg (B.op .r) (by funext i; fin_cases i; rfl))

/-- The three identities, written with elements. -/
lemma jt_iff : JT A ↔ (∀ a b : A, l (m a b) = a) ∧ (∀ a b : A, r (m a b) = b) ∧
    ∀ a : A, m (l a) (r a) = a := by
  have v1 (e : Fin 2 → A) : value e (l (m x y) : Terms) = l (m (e 0) (e 1)) :=
    (map_l (evaluation e) _).trans (congrArg l (map_m (evaluation e) _ _))
  have v2 (e : Fin 2 → A) : value e (r (m x y) : Terms) = r (m (e 0) (e 1)) :=
    (map_r (evaluation e) _).trans (congrArg r (map_m (evaluation e) _ _))
  have v3 (e : Fin 2 → A) : value e (m (l x) (r x) : Terms) = m (l (e 0)) (r (e 0)) :=
    (map_m (evaluation e) _ _).trans
      (congrArg₂ m (map_l (evaluation e) _) (map_r (evaluation e) _))
  constructor
  · intro h
    refine ⟨fun a b => ?_, fun a b => ?_, fun a => ?_⟩
    · exact (v1 ![a, b]).symm.trans (h (l (m x y), x) (.inl rfl) ![a, b])
    · exact (v2 ![a, b]).symm.trans (h (r (m x y), y) (.inr (.inl rfl)) ![a, b])
    · exact (v3 ![a, a]).symm.trans (h (m (l x) (r x), x) (.inr (.inr rfl)) ![a, a])
  · rintro ⟨h1, h2, h3⟩ p (rfl | rfl | rfl) e
    · exact (v1 e).trans (h1 _ _)
    · exact (v2 e).trans (h2 _ _)
    · exact (v3 e).trans (h3 _)

/-- The identities say that `m` is a bijection from pairs to elements, with inverse `(l, r)`. -/
lemma pairs (hA : JT A) : Function.Bijective fun p : A × A => m p.1 p.2 := by
  obtain ⟨h1, h2, h3⟩ := jt_iff.mp hA
  exact Function.bijective_iff_has_inverse.mpr
    ⟨fun z => (l z, r z), fun p => Prod.ext (h1 _ _) (h2 _ _), h3⟩
end

/-! ## Step 1 -/

/-- The natural numbers with a bijection `ℕ × ℕ → ℕ` and the components of its inverse. -/
def naturals : Alg.{0,0} sig where
  carrier := ℕ
  op
  | .m, a => Nat.pair (a (0 : Fin 2)) (a (1 : Fin 2))
  | .l, a => (Nat.unpair (a (0 : Fin 1))).1
  | .r, a => (Nat.unpair (a (0 : Fin 1))).2

/-- Step 1. The class contains an infinite algebra. -/
lemma naturals_mem : JT naturals :=
  jt_iff.mpr ⟨fun a b => congrArg Prod.fst (Nat.unpair_pair a b),
    fun a b => congrArg Prod.snd (Nat.unpair_pair a b), Nat.pair_unpair⟩

/-! ## Step 2 -/

/-- Step 2. If `F` is free on `z`, it is free on `l(z)` and `r(z)`. -/
lemma free_two {F : Alg.{0,0} sig} {i : Fin 1 → F} (hF : IsFree JT F i) :
    IsFree JT F ![l (i 0), r (i 0)] := by
  refine ⟨hF.1, fun A hA a => ?_⟩
  obtain ⟨h1, h2, -⟩ := jt_iff.mp hA
  obtain ⟨-, -, h3⟩ := jt_iff.mp hF.1
  obtain ⟨f, hf, uniq⟩ := hF.2 A hA fun _ => m (a 0) (a 1)
  refine ⟨f, Fin.forall_fin_two.mpr ⟨?_, ?_⟩, fun g hg => uniq g fun j => ?_⟩
  · exact (map_l f _).trans ((congrArg l (hf 0)).trans (h1 _ _))
  · exact (map_r f _).trans ((congrArg r (hf 0)).trans (h2 _ _))
  · have g0 : g (l (i 0)) = a 0 := hg 0
    have g1 : g (r (i 0)) = a 1 := hg 1
    rw [Subsingleton.elim j 0, ← h3 (i 0), map_m, g0, g1]

/-! ## Step 3 -/

/-- The class is described by identities, so it is closed under the constructions and has free
algebras. -/
lemma has_free (X : Type) : IsFree JT (F JT X) fun z => cls JT (.var z) := by
  have c : Closed JT := closed_of_defined (E := identities) fun _ => Iff.rfl
  exact (free_unique JT X).2.1 JT (fun _ _ e h => c.iso e h) c.sub c.prod

/-- Step 3. Free algebras on one and on two elements are isomorphic. -/
lemma one_iso_two {F F' : Alg.{0,0} sig} {i : Fin 1 → F} {i' : Fin 2 → F'} (hF : IsFree JT F i)
    (hF' : IsFree JT F' i') : Isomorphic F F' := by
  obtain ⟨h, -, -, bij⟩ := (free_unique JT (Fin 2)).1 F F' _ i' (free_two hF) hF'
  exact ⟨h, bij⟩

/-! ## Where the argument breaks -/

/-- `c² = c`, so a member with at least two elements is infinite. -/
lemma member_infinite {A : Alg.{0,0} sig} (hA : JT A) (h : ∃ c d : A, c ≠ d) : Infinite A := by
  by_contra hfin
  have := not_infinite_iff_finite.mp hfin
  have : Nontrivial A := ⟨h⟩
  have e := Nat.card_congr (Equiv.ofBijective _ (pairs hA))
  rw [Nat.card_prod] at e
  have : 1 < Nat.card A := Finite.one_lt_card
  nlinarith

/-- The refuted claim `alg.laws.false-rank`: in a class described by identities with a member that
has at least two elements, free algebras on finite sets of different sizes are not isomorphic. -/
def Claim : Prop :=
  ∀ (σ : Signature.{0}) (K : Alg.{0,0} σ → Prop), IsVariety K → (∃ A, K A ∧ ∃ c d : A, c ≠ d) →
    ∀ (X Y : Type) [Finite X] [Finite Y], Nat.card X ≠ Nat.card Y →
      ∀ (F F' : Alg.{0,0} σ) (i : X → F) (i' : Y → F'), IsFree K F i → IsFree K F' i' →
        ¬ Isomorphic F F'

/-- `alg.laws.false-rank.witness`. The class `JT` is described by three identities; it has an
infinite member; an algebra that is free on one element `z` is free on the two different elements
`l(z)`, `r(z)`; free algebras on one and on two elements exist and are isomorphic. So the claim is
false. In each member `m` is a bijection from pairs to elements, and a member with at least two
elements is infinite. -/
theorem witness :
    (DefinedBy JT identities ∧ IsVariety JT) ∧
    (∃ A, JT A ∧ Infinite A) ∧
    (∀ (F : Alg.{0,0} sig) (i : Fin 1 → F), IsFree JT F i →
      IsFree JT F ![l (i 0), r (i 0)] ∧ l (i 0) ≠ r (i 0)) ∧
    (∃ (F F' : Alg.{0,0} sig) (i : Fin 1 → F) (i' : Fin 2 → F'),
      IsFree JT F i ∧ IsFree JT F' i' ∧ Isomorphic F F') ∧
    ¬ Claim ∧
    ∀ A, JT A → (Function.Bijective fun p : A × A => m p.1 p.2) ∧
      ((∃ c d : A, c ≠ d) → Infinite A) := by
  have var : IsVariety JT := (birkhoff JT).2 (Fin 2) identities fun _ => Iff.rfl
  have two : ∃ A, JT A ∧ ∃ c d : A, c ≠ d := ⟨naturals, naturals_mem, (0 : ℕ), (1 : ℕ), Nat.zero_ne_one⟩
  have iso := one_iso_two (has_free (Fin 1)) (has_free (Fin 2))
  refine ⟨⟨fun _ => Iff.rfl, var⟩, ⟨naturals, naturals_mem, inferInstanceAs (Infinite ℕ)⟩,
    fun F i hF => ⟨free_two hF, fun e => ?_⟩, ⟨_, _, _, _, has_free _, has_free _, iso⟩,
    fun claim => ?_, fun A hA => ⟨pairs hA, member_infinite hA⟩⟩
  · have inj := ((free_unique JT (Fin 2)).2.2 F _ (free_two hF)).2.1 two
    exact absurd (inj (show ![l (i 0), r (i 0)] 0 = ![l (i 0), r (i 0)] 1 from e)) (by decide)
  · exact claim sig JT var two (Fin 1) (Fin 2) (by simp) _ _ _ _ (has_free _) (has_free _) iso

end Arche.Lessons.First.W2Laws.JonssonTarski
