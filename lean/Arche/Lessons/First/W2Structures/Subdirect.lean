import Arche.Lessons.First.W2Structures.Isomorphisms
import Arche.Lessons.First.W2Structures.Products
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.Order.Zorn

/-! # Subdirect products and subdirectly irreducible algebras -/

namespace Arche.Lessons.First.W2Structures.Subdirect
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.OneClass Arche.Lessons.First.W2Structures.Isomorphisms
open Arche.Lessons.First.W2Structures.Products
universe s u v w x

variable {σ : Signature.{s}}

/-! ## The definitions -/

/-- A subalgebra of a product is a subdirect product if each projection is surjective on it. -/
def IsSubdirect {I : Type w} {A : I → Alg.{s,v} σ} (B : Subalg (prod A)) : Prop :=
  ∀ i (y : A i), ∃ z ∈ B.set, z i = y

/-- A subdirect representation: an injective homomorphism into a product whose image is a subdirect
product. -/
def IsRepresentation {A : Alg.{s,u} σ} {I : Type w} {B : I → Alg.{s,v} σ} (f : Hom A (prod B)) :
    Prop := Function.Injective f ∧ IsSubdirect f.range

/-- Whenever the intersection of a set of congruences is equality, one of them is equality. -/
def Irreducible (A : Alg.{s,v} σ) : Prop :=
  ∀ S : Set (Cong A), inter S = eqCong A → ∃ α ∈ S, α = eqCong A

lemma eqCong_le {A : Alg.{s,v} σ} (α : Cong A) : eqCong A ≤ α := by
  rintro a b (rfl : a = b)
  exact α.equiv.refl a

lemma eq_eqCong_iff {A : Alg.{s,v} σ} (α : Cong A) :
    α = eqCong A ↔ ∀ a b, α.rel a b → a = b :=
  ⟨fun e a b h => by rw [e] at h; exact h, fun h => cong_le_antisymm h (eqCong_le α)⟩

/-- The same with families instead of sets of congruences. -/
lemma irreducible_iff_family (A : Alg.{s,v} σ) : Irreducible A ↔
    ∀ (I : Type v) (α : I → Cong A), inter (Set.range α) = eqCong A → ∃ i, α i = eqCong A := by
  constructor
  · intro h I α e
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h _ e
    exact ⟨i, hi⟩
  · intro h S e
    obtain ⟨i, hi⟩ := h S Subtype.val (by rwa [Subtype.range_coe])
    exact ⟨i.1, i.2, hi⟩

/-- The components of a homomorphism into a product. -/
def component {A : Alg.{s,u} σ} {I : Type w} {B : I → Alg.{s,v} σ} (f : Hom A (prod B)) (i : I) :
    Hom A (B i) := (projection B i).comp f

lemma isSubdirect_range {A : Alg.{s,u} σ} {I : Type w} {B : I → Alg.{s,v} σ} (f : Hom A (prod B)) :
    IsSubdirect f.range ↔ ∀ i, Function.Surjective (component f i) := by
  refine forall_congr' fun i => forall_congr' fun y => ?_
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, h⟩
    exact ⟨a, h⟩
  · rintro ⟨a, h⟩
    exact ⟨f a, ⟨a, rfl⟩, h⟩

lemma injective_iff_inter {A : Alg.{s,u} σ} {I : Type w} {B : I → Alg.{s,v} σ}
    (f : Hom A (prod B)) :
    Function.Injective f ↔ inter (Set.range fun i => ker (component f i)) = eqCong A := by
  rw [eq_eqCong_iff]
  refine forall_congr' fun a => forall_congr' fun b => imp_congr ?_ Iff.rfl
  exact ((product (component f)).2.2 f fun _ => rfl).2.1 a b

/-- A surjective homomorphism is an isomorphism exactly if its kernel is equality. -/
lemma ker_eq_iff {A : Alg.{s,u} σ} {B : Alg.{s,v} σ} (f : Hom A B) :
    ker f = eqCong A ↔ Function.Injective f := eq_eqCong_iff (ker f)

/-- A family of congruences whose intersection is equality gives a subdirect representation. -/
lemma representation_of_family {A : Alg.{s,v} σ} {I : Type w} (α : I → Cong A) :
    IsRepresentation (tuple fun i => (α i).proj) ↔ inter (Set.range α) = eqCong A := by
  have e : (fun i => ker (component (tuple fun i => (α i).proj) i)) = α :=
    funext fun i => ker_proj (α i)
  rw [IsRepresentation, injective_iff_inter, e, and_iff_left]
  exact (isSubdirect_range _).mpr fun i => (α i).proj_surjective

/-- `A` is subdirectly irreducible exactly if in each subdirect representation one component is an
isomorphism. -/
lemma irreducible_iff_representation (A : Alg.{s,v} σ) : Irreducible A ↔
    ∀ (I : Type v) (B : I → Alg.{s,v} σ) (f : Hom A (prod B)), IsRepresentation f →
      ∃ i, IsIso (component f i) := by
  rw [irreducible_iff_family]
  constructor
  · intro h I B f hf
    obtain ⟨i, hi⟩ := h I _ ((injective_iff_inter f).mp hf.1)
    exact ⟨i, (isIso_iff _).mpr ⟨(ker_eq_iff _).mp hi, (isSubdirect_range f).mp hf.2 i⟩⟩
  · intro h I α e
    obtain ⟨i, hi⟩ := h I _ _ ((representation_of_family α).mpr e)
    refine ⟨i, ?_⟩
    rw [← ker_proj (α i)]
    exact (ker_eq_iff _).mpr ((isIso_iff _).mp hi).1

/-- With at most one element the empty family does it. -/
lemma not_irreducible_of_subsingleton (A : Alg.{s,v} σ) (h : ∀ a b : A, a = b) :
    ¬ Irreducible A := by
  intro k
  obtain ⟨α, hα, -⟩ := k ∅ ((eq_eqCong_iff _).mpr fun a b _ => h a b)
  exact hα

/-! ## The integers -/

/-- The map from `ℤ` into the product of the rings `ℤ/p` for the primes `p` in `P`. -/
def residue (P : Set ℕ) : Hom (ringAlg ℤ) (prod fun p : P => ringAlg (ZMod p.1)) :=
  tuple fun p => ringHom (Int.castRingHom (ZMod p.1))

/-- Only `0` is divisible by infinitely many primes. -/
lemma residue_representation {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime) (hi : P.Infinite) :
    IsRepresentation (residue P) := by
  constructor
  · intro (a : ℤ) (b : ℤ) h
    by_contra ne
    have h0 : (a - b).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr ne)
    refine hi ((a - b).natAbs.primeFactors.finite_toSet.subset fun p hp => ?_)
    refine Nat.mem_primeFactors.mpr ⟨hP p hp, ?_, h0⟩
    have e : ((a : ℤ) : ZMod p) = (b : ℤ) := congrFun h ⟨p, hp⟩
    refine Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_)
    rw [Int.cast_sub, e, sub_self]
  · exact (isSubdirect_range _).mpr fun p => ZMod.intCast_surjective

lemma residue_component_not_injective {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime) (p : P) :
    ¬ Function.Injective (component (residue P) p) := by
  intro h
  have e : ((p.1 : ℤ) : ZMod p.1) = ((0 : ℤ) : ZMod p.1) := by simp
  have : (p.1 : ℤ) = 0 := h e
  exact (hP p.1 p.2).ne_zero (by exact_mod_cast this)

/-- The product of the rings `ℤ/p` is uncountable: it contains the subsets of the set of primes. -/
lemma product_uncountable {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime) (hi : P.Infinite) :
    Uncountable (∀ p : P, ZMod p.1) := by
  classical
  have : Infinite P := hi.to_subtype
  have inj : Function.Injective fun (S : Set P) (p : P) => if p ∈ S then (1 : ZMod p.1) else 0 := by
    intro S T h
    ext p
    have : Fact p.1.Prime := ⟨hP p.1 p.2⟩
    have e : (if p ∈ S then (1 : ZMod p.1) else 0) = if p ∈ T then (1 : ZMod p.1) else 0 :=
      congrFun h p
    by_cases hS : p ∈ S <;> by_cases hT : p ∈ T <;> simp_all
  -- a countable product would give an injective map from the subsets of `P` to `P`
  refine ⟨fun hc => ?_⟩
  obtain ⟨g, hg⟩ := (inj.countable).exists_injective_nat
  exact Function.cantor_injective _ ((Infinite.natEmbedding P).injective.comp hg)

/-- `alg.structures.subdirect`. The factors of a subdirect representation are quotients; families of
congruences with intersection equality give subdirect representations; the two descriptions of
subdirectly irreducible algebras agree; an algebra with at most one element is not subdirectly
irreducible; and `ℤ` is a subdirect product of the rings `ℤ/p`, no component is an isomorphism, `ℤ` is
not subdirectly irreducible, and its image is countable in an uncountable product. -/
theorem subdirect :
    (∀ (A : Alg.{s,v} σ) (I : Type w) (B : I → Alg.{s,x} σ) (f : Hom A (prod B)),
      IsRepresentation f → ∀ i, Isomorphic (ker (component f i)).quotient (B i)) ∧
    (∀ (A : Alg.{s,v} σ) (I : Type w) (α : I → Cong A),
      IsRepresentation (tuple fun i => (α i).proj) ↔ inter (Set.range α) = eqCong A) ∧
    (∀ A : Alg.{s,v} σ, (Irreducible A ↔ ∀ (I : Type v) (α : I → Cong A),
        inter (Set.range α) = eqCong A → ∃ i, α i = eqCong A) ∧
      (Irreducible A ↔ ∀ (I : Type v) (B : I → Alg.{s,v} σ) (f : Hom A (prod B)),
        IsRepresentation f → ∃ i, IsIso (component f i)) ∧
      ((∀ a b : A, a = b) → ¬ Irreducible A)) ∧
    IsRepresentation (residue {p | p.Prime}) ∧
    (∀ p, ¬ Function.Injective (component (residue {p | p.Prime}) p)) ∧
    ¬ Irreducible (ringAlg ℤ) ∧
    (Set.range (residue {p | p.Prime})).Countable ∧
    Uncountable (prod fun p : {p : ℕ | p.Prime} => ringAlg (ZMod p.1)) := by
  have rep := residue_representation (P := {p | p.Prime}) (fun _ h => h) Nat.infinite_setOfPred_prime
  have non := residue_component_not_injective (P := {p | p.Prime}) (fun _ h => h)
  refine ⟨fun A I B f hf i => ?_, fun A I α => representation_of_family α,
    fun A => ⟨irreducible_iff_family A, irreducible_iff_representation A,
      not_irreducible_of_subsingleton A⟩, rep, non, fun h => ?_, ?_,
    product_uncountable (fun _ h => h) Nat.infinite_setOfPred_prime⟩
  · have sur := (isSubdirect_range f).mp hf.2 i
    let F := (ker (component f i)).factor (component f i) fun _ _ => id
    have hF (a : A) : F ((ker (component f i)).proj a) = component f i a := rfl
    exact ⟨F, (factor_injective_iff hF).mpr rfl, fun y => (sur y).imp' _ fun a h => (hF a).trans h⟩
  · obtain ⟨p, hp⟩ := (irreducible_iff_representation _).mp h _ _ _ rep
    exact non p ((isIso_iff _).mp hp).1
  · have : Countable (ringAlg ℤ) := inferInstanceAs (Countable ℤ)
    exact Set.countable_range _

/-! ## Birkhoff's theorem -/
section
variable (A : Alg.{s,v} σ)

/-- Step 1. Subdirectly irreducible means that there is a least congruence other than equality. -/
lemma irreducible_iff_least :
    Irreducible A ↔ ∃ μ : Cong A, μ ≠ eqCong A ∧ ∀ β, β ≠ eqCong A → μ ≤ β := by
  constructor
  · intro h
    refine ⟨inter {β | β ≠ eqCong A}, fun e => ?_, fun β hβ a b r => r β hβ⟩
    obtain ⟨α, hα, e'⟩ := h _ e
    exact hα e'
  · rintro ⟨μ, hμ, least⟩ S e
    by_contra k
    push Not at k
    -- each member of `S` contains `μ`, and so does the intersection
    have : μ ≤ inter S := fun a b r α hα => least α (k α hα) a b r
    exact hμ (cong_le_antisymm (e ▸ this) (eqCong_le μ))

variable {A}

instance : PartialOrder (Cong A) where
  le_refl := cong_le_refl
  le_trans _ _ _ h k a b r := k a b (h a b r)
  le_antisymm _ _ := cong_le_antisymm

/-- Step 2. The union of a nonempty chain of congruences. -/
def chainUnion (C : Set (Cong A)) (hC : IsChain (· ≤ ·) C) (hn : C.Nonempty) : Cong A where
  rel a b := ∃ α ∈ C, α.rel a b
  equiv := by
    refine ⟨fun a => hn.imp fun α h => ⟨h, α.equiv.refl a⟩,
      fun ⟨α, h, r⟩ => ⟨α, h, α.equiv.symm r⟩, ?_⟩
    rintro a b c ⟨α, hα, r⟩ ⟨β, hβ, t⟩
    rcases hC.total hα hβ with h | h
    · exact ⟨β, hβ, β.equiv.trans (h _ _ r) t⟩
    · exact ⟨α, hα, α.equiv.trans r (h _ _ t)⟩
  respects c a b h := by
    -- one member contains the first `k` pairs
    have : ∀ k ≤ σ.places c, ∃ α ∈ C, ∀ i : Fin (σ.places c), i.1 < k → α.rel (a i) (b i) := by
      intro k
      induction k with
      | zero => exact fun _ => hn.imp fun α h => ⟨h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      | succ k ih =>
        intro hk
        obtain ⟨α, hα, r⟩ := ih (by omega)
        obtain ⟨β, hβ, t⟩ := h ⟨k, hk⟩
        rcases hC.total hα hβ with l | l
        · refine ⟨β, hβ, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact l _ _ (r i hi)
          · obtain rfl : i = ⟨k, hk⟩ := Fin.ext hi
            exact t
        · refine ⟨α, hα, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact r i hi
          · obtain rfl : i = ⟨k, hk⟩ := Fin.ext hi
            exact l _ _ t
    obtain ⟨α, hα, r⟩ := this _ le_rfl
    exact ⟨α, hα, α.respects c a b fun i => r i i.2⟩

/-- Step 3. A congruence that is maximal among those without the pair `(a, b)`. -/
lemma exists_maximal {a b : A} (h : a ≠ b) : ∃ α : Cong A, Maximal (fun α => ¬ α.rel a b) α := by
  refine (zorn_le_nonempty₀ {α : Cong A | ¬ α.rel a b} ?_ (eqCong A) h).imp fun _ k => k.2
  intro C hC chain β hβ
  refine ⟨chainUnion C chain ⟨β, hβ⟩, ?_, fun α hα c d r => ⟨α, hα, r⟩⟩
  rintro ⟨α, hα, r⟩
  exact hC hα r

/-- Step 4. Its quotient is subdirectly irreducible. -/
lemma irreducible_quotient {a b : A} {α : Cong A} (h : Maximal (fun α => ¬ α.rel a b) α) :
    Irreducible α.quotient := by
  have pair (γ : Cong α.quotient) (hγ : γ ≠ eqCong α.quotient) :
      γ.rel (α.proj a) (α.proj b) := by
    -- `γ` is `β/α` for a congruence `β` that contains `α`
    obtain ⟨⟨β, hβ⟩, rfl⟩ := (over_bijective α).2 γ
    change (overCong hβ).rel _ _
    rw [over_rel]
    by_contra k
    have e : β ≤ α := h.2 k hβ
    refine hγ ((eq_eqCong_iff _).mpr fun p q r => ?_)
    obtain ⟨c, rfl⟩ := α.proj_surjective p
    obtain ⟨d, rfl⟩ := α.proj_surjective q
    exact (α.proj_eq c d).mpr (e c d ((over_rel hβ c d).mp r))
  refine (irreducible_iff_least _).mpr
    ⟨inter {γ | γ ≠ eqCong α.quotient}, fun e => ?_, fun β hβ p q r => r β hβ⟩
  have : (inter {γ | γ ≠ eqCong α.quotient}).rel (α.proj a) (α.proj b) := fun γ hγ => pair γ hγ
  exact h.1 ((α.proj_eq a b).mp ((eq_eqCong_iff _).mp e _ _ this))

/-- Step 5. All pairs of different elements together. -/
lemma birkhoff (A : Alg.{s,v} σ) : ∃ (I : Type v) (α : I → Cong A),
    (∀ i, Irreducible (α i).quotient) ∧ inter (Set.range α) = eqCong A := by
  have ex (p : {p : A × A // p.1 ≠ p.2}) := exists_maximal p.2
  choose α hα using ex
  refine ⟨_, α, fun p => irreducible_quotient (hα p), (eq_eqCong_iff _).mpr fun a b r => ?_⟩
  by_contra ne
  exact (hα ⟨(a, b), ne⟩).1 (r _ ⟨_, rfl⟩)
end

/-- A homomorphism that is injective is an isomorphism onto its image. -/
lemma isomorphic_range {A : Alg.{s,u} σ} {B : Alg.{s,v} σ} (f : Hom A B)
    (h : Function.Injective f) : Isomorphic A f.range.alg :=
  ⟨⟨fun a => ⟨f a, a, rfl⟩, fun c a => Subtype.ext (f.map_op c a)⟩,
    fun _ _ e => h (congrArg Subtype.val e), fun ⟨_, a, e⟩ => ⟨a, Subtype.ext e⟩⟩

/-- `alg.structures.irreducible-pieces.proof`. (a) `A` is subdirectly irreducible if and only if
there is a least congruence among those other than equality. (b) For `a ≠ b` there is a congruence
that does not relate them and whose quotient is subdirectly irreducible. (c) `A` is isomorphic to a
subdirect product of a family of subdirectly irreducible quotients of `A`. -/
theorem irreducible_pieces (A : Alg.{s,v} σ) :
    (Irreducible A ↔ ∃ μ : Cong A, μ ≠ eqCong A ∧ ∀ β, β ≠ eqCong A → μ ≤ β) ∧
    (∀ a b : A, a ≠ b → ∃ α : Cong A, ¬ α.rel a b ∧ Irreducible α.quotient) ∧
    ∃ (I : Type v) (α : I → Cong A), (∀ i, Irreducible (α i).quotient) ∧
      ∃ B : Subalg (prod fun i => (α i).quotient), IsSubdirect B ∧ Isomorphic A B.alg := by
  refine ⟨irreducible_iff_least A, fun a b h => ?_, ?_⟩
  · obtain ⟨α, hα⟩ := exists_maximal h
    exact ⟨α, hα.1, irreducible_quotient hα⟩
  · obtain ⟨I, α, irr, e⟩ := birkhoff A
    obtain ⟨inj, sub⟩ := (representation_of_family α).mpr e
    exact ⟨I, α, irr, _, sub, isomorphic_range _ inj⟩

/-- The remark in `alg.structures.irreducible-pieces.proof`: `ℤ` is also a subdirect product of the
rings `ℤ/p` for all but finitely many primes `p`. -/
theorem integers_many_ways (E : Set ℕ) (hE : E.Finite) :
    IsRepresentation (residue ({p | p.Prime} \ E)) :=
  residue_representation (fun _ h => h.1) (Nat.infinite_setOfPred_prime.sdiff hE)

end Arche.Lessons.First.W2Structures.Subdirect
