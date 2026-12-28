import Arche.Lessons.TruthInStructures.Stone
import Arche.Lessons.NoncommutativeRings.SmallPowers
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Boolean algebras are rings

The two constructions of `alg.points.boolean-ring`, as definitions `toRing` and `toBool`, and the
prime ideals. Filters, ultrafilters and the space `Point B` are those of the certificate of
`logic.models.stone`.
-/

namespace Arche.Lessons.Next.N9Points.Rings

open Arche.Lessons.TruthInStructures.Stone

universe u

/-! ### Step 1: count modulo two at each point -/

section FromAlgebra

variable {B : Type u} [BooleanAlgebra B]

open Classical in
/-- The map `S → ℤ/2` that has the value `1` on `S_a` and `0` outside. -/
noncomputable def ind (a : B) (x : Point B) : ZMod 2 := if x ∈ basic a then 1 else 0

lemma ind_injective : Function.Injective (ind (B := B)) := by
  intro a b e
  refine inj (Set.ext fun x => ?_)
  have := congrFun e x
  unfold ind at this
  by_cases ha : x ∈ basic a <;> by_cases hb : x ∈ basic b <;> simp_all

lemma ind_mul (a b : B) : ind (a ⊓ b) = ind a * ind b := by
  funext x
  have e : x ∈ basic (a ⊓ b) ↔ x ∈ basic a ∧ x ∈ basic b := by rw [meet]; rfl
  by_cases ha : x ∈ basic a <;> by_cases hb : x ∈ basic b <;> simp [ind, e, ha, hb]

lemma ind_add (a b : B) : ind (a ⊓ bᶜ ⊔ aᶜ ⊓ b) = ind a + ind b := by
  funext x
  have e : x ∈ basic (a ⊓ bᶜ ⊔ aᶜ ⊓ b) ↔
      x ∈ basic a ∧ ¬ x ∈ basic b ∨ ¬ x ∈ basic a ∧ x ∈ basic b := by
    rw [joinB, meet, meet, complB, complB]; rfl
  by_cases ha : x ∈ basic a <;> by_cases hb : x ∈ basic b <;> simp [ind, e, ha, hb]
  exact (show (0 : ZMod 2) = 1 + 1 by decide)

lemma ind_top : ind (⊤ : B) = 1 := funext fun x => ite_eq_left x.property.one

lemma ind_bot : ind (⊥ : B) = 0 := funext fun x => ite_eq_right x.property.zero

lemma ind_twice (a : B) : ind a + ind a = 0 := by
  funext x
  exact (show ∀ z : ZMod 2, z + z = 0 by decide) _

/-- The ring of a Boolean algebra: `a + b = (a ∧ b') ∨ (a' ∧ b)` and `ab = a ∧ b`. The laws hold
since they hold for maps to `ℤ/2`. -/
@[reducible] def toRing (B : Type u) [BooleanAlgebra B] : CommRing B :=
  letI : Add B := ⟨fun a b => a ⊓ bᶜ ⊔ aᶜ ⊓ b⟩
  letI : Mul B := ⟨fun a b => a ⊓ b⟩
  letI : Neg B := ⟨fun a => a⟩
  letI : Zero B := ⟨⊥⟩
  letI : One B := ⟨⊤⟩
  have add (a b : B) : ind (a + b) = ind a + ind b := ind_add a b
  have mul (a b : B) : ind (a * b) = ind a * ind b := ind_mul a b
  have zero : ind (0 : B) = 0 := ind_bot
  have one : ind (1 : B) = 1 := ind_top
  CommRing.ofMinimalAxioms
    (fun a b c => ind_injective (by simp only [add, add_assoc]))
    (fun a => ind_injective (by rw [add, zero, zero_add]))
    (fun a => ind_injective (by rw [add, zero]; exact ind_twice a))
    (fun a b c => ind_injective (by simp only [mul, mul_assoc]))
    (fun a b => ind_injective (by rw [mul, mul, mul_comm]))
    (fun a => ind_injective (by rw [mul, one, one_mul]))
    (fun a b c => ind_injective (by simp only [mul, add, mul_add]))

lemma toRing_sq (a : B) : letI := toRing B; a ^ 2 = a := by
  let := toRing B
  rw [sq]
  exact inf_idem a

end FromAlgebra

/-! ### Step 2: from the ring to the algebra -/

section FromRing

section Laws

variable {R : Type u} [CommRing R] (h : ∀ a : R, a * a = a) (two : ∀ a : R, a + a = 0)
include two

lemma cc (a : R) : 1 + (1 + a) = a := by linear_combination two 1

/-- `a ∨ b = (a' ∧ b')'`. -/
lemma join_eq (a b : R) : a + b + a * b = 1 + (1 + a) * (1 + b) := by
  linear_combination -two 1

lemma join_assoc (a b c : R) :
    (a + b + a * b) + c + (a + b + a * b) * c = a + (b + c + b * c) + a * (b + c + b * c) := by
  rw [join_eq two (a + b + a * b), join_eq two a (b + c + b * c), join_eq two a b,
    join_eq two b c, cc two, cc two, mul_assoc]

include h

lemma absorb (a b : R) : a * (a + b + a * b) = a := by
  linear_combination (1 + b) * h a + two (a * b)

/-- The other absorption law, with complements. -/
lemma absorb' (a b : R) : a + a * b + a * (a * b) = a := by
  have e : a * b = 1 + ((1 + a) + (1 + b) + (1 + a) * (1 + b)) := by
    rw [join_eq two (1 + a), cc two, cc two, cc two]
  rw [join_eq two a (a * b), e, cc two, absorb h two, cc two]

omit two in
lemma distrib (a b c : R) :
    a * (b + c + b * c) = a * b + a * c + (a * b) * (a * c) := by
  linear_combination -(b * c) * h a

end Laws

/-- A ring with `a² = a` is commutative, by `ring.noncomm.small-powers`. -/
@[reducible] def comm {R : Type u} [Ring R] (h : ∀ a : R, a ^ 2 = a) : CommRing R :=
  { ‹Ring R› with mul_comm := (NoncommutativeRings.SmallPowers.squares h).1 }

/-- The Boolean algebra of a ring with `a² = a`: `a ∧ b = ab`, `a ∨ b = a + b + ab`, `a' = 1 + a`. -/
@[reducible] def toBool {R : Type u} [Ring R] (h : ∀ a : R, a ^ 2 = a) : BooleanAlgebra R :=
  letI := comm h
  have two : ∀ a : R, a + a = 0 := (NoncommutativeRings.SmallPowers.squares h).2
  have idem : ∀ a : R, a * a = a := fun a => (sq a).symm.trans (h a)
  letI : Max R := ⟨fun a b => a + b + a * b⟩
  letI : Min R := ⟨fun a b => a * b⟩
  letI : Lattice R := Lattice.mk'
    (fun a b => show a + b + a * b = b + a + b * a by rw [add_comm a, mul_comm a])
    (join_assoc two) mul_comm mul_assoc (absorb' idem two) (absorb idem two)
  letI : DistribLattice R := DistribLattice.ofInfSupLe fun a b c =>
    le_of_eq (distrib idem a b c)
  { ‹DistribLattice R› with
    compl := fun a => 1 + a
    top := 1
    bot := 0
    le_top := fun a => sup_eq_right.mp (show a + 1 + a * 1 = 1 by linear_combination two a)
    bot_le := fun a => sup_eq_right.mp (show 0 + a + 0 * a = a by ring)
    inf_compl_le_bot := fun a => le_of_eq (show a * (1 + a) = 0 by
      linear_combination idem a + two a)
    top_le_sup_compl := fun a => le_of_eq (show 1 = a + (1 + a) + a * (1 + a) by
      linear_combination -idem a - two a - two a) }

end FromRing

/-! ### Step 3: there and back -/

/-- Begin with the ring: `ab' ∨ a'b = a(1+b) + (1+a)b + 0 = a + b`. -/
lemma ring_back {R : Type u} [inst : Ring R] (h : ∀ a : R, a ^ 2 = a) :
    (@toRing R (toBool h)).toRing = inst := by
  have two : ∀ a : R, a + a = 0 := (NoncommutativeRings.SmallPowers.squares h).2
  have idem : ∀ a : R, a * a = a := fun a => (sq a).symm.trans (h a)
  refine Ring.ext (funext fun a => funext fun b => ?_) rfl
  let := comm h
  change a * (1 + b) + (1 + a) * b + a * (1 + b) * ((1 + a) * b) = a + b
  have z : a * (1 + a) = 0 := by linear_combination idem a + two a
  linear_combination two (a * b) + (1 + b) * b * z

/-- Begin with the algebra: `1 + a` is the old complement. -/
lemma one_add_eq {B : Type u} [BooleanAlgebra B] (a : B) :
    letI := toRing B; 1 + a = aᶜ := by
  change ⊤ ⊓ aᶜ ⊔ ⊤ᶜ ⊓ a = aᶜ
  simp

lemma algebra_back_sup {B : Type u} [BooleanAlgebra B] (a b : B) :
    letI := toRing B; a + b + a * b = a ⊔ b := by
  let := toRing B
  have two : ∀ a : B, a + a = 0 := (NoncommutativeRings.SmallPowers.squares toRing_sq).2
  rw [join_eq two, one_add_eq, one_add_eq, one_add_eq]
  change (aᶜ ⊓ bᶜ)ᶜ = a ⊔ b
  rw [compl_inf, compl_compl, compl_compl]

/-- A Boolean algebra is determined by its suprema and its complement. -/
lemma algebra_ext {α : Type u} {A A' : BooleanAlgebra α}
    (hs : ∀ a b, A.sup a b = A'.sup a b) (hc : ∀ a, A.compl a = A'.compl a) : A = A' := by
  have hle : ∀ a b, A.le a b ↔ A'.le a b := fun a b => by
    have l := @sup_eq_right α A.toSemilatticeSup a b
    have r := @sup_eq_right α A'.toSemilatticeSup a b
    exact l.symm.trans ((by rw [← show A.sup a b = A'.sup a b from hs a b] :
      A.sup a b = b ↔ A'.sup a b = b).trans r)
  have hd : A.toDistribLattice = A'.toDistribLattice := by
    have l : A.toDistribLattice.toLattice = A'.toDistribLattice.toLattice := Lattice.ext hle
    generalize A.toDistribLattice = d at l
    generalize A'.toDistribLattice = d' at l
    cases d
    cases d'
    cases l
    rfl
  have ht : A.top = A'.top := A'.le_antisymm _ _ (A'.le_top _) ((hle _ _).mp (A.le_top _))
  have hb : A.bot = A'.bot := A'.le_antisymm _ _ ((hle _ _).mp (A.bot_le _)) (A'.bot_le _)
  have hd' : A.sdiff = A'.sdiff := funext fun a => funext fun b => by
    refine (A.sdiff_eq a b).trans (Eq.trans ?_ (A'.sdiff_eq a b).symm)
    change A.inf a (A.compl b) = A'.inf a (A'.compl b)
    rw [hc, show A.inf = A'.inf from congrArg (fun d => d.inf) hd]
  have hi : A.himp = A'.himp := funext fun a => funext fun b => by
    refine (A.himp_eq a b).trans (Eq.trans ?_ (A'.himp_eq a b).symm)
    change A.sup b (A.compl a) = A'.sup b (A'.compl a)
    rw [hc, hs]
  have hc' : A.compl = A'.compl := funext hc
  rcases A with @⟨d, ⟨c⟩, ⟨s⟩, ⟨i⟩, ⟨t⟩, ⟨b⟩, _⟩
  rcases A' with @⟨d', ⟨c'⟩, ⟨s'⟩, ⟨i'⟩, ⟨t'⟩, ⟨b'⟩, _⟩
  dsimp only at hd ht hb hd' hi hc'
  subst hd ht hb hd' hi hc'
  rfl

lemma algebra_back {B : Type u} [inst : BooleanAlgebra B] :
    @toBool B (toRing B).toRing toRing_sq = inst :=
  algebra_ext algebra_back_sup one_add_eq

/-! ### Step 4: prime ideals -/

section Prime

variable {B : Type u} [BooleanAlgebra B]

/-- `P` is a prime ideal of the ring `toRing B`. -/
def IsPrimeIdeal (P : Set B) : Prop :=
  letI := toRing B
  ∃ I : Ideal B, I.IsPrime ∧ (I : Set B) = P

lemma ultra_of_prime {P : Set B} (hP : IsPrimeIdeal P) : Ultra Pᶜ := by
  let := toRing B
  obtain ⟨I, hI, rfl⟩ := hP
  have one : (1 : B) ∉ I := fun m => hI.ne_top ((Ideal.eq_top_iff_one I).mpr m)
  refine ⟨⟨one, fun m => m I.zero_mem, fun {a b} ha hb m => ?_, fun {a b} ha l m => ha ?_⟩,
    fun a => ?_⟩
  · exact (hI.mem_or_mem (show a * b ∈ I from m)).elim ha hb
  · have e : a = a * b := (inf_eq_left.mpr l).symm
    rw [SetLike.mem_coe, e]
    exact I.mul_mem_left a m
  · -- `a + a' = 1` does not belong to `P`
    by_contra! n
    have ha : a ∈ I := not_not.mp n.1
    have hb : aᶜ ∈ I := not_not.mp n.2
    apply one
    have e : a + aᶜ = 1 := by
      change a ⊓ aᶜᶜ ⊔ aᶜ ⊓ aᶜ = ⊤
      simp
    rw [← e]
    exact I.add_mem ha hb

lemma prime_of_ultra {P : Set B} (h : Ultra Pᶜ) : IsPrimeIdeal P := by
  let := toRing B
  have down {a b : B} (hb : b ∈ P) (l : a ≤ b) : a ∈ P := by
    by_contra ha
    exact h.up ha l hb
  have compl_of {a : B} (ha : a ∈ P) : aᶜ ∈ Pᶜ := (h.either a).resolve_left fun n => n ha
  have join {a b : B} (ha : a ∈ P) (hb : b ∈ P) : a ⊔ b ∈ P := by
    by_contra n
    refine exclusive h.toProper n ?_
    rw [compl_sup]
    exact h.meet (compl_of ha) (compl_of hb)
  let I : Ideal B :=
    { carrier := P
      zero_mem' := not_not.mp h.zero
      add_mem' := fun {a b} ha hb => down (join ha hb)
        (show a ⊓ bᶜ ⊔ aᶜ ⊓ b ≤ a ⊔ b from sup_le_sup inf_le_left inf_le_right)
      smul_mem' := fun c a ha => down ha (show c ⊓ a ≤ a from inf_le_right) }
  refine ⟨I, ⟨?_, fun {a b} m => ?_⟩, rfl⟩
  · exact fun e => h.one ((Ideal.eq_top_iff_one I).mp e)
  · by_contra! n
    exact h.meet (a := a) (b := b) n.1 n.2 m

end Prime

/-- `alg.points.boolean-ring.proof`.
(a) The operations `a + b = (a ∧ b') ∨ (a' ∧ b)` and `ab = a ∧ b` are those of a commutative ring
`toRing B` with `1`, and `a² = a`.
(b) For a ring with `1` in which `a² = a`, the operations `ab`, `a + b + ab`, `1 + a` are those of a
Boolean algebra `toBool h`; the two constructions undo each other, as equalities of structures.
(c) If `0 ≠ 1`, a set is a prime ideal of `toRing B` iff its complement is an ultrafilter. -/
theorem boolean_ring :
    (∀ (B : Type u) [BooleanAlgebra B], letI := toRing B
      (∀ a b : B, a + b = a ⊓ bᶜ ⊔ aᶜ ⊓ b) ∧ (∀ a b : B, a * b = a ⊓ b) ∧
      (0 : B) = ⊥ ∧ (1 : B) = ⊤ ∧ ∀ a : B, a ^ 2 = a) ∧
    (∀ (R : Type u) [Ring R] (h : ∀ a : R, a ^ 2 = a), letI := toBool h
      (∀ a b : R, a ⊓ b = a * b) ∧ (∀ a b : R, a ⊔ b = a + b + a * b) ∧
      (∀ a : R, aᶜ = 1 + a) ∧ (⊥ : R) = 0 ∧ (⊤ : R) = 1) ∧
    (∀ (R : Type u) [inst : Ring R] (h : ∀ a : R, a ^ 2 = a),
      (@toRing R (toBool h)).toRing = inst) ∧
    (∀ (B : Type u) [inst : BooleanAlgebra B], @toBool B (toRing B).toRing toRing_sq = inst) ∧
    (∀ (B : Type u) [BooleanAlgebra B] [Nontrivial B] (P : Set B),
      IsPrimeIdeal P ↔ Ultra Pᶜ) :=
  ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, toRing_sq⟩,
    fun _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl⟩,
    fun _ _ h => ring_back h, fun _ _ => algebra_back,
    fun _ _ _ _ => ⟨ultra_of_prime, prime_of_ultra⟩⟩

end Arche.Lessons.Next.N9Points.Rings
