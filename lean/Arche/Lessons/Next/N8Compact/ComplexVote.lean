import Arche.Lessons.Transcendental.Steinitz

/-!
# The complex numbers are the result of a vote

Certificate for `logic.compact.complex-vote.proof`.
-/

namespace Arche.Lessons.Next.N8Compact.ComplexVote

open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.Field Cardinal Set Filter

/-- `K_p`: an algebraic closure of the field with `p` elements. -/
abbrev K (p : Nat.Primes) : Type :=
  haveI : Fact p.val.Prime := ⟨p.2⟩
  AlgebraicClosure (ZMod p.val)

instance prime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

noncomputable instance ring (p : Nat.Primes) : CompatibleRing (K p) := compatibleRingOfRing _

noncomputable instance complex : CompatibleRing ℂ := compatibleRingOfRing _

instance char (p : Nat.Primes) : CharP (K p) p.val :=
  charP_of_injective_algebraMap (algebraMap (ZMod p.val) (K p)).injective _

variable (U : Ultrafilter Nat.Primes)

/-- The ultraproduct of the fields `K_p`. -/
abbrev Ultra : Type := (U : Filter Nat.Primes).Product K

/-- The class of a family. -/
def cls (x : ∀ p, K p) : Ultra U := Quotient.mk _ x

variable {U}

theorem cls_eq {x y : ∀ p, K p} : cls U x = cls U y ↔ ∀ᶠ p in U, x p = y p := Quotient.eq''

/-- What holds with finitely many exceptions holds in the vote. -/
theorem eventually (hU : ∀ E : Set Nat.Primes, E.Finite → E ∉ U) {P : Nat.Primes → Prop}
    (h : {p | ¬ P p}.Finite) : ∀ᶠ p in U, P p :=
  Ultrafilter.compl_notMem_iff.1 (hU _ h)

/-! ### Step 1 -/

/-- The ultraproduct satisfies the axioms of algebraically closed fields of characteristic `0`: the
theorem of Łoś is applied to each axiom. -/
theorem axioms_true (hU : ∀ E : Set Nat.Primes, E.Finite → E ∉ U) : Ultra U ⊨ Theory.ACF 0 := by
  refine (Theory.model_iff _).2 fun φ hφ => (Ultraproduct.sentence_realize φ).2 ?_
  rw [Theory.ACF, Theory.fieldOfChar, ite_eq_left rfl] at hφ
  rcases hφ with (h | ⟨q, hq, rfl⟩) | ⟨n, hn, rfl⟩
  · -- an axiom of fields
    have h1 : ∀ p, K p ⊨ φ := fun p => Theory.realize_sentence_of_mem Theory.field h
    exact Eventually.of_forall h1
  · -- `q · 1 = 0` is true only in `K_q`
    have h1 : ∀ p : Nat.Primes, ¬ K p ⊨ ∼(eqZero q) → p = ⟨q, hq⟩ := by
      intro p hp
      have h2 : K p ⊨ eqZero q := by_contra fun h => hp ((Sentence.realize_not (K p)).2 h)
      have h3 : (q : K p) = 0 := (realize_eqZero q _).1 h2
      exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hq).1
        ((CharP.cast_eq_zero_iff (K p) p.val q).1 h3))
    exact eventually hU ((finite_singleton _).subset h1)
  · -- polynomials of degree `n` with leading coefficient `1` have roots
    refine Eventually.of_forall fun p => (realize_genericMonicPolyHasRoot n).2 ?_
    rintro ⟨f, _, rfl⟩
    exact IsAlgClosed.exists_root f (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.1 hn))

/-! ### Step 2 -/

instance countable (p : Nat.Primes) : Countable (K p) := by
  have h := Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p.val) (K p)
  rw [← mk_le_aleph0_iff]
  exact h.trans (max_le mk_le_aleph0 le_rfl)

/-- The ultraproduct has at most the size of `ℕ^ℕ`. -/
theorem at_most : #(Ultra U) ≤ 𝔠 := by
  choose f hf using fun p => exists_injective_nat (K p)
  have h1 : #(∀ p, K p) ≤ #(Nat.Primes → ℕ) :=
    mk_le_of_injective (f := fun x p => f p (x p)) fun x y h =>
      funext fun p => hf p (congrFun h p)
  have h2 : #(Nat.Primes → ℕ) = 𝔠 := by simp
  have h3 : Function.Surjective (cls U) := Quotient.mk_surjective
  exact (mk_le_of_surjective h3).trans (h1.trans h2.le)

/-! ### Step 3 -/

/-- The number `n` of the prime `p = p_n`, counted from `1`. -/
def place (p : Nat.Primes) : ℕ := Nat.count Nat.Prime p.val + 1

theorem place_injective : Function.Injective place := fun p q h =>
  Subtype.ext (Nat.count_injective p.2 q.2 (Nat.succ_injective h))

/-- There are as many classes as sequences of zeros and ones. -/
theorem at_least (hU : ∀ E : Set Nat.Primes, E.Finite → E ∉ U) : 𝔠 ≤ #(Ultra U) := by
  -- `j_n`, from the sequences of length `n` to `K_p`, for the `n`-th prime `p`
  have j : ∀ p, Nonempty ((Fin (place p) → Bool) ↪ K p) := fun p =>
    ⟨(Finite.equivFin _).toEmbedding.trans
      (Fin.valEmbedding.trans (Infinite.natEmbedding (K p)))⟩
  let a : (ℕ → Bool) → Ultra U := fun s => cls U fun p => (j p).some fun i => s i
  have ha : Function.Injective a := by
    intro s t h
    by_contra ne
    obtain ⟨m, hm⟩ := Function.ne_iff.1 ne
    -- the two families agree at only finitely many places
    have fin : {p | (j p).some (fun i => s i) = (j p).some fun i => t i}.Finite := by
      refine ((finite_le_nat m).preimage place_injective.injOn).subset fun p hp => ?_
      by_contra hlt
      exact hm (congrFun ((j p).some.injective hp) ⟨m, not_le.1 hlt⟩)
    exact hU _ fin (cls_eq.1 h)
  have h1 : #(ℕ → Bool) = 𝔠 := by simp
  exact h1 ▸ mk_le_of_injective ha

/-! ### Step 4 -/

theorem size (hU : ∀ E : Set Nat.Primes, E.Finite → E ∉ U) : #(Ultra U) = 𝔠 :=
  le_antisymm at_most (at_least hU)

/-- Part (a): the ultraproduct is isomorphic to `ℂ`, by the theorem of Steinitz. -/
theorem isomorphic (hU : ∀ E : Set Nat.Primes, E.Finite → E ∉ U) :
    Nonempty (Ultra U ≃[Language.ring] ℂ) := by
  have := axioms_true hU
  let _ := fieldOfModelACF 0 (Ultra U)
  have := modelField_of_modelACF 0 (Ultra U)
  let _ := compatibleRingOfModelField (Ultra U)
  have := isAlgClosed_of_model_ACF 0 (Ultra U)
  have := charP_of_model_fieldOfChar 0 (Ultra U)
  have := CharP.charP_to_charZero (Ultra U)
  obtain ⟨e⟩ := Transcendental.Steinitz.isomorphic_complex (L := Ultra U)
    (by rw [size hU, mk_real, lift_id])
  exact ⟨languageEquivEquivRingEquiv.symm e⟩

/-- Part (b). -/
theorem transfer (hU : ∀ E : Set Nat.Primes, E.Finite → E ∉ U) (φ : Language.ring.Sentence)
    (h : {p | ¬ K p ⊨ φ}.Finite) : ℂ ⊨ φ := by
  obtain ⟨e⟩ := isomorphic hU
  exact (StrongHomClass.realize_sentence e φ).1
    ((Ultraproduct.sentence_realize φ).2 (eventually hU h))

/-- An ultrafilter that contains no finite set: it contains the sets with finite complement. -/
theorem exists_ultrafilter : ∃ U : Ultrafilter Nat.Primes, ∀ E : Set Nat.Primes, E.Finite → E ∉ U := by
  have h := Ultrafilter.of_le (cofinite : Filter Nat.Primes)
  exact ⟨Ultrafilter.of cofinite, fun E hE => Ultrafilter.compl_mem_iff_notMem.1
    (h hE.compl_mem_cofinite)⟩

/-- Part (b), without an ultrafilter in the statement. -/
theorem true_in_complex (φ : Language.ring.Sentence) (h : {p | ¬ K p ⊨ φ}.Finite) : ℂ ⊨ φ :=
  let ⟨_, hU⟩ := exists_ultrafilter
  transfer hU φ h

/-- Certifies `logic.compact.complex-vote.proof`. `K p` is an algebraic closure of the field with `p`
elements, and `cls U x` is the class of the family `x` in the ultraproduct.
* Ultrafilters on the set of primes that contain no finite set exist.
* (a) For each of them there is a bijection from the ultraproduct to `ℂ` that preserves sums and products
  (and `1`); the operations of the ultraproduct are those of the members, computed place by place.
* (b) A sentence in the language of rings that is true in `K p` for all but finitely many `p` is true in
  `ℂ`. -/
theorem complex_vote :
    (∃ U : Ultrafilter Nat.Primes, ∀ E : Set Nat.Primes, E.Finite → E ∉ U) ∧
    (∀ U : Ultrafilter Nat.Primes, (∀ E : Set Nat.Primes, E.Finite → E ∉ U) →
      Nonempty (Ultra U ≃[Language.ring] ℂ) ∧
      ∃ e : Ultra U → ℂ, Function.Bijective e ∧
        (∀ x y : ∀ p, K p, cls U x = cls U y ↔ {p | x p = y p} ∈ U) ∧
        (∀ x y : ∀ p, K p, e (cls U fun p => x p + y p) = e (cls U x) + e (cls U y)) ∧
        (∀ x y : ∀ p, K p, e (cls U fun p => x p * y p) = e (cls U x) * e (cls U y)) ∧
        e (cls U fun _ => 1) = 1) ∧
    ∀ φ : Language.ring.Sentence, {p | ¬ K p ⊨ φ}.Finite → ℂ ⊨ φ := by
  refine ⟨exists_ultrafilter, fun U hU => ⟨isomorphic hU, ?_⟩, true_in_complex⟩
  obtain ⟨e⟩ := isomorphic hU
  refine ⟨e, e.bijective, fun x y => cls_eq, fun x y => ?_, fun x y => ?_, ?_⟩
  · have h := e.map_fun addFunc ![cls U x, cls U y]
    rw [CompatibleRing.funMap_add] at h
    refine Eq.trans (congrArg e (Eq.symm ?_)) h
    exact (congrArg _ (funext fun i => by fin_cases i <;> rfl)).trans
      ((Ultraproduct.funMap_cast (u := U) addFunc ![x, y]).trans (cls_eq.2 <|
        Eventually.of_forall fun p => CompatibleRing.funMap_add (R := K p) _))
  · have h := e.map_fun mulFunc ![cls U x, cls U y]
    rw [CompatibleRing.funMap_mul] at h
    refine Eq.trans (congrArg e (Eq.symm ?_)) h
    exact (congrArg _ (funext fun i => by fin_cases i <;> rfl)).trans
      ((Ultraproduct.funMap_cast (u := U) mulFunc ![x, y]).trans (cls_eq.2 <|
        Eventually.of_forall fun p => CompatibleRing.funMap_mul (R := K p) _))
  · have h := e.map_fun (oneFunc : Language.ring.Functions 0) ![]
    rw [CompatibleRing.funMap_one] at h
    refine Eq.trans (congrArg e (Eq.symm ?_)) h
    exact (congrArg _ (funext fun i => i.elim0)).trans
      ((Ultraproduct.funMap_cast (u := U) (oneFunc : Language.ring.Functions 0) ![]).trans
        (cls_eq.2 <| Eventually.of_forall fun p => CompatibleRing.funMap_one (R := K p) _))

end Arche.Lessons.Next.N8Compact.ComplexVote
