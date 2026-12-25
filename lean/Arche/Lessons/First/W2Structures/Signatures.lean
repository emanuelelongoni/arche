import Arche.Lessons.UniversalAlgebra.Free
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Order.Sublattice

/-! # One set, several algebras

The familiar signatures with their subalgebras, the integers with three signatures, and
homomorphisms that respect some symbols and not others. Atom: `alg.structures.eg-signatures`. -/

namespace Arche.Lessons.First.W2Structures.Signatures
open Arche.Lessons.UniversalAlgebra.Free
universe u v

/-- The subset `S` is (the set of) a subalgebra of `A`. -/
def IsSub {σ : Signature} (A : Alg σ) (S : Set A) : Prop := ∃ U : Subalg A, U.set = S

/-! ## The signatures of the table -/

/-- Sets: no symbols. -/
def setSig : Signature := ⟨Empty, Empty.elim⟩
def setAlg (X : Type u) : Alg setSig := ⟨X, fun c => c.elim⟩

inductive MonoidSym | mul | one
def monoidSig : Signature := ⟨MonoidSym, fun | .mul => 2 | .one => 0⟩
def monoidAlg (M : Type u) [Monoid M] : Alg monoidSig where
  carrier := M
  op | .mul, a => (a (0 : Fin 2) * a (1 : Fin 2) : M) | .one, _ => (1 : M)

inductive GroupSym | mul | inv | one
def groupSig : Signature := ⟨GroupSym, fun | .mul => 2 | .inv => 1 | .one => 0⟩
def groupAlg (G : Type u) [Group G] : Alg groupSig where
  carrier := G
  op
  | .mul, a => (a (0 : Fin 2) * a (1 : Fin 2) : G)
  | .inv, a => ((a (0 : Fin 1))⁻¹ : G)
  | .one, _ => (1 : G)

inductive RingSym | add | neg | zero | mul | one
def ringSig : Signature :=
  ⟨RingSym, fun | .add => 2 | .neg => 1 | .zero => 0 | .mul => 2 | .one => 0⟩
def ringAlg (R : Type u) [Ring R] : Alg ringSig where
  carrier := R
  op
  | .add, a => (a (0 : Fin 2) + a (1 : Fin 2) : R)
  | .neg, a => (-(a (0 : Fin 1)) : R)
  | .zero, _ => (0 : R)
  | .mul, a => (a (0 : Fin 2) * a (1 : Fin 2) : R)
  | .one, _ => (1 : R)

inductive LatticeSym | meet | join
def latticeSig : Signature := ⟨LatticeSym, fun _ => 2⟩
def latticeAlg (L : Type u) [Lattice L] : Alg latticeSig where
  carrier := L
  op
  | .meet, a => (a (0 : Fin 2) ⊓ a (1 : Fin 2) : L)
  | .join, a => (a (0 : Fin 2) ⊔ a (1 : Fin 2) : L)

/-- Modules over `R`: three symbols, and one symbol for each `r ∈ R`. -/
inductive ModuleSym (R : Type v) | add | neg | zero | smul (r : R)
def moduleSig (R : Type v) : Signature :=
  ⟨ModuleSym R, fun | .add => 2 | .neg => 1 | .zero => 0 | .smul _ => 1⟩
def moduleAlg (R : Type v) (M : Type u) [Ring R] [AddCommGroup M] [Module R M] :
    Alg (moduleSig R) where
  carrier := M
  op
  | .add, a => (a (0 : Fin 2) + a (1 : Fin 2) : M)
  | .neg, a => (-(a (0 : Fin 1)) : M)
  | .zero, _ => (0 : M)
  | .smul r, a => (r • (a (0 : Fin 1)) : M)

/-! ## The subalgebras of the table -/

lemma sub_set (X : Type u) (S : Set X) : IsSub (setAlg X) S := ⟨⟨S, fun c => c.elim⟩, rfl⟩

lemma sub_monoid (M : Type u) [Monoid M] (S : Set M) :
    IsSub (monoidAlg M) S ↔ ∃ N : Submonoid M, (N : Set M) = S := by
  constructor
  · rintro ⟨U, rfl⟩
    exact ⟨{ carrier := U.set
             mul_mem' := fun {x y} hx hy => U.closed .mul ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
             one_mem' := U.closed .one Fin.elim0 fun i => i.elim0 }, rfl⟩
  · rintro ⟨N, rfl⟩
    refine ⟨⟨(N : Set M), ?_⟩, rfl⟩
    rintro (_ | _) a h
    · exact N.mul_mem (h (0 : Fin 2)) (h (1 : Fin 2))
    · exact N.one_mem

lemma sub_group (G : Type u) [Group G] (S : Set G) :
    IsSub (groupAlg G) S ↔ ∃ H : Subgroup G, (H : Set G) = S := by
  constructor
  · rintro ⟨U, rfl⟩
    exact ⟨{ carrier := U.set
             mul_mem' := fun {x y} hx hy => U.closed .mul ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
             one_mem' := U.closed .one Fin.elim0 fun i => i.elim0
             inv_mem' := fun {x} hx => U.closed .inv (fun _ => x) fun _ => hx }, rfl⟩
  · rintro ⟨H, rfl⟩
    refine ⟨⟨(H : Set G), ?_⟩, rfl⟩
    rintro (_ | _ | _) a h
    · exact H.mul_mem (h (0 : Fin 2)) (h (1 : Fin 2))
    · exact H.inv_mem (h (0 : Fin 1))
    · exact H.one_mem

lemma sub_ring (R : Type u) [Ring R] (S : Set R) :
    IsSub (ringAlg R) S ↔ ∃ T : Subring R, (T : Set R) = S := by
  constructor
  · rintro ⟨U, rfl⟩
    exact ⟨{ carrier := U.set
             add_mem' := fun {x y} hx hy => U.closed .add ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
             zero_mem' := U.closed .zero Fin.elim0 fun i => i.elim0
             neg_mem' := fun {x} hx => U.closed .neg (fun _ => x) fun _ => hx
             mul_mem' := fun {x y} hx hy => U.closed .mul ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
             one_mem' := U.closed .one Fin.elim0 fun i => i.elim0 }, rfl⟩
  · rintro ⟨T, rfl⟩
    refine ⟨⟨(T : Set R), ?_⟩, rfl⟩
    rintro (_ | _ | _ | _ | _) a h
    · exact T.add_mem (h (0 : Fin 2)) (h (1 : Fin 2))
    · exact T.neg_mem (h (0 : Fin 1))
    · exact T.zero_mem
    · exact T.mul_mem (h (0 : Fin 2)) (h (1 : Fin 2))
    · exact T.one_mem

lemma sub_lattice (L : Type u) [Lattice L] (S : Set L) :
    IsSub (latticeAlg L) S ↔ ∃ K : Sublattice L, (K : Set L) = S := by
  constructor
  · rintro ⟨U, rfl⟩
    exact ⟨{ carrier := U.set
             supClosed' := fun x hx y hy =>
               U.closed .join ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
             infClosed' := fun x hx y hy =>
               U.closed .meet ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩) }, rfl⟩
  · rintro ⟨K, rfl⟩
    refine ⟨⟨(K : Set L), ?_⟩, rfl⟩
    rintro (_ | _) a h
    · exact K.infClosed (h (0 : Fin 2)) (h (1 : Fin 2))
    · exact K.supClosed (h (0 : Fin 2)) (h (1 : Fin 2))

lemma sub_module (R : Type v) (M : Type u) [Ring R] [AddCommGroup M] [Module R M] (S : Set M) :
    IsSub (moduleAlg R M) S ↔ ∃ N : Submodule R M, (N : Set M) = S := by
  constructor
  · rintro ⟨U, rfl⟩
    exact ⟨{ carrier := U.set
             add_mem' := fun {x y} hx hy => U.closed .add ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
             zero_mem' := U.closed .zero Fin.elim0 fun i => i.elim0
             smul_mem' := fun r x hx => U.closed (.smul r) (fun _ => x) fun _ => hx }, rfl⟩
  · rintro ⟨N, rfl⟩
    refine ⟨⟨(N : Set M), ?_⟩, rfl⟩
    rintro (_ | _ | _ | r) a h
    · exact N.add_mem (h (0 : Fin 2)) (h (1 : Fin 2))
    · exact N.neg_mem (h (0 : Fin 1))
    · exact N.zero_mem
    · exact N.smul_mem r (h (0 : Fin 1))

/-! ## The integers with different symbols -/

/-- `ℤ` with `+` (the symbol with two places) and `0` (the symbol with none). -/
def intMonoid : Alg monoidSig where
  carrier := ℤ
  op | .mul, a => (a (0 : Fin 2) + a (1 : Fin 2) : ℤ) | .one, _ => (0 : ℤ)

/-- `ℤ` with `+`, `-` (one place) and `0`. -/
def intGroup : Alg groupSig where
  carrier := ℤ
  op
  | .mul, a => (a (0 : Fin 2) + a (1 : Fin 2) : ℤ)
  | .inv, a => (-(a (0 : Fin 1)) : ℤ)
  | .one, _ => (0 : ℤ)

/-- `ℕ` as a subset of `ℤ`. -/
def naturals : Set ℤ := Set.range ((↑) : ℕ → ℤ)

lemma naturals_monoid : IsSub intMonoid naturals := by
  refine ⟨⟨naturals, ?_⟩, rfl⟩
  rintro (_ | _) a h
  · obtain ⟨x, hx⟩ := h (0 : Fin 2)
    obtain ⟨y, hy⟩ := h (1 : Fin 2)
    exact ⟨x + y, (Nat.cast_add x y).trans (congrArg₂ (· + ·) hx hy)⟩
  · exact ⟨0, rfl⟩

/-- `-1 ∉ ℕ`. -/
lemma naturals_not_group : ¬ IsSub intGroup naturals := by
  rintro ⟨U, hU⟩
  have h : (-1 : ℤ) ∈ U.set := U.closed .inv (fun _ => (1 : ℤ)) fun _ => hU ▸ ⟨1, rfl⟩
  rw [hU] at h
  obtain ⟨k, hk⟩ := h
  have : (k : ℤ) = -1 := hk
  omega

/-- The subalgebras for `+`, `-`, `0` are the sets `nℤ`. -/
lemma sub_int_group (S : Set ℤ) :
    IsSub intGroup S ↔ ∃ n : ℕ, S = {x | ∃ k : ℤ, x = n * k} := by
  constructor
  · rintro ⟨U, rfl⟩
    let H : AddSubgroup ℤ :=
      { carrier := U.set
        add_mem' := fun {x y} hx hy => U.closed .mul ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
        zero_mem' := U.closed .one Fin.elim0 fun i => i.elim0
        neg_mem' := fun {x} hx => U.closed .inv (fun _ => x) fun _ => hx }
    obtain ⟨g, hg⟩ :=
      (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mp (AddSubgroup.isAddCyclic H)
    refine ⟨g.natAbs, Set.ext fun (x : ℤ) => ?_⟩
    change x ∈ H ↔ (g.natAbs : ℤ) ∣ x
    rw [Int.natAbs_dvd, ← Int.mem_zmultiples_iff, hg]
  · rintro ⟨n, rfl⟩
    refine ⟨⟨{x : ℤ | ∃ k : ℤ, x = n * k}, ?_⟩, rfl⟩
    rintro (_ | _ | _) a h
    · obtain ⟨x, hx⟩ := h (0 : Fin 2)
      obtain ⟨y, hy⟩ := h (1 : Fin 2)
      exact ⟨x + y, (congrArg₂ (· + ·) hx hy).trans (mul_add _ _ _).symm⟩
    · obtain ⟨x, hx⟩ := h (0 : Fin 1)
      exact ⟨-x, (congrArg Neg.neg hx).trans (mul_neg _ _).symm⟩
    · exact ⟨0, (mul_zero _).symm⟩

/-- `1`, its sums and their negatives are all of `ℤ`. -/
lemma sub_int_ring (S : Set ℤ) : IsSub (ringAlg ℤ) S ↔ S = Set.univ := by
  constructor
  · rintro ⟨U, rfl⟩
    have sums (k : ℕ) : (k : ℤ) ∈ U.set := by
      induction k with
      | zero => exact U.closed .zero Fin.elim0 fun i => i.elim0
      | succ k ih =>
        exact U.closed .add ![(k : ℤ), (1 : ℤ)] (Fin.forall_fin_two.mpr
          ⟨ih, U.closed .one Fin.elim0 fun i => i.elim0⟩)
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg x
    · exact sums k
    · exact U.closed .neg (fun _ => (k : ℤ)) fun _ => sums k
  · rintro rfl
    exact ⟨⟨Set.univ, fun _ _ _ => trivial⟩, rfl⟩

/-! ## Finite groups -/

/-- In a finite group the inverse of `x` is a power of `x`, with a positive exponent. -/
lemma inv_power {G : Type u} [Group G] [Finite G] (x : G) : ∃ k : ℕ, x⁻¹ = x ^ (k + 1) := by
  refine ⟨orderOf x + orderOf x - 2, inv_eq_of_mul_eq_one_right ?_⟩
  have h := orderOf_pos x
  rw [← pow_succ', show orderOf x + orderOf x - 2 + 1 + 1 = orderOf x + orderOf x by omega,
    pow_add, pow_orderOf_eq_one, one_mul]

/-- A subset of a finite group that is closed under products is closed under inverses. -/
lemma inv_closed {G : Type u} [Group G] [Finite G] (S : Set G)
    (h : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (x : G) (hx : x ∈ S) : x⁻¹ ∈ S := by
  have pow (k : ℕ) : x ^ (k + 1) ∈ S := by
    induction k with
    | zero => rwa [zero_add, pow_one]
    | succ k ih => rw [pow_succ]; exact h _ ih _ hx
  obtain ⟨k, hk⟩ := inv_power x
  rw [hk]
  exact pow k

/-- On a finite group the symbols of monoids and of groups have the same subalgebras. -/
lemma sub_finite {G : Type u} [Group G] [Finite G] (S : Set G) :
    IsSub (monoidAlg G) S ↔ IsSub (groupAlg G) S := by
  rw [sub_monoid, sub_group]
  constructor
  · rintro ⟨N, rfl⟩
    exact ⟨{ N with
      inv_mem' := fun {x} hx => inv_closed (N : Set G) (fun _ a _ b => N.mul_mem a b) x hx }, rfl⟩
  · rintro ⟨H, rfl⟩
    exact ⟨H.toSubmonoid, rfl⟩

/-! ## Homomorphisms -/

inductive RngSym | add | neg | zero | mul
/-- The symbols of rings without `1`. -/
def rngSig : Signature := ⟨RngSym, fun | .add => 2 | .neg => 1 | .zero => 0 | .mul => 2⟩
def rngAlg (R : Type u) [Ring R] : Alg rngSig where
  carrier := R
  op
  | .add, a => (a (0 : Fin 2) + a (1 : Fin 2) : R)
  | .neg, a => (-(a (0 : Fin 1)) : R)
  | .zero, _ => (0 : R)
  | .mul, a => (a (0 : Fin 2) * a (1 : Fin 2) : R)

/-- `x ↦ (x, 0)` respects `+`, `-`, `0` and `·`. -/
def axis : Hom (rngAlg ℤ) (rngAlg (ℤ × ℤ)) where
  toFun x := ((x, 0) : ℤ × ℤ)
  map_op := by
    rintro (_ | _ | _ | _) a
    · exact Prod.ext rfl (add_zero (0 : ℤ)).symm
    · exact Prod.ext rfl (neg_zero (G := ℤ)).symm
    · rfl
    · exact Prod.ext rfl (mul_zero (0 : ℤ)).symm

/-- It does not respect `1`: `1` goes to `(1, 0)` and not to `(1, 1)`. -/
lemma axis_not_ring :
    ¬ ∃ g : Hom (ringAlg ℤ) (ringAlg (ℤ × ℤ)), ∀ x : ℤ, g x = ((x, 0) : ℤ × ℤ) := by
  rintro ⟨g, hg⟩
  have h : ((1, 0) : ℤ × ℤ) = (1, 1) := (hg 1).symm.trans (g.map_op .one Fin.elim0)
  exact zero_ne_one (congrArg Prod.snd h)

/-- A map between groups that respects products respects `1` and inverses. -/
lemma mul_map {G : Type u} {H : Type v} [Group G] [Group H] (f : G → H)
    (h : ∀ x y, f (x * y) = f x * f y) : f 1 = 1 ∧ ∀ x, f x⁻¹ = (f x)⁻¹ := by
  have one : f 1 = 1 := by
    have := h 1 1
    rwa [mul_one, left_eq_mul] at this
  refine ⟨one, fun x => (inv_eq_of_mul_eq_one_right ?_).symm⟩
  rw [← h, mul_inv_cancel, one]

lemma group_hom {G : Type u} {H : Type v} [Group G] [Group H] (f : G → H)
    (h : ∀ x y, f (x * y) = f x * f y) :
    ∃ g : Hom (groupAlg G) (groupAlg H), ∀ x : G, g x = f x := by
  refine ⟨⟨f, ?_⟩, fun _ => rfl⟩
  rintro (_ | _ | _) a
  · exact h _ _
  · exact (mul_map f h).2 _
  · exact (mul_map f h).1

/-! ## The example -/

/-- `alg.structures.eg-signatures`, the table: for each signature the subalgebras are the
familiar parts. -/
theorem table :
    (∀ (X : Type u) (S : Set X), IsSub (setAlg X) S) ∧
    (∀ (M : Type u) [Monoid M] (S : Set M),
      IsSub (monoidAlg M) S ↔ ∃ N : Submonoid M, (N : Set M) = S) ∧
    (∀ (G : Type u) [Group G] (S : Set G),
      IsSub (groupAlg G) S ↔ ∃ H : Subgroup G, (H : Set G) = S) ∧
    (∀ (R : Type u) [Ring R] (S : Set R),
      IsSub (ringAlg R) S ↔ ∃ T : Subring R, (T : Set R) = S) ∧
    (∀ (L : Type u) [Lattice L] (S : Set L),
      IsSub (latticeAlg L) S ↔ ∃ K : Sublattice L, (K : Set L) = S) ∧
    ∀ (R : Type v) (M : Type u) [Ring R] [AddCommGroup M] [Module R M] (S : Set M),
      IsSub (moduleAlg R M) S ↔ ∃ N : Submodule R M, (N : Set M) = S :=
  ⟨sub_set, fun M _ => sub_monoid M, fun G _ => sub_group G, fun R _ => sub_ring R,
    fun L _ => sub_lattice L, fun R M _ _ _ => sub_module R M⟩

/-- `alg.structures.eg-signatures`, all its claims: the table; the subalgebras of `ℤ` for the
three signatures; finite groups; the map `x ↦ (x, 0)`; multiplicative maps between groups. -/
theorem example_signatures :
    ((∀ (X : Type u) (S : Set X), IsSub (setAlg X) S) ∧
      (∀ (M : Type u) [Monoid M] (S : Set M),
        IsSub (monoidAlg M) S ↔ ∃ N : Submonoid M, (N : Set M) = S) ∧
      (∀ (G : Type u) [Group G] (S : Set G),
        IsSub (groupAlg G) S ↔ ∃ H : Subgroup G, (H : Set G) = S) ∧
      (∀ (R : Type u) [Ring R] (S : Set R),
        IsSub (ringAlg R) S ↔ ∃ T : Subring R, (T : Set R) = S) ∧
      (∀ (L : Type u) [Lattice L] (S : Set L),
        IsSub (latticeAlg L) S ↔ ∃ K : Sublattice L, (K : Set L) = S) ∧
      ∀ (R : Type v) (M : Type u) [Ring R] [AddCommGroup M] [Module R M] (S : Set M),
        IsSub (moduleAlg R M) S ↔ ∃ N : Submodule R M, (N : Set M) = S) ∧
    (IsSub intMonoid naturals ∧ ¬ IsSub intGroup naturals ∧
      (∀ S : Set ℤ, IsSub intGroup S ↔ ∃ n : ℕ, S = {x | ∃ k : ℤ, x = n * k}) ∧
      ∀ S : Set ℤ, IsSub (ringAlg ℤ) S ↔ S = Set.univ) ∧
    (∀ (G : Type u) [Group G] [Finite G], (∀ x : G, ∃ k : ℕ, x⁻¹ = x ^ (k + 1)) ∧
      (∀ S : Set G, (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) → ∀ x ∈ S, x⁻¹ ∈ S) ∧
      ∀ S : Set G, IsSub (monoidAlg G) S ↔ IsSub (groupAlg G) S) ∧
    ((∃ g : Hom (rngAlg ℤ) (rngAlg (ℤ × ℤ)), ∀ x : ℤ, g x = ((x, 0) : ℤ × ℤ)) ∧
      ¬ ∃ g : Hom (ringAlg ℤ) (ringAlg (ℤ × ℤ)), ∀ x : ℤ, g x = ((x, 0) : ℤ × ℤ)) ∧
    ∀ (G : Type u) (H : Type v) [Group G] [Group H] (f : G → H),
      (∀ x y, f (x * y) = f x * f y) → (f 1 = 1 ∧ ∀ x, f x⁻¹ = (f x)⁻¹) ∧
        ∃ g : Hom (groupAlg G) (groupAlg H), ∀ x : G, g x = f x :=
  ⟨table, ⟨naturals_monoid, naturals_not_group, sub_int_group, sub_int_ring⟩,
    fun _ _ _ => ⟨inv_power, inv_closed, sub_finite⟩, ⟨⟨axis, fun _ => rfl⟩, axis_not_ring⟩,
    fun _ _ _ _ f h => ⟨mul_map f h, group_hom f h⟩⟩

end Arche.Lessons.First.W2Structures.Signatures
