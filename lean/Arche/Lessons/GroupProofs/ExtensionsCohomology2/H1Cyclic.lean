import Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared

set_option autoImplicit false

/-! `H¹` of a finite cyclic group: a derivation is fixed by its value at the generator. -/

namespace Arche.Lessons.GroupProofs.ExtensionsCohomology2.H1Cyclic

open Shared Finset

noncomputable section

variable {Q A : Type*} [Group Q] [AddCommGroup A] [DistribMulAction Q A] {t : Q}

/-- The homomorphism `a ↦ a - t • a`. -/
def oneSub (A : Type*) [AddCommGroup A] [DistribMulAction Q A] (t : Q) : A →+ A :=
  AddMonoidHom.id A - DistribSMul.toAddMonoidHom A t

theorem oneSub_apply (a : A) : oneSub A t a = a - t • a := rfl

/-- `d(t^k) = N_k(d(t))`, by induction on `k`. -/
theorem value_pow (d : Z1 Q A) (k : ℕ) : d.1 (t ^ k) = partialNorm t k (d.1 t) := by
  induction k with
  | zero => rw [pow_zero, derivation_one, partialNorm_zero]
  | succ k ih =>
    rw [pow_succ', d.2, ih, add_comm k, partialNorm_add, partialNorm_one, pow_one]

variable [Finite Q]

theorem norm_value (d : Z1 Q A) : norm t (d.1 t) = 0 := by
  rw [Shared.norm, ← value_pow, pow_card, derivation_one]

/-- If `N(a) = 0`, then `N_k(a)` depends only on `k` modulo `n`. -/
theorem periodic {a : A} (ha : norm t a = 0) (k c : ℕ) :
    partialNorm t (k + Nat.card Q * c) a = partialNorm t k a := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [mul_add_one, ← add_assoc, add_comm, partialNorm_periodic, ha, zero_add, ih]

/-- The derivation with `d(t^k) = N_k(a)`. -/
def fromValue (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) (a : A) (ha : norm t a = 0) : Z1 Q A :=
  ⟨fun x => partialNorm t (expo ht x) a, fun x y => by
    dsimp only
    rw [← periodic ha (expo ht (x * y)) (carry ht x y), ← expo_mul, partialNorm_add, pow_expo]⟩

theorem fromValue_apply (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) (a : A) (ha : norm t a = 0) :
    (fromValue ht a ha).1 t = a := by
  have h := expo_mul ht 1 t
  have h1 : t ^ 1 = t ^ expo ht t := by rw [pow_expo, pow_one]
  have h2 : partialNorm t (expo ht t) a = partialNorm t 1 a := by
    rcases Nat.lt_or_ge 1 (Nat.card Q) with c | c
    · rw [pow_inj ht c (expo_lt ht t) h1]
    · have c1 : Nat.card Q = 1 := le_antisymm c Nat.card_pos
      have e0 : expo ht t = 0 := by have := expo_lt ht t; omega
      have p := periodic ha 0 1
      rw [e0, ← p, c1]
  exact h2.trans (partialNorm_one t a)

/-- Evaluation at the generator, as an isomorphism from `Z¹` onto `ker N`. -/
def value (A : Type*) [AddCommGroup A] [DistribMulAction Q A]
    (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) : Z1 Q A ≃+ (norm (A := A) t).ker :=
  AddEquiv.ofBijective
    ({ toFun := fun d => ⟨d.1 t, norm_value d⟩
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : Z1 Q A →+ (norm (A := A) t).ker) (by
    constructor
    · intro d e h
      have h' : d.1 t = e.1 t := congrArg Subtype.val h
      refine Subtype.ext (funext fun x => ?_)
      rw [← pow_expo ht x, value_pow, value_pow, h']
    · rintro ⟨a, ha⟩
      exact ⟨fromValue ht a ha, Subtype.ext (fromValue_apply ht a ha)⟩)

theorem value_apply (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) (d : Z1 Q A) :
    (value A ht d).1 = d.1 t := rfl

/-- `(1 - t)A` as a subgroup of `ker N`. -/
def sub (A : Type*) [AddCommGroup A] [DistribMulAction Q A] (t : Q) :
    AddSubgroup (norm (A := A) t).ker :=
  (oneSub A t).range.addSubgroupOf (norm t).ker

theorem value_principal (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) (b : A) :
    (value A ht (principal Q A b)).1 = oneSub A t b := rfl

theorem range_le : (oneSub A t).range ≤ (norm (A := A) t).ker := by
  rintro _ ⟨b, rfl⟩
  exact norm_value (principal Q A b)

/-- `B¹` is the preimage of `(1 - t)A`. -/
theorem mem_B1 (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) (d : Z1 Q A) :
    d ∈ B1 Q A ↔ value A ht d ∈ sub A t := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, rfl⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, (value A ht).injective (Subtype.ext hb)⟩

/-- Compose with the quotient map and use the first isomorphism theorem. -/
def h1Equiv (A : Type*) [AddCommGroup A] [DistribMulAction Q A]
    (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) : H1 Q A ≃+ (norm (A := A) t).ker ⧸ sub A t :=
  let φ := (QuotientAddGroup.mk' (sub A t)).comp (value A ht).toAddMonoidHom
  have ker : B1 Q A = φ.ker := by
    ext d
    rw [mem_B1 ht]
    exact (QuotientAddGroup.eq_zero_iff _).symm
  (QuotientAddGroup.quotientAddEquivOfEq ker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ
      ((QuotientAddGroup.mk'_surjective _).comp (value A ht).surjective))

/-- grp.extensions.h1-of-cyclic.proof-value-at-the-generator. The group `Q` has order `n = |Q|`
and generator `t`; `norm t` is `N` and `oneSub A t` is `a ↦ a - t • a`, both homomorphisms. The
clauses are the formula for `N`, items 1, 2 and 3, and the case of the trivial action. -/
theorem h1_of_cyclic (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) :
    ((∀ a : A, norm t a = ∑ i ∈ range (Nat.card Q), t ^ i • a) ∧
      ∀ a : A, oneSub A t a = a - t • a) ∧
    (∀ d : Z1 Q A, (∀ k : ℕ, d.1 (t ^ k) = ∑ i ∈ range k, t ^ i • d.1 t) ∧
      norm t (d.1 t) = 0) ∧
    ((oneSub A t).range ≤ (norm (A := A) t).ker ∧
      ∃ e : Z1 Q A ≃+ (norm (A := A) t).ker, (∀ d, (e d).1 = d.1 t) ∧
        (B1 Q A).map e.toAddMonoidHom = (oneSub A t).range.addSubgroupOf (norm t).ker) ∧
    (∃ e : H1 Q A ≃+ (norm (A := A) t).ker ⧸ (oneSub A t).range.addSubgroupOf (norm t).ker,
      ∀ (d : Z1 Q A) (h : d.1 t ∈ (norm (A := A) t).ker),
        e d = ((⟨d.1 t, h⟩ : (norm (A := A) t).ker) : _ ⧸ _)) ∧
    ((∀ (q : Q) (a : A), q • a = a) →
      (∀ a : A, norm t a = Nat.card Q • a) ∧ (oneSub A t).range = ⊥ ∧
      Nonempty (H1 Q A ≃+ (nsmulAddMonoidHom (α := A) (Nat.card Q)).ker)) := by
  refine ⟨⟨partialNorm_apply t _, fun _ => rfl⟩,
    fun d => ⟨fun k => by rw [value_pow, partialNorm_apply], norm_value d⟩,
    ⟨range_le, value A ht, value_apply ht, ?_⟩, ⟨h1Equiv A ht, fun _ _ => rfl⟩, fun triv => ?_⟩
  · ext x
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact (mem_B1 ht d).1 hd
    · intro hx
      obtain ⟨d, rfl⟩ := (value A ht).surjective x
      exact ⟨d, (mem_B1 ht d).2 hx, rfl⟩
  · have hN (a : A) : norm t a = Nat.card Q • a := by simp [partialNorm_apply, triv]
    have h0 : (oneSub A t).range = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨a, rfl⟩
      change a - t • a = 0
      rw [triv, sub_self]
    have hK : (norm (A := A) t).ker = (nsmulAddMonoidHom (α := A) (Nat.card Q)).ker := by
      ext a
      rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hN]
      rfl
    have hS : sub A t = ⊥ := by
      rw [sub, h0, AddSubgroup.bot_addSubgroupOf]
    exact ⟨hN, h0, ⟨((h1Equiv A ht).trans (QuotientAddGroup.quotientAddEquivOfEq hS)).trans
      ((QuotientAddGroup.quotientBot).trans (AddEquiv.addSubgroupCongr hK))⟩⟩

end

end Arche.Lessons.GroupProofs.ExtensionsCohomology2.H1Cyclic
