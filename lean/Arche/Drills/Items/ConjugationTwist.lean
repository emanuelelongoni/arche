import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.products.semidirect.conjugation-twist`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.ConjugationTwist

/-- `φ` is an action of `ℤ/m` on `ℤ/n` by automorphisms (of the additive group) in which the
generator `1` multiplies by `t`. -/
def ActsBy {n m : ℕ} (t : ZMod n)
    (φ : Multiplicative (ZMod m) →* MulAut (Multiplicative (ZMod n))) : Prop :=
  ∀ x : ZMod n, φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd x) = Multiplicative.ofAdd (t * x)

/-- An action in which the generator multiplies by `t` exists if and only if `t ^ m = 1`. -/
theorem exists_actsBy_iff {n m : ℕ} (hm : 1 ≤ m) (t : ZMod n) :
    (∃ φ : Multiplicative (ZMod m) →* MulAut (Multiplicative (ZMod n)), ActsBy t φ) ↔
      t ^ m = 1 := by
  have pow : ∀ a : MulAut (Multiplicative (ZMod n)),
      (∀ x : ZMod n, a (Multiplicative.ofAdd x) = Multiplicative.ofAdd (t * x)) →
      ∀ (k : ℕ) (x : ZMod n),
        (a ^ k) (Multiplicative.ofAdd x) = Multiplicative.ofAdd (t ^ k * x) := by
    intro a ha k
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [pow_succ, MulAut.mul_apply, ha, ih, pow_succ, mul_assoc]
  constructor
  · rintro ⟨φ, h⟩
    have h1 : (φ (Multiplicative.ofAdd 1)) ^ m = 1 := by
      rw [← map_pow, ← ofAdd_nsmul]; simp
    have := pow _ h m 1
    rw [h1, mul_one] at this
    exact (Multiplicative.ofAdd.injective this).symm
  · intro h
    have inv : t * t ^ (m - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hm, h]
    let e : ZMod n ≃+ ZMod n :=
      { toFun := fun x => t * x
        invFun := fun x => t ^ (m - 1) * x
        left_inv := fun x => by
          change t ^ (m - 1) * (t * x) = x
          rw [← mul_assoc, mul_comm (t ^ _), inv, one_mul]
        right_inv := fun x => by
          change t * (t ^ (m - 1) * x) = x
          rw [← mul_assoc, inv, one_mul]
        map_add' := fun x y => mul_add _ _ _ }
    let a : MulAut (Multiplicative (ZMod n)) := AddEquiv.toMultiplicative e
    have ha : a ^ m = 1 := by
      ext x
      have := pow a (fun _ => rfl) m x.toAdd
      rw [h, one_mul] at this
      exact this
    have h0 : zmultiplesHom _ (Additive.ofMul a) (m : ℤ) = 0 := by
      rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, ha]; rfl
    let f : ZMod m →+ Additive (MulAut (Multiplicative (ZMod n))) :=
      ZMod.lift m ⟨zmultiplesHom _ (Additive.ofMul a), h0⟩
    have f1 : f 1 = Additive.ofMul a := by
      have := ZMod.lift_coe m ⟨zmultiplesHom _ (Additive.ofMul a), h0⟩ (1 : ℤ)
      simpa [f] using this
    refine ⟨⟨⟨fun x => (f x.toAdd).toMul, by simp⟩, fun x y => by simp⟩, fun x => ?_⟩
    change (f 1).toMul _ = _
    rw [f1]; rfl

/-- `how-many-multipliers`: for `m ≥ 1` the residue `t` gives an action if and only if `t ^ m = 1`
modulo `n`, the action is then determined by `t`, and `t` is invertible. So there are `4`, `3`, `1`
and `3` residues `t` in the four cases, namely the ones listed; the powers named in the explanation
are right. -/
theorem how_many_multipliers :
    (∀ (n m : ℕ) (t : ZMod n), 1 ≤ m →
      ((∃ φ : Multiplicative (ZMod m) →* MulAut (Multiplicative (ZMod n)), ActsBy t φ) ↔
        t ^ m = 1) ∧
      (∀ φ ψ : Multiplicative (ZMod m) →* MulAut (Multiplicative (ZMod n)),
        ActsBy t φ → ActsBy t ψ → φ = ψ) ∧
      (t ^ m = 1 → IsUnit t)) ∧
    ({t : ZMod 8 | ∃ φ : Multiplicative (ZMod 2) →* MulAut _, ActsBy t φ} = {1, 3, 5, 7} ∧
      {t : ZMod 7 | ∃ φ : Multiplicative (ZMod 3) →* MulAut _, ActsBy t φ} = {1, 2, 4} ∧
      {t : ZMod 5 | ∃ φ : Multiplicative (ZMod 3) →* MulAut _, ActsBy t φ} = {1} ∧
      {t : ZMod 9 | ∃ φ : Multiplicative (ZMod 3) →* MulAut _, ActsBy t φ} = {1, 4, 7}) ∧
    ({t : ZMod 8 | ∃ φ : Multiplicative (ZMod 2) →* MulAut _, ActsBy t φ}.ncard = 4 ∧
      {t : ZMod 7 | ∃ φ : Multiplicative (ZMod 3) →* MulAut _, ActsBy t φ}.ncard = 3 ∧
      {t : ZMod 5 | ∃ φ : Multiplicative (ZMod 3) →* MulAut _, ActsBy t φ}.ncard = 1 ∧
      {t : ZMod 9 | ∃ φ : Multiplicative (ZMod 3) →* MulAut _, ActsBy t φ}.ncard = 3) ∧
    ((3 : ZMod 7) ^ 3 = -1 ∧ (5 : ZMod 7) ^ 3 = -1 ∧ (6 : ZMod 7) ^ 3 = -1 ∧
      (2 : ZMod 5) ^ 3 = 3 ∧ (3 : ZMod 5) ^ 3 = 2 ∧ (4 : ZMod 5) ^ 3 = 4) := by
  have e8 : {t : ZMod 8 | ∃ φ : Multiplicative (ZMod 2) →* MulAut _, ActsBy t φ}
      = ({1, 3, 5, 7} : Finset (ZMod 8)) := by
    ext t; rw [Set.mem_ofPred_eq, exists_actsBy_iff (by norm_num), Finset.mem_coe]
    revert t; decide
  have e7 : {t : ZMod 7 | ∃ φ : Multiplicative (ZMod 3) →* MulAut _, ActsBy t φ}
      = ({1, 2, 4} : Finset (ZMod 7)) := by
    ext t; rw [Set.mem_ofPred_eq, exists_actsBy_iff (by norm_num), Finset.mem_coe]
    revert t; decide
  have e5 : {t : ZMod 5 | ∃ φ : Multiplicative (ZMod 3) →* MulAut _, ActsBy t φ}
      = ({1} : Finset (ZMod 5)) := by
    ext t; rw [Set.mem_ofPred_eq, exists_actsBy_iff (by norm_num), Finset.mem_coe]
    revert t; decide
  have e9 : {t : ZMod 9 | ∃ φ : Multiplicative (ZMod 3) →* MulAut _, ActsBy t φ}
      = ({1, 4, 7} : Finset (ZMod 9)) := by
    ext t; rw [Set.mem_ofPred_eq, exists_actsBy_iff (by norm_num), Finset.mem_coe]
    revert t; decide
  refine ⟨fun n m t hm => ⟨exists_actsBy_iff hm t, fun φ ψ hφ hψ => ?_, fun h => ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, by decide⟩
  · have h1 : φ (Multiplicative.ofAdd 1) = ψ (Multiplicative.ofAdd 1) := by
      refine MulEquiv.ext fun x => ?_
      exact (hφ x.toAdd).trans (hψ x.toAdd).symm
    refine MonoidHom.ext fun x => ?_
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
    have : x = (Multiplicative.ofAdd (1 : ZMod m)) ^ k := by
      rw [← ofAdd_zsmul, zsmul_one, hk]; rfl
    rw [this, map_zpow, map_zpow, h1]
  · exact IsUnit.of_pow_eq_one h (by omega)
  · rw [e8]; simp
  · rw [e7]; simp
  · rw [e5]; simp
  · rw [e9]; simp
  · rw [e8, Set.ncard_coe_finset]; rfl
  · rw [e7, Set.ncard_coe_finset]; rfl
  · rw [e5, Set.ncard_coe_finset]; rfl
  · rw [e9, Set.ncard_coe_finset]; rfl

/-- The shift `x ↦ x + b`, as a permutation. -/
def shift {R : Type*} [CommRing R] (b : R) : Equiv.Perm R := Equiv.addRight b

/-- Over every commutative ring, conjugation by `x ↦ a x + c` makes the shift by `d` the shift by
`a d`, and by no other number. -/
theorem conj_shift {R : Type*} [CommRing R] (a c d b : R) (f : Equiv.Perm R)
    (hf : ∀ x, f x = a * x + c) : f * shift d * f⁻¹ = shift b ↔ b = a * d := by
  have key : f * shift d * f⁻¹ = shift (a * d) := by
    rw [mul_inv_eq_iff_eq_mul]
    ext x
    change f (x + d) = f x + a * d
    rw [hf, hf]; ring
  rw [key]
  constructor
  · intro h
    have := Equiv.congr_fun h 0
    simpa [shift] using this.symm
  · rintro rfl; rfl

/-- `conjugate-a-shift`: for each of the four maps `f`, which are permutations of the residues modulo
`7`, the number `b` from `0` to `6` for which `f τ f⁻¹` is the shift by `b` is `6`, `3`, `6`, `2`. In
general it is `2 a` for `f(x) = a x + c`, whatever `c` is. Multiplication by `5` undoes
multiplication by `3`, and shifts commute. -/
theorem conjugate_a_shift :
    (∀ f : Equiv.Perm (ZMod 7), (∀ x, f x = 3 * x) →
      ∀ b : ℕ, b ≤ 6 → (f * shift 2 * f⁻¹ = shift (b : ZMod 7) ↔ b = 6)) ∧
    (∀ f : Equiv.Perm (ZMod 7), (∀ x, f x = 5 * x) →
      ∀ b : ℕ, b ≤ 6 → (f * shift 2 * f⁻¹ = shift (b : ZMod 7) ↔ b = 3)) ∧
    (∀ f : Equiv.Perm (ZMod 7), (∀ x, f x = 3 * x + 4) →
      ∀ b : ℕ, b ≤ 6 → (f * shift 2 * f⁻¹ = shift (b : ZMod 7) ↔ b = 6)) ∧
    (∀ f : Equiv.Perm (ZMod 7), (∀ x, f x = x + 5) →
      ∀ b : ℕ, b ≤ 6 → (f * shift 2 * f⁻¹ = shift (b : ZMod 7) ↔ b = 2)) ∧
    (∀ a c : ZMod 7, a ≠ 0 → ∃ f : Equiv.Perm (ZMod 7), ∀ x, f x = a * x + c) ∧
    (∀ (a c : ZMod 7) (f : Equiv.Perm (ZMod 7)), (∀ x, f x = a * x + c) →
      f * shift 2 * f⁻¹ = shift (2 * a)) ∧
    (∀ x : ZMod 7, 5 * (3 * x) = x ∧ 3 * (5 * x) = x) ∧
    (∀ c d : ZMod 7, shift c * shift d = shift d * shift c) := by
  refine ⟨fun f hf b hb => ?_, fun f hf b hb => ?_, fun f hf b hb => ?_, fun f hf b hb => ?_,
    fun a c ha => ?_, fun a c f hf => ?_, by decide, fun c d => ?_⟩
  · rw [conj_shift 3 0 2 _ f (by simpa using hf)]
    interval_cases b <;> decide
  · rw [conj_shift 5 0 2 _ f (by simpa using hf)]
    interval_cases b <;> decide
  · rw [conj_shift 3 4 2 _ f hf]
    interval_cases b <;> decide
  · rw [conj_shift 1 5 2 _ f (by simpa using hf)]
    interval_cases b <;> decide
  · have : Function.Injective fun x : ZMod 7 => a * x + c := by revert a c; decide
    exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 this), fun _ => rfl⟩
  · exact (conj_shift a c 2 _ f hf).2 (mul_comm _ _)
  · ext x
    change x + d + c = x + c + d
    ring

/-- A complement `H` of a normal subgroup `N` is normal if and only if its elements commute with
those of `N`. The group may be infinite. -/
theorem normal_iff_commute {G : Type*} [Group G] {N H : Subgroup G} (hN : N.Normal)
    (hc : N.IsComplement' H) : H.Normal ↔ ∀ n ∈ N, ∀ h ∈ H, n * h = h * n := by
  constructor
  · intro hH n hn h hh
    exact Subgroup.commute_of_normal_of_disjoint N H hN hH hc.disjoint n h hn hh
  · intro comm
    refine ⟨fun k hk g => ?_⟩
    obtain ⟨⟨n, h⟩, rfl⟩ := hc.2 g
    have : (n : G) * h * k * ((n : G) * h)⁻¹ = h * k * (h : G)⁻¹ := by
      have := comm n n.2 (h * k * (h : G)⁻¹) (H.mul_mem (H.mul_mem h.2 hk) (H.inv_mem h.2))
      calc (n : G) * h * k * ((n : G) * h)⁻¹ = n * (h * k * (h : G)⁻¹) * (n : G)⁻¹ := by group
        _ = _ := by rw [this]; group
    change (n : G) * h * k * ((n : G) * h)⁻¹ ∈ H
    rw [this]
    exact H.mul_mem (H.mul_mem h.2 hk) (H.inv_mem h.2)

/-- An element `z` of order two outside a subgroup `N` with half of the elements forms with `e` a
complement of `N`. -/
theorem complement_of_involution {G : Type*} [Group G] [Finite G] (N : Subgroup G) (z : G)
    (hz : z ^ 2 = 1) (hzN : z ∉ N) (hi : Nat.card N * 2 = Nat.card G) :
    ((Subgroup.zpowers z : Subgroup G) : Set G) = {1, z} ∧
      N.IsComplement' (Subgroup.zpowers z) := by
  have h1 : z ≠ 1 := fun h => hzN (h ▸ N.one_mem)
  have ho : orderOf z = 2 := orderOf_eq_prime hz h1
  have hs : ((Subgroup.zpowers z : Subgroup G) : Set G) = {1, z} := by
    ext g
    rw [SetLike.mem_coe, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨k, rfl⟩
      rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
      · left; rw [zpow_mul]; norm_cast; rw [hz, one_zpow]
      · right; rw [Set.mem_singleton_iff, zpow_add, zpow_mul]; norm_cast
        rw [hz, one_zpow, one_mul, pow_one]
    · rintro (rfl | rfl)
      · exact ⟨0, zpow_zero _⟩
      · exact ⟨1, zpow_one _⟩
  refine ⟨hs, Subgroup.isComplement'_of_card_mul_and_disjoint
    (by rw [Nat.card_zpowers, ho, hi]) ?_⟩
  rw [Subgroup.disjoint_def]
  intro x hx hx'
  have : x ∈ ({1, z} : Set G) := hs ▸ hx'
  rcases this with rfl | rfl
  · rfl
  · exact absurd hx hzN

/-- `no-room-for-a-twist`: let `H` be a complement of a normal subgroup `N` in a finite group `G`.
Then `H` is normal if `N` has two elements, or if `N` lies in the centre, or if `G` is abelian. The
group `S₃` with `N = A₃` and `H = {e, (1 2)}` shows that it is not enough that `N` is abelian, nor
that the orders are coprime. Also: `H` is normal if and only if it commutes with `N`, and an
automorphism of a group with two elements fixes everything. -/
theorem no_room_for_a_twist :
    (∀ (G : Type*) [Group G] [Finite G] (N H : Subgroup G), N.Normal → N.IsComplement' H →
      (Nat.card N = 2 → H.Normal) ∧
      ((∀ n ∈ N, ∀ g : G, n * g = g * n) → H.Normal) ∧
      ((∀ x y : G, x * y = y * x) → H.Normal) ∧
      (H.Normal ↔ ∀ n ∈ N, ∀ h ∈ H, n * h = h * n)) ∧
    (∃ H : Subgroup (Equiv.Perm (Fin 3)), (H : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1} ∧
      (alternatingGroup (Fin 3)).Normal ∧ (alternatingGroup (Fin 3)).IsComplement' H ∧
      (∀ x ∈ alternatingGroup (Fin 3), ∀ y ∈ alternatingGroup (Fin 3), x * y = y * x) ∧
      Nat.card (alternatingGroup (Fin 3)) = 3 ∧ Nat.card H = 2 ∧
      (Nat.card (alternatingGroup (Fin 3))).Coprime (Nat.card H) ∧ ¬ H.Normal) ∧
    (∀ (N : Type*) [Group N], Nat.card N = 2 → ∀ (φ : MulAut N) (n : N), φ n = n) := by
  have two : ∀ (N : Type _) [Group N], Nat.card N = 2 → ∀ (φ : MulAut N) (n : N), φ n = n := by
    intro N _ h φ n
    obtain ⟨x, y, hxy, hu⟩ := Nat.card_eq_two_iff.1 h
    have hall : ∀ a : N, a = x ∨ a = y := fun a => by
      have : a ∈ ({x, y} : Set N) := hu ▸ Set.mem_univ a
      simpa using this
    by_cases hn : n = 1
    · rw [hn, map_one]
    · have h' : φ n ≠ 1 := fun e => hn (φ.injective (e.trans (map_one φ).symm))
      rcases hall n with a | a <;> rcases hall (φ n) with b | b <;> rcases hall 1 with c | c <;>
        simp_all
  refine ⟨fun G _ _ N H hN hc => ⟨fun h2 => ?_, fun h => ?_, fun h => ?_,
    normal_iff_commute hN hc⟩, ⟨Subgroup.zpowers (Equiv.swap 0 1), ?_⟩, fun N _ h => ?_⟩
  · refine (normal_iff_commute hN hc).2 fun n hn h _ => ?_
    have hx : h * n * h⁻¹ ∈ N := hN.conj_mem n hn h
    obtain ⟨x, y, hxy, hu⟩ := Nat.card_eq_two_iff.1 h2
    have hall : ∀ a : N, a = x ∨ a = y := fun a => by
      have : a ∈ ({x, y} : Set N) := hu ▸ Set.mem_univ a
      simpa using this
    have e : h * n * h⁻¹ = n := by
      by_cases h1 : n = 1
      · simp [h1]
      · have h1' : h * n * h⁻¹ ≠ 1 := fun e => h1 (conj_eq_one_iff.1 e)
        have a1 : (⟨n, hn⟩ : N) ≠ 1 := fun e => h1 (congrArg Subtype.val e)
        have a2 : (⟨_, hx⟩ : N) ≠ 1 := fun e => h1' (congrArg Subtype.val e)
        have : (⟨_, hx⟩ : N) = ⟨n, hn⟩ := by
          rcases hall ⟨n, hn⟩ with a | a <;> rcases hall ⟨_, hx⟩ with b | b <;>
            rcases hall 1 with c | c
          all_goals first
            | exact b.trans a.symm
            | exact absurd (a.trans c.symm) a1
            | exact absurd (b.trans c.symm) a2
        exact congrArg Subtype.val this
    exact (mul_inv_eq_iff_eq_mul.1 e).symm
  · exact (normal_iff_commute hN hc).2 fun n hn k _ => h n hn k
  · exact (normal_iff_commute hN hc).2 fun n _ k _ => h n k
  · have c3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
    obtain ⟨hs, hc⟩ := complement_of_involution (alternatingGroup (Fin 3)) (Equiv.swap 0 1)
      (by decide) (by rw [Equiv.Perm.mem_alternatingGroup]; decide) (by rw [c3, hG])
    have c2 : Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 := by
      rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
    refine ⟨hs, inferInstance, hc, ?_, c3, c2, by rw [c3, c2]; decide, fun hn => ?_⟩
    · simp only [Equiv.Perm.mem_alternatingGroup]; decide
    have := (normal_iff_commute inferInstance hc).1 hn (finRotate 3)
      (by rw [Equiv.Perm.mem_alternatingGroup]; decide) _
      (Subgroup.mem_zpowers _)
    exact absurd this (by decide)
  · exact two N h

/-- The pairs `(a, e)` in `A × B`. -/
def hat (A B : Type*) [Group A] [Group B] : Subgroup (A × B) := (⊤ : Subgroup A).prod ⊥

/-- Membership in `hat A B`: the second coordinate is `e`. -/
theorem mem_hat {A B : Type*} [Group A] [Group B] (p : A × B) : p ∈ hat A B ↔ p.2 = 1 := by
  simp [hat, Subgroup.mem_prod]

/-- `crooked-complement`: the answer is no. In `S₃ × {e, u}` the element `z = ((1 2), u)` has order
two, lies outside the pairs `(a, e)`, and forms with the identity a complement of them.
Conjugation by `((1 3), e)` carries `z` to `((2 3), u)`, so this complement is not normal. If `A` is
abelian, the pairs `(a, e)` lie in the centre and every complement is normal, for infinite groups
too. The points `1, 2, 3` are written `0, 1, 2`. -/
theorem crooked_complement :
    (¬ ∀ (A B : Type) [Group A] [Group B] (H : Subgroup (A × B)),
      (hat A B).IsComplement' H → H.Normal) ∧
    (∀ u : Multiplicative (ZMod 2), u ≠ 1 → u ^ 2 = 1 ∧ (∀ b, b = 1 ∨ b = u) ∧
      orderOf ((Equiv.swap 0 1, u) : Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) = 2 ∧
      (Equiv.swap 0 1, u) ∉ hat (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 2)) ∧
      ((Equiv.swap 0 2, 1) : Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) * (Equiv.swap 0 1, u) *
        (Equiv.swap 0 2, 1)⁻¹ = (Equiv.swap 1 2, u) ∧
      ∃ H : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)),
        (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2))) = {1, (Equiv.swap 0 1, u)} ∧
        (hat _ _).IsComplement' H ∧ ¬ H.Normal) ∧
    (∀ (A B : Type*) [Group A] [Group B], (hat A B).Normal ∧ ((∀ x y : A, x * y = y * x) →
      hat A B ≤ Subgroup.center (A × B) ∧
      ∀ H : Subgroup (A × B), (hat A B).IsComplement' H → H.Normal)) := by
  have key : ∀ u : Multiplicative (ZMod 2), u ≠ 1 → ∃ H : Subgroup (Equiv.Perm (Fin 3) ×
      Multiplicative (ZMod 2)),
        (H : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2))) = {1, (Equiv.swap 0 1, u)} ∧
        (hat _ _).IsComplement' H ∧ ¬ H.Normal := by
    intro u hu
    have hu2 : u ^ 2 = 1 := by revert u; decide
    have hc : Nat.card (hat (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 2))) * 2 =
        Nat.card (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) := by
      rw [hat, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Nat.card_prod,
        Subgroup.card_top, Subgroup.card_bot, mul_one]
      congr 1
      rw [Nat.card_eq_fintype_card]; rfl
    obtain ⟨hs, hc⟩ := complement_of_involution (hat _ _)
      ((Equiv.swap 0 1, u) : Equiv.Perm (Fin 3) × Multiplicative (ZMod 2))
      (Prod.ext
        (by decide : (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1) hu2) (fun h => hu ((mem_hat _).1 h)) hc
    refine ⟨_, hs, hc, fun hn => ?_⟩
    have h := hn.conj_mem _ (Subgroup.mem_zpowers _) (Equiv.swap 0 2, 1)
    rw [← SetLike.mem_coe, hs] at h
    rcases h with h | h
    · exact absurd (congrArg Prod.fst h)
        (by decide : ¬ Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ = 1)
    · exact absurd (congrArg Prod.fst h)
        (by decide : ¬ Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ =
          Equiv.swap 0 1)
  refine ⟨fun h => ?_, fun u hu => ⟨by revert u; decide, by revert u; decide, ?_,
    fun h => hu ((mem_hat _).1 h), ?_, key u hu⟩, fun A B _ _ => ⟨?_, fun hA => ?_⟩⟩
  · obtain ⟨H, _, hc, hn⟩ := key (Multiplicative.ofAdd 1) (by decide)
    exact hn (h _ _ H hc)
  · exact orderOf_eq_prime (Prod.ext
      (by decide : (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1) (by revert u; decide))
      fun h => hu (congrArg Prod.snd h)
  · exact Prod.ext
      (by decide : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ = Equiv.swap 1 2)
      (by simp)
  · exact ⟨fun p hp g => (mem_hat _).2 (by simp [(mem_hat p).1 hp])⟩
  · have hz : hat A B ≤ Subgroup.center (A × B) := fun p hp => Subgroup.mem_center_iff.2 fun g =>
      Prod.ext (hA _ _) (by simp [(mem_hat p).1 hp])
    refine ⟨hz, fun H hc => (normal_iff_commute ?_ hc).2 fun n hn h _ =>
      (Subgroup.mem_center_iff.1 (hz hn) h).symm⟩
    exact ⟨fun p hp g => (mem_hat _).2 (by simp [(mem_hat p).1 hp])⟩

end Arche.Drills.Items.ConjugationTwist
