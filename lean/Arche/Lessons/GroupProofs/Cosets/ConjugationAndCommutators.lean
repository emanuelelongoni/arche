import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic

/-!
# Conjugation applied to centralisers, classes, commutators and cosets
-/

namespace Arche.Lessons.GroupProofs.Cosets.ConjugationAndCommutators

open Subgroup
open scoped Cardinal

variable {G : Type*} [Group G]

/-- grp.cosets.centraliser-normal-in-normaliser.proof-kernel-of-conjugation. The action of the
normaliser on `H` by conjugation is a homomorphism to `Aut(H)`, its kernel is the centraliser. -/
theorem centraliser_normal_in_normaliser (H : Subgroup G) :
    centralizer (H : Set G) ≤ normalizer (H : Set G) ∧
    (∃ φ : normalizer (H : Set G) →* MulAut H,
      (∀ (n : normalizer (H : Set G)) (h : H), (φ n h : G) = n * h * (n : G)⁻¹) ∧
      φ.ker = (centralizer (H : Set G)).subgroupOf (normalizer (H : Set G))) ∧
    ((centralizer (H : Set G)).subgroupOf (normalizer (H : Set G))).Normal := by
  have incl : centralizer (H : Set G) ≤ normalizer (H : Set G) := by
    intro g hg
    have fix (h : G) (hh : h ∈ H) : g * h * g⁻¹ = h :=
      mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_iff.mp hg h hh).symm
    refine mem_normalizer_iff.mpr fun h => ⟨fun hh => (fix h hh).symm ▸ hh, fun hh => ?_⟩
    have : g * h * g⁻¹ = h := by
      have e := fix _ hh
      exact mul_left_cancel (mul_right_cancel e)
    exact this ▸ hh
  have formula (n : normalizer (H : Set G)) (h : H) :
      (H.normalizerMonoidHom n h : G) = n * h * (n : G)⁻¹ := rfl
  have kernel : H.normalizerMonoidHom.ker =
      (centralizer (H : Set G)).subgroupOf (normalizer (H : Set G)) := by
    ext n
    rw [MonoidHom.mem_ker, mem_subgroupOf, mem_centralizer_iff]
    constructor
    · intro hn h hh
      have e := formula n ⟨h, hh⟩
      rw [hn] at e
      exact (mul_inv_eq_iff_eq_mul.mp e.symm).symm
    · intro hn
      ext h
      rw [formula]
      exact mul_inv_eq_iff_eq_mul.mpr (hn h h.2).symm
  exact ⟨incl, ⟨H.normalizerMonoidHom, formula, kernel⟩, kernel ▸ MonoidHom.normal_ker _⟩

/-- grp.cosets.centraliser-of-conjugate.proof-conjugate-the-condition. `w` centralises `g x g⁻¹`
exactly when `g⁻¹ w g` centralises `x`; a set is treated as an intersection over its elements. -/
theorem centraliser_of_conjugate (g x : G) (S : Set G) :
    centralizer ({g * x * g⁻¹} : Set G) =
      (centralizer ({x} : Set G)).map (MulAut.conj g).toMonoidHom ∧
    centralizer ((fun s => g * s * g⁻¹) '' S) =
      (centralizer S).map (MulAut.conj g).toMonoidHom ∧
    Nonempty (centralizer ({x} : Set G) ≃* centralizer ({g * x * g⁻¹} : Set G)) ∧
    #(G ⧸ centralizer ({x} : Set G)) = #(G ⧸ centralizer ({g * x * g⁻¹} : Set G)) := by
  -- conjugation respects commuting
  have pass (a y s : G) (h : y * s = s * y) :
      MulAut.conj a y * MulAut.conj a s = MulAut.conj a s * MulAut.conj a y := by
    rw [← map_mul, h, map_mul]
  have back (a y : G) : MulAut.conj a⁻¹ (MulAut.conj a y) = y := by
    simp only [MulAut.conj_apply]; group
  have forth (a y : G) : MulAut.conj a (MulAut.conj a⁻¹ y) = y := by
    simp only [MulAut.conj_apply]; group
  have memMap (C : Subgroup G) (w : G) :
      w ∈ C.map (MulAut.conj g).toMonoidHom ↔ MulAut.conj g⁻¹ w ∈ C := by
    constructor
    · rintro ⟨c, hc, rfl⟩
      change MulAut.conj g⁻¹ (MulAut.conj g c) ∈ C
      rwa [back]
    · intro h
      exact ⟨_, h, forth g w⟩
  have one (s : G) : centralizer ({g * s * g⁻¹} : Set G) =
      (centralizer ({s} : Set G)).map (MulAut.conj g).toMonoidHom := by
    ext w
    rw [memMap, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
    constructor
    · intro h
      have e := pass g⁻¹ w (MulAut.conj g s) h
      rwa [back] at e
    · intro h
      have e := pass g _ s h
      rwa [forth] at e
  have asInter (T : Set G) (w : G) :
      w ∈ centralizer T ↔ ∀ s ∈ T, w ∈ centralizer ({s} : Set G) := by
    rw [mem_centralizer_iff]
    exact forall₂_congr fun _ _ => eq_comm.trans mem_centralizer_singleton_iff.symm
  refine ⟨one x, ?_, ?_, ?_⟩
  · ext w
    rw [asInter, Set.forall_mem_image, memMap, asInter]
    refine forall₂_congr fun s _ => ?_
    rw [one s, memMap]
  · rw [one x]
    exact ⟨(MulAut.conj g).subgroupMap _⟩
  · rw [one x]
    refine Cardinal.mk_congr (Quotient.congr (MulAut.conj g).toEquiv fun a b => ?_)
    simp only [QuotientGroup.leftRel_apply]
    change _ ↔ (MulAut.conj g a)⁻¹ * MulAut.conj g b ∈ _
    rw [← map_inv, ← map_mul, memMap, back]

/-- The conjugacy class of `x`, as the set of its conjugates. -/
def conjugates (x : G) : Set G := {y | ∃ g : G, y = g * x * g⁻¹}

/-- grp.cosets.class-of-central-element.proof-unwind-the-definition. `g x g⁻¹ = x` and `g x = x g`
are the same equation. -/
theorem one_element_classes :
    (∀ x : G, conjugates x = {x} ↔ ∀ g : G, g * x = x * g) ∧
    conjugates (1 : G) = {1} ∧
    ((∀ x g : G, x * g = g * x) ↔ ∀ x : G, ∃! y, y ∈ conjugates x) := by
  have same (g x : G) : g * x * g⁻¹ = x ↔ g * x = x * g := by
    constructor
    · intro h
      have e := congrArg (· * g) h
      simpa only [inv_mul_cancel_right] using e
    · intro h
      have e := congrArg (· * g⁻¹) h
      simpa only [mul_inv_cancel_right] using e
  have self (x : G) : x ∈ conjugates x := ⟨1, by rw [one_mul, inv_one, mul_one]⟩
  have main (x : G) : conjugates x = {x} ↔ ∀ g : G, g * x = x * g := by
    constructor
    · intro h g
      have : g * x * g⁻¹ ∈ conjugates x := ⟨g, rfl⟩
      rw [h] at this
      exact (same g x).mp this
    · intro h
      ext y
      constructor
      · rintro ⟨g, rfl⟩
        exact (same g x).mpr (h g)
      · rintro rfl
        exact self _
  refine ⟨main, (main 1).mpr fun g => by rw [mul_one, one_mul], ?_⟩
  constructor
  · intro h x
    refine ⟨x, self x, fun y hy => ?_⟩
    rw [(main x).mpr fun g => (h x g).symm] at hy
    exact hy
  · intro h x g
    obtain ⟨y, _, only⟩ := h x
    have e : conjugates x = {x} := by
      ext w
      exact ⟨fun hw => (only w hw).trans (only x (self x)).symm, fun hw => hw ▸ self x⟩
    exact ((main x).mp e g).symm

/-- The commutator in the convention `[x, y] = x y x⁻¹ y⁻¹`. -/
def comm (x y : G) : G := x * y * x⁻¹ * y⁻¹

/-- `(c y)^k = c^k y^k` for natural exponents, moving one copy of `c` to the left at a time. -/
private theorem mul_pow_of_commuting {c y : G} (h : c * y = y * c) (k : ℕ) :
    (c * y) ^ k = c ^ k * y ^ k := by
  have move (m : ℕ) : y ^ m * c = c * y ^ m := by
    induction m with
    | zero => rw [pow_zero, one_mul, mul_one]
    | succ m ih => rw [pow_succ, mul_assoc, ← h, ← mul_assoc, ih, mul_assoc]
  induction k with
  | zero => simp only [pow_zero, mul_one]
  | succ k ih =>
    calc (c * y) ^ (k + 1) = c ^ k * (y ^ k * c) * y := by rw [pow_succ, ih]; group
      _ = c ^ (k + 1) * y ^ (k + 1) := by rw [move, pow_succ, pow_succ]; group

/-- The same for all integers: for negative exponents pass to `c⁻¹` and `y⁻¹`. -/
private theorem mul_zpow_of_commuting {c y : G} (h : c * y = y * c) (k : ℤ) :
    (c * y) ^ k = c ^ k * y ^ k := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simp only [zpow_natCast]
    exact mul_pow_of_commuting h n
  · have h' : c⁻¹ * y⁻¹ = y⁻¹ * c⁻¹ := by rw [← mul_inv_rev, ← mul_inv_rev, h]
    have e : (c * y)⁻¹ = c⁻¹ * y⁻¹ := by rw [h, mul_inv_rev]
    simp only [zpow_neg, zpow_natCast, ← inv_pow]
    rw [e]
    exact mul_pow_of_commuting h' n

/-- grp.cosets.commutator-powers.proof-conjugate-a-power. `x y^k x⁻¹ = (x y x⁻¹)^k = (c y)^k`, and
the second formula is the first for the pair `(y, x)`. The example in `S₃` is computed. -/
theorem commutator_powers :
    (∀ x y : G, (comm x y = 1 ↔ x * y = y * x) ∧ (comm x y)⁻¹ = comm y x ∧
      x * y * x⁻¹ = comm x y * y ∧
      (comm x y * y = y * comm x y → ∀ k : ℤ, comm x (y ^ k) = comm x y ^ k) ∧
      (comm x y * x = x * comm x y → ∀ k : ℤ, comm (x ^ k) y = comm x y ^ k)) ∧
    (let x : Equiv.Perm (Fin 3) := Equiv.swap 0 1
     let y : Equiv.Perm (Fin 3) := finRotate 3
     comm x y = y ∧ comm x (y ^ 2) = y⁻¹ ∧ y⁻¹ = comm x y ^ 2 ∧
      comm x y * x ≠ x * comm x y ∧ comm (x ^ 2) y = 1 ∧ (1 : Equiv.Perm (Fin 3)) ≠ comm x y ^ 2) := by
  have inverse (x y : G) : (comm x y)⁻¹ = comm y x := by
    simp only [comm, mul_inv_rev, inv_inv, mul_assoc]
  have conj (x y : G) : x * y * x⁻¹ = comm x y * y := by
    rw [comm, inv_mul_cancel_right]
  have second (x y : G) (h : comm x y * y = y * comm x y) (k : ℤ) :
      comm x (y ^ k) = comm x y ^ k := by
    have e : x * y ^ k * x⁻¹ = comm x y ^ k * y ^ k := by
      rw [← mul_zpow_of_commuting h, ← conj]
      exact map_zpow (MulAut.conj x) y k
    rw [comm, e, mul_inv_cancel_right]
  refine ⟨fun x y => ⟨?_, inverse x y, conj x y, second x y, fun h k => ?_⟩, ?_⟩
  · have e : comm x y = x * y * (y * x)⁻¹ := by rw [comm, mul_inv_rev, mul_assoc (x * y)]
    rw [e, mul_inv_eq_one]
  · have h' : comm y x * x = x * comm y x := by
      rw [← inverse x y]
      exact (Commute.inv_left (show Commute (comm x y) x from h)).eq
    rw [← inverse y (x ^ k), second y x h' k, ← inverse x y, inv_zpow, inv_inv]
  · simp only [comm]
    decide

/-- The conjugate `g S g⁻¹` of a set. -/
def conjSet (g : G) (S : Set G) : Set G := (fun s => g * s * g⁻¹) '' S
/-- The left translate `a S`. -/
def leftTranslate (a : G) (S : Set G) : Set G := (fun s => a * s) '' S
/-- The right translate `S a`. -/
def rightTranslate (S : Set G) (a : G) : Set G := (fun s => s * a) '' S

/-- grp.cosets.conjugate-of-coset.proof-insert-g-inverse-g. Insert `g⁻¹ g` between the factors; the
last clause records that the conjugates of a subgroup are subgroups. -/
theorem conjugate_of_coset :
    (∀ (S : Set G) (a g : G),
      conjSet g (leftTranslate a S) = leftTranslate (g * a * g⁻¹) (conjSet g S) ∧
      conjSet g (rightTranslate S a) = rightTranslate (conjSet g S) (g * a * g⁻¹) ∧
      leftTranslate a S = rightTranslate (conjSet a S) a) ∧
    (∀ (H : Subgroup G) (g : G), ∃ K : Subgroup G, (K : Set G) = conjSet g H) := by
  refine ⟨fun S a g => ⟨?_, ?_, ?_⟩, fun H g => ⟨H.map (MulAut.conj g).toMonoidHom, rfl⟩⟩
  · have insert (h : G) : g * (a * h) * g⁻¹ = g * a * g⁻¹ * (g * h * g⁻¹) := by
      calc g * (a * h) * g⁻¹ = g * a * (g⁻¹ * g) * h * g⁻¹ := by
            rw [inv_mul_cancel, mul_one, mul_assoc g a h]
        _ = _ := by simp only [mul_assoc]
    ext y
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨_, ⟨h, hh, rfl⟩, (insert h).symm⟩
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨_, ⟨h, hh, rfl⟩, insert h⟩
  · have insert (h : G) : g * (h * a) * g⁻¹ = g * h * g⁻¹ * (g * a * g⁻¹) := by
      calc g * (h * a) * g⁻¹ = g * h * (g⁻¹ * g) * a * g⁻¹ := by
            rw [inv_mul_cancel, mul_one, mul_assoc g h a]
        _ = _ := by simp only [mul_assoc]
    ext y
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨_, ⟨h, hh, rfl⟩, (insert h).symm⟩
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨_, ⟨h, hh, rfl⟩, insert h⟩
  · have line (h : G) : a * h = a * h * a⁻¹ * a := (inv_mul_cancel_right _ _).symm
    ext y
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨_, ⟨h, hh, rfl⟩, (line h).symm⟩
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨h, hh, line h⟩

end Arche.Lessons.GroupProofs.Cosets.ConjugationAndCommutators
