import Mathlib
import Arche.Lessons.CertFour.PermSmall.Shared

/-! The normal four-group of `S₄`: two proofs. -/

set_option autoImplicit false

namespace Arche.Lessons.CertFour.PermSmall.KleinFour

open Equiv Equiv.Perm Shared

/-- Three involutions with `a b = c`: the product of any two is the third, in either order. -/
theorem products {G : Type*} [Group G] {a b c : G} (ha : a * a = 1) (hb : b * b = 1)
    (hc : c * c = 1) (h : a * b = c) :
    b * a = c ∧ a * c = b ∧ c * a = b ∧ b * c = a ∧ c * b = a := by
  have ia := inv_eq_of_mul_eq_one_left ha
  have ib := inv_eq_of_mul_eq_one_left hb
  have ic := inv_eq_of_mul_eq_one_left hc
  have h' : b * a = c := by
    calc b * a = b⁻¹ * a⁻¹ := by rw [ia, ib]
      _ = (a * b)⁻¹ := (mul_inv_rev a b).symm
      _ = c := by rw [h, ic]
  have ac : a * c = b := by rw [← h, ← mul_assoc, ha, one_mul]
  have bc : b * c = a := by rw [← h', ← mul_assoc, hb, one_mul]
  refine ⟨h', ac, ?_, bc, ?_⟩
  · calc c * a = c⁻¹ * a⁻¹ := by rw [ia, ic]
      _ = (a * c)⁻¹ := (mul_inv_rev a c).symm
      _ = b := by rw [ac, ib]
  · calc c * b = c⁻¹ * b⁻¹ := by rw [ib, ic]
      _ = (b * c)⁻¹ := (mul_inv_rev b c).symm
      _ = a := by rw [bc, ia]

/-- `{e, a, b, c}` is then a subgroup. -/
def four {G : Type*} [Group G] {a b c : G} (ha : a * a = 1) (hb : b * b = 1)
    (hc : c * c = 1) (h : a * b = c) : Subgroup G where
  carrier := {1, a, b, c}
  one_mem' := Or.inl rfl
  mul_mem' := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := products ha hb hc h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp only [one_mul, mul_one, ha, hb, hc, h, h1, h2, h3, h4, h5, true_or, or_true]
  inv_mem' := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro x (rfl | rfl | rfl | rfl)
    · simp
    · rw [inv_eq_of_mul_eq_one_left ha]; simp
    · rw [inv_eq_of_mul_eq_one_left hb]; simp
    · rw [inv_eq_of_mul_eq_one_left hc]; simp

theorem square1 : d1 * d1 = 1 := by decide
theorem square2 : d2 * d2 = 1 := by decide
theorem square3 : d3 * d3 = 1 := by decide
/-- Followed point by point. -/
theorem d1d2 : d1 * d2 = d3 := by decide

/-- A product of two transpositions is even. -/
theorem two_swaps {a b c d : Fin 4} (h : a ≠ b) (h' : c ≠ d) : swap a b * swap c d ∈ A 4 := by
  rw [mem_alternatingGroup, map_mul, sign_swap h, sign_swap h']; rfl

/-- The elements of type `2, 2` are determined by the partner of the first point. -/
theorem type_iff (g : Perm (Fin 4)) : g.cycleType = {2, 2} ↔ g = d1 ∨ g = d2 ∨ g = d3 := by
  constructor
  · intro h
    have sq : ∀ i, g (g i) = i := by
      intro i
      have o : orderOf g = 2 := by rw [← lcm_cycleType, h]; rfl
      have := pow_orderOf_eq_one g
      rw [o, sq] at this
      exact congrArg (fun f : Perm (Fin 4) => f i) this
    have mv : ∀ i, g i ≠ i := by
      have : g.supportFinset = Finset.univ := by
        rw [← Finset.card_eq_iff_eq_univ, ← sum_cycleType, h]; rfl
      intro i
      exact mem_supportFinset_iff.mp (this ▸ Finset.mem_univ i)
    clear h
    revert g
    decide +kernel
  · rintro (rfl | rfl | rfl) <;> decide +kernel

/-- Certifies `grp.permutations.klein-four-in-s4.proof-a-whole-class-closed-under-products`. -/
theorem byWholeClass : ∃ W : Subgroup (Perm (Fin 4)),
    (W : Set (Perm (Fin 4))) = {1, d1, d2, d3} ∧ W = V ∧ Nat.card W = 4 ∧
    (∀ a ∈ W, ∀ b ∈ W, a * b = b * a) ∧ (∀ a ∈ W, a ≠ 1 → orderOf a = 2) ∧
    (∀ a ∈ W, ∀ b ∈ W, a ≠ 1 → b ≠ 1 → a ≠ b →
      a * b ∈ W ∧ a * b ≠ 1 ∧ a * b ≠ a ∧ a * b ≠ b) ∧
    W.Normal ∧ W ≤ A 4 ∧ (∀ a ∈ W, a ≠ 1 → ∀ i, a i ≠ i) ∧
    ∀ i j : Fin 4, ∃! a, a ∈ W ∧ a i = j := by
  let W := four square1 square2 square3 d1d2
  have mem (g) : g ∈ W ↔ g = 1 ∨ g = d1 ∨ g = d2 ∨ g = d3 := Iff.rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := products square1 square2 square3 d1d2
  have e : W = V := SetLike.ext fun g => (mem g).trans mem_V.symm
  have card : Nat.card W = 4 := e ▸ card_V
  have invol : ∀ a ∈ W, a * a = 1 := by
    rintro a (rfl | rfl | rfl | rfl)
    exacts [one_mul 1, square1, square2, square3]
  have moves : ∀ a ∈ W, a ≠ 1 → ∀ i, a i ≠ i := by
    rintro a (rfl | rfl | rfl | rfl) h
    · exact absurd rfl h
    all_goals decide
  refine ⟨W, rfl, e, card, ?_, ?_, ?_, ?_, ?_, moves, ?_⟩
  · rintro a (rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl) <;>
      simp only [one_mul, mul_one, d1d2, h1, h2, h3, h4, h5]
  · intro a ha h
    exact orderOf_eq_prime (by rw [sq, invol a ha]) h
  · intro a ha b hb a1 b1 ab
    refine ⟨W.mul_mem ha hb, fun q => ab ?_, fun q => b1 (mul_eq_left.mp q),
      fun q => a1 (mul_eq_right.mp q)⟩
    exact mul_right_cancel (q.trans (invol b hb).symm)
  · -- a union of classes
    refine ⟨fun a ha g => ?_⟩
    rcases (mem a).mp ha with rfl | h
    · rw [mul_one, mul_inv_cancel]; exact W.one_mem
    · refine (mem _).mpr (Or.inr ((type_iff _).mp ?_))
      rw [cycleType_conj, type_iff]
      exact h
  · rintro a (rfl | rfl | rfl | rfl)
    · exact one_mem _
    all_goals exact two_swaps (by decide) (by decide)
  · intro i j
    have inj : Function.Injective fun a : W => a.1 i := by
      intro v w h
      by_contra ne
      refine moves _ (W.mul_mem (W.inv_mem w.2) v.2) (fun q => ne ?_) i ?_
      · exact Subtype.ext (inv_mul_eq_one.mp q).symm
      · rw [mul_apply]
        exact inv_eq_iff_eq.mpr h
    have bij := (Nat.bijective_iff_injective_and_card _).mpr
      ⟨inj, by rw [card, Nat.card_fin]⟩
    obtain ⟨v, hv⟩ := bij.2 j
    exact ⟨v.1, ⟨v.2, hv⟩, fun w hw => congrArg Subtype.val
      (inj (a₁ := ⟨w, hw.1⟩) (a₂ := v) (hw.2.trans hv.symm))⟩

/-! ### The kernel of the action on the pairings -/

/-- The homomorphism `φ` from `S₄` to the symmetric group of the set of pairings. -/
abbrev φ : Perm (Fin 4) →* Perm Pairing := MulAction.toPermHom (Perm (Fin 4)) Pairing

/-- A permutation that fixes the first point and a pairing fixes the partner of the first point. -/
theorem partner {τ : Perm (Fin 4)} (h0 : τ 0 = 0) {P : Pairing} (h : τ • P = P) {x : Fin 4}
    (x0 : x ≠ 0) (hx : {0, x} ∈ P.1) : τ x = x := by
  have im : ({0, x} : Finset (Fin 4)).image τ ∈ P.1 := by
    have := Finset.mem_image_of_mem (fun s : Finset (Fin 4) => s.image τ) hx
    rwa [← smul_blocks, h] at this
  have same : ({0, x} : Finset (Fin 4)).image τ = {0, x} :=
    (P.2.2 0).unique ⟨im, Finset.mem_image.mpr ⟨0, by simp, h0⟩⟩ ⟨hx, by simp⟩
  have : τ x ∈ ({0, x} : Finset (Fin 4)) := same ▸ Finset.mem_image_of_mem τ (by simp)
  rcases Finset.mem_insert.mp this with q | q
  · exact absurd (τ.injective (q.trans h0.symm)) x0
  · exact Finset.mem_singleton.mp q

theorem V_le_ker : V ≤ φ.ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  ext1 P
  change g • P = P
  rcases hg with rfl | rfl | rfl | rfl <;> rcases pairing_cases P with rfl | rfl | rfl <;>
    decide +kernel

theorem ker_eq : φ.ker = V := by
  refine le_antisymm (fun σ hσ => ?_) V_le_ker
  obtain ⟨v, hv, h0⟩ : ∃ v ∈ V, v 0 = σ 0 := by
    have : ∀ j : Fin 4, ∃ v ∈ ({1, d1, d2, d3} : Finset (Perm (Fin 4))), v 0 = j := by decide
    obtain ⟨v, hv, h⟩ := this (σ 0)
    exact ⟨v, mem_V.mpr (by simpa using hv), h⟩
  have hτ : v⁻¹ * σ ∈ φ.ker := mul_mem (inv_mem (V_le_ker hv)) hσ
  have fix (P : Pairing) : (v⁻¹ * σ) • P = P :=
    congrArg (fun f : Perm Pairing => f P) (MonoidHom.mem_ker.mp hτ)
  have t0 : (v⁻¹ * σ) 0 = 0 := by
    rw [mul_apply, ← h0]; exact v.symm_apply_apply 0
  have t1 := partner t0 (fix p1) (x := 1) (by decide) (by decide +kernel)
  have t2 := partner t0 (fix p2) (x := 2) (by decide) (by decide +kernel)
  have t3 := partner t0 (fix p3) (x := 3) (by decide) (by decide +kernel)
  have one : v⁻¹ * σ = 1 := by
    ext1 i
    fin_cases i
    exacts [t0, t1, t2, t3]
  rw [← inv_mul_eq_one.mp one]
  exact hv

/-- Certifies `grp.permutations.klein-four-in-s4.proof-kernel-of-a-map-to-s3`: there are three
pairings, and the kernel of the action on them is `V = {e, d₁, d₂, d₃}`, a normal subgroup of `S₄`
inside `A₄`. -/
theorem byPairings :
    Nat.card Pairing = 3 ∧ (∀ σ, σ ∈ φ.ker ↔ ∀ P : Pairing, σ • P = P) ∧
    (φ.ker : Set (Perm (Fin 4))) = {1, d1, d2, d3} ∧ φ.ker = V ∧ V.Normal ∧ V ≤ A 4 := by
  refine ⟨by rw [Nat.card_eq_fintype_card, card_pairing], fun σ => ?_, by rw [ker_eq]; rfl,
    ker_eq, ker_eq ▸ MonoidHom.normal_ker φ, ?_⟩
  · rw [MonoidHom.mem_ker]
    exact ⟨fun h P => congrArg (fun f : Perm Pairing => f P) h, fun h => Equiv.ext h⟩
  · rintro a (rfl | rfl | rfl | rfl)
    · exact one_mem _
    all_goals exact two_swaps (by decide) (by decide)

/-- The four-group is normal in `S₄`. -/
instance V_normal : V.Normal := byPairings.2.2.2.2.1

end Arche.Lessons.CertFour.PermSmall.KleinFour
