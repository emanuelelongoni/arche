import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

set_option autoImplicit false

open Pointwise

namespace Arche.Developments.OrbitMapFibres.Check05

/-!
Certificate for the check `dev.grp.actions.orbit-map.fibres-are-cosets.check-05`.

For a group `G`, a subgroup `H`, and an arbitrary map `f : G → X`:
* coset equality in `G ⧸ H` is equality of the sets `g • H`;
* blank 1: `f` descends to a map `φ` on `G ⧸ H` iff `gH = hH → f g = f h`;
* blank 2: such a `φ` is injective iff `f g = f h → gH = hH`;
* blank 3: such a `φ` has the same range as `f`, with no further hypothesis.
The wrong options of blanks 1 and 2 are refuted in `S₃` with `H = {1, (1 2)}`.
Finally, for the orbit map `g ↦ g • x` and `H = stabilizer G x`, `gH = hH ↔ g • x = h • x`,
and the induced map is an injection onto the orbit. The points `1, 2, 3` are `0, 1, 2`.

The two wrong options of blank 3 are refuted by instances: `G` need not be finite
(`Multiplicative ℤ` acting on itself, at the point `1`: `Infinite`, and the induced map is
still injective onto the orbit), and `H` need not be normal (`S₃` acting on `Fin 3` at the
point `1 = 0`: the stabiliser is not normal, since `(2 3)` is in it and its conjugate by `(1 2)`,
which is `(1 3)`, is not; the induced map is still injective onto the orbit).
-/

/-- Coset equality in the quotient is equality of the coset sets. -/
theorem coset_eq_iff {G : Type} [Group G] (H : Subgroup G) (g h : G) :
    (g : G ⧸ H) = (h : G ⧸ H) ↔ g • (H : Set G) = h • (H : Set G) := by
  rw [QuotientGroup.eq]
  have key : g • (H : Set G) = h • (H : Set G) ↔ g⁻¹ * h ∈ H := by
    constructor
    · intro e
      have : h ∈ g • (H : Set G) := by
        rw [e]; exact ⟨1, H.one_mem, by simp⟩
      obtain ⟨k, hk, rfl⟩ := this
      simpa using hk
    · intro m
      ext x
      simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]
      constructor
      · intro hx
        have := H.mul_mem (H.inv_mem m) hx
        simpa [mul_assoc] using this
      · intro hx
        have := H.mul_mem m hx
        simpa [mul_assoc] using this
  exact key.symm

section
variable {G X : Type} [Group G] (H : Subgroup G) (f : G → X)

/-- Blank 1: `f` factors through `G ⧸ H` iff equal cosets give equal values. -/
theorem blank1 :
    (∃ φ : G ⧸ H → X, ∀ g : G, φ (g : G ⧸ H) = f g) ↔
      (∀ g h : G, (g : G ⧸ H) = (h : G ⧸ H) → f g = f h) := by
  constructor
  · rintro ⟨φ, hφ⟩ g h e
    rw [← hφ g, ← hφ h, e]
  · intro hf
    refine ⟨Quotient.lift f (fun a b hab => hf a b (QuotientGroup.eq.2 ?_)), fun g => rfl⟩
    have := (QuotientGroup.leftRel_apply (s := H)).1 hab
    exact this

/-- Blank 2: the induced map is injective iff equal values give equal cosets. -/
theorem blank2 (φ : G ⧸ H → X) (hφ : ∀ g : G, φ (g : G ⧸ H) = f g) :
    Function.Injective φ ↔ (∀ g h : G, f g = f h → (g : G ⧸ H) = (h : G ⧸ H)) := by
  constructor
  · intro hinj g h e
    exact hinj (by rw [hφ, hφ, e])
  · intro hf a b e
    induction a using QuotientGroup.induction_on with
    | H g =>
    induction b using QuotientGroup.induction_on with
    | H h =>
    rw [hφ, hφ] at e
    exact hf g h e

/-- Blank 3: the induced map has the same range as `f`. -/
theorem blank3 (φ : G ⧸ H → X) (hφ : ∀ g : G, φ (g : G ⧸ H) = f g) :
    Set.range φ = Set.range f := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    induction q using QuotientGroup.induction_on with
    | H g => exact ⟨g, (hφ g).symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨(g : G ⧸ H), hφ g⟩

end

/-- The subgroup `{1, (1 2)}` of `S₃`. -/
def H12 : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)

theorem mem_H12 (σ : Equiv.Perm (Fin 3)) : σ ∈ H12 ↔ σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have hsq : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
  constructor
  · intro hσ
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hσ
    rcases Int.emod_two_eq_zero_or_one n with h | h
    · left
      obtain ⟨k, rfl⟩ : 2 ∣ n := Int.dvd_of_emod_eq_zero h
      rw [zpow_mul]
      simp [hsq]
    · right
      have : n = 2 * (n / 2) + 1 := by omega
      rw [this, zpow_add, zpow_mul]
      simp [hsq]
  · rintro (rfl | rfl)
    · exact H12.one_mem
    · exact Subgroup.mem_zpowers _

/-- Blank 1, wrong option: the converse implication holds for `id` but `id` does not descend. -/
theorem blank1_wrong :
    (∀ g h : Equiv.Perm (Fin 3), id g = id h → (g : Equiv.Perm (Fin 3) ⧸ H12) = (h : _ ⧸ H12)) ∧
    ¬ ∃ φ : Equiv.Perm (Fin 3) ⧸ H12 → Equiv.Perm (Fin 3),
        ∀ g : Equiv.Perm (Fin 3), φ (g : _ ⧸ H12) = id g := by
  refine ⟨fun g h e => by rw [show g = h from e], ?_⟩
  rw [blank1]
  intro hall
  have := hall 1 (Equiv.swap 0 1) (by
    rw [QuotientGroup.eq]
    simpa using (mem_H12 _).2 (Or.inr rfl))
  have h2 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by decide
  exact h2 this

/-- Blank 2, wrong option: a constant map descends, and the induced map is not injective. -/
theorem blank2_wrong :
    (∀ g h : Equiv.Perm (Fin 3), (g : _ ⧸ H12) = (h : _ ⧸ H12) →
        (fun _ : Equiv.Perm (Fin 3) => ()) g = (fun _ : Equiv.Perm (Fin 3) => ()) h) ∧
    (∃ φ : Equiv.Perm (Fin 3) ⧸ H12 → Unit,
        ∀ g : Equiv.Perm (Fin 3), φ (g : _ ⧸ H12) = (fun _ : Equiv.Perm (Fin 3) => ()) g) ∧
    (∀ φ : Equiv.Perm (Fin 3) ⧸ H12 → Unit,
        (∀ g : Equiv.Perm (Fin 3), φ (g : _ ⧸ H12) = (fun _ : Equiv.Perm (Fin 3) => ()) g) →
        ¬ Function.Injective φ) ∧
    (((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ H12) ≠
      ((Equiv.swap 0 2 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ H12)) := by
  have hne : ((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ H12) ≠
      ((Equiv.swap 0 2 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ H12) := by
    intro e
    rw [QuotientGroup.eq, mem_H12] at e
    revert e
    decide
  refine ⟨fun _ _ _ => rfl, ⟨fun _ => (), fun _ => rfl⟩, ?_, hne⟩
  intro φ _ hinj
  exact hne (hinj (Subsingleton.elim _ _))

section
variable {G X : Type} [Group G] [MulAction G X] (x : X)

/-- The orbit map: `gH = hH ↔ g • x = h • x` for `H` the stabiliser. -/
theorem orbit_coset_iff :
    ∀ g h : G, (g : G ⧸ MulAction.stabilizer G x) = (h : G ⧸ MulAction.stabilizer G x) ↔
      g • x = h • x := by
  intro g h
  rw [QuotientGroup.eq, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]

theorem orbit_map_bijection :
    ∃ φ : G ⧸ MulAction.stabilizer G x → X,
      (∀ g : G, φ (g : G ⧸ MulAction.stabilizer G x) = g • x) ∧ Function.Injective φ ∧
        Set.range φ = MulAction.orbit G x := by
  have hdesc : ∀ g h : G, (g : G ⧸ MulAction.stabilizer G x) = (h : G ⧸ MulAction.stabilizer G x) →
      (fun g : G => g • x) g = (fun g : G => g • x) h :=
    fun g h e => (orbit_coset_iff x g h).1 e
  obtain ⟨φ, hφ⟩ := (blank1 (MulAction.stabilizer G x) (fun g : G => g • x)).2 hdesc
  refine ⟨φ, hφ, ?_, ?_⟩
  · exact (blank2 (MulAction.stabilizer G x) (fun g : G => g • x) φ hφ).2
      (fun g h e => (orbit_coset_iff x g h).2 e)
  · rw [blank3 (MulAction.stabilizer G x) (fun g : G => g • x) φ hφ]
    ext y
    simp [MulAction.mem_orbit_iff]

end

/-- Blank 3, wrong option "G is finite": an infinite group, with the induced map still onto. -/
theorem infinite_instance :
    Infinite (Multiplicative ℤ) ∧
    ∃ φ : Multiplicative ℤ ⧸ MulAction.stabilizer (Multiplicative ℤ) (1 : Multiplicative ℤ) →
        Multiplicative ℤ,
      (∀ g : Multiplicative ℤ,
        φ (g : Multiplicative ℤ ⧸ MulAction.stabilizer (Multiplicative ℤ) (1 : Multiplicative ℤ))
          = g • (1 : Multiplicative ℤ)) ∧
      Function.Injective φ ∧
      Set.range φ = MulAction.orbit (Multiplicative ℤ) (1 : Multiplicative ℤ) :=
  ⟨inferInstance, orbit_map_bijection (G := Multiplicative ℤ) 1⟩

/-- Blank 3, wrong option "H is normal": the stabiliser of `0` in `S₃` is not normal. -/
theorem nonnormal_instance :
    ¬ (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)).Normal ∧
    ∃ φ : Equiv.Perm (Fin 3) ⧸ MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) → Fin 3,
      (∀ g : Equiv.Perm (Fin 3),
        φ (g : Equiv.Perm (Fin 3) ⧸ MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3))
          = g • (0 : Fin 3)) ∧
      Function.Injective φ ∧
      Set.range φ = MulAction.orbit (Equiv.Perm (Fin 3)) (0 : Fin 3) := by
  refine ⟨?_, orbit_map_bijection (G := Equiv.Perm (Fin 3)) (0 : Fin 3)⟩
  intro hn
  have hmem : Equiv.swap (1 : Fin 3) 2 ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) := by
    rw [MulAction.mem_stabilizer_iff]; decide
  have := hn.conj_mem _ hmem (Equiv.swap 0 1)
  rw [MulAction.mem_stabilizer_iff] at this
  revert this
  decide

theorem certificate :
    (∀ (G : Type) [Group G] (H : Subgroup G) (g h : G),
      (g : G ⧸ H) = (h : G ⧸ H) ↔ g • (H : Set G) = h • (H : Set G)) ∧
    (∀ (G X : Type) [Group G] (H : Subgroup G) (f : G → X),
      (∃ φ : G ⧸ H → X, ∀ g : G, φ (g : G ⧸ H) = f g) ↔
        (∀ g h : G, (g : G ⧸ H) = (h : G ⧸ H) → f g = f h)) ∧
    (∀ (G X : Type) [Group G] (H : Subgroup G) (f : G → X) (φ : G ⧸ H → X),
      (∀ g : G, φ (g : G ⧸ H) = f g) →
      (Function.Injective φ ↔ (∀ g h : G, f g = f h → (g : G ⧸ H) = (h : G ⧸ H)))) ∧
    (∀ (G X : Type) [Group G] (H : Subgroup G) (f : G → X) (φ : G ⧸ H → X),
      (∀ g : G, φ (g : G ⧸ H) = f g) → Set.range φ = Set.range f) ∧
    ((∀ g h : Equiv.Perm (Fin 3), id g = id h → (g : _ ⧸ H12) = (h : _ ⧸ H12)) ∧
      ¬ ∃ φ : Equiv.Perm (Fin 3) ⧸ H12 → Equiv.Perm (Fin 3),
        ∀ g : Equiv.Perm (Fin 3), φ (g : _ ⧸ H12) = id g) ∧
    ((∀ g h : Equiv.Perm (Fin 3), (g : _ ⧸ H12) = (h : _ ⧸ H12) →
        (fun _ : Equiv.Perm (Fin 3) => ()) g = (fun _ : Equiv.Perm (Fin 3) => ()) h) ∧
      (∃ φ : Equiv.Perm (Fin 3) ⧸ H12 → Unit,
        ∀ g : Equiv.Perm (Fin 3), φ (g : _ ⧸ H12) = (fun _ : Equiv.Perm (Fin 3) => ()) g) ∧
      (∀ φ : Equiv.Perm (Fin 3) ⧸ H12 → Unit,
        (∀ g : Equiv.Perm (Fin 3), φ (g : _ ⧸ H12) = (fun _ : Equiv.Perm (Fin 3) => ()) g) →
        ¬ Function.Injective φ) ∧
      (((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ H12) ≠
        ((Equiv.swap 0 2 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ H12))) ∧
    (∀ (G X : Type) [Group G] [MulAction G X] (x : X),
      (∀ g h : G, (g : G ⧸ MulAction.stabilizer G x) = (h : G ⧸ MulAction.stabilizer G x) ↔
        g • x = h • x) ∧
      ∃ φ : G ⧸ MulAction.stabilizer G x → X,
        (∀ g : G, φ (g : G ⧸ MulAction.stabilizer G x) = g • x) ∧ Function.Injective φ ∧
          Set.range φ = MulAction.orbit G x) ∧
    (Infinite (Multiplicative ℤ) ∧
      ∃ φ : Multiplicative ℤ ⧸ MulAction.stabilizer (Multiplicative ℤ) (1 : Multiplicative ℤ) →
          Multiplicative ℤ,
        (∀ g : Multiplicative ℤ,
          φ (g : Multiplicative ℤ ⧸ MulAction.stabilizer (Multiplicative ℤ) (1 : Multiplicative ℤ))
            = g • (1 : Multiplicative ℤ)) ∧
        Function.Injective φ ∧
        Set.range φ = MulAction.orbit (Multiplicative ℤ) (1 : Multiplicative ℤ)) ∧
    (¬ (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)).Normal ∧
      ∃ φ : Equiv.Perm (Fin 3) ⧸ MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) → Fin 3,
        (∀ g : Equiv.Perm (Fin 3),
          φ (g : Equiv.Perm (Fin 3) ⧸ MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3))
            = g • (0 : Fin 3)) ∧
        Function.Injective φ ∧
        Set.range φ = MulAction.orbit (Equiv.Perm (Fin 3)) (0 : Fin 3)) :=
  ⟨fun _ _ H g h => coset_eq_iff H g h,
   fun _ _ _ H f => blank1 H f,
   fun _ _ _ H f φ hφ => blank2 H f φ hφ,
   fun _ _ _ H f φ hφ => blank3 H f φ hφ,
   blank1_wrong, blank2_wrong,
   fun _ _ _ _ x => ⟨orbit_coset_iff x, orbit_map_bijection x⟩,
   infinite_instance, nonnormal_instance⟩

end Arche.Developments.OrbitMapFibres.Check05
