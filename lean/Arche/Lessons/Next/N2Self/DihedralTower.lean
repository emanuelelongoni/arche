import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic

/-!
# A tower that never stops

Certificate for `x.grp.self.dihedral-tower.solution`.  The groups `D` and `D'` are groups of
permutations of the real line, as in the prose.
-/

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Next.N2Self.DihedralTower

open Equiv

/-! ### The maps `x ↦ ± x + b` -/

theorem sign_sq (ε : ℤˣ) : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num

/-- The map `x ↦ ε x + b` with `ε = ± 1`. -/
def aff (ε : ℤˣ) (b : ℝ) : Perm ℝ where
  toFun x := ((ε : ℤ) : ℝ) * x + b
  invFun x := ((ε : ℤ) : ℝ) * (x - b)
  left_inv x := by linear_combination x * sign_sq ε
  right_inv x := by linear_combination (x - b) * sign_sq ε

theorem aff_apply (ε : ℤˣ) (b x : ℝ) : aff ε b x = ((ε : ℤ) : ℝ) * x + b := rfl

theorem aff_one : aff 1 0 = 1 := by
  ext x
  simp [aff_apply]

theorem aff_mul (ε δ : ℤˣ) (b c : ℝ) :
    aff ε b * aff δ c = aff (ε * δ) (((ε : ℤ) : ℝ) * c + b) := by
  ext x
  simp only [Perm.mul_apply, aff_apply, Units.val_mul, Int.cast_mul]
  ring

theorem aff_inv (ε : ℤˣ) (b : ℝ) : (aff ε b)⁻¹ = aff ε (-(((ε : ℤ) : ℝ) * b)) := by
  ext x
  change ((ε : ℤ) : ℝ) * (x - b) = ((ε : ℤ) : ℝ) * x + -(((ε : ℤ) : ℝ) * b)
  ring

theorem aff_inj {ε δ : ℤˣ} {b c : ℝ} (h : aff ε b = aff δ c) : ε = δ ∧ b = c := by
  have h0 := congrArg (fun g : Perm ℝ => g 0) h
  have h1 := congrArg (fun g : Perm ℝ => g 1) h
  simp only [aff_apply, mul_zero, zero_add, mul_one] at h0 h1
  rw [h0, add_left_inj] at h1
  exact ⟨Units.ext (Int.cast_injective h1), h0⟩

/-- The two calculations of Step 2 in one formula. -/
theorem aff_conj (ε δ : ℤˣ) (b c : ℝ) : aff ε c * aff δ b * (aff ε c)⁻¹ =
    aff δ (((ε : ℤ) : ℝ) * b + c - ((δ : ℤ) : ℝ) * c) := by
  rw [mul_inv_eq_iff_eq_mul, aff_mul, aff_mul, mul_comm ε δ]
  congr 1
  ring

theorem sign_mem (B : AddSubgroup ℝ) (ε : ℤˣ) {b : ℝ} (hb : b ∈ B) : ((ε : ℤ) : ℝ) * b ∈ B := by
  rw [← zsmul_eq_mul]
  exact B.zsmul_mem hb _

/-- The group of all maps `x ↦ ± x + b` with `b` in a given group `B` of real numbers. -/
def maps (B : AddSubgroup ℝ) : Subgroup (Perm ℝ) where
  carrier := {g | ∃ ε : ℤˣ, ∃ b ∈ B, g = aff ε b}
  one_mem' := ⟨1, 0, B.zero_mem, aff_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨ε, b, hb, rfl⟩ ⟨δ, c, hc, rfl⟩
    exact ⟨_, _, B.add_mem (sign_mem B ε hc) hb, aff_mul ..⟩
  inv_mem' := by
    rintro _ ⟨ε, b, hb, rfl⟩
    exact ⟨_, _, B.neg_mem (sign_mem B ε hb), aff_inv ..⟩

/-- The integers in the real line. -/
def Ints : AddSubgroup ℝ := (Int.castAddHom ℝ).range

/-- The numbers `k / 2` with an integer `k`. -/
def Halves : AddSubgroup ℝ := ((AddMonoidHom.mulRight (1 / 2 : ℝ)).comp (Int.castAddHom ℝ)).range

theorem mem_halves {b : ℝ} : b ∈ Halves ↔ ∃ k : ℤ, b = k / 2 := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp [div_eq_mul_inv]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp [div_eq_mul_inv]⟩

/-- `D`: the maps `x ↦ ± x + b` with an integer `b`. -/
abbrev D : Subgroup (Perm ℝ) := maps Ints

/-- `D'`: the maps `x ↦ ± x + b` with `b ∈ ½ ℤ`. -/
abbrev D' : Subgroup (Perm ℝ) := maps Halves

/-! ### Step 1: where an automorphism sends the shift and the reflection -/

/-- The shift `x ↦ x + k`. -/
def T (k : ℤ) : D := ⟨aff 1 k, 1, k, ⟨k, rfl⟩, rfl⟩

/-- The reflection `x ↦ - x + k`. -/
def S (k : ℤ) : D := ⟨aff (-1) k, -1, k, ⟨k, rfl⟩, rfl⟩

theorem cases (g : D) : (∃ k, g = T k) ∨ ∃ k, g = S k := by
  obtain ⟨_, ε, _, ⟨k, rfl⟩, rfl⟩ := g
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr ⟨k, rfl⟩

theorem T_inj {j k : ℤ} (h : T j = T k) : j = k :=
  Int.cast_injective (aff_inj (congrArg Subtype.val h)).2

theorem T_zero : T 0 = 1 := Subtype.ext (by simp [T, aff_one])

theorem T_mul (j k : ℤ) : T j * T k = T (j + k) := by
  refine Subtype.ext ((aff_mul ..).trans ?_)
  simp [T, add_comm]

/-- The map `x ↦ x + b` is `t^b`. -/
theorem T_zpow (a k : ℤ) : T a ^ k = T (a * k) := by
  let φ : Multiplicative ℤ →* D :=
    { toFun := fun m => T m.toAdd, map_one' := T_zero, map_mul' := fun x y => (T_mul _ _).symm }
  have h := (map_zpow φ (Multiplicative.ofAdd a) k).symm
  rw [← ofAdd_zsmul, smul_eq_mul, mul_comm] at h
  exact h

/-- The map `x ↦ - x + b` is `t^b s`. -/
theorem S_eq (k : ℤ) : S k = T k * S 0 := by
  refine Subtype.ext (Eq.trans ?_ (aff_mul ..).symm)
  simp [S]

/-- The reflections have order `2`. -/
theorem S_sq (k : ℤ) : S k * S k = 1 := by
  refine Subtype.ext ((aff_mul ..).trans ?_)
  simp [aff_one]

/-- Shifts other than the identity do not have order `2`. -/
theorem T_sq {k : ℤ} (h : T k * T k = 1) : k = 0 := by
  rw [T_mul, ← T_zero] at h
  have := T_inj h
  omega

/-- An automorphism sends `t` to a shift. -/
theorem shift_to_shift (f : MulAut D) : ∃ a, f (T 1) = T a := by
  rcases cases (f (T 1)) with h | ⟨k, hk⟩
  · exact h
  · have h2 : T 1 * T 1 = 1 := f.injective (by rw [map_mul, hk, S_sq, map_one])
    exact absurd (T_sq h2) one_ne_zero

/-- Step 1: `f(t)` generates the group of the shifts, so it is `x ↦ x + ε`, and `f(s)` is a
reflection `x ↦ - x + k`. -/
theorem step1 (f : MulAut D) : ∃ (ε : ℤˣ) (k : ℤ), f (T 1) = T ε ∧ f (S 0) = S k := by
  obtain ⟨a, ha⟩ := shift_to_shift f
  obtain ⟨b, hb⟩ := shift_to_shift f⁻¹
  have hab : a * b = 1 := by
    apply T_inj
    rw [← T_zpow, ← ha, ← map_zpow, T_zpow, one_mul, ← hb, MulAut.apply_inv_self]
  rcases cases (f (S 0)) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2 : T k * T k = 1 := by rw [← hk, ← map_mul, S_sq, map_one]
    have h1 : S 0 = 1 := f.injective (by rw [hk, T_sq h2, T_zero, map_one])
    have h3 : aff (-1) ((0 : ℤ) : ℝ) = aff 1 0 := (congrArg Subtype.val h1).trans aff_one.symm
    exact absurd (aff_inj h3).1 (by decide)
  · exact ⟨Units.mkOfMulEqOne a b hab, k, ha, hk⟩

/-- `t` and `s` generate `D`: an automorphism is known from its values there. -/
theorem agree {f g : MulAut D} (ht : f (T 1) = g (T 1)) (hs : f (S 0) = g (S 0)) : f = g := by
  have shifts : ∀ k, f (T k) = g (T k) := fun k => by
    rw [← one_mul k, ← T_zpow, map_zpow, map_zpow, ht]
  ext1 x
  rcases cases x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact shifts k
  · rw [S_eq, map_mul, map_mul, shifts, hs]

/-! ### Step 2: conjugation by the elements of `D'` -/

theorem stable {u g : Perm ℝ} (hu : u ∈ D') (hg : g ∈ D) : u * g * u⁻¹ ∈ D := by
  obtain ⟨ε, c, hc, rfl⟩ := hu
  obtain ⟨δ, b, hb, rfl⟩ := hg
  obtain ⟨k, rfl⟩ := mem_halves.mp hc
  refine ⟨δ, _, ?_, aff_conj ..⟩
  rw [add_sub_assoc]
  refine Ints.add_mem (sign_mem Ints ε hb) ?_
  rcases Int.units_eq_one_or δ with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨k, by simp⟩

/-- `u ↦ (conjugation by u)` as a homomorphism from `D'` to `Aut(D)`. -/
def conjOn : D' →* MulAut D where
  toFun u :=
    { toFun := fun g => ⟨u * g * (u : Perm ℝ)⁻¹, stable u.2 g.2⟩
      invFun := fun g => ⟨(u : Perm ℝ)⁻¹ * g * (u : Perm ℝ)⁻¹⁻¹, stable (inv_mem u.2) g.2⟩
      left_inv := fun g => Subtype.ext (by simp only; group)
      right_inv := fun g => Subtype.ext (by simp only; group)
      map_mul' := fun g h => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  map_one' := by
    ext1 g
    exact Subtype.ext (by simp)
  map_mul' u v := by
    ext1 g
    exact Subtype.ext (by simp [mul_assoc])

theorem conjOn_coe (u : D') (g : D) : (conjOn u g : Perm ℝ) = u * g * (u : Perm ℝ)⁻¹ := rfl

/-- `u t u⁻¹` and `u s u⁻¹` for `u(x) = ε x + k / 2`. -/
theorem conj_values (ε : ℤˣ) (k : ℤ) (h : aff ε (k / 2) ∈ D') :
    conjOn ⟨_, h⟩ (T 1) = T ε ∧ conjOn ⟨_, h⟩ (S 0) = S k := by
  constructor
  · refine Subtype.ext ((aff_conj ..).trans ?_)
    simp [T]
  · refine Subtype.ext ((aff_conj ..).trans ?_)
    simp [S]

/-- Part (a): every automorphism of `D` is conjugation by exactly one element of `D'`. -/
theorem partA (f : MulAut D) : ∃! u : D', ∀ g : D, (f g : Perm ℝ) = u * g * (u : Perm ℝ)⁻¹ := by
  obtain ⟨ε, k, ht, hs⟩ := step1 f
  have hu : aff ε (k / 2) ∈ D' := ⟨ε, _, mem_halves.mpr ⟨k, rfl⟩, rfl⟩
  have hv := conj_values ε k hu
  have same : f = conjOn ⟨_, hu⟩ := agree (ht.trans hv.1.symm) (hs.trans hv.2.symm)
  refine ⟨⟨_, hu⟩, fun g => by rw [same]; rfl, ?_⟩
  rintro ⟨_, δ, c, hc, rfl⟩ h
  obtain ⟨m, rfl⟩ := mem_halves.mp hc
  have hw := conj_values δ m ⟨δ, _, hc, rfl⟩
  have e1 : T ε = T δ := by rw [← ht, ← hw.1]; exact Subtype.ext (h _)
  have e2 : S k = S m := by rw [← hs, ← hw.2]; exact Subtype.ext (h _)
  have e3 : ε = δ := Units.ext (T_inj e1)
  have e4 : k = m := Int.cast_injective (aff_inj (congrArg Subtype.val e2)).2
  subst e3 e4
  rfl

/-! ### Step 3: the group of automorphisms -/

theorem conjOn_bijective : Function.Bijective conjOn := by
  constructor
  · intro u v h
    exact (partA (conjOn u)).unique (fun _ => rfl) (fun g => by rw [h]; rfl)
  · intro f
    obtain ⟨u, hu, -⟩ := partA f
    exact ⟨u, MulEquiv.ext fun g => Subtype.ext (hu g).symm⟩

theorem D_le : D ≤ D' := by
  rintro _ ⟨ε, _, ⟨k, rfl⟩, rfl⟩
  exact ⟨ε, _, mem_halves.mpr ⟨2 * k, by simp⟩, rfl⟩

theorem mem_D_iff (ε : ℤˣ) (k : ℤ) : aff ε (k / 2) ∈ D ↔ Even k := by
  constructor
  · rintro ⟨δ, _, ⟨m, rfl⟩, h⟩
    have e : (k : ℝ) / 2 = m := (aff_inj h).2
    refine ⟨m, ?_⟩
    have : (k : ℝ) = ((m + m : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · rintro ⟨m, rfl⟩
    exact ⟨ε, _, ⟨m, rfl⟩, by congr 1; simp⟩

/-- `D` has index `2` in `D'`. -/
theorem index_D : (D.subgroupOf D').index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨⟨aff 1 ((1 : ℤ) / 2), 1, _, mem_halves.mpr ⟨1, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨_, ε, c, hc, rfl⟩
  obtain ⟨k, rfl⟩ := mem_halves.mp hc
  have e : aff ε (k / 2) * aff 1 ((1 : ℤ) / 2) = aff ε (((ε + k : ℤ) : ℝ) / 2) := by
    rw [aff_mul, mul_one]
    congr 1
    push_cast
    ring
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
  change Xor (aff ε (k / 2) * aff 1 ((1 : ℤ) / 2) ∈ D) (aff ε (k / 2) ∈ D)
  rw [e, mem_D_iff, mem_D_iff]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.even_or_odd k with h | h
  all_goals
    simp only [Units.val_one, Units.val_neg, Xor, Int.even_add, even_neg, h,
      Int.not_even_iff_odd]
  all_goals simp_all

/-- The elements of `D` give the inner automorphisms, so `Inn(D)` has index `2`. -/
theorem index_inner : (MulAut.conj : D →* MulAut D).range.index = 2 := by
  let E : D' ≃* MulAut D := MulEquiv.ofBijective conjOn conjOn_bijective
  have h : (MulAut.conj : D →* MulAut D).range = (D.subgroupOf D').map E.toMonoidHom := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨⟨g, D_le g.2⟩, g.2, MulEquiv.ext fun x => Subtype.ext rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, MulEquiv.ext fun x => Subtype.ext rfl⟩
  rw [h]
  exact (Subgroup.index_map_equiv _ E).trans index_D

/-- Conjugation by `x ↦ 2 x` doubles all lengths. -/
theorem double_conj (ε : ℤˣ) (b : ℝ) :
    MulAut.conj (Equiv.mulLeft₀ (2 : ℝ) two_ne_zero) (aff ε b) = aff ε (2 * b) := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  ext x
  change 2 * (((ε : ℤ) : ℝ) * x + b) = ((ε : ℤ) : ℝ) * (2 * x) + 2 * b
  ring

/-- Conjugation by `x ↦ 2 x` is an isomorphism from `D'` to `D`. -/
def double : D' ≃* D :=
  ((MulAut.conj (Equiv.mulLeft₀ (2 : ℝ) two_ne_zero)).subgroupMap D').trans <|
    MulEquiv.subgroupCongr <| by
      ext g
      constructor
      · rintro ⟨_, ⟨ε, c, hc, rfl⟩, rfl⟩
        obtain ⟨k, rfl⟩ := mem_halves.mp hc
        exact ⟨ε, _, ⟨k, rfl⟩, (double_conj ..).trans (by congr 1; simp; ring)⟩
      · rintro ⟨ε, _, ⟨k, rfl⟩, rfl⟩
        exact ⟨aff ε (k / 2), ⟨ε, _, mem_halves.mpr ⟨k, rfl⟩, rfl⟩,
          (double_conj ..).trans (by congr 1; simp; ring)⟩

/-- `Aut(D)` is isomorphic to `D`. -/
def autD : MulAut D ≃* D :=
  (MulEquiv.ofBijective conjOn conjOn_bijective).symm.trans double

theorem conj_injective : Function.Injective (MulAut.conj : D →* MulAut D) := by
  intro g h e
  have : conjOn ⟨g, D_le g.2⟩ = conjOn ⟨h, D_le h.2⟩ :=
    MulEquiv.ext fun x => Subtype.ext (congrArg Subtype.val (DFunLike.congr_fun e x))
  exact Subtype.ext (congrArg (fun u : D' => (u : Perm ℝ)) (conjOn_bijective.1 this))

/-! ### The sequence -/

/-- A group is complete if its centre is trivial and every automorphism is a conjugation. -/
def Complete (G : Type) [Group G] : Prop :=
  Subgroup.center G = ⊥ ∧ ∀ α : MulAut G, ∃ g : G, ∀ x, α x = g * x * g⁻¹

/-- The sequence `D`, `Aut(D)`, `Aut(Aut(D))`, and so on. -/
def tower : ℕ → (G : Type) × Group G
  | 0 => ⟨D, inferInstance⟩
  | n + 1 => ⟨@MulAut (tower n).1 (tower n).2.toMul, @MulAut.instGroup _ (tower n).2.toMul⟩

instance (n : ℕ) : Group (tower n).1 := (tower n).2

/-- What Step 3 proves for `D` holds for every group isomorphic to `D`. -/
theorem transport {G : Type} [Group G] (e : G ≃* D) :
    Function.Injective (MulAut.conj : G →* MulAut G) ∧
      (MulAut.conj : G →* MulAut G).range.index = 2 := by
  let A : MulAut G ≃* MulAut D := MulAut.congr e
  have comm : ∀ g : G, A (MulAut.conj g) = MulAut.conj (e g) := fun g => by
    ext1 x
    change e (g * e.symm x * g⁻¹) = e g * x * (e g)⁻¹
    simp
  constructor
  · intro g h eq
    exact e.injective (conj_injective (by rw [← comm, ← comm, eq]))
  · have h : (MulAut.conj : G →* MulAut G).range.map A.toMonoidHom =
        (MulAut.conj : D →* MulAut D).range := by
      ext f
      constructor
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
        exact ⟨e g, (comm g).symm⟩
      · rintro ⟨g, rfl⟩
        exact ⟨_, ⟨e.symm g, rfl⟩, (comm _).trans (by rw [e.apply_symm_apply])⟩
    exact (Subgroup.index_map_equiv _ A).symm.trans ((congrArg Subgroup.index h).trans index_inner)

theorem not_complete {G : Type} [Group G] (h : (MulAut.conj : G →* MulAut G).range.index = 2) :
    ¬ Complete G := by
  rintro ⟨-, all⟩
  have : (MulAut.conj : G →* MulAut G).range = ⊤ := by
    rw [MonoidHom.range_eq_top]
    intro α
    obtain ⟨g, hg⟩ := all α
    exact ⟨g, MulEquiv.ext fun x => (hg x).symm⟩
  rw [this, Subgroup.index_top] at h
  exact absurd h (by norm_num)

theorem tower_iso : ∀ n, Nonempty ((tower n).1 ≃* D)
  | 0 => ⟨MulEquiv.refl D⟩
  | n + 1 => by
    obtain ⟨e⟩ := tower_iso n
    exact ⟨(MulAut.congr e : MulAut (tower n).1 ≃* MulAut D).trans autD⟩

/-- **`x.grp.self.dihedral-tower.solution`.** (a) Every automorphism of `D` is conjugation by
exactly one element of `D'`, and every element of `D'` gives one. (b) `Aut(D) ≅ D`, `Inn(D)` has
index `2` in `Aut(D)`, and in the sequence every group is isomorphic to `D` and none is complete.
Remark: `g ↦ c_g` makes each group of the sequence a subgroup of index `2` in the next. -/
theorem solution :
    ((∀ f : MulAut D, ∃! u : D', ∀ g : D, (f g : Perm ℝ) = u * g * (u : Perm ℝ)⁻¹) ∧
      ∀ u : D', ∃ f : MulAut D, ∀ g : D, (f g : Perm ℝ) = u * g * (u : Perm ℝ)⁻¹) ∧
    (Nonempty (MulAut D ≃* D) ∧ (MulAut.conj : D →* MulAut D).range.index = 2 ∧
      (tower 0 = ⟨D, inferInstance⟩ ∧ ∀ n, tower (n + 1) = ⟨MulAut (tower n).1, inferInstance⟩) ∧
      ∀ n, Nonempty ((tower n).1 ≃* D) ∧ ¬ Complete (tower n).1) ∧
    ∀ n, Function.Injective (MulAut.conj : (tower n).1 →* MulAut (tower n).1) ∧
      (MulAut.conj : (tower n).1 →* MulAut (tower n).1).range.index = 2 := by
  have all : ∀ n, Function.Injective (MulAut.conj : (tower n).1 →* MulAut (tower n).1) ∧
      (MulAut.conj : (tower n).1 →* MulAut (tower n).1).range.index = 2 := fun n => by
    obtain ⟨e⟩ := tower_iso n
    exact transport e
  exact ⟨⟨partA, fun u => ⟨conjOn u, fun _ => rfl⟩⟩,
    ⟨⟨autD⟩, index_inner, ⟨rfl, fun _ => rfl⟩, fun n => ⟨tower_iso n, not_complete (all n).2⟩⟩,
    all⟩

end Arche.Lessons.Next.N2Self.DihedralTower
