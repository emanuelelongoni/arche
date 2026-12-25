import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificates for the drills of `library/drills/dev.grp.actions.n-factorial.small-index.yaml`.

`G ⧸ H` is the set of left cosets of `H`, and `g • c` is the coset to which `g` moves the coset `c`.
`H.index` is `[G : H]`, `H.normalCore` is the core of `H`, and `N.relIndex H` is `[H : N]` for `N ≤ H`.
For an infinite group `Nat.card G = 0`, so a statement about `Nat.card G = 36` is about finite groups.
-/

namespace Arche.Drills.Items.SmallIndex

open MulAction Subgroup

/-! ### General facts -/

section General

variable {G : Type*} [Group G]

/-- The core is the largest normal subgroup inside `H`. -/
theorem core_largest (H : Subgroup G) :
    H.normalCore.Normal ∧ H.normalCore ≤ H ∧
      ∀ M : Subgroup G, M.Normal → M ≤ H → M ≤ H.normalCore :=
  ⟨H.normalCore_normal, H.normalCore_le, fun _ hM h => by
    have := hM; exact normal_le_normalCore.2 h⟩

/-- `[H : N] = 1` for the core `N` exactly when `H` is normal. -/
theorem relIndex_core_eq_one (H : Subgroup G) : H.normalCore.relIndex H = 1 ↔ H.Normal := by
  rw [relIndex_eq_one]
  constructor
  · intro h
    rw [le_antisymm h H.normalCore_le]
    infer_instance
  · intro h
    rw [H.normalCore_eq_self]

/-- `[H : N]` divides `(n - 1)!`, where `n` is the index of `H` and `N` its core. -/
theorem relIndex_core_dvd (H : Subgroup G) [H.FiniteIndex] :
    H.normalCore.relIndex H ∣ (H.index - 1).factorial := by
  apply Nat.dvd_of_mul_dvd_mul_left H.index_pos
  rw [mul_comm H.index, relIndex_mul_index H.normalCore_le,
    Nat.mul_factorial_pred H.index_pos.ne']
  exact H.index_normalCore_dvd_factorial_index

/-- `|N| · [H : N] = |H|` for the core `N` of `H`. -/
theorem card_core_mul (H : Subgroup G) :
    Nat.card H.normalCore * H.normalCore.relIndex H = Nat.card H := by
  rw [mul_comm, relIndex, ← (H.normalCore.subgroupOf H).index_mul_card,
    Nat.card_congr (subgroupOfEquivOfLe H.normalCore_le).toEquiv]

/-- The `n` cosets of `H` can be permuted in `n!` ways. -/
theorem card_perm_cosets (H : Subgroup G) [H.FiniteIndex] :
    Nat.card (Equiv.Perm (G ⧸ H)) = H.index.factorial := by
  rw [Nat.card_perm]; rfl

/-- If different elements of `G` always move the cosets differently, then `G` is finite and `|G|`
divides `n!`. -/
theorem fits (H : Subgroup G) [H.FiniteIndex]
    (h : ∀ a b : G, (∀ c : G ⧸ H, a • c = b • c) → a = b) :
    Finite G ∧ Nat.card G ∣ H.index.factorial := by
  have inj : Function.Injective (toPermHom G (G ⧸ H)) := fun a b hab =>
    h a b fun c => congrArg (fun σ : Equiv.Perm (G ⧸ H) => σ c) hab
  refine ⟨Finite.of_injective _ inj, ?_⟩
  rw [← card_perm_cosets H]
  exact card_dvd_of_injective _ inj

/-- If `G` acts transitively and faithfully on `X`, then different elements of `G` move the left
cosets of a stabiliser differently. -/
theorem faithful_on_cosets {X : Type*} [MulAction G X] [IsPretransitive G X] [FaithfulSMul G X]
    (x : X) (a b : G) (h : ∀ c : G ⧸ stabilizer G x, a • c = b • c) : a = b := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨g, rfl⟩ := exists_smul_eq G x y
  have := QuotientGroup.eq.1 (h (g : G ⧸ stabilizer G x)).symm
  have e : ((b * g)⁻¹ * (a * g)) • x = x := this
  rw [mul_smul, inv_smul_eq_iff] at e
  simpa [mul_smul] using e

/-- The subgroup `{e, s}` for an element `s` with `s² = e`. -/
def pair (s : G) (hs : s * s = 1) : Subgroup G where
  carrier := {1, s}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl hs
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_left hs)

theorem mem_pair {s : G} {hs : s * s = 1} {g : G} : g ∈ pair s hs ↔ g = 1 ∨ g = s := Iff.rfl

theorem card_pair {s : G} (hs : s * s = 1) (h : s ≠ 1) : Nat.card (pair s hs) = 2 :=
  Set.ncard_pair h.symm

theorem index_of_card [Finite G] (H : Subgroup G) {g h n : ℕ} (hG : Nat.card G = g)
    (hH : Nat.card H = h) (hn : g = n * h) (h0 : 0 < h) : H.index = n := by
  rw [index_eq_card_div, hG, hH, hn, Nat.mul_div_cancel _ h0]

end General

/-! ### More elements than permutations -/

/-- The reflection `sr i` in the group of symmetries of a regular `n`-gon, and the identity. The
reflections of a square in a diagonal are among these. -/
def reflection (n : ℕ) (i : ZMod n) : Subgroup (DihedralGroup n) :=
  pair (DihedralGroup.sr i) (DihedralGroup.sr_mul_self i)

theorem card_reflection (n : ℕ) (i : ZMod n) : Nat.card (reflection n i) = 2 :=
  card_pair _ (by rw [DihedralGroup.one_def]; exact fun h => nomatch h)

/-- The map `x ↦ ax + b` of the residues modulo `5`, for `a ≠ 0`. -/
def affine (p : (ZMod 5)ˣ × ZMod 5) : Equiv.Perm (ZMod 5) where
  toFun x := p.1 * x + p.2
  invFun x := ((p.1⁻¹ : (ZMod 5)ˣ) : ZMod 5) * (x - p.2)
  left_inv x := by simp
  right_inv x := by simp

/-- The group of the maps `x ↦ ax + b` with `a ≠ 0` of the residues modulo `5`. -/
def Aff5 : Subgroup (Equiv.Perm (ZMod 5)) where
  carrier := Set.range affine
  one_mem' := ⟨(1, 0), by ext x; simp [affine]⟩
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    refine ⟨(p.1 * q.1, p.1 * q.2 + p.2), ?_⟩
    ext x
    simp [affine, mul_add, mul_assoc, add_assoc]
  inv_mem' := by
    rintro _ ⟨p, rfl⟩
    refine ⟨(p.1⁻¹, -(((p.1⁻¹ : (ZMod 5)ˣ) : ZMod 5) * p.2)), ?_⟩
    rw [eq_inv_iff_mul_eq_one]
    ext x
    simp [affine, mul_add]

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem card_aff5 : Nat.card Aff5 = 20 := by
  have inj : Function.Injective affine := by
    intro p q h
    have h0 := congrArg (fun σ : Equiv.Perm (ZMod 5) => σ 0) h
    have h1 := congrArg (fun σ : Equiv.Perm (ZMod 5) => σ 1) h
    simp only [affine, Equiv.coe_fn_mk, mul_zero, zero_add, mul_one] at h0 h1
    rw [h0] at h1
    exact Prod.ext (Units.ext (add_right_cancel h1)) h0
  change Nat.card (Set.range affine) = 20
  rw [Nat.card_congr (Equiv.ofInjective _ inj).symm, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ZMod.card_units, ZMod.card]

instance : IsPretransitive Aff5 (ZMod 5) :=
  ⟨fun x y => ⟨⟨affine (1, y - x), _, rfl⟩, by
    change ((1 : (ZMod 5)ˣ) : ZMod 5) * x + (y - x) = y
    simp⟩⟩

/-- The maps `x ↦ ax` among the maps `x ↦ ax + b`: those that leave `0` in its place. -/
def Lin5 : Subgroup Aff5 := stabilizer Aff5 (0 : ZMod 5)

/-- `Lin5` consists of the maps with `b = 0`. -/
theorem mem_lin5 (p : (ZMod 5)ˣ × ZMod 5) : (⟨affine p, p, rfl⟩ : Aff5) ∈ Lin5 ↔ p.2 = 0 := by
  change (p.1 : ZMod 5) * 0 + p.2 = 0 ↔ p.2 = 0
  simp

theorem index_lin5 : Lin5.index = 5 := by
  rw [Lin5, index_stabilizer_of_transitive, Nat.card_zmod]

theorem card_lin5 : Nat.card Lin5 = 4 := by
  have := Lin5.card_mul_index
  rw [index_lin5, card_aff5] at this
  omega

/-- Two different elements of `G` move the left cosets of `H` in the same way. -/
def TwoAgree {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∃ a b : G, a ≠ b ∧ ∀ c : G ⧸ H, a • c = b • c

theorem twoAgree_of_not_fits {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex]
    (h : ¬ (Finite G ∧ Nat.card G ∣ H.index.factorial)) : TwoAgree H := by
  by_contra hn
  exact h (fits H fun a b hab => by_contra fun hne => hn ⟨a, b, hne, hab⟩)

/-- Drill `dev.grp.actions.n-factorial.small-index/forced-to-agree`. In options 1, 3 and 4 two
different elements move the cosets in the same way, in every group with these numbers. In options 0
and 2 this is not forced: in the group of the symmetries of a square with `H` generated by any
reflection, and in the group of the maps `x ↦ ax + b` modulo `5` with `H` the maps with `b = 0`, all
elements move the cosets differently. The numbers of cosets are `4, 4, 5, 3, 100`, and `n` cosets can
be permuted in `n!` ways. -/
theorem forced_to_agree :
    ((¬ ∀ (G : Type) [Group G] (H : Subgroup G),
        Nat.card G = 8 → Nat.card H = 2 → TwoAgree H) ∧
      (∀ (G : Type*) [Group G] (H : Subgroup G),
        Nat.card G = 40 → Nat.card H = 10 → TwoAgree H) ∧
      (¬ ∀ (G : Type) [Group G] (H : Subgroup G),
        Nat.card G = 20 → Nat.card H = 4 → TwoAgree H) ∧
      (∀ (G : Type*) [Group G] (H : Subgroup G),
        Nat.card G = 18 → Nat.card H = 6 → TwoAgree H) ∧
      (∀ (G : Type*) [Group G] (H : Subgroup G),
        Infinite G → H.index = 100 → TwoAgree H)) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      (Nat.card G = 8 → Nat.card H = 2 → H.index = 4) ∧
      (Nat.card G = 40 → Nat.card H = 10 → H.index = 4) ∧
      (Nat.card G = 20 → Nat.card H = 4 → H.index = 5) ∧
      (Nat.card G = 18 → Nat.card H = 6 → H.index = 3) ∧
      (H.index ≠ 0 → Nat.card (Equiv.Perm (G ⧸ H)) = H.index.factorial)) ∧
    (Nat.factorial 4 = 24 ∧ Nat.factorial 5 = 120 ∧ Nat.factorial 3 = 6) ∧
    (∀ i : ZMod 4, Nat.card (DihedralGroup 4) = 8 ∧ Nat.card (reflection 4 i) = 2 ∧
      ¬ TwoAgree (reflection 4 i)) ∧
    (Nat.card Aff5 = 20 ∧ Nat.card Lin5 = 4 ∧ ¬ TwoAgree Lin5) := by
  have idx : ∀ (G : Type _) [Group G] (H : Subgroup G) (g h n : ℕ), Nat.card G = g →
      Nat.card H = h → g = n * h → 0 < h → 0 < g → H.index = n := by
    intro G _ H g h n hG hH hn h0 hg
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    exact index_of_card H hG hH hn h0
  have sq : ∀ i : ZMod 4, Nat.card (DihedralGroup 4) = 8 ∧ Nat.card (reflection 4 i) = 2 ∧
      ¬ TwoAgree (reflection 4 i) := by
    refine fun i => ⟨by rw [DihedralGroup.nat_card], card_reflection 4 i, ?_⟩
    rintro ⟨a, b, hab, h⟩
    refine hab ((by decide : ∀ (i : ZMod 4) (a b : DihedralGroup 4),
      (∀ g : DihedralGroup 4, (b * g)⁻¹ * (a * g) = 1 ∨
        (b * g)⁻¹ * (a * g) = DihedralGroup.sr i) → a = b) i a b fun g => ?_)
    exact QuotientGroup.eq.1 (h (g : DihedralGroup 4 ⧸ reflection 4 i)).symm
  have af : Nat.card Aff5 = 20 ∧ Nat.card Lin5 = 4 ∧ ¬ TwoAgree Lin5 :=
    ⟨card_aff5, card_lin5, fun ⟨a, b, hab, h⟩ => hab (faithful_on_cosets (0 : ZMod 5) a b h)⟩
  refine ⟨⟨fun h => (sq 0).2.2 (h _ _ (sq 0).1 (sq 0).2.1), fun G _ H hG hH => ?_,
    fun h => af.2.2 (h _ _ af.1 af.2.1), fun G _ H hG hH => ?_, fun G _ H hG hH => ?_⟩,
    fun G _ H => ⟨?_, ?_, ?_, ?_, ?_⟩, by decide, sq, af⟩
  · have hi : H.index = 4 := by
      have : Finite G := Nat.finite_of_card_ne_zero (by omega)
      exact index_of_card H hG hH (by norm_num) (by norm_num)
    have : H.FiniteIndex := ⟨by omega⟩
    refine twoAgree_of_not_fits H fun h => ?_
    rw [hG, hi] at h
    exact absurd h.2 (by decide)
  · have hi : H.index = 3 := by
      have : Finite G := Nat.finite_of_card_ne_zero (by omega)
      exact index_of_card H hG hH (by norm_num) (by norm_num)
    have : H.FiniteIndex := ⟨by omega⟩
    refine twoAgree_of_not_fits H fun h => ?_
    rw [hG, hi] at h
    exact absurd h.2 (by decide)
  · have : H.FiniteIndex := ⟨by omega⟩
    exact twoAgree_of_not_fits H fun h => not_finite_iff_infinite.2 hG h.1
  · exact fun h1 h2 => idx G H _ _ 4 h1 h2 (by norm_num) (by norm_num) (by norm_num)
  · exact fun h1 h2 => idx G H _ _ 4 h1 h2 (by norm_num) (by norm_num) (by norm_num)
  · exact fun h1 h2 => idx G H _ _ 5 h1 h2 (by norm_num) (by norm_num) (by norm_num)
  · exact fun h1 h2 => idx G H _ _ 3 h1 h2 (by norm_num) (by norm_num) (by norm_num)
  · intro h
    have : H.FiniteIndex := ⟨h⟩
    exact card_perm_cosets H

/-! ### Index three in an infinite group -/

/-- Drill `dev.grp.actions.n-factorial.small-index/index-three-not-normal`. Let `H` have index `3` in
an infinite group and not be normal, and let `N` be its core. Then `[G : N] = 6` (option 0), `N` is
infinite (so option 1 is never true), `[H : N] = 2` (option 2), and `G` has a normal subgroup of index
`2` (option 3). Moreover `G/N` is isomorphic to `S₃`, in which the even permutations have index `2`.
Such a pair `G`, `H` exists. -/
theorem index_three_not_normal :
    (∀ (G : Type*) [Group G] [Infinite G] (H : Subgroup G), H.index = 3 → ¬ H.Normal →
      (H.normalCore.index = 6 ∧ ¬ Finite H.normalCore ∧ H.normalCore.relIndex H = 2 ∧
        ∃ K : Subgroup G, K.Normal ∧ K.index = 2) ∧
      Nonempty (G ⧸ H.normalCore ≃* Equiv.Perm (Fin 3))) ∧
    (alternatingGroup (Fin 3)).index = 2 ∧
    (∃ (G : Type) (_ : Group G) (H : Subgroup G), Infinite G ∧ H.index = 3 ∧ ¬ H.Normal) := by
  have alt : (alternatingGroup (Fin 3)).index = 2 := alternatingGroup.index_eq_two
  refine ⟨?_, alt, ?_⟩
  · intro G _ _ H hi hn
    have : H.FiniteIndex := ⟨by omega⟩
    have d := relIndex_core_dvd H
    rw [hi] at d
    have two : H.normalCore.relIndex H = 2 :=
      (Nat.prime_two.eq_one_or_self_of_dvd _ d).resolve_left
        fun h => hn ((relIndex_core_eq_one H).1 h)
    have six : H.normalCore.index = 6 := by
      rw [← relIndex_mul_index H.normalCore_le, two, hi]
    let f := toPermHom G (G ⧸ H)
    have surj : Function.Surjective f := by
      rw [← MonoidHom.range_eq_top]
      apply Subgroup.eq_top_of_card_eq
      rw [← index_ker, ← H.normalCore_eq_ker, six, card_perm_cosets, hi]
      rfl
    have e0 : G ⧸ H ≃ Fin 3 := Finite.equivFinOfCardEq hi
    let e : G ⧸ H.normalCore ≃* Equiv.Perm (Fin 3) :=
      ((QuotientGroup.quotientMulEquivOfEq H.normalCore_eq_ker).trans
        (QuotientGroup.quotientKerEquivOfSurjective f surj)).trans e0.permCongrHom
    refine ⟨⟨six, ?_, two, ?_⟩, ⟨e⟩⟩
    · intro hf
      have h := H.normalCore.card_mul_index
      rw [six, Nat.card_eq_zero_of_infinite (α := G)] at h
      have := Nat.card_pos (α := H.normalCore)
      omega
    · let g : G →* Equiv.Perm (Fin 3) := e.toMonoidHom.comp (QuotientGroup.mk' H.normalCore)
      have hg : Function.Surjective g := e.surjective.comp (QuotientGroup.mk'_surjective _)
      refine ⟨(alternatingGroup (Fin 3)).comap g, inferInstance, ?_⟩
      rw [index_comap_of_surjective _ hg, alt]
  · refine ⟨Equiv.Perm (Fin 3) × Multiplicative ℤ, inferInstance,
      (stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)).prod ⊤, inferInstance, ?_, ?_⟩
    · rw [index_prod, index_top, index_stabilizer_of_transitive, Nat.card_fin]
    · intro h
      have := h.conj_mem (Equiv.swap 1 2, 1)
        ⟨by change Equiv.swap (1 : Fin 3) 2 0 = 0; decide, trivial⟩ (Equiv.swap 0 1, 1)
      have h2 : (Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ : Equiv.Perm (Fin 3)) 0 = 0 := this.1
      exact absurd h2 (by decide)

/-! ### A common divisor -/

/-- For a subgroup of a finite group, `[H : N]` divides the greatest common divisor of `(n - 1)!` and
`|H|`. -/
theorem relIndex_core_dvd_gcd {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    H.normalCore.relIndex H ∣ Nat.gcd (H.index - 1).factorial (Nat.card H) :=
  Nat.dvd_gcd (relIndex_core_dvd H) ⟨_, (mul_comm _ _).trans (card_core_mul H) |>.symm⟩

/-- Drill `dev.grp.actions.n-factorial.small-index/common-divisor`. In every group with the numbers of
a row, `n` is `3, 4, 5, 7`, the greatest common divisor of `(n - 1)!` and `|H|` is `1, 3, 8, 9`, and
`[H : N]` divides it. So in the first row `H` is normal, and in the second and third its core has at
least `3` and at least `2` elements. In both of these cases there is a group in which `H` is not
normal. In the last row the greatest common divisor is `|H|` itself. -/
theorem common_divisor :
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      (Nat.card G = 45 → Nat.card H = 15 → H.index = 3 ∧
        Nat.gcd (H.index - 1).factorial (Nat.card H) = 1 ∧ H.Normal) ∧
      (Nat.card G = 36 → Nat.card H = 9 → H.index = 4 ∧
        Nat.gcd (H.index - 1).factorial (Nat.card H) = 3 ∧ 3 ≤ Nat.card H.normalCore) ∧
      (Nat.card G = 80 → Nat.card H = 16 → H.index = 5 ∧
        Nat.gcd (H.index - 1).factorial (Nat.card H) = 8 ∧ 2 ≤ Nat.card H.normalCore) ∧
      (Nat.card G = 63 → Nat.card H = 9 → H.index = 7 ∧
        Nat.gcd (H.index - 1).factorial (Nat.card H) = 9)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
      H.normalCore.relIndex H ∣ (H.index - 1).factorial ∧
      H.normalCore.relIndex H ∣ Nat.card H ∧
      H.normalCore.relIndex H ∣ Nat.gcd (H.index - 1).factorial (Nat.card H)) ∧
    (Nat.factorial 2 = 2 ∧ Nat.factorial 3 = 6 ∧ Nat.factorial 4 = 24 ∧ Nat.factorial 6 = 720) ∧
    (∃ (G : Type) (_ : Group G) (H : Subgroup G),
      Nat.card G = 36 ∧ Nat.card H = 9 ∧ ¬ H.Normal) ∧
    (∃ (G : Type) (_ : Group G) (H : Subgroup G),
      Nat.card G = 80 ∧ Nat.card H = 16 ∧ ¬ H.Normal) := by
  refine ⟨fun G _ H => ⟨fun hG hH => ?_, fun hG hH => ?_, fun hG hH => ?_, fun hG hH => ?_⟩,
    fun G _ _ H => ⟨relIndex_core_dvd H, ⟨_, (mul_comm _ _).trans (card_core_mul H) |>.symm⟩,
      relIndex_core_dvd_gcd H⟩, by decide, ?_, ?_⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have hi : H.index = 3 := index_of_card H hG hH (by norm_num) (by norm_num)
    have g : Nat.gcd (H.index - 1).factorial (Nat.card H) = 1 := by rw [hi, hH]; decide
    refine ⟨hi, g, (relIndex_core_eq_one H).1 (Nat.dvd_one.1 ?_)⟩
    rw [← g]
    exact relIndex_core_dvd_gcd H
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have hi : H.index = 4 := index_of_card H hG hH (by norm_num) (by norm_num)
    have g : Nat.gcd (H.index - 1).factorial (Nat.card H) = 3 := by rw [hi, hH]; decide
    have le := Nat.le_of_dvd (by norm_num) (g ▸ relIndex_core_dvd_gcd H)
    have m := card_core_mul H
    rw [hH] at m
    exact ⟨hi, g, by nlinarith⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have hi : H.index = 5 := index_of_card H hG hH (by norm_num) (by norm_num)
    have g : Nat.gcd (H.index - 1).factorial (Nat.card H) = 8 := by rw [hi, hH]; decide
    have le := Nat.le_of_dvd (by norm_num) (g ▸ relIndex_core_dvd_gcd H)
    have m := card_core_mul H
    rw [hH] at m
    exact ⟨hi, g, by nlinarith⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have hi : H.index = 7 := index_of_card H hG hH (by norm_num) (by norm_num)
    exact ⟨hi, by rw [hi, hH]; decide⟩
  · let c : alternatingGroup (Fin 4) := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
      rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    let v : alternatingGroup (Fin 4) := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
      rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    have h3 : c ^ 3 = 1 := by decide
    have hc : Nat.card (zpowers c) = 3 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime h3 (by decide)
    refine ⟨alternatingGroup (Fin 4) × Multiplicative (ZMod 3), inferInstance,
      (zpowers c).prod ⊤, ?_, ?_, ?_⟩
    · rw [Nat.card_prod, nat_card_alternatingGroup, Nat.card_fin,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      decide
    · rw [Nat.card_congr ((zpowers c).prodEquiv ⊤).toEquiv, Nat.card_prod, hc, card_top,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    · intro h
      have m := (h.conj_mem (c, 1) ⟨mem_zpowers c, trivial⟩ (v, 1)).1
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 m
      have fix : ∀ k : ℤ, (c ^ k : alternatingGroup (Fin 4)) ∈
          (stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)).subgroupOf (alternatingGroup (Fin 4)) :=
        fun k => zpow_mem (by
          change (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3
          decide) k
      have bad := fix k
      rw [hk] at bad
      revert bad
      change ¬ ((v * c * v⁻¹ : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) 3 = 3
      decide
  · refine ⟨Aff5 × Multiplicative (ZMod 4), inferInstance, Lin5.prod ⊤, ?_, ?_, ?_⟩
    · rw [Nat.card_prod, card_aff5, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    · rw [Nat.card_congr (Lin5.prodEquiv ⊤).toEquiv, Nat.card_prod, card_lin5, card_top,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    · intro h
      let a : Aff5 := ⟨affine (-1, 0), _, rfl⟩
      let t : Aff5 := ⟨affine (1, 1), _, rfl⟩
      have m := (h.conj_mem (a, 1) ⟨(mem_lin5 _).2 rfl, trivial⟩ (t, 1)).1
      have m' : (affine (1, 1) * affine (-1, 0) * (affine (1, 1))⁻¹) 0 = 0 := m
      exact absurd m' (by decide)

/-! ### The least index in a simple group -/

/-- A simple group with a subgroup of finite index `n > 1` is finite, and its order divides `n!`. -/
theorem simple_fits {G : Type*} [Group G] [IsSimpleGroup G] (H : Subgroup G) [H.FiniteIndex]
    (h1 : 1 < H.index) : Finite G ∧ Nat.card G ∣ H.index.factorial := by
  have core : H.normalCore = ⊥ := by
    refine (H.normalCore_normal.eq_bot_or_eq_top).resolve_right fun h => h1.ne' ?_
    exact index_eq_one.2 (top_unique (h ▸ H.normalCore_le))
  have d := H.index_normalCore_dvd_factorial_index
  rw [core, index_bot] at d
  exact ⟨Nat.finite_of_card_ne_zero fun h =>
    (Nat.factorial_pos H.index).ne' (Nat.eq_zero_of_zero_dvd (h ▸ d)), d⟩

/-- If `m` does not divide `(k - 1)!`, it divides `n!` for no `n < k`. -/
theorem least {m k : ℕ} (hk : 1 < k) (yes : m ∣ k.factorial) (no : ¬ m ∣ (k - 1).factorial) :
    IsLeast {n : ℕ | 1 < n ∧ m ∣ n.factorial} k :=
  ⟨⟨hk, yes⟩, fun n hn => by
    by_contra h
    exact no (hn.2.trans (Nat.factorial_dvd_factorial (by omega)))⟩

/-- Drill `dev.grp.actions.n-factorial.small-index/least-index`. The least `n > 1` for which `360`, `168`,
`660` divides `n!` is `6`, `7`, `11`. In every simple group the order divides `n!` if there is a subgroup
of index `n > 1`, so in a simple group of one of these orders every such index is at least `6`, `7`,
`11`. The factorisations and quotients of the explanation are checked too. -/
theorem least_index :
    (IsLeast {n : ℕ | 1 < n ∧ 360 ∣ n.factorial} 6 ∧
      IsLeast {n : ℕ | 1 < n ∧ 168 ∣ n.factorial} 7 ∧
      IsLeast {n : ℕ | 1 < n ∧ 660 ∣ n.factorial} 11) ∧
    (∀ (G : Type*) [Group G] [IsSimpleGroup G] [Finite G] (H : Subgroup G), 1 < H.index →
      Nat.card G ∣ H.index.factorial ∧ (Nat.card G = 360 → 6 ≤ H.index) ∧
      (Nat.card G = 168 → 7 ≤ H.index) ∧ (Nat.card G = 660 → 11 ≤ H.index)) ∧
    (360 = 2 ^ 3 * 3 ^ 2 * 5 ∧ 168 = 2 ^ 3 * 3 * 7 ∧ 660 = 2 ^ 2 * 3 * 5 * 11) ∧
    (Nat.factorial 6 = 720 ∧ Nat.factorial 5 = 120 ∧ Nat.factorial 7 = 5040 ∧
      5040 = 30 * 168) ∧
    ((∀ n, 168 ∣ Nat.factorial n → 7 ≤ n) ∧ ∀ n, 660 ∣ Nat.factorial n → 11 ≤ n) := by
  have a := least (m := 360) (k := 6) (by norm_num) (by decide) (by decide)
  have b := least (m := 168) (k := 7) (by norm_num) (by decide) (by decide)
  have c := least (m := 660) (k := 11) (by norm_num) (by decide) (by decide)
  refine ⟨⟨a, b, c⟩, fun G _ _ _ H h1 => ?_, by norm_num, by decide, fun n h => ?_, fun n h => ?_⟩
  · have d := (simple_fits H h1).2
    exact ⟨d, fun h => a.2 ⟨h1, h ▸ d⟩, fun h => b.2 ⟨h1, h ▸ d⟩, fun h => c.2 ⟨h1, h ▸ d⟩⟩
  · exact (Nat.Prime.dvd_factorial (by norm_num)).1 (dvd_trans (by norm_num) h)
  · exact (Nat.Prime.dvd_factorial (by norm_num)).1 (dvd_trans (by norm_num) h)

/-! ### All permutations, or fewer -/

/-- Drill `dev.grp.actions.n-factorial.small-index/all-or-less`. A group with a subgroup of index `5` that
is not normal need not have `120` elements (a finite group is asked for, so that `Nat.card` is the
number of elements). In the group of the ten symmetries of a regular pentagon a reflection and the
identity form such a subgroup. The five cosets have `120` permutations, and ten of them occur. -/
theorem all_or_less :
    (¬ ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), H.index = 5 → ¬ H.Normal →
      120 ≤ Nat.card G) ∧
    (∀ i : ZMod 5, Nat.card (DihedralGroup 5) = 10 ∧
      (reflection 5 i : Set (DihedralGroup 5)) = {1, DihedralGroup.sr i} ∧
      (reflection 5 i).index = 5 ∧ ¬ (reflection 5 i).Normal ∧
      Nat.card (Equiv.Perm (DihedralGroup 5 ⧸ reflection 5 i)) = 120 ∧
      Nat.card (toPermHom (DihedralGroup 5) (DihedralGroup 5 ⧸ reflection 5 i)).range = 10) := by
  have h10 : Nat.card (DihedralGroup 5) = 10 := by rw [DihedralGroup.nat_card]
  have key : ∀ i : ZMod 5, Nat.card (DihedralGroup 5) = 10 ∧
      (reflection 5 i : Set (DihedralGroup 5)) = {1, DihedralGroup.sr i} ∧
      (reflection 5 i).index = 5 ∧ ¬ (reflection 5 i).Normal ∧
      Nat.card (Equiv.Perm (DihedralGroup 5 ⧸ reflection 5 i)) = 120 ∧
      Nat.card (toPermHom (DihedralGroup 5) (DihedralGroup 5 ⧸ reflection 5 i)).range = 10 := by
    intro i
    have hi : (reflection 5 i).index = 5 :=
      index_of_card _ h10 (card_reflection 5 i) (by norm_num) (by norm_num)
    refine ⟨h10, rfl, hi, fun h => ?_, by rw [card_perm_cosets, hi]; rfl, ?_⟩
    · exact (by decide : ∀ i : ZMod 5,
        ¬ (DihedralGroup.r 1 * DihedralGroup.sr i * (DihedralGroup.r 1 : DihedralGroup 5)⁻¹ = 1 ∨
          DihedralGroup.r 1 * DihedralGroup.sr i * (DihedralGroup.r 1 : DihedralGroup 5)⁻¹ =
            DihedralGroup.sr i)) i (h.conj_mem _ (Or.inr rfl) (DihedralGroup.r 1))
    · have inj : Function.Injective
          (toPermHom (DihedralGroup 5) (DihedralGroup 5 ⧸ reflection 5 i)) := by
        intro a b hab
        refine (by decide : ∀ (i : ZMod 5) (a b : DihedralGroup 5),
          (∀ g : DihedralGroup 5, (b * g)⁻¹ * (a * g) = 1 ∨
            (b * g)⁻¹ * (a * g) = DihedralGroup.sr i) → a = b) i a b fun g => ?_
        exact QuotientGroup.eq.1 (congrArg (fun σ : Equiv.Perm _ =>
          σ (g : DihedralGroup 5 ⧸ reflection 5 i)) hab).symm
      rw [← h10]
      exact (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).symm
  refine ⟨fun h => ?_, key⟩
  have := h (DihedralGroup 5) (reflection 5 0) (key 0).2.2.1 (key 0).2.2.2.1
  omega

end Arche.Drills.Items.SmallIndex
