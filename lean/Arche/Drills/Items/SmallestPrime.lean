import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificates for the drills of
`library/drills/dev.grp.actions.smallest-prime-index.image-or-orbits.yaml`.

`G ⧸ H` is the set of left cosets of `H`, and `(a : G ⧸ H)` is the coset `aH`. The subgroup `H` acts on
it by `h • aH = haH`, and `orbit H (a : G ⧸ H)` is the orbit of `aH` under `H`. `H.index` is `[G : H]`,
`H.normalCore` is the core of `H`, and `N.relIndex H` is `[H : N]` for `N ≤ H`. For an infinite group
`Nat.card G = 0`, so a statement about `Nat.card G = 21` is about finite groups.
-/

namespace Arche.Drills.Items.SmallestPrime

open MulAction Subgroup

/-! ### General facts -/

section General

variable {G : Type*} [Group G]

/-- `h` leaves `aH` in its place exactly when `a⁻¹ha` lies in `H`. -/
theorem smul_coset_eq (H : Subgroup G) (h : H) (a : G) :
    h • (a : G ⧸ H) = a ↔ a⁻¹ * h * a ∈ H := by
  rw [eq_comm]
  change ((a : G ⧸ H) = ((h * a : G) : G ⧸ H)) ↔ _
  rw [QuotientGroup.eq, mul_assoc]

/-- The elements of `H` leave the coset `H` in its place. -/
theorem smul_coset_one (H : Subgroup G) (h : H) : h • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
  rw [smul_coset_eq]
  simp

/-- An orbit of a finite subgroup `H` on its left cosets has a size that divides `|H|`. -/
theorem card_orbit_dvd (H : Subgroup G) (c : G ⧸ H) : Nat.card (orbit H c) ∣ Nat.card H := by
  rw [Nat.card_congr (orbitEquivQuotientStabilizer H c)]
  exact (stabilizer H c).index_dvd_card

/-- The orbit of `aH` is a single coset exactly when all of `H` leaves `aH` in its place. -/
theorem card_orbit_eq_one (H : Subgroup G) (c : G ⧸ H) :
    Nat.card (orbit H c) = 1 ↔ ∀ h : H, h • c = c := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hs, -⟩ h
    exact congrArg Subtype.val (Subsingleton.elim (⟨h • c, h, rfl⟩ : orbit H c) ⟨c, 1, one_smul H c⟩)
  · intro hc
    refine ⟨⟨?_⟩, ⟨⟨c, 1, one_smul H c⟩⟩⟩
    rintro ⟨_, h, rfl⟩ ⟨_, k, rfl⟩
    exact Subtype.ext ((hc h).trans (hc k).symm)

/-- An orbit of `H` other than that of the coset `H` lies among the other `n - 1` cosets. -/
theorem card_orbit_le (H : Subgroup G) [H.FiniteIndex] (c : G ⧸ H) (hc : c ≠ ((1 : G) : G ⧸ H)) :
    Nat.card (orbit H c) ≤ H.index - 1 := by
  have sub : orbit H c ⊆ {((1 : G) : G ⧸ H)}ᶜ := by
    rintro _ ⟨h, rfl⟩ e
    apply hc
    have e' : h • c = ((1 : G) : G ⧸ H) := e
    rw [← inv_smul_eq_iff.2 e'.symm, smul_coset_one]
  have := Set.ncard_le_ncard sub (Set.toFinite _)
  rwa [Set.ncard_compl, Set.ncard_singleton] at this

/-- A subgroup is normal exactly when each of its orbits on its left cosets is a single coset. -/
theorem normal_iff_orbits (H : Subgroup G) :
    H.Normal ↔ ∀ c : G ⧸ H, Nat.card (orbit H c) = 1 := by
  constructor
  · intro hn c
    induction c using QuotientGroup.induction_on with
    | H a =>
      rw [card_orbit_eq_one]
      intro h
      rw [smul_coset_eq]
      simpa using hn.conj_mem h h.2 a⁻¹
  · intro h
    refine ⟨fun x hx g => ?_⟩
    have := (smul_coset_eq H ⟨x, hx⟩ g⁻¹).1
      ((card_orbit_eq_one H _).1 (h ((g⁻¹ : G) : G ⧸ H)) ⟨x, hx⟩)
    simpa using this

/-- If no number `d` with `1 < d < n` that divides `|H|` exists, then `H` is normal. -/
theorem normal_of_no_divisor (H : Subgroup G) [H.FiniteIndex]
    (h : ∀ d, d ∣ Nat.card H → d ≤ H.index - 1 → d = 1) : H.Normal := by
  rw [normal_iff_orbits]
  intro c
  by_cases hc : c = ((1 : G) : G ⧸ H)
  · rw [hc, card_orbit_eq_one]
    exact smul_coset_one H
  · exact h _ (card_orbit_dvd H c) (card_orbit_le H c hc)

/-- If no prime smaller than `n` divides `|H|`, for a subgroup `H` of index `n` in a finite group,
then every orbit of `H` on its left cosets is a single coset and `H` is normal. -/
theorem small_primes [Finite G] (H : Subgroup G)
    (h : ∀ q, q.Prime → q < H.index → ¬ q ∣ Nat.card H) :
    H.Normal ∧ ∀ c : G ⧸ H, Nat.card (orbit H c) = 1 := by
  have hn : H.Normal := by
    refine normal_of_no_divisor H fun d hd hle => by_contra fun h1 => ?_
    have pos := H.index_pos
    have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd Nat.card_pos
    refine h d.minFac (Nat.minFac_prime h1) ?_ ((Nat.minFac_dvd d).trans hd)
    have := Nat.minFac_le hdp
    omega
  exact ⟨hn, (normal_iff_orbits H).1 hn⟩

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

theorem index_of_card (H : Subgroup G) {g h n : ℕ} (hG : Nat.card G = g)
    (hH : Nat.card H = h) (hn : g = n * h) (h0 : 0 < h) : H.index = n := by
  have := H.card_mul_index
  rw [hG, hH, hn, mul_comm n] at this
  exact Nat.eq_of_mul_eq_mul_left h0 this

theorem card_of_index (H : Subgroup G) {g h n : ℕ} (hG : Nat.card G = g)
    (hi : H.index = n) (hn : g = h * n) (h0 : 0 < n) : Nat.card H = h := by
  have := H.card_mul_index
  rw [hG, hi, hn] at this
  exact Nat.eq_of_mul_eq_mul_right h0 this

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

theorem card_pair {s : G} (hs : s * s = 1) (h : s ≠ 1) : Nat.card (pair s hs) = 2 :=
  Set.ncard_pair h.symm

/-- The pairs `(x, y)` with `x` in `K` and any residue `y` modulo `m`: a subgroup of the group of all
pairs, in which one multiplies the first entries and adds the second. -/
def withResidue (K : Subgroup G) (m : ℕ) : Subgroup (G × Multiplicative (ZMod m)) := K.prod ⊤

theorem card_withResidue (K : Subgroup G) (m : ℕ) :
    Nat.card (withResidue K m) = Nat.card K * m := by
  rw [withResidue, Nat.card_congr (K.prodEquiv ⊤).toEquiv, Nat.card_prod, card_top,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem index_withResidue (K : Subgroup G) (m : ℕ) : (withResidue K m).index = K.index := by
  rw [withResidue, index_prod, index_top, mul_one]

theorem not_normal_withResidue (K : Subgroup G) (m : ℕ) (hK : ¬ K.Normal) :
    ¬ (withResidue K m).Normal := fun h =>
  hK ⟨fun x hx g => (h.conj_mem (x, 1) ⟨hx, trivial⟩ (g, 1)).1⟩

end General

/-! ### The examples -/

/-- `{e, (1 2)}` in the group of permutations of three things (`1, 2, 3` are `0, 1, 2` here). -/
def S3pair : Subgroup (Equiv.Perm (Fin 3)) := pair (Equiv.swap 0 1) (by decide)

theorem card_S3pair : Nat.card S3pair = 2 := card_pair _ (by decide)

theorem index_S3pair : S3pair.index = 3 :=
  index_of_card _ (by rw [Nat.card_perm, Nat.card_fin]) card_S3pair (by decide) (by norm_num)

theorem not_normal_S3pair : ¬ S3pair.Normal := fun h =>
  (by decide : ¬ (Equiv.swap 1 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ = (1 : Equiv.Perm (Fin 3)) ∨
    Equiv.swap 1 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ = (Equiv.swap 0 1 : Equiv.Perm (Fin 3))))
    (h.conj_mem _ (Or.inr rfl) (Equiv.swap 1 2))

/-- The even permutation `(1 2 3)` of four things (which are `0, 1, 2, 3` here). -/
def cyc : alternatingGroup (Fin 4) := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
  rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

/-- The powers of `(1 2 3)` in the group of even permutations of `1, 2, 3, 4`. -/
def A4cyc : Subgroup (alternatingGroup (Fin 4)) := zpowers cyc

theorem card_A4cyc : Nat.card A4cyc = 3 := by
  rw [A4cyc, Nat.card_zpowers]
  exact orderOf_eq_prime (by decide) (by decide)

theorem index_A4cyc : A4cyc.index = 4 :=
  index_of_card (g := 12) _ (by rw [nat_card_alternatingGroup, Nat.card_fin]; decide) card_A4cyc
    (by norm_num) (by norm_num)

theorem not_normal_A4cyc : ¬ A4cyc.Normal := by
  intro h
  let v : alternatingGroup (Fin 4) := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
    rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (h.conj_mem cyc (mem_zpowers cyc) v)
  have bad : (cyc ^ k : alternatingGroup (Fin 4)) ∈
      (stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)).subgroupOf (alternatingGroup (Fin 4)) :=
    zpow_mem (by
      change (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3
      decide) k
  rw [hk] at bad
  revert bad
  change ¬ ((v * cyc * v⁻¹ : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) 3 = 3
  decide

/-- A reflection of a regular pentagon and the identity. -/
def reflection (i : ZMod 5) : Subgroup (DihedralGroup 5) :=
  pair (DihedralGroup.sr i) (DihedralGroup.sr_mul_self i)

theorem card_reflection (i : ZMod 5) : Nat.card (reflection i) = 2 :=
  card_pair _ (by rw [DihedralGroup.one_def]; exact fun h => nomatch h)

theorem index_reflection (i : ZMod 5) : (reflection i).index = 5 :=
  index_of_card _ (by rw [DihedralGroup.nat_card]) (card_reflection i) (by norm_num) (by norm_num)

theorem not_normal_reflection (i : ZMod 5) : ¬ (reflection i).Normal := fun h =>
  (by decide : ∀ i : ZMod 5,
    ¬ (DihedralGroup.r 1 * DihedralGroup.sr i * (DihedralGroup.r 1 : DihedralGroup 5)⁻¹ = 1 ∨
      DihedralGroup.r 1 * DihedralGroup.sr i * (DihedralGroup.r 1 : DihedralGroup 5)⁻¹ =
        DihedralGroup.sr i)) i (h.conj_mem _ (Or.inr rfl) (DihedralGroup.r 1))

/-- The permutations `x ↦ ax + b` of the residues modulo `5` with `a ≠ 0`: a group with `20`
elements. -/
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

/-- A group of order `20` with a subgroup of index `5` that is not normal. -/
theorem example_twenty : ∃ (G : Type) (_ : Group G) (H : Subgroup G),
    Nat.card G = 20 ∧ H.index = 5 ∧ ¬ H.Normal := by
  refine ⟨Aff5, inferInstance, stabilizer Aff5 (0 : ZMod 5), card_aff5, ?_, fun h => ?_⟩
  · rw [index_stabilizer_of_transitive, Nat.card_zmod]
  · let a : Aff5 := ⟨affine (-1, 0), _, rfl⟩
    let t : Aff5 := ⟨affine (1, 1), _, rfl⟩
    have ha : a ∈ stabilizer Aff5 (0 : ZMod 5) := by
      change (affine (-1, 0)) 0 = 0
      decide
    have m : (affine (1, 1) * affine (-1, 0) * (affine (1, 1))⁻¹) 0 = 0 := h.conj_mem a ha t
    exact absurd m (by decide)

/-- In a cyclic, so abelian, group with `n · k` elements there is a normal subgroup of index `n`. -/
theorem example_abelian (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    ∃ (G : Type) (_ : CommGroup G) (H : Subgroup G),
      Nat.card G = n * k ∧ H.index = n ∧ Nat.card H = k ∧ H.Normal := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero k := ⟨hk.ne'⟩
  have c : Nat.card (withResidue (⊥ : Subgroup (Multiplicative (ZMod n))) k) = k := by
    rw [card_withResidue, card_bot, one_mul]
  have g : Nat.card (Multiplicative (ZMod n) × Multiplicative (ZMod k)) = n * k := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod]
  exact ⟨_, inferInstance, withResidue (⊥ : Subgroup (Multiplicative (ZMod n))) k, g,
    index_of_card _ g c rfl hk, c, inferInstance⟩

/-! ### What `H` does with its own cosets -/

/-- In an abelian group a subgroup leaves each of its cosets in its place. -/
theorem abelian_fixes {G : Type*} [CommGroup G] (H : Subgroup G) (h : H) (c : G ⧸ H) :
    h • c = c := by
  induction c using QuotientGroup.induction_on with
  | H a =>
    rw [smul_coset_eq, mul_comm, mul_inv_cancel_left]
    exact h.2

/-- Drill `dev.grp.actions.smallest-prime-index.image-or-orbits/what-h-does`. For every finite subgroup
`H` of any group, `H` leaves the coset `H` in its place (option 0), the size of each orbit divides `|H|`
(option 1), and if `|H| = 2`, then each orbit has one or two cosets (option 3). Option 2 fails: in an
abelian group `H` leaves every coset in its place, and there `H` need not be the whole group. Option 4
fails: `{e, (1 2)}` in the group of permutations of `1, 2, 3` has two orbits on its three left cosets,
one of one coset and one of two. -/
theorem what_h_does :
    ((∀ (G : Type*) [Group G] (H : Subgroup G), Finite H →
        ∀ h : H, h • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)) ∧
      (∀ (G : Type*) [Group G] (H : Subgroup G), Finite H →
        ∀ c : G ⧸ H, Finite (orbit H c) ∧ Nat.card (orbit H c) ∣ Nat.card H) ∧
      (¬ ∀ (G : Type) [Group G] (H : Subgroup G), Finite H →
        ∀ a : G, (∀ h : H, h • (a : G ⧸ H) = a) → a ∈ H) ∧
      (∀ (G : Type*) [Group G] (H : Subgroup G), Nat.card H = 2 →
        ∀ c : G ⧸ H, Nat.card (orbit H c) = 1 ∨ Nat.card (orbit H c) = 2) ∧
      (¬ ∀ (G : Type) [Group G] (H : Subgroup G), Finite H →
        ∀ c d : G ⧸ H, Nat.card (orbit H c) = Nat.card (orbit H d))) ∧
    (∀ (G : Type*) [CommGroup G] (H : Subgroup G) (h : H) (c : G ⧸ H), h • c = c) ∧
    ((S3pair : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1} ∧ S3pair.index = 3 ∧
      (∀ a ∈ S3pair, Nat.card (orbit S3pair (a : Equiv.Perm (Fin 3) ⧸ S3pair)) = 1) ∧
      (∀ a ∉ S3pair, Nat.card (orbit S3pair (a : Equiv.Perm (Fin 3) ⧸ S3pair)) = 2)) := by
  have s1 : ∀ a ∈ S3pair, Nat.card (orbit S3pair (a : Equiv.Perm (Fin 3) ⧸ S3pair)) = 1 := by
    intro a ha
    have e : (a : Equiv.Perm (Fin 3) ⧸ S3pair) = ((1 : Equiv.Perm (Fin 3)) : _ ⧸ S3pair) :=
      QuotientGroup.eq.2 (by simpa using ha)
    rw [e, card_orbit_eq_one]
    exact smul_coset_one _
  have s2 : ∀ a ∉ S3pair, Nat.card (orbit S3pair (a : Equiv.Perm (Fin 3) ⧸ S3pair)) = 2 := by
    intro a ha
    refine (Nat.prime_two.eq_one_or_self_of_dvd _
      (card_S3pair ▸ card_orbit_dvd S3pair (a : Equiv.Perm (Fin 3) ⧸ S3pair))).resolve_left ?_
    rw [card_orbit_eq_one]
    intro h
    have m := (smul_coset_eq S3pair ⟨Equiv.swap 0 1, Or.inr rfl⟩ a).1 (h _)
    exact ha ((by decide : ∀ a : Equiv.Perm (Fin 3),
      (a⁻¹ * Equiv.swap 0 1 * a = 1 ∨ a⁻¹ * Equiv.swap 0 1 * a = Equiv.swap 0 1) →
        a = 1 ∨ a = Equiv.swap 0 1) a m)
  refine ⟨⟨fun G _ H _ h => smul_coset_one H h, fun G _ H _ c => ⟨?_, card_orbit_dvd H c⟩, ?_,
    fun G _ H h2 c => ?_, ?_⟩, fun G _ H => abelian_fixes H, rfl, index_S3pair, s1, s2⟩
  · exact Set.finite_range _
  · intro h
    have := h (Multiplicative (ZMod 2)) ⊥ inferInstance (Multiplicative.ofAdd 1)
      fun k => abelian_fixes _ k _
    exact absurd (mem_bot.1 this) (by decide)
  · exact Nat.prime_two.eq_one_or_self_of_dvd _ (h2 ▸ card_orbit_dvd H c)
  · intro h
    have e := h _ S3pair inferInstance ((1 : Equiv.Perm (Fin 3)) : _ ⧸ S3pair)
      ((Equiv.swap 1 2 : Equiv.Perm (Fin 3)) : _ ⧸ S3pair)
    rw [s1 1 S3pair.one_mem, s2 (Equiv.swap 1 2)
      (show ¬ (Equiv.swap 1 2 = (1 : Equiv.Perm (Fin 3)) ∨ Equiv.swap 1 2 = Equiv.swap 0 1) by
        decide)] at e
    omega

/-! ### Two limits for an orbit -/

/-- In a group with `45` elements every subgroup of index `5` is normal. The two limits for an orbit do
not show this (they allow `3`), but the number of Sylow subgroups for the prime `3` does. -/
theorem order_45_index_5 {G : Type*} [Group G] (H : Subgroup G) (hG : Nat.card G = 45)
    (hi : H.index = 5) : H.Normal := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hH : Nat.card H = 9 := card_of_index H hG hi (by norm_num) (by norm_num)
  let P : Sylow 3 G := Sylow.ofCard H (by
    rw [hH, hG, show 45 = 3 ^ 2 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow (by norm_num), Nat.Prime.factorization (by norm_num)]
    simp)
  have d : Nat.card (Sylow 3 G) ∣ 5 := by
    have := P.card_dvd_index
    rwa [show P.index = 5 from hi] at this
  have m := card_sylow_modEq_one 3 G
  have one : Nat.card (Sylow 3 G) = 1 := by
    rcases (Nat.dvd_prime (by norm_num)).1 d with h | h
    · exact h
    · rw [h] at m
      exact absurd m (by decide)
  have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.1 one).1
  exact P.normal_of_subsingleton

/-- Drill `dev.grp.actions.smallest-prime-index.image-or-orbits/largest-possible-orbit`. In every group
with the numbers of a row, `|H|` is `7, 4, 9, 11`, and the largest number that is at most `n - 1` and
divides `|H|` is `1, 4, 3, 1`. Every orbit among the other `n - 1` cosets has these two properties. In
the first and last row `H` is normal. For `|G| = 20` and `n = 5` there is a group in which `H` is normal
and one in which it is not. For `|G| = 45` and `n = 5` the subgroup is always normal, for another
reason. -/
theorem largest_possible_orbit :
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      (Nat.card G = 21 → H.index = 3 → Nat.card H = 7 ∧
        IsGreatest {d | d ≤ H.index - 1 ∧ d ∣ Nat.card H} 1 ∧ H.Normal) ∧
      (Nat.card G = 20 → H.index = 5 → Nat.card H = 4 ∧
        IsGreatest {d | d ≤ H.index - 1 ∧ d ∣ Nat.card H} 4) ∧
      (Nat.card G = 45 → H.index = 5 → Nat.card H = 9 ∧
        IsGreatest {d | d ≤ H.index - 1 ∧ d ∣ Nat.card H} 3) ∧
      (Nat.card G = 77 → H.index = 7 → Nat.card H = 11 ∧
        IsGreatest {d | d ≤ H.index - 1 ∧ d ∣ Nat.card H} 1 ∧ H.Normal)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G) (c : G ⧸ H), c ≠ ((1 : G) : G ⧸ H) →
      Nat.card (orbit H c) ≤ H.index - 1 ∧ Nat.card (orbit H c) ∣ Nat.card H) ∧
    Nat.divisors 9 = {1, 3, 9} ∧
    ((∃ (G : Type) (_ : Group G) (H : Subgroup G),
        Nat.card G = 20 ∧ H.index = 5 ∧ H.Normal) ∧
      ∃ (G : Type) (_ : Group G) (H : Subgroup G),
        Nat.card G = 20 ∧ H.index = 5 ∧ ¬ H.Normal) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G), Nat.card G = 45 → H.index = 5 → H.Normal) := by
  have great : ∀ n k m : ℕ, m ≤ n - 1 → m ∣ k → (∀ d < n, d ∣ k → d ≤ m) → 0 < n →
      IsGreatest {d | d ≤ n - 1 ∧ d ∣ k} m := fun n k m h1 h2 h3 h0 =>
    ⟨⟨h1, h2⟩, fun d hd => h3 d (by have := hd.1; omega) hd.2⟩
  have one : ∀ (G : Type _) [Group G] (H : Subgroup G), H.index ≠ 0 → Nat.card H ≠ 0 →
      IsGreatest {d | d ≤ H.index - 1 ∧ d ∣ Nat.card H} 1 → H.Normal := by
    intro G _ H h0 hc h
    have : H.FiniteIndex := ⟨h0⟩
    refine normal_of_no_divisor H fun d hd hle => ?_
    have := h.2 ⟨hle, hd⟩
    have := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hc)
    omega
  refine ⟨fun G _ H => ⟨fun hG hi => ?_, fun hG hi => ?_, fun hG hi => ?_, fun hG hi => ?_⟩,
    fun G _ _ H c hc => ⟨card_orbit_le H c hc, card_orbit_dvd H c⟩, by decide,
    ⟨?_, example_twenty⟩, fun G _ H => order_45_index_5 H⟩
  · have hH : Nat.card H = 7 := card_of_index H hG hi (by norm_num) (by norm_num)
    have g : IsGreatest {d | d ≤ H.index - 1 ∧ d ∣ Nat.card H} 1 := by
      rw [hi, hH]; exact great _ _ _ (by norm_num) (by norm_num) (by decide) (by norm_num)
    exact ⟨hH, g, one G H (by omega) (by omega) g⟩
  · have hH : Nat.card H = 4 := card_of_index H hG hi (by norm_num) (by norm_num)
    refine ⟨hH, ?_⟩
    rw [hi, hH]; exact great _ _ _ (by norm_num) (by norm_num) (by decide) (by norm_num)
  · have hH : Nat.card H = 9 := card_of_index H hG hi (by norm_num) (by norm_num)
    refine ⟨hH, ?_⟩
    rw [hi, hH]; exact great _ _ _ (by norm_num) (by norm_num) (by decide) (by norm_num)
  · have hH : Nat.card H = 11 := card_of_index H hG hi (by norm_num) (by norm_num)
    have g : IsGreatest {d | d ≤ H.index - 1 ∧ d ∣ Nat.card H} 1 := by
      rw [hi, hH]; exact great _ _ _ (by norm_num) (by norm_num) (by decide) (by norm_num)
    exact ⟨hH, g, one G H (by omega) (by omega) g⟩
  · obtain ⟨G, _, H, h1, h2, -, h4⟩ := example_abelian 5 4 (by norm_num) (by norm_num)
    exact ⟨G, inferInstance, H, h1, h2, h4⟩

/-! ### The order of the core -/

/-- The core of a subgroup with `14` elements and index `5` has `14` or `7` elements. -/
theorem core_14_5 {G : Type*} [Group G] (H : Subgroup G) (hH : Nat.card H = 14)
    (hi : H.index = 5) : H.normalCore.relIndex H ∣ 24 ∧ H.normalCore.relIndex H ∣ 14 ∧
      ((H.normalCore.relIndex H = 1 ∧ Nat.card H.normalCore = 14) ∨
        (H.normalCore.relIndex H = 2 ∧ Nat.card H.normalCore = 7)) := by
  have : H.FiniteIndex := ⟨by omega⟩
  have d := relIndex_core_dvd H
  rw [hi] at d
  have m := card_core_mul H
  rw [hH] at m
  have d2 : H.normalCore.relIndex H ∣ 14 := Dvd.intro_left _ m
  refine ⟨d, d2, ?_⟩
  rcases (Nat.dvd_prime Nat.prime_two).1 (show _ ∣ 2 from Nat.dvd_gcd d d2) with h | h <;>
    rw [h] at m
  · exact Or.inl ⟨h, by omega⟩
  · exact Or.inr ⟨h, by omega⟩

/-- Drill `dev.grp.actions.smallest-prime-index.image-or-orbits/order-of-the-core`. For a subgroup with
`14` elements and index `5`, `[H : N]` divides `24` and `14`, so it is `1` or `2`, and the core `N` has `14`
or `7` elements: the orders `1` and `2` (options 0 and 1) occur in no group. The orders `7` and `14`
(options 2 and 3) both occur: `7` for the pairs of a symmetry of a regular pentagon and a residue
modulo `7`, with `H` the pairs in which the symmetry is `e` or a given reflection, and `14` in every
abelian group, for there `N = H`. The notes: `14` and `7` do not divide `24`. -/
theorem order_of_the_core :
    (∀ (G : Type*) [Group G] (H : Subgroup G), Nat.card H = 14 → H.index = 5 →
      Nat.card H.normalCore ≠ 1 ∧ Nat.card H.normalCore ≠ 2 ∧
      H.normalCore.relIndex H ∣ 24 ∧ H.normalCore.relIndex H ∣ 14 ∧
      ((H.normalCore.relIndex H = 1 ∧ Nat.card H.normalCore = 14) ∨
        (H.normalCore.relIndex H = 2 ∧ Nat.card H.normalCore = 7))) ∧
    (∀ i : ZMod 5, Nat.card (withResidue (reflection i) 7) = 14 ∧
      (withResidue (reflection i) 7).index = 5 ∧
      Nat.card (withResidue (reflection i) 7).normalCore = 7) ∧
    ((∃ (G : Type) (_ : CommGroup G) (H : Subgroup G), Nat.card H = 14 ∧ H.index = 5 ∧
        Nat.card H.normalCore = 14) ∧
      ∀ (G : Type*) [CommGroup G] (H : Subgroup G), H.normalCore = H) ∧
    (¬ 14 ∣ 24 ∧ ¬ 7 ∣ 24 ∧ Nat.factorial 4 = 24) := by
  refine ⟨fun G _ H hH hi => ?_, fun i => ?_, ⟨?_, fun G _ H => H.normalCore_eq_self⟩, by decide⟩
  · obtain ⟨d, d2, o⟩ := core_14_5 H hH hi
    exact ⟨by omega, by omega, d, d2, o⟩
  · have hH : Nat.card (withResidue (reflection i) 7) = 14 := by
      rw [card_withResidue, card_reflection]
    have hi : (withResidue (reflection i) 7).index = 5 := by
      rw [index_withResidue, index_reflection]
    refine ⟨hH, hi, ?_⟩
    rcases (core_14_5 _ hH hi).2.2 with h | h
    · exact absurd ((relIndex_core_eq_one _).1 h.1)
        (not_normal_withResidue _ _ (not_normal_reflection i))
    · exact h.2
  · obtain ⟨G, _, H, -, h2, h3, -⟩ := example_abelian 5 14 (by norm_num) (by norm_num)
    exact ⟨G, inferInstance, H, h3, h2, by rw [H.normalCore_eq_self, h3]⟩

/-! ### When the index is not a prime -/

/-- In every finite group every subgroup with `h` elements and index `n` is normal. -/
def Forced (h n : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), Nat.card H = h → H.index = n → H.Normal

/-- Drill `dev.grp.actions.smallest-prime-index.image-or-orbits/primes-below-the-index`. In options 0, 2
and 4 every such subgroup of every finite group is normal, since no prime smaller than `n` divides
`|H|`; then every orbit of `H` on its left cosets is a single coset. Options 1 and 3 fail: the pairs of
a power of `(1 2 3)` and a residue modulo `5` have `15` elements and index `4` among the pairs of an even
permutation of `1, 2, 3, 4` and a residue, and the pairs of `e` or `(1 2)` and a residue modulo `5` have
`10` elements and index `3` among the pairs of a permutation of `1, 2, 3` and a residue. Neither is
normal. -/
theorem primes_below_the_index :
    ((∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
        Nat.card H = 25 → H.index = 4 → H.Normal) ∧
      ¬ Forced 15 4 ∧
      (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
        Nat.card H = 77 → H.index = 6 → H.Normal) ∧
      ¬ Forced 10 3 ∧
      (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
        Nat.card H = 49 → H.index = 7 → H.Normal)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
      (∀ q, q.Prime → q < H.index → ¬ q ∣ Nat.card H) →
        H.Normal ∧ ∀ c : G ⧸ H, Nat.card (orbit H c) = 1) ∧
    (Nat.card (withResidue A4cyc 5) = 15 ∧ (withResidue A4cyc 5).index = 4 ∧
      ¬ (withResidue A4cyc 5).Normal) ∧
    (Nat.card (withResidue S3pair 5) = 10 ∧ (withResidue S3pair 5).index = 3 ∧
      ¬ (withResidue S3pair 5).Normal) := by
  have a : Nat.card (withResidue A4cyc 5) = 15 ∧ (withResidue A4cyc 5).index = 4 ∧
      ¬ (withResidue A4cyc 5).Normal :=
    ⟨by rw [card_withResidue, card_A4cyc], by rw [index_withResidue, index_A4cyc],
      not_normal_withResidue _ _ not_normal_A4cyc⟩
  have b : Nat.card (withResidue S3pair 5) = 10 ∧ (withResidue S3pair 5).index = 3 ∧
      ¬ (withResidue S3pair 5).Normal :=
    ⟨by rw [card_withResidue, card_S3pair], by rw [index_withResidue, index_S3pair],
      not_normal_withResidue _ _ not_normal_S3pair⟩
  refine ⟨⟨fun G _ _ H h hi => (small_primes H ?_).1, fun h => a.2.2 (h _ _ a.1 a.2.1),
    fun G _ _ H h hi => (small_primes H ?_).1, fun h => b.2.2 (h _ _ b.1 b.2.1),
    fun G _ _ H h hi => (small_primes H ?_).1⟩, fun G _ _ H h => small_primes H h, a, b⟩ <;>
  · intro q hq hlt
    rw [hi] at hlt
    rw [h]
    have := hq.two_le
    interval_cases q <;> revert hq <;> decide

/-- Drill `dev.grp.actions.smallest-prime-index.image-or-orbits/index-four-between`. If the index is a
prime, there is no subgroup strictly between `H` and `G`, in any group. If it is `4`, there need not be
one: in the group of all permutations of four things (`4` is `3` here) those that leave the last one in
its place form a subgroup with `6` elements and index `4`, and every larger subgroup carries the last
thing to all four and is the whole group with its `24` elements. -/
theorem index_four_between :
    (∀ (G : Type*) [Group G] (H : Subgroup G), H.index.Prime →
      ¬ ∃ M : Subgroup G, H < M ∧ M < ⊤) ∧
    (¬ ∀ (G : Type) [Group G] (H : Subgroup G), H.index = 4 →
      ∃ M : Subgroup G, H < M ∧ M < ⊤) ∧
    ((stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)).index = 4 ∧
      Nat.card (stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)) = 6 ∧
      Nat.card (Equiv.Perm (Fin 4)) = 24 ∧
      ∀ M : Subgroup (Equiv.Perm (Fin 4)), stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4) < M →
        (∀ j : Fin 4, ∃ m ∈ M, m 3 = j) ∧ M = ⊤) := by
  have hi : (stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)).index = 4 := by
    rw [index_stabilizer_of_transitive, Nat.card_fin]
  have h24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have big : ∀ M : Subgroup (Equiv.Perm (Fin 4)), stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4) < M →
      (∀ j : Fin 4, ∃ m ∈ M, m 3 = j) ∧ M = ⊤ := by
    intro M hM
    obtain ⟨g, hg, hgH⟩ := Set.not_subset.1 (SetLike.coe_subset_coe.not.2 hM.not_ge)
    have g3 : g 3 ≠ 3 := fun h => hgH h
    have all : ∀ j : Fin 4, ∃ m ∈ M, m 3 = j := by
      intro j
      by_cases hj : j = 3
      · exact ⟨1, M.one_mem, hj.symm⟩
      · refine ⟨Equiv.swap (g 3) j * g, M.mul_mem (hM.le ?_) hg, ?_⟩
        · exact Equiv.swap_apply_of_ne_of_ne g3.symm (Ne.symm hj)
        · exact Equiv.swap_apply_left _ _
    refine ⟨all, eq_top_iff.2 fun σ _ => ?_⟩
    obtain ⟨m, hm, e⟩ := all (σ 3)
    have : m⁻¹ * σ ∈ M := hM.le (by
      change m⁻¹ (σ 3) = 3
      rw [← e]
      exact m.symm_apply_apply 3)
    simpa using M.mul_mem hm this
  refine ⟨?_, fun h => ?_, hi, card_of_index _ h24 hi (by norm_num) (by norm_num), h24, big⟩
  · rintro G _ H hp ⟨M, h1, h2⟩
    have m := relIndex_mul_index h1.le
    rcases (Nat.dvd_prime hp).1 ⟨_, m.symm⟩ with h | h
    · exact h1.not_ge (relIndex_eq_one.1 h)
    · rw [h] at m
      exact h2.ne (index_eq_one.1 (Nat.eq_of_mul_eq_mul_left hp.pos (m.trans (mul_one _).symm)))
  · obtain ⟨M, h1, h2⟩ := h _ _ hi
    exact h2.ne (big M h1).2

end Arche.Drills.Items.SmallestPrime
