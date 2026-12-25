import Mathlib

/-! Certificates for the fixed drills of `dev.grp.products.complements.count-and-conjugacy`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.CountComplements

open Pointwise

/-- `H` is a complement of `N`: every element is a product `nh`, and only `e` lies in both. -/
def Complement {G : Type*} [Group G] (N H : Subgroup G) : Prop :=
  (N : Set G) * (H : Set G) = Set.univ ∧ N ⊓ H = ⊥

/-- The subgroup `{e, t}`, for an element `t` with `t² = e`. -/
def pair {G : Type*} [Group G] (t : G) (h : t * t = 1) : Subgroup G where
  carrier := {1, t}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp [h]
  inv_mem' := by rintro a (rfl | rfl) <;> simp [inv_eq_of_mul_eq_one_left h]

/-- Let `{e, s}` be a complement of the normal subgroup `N`. Then every complement is `{e, as}`
for some `a` in `N` with `(as)² = e`. -/
theorem complement_form {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (s : G)
    (hs : s * s = 1) (hH : Complement N (pair s hs)) (K : Subgroup G) (hK : Complement N K) :
    ∃ a ∈ N, ∃ h : a * s * (a * s) = 1, K = pair (a * s) h := by
  have only : ∀ x, x ∈ N → x ∈ K → x = 1 := fun x h1 h2 => by
    have : x ∈ N ⊓ K := ⟨h1, h2⟩
    rwa [hK.2, Subgroup.mem_bot] at this
  obtain ⟨n, hn, k, hk, e⟩ : s ∈ (N : Set G) * (K : Set G) := hK.1 ▸ Set.mem_univ s
  have hk' : n⁻¹ * s ∈ K := by
    have : n⁻¹ * s = k := by rw [← e]; simp
    rwa [this]
  have sq : n⁻¹ * s * (n⁻¹ * s) = 1 := by
    refine only _ ?_ (K.mul_mem hk' hk')
    have c := (inferInstance : N.Normal).conj_mem _ (N.inv_mem hn) s
    rw [inv_eq_of_mul_eq_one_left hs] at c
    have := N.mul_mem (N.inv_mem hn) c
    simpa [mul_assoc] using this
  refine ⟨n⁻¹, N.inv_mem hn, sq, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨m, hm, h, hh, e'⟩ : x ∈ (N : Set G) * (pair s hs : Set G) := hH.1 ▸ Set.mem_univ x
    rcases hh with rfl | rfl
    · exact Or.inl (only x (by rw [← e']; simpa using hm) hx)
    · refine Or.inr (mul_inv_eq_one.1 (only _ ?_ (K.mul_mem hx (K.inv_mem hk'))))
      have := N.mul_mem hm hn
      rw [← e']
      simpa [mul_assoc] using this
  · rintro x (rfl | rfl)
    · exact K.one_mem
    · exact hk'

/-- Conversely, if `{e, s}` with `s ≠ e` is a complement of `N`, then so is `{e, as}` for every `a`
in `N` with `(as)² = e`, and `as` does not lie in `N`. -/
theorem complement_of {G : Type*} [Group G] (N : Subgroup G) (s : G)
    (hs : s * s = 1) (h1 : s ≠ 1) (hH : Complement N (pair s hs)) (a : G) (ha : a ∈ N)
    (h : a * s * (a * s) = 1) : a * s ∉ N ∧ Complement N (pair (a * s) h) := by
  have hn : s ∉ N := fun hc => h1 (by
    have : s ∈ N ⊓ pair s hs := ⟨hc, Or.inr rfl⟩
    rwa [hH.2, Subgroup.mem_bot] at this)
  have hn' : a * s ∉ N := fun hc => hn ((N.mul_mem_cancel_left ha).1 hc)
  refine ⟨hn', Set.eq_univ_of_forall fun x => ?_, (Subgroup.eq_bot_iff_forall _).2 ?_⟩
  · obtain ⟨m, hm, y, hy, rfl⟩ : x ∈ (N : Set G) * (pair s hs : Set G) := hH.1 ▸ Set.mem_univ x
    rcases hy with rfl | rfl
    · exact ⟨m, hm, 1, Or.inl rfl, rfl⟩
    · exact ⟨m * a⁻¹, N.mul_mem hm (N.inv_mem ha), a * y, Or.inr rfl, by simp [mul_assoc]⟩
  · rintro x ⟨hx, rfl | rfl⟩
    · rfl
    · exact absurd hx hn'

/-! ### Count by an equation -/

/-- The pairs `(x, j)` with `x` modulo `n` and `j` modulo `2`. The number `t` enters only the
product. -/
@[ext] structure Pairs (n : ℕ) (t : ZMod n) where
  /-- The first entry. -/
  x : ZMod n
  /-- The second entry. -/
  j : ZMod 2

section
variable {n : ℕ} {t : ZMod n}

/-- The product of the drill, `(x, j)(y, k) = (x + t ^ j y, j + k)`. -/
instance : Mul (Pairs n t) := ⟨fun p q => ⟨p.x + t ^ p.j.val * q.x, p.j + q.j⟩⟩

/-- The pair `(0, 0)`. -/
instance : One (Pairs n t) := ⟨⟨0, 0⟩⟩

/-- The inverse of `(x, j)` is `(-t ^ j x, j)`. -/
instance : Inv (Pairs n t) := ⟨fun p => ⟨-(t ^ p.j.val * p.x), p.j⟩⟩

theorem pow_add_val (ht : t ^ 2 = 1) : ∀ j k : ZMod 2,
    t ^ (j + k).val = t ^ j.val * t ^ k.val := by
  have two : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
  intro j k
  rcases two j with rfl | rfl <;> rcases two k with rfl | rfl
  · simp
  · simp
  · simp
  · change t ^ 0 = t ^ 1 * t ^ 1
    rw [← pow_add, ht, pow_zero]

/-- If `t² = 1`, the pairs form a group. -/
instance [ht : Fact (t ^ 2 = 1)] : Group (Pairs n t) :=
  Group.ofLeftAxioms
    (fun p q r => by
      refine Pairs.ext ?_ (add_assoc _ _ _)
      change p.x + t ^ p.j.val * q.x + t ^ (p.j + q.j).val * r.x
        = p.x + t ^ p.j.val * (q.x + t ^ q.j.val * r.x)
      rw [pow_add_val ht.out]; ring)
    (fun p => by
      refine Pairs.ext ?_ (zero_add _)
      change 0 + t ^ 0 * p.x = p.x
      ring)
    (fun p => by
      refine Pairs.ext ?_ (CharTwo.add_self_eq_zero _)
      change -(t ^ p.j.val * p.x) + t ^ p.j.val * p.x = 0
      ring)

/-- The subgroup `N` of the pairs `(x, 0)`. -/
def firstEntries (n : ℕ) (t : ZMod n) [Fact (t ^ 2 = 1)] : Subgroup (Pairs n t) where
  carrier := {p | p.j = 0}
  one_mem' := rfl
  mul_mem' := by
    intro p q hp hq
    change p.j + q.j = 0
    rw [show p.j = 0 from hp, show q.j = 0 from hq, add_zero]
  inv_mem' := fun h => h

instance [Fact (t ^ 2 = 1)] : (firstEntries n t).Normal where
  conj_mem p hp g := by
    change g.j + p.j + g.j = 0
    rw [show p.j = 0 from hp, add_zero, CharTwo.add_self_eq_zero]

/-- The square of `(x, 1)` is `(x + tx, 0)`. -/
theorem square_eq (x : ZMod n) : (⟨x, 1⟩ * ⟨x, 1⟩ : Pairs n t) = ⟨x + t * x, 0⟩ := by
  refine Pairs.ext ?_ (CharTwo.add_self_eq_zero _)
  change x + t ^ 1 * x = _
  rw [pow_one]

/-- The square of `(x, 1)` is `(0, 0)` exactly when `(1 + t) x = 0`. -/
theorem square_iff (x : ZMod n) :
    (⟨x, 1⟩ * ⟨x, 1⟩ : Pairs n t) = 1 ↔ (1 + t) * x = 0 := by
  rw [square_eq, add_mul, one_mul]
  exact ⟨fun h => congrArg Pairs.x h, fun h => Pairs.ext h rfl⟩

/-- The complements of `N` are the sets `{(0, 0), (x, 1)}` with `(1 + t) x = 0`. -/
theorem complement_iff [Fact (t ^ 2 = 1)] (K : Subgroup (Pairs n t)) :
    Complement (firstEntries n t) K ↔
      ∃ x : ZMod n, (1 + t) * x = 0 ∧ (K : Set (Pairs n t)) = {⟨0, 0⟩, ⟨x, 1⟩} := by
  have hs : (⟨0, 1⟩ * ⟨0, 1⟩ : Pairs n t) = 1 := (square_iff 0).2 (mul_zero _)
  have mul_s : ∀ a ∈ firstEntries n t, a * ⟨0, 1⟩ = ⟨a.x, 1⟩ := by
    intro a ha
    refine Pairs.ext ?_ ?_
    · change a.x + _ * 0 = a.x
      ring
    · change a.j + 1 = 1
      rw [show a.j = 0 from ha, zero_add]
  have hH : Complement (firstEntries n t) (pair ⟨0, 1⟩ hs) := by
    have two : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
    refine ⟨Set.eq_univ_of_forall fun p => ?_, (Subgroup.eq_bot_iff_forall _).2 ?_⟩
    · rcases two p.j with h | h
      · exact ⟨p, h, 1, Or.inl rfl, mul_one p⟩
      · exact ⟨⟨p.x, 0⟩, rfl, ⟨0, 1⟩, Or.inr rfl, (mul_s _ rfl).trans (Pairs.ext rfl h.symm)⟩
    · rintro x ⟨hx, rfl | rfl⟩
      · rfl
      · exact absurd (show (1 : ZMod 2) = 0 from hx) (by decide)
  constructor
  · intro hK
    obtain ⟨a, ha, h, rfl⟩ := complement_form _ _ hs hH K hK
    refine ⟨a.x, ?_, ?_⟩
    · rw [mul_s a ha] at h
      exact (square_iff _).1 h
    · change ({1, a * ⟨0, 1⟩} : Set (Pairs n t)) = _
      rw [mul_s a ha]
      rfl
  · rintro ⟨x, hx, hK⟩
    have e := mul_s ⟨x, 0⟩ rfl
    have h : (⟨x, 0⟩ * ⟨0, 1⟩ * (⟨x, 0⟩ * ⟨0, 1⟩) : Pairs n t) = 1 := by
      rw [e]
      exact (square_iff _).2 hx
    have := (complement_of _ _ hs
      (fun h => absurd (congrArg Pairs.j h) (show (1 : ZMod 2) ≠ 0 by decide)) hH _ rfl h).2
    convert this
    refine SetLike.coe_injective (hK.trans ?_)
    change _ = ({1, ⟨x, 0⟩ * ⟨0, 1⟩} : Set (Pairs n t))
    rw [e]
    rfl

/-- There are as many complements of `N` as solutions `x` of `(1 + t) x = 0`. -/
theorem ncard_complements [Fact (t ^ 2 = 1)] :
    {K : Subgroup (Pairs n t) | Complement (firstEntries n t) K}.ncard =
      {x : ZMod n | (1 + t) * x = 0}.ncard := by
  symm
  refine Set.ncard_congr (fun x hx => pair ⟨x, 1⟩ ((square_iff x).2 hx)) ?_ ?_ ?_
  · exact fun x hx => (complement_iff _).2 ⟨x, hx, rfl⟩
  · intro x y hx hy h
    have : (⟨x, 1⟩ : Pairs n t) ∈ pair ⟨y, 1⟩ ((square_iff y).2 hy) := h ▸ Or.inr rfl
    rcases this with h | h
    · exact absurd (congrArg Pairs.j h) (show (1 : ZMod 2) ≠ 0 by decide)
    · exact congrArg Pairs.x h
  · intro K hK
    obtain ⟨x, hx, e⟩ := (complement_iff K).1 hK
    exact ⟨x, hx, SetLike.coe_injective e.symm⟩

end

/-- `dev.grp.products.complements.count-and-conjugacy/count-by-an-equation`: the residues `t` modulo
`12` with `t² = 1` are `1`, `5`, `7`, `11`, and for them `N` has `2`, `6`, `4`, `12` complements. For
every modulus and every `t` with `t² = 1`, the complements are the sets `{(0, 0), (x, 1)}` for which
the square `(x + tx, 0)` of `(x, 1)` is `(0, 0)`. The solutions of `(1 + t) x = 0` are, in the four
rows, `0` and `6`, the even residues, the multiples of `3`, and all residues. -/
theorem count_by_an_equation :
    (∀ t : ZMod 12, t ^ 2 = 1 ↔ t = 1 ∨ t = 5 ∨ t = 7 ∨ t = 11) ∧
    (∀ (t : ZMod 12) [Fact (t ^ 2 = 1)],
      (t = 1 → {K : Subgroup (Pairs 12 t) | Complement (firstEntries 12 t) K}.ncard = 2) ∧
      (t = 5 → {K : Subgroup (Pairs 12 t) | Complement (firstEntries 12 t) K}.ncard = 6) ∧
      (t = 7 → {K : Subgroup (Pairs 12 t) | Complement (firstEntries 12 t) K}.ncard = 4) ∧
      (t = 11 → {K : Subgroup (Pairs 12 t) | Complement (firstEntries 12 t) K}.ncard = 12)) ∧
    (∀ (n : ℕ) (t : ZMod n) [Fact (t ^ 2 = 1)],
      (∀ x : ZMod n, (⟨x, 1⟩ * ⟨x, 1⟩ : Pairs n t) = ⟨x + t * x, 0⟩) ∧
      ∀ K : Subgroup (Pairs n t), Complement (firstEntries n t) K ↔
        ∃ x : ZMod n, (1 + t) * x = 0 ∧ (K : Set (Pairs n t)) = {⟨0, 0⟩, ⟨x, 1⟩}) ∧
    (∀ x : ZMod 12, ((1 + 1) * x = 0 ↔ x = 0 ∨ x = 6) ∧
      ((1 + 5) * x = 0 ↔ ∃ y, x = 2 * y) ∧
      ((1 + 7) * x = 0 ↔ ∃ y, x = 3 * y) ∧
      (1 + 11) * x = 0) := by
  have count : ∀ t : ZMod 12, {x : ZMod 12 | (1 + t) * x = 0}.ncard =
      (Finset.univ.filter fun x : ZMod 12 => (1 + t) * x = 0).card := by
    intro t
    rw [← Set.ncard_coe_finset]
    simp
  refine ⟨by decide, fun t _ => ?_, fun n t _ => ⟨square_eq, complement_iff⟩, by decide⟩
  rw [ncard_complements, count]
  revert t
  intro t _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> decide

/-! ### Conjugates of a reflection -/

/-- The subgroups `g H g⁻¹`. -/
def conjugates {G : Type*} [Group G] (H : Subgroup G) : Set (Subgroup G) :=
  {K | ∃ g : G, K = H.map (MulAut.conj g).toMonoidHom}

/-- The rotations in the group of the `2n` symmetries of a regular polygon with `n` corners. -/
def rotations (n : ℕ) : Subgroup (DihedralGroup n) where
  carrier := {g | ∃ i, g = DihedralGroup.r i}
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨i + j, rfl⟩
  inv_mem' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨-i, rfl⟩

/-- The subgroup `{e, s}` of a reflection `s`. -/
def mirror {n : ℕ} (i : ZMod n) : Subgroup (DihedralGroup n) :=
  pair (DihedralGroup.sr i) (DihedralGroup.sr_mul_self i)

theorem mirror_injective {n : ℕ} : Function.Injective (mirror (n := n)) := by
  intro i j h
  have : DihedralGroup.sr i ∈ mirror j := h ▸ Or.inr rfl
  rcases this with h | h
  · rw [DihedralGroup.one_def] at h
    cases h
  · cases h
    rfl

/-- `{e, s}` is a complement of the rotations, for each reflection `s`. -/
theorem mirror_complement {n : ℕ} (i : ZMod n) : Complement (rotations n) (mirror i) := by
  refine ⟨Set.eq_univ_of_forall fun g => ?_, (Subgroup.eq_bot_iff_forall _).2 ?_⟩
  · rcases g with j | j
    · exact ⟨_, ⟨j, rfl⟩, 1, Or.inl rfl, mul_one _⟩
    · exact ⟨_, ⟨i - j, rfl⟩, _, Or.inr rfl, by simp⟩
  · rintro x ⟨⟨j, hj⟩, rfl | rfl⟩
    · rfl
    · cases hj

theorem map_pair {G : Type*} [Group G] (g t : G) (h : t * t = 1) :
    ((pair t h).map (MulAut.conj g).toMonoidHom : Set G) = {1, g * t * g⁻¹} := by
  rw [Subgroup.coe_map]
  change _ '' ({1, t} : Set G) = _
  rw [Set.image_pair]
  simp

/-- The conjugates of `{e, s}` for the reflection with number `i` are those with a number `i + 2j`. -/
theorem conjugates_mirror {n : ℕ} (i : ZMod n) :
    conjugates (mirror i) =
      (fun k => mirror (i + k)) '' ((nsmulAddMonoidHom 2 : ZMod n →+ ZMod n).range : Set (ZMod n)) := by
  have key : ∀ (g : DihedralGroup n) (k : ZMod n), g * .sr i * g⁻¹ = .sr (i + k) →
      (mirror i).map (MulAut.conj g).toMonoidHom = mirror (i + k) := by
    intro g k h
    refine SetLike.coe_injective ((map_pair g _ _).trans ?_)
    rw [h]
    rfl
  ext K
  constructor
  · rintro ⟨g, rfl⟩
    rcases g with j | j
    · refine ⟨2 • (-j), ⟨-j, rfl⟩, (key _ _ ?_).symm⟩
      simp only [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r]
      congr 1
      rw [two_nsmul]; ring
    · refine ⟨2 • (j - i), ⟨j - i, rfl⟩, (key _ _ ?_).symm⟩
      simp only [DihedralGroup.sr_mul_sr, DihedralGroup.inv_sr, DihedralGroup.r_mul_sr]
      congr 1
      rw [two_nsmul]; ring
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨.r (-j), (key _ _ ?_).symm⟩
    simp only [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r]
    congr 1
    change _ = i + 2 • j
    rw [two_nsmul]; ring

/-- The number of conjugates for every `n ≥ 1`. -/
theorem ncard_conjugates (n : ℕ) [NeZero n] (i : ZMod n) :
    (conjugates (mirror i)).ncard = n / n.gcd 2 := by
  rw [conjugates_mirror, Set.ncard_image_of_injective _
    (fun a b h => add_left_cancel (mirror_injective h)), ← Nat.card_coe_set_eq]
  have := IsAddCyclic.card_nsmulAddMonoidHom_range (G := ZMod n) 2
  rw [Nat.card_zmod] at this
  exact this

/-- `dev.grp.products.complements.count-and-conjugacy/conjugates-of-a-reflection`: for `n` equal to
`5`, `6`, `7`, `8` and every reflection `s`, the subgroup `{e, s}` has `5`, `3`, `7`, `4` conjugates.
For every `n ≥ 1` there are `n` if `n` is odd and `n/2` if `n` is even. The steps of the
explanation: `{e, s}` is a complement of the rotations, `s a s⁻¹ = a⁻¹` for each rotation `a`, so `a`
commutes with `s` exactly when `a² = e`; there is one such rotation if `n` is odd, and there are two
if `n` is even. -/
theorem conjugates_of_a_reflection :
    ((∀ i : ZMod 5, (conjugates (mirror i)).ncard = 5) ∧
      (∀ i : ZMod 6, (conjugates (mirror i)).ncard = 3) ∧
      (∀ i : ZMod 7, (conjugates (mirror i)).ncard = 7) ∧
      ∀ i : ZMod 8, (conjugates (mirror i)).ncard = 4) ∧
    ∀ (n : ℕ) [NeZero n] (i : ZMod n),
      ((mirror i : Set (DihedralGroup n)) = {1, .sr i} ∧ Complement (rotations n) (mirror i)) ∧
      (Odd n → (conjugates (mirror i)).ncard = n) ∧
      (Even n → (conjugates (mirror i)).ncard = n / 2) ∧
      (∀ a ∈ rotations n, DihedralGroup.sr i * a * (DihedralGroup.sr i)⁻¹ = a⁻¹ ∧
        (DihedralGroup.sr i * a = a * DihedralGroup.sr i ↔ a ^ 2 = 1)) ∧
      (Odd n → {a | a ∈ rotations n ∧ a ^ 2 = 1} = {1}) ∧
      (Even n → {a | a ∈ rotations n ∧ a ^ 2 = 1}.ncard = 2) := by
  refine ⟨⟨fun i => ncard_conjugates 5 i, fun i => ncard_conjugates 6 i,
    fun i => ncard_conjugates 7 i, fun i => ncard_conjugates 8 i⟩, fun n _ i => ?_⟩
  have count : {a | a ∈ rotations n ∧ a ^ 2 = 1}.ncard = n.gcd 2 := by
    have e : {a | a ∈ rotations n ∧ a ^ 2 = 1} = DihedralGroup.r ''
        ((nsmulAddMonoidHom 2 : ZMod n →+ ZMod n).ker : Set (ZMod n)) := by
      ext a
      constructor
      · rintro ⟨⟨j, rfl⟩, h⟩
        refine ⟨j, ?_, rfl⟩
        rw [sq, DihedralGroup.r_mul_r, DihedralGroup.one_def] at h
        change 2 • j = 0
        rw [two_nsmul]
        exact DihedralGroup.r.inj h
      · rintro ⟨j, h, rfl⟩
        refine ⟨⟨j, rfl⟩, ?_⟩
        have h : 2 • j = 0 := h
        rw [sq, DihedralGroup.r_mul_r, ← two_nsmul, h]
        rfl
    rw [e, Set.ncard_image_of_injective _ (fun a b h => DihedralGroup.r.inj h),
      ← Nat.card_coe_set_eq]
    have := IsAddCyclic.card_nsmulAddMonoidHom_ker (G := ZMod n) 2
    rw [Nat.card_zmod] at this
    exact this
  have godd : Odd n → n.gcd 2 = 1 := fun h => h.coprime_two_right
  have geven : Even n → n.gcd 2 = 2 := fun h => Nat.gcd_eq_right h.two_dvd
  refine ⟨⟨rfl, mirror_complement i⟩, fun h => ?_, fun h => ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [ncard_conjugates, godd h, Nat.div_one]
  · rw [ncard_conjugates, geven h]
  · rintro _ ⟨j, rfl⟩
    have c : DihedralGroup.sr i * .r j * (.sr i)⁻¹ = (.r j)⁻¹ := by simp
    refine ⟨c, ?_⟩
    rw [← mul_inv_eq_iff_eq_mul, c, inv_eq_iff_mul_eq_one, sq]
  · obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 (count.trans (godd h))
    have : (1 : DihedralGroup n) ∈ {a | a ∈ rotations n ∧ a ^ 2 = 1} :=
      ⟨(rotations n).one_mem, one_pow 2⟩
    rw [ha] at this ⊢
    rw [show (1 : DihedralGroup n) = a from this]
  · exact count.trans (geven h)

/-! ### Odd order -/

/-- `dev.grp.products.complements.count-and-conjugacy/odd-order`: let `N` be a normal subgroup
with an odd number of elements and `{e, s}` a complement of it. Then every complement is conjugate to
`{e, s}`, by an element of `N`. That `N` is abelian, or `G` finite, is not needed. The steps of the
explanation: a complement is `{e, as}` with `a` in `N`; then `s a s⁻¹ = a⁻¹`, some power `b` of `a`
has `b² = a`, and `s b s⁻¹ = b⁻¹` and `b s b⁻¹ = as`. The case arises, with several complements: in
the symmetries of a triangle the rotations are abelian and have three elements, and the three
subgroups `{e, s}` are different complements. -/
theorem odd_order :
    (∀ (G : Type*) [Group G] (N H : Subgroup G) (s : G), N.Normal → Odd (Nat.card N) →
      (H : Set G) = {1, s} → Complement N H → ∀ K : Subgroup G, Complement N K →
        (∃ g ∈ N, K = H.map (MulAut.conj g).toMonoidHom) ∧
        ∃ a ∈ N, (K : Set G) = {1, a * s} ∧ s * a * s⁻¹ = a⁻¹ ∧
          ∃ b ∈ Subgroup.zpowers a, b ^ 2 = a ∧ s * b * s⁻¹ = b⁻¹ ∧ b * s * b⁻¹ = a * s) ∧
    ((rotations 3).Normal ∧ (∀ a ∈ rotations 3, ∀ b ∈ rotations 3, a * b = b * a) ∧
      Nat.card (rotations 3) = 3 ∧
      (∀ i : ZMod 3, Complement (rotations 3) (mirror i)) ∧
      Function.Injective (mirror (n := 3))) := by
  constructor
  · intro G _ N H s hN ho hs hH K hK
    have ss : s * s = 1 := by
      have hm : s ∈ (H : Set G) := hs ▸ Or.inr rfl
      have : s * s ∈ (H : Set G) := H.mul_mem hm hm
      rw [hs] at this
      rcases this with h | h
      · exact h
      · have : s = 1 := by simpa using h
        simp [this]
    have si : s⁻¹ = s := inv_eq_of_mul_eq_one_left ss
    obtain rfl : H = pair s ss := SetLike.coe_injective hs
    obtain ⟨a, ha, h, rfl⟩ := complement_form N s ss hH K hK
    have inv : s * a * s⁻¹ = a⁻¹ := by
      rw [si]
      refine eq_inv_of_mul_eq_one_right ?_
      simpa [mul_assoc] using h
    have hoa : Odd (orderOf a) := ho.of_dvd_nat (N.orderOf_dvd_natCard ha)
    obtain ⟨k, hk⟩ := hoa
    have hb : (a ^ (k + 1)) ^ 2 = a := by
      rw [← pow_mul, show (k + 1) * 2 = orderOf a + 1 by omega, pow_succ, pow_orderOf_eq_one,
        one_mul]
    have invb : s * a ^ (k + 1) * s⁻¹ = (a ^ (k + 1))⁻¹ := by
      rw [← conj_pow, inv, inv_pow]
    have move : a ^ (k + 1) * s * (a ^ (k + 1))⁻¹ = a * s := by
      rw [← invb, si]
      calc a ^ (k + 1) * s * (s * a ^ (k + 1) * s)
          = a ^ (k + 1) * (s * s) * a ^ (k + 1) * s := by simp only [mul_assoc]
        _ = a * s := by rw [ss, mul_one, ← sq, hb]
    refine ⟨⟨a ^ (k + 1), N.pow_mem ha _, SetLike.coe_injective ?_⟩, a, ha, rfl, inv,
      a ^ (k + 1), Subgroup.npow_mem_zpowers a _, hb, invb, move⟩
    rw [map_pair, move]
    rfl
  · refine ⟨⟨?_⟩, ?_, ?_, mirror_complement, mirror_injective⟩
    · rintro _ ⟨i, rfl⟩ (j | j)
      · exact ⟨i, by simp⟩
      · exact ⟨-i, by simp⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      simp [add_comm]
    · have e : ((rotations 3 : Subgroup _) : Set (DihedralGroup 3)) = Set.range DihedralGroup.r := by
        ext g
        exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
      change Nat.card ((rotations 3 : Subgroup _) : Set (DihedralGroup 3)) = 3
      rw [e, Nat.card_range_of_injective (fun a b h => DihedralGroup.r.inj h), Nat.card_zmod]

end Arche.Drills.Items.CountComplements
