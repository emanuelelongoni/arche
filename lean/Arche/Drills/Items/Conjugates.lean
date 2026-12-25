import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.Conjugates

/-!
Certificates for the drills of `library/drills/dev.grp.actions.orbit-counting.conjugates.yaml`.

The points `1, 2, 3, …` of a drill are `0, 1, 2, …` here. A product of permutations is read from the
right, as in the reading. `ncard` is the number of elements of a set.
-/

open MulAction Equiv Equiv.Perm

section General

variable {G : Type*} [Group G]

/-- The conjugacy class of `x`: all `gxg⁻¹`. -/
def cls (x : G) : Set G := {y | ∃ g : G, y = g * x * g⁻¹}

/-- The elements that commute with `x`. -/
def commuting (x : G) : Set G := {g | g * x = x * g}

/-- The conjugate `gHg⁻¹` of a subgroup. -/
def conj (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom

/-- The set of all conjugates of a subgroup. -/
def conjugates (H : Subgroup G) : Set (Subgroup G) := {L | ∃ g : G, L = conj g H}

/-- The elements `g` with `gHg⁻¹ = H`. -/
def keeping (H : Subgroup G) : Set G := {g | conj g H = H}

/-- The elements that lie in some conjugate of `H`. -/
def together (H : Subgroup G) : Set G := {x | ∃ L ∈ conjugates H, x ∈ L}

theorem mem_conj {g y : G} {H : Subgroup G} : y ∈ conj g H ↔ g⁻¹ * y * g ∈ H := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa [mul_assoc] using hh
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

theorem conj_conj (g h : G) (H : Subgroup G) : conj g (conj h H) = conj (g * h) H := by
  ext y
  simp only [mem_conj, mul_inv_rev, mul_assoc]

theorem conj_one (H : Subgroup G) : conj 1 H = H := by
  ext y
  simp [mem_conj]

theorem conj_zpowers (g a : G) : conj g (Subgroup.zpowers a) = Subgroup.zpowers (g * a * g⁻¹) := by
  rw [conj, MonoidHom.map_zpowers]
  rfl

/-- Orbit times stabiliser, for the sets used here. -/
theorem orbit_mul {X : Type*} [MulAction G X] [Finite G] (x : X) :
    (orbit G x).ncard * {g : G | g • x = x}.ncard = Nat.card G := by
  rw [← index_stabilizer, mul_comm]
  exact (stabilizer G x).card_mul_index

/-- The size of a class times the number of elements that commute with `x` is `|G|`. -/
theorem class_mul_commuting [Finite G] (x : G) :
    (cls x).ncard * (commuting x).ncard = Nat.card G := by
  have : Finite (ConjAct G) := inferInstanceAs (Finite G)
  have h := orbit_mul (G := ConjAct G) x
  have e1 : orbit (ConjAct G) x = cls x := by
    ext y
    exact ⟨fun ⟨g, hg⟩ => ⟨ConjAct.ofConjAct g, hg.symm⟩, fun ⟨g, hg⟩ => ⟨ConjAct.toConjAct g, hg.symm⟩⟩
  have e2 : {g : ConjAct G | g • x = x} = commuting x := by
    ext g
    exact mul_inv_eq_iff_eq_mul
  rw [e1] at h
  have e3 := congrArg Set.ncard e2
  exact (congrArg _ e3.symm).trans h

/-- The class of `e` is `{e}`. -/
theorem cls_one : cls (1 : G) = {1} := by
  ext y
  simp [cls]

/-- `e` and `x` commute with `x`. -/
theorem two_commute [Finite G] {x : G} (hx : x ≠ 1) :
    {1, x} ⊆ commuting x ∧ 2 ≤ (commuting x).ncard := by
  have h : {1, x} ⊆ commuting x := by
    rintro _ (rfl | rfl) <;> simp [commuting]
  exact ⟨h, (Set.ncard_pair hx.symm).ge.trans (Set.ncard_le_ncard h (Set.toFinite _))⟩

/-- The number of conjugates of `H` times the number of `g` with `gHg⁻¹ = H` is `|G|`. -/
theorem conjugates_mul_keeping [Finite G] (H : Subgroup G) :
    (conjugates H).ncard * (keeping H).ncard = Nat.card G := by
  let _ : MulAction G (Subgroup G) :=
    { smul := conj
      one_smul := conj_one
      mul_smul := fun g h L => (conj_conj g h L).symm }
  have h := orbit_mul (G := G) H
  have e : orbit G H = conjugates H := by
    ext L
    exact ⟨fun ⟨g, hg⟩ => ⟨g, hg.symm⟩, fun ⟨g, hg⟩ => ⟨g, hg.symm⟩⟩
  rw [e] at h
  exact h

/-- All conjugates of `H` together have at most `|G| - [G : H] + 1` elements. -/
theorem together_le [Finite G] (H : Subgroup G) :
    (together H).ncard + H.index ≤ Nat.card G + 1 := by
  classical
  let f : (G ⧸ H) × {h : H // h ≠ 1} → G := fun a => a.1.out * a.2.1.1 * a.1.out⁻¹
  have cover : together H ⊆ insert 1 (Set.range f) := by
    rintro x ⟨_, ⟨g, rfl⟩, hx⟩
    by_cases h1 : x = 1
    · exact Or.inl h1
    right
    rw [mem_conj] at hx
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H g
    refine ⟨((g : G ⧸ H), ⟨⟨(g * k)⁻¹ * x * (g * k), ?_⟩, ?_⟩), ?_⟩
    · have := H.mul_mem (H.mul_mem (H.inv_mem k.2) hx) k.2
      simpa [mul_assoc] using this
    · intro h
      apply h1
      have h' : (g * k : G)⁻¹ * x * (g * k) = 1 := congrArg Subtype.val h
      have : x = (g * k) * ((g * k : G)⁻¹ * x * (g * k)) * (g * k : G)⁻¹ := by group
      rw [this, h']
      group
    · simp only [f, hk]
      group
  have c1 : (together H).ncard ≤ (Set.range f).ncard + 1 :=
    (Set.ncard_le_ncard cover (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
  have c2 : (Set.range f).ncard ≤ H.index * (Nat.card H - 1) := by
    have h : Nat.card {h : H // h ≠ 1} = Nat.card H - 1 := by
      have := Fintype.ofFinite H
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    rw [← h, Subgroup.index, ← Nat.card_prod]
    exact Finite.card_range_le f
  have c3 : H.index * (Nat.card H - 1) + H.index = Nat.card G := by
    rw [← H.index_mul_card]
    have : 0 < Nat.card H := Nat.card_pos
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero this.ne'
    rw [hm]
    simp [Nat.mul_succ]
  omega

/-- The conjugates of a proper subgroup do not fill a finite group. -/
theorem outside [Finite G] (H : Subgroup G) (hH : H ≠ ⊤) : ∃ x, x ∉ together H := by
  by_contra h
  push Not at h
  have e : together H = Set.univ := Set.eq_univ_of_forall h
  have b := together_le H
  rw [e, Set.ncard_univ] at b
  have h1 : H.index ≠ 1 := fun e => hH (Subgroup.index_eq_one.1 e)
  have h0 : H.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  omega

/-- The powers of an element with `a ^ n = 1`. -/
theorem mem_zpowers_iff {a : G} (n : ℕ) [NeZero n] (h : a ^ n = 1) (y : G) :
    y ∈ Subgroup.zpowers a ↔ ∃ k : Fin n, y = a ^ (k : ℕ) := by
  constructor
  · rintro ⟨k, rfl⟩
    have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have h0 := Int.emod_nonneg k hn
    have h1 := Int.emod_lt_of_pos k (b := n) (by have := NeZero.pos n; omega)
    refine ⟨⟨(k % n).toNat, by omega⟩, ?_⟩
    change a ^ k = _
    rw [← zpow_natCast, Int.toNat_of_nonneg h0]
    conv_lhs => rw [← Int.emod_add_mul_ediv k n, zpow_add, zpow_mul, zpow_natCast, h, one_zpow,
      mul_one]
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ℕ), zpow_natCast _ _⟩

/-- An element carries the group of the powers of `a` to itself as soon as it carries `a` into it. -/
theorem conj_zpowers_eq [Finite G] (g a : G) :
    conj g (Subgroup.zpowers a) = Subgroup.zpowers a ↔ g * a * g⁻¹ ∈ Subgroup.zpowers a := by
  rw [conj_zpowers]
  constructor
  · intro h
    exact h ▸ Subgroup.mem_zpowers _
  · intro h
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 h) ?_
    rw [Nat.card_zpowers, Nat.card_zpowers]
    exact (orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective a).ge

/-- If each conjugate of `H` is `H` or meets it only in `e`, any two different conjugates have only
`e` in common. -/
theorem pairwise {H : Subgroup G} (h : ∀ g, conj g H = H ∨ ∀ y ∈ H, y ∈ conj g H → y = 1) :
    ∀ L ∈ conjugates H, ∀ M ∈ conjugates H, L ≠ M → L ⊓ M = ⊥ := by
  rintro _ ⟨g, rfl⟩ _ ⟨k, rfl⟩ ne
  rw [Subgroup.eq_bot_iff_forall]
  rintro y ⟨h1, h2⟩
  rcases h (g⁻¹ * k) with e | e
  · apply absurd _ ne
    have := congrArg (conj g) e
    rw [conj_conj, mul_inv_cancel_left] at this
    exact this.symm
  · have := e _ (mem_conj.1 h1) (by
      have h2' := mem_conj.1 h2
      rw [mem_conj]
      simpa [mul_assoc] using h2')
    have e2 : y = g * (g⁻¹ * y * g) * g⁻¹ := by group
    rw [e2, this]
    group

theorem mem_together_zpowers {a : G} (n : ℕ) [NeZero n] (h : a ^ n = 1) (x : G) :
    x ∈ together (Subgroup.zpowers a) ↔ ∃ g : G, ∃ k : Fin n, x = g * a ^ (k : ℕ) * g⁻¹ := by
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, hx⟩
    rw [mem_conj, mem_zpowers_iff n h] at hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨g, k, by rw [← hk]; group⟩
  · rintro ⟨g, k, rfl⟩
    refine ⟨_, ⟨g, rfl⟩, mem_conj.2 ?_⟩
    rw [mem_zpowers_iff n h]
    exact ⟨k, by group⟩

end General

/-- Count a set of a finite type by going through the type. -/
theorem count {α : Type*} [Fintype α] (s : Set α) (p : α → Prop) [DecidablePred p] (n : ℕ)
    (h : ∀ a, a ∈ s ↔ p a) (hn : (Finset.univ.filter p).card = n) : s.ncard = n := by
  have : s = ((Finset.univ.filter p : Finset α) : Set α) := by
    ext a
    simp [h]
  rw [this, Set.ncard_coe_finset, hn]

/-- Two permutations are conjugate exactly when their cycles have the same lengths. -/
theorem mem_cls_perm {n : ℕ} (x y : Perm (Fin n)) : y ∈ cls x ↔ y.cycleType = x.cycleType := by
  rw [eq_comm (a := y.cycleType), ← isConj_iff_cycleType_eq, isConj_iff]
  exact exists_congr fun _ => eq_comm

/-! ### From the class to the centraliser -/

/-- Drill `dev.grp.actions.orbit-counting.conjugates/commute-with-a-permutation`. In `S₅`, which has
`120` elements, `12`, `8`, `4` and `5` elements commute with `(1 2)`, `(1 2)(3 4)`, `(1 2 3 4)` and
`(1 2 3 4 5)`. The conjugates are the permutations with cycles of the same lengths; there are `10`,
`15`, `30` and `24`, and in every finite group the two numbers have the product `|G|`. The conjugates
of `(1 2)(3 4)` are the permutations `y ≠ e` with `y² = e` that fix exactly one point, three for each
point. Exactly the powers of `(1 2 3 4)` and of `(1 2 3 4 5)` commute with these cycles. -/
theorem commute_with_a_permutation :
    let a : Perm (Fin 5) := c[0, 1]
    let b : Perm (Fin 5) := c[0, 1] * c[2, 3]
    let c : Perm (Fin 5) := c[0, 1, 2, 3]
    let d : Perm (Fin 5) := c[0, 1, 2, 3, 4]
    ((commuting a).ncard = 12 ∧ (commuting b).ncard = 8 ∧ (commuting c).ncard = 4 ∧
      (commuting d).ncard = 5) ∧
    Nat.card (Perm (Fin 5)) = 120 ∧
    (∀ (G : Type*) [Group G] [Finite G] (x : G),
      (cls x).ncard * (commuting x).ncard = Nat.card G) ∧
    (∀ x y : Perm (Fin 5), y ∈ cls x ↔ y.cycleType = x.cycleType) ∧
    ((cls a).ncard = 10 ∧ (cls b).ncard = 15 ∧ (cls c).ncard = 30 ∧ (cls d).ncard = 24) ∧
    (cls b = {y | y * y = 1 ∧ ∃ i, ∀ j, y j = j ↔ j = i} ∧
      ∀ i, {y : Perm (Fin 5) | y * y = 1 ∧ ∀ j, y j = j ↔ j = i}.ncard = 3) ∧
    (commuting c = Subgroup.zpowers c ∧ commuting d = Subgroup.zpowers d) := by
  intro a b c d
  have ha : (commuting a).ncard = 12 := count _ (fun g => g * a = a * g) _ (fun _ => Iff.rfl)
    (by decide +kernel)
  have hb : (commuting b).ncard = 8 := count _ (fun g => g * b = b * g) _ (fun _ => Iff.rfl)
    (by decide +kernel)
  have hc : (commuting c).ncard = 4 := count _ (fun g => g * c = c * g) _ (fun _ => Iff.rfl)
    (by decide +kernel)
  have hd : (commuting d).ncard = 5 := count _ (fun g => g * d = d * g) _ (fun _ => Iff.rfl)
    (by decide +kernel)
  have hS : Nat.card (Perm (Fin 5)) = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  have ka := class_mul_commuting a
  have kb := class_mul_commuting b
  have kc := class_mul_commuting c
  have kd := class_mul_commuting d
  rw [ha, hS] at ka
  rw [hb, hS] at kb
  rw [hc, hS] at kc
  rw [hd, hS] at kd
  have hb' : (cls b).ncard = 15 := by omega
  refine ⟨⟨ha, hb, hc, hd⟩, hS, fun G _ _ x => class_mul_commuting x, mem_cls_perm,
    ⟨by omega, hb', by omega, by omega⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ ⟨g, rfl⟩
      revert g
      decide +kernel
    · rw [hb', count _ (fun y : Perm (Fin 5) => y * y = 1 ∧ ∃ i, ∀ j, y j = j ↔ j = i) 15
        (fun _ => Iff.rfl) (by decide +kernel)]
  · intro i
    refine count _ (fun y : Perm (Fin 5) => y * y = 1 ∧ ∀ j, y j = j ↔ j = i) _
      (fun _ => Iff.rfl) ?_
    revert i
    decide +kernel
  · ext g
    rw [SetLike.mem_coe, mem_zpowers_iff 4 (by decide)]
    change g * c = c * g ↔ _
    revert g
    decide +kernel
  · ext g
    rw [SetLike.mem_coe, mem_zpowers_iff 5 (by decide)]
    change g * d = d * g ↔ _
    revert g
    decide +kernel

/-- Drill `dev.grp.actions.orbit-counting.conjugates/more-than-half`. In a finite group with more than
one element no class has more than half of the elements. The class of `e` is `{e}`. If `x ≠ e`, the
different elements `e` and `x` commute with `x`, so at least two do, and the size of the class times
their number is `|G|`. In `S₃` the class of `(1 2)` consists of the three transpositions, half of
the six elements. -/
theorem more_than_half :
    (∀ (G : Type*) [Group G] [Finite G], 1 < Nat.card G →
      ¬ ∃ x : G, Nat.card G < 2 * (cls x).ncard) ∧
    (∀ (G : Type*) [Group G], cls (1 : G) = {1}) ∧
    (∀ (G : Type*) [Group G] [Finite G] (x : G),
      (cls x).ncard * (commuting x).ncard = Nat.card G ∧
      (x ≠ 1 → {1, x} ⊆ commuting x ∧ 2 ≤ (commuting x).ncard)) ∧
    (cls (c[0, 1] : Perm (Fin 3)) = {y | y.IsSwap} ∧ (cls (c[0, 1] : Perm (Fin 3))).ncard = 3 ∧
      Nat.card (Perm (Fin 3)) = 6) := by
  refine ⟨?_, fun G _ => cls_one, fun G _ _ x => ⟨class_mul_commuting x, two_commute⟩, ?_, ?_, ?_⟩
  · rintro G _ _ hG ⟨x, hx⟩
    by_cases h : x = 1
    · rw [h, cls_one, Set.ncard_singleton] at hx
      omega
    · have := class_mul_commuting x
      have := Nat.mul_le_mul_left (cls x).ncard (two_commute h).2
      omega
  · ext y
    change (∃ g : Perm (Fin 3), _) ↔ ∃ i j, i ≠ j ∧ y = swap i j
    revert y
    decide +kernel
  · exact count _ (fun y => ∃ g : Perm (Fin 3), y = g * c[0, 1] * g⁻¹) _ (fun _ => Iff.rfl)
      (by decide +kernel)
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl

/-! ### Two ways to leave something alone -/

/-- Drill `dev.grp.actions.orbit-counting.conjugates/centraliser-or-normaliser`. In `S₄`, with
`a = (1 2 3)`, `H` its powers, `b = (1 2 3 4)` and `K` its powers, the four conditions hold for `3`,
`6`, `4` and `8` elements. There are `8` three-cycles and `6` four-cycles, each time one class. The
conjugate `gHg⁻¹` consists of the even permutations that fix the point `g(4)`; so there are `4`
conjugates, one for each point, and every three-cycle lies in one of them. `K` has `3` conjugates; each
contains exactly two four-cycles, inverse to each other, and each four-cycle lies in exactly one. The
transposition `(1 2)` carries `a` to `a⁻¹`. -/
theorem centraliser_or_normaliser :
    let a : Perm (Fin 4) := c[0, 1, 2]
    let b : Perm (Fin 4) := c[0, 1, 2, 3]
    let H := Subgroup.zpowers a
    let K := Subgroup.zpowers b
    ({g | g * a * g⁻¹ = a}.ncard = 3 ∧ {g | conj g H = H}.ncard = 6 ∧
      {g | g * b * g⁻¹ = b}.ncard = 4 ∧ {g | conj g K = K}.ncard = 8) ∧
    Nat.card (Perm (Fin 4)) = 24 ∧
    (cls a = {y | y.cycleType = {3}} ∧ (cls a).ncard = 8 ∧
      cls b = {y | y.cycleType = {4}} ∧ (cls b).ncard = 6) ∧
    ((conjugates H).ncard = 4 ∧ (∀ g y, y ∈ conj g H ↔ y (g 3) = g 3 ∧ sign y = 1) ∧
      (∀ g k, conj g H = conj k H ↔ g 3 = k 3) ∧ (∀ y ∈ cls a, ∃ L ∈ conjugates H, y ∈ L)) ∧
    ((conjugates K).ncard = 3 ∧
      (∀ L ∈ conjugates K, ∃ y, y ≠ y⁻¹ ∧ {z | z ∈ L ∧ z ∈ cls b} = {y, y⁻¹}) ∧
      (∀ y ∈ cls b, ∃! L, L ∈ conjugates K ∧ y ∈ L)) ∧
    c[0, 1] * a * c[0, 1]⁻¹ = a⁻¹ := by
  intro a b H K
  have a3 : a ^ 3 = 1 := by decide
  have b4 : b ^ 4 = 1 := by decide
  have hS : Nat.card (Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  have ca : {g | g * a * g⁻¹ = a}.ncard = 3 :=
    count _ (fun g => g * a * g⁻¹ = a) _ (fun _ => Iff.rfl) (by decide +kernel)
  have cb : {g | g * b * g⁻¹ = b}.ncard = 4 :=
    count _ (fun g => g * b * g⁻¹ = b) _ (fun _ => Iff.rfl) (by decide +kernel)
  have cH : (keeping H).ncard = 6 :=
    count _ (fun g => ∃ k : Fin 3, g * a * g⁻¹ = a ^ (k : ℕ)) _
      (fun g => (conj_zpowers_eq g a).trans (mem_zpowers_iff 3 a3 _)) (by decide +kernel)
  have cK : (keeping K).ncard = 8 :=
    count _ (fun g => ∃ k : Fin 4, g * b * g⁻¹ = b ^ (k : ℕ)) _
      (fun g => (conj_zpowers_eq g b).trans (mem_zpowers_iff 4 b4 _)) (by decide +kernel)
  have com : ∀ x : Perm (Fin 4), {g | g * x * g⁻¹ = x} = commuting x := fun x => by
    ext g
    exact mul_inv_eq_iff_eq_mul
  have ka := class_mul_commuting a
  have kb := class_mul_commuting b
  have kH := conjugates_mul_keeping H
  have kK := conjugates_mul_keeping K
  rw [← com, ca, hS] at ka
  rw [← com, cb, hS] at kb
  rw [cH, hS] at kH
  rw [cK, hS] at kK
  have ta : a.cycleType = {3} := by decide +kernel
  have tb : b.cycleType = {4} := by decide +kernel
  have base : ∀ z, z ∈ H ↔ z 3 = 3 ∧ sign z = 1 := by
    intro z
    rw [mem_zpowers_iff 3 a3]
    revert z
    decide +kernel
  have mH : ∀ g y, y ∈ conj g H ↔ y (g 3) = g 3 ∧ sign y = 1 := by
    intro g y
    rw [mem_conj, base]
    have s : sign (g⁻¹ * y * g) = sign y := by
      rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
    rw [s, mul_apply, mul_apply, inv_eq_iff_eq, eq_comm (a := y (g 3)), eq_comm (a := g 3)]
  have own : ∀ x g : Perm (Fin 4), g * x * g⁻¹ ∈ conj g (Subgroup.zpowers x) := by
    intro x g
    rw [conj_zpowers]
    exact Subgroup.mem_zpowers _
  have sq : ∀ z ∈ cls b, z * z ≠ 1 := by
    rintro _ ⟨g, rfl⟩
    revert g
    decide +kernel
  have two : ∀ z ∈ K, z ∈ cls b → z = b ∨ z = b⁻¹ := by
    intro z hz hc
    have := sq z hc
    rw [mem_zpowers_iff 4 b4] at hz
    obtain ⟨k, rfl⟩ := hz
    revert this
    clear hc
    revert k
    decide
  have back : ∀ g z : Perm (Fin 4), z ∈ cls b → g⁻¹ * z * g ∈ cls b := by
    rintro g _ ⟨k, rfl⟩
    exact ⟨g⁻¹ * k, by group⟩
  have inv_cls : b⁻¹ ∈ cls b := ⟨c[0, 2], by decide⟩
  refine ⟨⟨ca, cH, cb, cK⟩, hS, ⟨?_, by omega, ?_, by omega⟩, ⟨by omega, mH, ?_, ?_⟩,
    ⟨by omega, ?_, ?_⟩, by decide⟩
  · ext y
    rw [mem_cls_perm, ta]
    rfl
  · ext y
    rw [mem_cls_perm, tb]
    rfl
  · intro g k
    constructor
    · intro h
      have h1 := own a g
      change _ ∈ conj g H at h1
      rw [h, mH] at h1
      have h2 : a (g⁻¹ (k 3)) = g⁻¹ (k 3) := by
        rw [eq_comm, inv_eq_iff_eq]
        exact h1.1.symm
      have h3 : ∀ i, a i = i → i = 3 := by decide
      have := h3 _ h2
      rw [inv_eq_iff_eq] at this
      exact this.symm
    · intro h
      ext y
      rw [mH, mH, h]
  · rintro _ ⟨g, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, own a g⟩
  · rintro _ ⟨g, rfl⟩
    refine ⟨g * b * g⁻¹, ?_, ?_⟩
    · intro h
      exact sq _ ⟨g, rfl⟩ (mul_eq_one_iff_eq_inv.2 h)
    · ext z
      constructor
      · rintro ⟨h1, h2⟩
        have e : z = g * (g⁻¹ * z * g) * g⁻¹ := by group
        rcases two _ (mem_conj.1 h1) (back g z h2) with h | h
        · left
          rw [e, h]
        · right
          rw [e, h]
          change _ = _
          group
      · rintro (rfl | h)
        · exact ⟨own b g, g, rfl⟩
        · have h : z = (g * b * g⁻¹)⁻¹ := h
          refine ⟨h ▸ Subgroup.inv_mem _ (own b g), ?_⟩
          obtain ⟨k, hk⟩ := inv_cls
          exact ⟨g * k, by rw [h, mul_inv_rev, mul_inv_rev, hk]; group⟩
  · rintro _ ⟨g, rfl⟩
    refine ⟨conj g K, ⟨⟨g, rfl⟩, own b g⟩, ?_⟩
    rintro _ ⟨⟨k, rfl⟩, h⟩
    have h' := two _ (mem_conj.1 h) (back k _ ⟨g, rfl⟩)
    have h1 : k⁻¹ * g * b * (k⁻¹ * g)⁻¹ ∈ K := by
      have e : k⁻¹ * g * b * (k⁻¹ * g)⁻¹ = k⁻¹ * (g * b * g⁻¹) * k := by group
      rw [e]
      exact mem_conj.1 h
    have h2 := congrArg (conj k) ((conj_zpowers_eq _ b).2 h1)
    rw [conj_conj, mul_inv_cancel_left] at h2
    exact h2.symm

/-! ### How much is covered -/

/-- The powers of `(1 2 3)` in `A₄`. -/
def three : alternatingGroup (Fin 4) := ⟨c[0, 1, 2], mem_alternatingGroup.2 (by decide)⟩

/-- Drill `dev.grp.actions.orbit-counting.conjugates/size-of-the-union`. All conjugates of `H`
together have `4`, `9` and `10` elements for `(1 2)` in `S₃`, `(1 2 3)` in `A₄` and `(1 2 3 4)` in
`S₄`. There are `3`, `4` and `3` conjugates, with `2`, `3` and `4` elements, and any two different ones
have only `e` in common. The index of `H` is `3`, `4` and `6`. In every finite group the number is at
most `|G| - [G : H] + 1`; this is `4`, `9` and `19`. -/
theorem size_of_the_union :
    let H₁ := Subgroup.zpowers (c[0, 1] : Perm (Fin 3))
    let H₂ := Subgroup.zpowers three
    let H₃ := Subgroup.zpowers (c[0, 1, 2, 3] : Perm (Fin 4))
    ((together H₁).ncard = 4 ∧ (together H₂).ncard = 9 ∧ (together H₃).ncard = 10) ∧
    ((conjugates H₁).ncard = 3 ∧ (conjugates H₂).ncard = 4 ∧ (conjugates H₃).ncard = 3) ∧
    (Nat.card H₁ = 2 ∧ Nat.card H₂ = 3 ∧ Nat.card H₃ = 4) ∧
    ((∀ L ∈ conjugates H₁, ∀ M ∈ conjugates H₁, L ≠ M → L ⊓ M = ⊥) ∧
      (∀ L ∈ conjugates H₂, ∀ M ∈ conjugates H₂, L ≠ M → L ⊓ M = ⊥) ∧
      (∀ L ∈ conjugates H₃, ∀ M ∈ conjugates H₃, L ≠ M → L ⊓ M = ⊥)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
      (together H).ncard ≤ Nat.card G - H.index + 1) ∧
    (H₁.index = 3 ∧ H₂.index = 4 ∧ H₃.index = 6) ∧
    (Nat.card (Perm (Fin 3)) - H₁.index + 1 = 4 ∧
      Nat.card (alternatingGroup (Fin 4)) - H₂.index + 1 = 9 ∧
      Nat.card (Perm (Fin 4)) - H₃.index + 1 = 19) := by
  intro H₁ H₂ H₃
  have p1 : (c[0, 1] : Perm (Fin 3)) ^ 2 = 1 := by decide
  have p2 : three ^ 3 = 1 := by decide
  have p3 : (c[0, 1, 2, 3] : Perm (Fin 4)) ^ 4 = 1 := by decide
  have g1 : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have g2 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have g3 : Nat.card (Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have k1 : (keeping H₁).ncard = 2 := count _
    (fun g => ∃ k : Fin 2, g * c[0, 1] * g⁻¹ = c[0, 1] ^ (k : ℕ)) _
    (fun g => (conj_zpowers_eq g _).trans (mem_zpowers_iff 2 p1 _)) (by decide +kernel)
  have k2 : (keeping H₂).ncard = 3 := count _
    (fun g => ∃ k : Fin 3, g * three * g⁻¹ = three ^ (k : ℕ)) _
    (fun g => (conj_zpowers_eq g _).trans (mem_zpowers_iff 3 p2 _)) (by decide +kernel)
  have k3 : (keeping H₃).ncard = 8 := count _
    (fun g => ∃ k : Fin 4, g * c[0, 1, 2, 3] * g⁻¹ = c[0, 1, 2, 3] ^ (k : ℕ)) _
    (fun g => (conj_zpowers_eq g _).trans (mem_zpowers_iff 4 p3 _)) (by decide +kernel)
  have m1 := conjugates_mul_keeping H₁
  have m2 := conjugates_mul_keeping H₂
  have m3 := conjugates_mul_keeping H₃
  rw [k1, g1] at m1
  rw [k2, g2] at m2
  rw [k3, g3] at m3
  have o1 : Nat.card H₁ = 2 := count (H₁ : Set (Perm (Fin 3)))
    (fun y => ∃ k : Fin 2, y = c[0, 1] ^ (k : ℕ)) 2 (mem_zpowers_iff 2 p1) (by decide +kernel)
  have o2 : Nat.card H₂ = 3 := count (H₂ : Set (alternatingGroup (Fin 4)))
    (fun y => ∃ k : Fin 3, y = three ^ (k : ℕ)) 3 (mem_zpowers_iff 3 p2) (by decide +kernel)
  have o3 : Nat.card H₃ = 4 := count (H₃ : Set (Perm (Fin 4)))
    (fun y => ∃ k : Fin 4, y = c[0, 1, 2, 3] ^ (k : ℕ)) 4 (mem_zpowers_iff 4 p3)
    (by decide +kernel)
  have i1 := H₁.card_mul_index
  have i2 := H₂.card_mul_index
  have i3 := H₃.card_mul_index
  rw [o1, g1] at i1
  rw [o2, g2] at i2
  rw [o3, g3] at i3
  refine ⟨⟨?_, ?_, ?_⟩, ⟨by omega, by omega, by omega⟩, ⟨o1, o2, o3⟩,
    ⟨pairwise fun g => ?_, pairwise fun g => ?_, pairwise fun g => ?_⟩, ?_,
    ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
  · exact count _ _ _ (mem_together_zpowers 2 p1) (by decide +kernel)
  · exact count _ _ _ (mem_together_zpowers 3 p2) (by decide +kernel)
  · exact count _ _ _ (mem_together_zpowers 4 p3) (by decide +kernel)
  · simp only [H₁, conj_zpowers_eq, mem_conj, mem_zpowers_iff 2 p1]
    revert g
    decide +kernel
  · simp only [H₂, conj_zpowers_eq, mem_conj, mem_zpowers_iff 3 p2]
    revert g
    decide +kernel
  · simp only [H₃, conj_zpowers_eq, mem_conj, mem_zpowers_iff 4 p3]
    revert g
    decide +kernel
  · intro G _ _ H
    have := together_le H
    have : H.index ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos H.index_dvd_card
    omega

/-- Drill `dev.grp.actions.orbit-counting.conjugates/two-subgroups`. It can happen: in `S₃` the
subgroups `H = {e, (1 2 3), (1 3 2)}` and `K = {e, (1 2)}` are not the whole group, every
transposition is conjugate to `(1 2)`, and every element is conjugate to an element of `H` or of `K`.
The conjugates of a single proper subgroup never fill a finite group. -/
theorem two_subgroups :
    (∃ H K : Subgroup (Perm (Fin 3)), H ≠ ⊤ ∧ K ≠ ⊤ ∧
      (H : Set (Perm (Fin 3))) = {1, c[0, 1, 2], c[0, 2, 1]} ∧
      (K : Set (Perm (Fin 3))) = {1, c[0, 1]} ∧
      ∀ x, (∃ h ∈ H, x ∈ cls h) ∨ ∃ k ∈ K, x ∈ cls k) ∧
    (∀ y : Perm (Fin 3), y.IsSwap → y ∈ cls (c[0, 1] : Perm (Fin 3))) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G), H ≠ ⊤ →
      ¬ ∀ x, ∃ h ∈ H, x ∈ cls h) := by
  have p1 : (c[0, 1, 2] : Perm (Fin 3)) ^ 3 = 1 := by decide
  have p2 : (c[0, 1] : Perm (Fin 3)) ^ 2 = 1 := by decide
  have eH : ∀ y, y ∈ Subgroup.zpowers (c[0, 1, 2] : Perm (Fin 3)) ↔
      y = 1 ∨ y = c[0, 1, 2] ∨ y = c[0, 2, 1] := by
    intro y
    rw [mem_zpowers_iff 3 p1]
    revert y
    decide
  have eK : ∀ y, y ∈ Subgroup.zpowers (c[0, 1] : Perm (Fin 3)) ↔ y = 1 ∨ y = c[0, 1] := by
    intro y
    rw [mem_zpowers_iff 2 p2]
    revert y
    decide
  refine ⟨⟨Subgroup.zpowers c[0, 1, 2], Subgroup.zpowers c[0, 1], fun h => ?_, fun h => ?_,
    Set.ext eH, Set.ext eK, ?_⟩, ?_, ?_⟩
  · have := (eH c[0, 1]).1 (h ▸ Subgroup.mem_top _)
    revert this
    decide
  · have := (eK c[0, 1, 2]).1 (h ▸ Subgroup.mem_top _)
    revert this
    decide
  · intro x
    simp only [eH, eK, cls, Set.mem_ofPred_eq]
    revert x
    decide +kernel
  · change ∀ y : Perm (Fin 3), (∃ i j, i ≠ j ∧ y = swap i j) → ∃ g : Perm (Fin 3), _
    decide +kernel
  · intro G _ _ H hH h
    obtain ⟨x, hx⟩ := outside H hH
    obtain ⟨k, hk, g, rfl⟩ := h x
    exact hx ⟨_, ⟨g, rfl⟩, mem_conj.2 (by simpa [mul_assoc] using hk)⟩

/-! ### Is there an element that moves every point? -/

/-- A finite group that acts transitively on at least two points has an element that moves all. -/
theorem moves_finite {G X : Type*} [Group G] [Finite G] [MulAction G X] [IsPretransitive G X]
    [Nontrivial X] : ∃ g : G, ∀ x : X, g • x ≠ x := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨k, hk⟩ := exists_smul_eq G x y
  obtain ⟨g, hg⟩ := outside (stabilizer G x) (by
    intro h
    have : k ∈ stabilizer G x := h ▸ Subgroup.mem_top k
    exact hxy ((mem_stabilizer_iff.1 this).symm.trans hk))
  refine ⟨g, fun z hz => hg ?_⟩
  obtain ⟨l, rfl⟩ := exists_smul_eq G x z
  refine ⟨_, ⟨l, rfl⟩, mem_conj.2 ?_⟩
  rw [mem_stabilizer_iff, mul_smul, mul_smul, hz, inv_smul_smul]

/-- The permutations of the points that occur form a group that is still transitive. -/
theorem range_transitive {G X : Type*} [Group G] [MulAction G X] [IsPretransitive G X] :
    IsPretransitive (toPermHom G X).range X :=
  ⟨fun x y => by
    obtain ⟨g, hg⟩ := exists_smul_eq G x y
    exact ⟨⟨_, g, rfl⟩, hg⟩⟩

/-- The same for every group, if the number of points is finite. -/
theorem moves {G X : Type*} [Group G] [MulAction G X] [IsPretransitive G X] [Finite X]
    [Nontrivial X] : ∃ g : G, ∀ x : X, g • x ≠ x := by
  have := range_transitive (G := G) (X := X)
  obtain ⟨⟨_, g, rfl⟩, hg⟩ := moves_finite (G := (toPermHom G X).range) (X := X)
  exact ⟨g, hg⟩

/-- The group `{e, a, b, c}` in which every square is `e`. -/
abbrev Four := Multiplicative (ZMod 2 × ZMod 2)

/-- Three pairs of points: `(i, 0)` and `(i, 1)` for `i = 0, 1, 2`. -/
abbrev Pairs := Fin 3 × ZMod 2

/-- With `a = (1, 0)`, `b = (0, 1)`, `c = (1, 1)`: which pairs `(u, v)` exchanges. The first pair is
exchanged if `v = 1`, the second if `u = 1`, the third if `u + v = 1`. -/
def turn (g : Four) : Fin 3 → ZMod 2 :=
  ![g.toAdd.2, g.toAdd.1, g.toAdd.1 + g.toAdd.2]

instance pairsAction : MulAction Four Pairs where
  smul g p := (p.1, p.2 + turn g p.1)
  one_smul := by
    change ∀ p : Pairs, (p.1, p.2 + turn 1 p.1) = p
    decide
  mul_smul := by
    change ∀ (g h : Four) (p : Pairs), (p.1, p.2 + turn (g * h) p.1) =
      (p.1, p.2 + turn h p.1 + turn g p.1)
    decide

theorem pairs_smul (g : Four) (p : Pairs) : g • p = (p.1, p.2 + turn g p.1) := rfl

/-- `S₁₀ × ℤ` acts on ten points through `S₁₀`. -/
instance tenAction : MulAction (Perm (Fin 10) × Multiplicative ℤ) (Fin 10) :=
  MulAction.compHom _ (MonoidHom.fst (Perm (Fin 10)) (Multiplicative ℤ))

/-- Drill `dev.grp.actions.orbit-counting.conjugates/sure-to-move-every-point`.
Options 0 and 2: every group, finite or infinite, that acts transitively on ten points has an element
that moves all of them.
Option 1: on a single point no element does.
Option 3: `{e, a, b, c}` acts on three pairs of points so that each pair is an orbit and each element
leaves some pair as it is; `a` exchanges the points in the second and third pair, `b` in the first and
third, `c` in the first and second.
The explanation: if a finite group acts transitively on ten points, the numbers of fixed points add up
to `|G|`, so their average is `1`, and `e` fixes ten. For any group the permutations of the ten points that
occur form a finite group that is still transitive. There is an infinite group that acts transitively
on ten points. -/
theorem sure_to_move_every_point :
    ((∀ (G X : Type*) [Group G] [Finite G] [MulAction G X] [IsPretransitive G X],
        Nat.card X = 10 → ∃ g : G, ∀ x : X, g • x ≠ x) ∧
      (∀ (G X : Type*) [Group G] [MulAction G X],
        Nat.card X = 1 → ¬ ∃ g : G, ∀ x : X, g • x ≠ x) ∧
      (∀ (G X : Type*) [Group G] [Infinite G] [MulAction G X] [IsPretransitive G X],
        Nat.card X = 10 → ∃ g : G, ∀ x : X, g • x ≠ x) ∧
      ((∀ p : Pairs, 2 ≤ (orbit Four p).ncard) ∧ ¬ ∃ g : Four, ∀ p : Pairs, g • p ≠ p)) ∧
    ((∀ g : Four, g * g = 1) ∧ Nat.card Four = 4 ∧
      (∀ p : Pairs, orbit Four p = {q | q.1 = p.1}) ∧
      (∀ g : Four, ∃ i, ∀ s, g • ((i, s) : Pairs) = (i, s)) ∧
      let a : Four := .ofAdd (1, 0)
      let b : Four := .ofAdd (0, 1)
      let c : Four := .ofAdd (1, 1)
      (∀ i s, a • ((i, s) : Pairs) = if i = 0 then (i, s) else (i, s + 1)) ∧
      (∀ i s, b • ((i, s) : Pairs) = if i = 1 then (i, s) else (i, s + 1)) ∧
      (∀ i s, c • ((i, s) : Pairs) = if i = 2 then (i, s) else (i, s + 1))) ∧
    (∀ (G X : Type*) [Group G] [Fintype G] [MulAction G X] [IsPretransitive G X],
      Nat.card X = 10 → ∑ g : G, (fixedBy X g).ncard = Nat.card G ∧
        (fixedBy X (1 : G)).ncard = 10) ∧
    (∀ (G X : Type*) [Group G] [MulAction G X] [IsPretransitive G X], Nat.card X = 10 →
      Finite (toPermHom G X).range ∧ IsPretransitive (toPermHom G X).range X) ∧
    (Infinite (Perm (Fin 10) × Multiplicative ℤ) ∧
      IsPretransitive (Perm (Fin 10) × Multiplicative ℤ) (Fin 10)) := by
  have orb : ∀ p : Pairs, orbit Four p = {q | q.1 = p.1} := by
    intro p
    ext q
    change (∃ g : Four, (p.1, p.2 + turn g p.1) = q) ↔ q.1 = p.1
    revert p q
    decide
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨by decide, ?_, orb, by decide, by decide, by decide, by decide⟩,
    ?_, ?_, ?_, ?_⟩
  · intro G X _ _ _ _ h
    have := Nat.finite_of_card_ne_zero (α := X) (by omega)
    have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    exact moves
  · rintro G X _ _ h ⟨g, hg⟩
    obtain ⟨_, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 h
    exact hg x (Subsingleton.elim _ _)
  · intro G X _ _ _ _ h
    have := Nat.finite_of_card_ne_zero (α := X) (by omega)
    have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    exact moves
  · intro p
    rw [orb, count _ (fun q : Pairs => q.1 = p.1) 2 (fun _ => Iff.rfl)]
    revert p
    decide
  · decide
  · rw [Nat.card_eq_fintype_card]
    decide
  · intro G X _ _ _ _ h
    classical
    have := Nat.finite_of_card_ne_zero (α := X) (by omega)
    have : Nonempty X := (Nat.card_pos_iff.1 (by omega)).1
    have := Fintype.ofFinite X
    constructor
    · have b := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
      have u : Fintype.card (orbitRel.Quotient G X) = 1 := by
        have := (pretransitive_iff_subsingleton_quotient G X).1 inferInstance
        have : Nonempty (orbitRel.Quotient G X) := ⟨Quotient.mk'' (Classical.arbitrary X)⟩
        rw [← Nat.card_eq_fintype_card]
        exact Nat.card_unique
      rw [u, one_mul] at b
      rw [Nat.card_eq_fintype_card, ← b]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    · rw [← h, ← Set.ncard_univ]
      congr 1
      ext x
      simp
  · intro G X _ _ _ h
    have := Nat.finite_of_card_ne_zero (α := X) (by omega)
    exact ⟨inferInstance, range_transitive⟩
  · infer_instance
  · exact ⟨fun x y => ⟨(swap x y, 1), swap_apply_left x y⟩⟩

end Arche.Drills.Items.Conjugates
