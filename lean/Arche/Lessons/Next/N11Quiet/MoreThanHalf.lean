import Arche.Lessons.Next.N11Quiet.TwoCommutators
import Mathlib.GroupTheory.Nilpotent

/-!
# More than half of all pairs commute

Finite groups in which more than half of the ordered pairs commute. The proof shows that no element
has three conjugates or more, and then that all commutators other than `1` are equal. The theorem on
groups with two commutators gives the rest.
-/

namespace Arche.Lessons.Next.N11Quiet.MoreThanHalf

open Subgroup CosetCount TwoCommutators
open scoped commutatorElement

variable {G : Type*} [Group G]

/-! ### Steps 1 and 2: no element has three conjugates -/

section Count

variable [Finite G] [Fintype (G ⧸ center G)] [DecidableEq (G ⧸ center G)]

omit [Fintype (G ⧸ center G)] [DecidableEq (G ⧸ center G)] in
theorem M_pos (q : G ⧸ center G) : 0 < M q := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  exact m_pos x

/-- The set `T` of the cosets with `m ≥ 3`. -/
noncomputable def T (G : Type*) [Group G] [Fintype (G ⧸ center G)] : Finset (G ⧸ center G) :=
  Finset.univ.filter fun q => 3 ≤ M q

omit [Finite G] [DecidableEq (G ⧸ center G)] in
theorem mem_T {q : G ⧸ center G} : q ∈ T G ↔ 3 ≤ M q := by simp [T]

/-- The estimate of the sum: the centre gives `1`, a coset in `T` at most `1 / 3`, and every other
coset at most `1 / 2`. -/
theorem estimate : ((center G).index : ℚ) * commProb G ≤
    ((center G).index + 1) / 2 - (T G).card / 6 := by
  have b (q : G ⧸ center G) : 1 / (M q : ℚ) ≤
      1 / 2 + (if q = 1 then 1 / 2 else 0) - if q ∈ T G then 1 / 6 else 0 := by
    by_cases h1 : q = 1
    · have := M_eq_one.2 h1
      rw [ite_eq_left h1, ite_eq_right (by rw [mem_T]; omega), this]; norm_num
    · have h1' := mt M_eq_one.1 h1
      have := M_pos q
      rw [ite_eq_right h1]
      split_ifs with hT
      · have : 1 / (M q : ℚ) ≤ 1 / 3 :=
          one_div_le_one_div_of_le three_pos (by exact_mod_cast mem_T.1 hT)
        linarith
      · have : 1 / (M q : ℚ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le two_pos (by exact_mod_cast (by omega : 2 ≤ M q))
        linarith
  rw [index_mul_commProb]
  refine (Finset.sum_le_sum fun q _ => b q).trans (le_of_eq ?_)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' _ _ _,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, ← index_eq_card, ite_eq_left (Finset.mem_univ _)]
  simp only [nsmul_eq_mul]
  ring

/-- Step 1: `t ≤ 2`. -/
theorem card_T (hd : 1 / 2 < commProb G) : (T G).card ≤ 2 := by
  have e := estimate (G := G)
  have n0 : (0 : ℚ) < (center G).index :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero index_ne_zero_of_finite)
  have : ((T G).card : ℚ) < 3 := by nlinarith
  exact Nat.lt_succ_iff.1 (by exact_mod_cast this)

omit [Fintype (G ⧸ center G)] [DecidableEq (G ⧸ center G)] in
/-- For `u ∉ Z` the index `n = [C(u) : Z] m(u)` is at least `2 m(u)`, since `C(u)` contains `u` and
is larger than `Z`. -/
theorem two_mul_le {u : G} (hu : 3 ≤ m u) : 2 * m u ≤ (center G).index := by
  have e := relIndex_mul_index (center_le_centralizer ({u} : Set G))
  have h0 : (center G).relIndex (centralizer {u}) ≠ 0 := fun h => by
    rw [h, zero_mul] at e; exact index_ne_zero_of_finite e.symm
  have h1 : (center G).relIndex (centralizer {u}) ≠ 1 := fun h => by
    have := relIndex_eq_one.1 h (mem_centralizer_singleton_iff.2 rfl : u ∈ centralizer {u})
    have := m_eq_one.2 this
    omega
  rw [← e]
  exact Nat.mul_le_mul_right _ (by omega : 2 ≤ _)

/-- A good coset `xZ`: neither `xZ` nor `x⁻¹uZ` is `Z` or lies in `T`. -/
def Good (u x : G) : Prop := m x = 2 ∧ m (x⁻¹ * u) = 2

/-- The cosets that are not good lie in `T` or are `uy⁻¹` with `y ∈ T`. -/
theorem good {u : G} (hu : (u : G ⧸ center G) ∈ T G) {x : G}
    (h : (x : G ⧸ center G) ∉ T G ∪ (T G).image fun y => (u : G ⧸ center G) * y⁻¹) : Good u x := by
  rw [Finset.mem_union, not_or, Finset.mem_image] at h
  obtain ⟨h1, h2⟩ := h
  have a1 : m x ≠ 1 := fun e => h2 ⟨u, hu, by
    rw [mul_inv_cancel, eq_comm, QuotientGroup.eq_one_iff]; exact m_eq_one.1 e⟩
  have a2 : ((x⁻¹ * u : G) : G ⧸ center G) ∉ T G := fun e => h2 ⟨_, e, by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]; group⟩
  have a3 : m (x⁻¹ * u) ≠ 1 := fun e => h1 (by
    rwa [QuotientGroup.eq.2 (m_eq_one.1 e)])
  rw [mem_T, M_mk] at h1 a2
  have := m_pos x
  have := m_pos (x⁻¹ * u)
  exact ⟨by omega, by omega⟩

omit [Finite G] [Fintype (G ⧸ center G)] [DecidableEq (G ⧸ center G)] in
/-- For a good coset `D = C(x) ∩ C(y)` with `y = x⁻¹u` has index `2` or `4` and lies in `C(u)`. So
`m(u)` divides `4`, and if `m(u) = 4`, then `C(u) = D` and `u` commutes with `x`. -/
theorem of_good {u x : G} (h : Good u x) : m u ∣ 4 ∧ (m u = 4 → u * x = x * u) := by
  obtain ⟨hx, hy⟩ := h
  let D := centralizer {x} ⊓ centralizer {x⁻¹ * u}
  have hD : D.index ∣ 4 := by
    have := normal_of_index_eq_two hy
    have e : D.relIndex (centralizer {x}) * m x = D.index := relIndex_mul_index inf_le_left
    rw [inf_relIndex_left] at e
    rw [← e, hx]
    exact mul_dvd_mul_right (hy ▸ relIndex_dvd_index_of_normal _ _ : _ ∣ 2) 2
  have hDu : D ≤ centralizer {u} := fun g hg => by
    have h1 : Commute g x := mem_centralizer_singleton_iff.1 hg.1
    have h2 : Commute g (x⁻¹ * u) := mem_centralizer_singleton_iff.1 hg.2
    have := h1.mul_right h2
    rw [mul_inv_cancel_left] at this
    exact mem_centralizer_singleton_iff.2 this
  refine ⟨(index_dvd_of_le hDu).trans hD, fun h4 => ?_⟩
  have e : D.relIndex (centralizer {u}) * m u = D.index := relIndex_mul_index hDu
  rw [h4] at e
  have : D.relIndex (centralizer {u}) = 1 :=
    Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_right (by norm_num : 0 < 4) (by rw [e, one_mul]; exact hD))
  exact mem_centralizer_singleton_iff.1
    (relIndex_eq_one.1 this (mem_centralizer_singleton_iff.2 rfl : u ∈ centralizer {u})).1

/-- At most `2t ≤ 4` cosets are not good. -/
theorem card_bad (hd : 1 / 2 < commProb G) (u : G) :
    (T G ∪ (T G).image fun y => (u : G ⧸ center G) * y⁻¹).card ≤ 4 := by
  have h1 := Finset.card_union_le (T G) ((T G).image fun y => (u : G ⧸ center G) * y⁻¹)
  have h2 := Finset.card_image_le (s := T G) (f := fun y => (u : G ⧸ center G) * y⁻¹)
  have := card_T hd
  omega

omit [Finite G] [Fintype (G ⧸ center G)] [DecidableEq (G ⧸ center G)] in
/-- `C(u)` contains exactly `n / m(u)` of the `n` cosets of the centre. -/
theorem card_cosets (u : G) :
    Nat.card ((centralizer {u}).map (QuotientGroup.mk' (center G))) * m u = (center G).index := by
  have i : ((centralizer {u}).map (QuotientGroup.mk' (center G))).index = m u :=
    index_map_eq _ (QuotientGroup.mk'_surjective _)
      (by rw [QuotientGroup.ker_mk']; exact center_le_centralizer _)
  rw [← i, card_mul_index, ← index_eq_card]

/-- Step 2: `t = 0`. -/
theorem T_empty (hd : 1 / 2 < commProb G) : T G = ∅ := by
  classical
  by_contra ne
  obtain ⟨q, hu⟩ := Finset.ne_empty_iff_nonempty.1 ne
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  have hu3 : 3 ≤ m u := mem_T.1 hu
  have big := two_mul_le hu3
  have bad := card_bad hd u
  -- `n ≥ 6`, so there is a good coset, and `m(u) = 4`
  obtain ⟨q, hq⟩ : ∃ q, q ∉ T G ∪ (T G).image fun y => (u : G ⧸ center G) * y⁻¹ := by
    by_contra! H
    rw [Finset.eq_univ_iff_forall.2 H, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← index_eq_card] at bad
    omega
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have h4 : m u = 4 := by
    have := (of_good (good hu hq)).1
    have := Nat.le_of_dvd (by norm_num) this
    interval_cases m u
    · omega
    · rfl
  -- every good coset lies in `C(u)`, so `C(u)` contains at least `n - 4` cosets
  let K := (centralizer {u}).map (QuotientGroup.mk' (center G))
  have cover : (Finset.univ : Finset (G ⧸ center G)) ⊆
      (T G ∪ (T G).image fun y => (u : G ⧸ center G) * y⁻¹) ∪
        (Finset.univ.filter fun q => q ∈ K) := fun q _ => by
    by_cases hq : q ∈ T G ∪ (T G).image fun y => (u : G ⧸ center G) * y⁻¹
    · exact Finset.mem_union_left _ hq
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_map.2
        ⟨g, mem_centralizer_singleton_iff.2 ((of_good (good hu hq)).2 h4).symm, rfl⟩⟩)
  have most := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have cK : (Finset.univ.filter fun q => q ∈ K).card = Nat.card K := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← index_eq_card, cK] at most
  -- but it contains exactly `n / 4` of them, and `n ≥ 8`
  have quarter : Nat.card K * m u = (center G).index := card_cosets u
  rw [h4] at big quarter
  omega

end Count

/-- Steps 1 and 2 together: `m x = 2` for every `x` outside the centre. -/
theorem m_eq_two [Finite G] (hd : 1 / 2 < commProb G) {x : G} (hx : x ∉ center G) : m x = 2 := by
  classical
  have := Fintype.ofFinite (G ⧸ center G)
  have h : (x : G ⧸ center G) ∉ T G := by rw [T_empty hd]; exact Finset.notMem_empty _
  rw [mem_T, M_mk] at h
  have := m_pos x
  have := mt m_eq_one.1 hx
  omega

/-! ### Step 3: the derived subgroup -/

section Two

variable (H : ∀ x : G, x ∉ center G → m x = 2)
include H

/-- `C(x)` has index at most `2`, so it contains `G'`. As this holds for all `x`, `G' ≤ Z`. -/
theorem derived_le : commutator G ≤ center G := by
  refine commutator_le.2 fun a _ b _ => mem_center_iff.2 fun x => ?_
  refine (mem_centralizer_singleton_iff.1 (?_ : ⁅a, b⁆ ∈ centralizer {x})).symm
  by_cases hx : x ∈ center G
  · rw [centralizer_eq_top_iff_subset.2 (Set.singleton_subset_iff.2 hx)]; exact mem_top _
  · have i : (centralizer {x}).index = 2 := H x hx
    rw [commutatorElement_def]
    simp only [mul_mem_iff_of_index_two i, inv_mem_iff]
    tauto

theorem c_central (a b : G) : c a b ∈ center G :=
  c_eq a b ▸ derived_le H (commutator_mem_commutator (mem_top _) (mem_top _))

/-- `[x, g]` takes, beside `1`, only one value: `m(x) ≤ 2`. -/
theorem value {x g h : G} (hg : c x g ≠ 1) (hh : c x h ≠ 1) : c x g = c x h := by
  have hx : x ∉ center G := fun hx => hg (c_eq_one.2 (by
    rw [centralizer_eq_top_iff_subset.2 (Set.singleton_subset_iff.2 hx)]; exact mem_top _))
  rw [Ne, c_eq_one] at hg hh
  have k : g * h⁻¹ ∈ centralizer {x} := by
    rw [mul_mem_iff_of_index_two (H x hx), inv_mem_iff]; tauto
  have k := mem_centralizer_singleton_iff.1 k
  have : g⁻¹ * x * g = h⁻¹ * x * h := by
    calc g⁻¹ * x * g = g⁻¹ * (x * (g * h⁻¹)) * h := by group
      _ = _ := by rw [← k]; group
  rw [c, c, this]

/-- `t_x² = 1`, since `[x, g²] = [x, g]²` is again one of the two values. -/
theorem c_sq (x g : G) : c x g ^ 2 = 1 := by
  by_contra h
  have h1 : c x g ≠ 1 := fun e => h (by rw [e, one_pow])
  have e : c x (g * g) = c x g ^ 2 := by rw [c_mul_right (c_central H), sq]
  have := value H (e ▸ h : c x (g * g) ≠ 1) h1
  rw [e, sq, mul_eq_left] at this
  exact h1 this

/-- The first case: `C(x) ≠ C(y)`. -/
theorem same_of_ne {x y g k : G} (hx : c x g ≠ 1) (hy : c y k ≠ 1)
    (ne : centralizer {x} ≠ centralizer {y}) : c x g = c y k := by
  have out {a b : G} (h : c a b ≠ 1) : (centralizer {a}).index = 2 := H a fun ha => h (c_eq_one.2
    (by rw [centralizer_eq_top_iff_subset.2 (Set.singleton_subset_iff.2 ha)]; exact mem_top _))
  have ix := out hx
  have iy := out hy
  -- neither subgroup contains the other, since both have index `2`
  have no {A B : Subgroup G} (hA : A.index = 2) (hB : B.index = 2) (h : A ≠ B) :
      ∃ a ∈ A, a ∉ B := by
    by_contra! le
    have e := relIndex_mul_index (show A ≤ B from le)
    rw [hA, hB] at e
    exact h (le_antisymm le (relIndex_eq_one.1 (by omega)))
  obtain ⟨h, h1, h2⟩ := no ix iy ne
  obtain ⟨l, l1, l2⟩ := no iy ix ne.symm
  have e1 : c (x * y) h = c y h := by rw [c_mul_left (c_central H), c_eq_one.2 h1, one_mul]
  have e2 : c (x * y) l = c x l := by rw [c_mul_left (c_central H), c_eq_one.2 l1, mul_one]
  have n1 : c y h ≠ 1 := mt c_eq_one.1 h2
  have n2 : c x l ≠ 1 := mt c_eq_one.1 l2
  calc c x g = c x l := value H hx n2
    _ = c (x * y) l := e2.symm
    _ = c (x * y) h := value H (e2 ▸ n2) (e1 ▸ n1)
    _ = c y h := e1
    _ = c y k := value H n1 hy

/-- `t_x` is the same for all `x` outside the centre. -/
theorem same {x y g k : G} (hx : c x g ≠ 1) (hy : c y k ≠ 1) : c x g = c y k := by
  by_cases e : centralizer {x} = centralizer {y}
  · -- compare both with `w = g`, which lies outside `C(x)`
    have hw : g ∉ centralizer {x} := mt c_eq_one.2 hx
    have hw' : c g x ≠ 1 := fun h => hw (mem_centralizer_singleton_iff.2
      (mem_centralizer_singleton_iff.1 (c_eq_one.1 h)).symm)
    have ne : centralizer {x} ≠ centralizer {g} := fun h =>
      hw (h ▸ (mem_centralizer_singleton_iff.2 rfl : g ∈ centralizer {g}))
    exact (same_of_ne H hx hw' ne).trans (same_of_ne H hy hw' (e ▸ ne)).symm
  · exact same_of_ne H hx hy e

/-- `G' = {1, t}` has two elements if `G` is not commutative. -/
theorem card_derived (nab : center G ≠ ⊤) : Nat.card (commutator G) = 2 := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ center G := by
    by_contra! h; exact nab ((eq_top_iff' _).2 h)
  obtain ⟨g, hg⟩ : ∃ g, c x g ≠ 1 := by
    by_contra! h
    exact hx (mem_center_iff.2 fun g => mem_centralizer_singleton_iff.1 (c_eq_one.1 (h g)))
  have e : commutator G = zpowers (c x g) := by
    refine le_antisymm (commutator_le.2 fun a _ b _ => ?_) (zpowers_le.2 ?_)
    · have : ⁅a, b⁆ = c a⁻¹ b⁻¹ := by rw [c_eq, inv_inv, inv_inv]
      rw [this]
      by_cases h : c a⁻¹ b⁻¹ = 1
      · rw [h]; exact one_mem _
      · rw [same H h hg]; exact mem_zpowers _
    · rw [c_eq]; exact commutator_mem_commutator (mem_top _) (mem_top _)
  rw [e, Nat.card_zpowers]
  exact orderOf_eq_prime (c_sq H x g) hg

/-! ### Step 4: the class -/

/-- The class of `G` is at most `2`. -/
theorem class_le : ∃ _ : Group.IsNilpotent G, Group.nilpotencyClass G ≤ 2 := by
  have h : upperCentralSeries G 2 = ⊤ := by
    refine (eq_top_iff' _).2 fun x => mem_upperCentralSeries_succ_iff.2 fun y => ?_
    rw [upperCentralSeries_one]
    exact derived_le H (commutator_mem_commutator (mem_top _) (mem_top _))
  have i : Group.IsNilpotent G := ⟨2, h⟩
  exact ⟨i, upperCentralSeries_eq_top_iff_nilpotencyClass_le.1 h⟩

end Two

/-! ### Step 5: the symmetric group on three letters -/

theorem s3_classes : Nat.card (ConjClasses (Equiv.Perm (Fin 3))) = 3 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem s3_share : commProb (Equiv.Perm (Fin 3)) = 1 / 2 := by
  rw [commProb_def', s3_classes, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

theorem s3_not_nilpotent : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := fun _ =>
  Group.IsNilpotent.center_ne_bot (Equiv.Perm (Fin 3)) ((eq_bot_iff_forall _).2 fun x hx =>
    (by decide : ∀ x : Equiv.Perm (Fin 3), (∀ g, g * x = x * g) → x = 1) x (mem_center_iff.1 hx))

/-- Certifies `grp.quiet.more-than-half.proof`. Here `commProb G` is the number of pairs `(x, y)`
with `xy = yx`, divided by `|G|²`. -/
theorem more_than_half :
    (∀ (G : Type*) [Group G] [Finite G], 1 / 2 < commProb G →
      Nat.card (commutator G) ≤ 2 ∧
      (commProb G = 1 ∨
        ∃ s, 1 ≤ s ∧ commProb G = 1 / 2 * (1 + 1 / 4 ^ s) ∧ (center G).index = 4 ^ s) ∧
      ∃ _ : Group.IsNilpotent G, Group.nilpotencyClass G ≤ 2) ∧
    -- each of the numbers occurs
    (∃ (P : Type) (_ : Group P), Finite P ∧ commProb P = 1) ∧
    (∀ s, 1 ≤ s → ∃ (P : Type) (_ : Group P), Finite P ∧
      commProb P = 1 / 2 * (1 + 1 / 4 ^ s) ∧ (center P).index = 4 ^ s) ∧
    -- the bound is sharp
    commProb (Equiv.Perm (Fin 3)) = 1 / 2 ∧ ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
  refine ⟨fun G _ _ hd => ?_, ⟨Unit, inferInstance, inferInstance, commProb_eq_one⟩,
    fun s hs => ⟨E s, inferInstance, inferInstance, ?_⟩, s3_share, s3_not_nilpotent⟩
  swap
  · -- the groups of triples
    obtain ⟨-, -, i, d⟩ := two_commutators.{0}.2.2.1 s hs
    exact ⟨d, i⟩
  have H : ∀ x : G, x ∉ center G → m x = 2 := fun x hx => m_eq_two hd hx
  by_cases ab : center G = ⊤
  · have comm : IsMulCommutative G :=
      ⟨⟨fun a b => (mem_center_iff.1 (ab ▸ mem_top b : b ∈ center G) a)⟩⟩
    have bot : commutator G = ⊥ := le_bot_iff.1 (commutator_le.2 fun a _ b _ =>
      mem_bot.2 (commutatorElement_eq_one_iff_mul_comm.2 (comm.is_comm.comm a b)))
    exact ⟨by rw [bot, card_bot]; norm_num, Or.inl commProb_eq_one, class_le H⟩
  · have two := card_derived H ab
    obtain ⟨s, hs, hn, d⟩ := two_commutators.1 G two
    exact ⟨two.le, Or.inr ⟨s, hs, d, hn⟩, class_le H⟩

end Arche.Lessons.Next.N11Quiet.MoreThanHalf
