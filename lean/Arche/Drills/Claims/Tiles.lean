import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace Arche.Drills.Claims.Tiles

open Pointwise

/-!
Certificate for the claim `tiles` of `docs/proposals/mastery/claims.yaml`.

`S + T = ℤ/12` is a tiling when each element is `s + t` in exactly one way, that is, when the
translates of `S` by the elements of `T` cover the group without overlap. The search is kept small
in this way: the translates by `t` and `t'` do not meet exactly when `t' - t` is not a difference of
two elements of `S`, so the elements of `T` are chosen one after another under this condition.

After it come certificates for the solution of the assignment: the tiling of `ℤ/72` in which neither
set has a period (`seventy_two`), what a period says about a set (`union_of_cosets`), and the two ways
to say that sets tile (`shifts_tile`).
-/

/-- The translates `t + S`, for `t` in `T`, cover `ℤ/12`, and no two of them overlap. -/
def Tiling (S T : Finset (ZMod 12)) : Prop :=
  (∀ z, ∃ t ∈ T, z ∈ t +ᵥ S) ∧ ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Disjoint (t +ᵥ S) (t' +ᵥ S)

/-- `d` is no difference of two elements of `{0, x, y}`. -/
def apart (x y d : ZMod 12) : Bool :=
  d != 0 && d != x && d != y && d != -x && d != -y && d != x - y && d != y - x

/-- `{0, b, c, d}` is carried onto itself by some `t ≠ 0`. -/
def periodic (b c d : ZMod 12) : Bool :=
  ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (ZMod 12)).any fun t => [0, b, c, d].all fun u =>
    u + t == 0 || u + t == b || u + t == c || u + t == d

/-- The search: `0, x, y` leave different remainders modulo 3, and `T` or `S` has a period. -/
theorem search : ∀ x y : ZMod 12, x ≠ 0 → y ≠ 0 → x ≠ y →
    ∀ b, apart x y b = true → ∀ c, apart x y c = true → apart x y (c - b) = true →
    ∀ d, apart x y d = true → apart x y (d - b) = true → apart x y (d - c) = true →
    (x.val % 3 ≠ 0 ∧ y.val % 3 ≠ 0 ∧ x.val % 3 ≠ y.val % 3) ∧
      (periodic b c d = true ∨ (x = 4 ∧ y = 8 ∨ x = 8 ∧ y = 4)) := by
  decide +kernel

/-- Two different translates in a tiling differ by no difference of elements of `S`. -/
theorem apart_of_tiling {x y : ZMod 12} {T : Finset (ZMod 12)} (h : Tiling {0, x, y} T)
    {t t' : ZMod 12} (ht : t ∈ T) (ht' : t' ∈ T) (ne : t ≠ t') : apart x y (t' - t) = true := by
  have dis := h.2 t ht t' ht' ne
  have no (s s' : ZMod 12) (hs : s ∈ ({0, x, y} : Finset (ZMod 12)))
      (hs' : s' ∈ ({0, x, y} : Finset (ZMod 12))) : t' - t ≠ s - s' := by
    intro e
    have same : t + s = t' + s' := by
      rw [show t' = t + (s - s') by rw [← e]; abel]
      abel
    refine Finset.disjoint_left.1 dis (Finset.vadd_mem_vadd_finset (a := t) hs) ?_
    rw [vadd_eq_add, same]
    exact Finset.vadd_mem_vadd_finset (a := t') hs'
  have m0 : (0 : ZMod 12) ∈ ({0, x, y} : Finset (ZMod 12)) := by simp
  have mx : x ∈ ({0, x, y} : Finset (ZMod 12)) := by simp
  have my : y ∈ ({0, x, y} : Finset (ZMod 12)) := by simp
  have h0 := no 0 0 m0 m0
  have h1 := no x 0 mx m0
  have h2 := no y 0 my m0
  have h3 := no 0 x m0 mx
  have h4 := no 0 y m0 my
  have h5 := no x y mx my
  have h6 := no y x my mx
  rw [sub_zero] at h0 h1 h2
  rw [zero_sub] at h3 h4
  simp only [apart, Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

/-- In a tiling by a set with three elements, `T` has four. -/
theorem four {S T : Finset (ZMod 12)} (three : S.card = 3) (h : Tiling S T) : T.card = 4 := by
  have all : T.biUnion (fun t => t +ᵥ S) = Finset.univ := by
    ext z
    simp only [Finset.mem_univ, iff_true]
    exact Finset.mem_biUnion.2 (h.1 z)
  have := Finset.card_biUnion (s := T) (t := fun t => t +ᵥ S) h.2
  rw [all, Finset.card_univ, ZMod.card] at this
  rw [Finset.sum_congr rfl fun t _ => (Finset.card_vadd_finset t S).trans three,
    Finset.sum_const, smul_eq_mul] at this
  omega

/-- A set with three elements that contains `0`, written out. -/
theorem written {S : Finset (ZMod 12)} (three : S.card = 3) (zero : (0 : ZMod 12) ∈ S) :
    ∃ x y : ZMod 12, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ S = {0, x, y} := by
  have : (S.erase 0).card = 2 := by rw [Finset.card_erase_of_mem zero, three]
  obtain ⟨x, y, ne, e⟩ := Finset.card_eq_two.1 this
  have hx : x ∈ S.erase 0 := by rw [e]; simp
  have hy : y ∈ S.erase 0 := by rw [e]; simp
  exact ⟨x, y, Finset.ne_of_mem_erase hx, Finset.ne_of_mem_erase hy, ne, by
    rw [← e, Finset.insert_erase zero]⟩

/-- What the search says about any tiling by `{0, x, y}`. -/
theorem result {x y : ZMod 12} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) {T : Finset (ZMod 12)}
    (h : Tiling {0, x, y} T) :
    (x.val % 3 ≠ 0 ∧ y.val % 3 ≠ 0 ∧ x.val % 3 ≠ y.val % 3) ∧
      ((∃ t : ZMod 12, t ≠ 0 ∧ t +ᵥ T = T) ∨
        ∃ t : ZMod 12, t ≠ 0 ∧ t +ᵥ ({0, x, y} : Finset (ZMod 12)) = {0, x, y}) := by
  have card : T.card = 4 := four (Finset.card_eq_three.2 ⟨0, x, y, hx.symm, hy.symm, hxy, rfl⟩) h
  obtain ⟨a, ha⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨b, c, d, hbc, hbd, hcd, e⟩ := Finset.card_eq_three.1
    (show (T.erase a).card = 3 by rw [Finset.card_erase_of_mem ha, card])
  have hb : b ∈ T.erase a := by rw [e]; simp
  have hc : c ∈ T.erase a := by rw [e]; simp
  have hd : d ∈ T.erase a := by rw [e]; simp
  have eT : T = {a, b, c, d} := by rw [← e, Finset.insert_erase ha]
  rw [Finset.mem_erase] at hb hc hd
  have ap {t t' : ZMod 12} (ht : t ∈ T) (ht' : t' ∈ T) (ne : t ≠ t') :
      apart x y (t' - a - (t - a)) = true := by
    rw [sub_sub_sub_cancel_right]
    exact apart_of_tiling h ht ht' ne
  obtain ⟨mod, per⟩ := search x y hx hy hxy (b - a) (apart_of_tiling h ha hb.2 hb.1.symm)
    (c - a) (apart_of_tiling h ha hc.2 hc.1.symm) (ap hb.2 hc.2 hbc)
    (d - a) (apart_of_tiling h ha hd.2 hd.1.symm) (ap hb.2 hd.2 hbd) (ap hc.2 hd.2 hcd)
  refine ⟨mod, per.imp (fun p => ?_) fun p => ⟨4, by decide, ?_⟩⟩
  · obtain ⟨t, ht, all⟩ := List.any_eq_true.1 p
    have ht : t ≠ 0 := (by decide :
      ∀ t ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (ZMod 12)), t ≠ 0) t ht
    simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at all
    refine ⟨t, ht, Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by simp)⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_vadd_finset.1 hz
    have mem : u - a ∈ [0, b - a, c - a, d - a] := by
      rw [eT] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> simp
    have move {v : ZMod 12} (hv : v ∈ T) (e : u - a + t = v - a) : t +ᵥ u ∈ T := by
      have : t +ᵥ u = v := by
        rw [vadd_eq_add, ← sub_left_inj (a := a), ← e]
        abel
      rwa [this]
    rcases all _ mem with ((e | e) | e) | e
    · exact move ha (e.trans (sub_self a).symm)
    · exact move hb.2 e
    · exact move hc.2 e
    · exact move hd.2 e
  · rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Three remainders modulo 3 are enough: then `T = {0, 3, 6, 9}` will do. -/
theorem enough : ∀ x y : ZMod 12, x.val % 3 ≠ 0 → y.val % 3 ≠ 0 → x.val % 3 ≠ y.val % 3 →
    (∀ z, ∃ t ∈ ({0, 3, 6, 9} : Finset (ZMod 12)), z ∈ t +ᵥ ({0, x, y} : Finset (ZMod 12))) ∧
    ∀ t ∈ ({0, 3, 6, 9} : Finset (ZMod 12)), ∀ t' ∈ ({0, 3, 6, 9} : Finset (ZMod 12)), t ≠ t' →
      Disjoint (t +ᵥ ({0, x, y} : Finset (ZMod 12))) (t' +ᵥ ({0, x, y} : Finset (ZMod 12))) := by
  decide +kernel

/-- The sets `{0, x, y}` whose elements leave three different remainders modulo 3. -/
def list : Finset (Finset (ZMod 12)) :=
  ((Finset.univ : Finset (ZMod 12 × ZMod 12)).filter fun p =>
    p.1.val % 3 ≠ 0 ∧ p.2.val % 3 ≠ 0 ∧ p.1.val % 3 ≠ p.2.val % 3).image fun p => {0, p.1, p.2}

/-- The claim `tiles`. The first part says besides which the 16 sets are: those whose elements leave
the remainders 0, 1, 2 modulo 3. -/
theorem certificate :
    (∀ x y : ZMod 12, x ≠ 0 → y ≠ 0 → x ≠ y →
      ((∃ T, T.card = 4 ∧ Tiling {0, x, y} T) ↔
        x.val % 3 ≠ 0 ∧ y.val % 3 ≠ 0 ∧ x.val % 3 ≠ y.val % 3)) ∧
    {S : Finset (ZMod 12) | S.card = 3 ∧ 0 ∈ S ∧ ∃ T, T.card = 4 ∧ Tiling S T}.ncard = 16 ∧
    (∃ T, T.card = 4 ∧ Tiling {0, 1, 2} T) ∧ (¬ ∃ T, Tiling {0, 1, 3} T) ∧
    ∀ S T : Finset (ZMod 12), S.card = 3 → 0 ∈ S → Tiling S T → T.card = 4 ∧
      ((∃ t : ZMod 12, t ≠ 0 ∧ t +ᵥ T = T) ∨ ∃ t : ZMod 12, t ≠ 0 ∧ t +ᵥ S = S) := by
  have iff (x y : ZMod 12) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
      (∃ T, T.card = 4 ∧ Tiling {0, x, y} T) ↔
        x.val % 3 ≠ 0 ∧ y.val % 3 ≠ 0 ∧ x.val % 3 ≠ y.val % 3 :=
    ⟨fun ⟨_, _, h⟩ => (result hx hy hxy h).1,
      fun ⟨h, h', h''⟩ => ⟨{0, 3, 6, 9}, by decide, enough x y h h' h''⟩⟩
  refine ⟨iff, ?_, (iff 1 2 (by decide) (by decide) (by decide)).2 (by decide), ?_, ?_⟩
  · have : {S : Finset (ZMod 12) | S.card = 3 ∧ 0 ∈ S ∧ ∃ T, T.card = 4 ∧ Tiling S T} = list := by
      ext S
      simp only [Set.mem_ofPred_eq, list, Finset.coe_image, Set.mem_image, Finset.coe_filter,
        Finset.mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨three, zero, tiles⟩
        obtain ⟨x, y, hx, hy, hxy, rfl⟩ := written three zero
        exact ⟨x, y, (iff x y hx hy hxy).1 tiles, rfl⟩
      · rintro ⟨x, y, h, rfl⟩
        have hx : x ≠ 0 := by rintro rfl; exact h.1 rfl
        have hy : y ≠ 0 := by rintro rfl; exact h.2.1 rfl
        have hxy : x ≠ y := by rintro rfl; exact h.2.2 rfl
        exact ⟨Finset.card_eq_three.2 ⟨0, x, y, hx.symm, hy.symm, hxy, rfl⟩, by simp,
          (iff x y hx hy hxy).2 h⟩
    rw [this, Set.ncard_coe_finset]
    decide +kernel
  · rintro ⟨T, h⟩
    exact absurd (result (by decide) (by decide) (by decide) h).1 (by decide)
  · intro S T three zero h
    refine ⟨four three h, ?_⟩
    obtain ⟨x, y, hx, hy, hxy, rfl⟩ := written three zero
    exact (result hx hy hxy h).2

/-- A set with 6 elements in `ℤ/72`. -/
def S72 : Finset (ZMod 72) := {0, 8, 16, 18, 26, 34}

/-- A set with 12 elements in `ℤ/72`. -/
def T72 : Finset (ZMod 72) := {0, 1, 5, 24, 25, 29, 30, 36, 49, 53, 60, 66}

theorem seventy_two_sums : ∀ z : ZMod 72,
    ((S72 ×ˢ T72).filter fun p => p.1 + p.2 = z).card = 1 := by
  decide +kernel

/-- The remark on `72`: every element of `ℤ/72` is `s + t` in exactly one way, and neither set is
carried onto itself by any `x ≠ 0`. -/
theorem seventy_two :
    (∀ z : ZMod 72, ∃! p : ZMod 72 × ZMod 72, p.1 ∈ S72 ∧ p.2 ∈ T72 ∧ p.1 + p.2 = z) ∧
    ∀ x : ZMod 72, x ≠ 0 → x +ᵥ S72 ≠ S72 ∧ x +ᵥ T72 ≠ T72 := by
  refine ⟨fun z => ?_, by decide +kernel⟩
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (seventy_two_sums z)
  have mem (q : ZMod 72 × ZMod 72) : (q.1 ∈ S72 ∧ q.2 ∈ T72 ∧ q.1 + q.2 = z) ↔ q = p := by
    rw [← Finset.mem_singleton (a := p), ← hp, Finset.mem_filter, Finset.mem_product, and_assoc]
  exact ⟨p, (mem p).2 rfl, fun q hq => (mem q).1 hq⟩

/-- `tT = T` exactly when `T` is a union of right cosets of the subgroup of all powers of `t`, namely
of the cosets of its own elements. In a commutative group these are the left cosets too. -/
theorem union_of_cosets (G : Type*) [Group G] (T : Set G) (t : G) :
    (t • T = T ↔ T = ⋃ g ∈ T, (fun h => h * g) '' (Subgroup.zpowers t : Set G)) ∧
    ((∀ a b : G, a * b = b * a) → t • T = T →
      T = ⋃ g ∈ T, g • (Subgroup.zpowers t : Set G)) := by
  have main : t • T = T ↔ T = ⋃ g ∈ T, (fun h => h * g) '' (Subgroup.zpowers t : Set G) := by
    constructor
    · intro e
      have all : Subgroup.zpowers t ≤ MulAction.stabilizer G T := by
        rw [Subgroup.zpowers_le]
        exact e
      refine Set.Subset.antisymm (fun g hg => ?_) (Set.iUnion₂_subset fun g hg => ?_)
      · exact Set.mem_iUnion₂.2 ⟨g, hg, 1, Subgroup.one_mem _, one_mul g⟩
      · rintro _ ⟨h, hh, rfl⟩
        have stays : h • T = T := all hh
        have : h • g ∈ h • T := Set.smul_mem_smul_set hg
        rwa [stays] at this
    · intro e
      have closed (h : G) (hh : h ∈ Subgroup.zpowers t) (x : G) (hx : x ∈ T) : h * x ∈ T := by
        rw [e]
        exact Set.mem_iUnion₂.2 ⟨x, hx, h, hh, rfl⟩
      have ht := Subgroup.mem_zpowers t
      refine Set.Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact closed t ht x hx
      · exact ⟨t⁻¹ * x, closed _ (Subgroup.inv_mem _ ht) x hx, mul_inv_cancel_left t x⟩
  refine ⟨main, fun comm e => ?_⟩
  have same (g : G) : g • (Subgroup.zpowers t : Set G) =
      (fun h => h * g) '' (Subgroup.zpowers t : Set G) :=
    Set.image_congr fun h _ => comm g h
  simp only [same]
  exact main.1 e

/-- The translates `t + S`, for `t` in `T`, cover the group, and those for different `t` do not
meet. -/
def Shifts {G : Type*} [AddCommGroup G] (S T : Set G) : Prop :=
  (∀ z, ∃ t ∈ T, z ∈ t +ᵥ S) ∧ ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Disjoint (t +ᵥ S) (t' +ᵥ S)

/-- Every element is `s + t` in exactly one way exactly when the translates of `S` by `T` cover the
group without overlap. Then neither set is empty, and the translates of `T` by `S` do so too. No
hypothesis that `S` is not empty is needed: without elements in `S` both sides are false. -/
theorem shifts_tile (G : Type*) [AddCommGroup G] (S T : Set G) :
    (Function.Bijective (fun p : S × T => (p.1 : G) + p.2) ↔ Shifts S T) ∧
    (Shifts S T → S.Nonempty ∧ T.Nonempty) ∧ (Shifts S T ↔ Shifts T S) := by
  have main (S T : Set G) :
      Function.Bijective (fun p : S × T => (p.1 : G) + p.2) ↔ Shifts S T := by
    constructor
    · rintro ⟨inj, onto⟩
      refine ⟨fun z => ?_, fun t ht t' ht' ne => Set.disjoint_left.2 ?_⟩
      · obtain ⟨⟨s, t⟩, e⟩ := onto z
        exact ⟨t, t.2, s, s.2, (add_comm _ _).trans e⟩
      · rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', e⟩
        have e : t' + s' = t + s := e
        have := @inj (⟨s', hs'⟩, ⟨t', ht'⟩) (⟨s, hs⟩, ⟨t, ht⟩)
          (show s' + t' = s + t by rw [add_comm s', e, add_comm])
        exact ne (congrArg (fun p : S × T => (p.2 : G)) this).symm
    · rintro ⟨cover, dis⟩
      refine ⟨?_, fun z => ?_⟩
      · rintro ⟨s, t⟩ ⟨s', t'⟩ e
        have e : (s : G) + t = s' + t' := e
        have ht : t = t' := by
          by_contra ne
          refine Set.disjoint_left.1 (dis t t.2 t' t'.2 fun h => ne (Subtype.ext h))
            ⟨s, s.2, rfl⟩ ⟨s', s'.2, ?_⟩
          show (t' : G) + s' = t + s
          rw [add_comm (t' : G), ← e, add_comm]
        subst ht
        exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
      · obtain ⟨t, ht, s, hs, e⟩ := cover z
        exact ⟨(⟨s, hs⟩, ⟨t, ht⟩), (add_comm _ _).trans e⟩
  have swap (S T : Set G) (h : Shifts S T) : Shifts T S := by
    rw [← main] at h ⊢
    have : (fun p : T × S => (p.1 : G) + p.2) =
        (fun p : S × T => (p.1 : G) + p.2) ∘ Equiv.prodComm T S :=
      funext fun p => add_comm _ _
    rw [this]
    exact h.comp (Equiv.prodComm T S).bijective
  refine ⟨main S T, fun h => ?_, swap S T, swap T S⟩
  obtain ⟨t, ht, s, hs, -⟩ := h.1 0
  exact ⟨⟨s, hs⟩, ⟨t, ht⟩⟩

end Arche.Drills.Claims.Tiles
