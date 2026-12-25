import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Logic.Equiv.Nat
import Mathlib.Tactic
import Arche.Lessons.First.W2Sequences.Sections

set_option autoImplicit false

namespace Arche.Drills.Items.TwoSmallClocks

/-!
Certificates for the drills of `library/drills/dev.mod.sequences.sections.two-small-clocks.yaml`.

`ShortExact f g` says that `f` is injective, that the kernel of `g` is the image of `f`, and that `g`
is surjective. `IsSection g s` says that the linear map `s` satisfies `g(s(c)) = c` for all `c`.
Commutative groups are modules over `ℤ`, and additive maps are the linear ones.
-/

open Function
open Arche.Lessons.First.W2Sequences.Coprime (f g f_coe g_coe exact_sequence section_iff number_iff
  multiples multiples_coe)
open Arche.Lessons.First.W2Sequences.Sections (ShortExact IsSection free_section)

/-! ### Find the way back -/

/-- Drill `dev.mod.sequences.sections.two-small-clocks/the-hour-over-one`. In each row exactly one
hour `b` of the clock with `N` hours satisfies `nb = 0` and leaves the remainder `1` modulo `n`: `10`,
`6` and `5`. The hours with `nb = 0` are the multiples of `5`, of `3` and of `5`. -/
theorem the_hour_over_one :
    ((∀ b : ZMod 15, 3 * b = 0 ∧ b.val % 3 = 1 ↔ b = 10) ∧
      (∀ b : ZMod 15, 5 * b = 0 ∧ b.val % 5 = 1 ↔ b = 6) ∧
      (∀ b : ZMod 20, 4 * b = 0 ∧ b.val % 4 = 1 ↔ b = 5)) ∧
    ((∀ b : ZMod 15, 3 * b = 0 ↔ 5 ∣ b.val) ∧ (∀ b : ZMod 15, 3 * b = 0 ↔ b = 0 ∨ b = 5 ∨ b = 10) ∧
      (∀ b : ZMod 15, 5 * b = 0 ↔ 3 ∣ b.val) ∧ ∀ b : ZMod 20, 4 * b = 0 ↔ 5 ∣ b.val) := by
  decide

/-- The map `s` respects addition, and the two entries of `s(c)` add up to `c`. -/
def WayBack (s : ℤ → ℤ × ℤ) : Prop :=
  (∀ a b, s (a + b) = s a + s b) ∧ ∀ c, (s c).1 + (s c).2 = c

/-- Drill `dev.mod.sequences.sections.two-small-clocks/sections-of-the-sum`. Options 0, 1 and 3
respect addition and are ways back. For `(c, c)` the sum is `2c`, which is not `c` for `c = 1`. For
`(c - 1, 1)` the sum is `c`, but `0` goes to `(-1, 1)`, and the map does not respect addition. -/
theorem sections_of_the_sum :
    (WayBack (fun c => (c, 0)) ∧ WayBack (fun c => (0, c)) ∧ ¬ WayBack (fun c => (c, c)) ∧
      WayBack (fun c => (3 * c, -2 * c)) ∧ ¬ WayBack (fun c => (c - 1, 1))) ∧
    ((∀ c : ℤ, c + c = 2 * c) ∧ (2 * 1 : ℤ) ≠ 1) ∧
    ((∀ c : ℤ, (c - 1) + 1 = c) ∧ ((0 : ℤ) - 1, (1 : ℤ)) = (-1, 1) ∧
      ¬ ∀ a b : ℤ, ((a + b - 1, 1) : ℤ × ℤ) = (a - 1, 1) + (b - 1, 1)) := by
  have h : ¬ ∀ a b : ℤ, ((a + b - 1, 1) : ℤ × ℤ) = (a - 1, 1) + (b - 1, 1) :=
    fun h => absurd (h 0 0) (by decide)
  refine ⟨⟨⟨fun a b => ?_, fun c => ?_⟩, ⟨fun a b => ?_, fun c => ?_⟩, fun k => ?_,
    ⟨fun a b => ?_, fun c => ?_⟩, fun k => h k.1⟩, ⟨fun c => by ring, by decide⟩,
    fun c => by ring, by decide, h⟩
  · simp
  · simp
  · simp
  · simp
  · exact absurd (k.2 1) (by decide)
  · simp only [Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> ring
  · change 3 * c + -2 * c = c; ring

/-! ### Does it come apart? -/

/-- One can choose one hour from each class of the clock with `mn` hours, a class for each remainder
modulo `n`, so that the sum of any two chosen hours, equal or not, is a chosen hour. `T` is the set
of the chosen hours, and `g m n` is the remainder modulo `n`. -/
def CanChoose (m n : ℕ) : Prop :=
  ∃ T : Set (ZMod (m * n)), (∀ r : ZMod n, ∃! t, t ∈ T ∧ g m n t = r) ∧
    ∀ a ∈ T, ∀ b ∈ T, a + b ∈ T

/-- Such a choice is the same as a section, and it exists exactly if `m` and `n` have no common factor
except `1`. -/
theorem canChoose_iff (m n : ℕ) (hn : 0 < n) : CanChoose m n ↔ Nat.gcd m n = 1 := by
  rw [← number_iff, ← section_iff m n hn]
  constructor
  · rintro ⟨T, h1, h2⟩
    choose t ht uniq using h1
    have add (x y : ZMod n) : t (x + y) = t x + t y :=
      (uniq (x + y) _ ⟨h2 _ (ht x).1 _ (ht y).1, by rw [map_add, (ht x).2, (ht y).2]⟩).symm
    exact ⟨(AddMonoidHom.mk' t add).toIntLinearMap, LinearMap.ext fun r => (ht r).2⟩
  · rintro ⟨s, hs⟩
    have hs' (r : ZMod n) : g m n (s r) = r := LinearMap.congr_fun hs r
    refine ⟨Set.range s, fun r => ⟨s r, ⟨⟨r, rfl⟩, hs' r⟩, ?_⟩, ?_⟩
    · rintro _ ⟨⟨c, rfl⟩, h⟩
      rw [hs'] at h
      rw [h]
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨a + b, map_add s a b⟩

/-- Drill `dev.mod.sequences.sections.two-small-clocks/which-clocks-split`. The choice is possible in
options 0, 2 and 4 and impossible in options 1 and 3, and in general it is possible exactly when `m`
and `n` have no common factor except `1`. For `m = 3`, `n = 5` the hours `0, 6, 12, 3, 9` do it: they
are the multiples of `6`. For `m = 1` each class has only one hour. In options 1 and 3 no hour `b`
over `1` satisfies `nb = 0`. -/
theorem which_clocks_split :
    (CanChoose 3 5 ∧ ¬ CanChoose 4 6 ∧ CanChoose 8 9 ∧ ¬ CanChoose 2 2 ∧ CanChoose 1 7) ∧
    -- `g m n` is the remainder modulo `n`, and the class of `0` consists of the multiples of `n`
    (∀ m n : ℕ, ∀ b : ℤ, g m n (b : ZMod (m * n)) = (b : ZMod n)) ∧
    (∀ m n : ℕ, 0 < n → ∀ b, g m n b = 0 ↔ ∃ a : ℤ, b = ((n * a : ℤ) : ZMod (m * n))) ∧
    (∀ m n : ℕ, 0 < m → 0 < n → (CanChoose m n ↔ Nat.gcd m n = 1)) ∧
    -- the multiples of `6` among fifteen hours, one over each of `0, 1, 2, 3, 4`
    ((g 3 5 0 = 0 ∧ g 3 5 6 = 1 ∧ g 3 5 12 = 2 ∧ g 3 5 3 = 3 ∧ g 3 5 9 = 4) ∧
      (∀ t : ZMod (3 * 5), (∃ k, t = 6 * k) ↔ t ∈ ({0, 6, 12, 3, 9} : Finset (ZMod (3 * 5)))) ∧
      ∀ a ∈ ({0, 6, 12, 3, 9} : Finset (ZMod (3 * 5))),
        ∀ b ∈ ({0, 6, 12, 3, 9} : Finset (ZMod (3 * 5))),
          a + b ∈ ({0, 6, 12, 3, 9} : Finset (ZMod (3 * 5)))) ∧
    (∀ n : ℕ, 0 < n → Bijective (g 1 n)) ∧
    (¬ (∃ b, g 4 6 b = 1 ∧ 6 * b = 0) ∧ ¬ ∃ b, g 2 2 b = 1 ∧ 2 * b = 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, g_coe, fun m n hn b => ?_, fun m n _ hn => canChoose_iff m n hn,
    ⟨by decide, by decide, by decide⟩, fun n hn => ?_, by decide, by decide⟩
  · rw [canChoose_iff _ _ (by decide)]; decide
  · rw [canChoose_iff _ _ (by decide)]; decide
  · rw [canChoose_iff _ _ (by decide)]; decide
  · rw [canChoose_iff _ _ (by decide)]; decide
  · rw [canChoose_iff _ _ (by decide)]; decide
  · rw [(exact_sequence m n hn).2.1 b]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
      exact ⟨a, f_coe m n a⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(a : ZMod m), f_coe m n a⟩
  · obtain ⟨-, ex, su⟩ := exact_sequence 1 n hn
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, su⟩
    obtain ⟨a, rfl⟩ := (ex x).1 hx
    rw [Subsingleton.elim a 0, map_zero]

/-- The group of all sequences of zeros and ones with only finitely many ones, added modulo `2` in
each place. -/
abbrev D : Type := ℕ →₀ ZMod 2

/-- The map `a ↦ (2a, 0)`. -/
noncomputable def double : ℤ →ₗ[ℤ] ℤ × D := LinearMap.inl ℤ ℤ D ∘ₗ LinearMap.mulLeft ℤ 2

/-- The map `(k, d) ↦ (k mod 2, d)`. -/
noncomputable def half : ℤ × D →ₗ[ℤ] ZMod 2 × D :=
  LinearMap.prodMap (Int.castAddHom (ZMod 2)).toIntLinearMap LinearMap.id

theorem double_apply (a : ℤ) : double a = (2 * a, 0) := rfl

theorem half_apply (k : ℤ) (d : D) : half (k, d) = ((k : ZMod 2), d) := rfl

/-- Move a sequence by one place and put `x` at the front. -/
noncomputable def shift : (ZMod 2 × D) ≃ₗ[ℤ] D :=
  (LinearEquiv.prodComm ℤ (ZMod 2) D).trans <|
    ((LinearEquiv.refl ℤ D).prodCongr
      (Finsupp.uniqueLinearEquiv ℤ (ZMod 2) PUnit.unit.{1}).symm).trans <|
      (Finsupp.sumFinsuppLEquivProdFinsupp ℤ).symm.trans
        (Finsupp.domLCongr Equiv.natEquivNatSumPUnit.symm)

theorem shift_zero (x : ZMod 2) (d : D) : shift (x, d) 0 = x := by
  simp [shift, Finsupp.domLCongr_apply, Equiv.natEquivNatSumPUnit]

theorem shift_succ (x : ZMod 2) (d : D) (n : ℕ) : shift (x, d) (n + 1) = d n := by
  simp [shift, Finsupp.domLCongr_apply, Equiv.natEquivNatSumPUnit]

theorem double_half : ShortExact double half := by
  refine ⟨fun a b h => ?_, ?_, ?_⟩
  · rw [double_apply, double_apply, Prod.mk.injEq] at h
    omega
  · rintro ⟨k, d⟩
    rw [half_apply, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨⟨a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, h⟩
      rw [double_apply, Prod.mk.injEq] at h
      exact ⟨⟨a, h.1.symm⟩, h.2.symm⟩
  · rintro ⟨x, d⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨(k, d), rfl⟩

theorem over_one_zero (b : ℤ × D) : half b = (1, 0) ↔ ∃ k : ℤ, Odd k ∧ b = (k, 0) := by
  obtain ⟨k, d⟩ := b
  rw [half_apply, Prod.mk.injEq, ZMod.intCast_eq_one_iff_odd]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨k, h, rfl⟩
  · rintro ⟨l, h, e⟩
    rw [Prod.mk.injEq] at e
    exact ⟨e.1 ▸ h, e.2⟩

theorem odd_not_zero (k : ℤ) (h : Odd k) : (2 : ℤ) • ((k, 0) : ℤ × D) ≠ 0 := by
  intro e
  have e1 : 2 * k = 0 := congrArg Prod.fst e
  rcases h with ⟨l, rfl⟩
  omega

theorem no_way_back : ¬ ∃ s, IsSection half s := by
  rintro ⟨s, hs⟩
  obtain ⟨k, hk, e⟩ := (over_one_zero (s (1, 0))).1 (LinearMap.congr_fun hs (1, 0))
  refine odd_not_zero k hk ?_
  rw [← e, ← map_smul, show (2 : ℤ) • ((1, 0) : ZMod 2 × D) = 0 from
    Prod.ext (by decide) (smul_zero _), map_zero]

/-- Drill `dev.mod.sequences.sections.two-small-clocks/isomorphic-and-yet`. No: there is a short exact
sequence whose middle is isomorphic to the pairs and which does not split. It is
`0 → ℤ → ℤ ⊕ D → ℤ/2 ⊕ D → 0` with `f(a) = (2a, 0)`. Moving every sequence by one place gives an
isomorphism from `ℤ/2 ⊕ D` to `D`. The class of `(1, 0)` contains exactly the elements `(k, 0)` with
`k` odd, and none of them gives `0` when doubled. -/
theorem isomorphic_and_yet :
    (¬ ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
        (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C), ShortExact f g → Nonempty (B ≃ₗ[ℤ] A × C) →
          ∃ s : C →ₗ[ℤ] B, ∀ c, g (s c) = c) ∧
    ((∀ a, double a = (2 * a, 0)) ∧ ShortExact double half ∧
      (∃ e : (ZMod 2 × D) ≃ₗ[ℤ] D, ∀ x d, e (x, d) 0 = x ∧ ∀ n, e (x, d) (n + 1) = d n) ∧
      Nonempty ((ℤ × D) ≃ₗ[ℤ] ℤ × (ZMod 2 × D)) ∧
      (∀ b, half b = half (1, 0) ↔ ∃ k : ℤ, Odd k ∧ b = (k, 0)) ∧
      (∀ k : ℤ, Odd k → ((k, 0) : ℤ × D) + (k, 0) ≠ 0) ∧
      ¬ ∃ s : ZMod 2 × D →ₗ[ℤ] ℤ × D, ∀ c, half (s c) = c) := by
  have iso : (ℤ × D) ≃ₗ[ℤ] ℤ × (ZMod 2 × D) := (LinearEquiv.refl ℤ ℤ).prodCongr shift.symm
  have no : ¬ ∃ s : ZMod 2 × D →ₗ[ℤ] ℤ × D, ∀ c, half (s c) = c :=
    fun ⟨s, hs⟩ => no_way_back ⟨s, LinearMap.ext hs⟩
  exact ⟨fun h => no (h _ _ _ double half double_half ⟨iso⟩), double_apply, double_half,
    ⟨shift, fun x d => ⟨shift_zero x d, shift_succ x d⟩⟩, ⟨iso⟩, over_one_zero,
    fun k hk => by rw [← two_zsmul]; exact odd_not_zero k hk, no⟩

/-! ### How many ways? -/

/-- The additive maps `s` with `g(s(c)) = c` for all `c`. -/
abbrev Ways {B C : Type*} [AddCommGroup B] [AddCommGroup C] (g : B →+ C) : Type _ :=
  {s : C →+ B // ∀ c, g (s c) = c}

/-- An additive map on `ℤ/n` is known from the element `x` to which `1` goes, and `x` can be any
element with `nx = 0`. -/
def atOne (n : ℕ) (M : Type*) [AddCommGroup M] : (ZMod n →+ M) ≃ {x : M // n • x = 0} where
  toFun s := ⟨s 1, by rw [← map_nsmul]; simp⟩
  invFun x := (multiples n x.1 (by rw [natCast_zsmul]; exact x.2)).toAddMonoidHom
  left_inv s := AddMonoidHom.ext fun z => by
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
    refine (multiples_coe n (s 1) (by rw [natCast_zsmul, ← map_nsmul]; simp) a).trans ?_
    rw [← map_zsmul, zsmul_eq_mul, mul_one]
  right_inv x := Subtype.ext <| by
    have h := multiples_coe n x.1 (by rw [natCast_zsmul]; exact x.2) 1
    rw [one_zsmul, Int.cast_one] at h
    exact h

/-- A way back over `ℤ/n` is known from an element `x` over `1` with `nx = 0`. -/
def waysAtOne {n : ℕ} {B : Type*} [AddCommGroup B] (g : B →+ ZMod n) :
    Ways g ≃ {x : {x : B // n • x = 0} // g x.1 = 1} :=
  (atOne n B).subtypeEquiv fun s => by
    refine ⟨fun h => h 1, fun h c => ?_⟩
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective c
    have e : ((a : ℤ) : ZMod n) = a • (1 : ZMod n) := by rw [zsmul_eq_mul, mul_one]
    rw [e, map_zsmul, map_zsmul]
    exact congrArg _ h

/-- If there is a way back, there are as many as additive maps from the target of `g` to the kernel. -/
theorem card_ways {B C : Type*} [AddCommGroup B] [AddCommGroup C] (g : B →+ C) (s : Ways g) :
    Nat.card (Ways g) = Nat.card (C →+ g.ker) := by
  refine Nat.card_congr
    { toFun := fun t => (t.1 - s.1).codRestrict g.ker fun c => by
        rw [AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, map_sub, t.2, s.2, sub_self]
      invFun := fun h => ⟨s.1 + g.ker.subtype.comp h, fun c => by
        have := (h c).2
        rw [AddMonoidHom.mem_ker] at this
        change g (s.1 c + (h c : B)) = c
        rw [map_add, s.2, this, add_zero]⟩
      left_inv := fun t => Subtype.ext <| AddMonoidHom.ext fun c => by
        change s.1 c + (t.1 c - s.1 c) = t.1 c
        abel
      right_inv := fun h => AddMonoidHom.ext fun c => Subtype.ext <| by
        change s.1 c + (h c : B) - s.1 c = (h c : B)
        abel }

/-- The remainder modulo `3` on the clock with twelve hours. -/
def rem3 : ZMod 12 →+ ZMod 3 := (ZMod.castHom (by norm_num : 3 ∣ 12) (ZMod 3)).toAddMonoidHom

/-- The map `(x, y) ↦ y`. -/
abbrev second (A C : Type) [AddCommGroup A] [AddCommGroup C] : A × C →+ C := AddMonoidHom.snd A C

/-- Drill `dev.mod.sequences.sections.two-small-clocks/count-the-sections`. The numbers are `2`, `3`,
`1` and `2`. In general, if there is a way back, the number is the number of additive maps from the
target of `g` to the kernel of `g`. There are `2` additive maps from `ℤ/2` to itself and `3` from
`ℤ/3` to itself. The kernel in the third row is `{0, 3, 6, 9}`, and only `0` maps `ℤ/3` to it. In the
last row `1` goes to `(0, 1)` or to `(2, 1)`, and both occur. -/
theorem count_the_sections :
    (Nat.card (Ways (second (ZMod 2) (ZMod 2))) = 2 ∧
      Nat.card (Ways (second (ZMod 3) (ZMod 3))) = 3 ∧ Nat.card (Ways rem3) = 1 ∧
      Nat.card (Ways (second (ZMod 4) (ZMod 2))) = 2) ∧
    (∀ (B C : Type*) [AddCommGroup B] [AddCommGroup C] (g : B →+ C), Nonempty (Ways g) →
      Nat.card (Ways g) = Nat.card (C →+ g.ker)) ∧
    (Nat.card (ZMod 2 →+ ZMod 2) = 2 ∧ Nat.card (ZMod 3 →+ ZMod 3) = 3) ∧
    ((∀ b : ℤ, rem3 (b : ZMod 12) = (b : ZMod 3)) ∧
      (∀ b, b ∈ rem3.ker ↔ b = 0 ∨ b = 3 ∨ b = 6 ∨ b = 9) ∧ ∀ h : ZMod 3 →+ rem3.ker, h = 0) ∧
    ∀ x, (∃ s : Ways (second (ZMod 4) (ZMod 2)), s.1 1 = x) ↔ x = (0, 1) ∨ x = (2, 1) := by
  have three : ∀ x : ZMod 12, rem3 x = 0 → 3 • x = 0 → x = 0 := by decide
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun B C _ _ g ⟨s⟩ => card_ways g s, ⟨?_, ?_⟩,
    ⟨fun b => map_intCast (ZMod.castHom (by norm_num : 3 ∣ 12) (ZMod 3)) b, fun b => ?_,
      fun h => ?_⟩, fun x => ?_⟩
  · rw [Nat.card_congr (waysAtOne _), Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_congr (waysAtOne _), Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_congr (waysAtOne _), Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_congr (waysAtOne _), Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_congr (atOne _ _), Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_congr (atOne _ _), Nat.card_eq_fintype_card]; decide
  · rw [AddMonoidHom.mem_ker]; revert b; decide
  · refine (atOne 3 _).injective (Subtype.ext (Subtype.ext ?_))
    have h1 : 3 • h 1 = 0 := (atOne 3 _ h).2
    exact three _ (h 1).2 (congrArg Subtype.val h1)
  · have key : ∀ x : ZMod 4 × ZMod 2, 2 • x = 0 ∧ x.2 = 1 ↔ x = (0, 1) ∨ x = (2, 1) := by decide
    rw [← key]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨(atOne 2 _ s.1).2, s.2 1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨(waysAtOne _).symm ⟨⟨x, h1⟩, h2⟩, ?_⟩
      exact congrArg (fun y => y.1.1)
        ((waysAtOne (second (ZMod 4) (ZMod 2))).apply_symm_apply ⟨⟨x, h1⟩, h2⟩)

universe u v

/-- Every short exact sequence `0 → A → B → C → 0` of commutative groups with `C` at the right end
splits. -/
def AlwaysSplits (C : Type) [AddCommGroup C] : Prop :=
  ∀ (A : Type u) (B : Type v) [AddCommGroup A] [AddCommGroup B] (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C),
    ShortExact f g → ∃ s : C →ₗ[ℤ] B, ∀ c, g (s c) = c

/-- If `C` has a basis, every such sequence splits. -/
theorem basis_splits {C : Type} [AddCommGroup C] {I : Type*} (c : Module.Basis I ℤ C) :
    AlwaysSplits.{u, v} C := fun _ _ _ _ _ _ e =>
  (free_section e.2.2 c).imp fun _ hs => LinearMap.congr_fun hs

/-- Multiplication by `2` on the integers. -/
def twice : ℤ →ₗ[ℤ] ℤ := LinearMap.mulLeft ℤ 2

/-- The remainder modulo `n` of an integer. -/
def residue (n : ℕ) : ℤ →ₗ[ℤ] ZMod n := (Int.castAddHom (ZMod n)).toIntLinearMap

/-- The map `a ↦ (0, 5a)` from the integers to the pairs. -/
def fiveLeft : ℤ →ₗ[ℤ] ℤ × ℤ := LinearMap.inr ℤ ℤ ℤ ∘ₗ LinearMap.mulLeft ℤ 5

/-- The map `(x, y) ↦ (x, y mod 5)`. -/
def fiveRight : ℤ × ℤ →ₗ[ℤ] ℤ × ZMod 5 := LinearMap.prodMap LinearMap.id (residue 5)

theorem twice_exact : ShortExact twice (residue 2) := by
  refine ⟨fun a b h => ?_, fun b => ?_, ZMod.intCast_surjective⟩
  · change 2 * a = 2 * b at h
    omega
  · change (b : ZMod 2) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

theorem five_exact : ShortExact fiveLeft fiveRight := by
  refine ⟨fun a b h => ?_, ?_, ?_⟩
  · have h1 : 5 * a = 5 * b := congrArg Prod.snd h
    omega
  · rintro ⟨x, y⟩
    change ((x, (y : ZMod 5)) : ℤ × ZMod 5) = 0 ↔ _
    rw [Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨rfl, a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, h⟩
      exact ⟨(congrArg Prod.fst h).symm, a, (congrArg Prod.snd h).symm⟩
  · rintro ⟨x, z⟩
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨(x, y), rfl⟩

theorem twice_no : ¬ ∃ s : ZMod 2 →ₗ[ℤ] ℤ, ∀ c, residue 2 (s c) = c := by
  rintro ⟨s, hs⟩
  have h : (2 : ℤ) • s 1 = 0 := by
    rw [← map_smul, show (2 : ℤ) • (1 : ZMod 2) = 0 by decide, map_zero]
  have h1 : s 1 = 0 := by rw [smul_eq_mul] at h; omega
  have h2 := hs 1
  rw [h1, map_zero] at h2
  exact absurd h2 (by decide)

theorem five_no : ¬ ∃ s : ℤ × ZMod 5 →ₗ[ℤ] ℤ × ℤ, ∀ c, fiveRight (s c) = c := by
  rintro ⟨s, hs⟩
  have h : (5 : ℤ) • s (0, 1) = 0 := by
    rw [← map_smul, show (5 : ℤ) • ((0, 1) : ℤ × ZMod 5) = 0 by decide, map_zero]
  have h1 : s (0, 1) = 0 := (smul_eq_zero.1 h).resolve_left (by decide)
  have h2 := hs (0, 1)
  rw [h1, map_zero] at h2
  exact absurd h2 (by decide)

/-- Drill `dev.mod.sequences.sections.two-small-clocks/which-ends-always-split`. Every short exact
sequence of commutative groups splits if `ℤ`, `ℤ ⊕ ℤ` or `0` is at the right end, because these have a
basis: `1`, then `(1, 0)` and `(0, 1)`, then the empty one. For `ℤ/2` the sequence
`0 → ℤ → ℤ → ℤ/2 → 0` with multiplication by `2` does not split, and for `ℤ ⊕ ℤ/5` the sequence
`0 → ℤ → ℤ ⊕ ℤ → ℤ ⊕ ℤ/5 → 0` with `a ↦ (0, 5a)` does not. -/
theorem which_ends_always_split :
    (AlwaysSplits.{u, v} ℤ ∧ AlwaysSplits.{u, v} (ℤ × ℤ) ∧ ¬ AlwaysSplits.{0, 0} (ZMod 2) ∧
      ¬ AlwaysSplits.{0, 0} (ℤ × ZMod 5) ∧ AlwaysSplits.{u, v} PUnit) ∧
    (∀ (C : Type) [AddCommGroup C] (I : Type*), Module.Basis I ℤ C → AlwaysSplits.{u, v} C) ∧
    ((∃ e : Module.Basis Unit ℤ ℤ, e () = 1) ∧
      (∃ e : Module.Basis (Unit ⊕ Unit) ℤ (ℤ × ℤ), e (.inl ()) = (1, 0) ∧ e (.inr ()) = (0, 1)) ∧
      Nonempty (Module.Basis Empty ℤ PUnit.{1})) ∧
    ((∀ a, twice a = 2 * a) ∧ (∀ b, residue 2 b = (b : ZMod 2)) ∧ ShortExact twice (residue 2) ∧
      (∀ b : ℤ, 2 * b = 0 → b = 0) ∧ ¬ ∃ s : ZMod 2 →ₗ[ℤ] ℤ, ∀ c, residue 2 (s c) = c) ∧
    ((∀ a, fiveLeft a = (0, 5 * a)) ∧ (∀ x y, fiveRight (x, y) = (x, (y : ZMod 5))) ∧
      ShortExact fiveLeft fiveRight ∧
      ¬ ∃ s : ℤ × ZMod 5 →ₗ[ℤ] ℤ × ℤ, ∀ c, fiveRight (s c) = c) := by
  have b1 : Module.Basis Unit ℤ ℤ := Module.Basis.singleton Unit ℤ
  have b0 : Module.Basis Empty ℤ PUnit.{1} := Module.Basis.empty _
  exact ⟨⟨basis_splits b1, basis_splits (b1.prod b1),
      fun h => twice_no (h _ _ twice (residue 2) twice_exact),
      fun h => five_no (h _ _ fiveLeft fiveRight five_exact), basis_splits b0⟩,
    fun _ _ _ c => basis_splits c,
    ⟨⟨Module.Basis.singleton Unit ℤ, by simp⟩,
      ⟨(Module.Basis.singleton Unit ℤ).prod (Module.Basis.singleton Unit ℤ), by simp, by simp⟩,
      ⟨b0⟩⟩,
    ⟨fun _ => rfl, fun _ => rfl, twice_exact, fun b h => by omega, twice_no⟩,
    fun _ => rfl, fun _ _ => rfl, five_exact, five_no⟩

end Arche.Drills.Items.TwoSmallClocks
