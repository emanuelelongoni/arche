import Arche.Lessons.Nilpotent.MaximalAbelianNormal
import Arche.Lessons.Nilpotent.SupplementsAndMaximalSubgroups
import Arche.Lessons.Nilpotent.GeneratorsModuloDerived
import Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Delete
import Arche.Lessons.Astra.PgroupsOrderPCubed1.Eight
import Mathlib

/-! Certificates for the solutions of the exercises on the normaliser condition, numbers 6 to 13. -/

namespace Arche.Lessons.Sol.L6.B29

open Subgroup
open scoped commutatorElement

/-! ### Exercise 6 -/

/-- A Finset closed under multiplication and inverses, as a subgroup. -/
def ofF {G : Type*} [Group G] (s : Finset G) (h1 : (1 : G) ∈ s) (hm : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s)
    (hi : ∀ a ∈ s, a⁻¹ ∈ s) : Subgroup G where
  carrier := s
  one_mem' := h1
  mul_mem' ha hb := hm _ ha _ hb
  inv_mem' ha := hi _ ha

lemma mem_ofF {G : Type*} [Group G] {s : Finset G} {h1 hm hi} {x : G} :
    x ∈ ofF s h1 hm hi ↔ x ∈ s := Iff.rfl

lemma card_ofF {G : Type*} [Group G] {s : Finset G} {h1 hm hi} :
    Nat.card (ofF s h1 hm hi) = s.card :=
  Nat.card_eq_finsetCard s

lemma closure_pair_eq {G : Type*} [Group G] {a b : G} {s : Finset G} {h1 hm hi}
    (ha : a ∈ s) (hb : b ∈ s) (h : ∀ x ∈ s, x ∈ Subgroup.closure ({a, b} : Set G)) :
    Subgroup.closure ({a, b} : Set G) = ofF s h1 hm hi := by
  refine le_antisymm ((closure_le _).2 ?_) h
  rintro x (rfl | rfl)
  · exact ha
  · exact hb

/-- `x.grp.nilpotent.normaliser-condition.06.solution` -/
theorem ex06 :
    -- in `D₄`, the centre is `⟨r²⟩`, a proper subgroup meeting the centre non-trivially
    (center (DihedralGroup 4) = zpowers (DihedralGroup.r 2) ∧ center (DihedralGroup 4) ≠ ⊤ ∧
      center (DihedralGroup 4) ⊓ center (DihedralGroup 4) ≠ ⊥) ∧
    -- in `D₈`, the subgroup `⟨s, r⁴⟩`
    (∀ H : Subgroup (DihedralGroup 8),
      H = Subgroup.closure {DihedralGroup.sr 0, DihedralGroup.r 4} →
      H ≠ ⊤ ∧ ¬ H.Normal ∧ center (DihedralGroup 8) = zpowers (DihedralGroup.r 4) ∧
      center (DihedralGroup 8) ≤ H ∧ H ⊓ center (DihedralGroup 8) ≠ ⊥ ∧
      normalizer (H : Set (DihedralGroup 8)) =
        Subgroup.closure {DihedralGroup.sr 0, DihedralGroup.r 2} ∧
      H < normalizer (H : Set (DihedralGroup 8)) ∧ H ⊔ center (DihedralGroup 8) = H) ∧
    -- the other steps, and what the proof does prove
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G] (H : Subgroup G), H ≠ ⊤ →
      (Nontrivial G → center G ≠ ⊥) ∧
      (H ⊓ center G = ⊥ → center G ≠ ⊥ → ¬ center G ≤ H) ∧
      center G ≤ normalizer (H : Set G) ∧
      (H < H ⊔ center G ↔ ¬ center G ≤ H) ∧
      H ⊔ center G ≤ normalizer (H : Set G) ∧
      H < normalizer (H : Set G)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hz : center (DihedralGroup 4) = zpowers (DihedralGroup.r 2) := by
      ext x
      rw [mem_center_iff, mem_zpowers_iff]
      constructor
      · intro h
        have key : ∀ x : DihedralGroup 4, (∀ g, g * x = x * g) → x = 1 ∨ x = DihedralGroup.r 2 := by
          decide
        rcases key x h with rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
      · rintro ⟨k, rfl⟩ g
        have c : Commute g (DihedralGroup.r 2 : DihedralGroup 4) := by
          have : ∀ g : DihedralGroup 4, g * DihedralGroup.r 2 = DihedralGroup.r 2 * g := by decide
          exact this g
        exact (c.zpow_right k).eq
    refine ⟨hz, ?_, ?_⟩
    · intro h
      have : (DihedralGroup.sr 0 : DihedralGroup 4) ∈ center (DihedralGroup 4) := h ▸ mem_top _
      have := mem_center_iff.1 this (DihedralGroup.r 1)
      revert this; decide
    · rw [inf_idem, hz, Ne, zpowers_eq_bot]; decide
  · intro H hH
    subst hH
    generalize hH : Subgroup.closure ({.sr 0, .r 4} : Set (DihedralGroup 8)) = H
    let s : Finset (DihedralGroup 8) := {.r 0, .r 4, .sr 0, .sr 4}
    have r4 : (DihedralGroup.r 4 : DihedralGroup 8) ∈ H :=
      hH ▸ subset_closure (Or.inr rfl)
    have s0 : (DihedralGroup.sr 0 : DihedralGroup 8) ∈ H :=
      hH ▸ subset_closure (Or.inl rfl)
    have Heq : H = ofF s (by decide) (by decide) (by decide) := by
      rw [← hH]
      refine closure_pair_eq (by decide) (by decide) fun x hx => ?_
      have : ∀ x ∈ s, x = 1 ∨ x = .r 4 ∨ x = .sr 0 ∨ x = .sr 0 * .r 4 := by decide
      rw [hH]
      rcases this x hx with rfl | rfl | rfl | rfl
      exacts [one_mem _, r4, s0, mul_mem s0 r4]
    have hz : center (DihedralGroup 8) = zpowers (DihedralGroup.r 4) := by
      ext x
      rw [mem_center_iff, mem_zpowers_iff]
      constructor
      · intro h
        have key : ∀ x : DihedralGroup 8, (∀ g, g * x = x * g) → x = 1 ∨ x = DihedralGroup.r 4 := by
          decide
        rcases key x h with rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
      · rintro ⟨k, rfl⟩ g
        have c : Commute g (DihedralGroup.r 4 : DihedralGroup 8) := by
          have : ∀ g : DihedralGroup 8, g * DihedralGroup.r 4 = DihedralGroup.r 4 * g := by decide
          exact this g
        exact (c.zpow_right k).eq
    have zle : center (DihedralGroup 8) ≤ H := by rw [hz, zpowers_le]; exact r4
    let t : Finset (DihedralGroup 8) :=
      {.r 0, .r 2, .r 4, .r 6, .sr 0, .sr 2, .sr 4, .sr 6}
    have Neq : normalizer (H : Set (DihedralGroup 8)) =
        ofF t (by decide) (by decide) (by decide) := by
      ext x
      rw [mem_normalizer_iff, Heq]
      change (∀ h, h ∈ s ↔ x * h * x⁻¹ ∈ s) ↔ x ∈ t
      revert x; decide
    have r2 : (DihedralGroup.r 2 : DihedralGroup 8) ∈
        Subgroup.closure ({.sr 0, .r 2} : Set (DihedralGroup 8)) := subset_closure (Or.inr rfl)
    have s0' : (DihedralGroup.sr 0 : DihedralGroup 8) ∈
        Subgroup.closure ({.sr 0, .r 2} : Set (DihedralGroup 8)) := subset_closure (Or.inl rfl)
    have Teq : Subgroup.closure ({.sr 0, .r 2} : Set (DihedralGroup 8)) =
        ofF t (by decide) (by decide) (by decide) := by
      refine closure_pair_eq (by decide) (by decide) fun x hx => ?_
      have : ∀ x ∈ t, ∃ k : Fin 4, x = .r 2 ^ (k : ℕ) ∨ x = .sr 0 * .r 2 ^ (k : ℕ) := by decide
      obtain ⟨k, rfl | rfl⟩ := this x hx
      exacts [pow_mem r2 _, mul_mem s0' (pow_mem r2 _)]
    have lt : H < normalizer (H : Set (DihedralGroup 8)) := by
      refine lt_of_le_of_ne le_normalizer fun e => ?_
      have h2 : (DihedralGroup.r 2 : DihedralGroup 8) ∈ normalizer (H : Set (DihedralGroup 8)) := by
        rw [Neq, mem_ofF]; decide
      rw [← e, Heq, mem_ofF] at h2
      revert h2; decide
    refine ⟨?_, ?_, hz, zle, ?_, Neq.trans Teq.symm, lt, sup_eq_left.2 zle⟩
    · intro h
      have : (DihedralGroup.r 1 : DihedralGroup 8) ∈ H := h ▸ mem_top _
      rw [Heq, mem_ofF] at this
      revert this; decide
    · intro h
      have := h.conj_mem _ s0 (DihedralGroup.r 1)
      rw [Heq, mem_ofF] at this
      revert this; decide
    · rw [inf_eq_right.2 zle, hz, Ne, zpowers_eq_bot]; decide
  · intro G _ _ H hH
    have nz : Nontrivial G → center G ≠ ⊥ := by
      intro _ h
      have := Group.IsNilpotent.inf_center_ne_bot_of_normal (H := (⊤ : Subgroup G)) top_ne_bot
      exact this (by rw [h, inf_bot_eq])
    have cn : center G ≤ normalizer (H : Set G) := by
      intro z hz
      rw [mem_normalizer_iff]
      intro h
      rw [← mem_center_iff.1 hz h, mul_inv_cancel_right]
    refine ⟨nz, fun h1 h2 h3 => h2 ?_, cn, ?_, sup_le le_normalizer cn,
      Group.normalizerCondition_of_isNilpotent H (lt_top_iff_ne_top.2 hH)⟩
    · rwa [inf_eq_right.2 h3] at h1
    · rw [left_lt_sup]

/-! ### Exercise 7 -/

open Arche.Lessons.Astra.NilpotentPGroupsNilpotent1

/-- The class of an element of `D₈` of order 16: reflection or not, parity of the exponent. -/
def cls : DihedralGroup 8 →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun
    | .r i => .ofAdd (0, ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) i)
    | .sr i => .ofAdd (1, ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) i)
  map_one' := by decide
  map_mul' := by decide

/-- Part (a) of exercise 7. -/
lemma gen_d8 (x y : DihedralGroup 8) :
    Subgroup.closure ({x, y} : Set (DihedralGroup 8)) = ⊤ ↔ cls x ≠ 1 ∧ cls y ≠ 1 ∧ cls x ≠ cls y := by
  constructor
  · intro h
    have surj : Function.Surjective cls := by
      intro a
      have : ∀ a : Multiplicative (ZMod 2 × ZMod 2), ∃ g, cls g = a := by decide
      exact this a
    have h2 : Subgroup.closure ({cls x, cls y} : Set (Multiplicative (ZMod 2 × ZMod 2))) = ⊤ := by
      rw [← Set.image_pair, ← MonoidHom.map_closure, h,
        map_top_of_surjective _ surj]
    have third : ∀ c : Multiplicative (ZMod 2 × ZMod 2),
        ∃ d : Multiplicative (ZMod 2 × ZMod 2), d ≠ 1 ∧ d ≠ c := by decide
    have small : ∀ a b : Multiplicative (ZMod 2 × ZMod 2), (a = 1 ∨ b = 1 ∨ a = b) →
        ∃ c : Multiplicative (ZMod 2 × ZMod 2), (a = 1 ∨ a = c) ∧ (b = 1 ∨ b = c) ∧
          ∃ d, d ≠ 1 ∧ d ≠ c := by
      intro a b h
      by_cases ha : a = 1
      · exact ⟨b, Or.inl ha, Or.inr rfl, third _⟩
      · refine ⟨a, Or.inr rfl, ?_, third _⟩
        rcases h with h | h | h
        exacts [absurd h ha, Or.inl h, Or.inr h.symm]
    by_contra hc
    obtain ⟨c, ha, hb, d, d1, dc⟩ := small (cls x) (cls y) (by tauto)
    have le : Subgroup.closure ({cls x, cls y} : Set _) ≤ zpowers c := by
      refine (closure_le _).2 ?_
      rintro z (rfl | rfl)
      · rcases ha with e | e <;> rw [e]
        exacts [one_mem _, mem_zpowers _]
      · rcases hb with e | e <;> rw [e]
        exacts [one_mem _, mem_zpowers _]
    have : d ∈ zpowers c := le (h2 ▸ mem_top _)
    have cc : c * c = 1 := by
      have : ∀ c : Multiplicative (ZMod 2 × ZMod 2), c * c = 1 := by decide
      exact this c
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 this
    have c2 : c ^ (2 : ℤ) = 1 := by rw [zpow_two, cc]
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [zpow_mul, c2, one_zpow] at hk; exact d1 hk.symm
    · rw [zpow_add, zpow_mul, c2, one_zpow, one_mul, zpow_one] at hk; exact dc hk.symm
  · intro h
    let K := Subgroup.closure ({x, y} : Set (DihedralGroup 8))
    have hx : x ∈ K := subset_closure (Or.inl rfl)
    have hy : y ∈ K := subset_closure (Or.inr rfl)
    have fin : (DihedralGroup.r 1 : DihedralGroup 8) ∈ K → ∀ j, DihedralGroup.sr j ∈ K →
        K = ⊤ := by
      intro h1 j hj
      have rr : ∀ i : ZMod 8, DihedralGroup.r i ∈ K := by
        intro i
        have : ∀ i : ZMod 8, (DihedralGroup.r 1 : DihedralGroup 8) ^ i.val = .r i := by decide
        exact this i ▸ pow_mem h1 _
      rw [eq_top_iff]
      intro g _
      cases g with
      | r i => exact rr i
      | sr i =>
        have : DihedralGroup.sr i = DihedralGroup.sr j * DihedralGroup.r (i - j) := by
          rw [DihedralGroup.sr_mul_r]; congr 1; abel
        exact this ▸ mul_mem hj (rr _)
    have key : ∀ x y : DihedralGroup 8, cls x ≠ 1 ∧ cls y ≠ 1 ∧ cls x ≠ cls y →
        (∃ i j, x = .r i ∧ y = .sr j ∧ (DihedralGroup.r i : DihedralGroup 8) ^ i.val = .r 1) ∨
        (∃ i j, y = .r i ∧ x = .sr j ∧ (DihedralGroup.r i : DihedralGroup 8) ^ i.val = .r 1) ∨
        (∃ i j, x = .sr i ∧ y = .sr j ∧
          (DihedralGroup.r (j - i) : DihedralGroup 8) ^ (j - i).val = .r 1) := by
      intro x y
      cases x with
      | r i =>
        cases y with
        | r j =>
          intro h
          have : ∀ i j : ZMod 8, ¬ (cls (.r i) ≠ 1 ∧ cls (.r j) ≠ 1 ∧ cls (.r i) ≠ cls (.r j)) := by
            decide
          exact absurd h (this i j)
        | sr j =>
          intro h
          have : ∀ i : ZMod 8, cls (.r i) ≠ 1 →
              (DihedralGroup.r i : DihedralGroup 8) ^ i.val = .r 1 := by decide
          exact Or.inl ⟨i, j, rfl, rfl, this i h.1⟩
      | sr j =>
        cases y with
        | r i =>
          intro h
          have : ∀ i : ZMod 8, cls (.r i) ≠ 1 →
              (DihedralGroup.r i : DihedralGroup 8) ^ i.val = .r 1 := by decide
          exact Or.inr (Or.inl ⟨i, j, rfl, rfl, this i h.2.1⟩)
        | sr k =>
          intro h
          have : ∀ j k : ZMod 8, cls (.sr j) ≠ cls (.sr k) →
              (DihedralGroup.r (k - j) : DihedralGroup 8) ^ (k - j).val = .r 1 := by decide
          exact Or.inr (Or.inr ⟨j, k, rfl, rfl, this j k h.2.2⟩)
    rcases key x y h with ⟨i, j, rfl, rfl, e⟩ | ⟨i, j, rfl, rfl, e⟩ | ⟨i, j, rfl, rfl, e⟩
    · exact fin (e ▸ pow_mem hx _) j hy
    · exact fin (e ▸ pow_mem hy _) j hx
    · have : (DihedralGroup.r (j - i) : DihedralGroup 8) ∈ K := by
        rw [← DihedralGroup.sr_mul_sr]; exact mul_mem hx hy
      exact fin (e ▸ pow_mem this _) i hx

abbrev U4 := Shared.U (ZMod 2) 4

/-- The first superdiagonal. -/
def sd : U4 →* Multiplicative (Fin 3 → ZMod 2) where
  toFun g := .ofAdd ![g.val.val 0 1, g.val.val 1 2, g.val.val 2 3]
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i; fin_cases i <;> simp
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    have gl := g.2.1
    have gd := g.2.2
    have hl := h.2.1
    have hd := h.2.2
    funext i
    fin_cases i <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, gd, hd, gl 1 0 (by decide),
        gl 2 0 (by decide), gl 2 1 (by decide), hl 2 1 (by decide), hl 3 1 (by decide),
        hl 3 2 (by decide), add_comm]

def E (a b : Fin 4) (h : a < b) : U4 := Shared.X h 1

lemma sd_E01 : sd (E 0 1 (by decide)) = .ofAdd ![1, 0, 0] := by
  apply Multiplicative.toAdd.injective
  funext i; fin_cases i <;> simp [sd, E, Shared.Xval, Matrix.single, Matrix.one_apply]

lemma sd_E12 : sd (E 1 2 (by decide)) = .ofAdd ![0, 1, 0] := by
  apply Multiplicative.toAdd.injective
  funext i; fin_cases i <;> simp [sd, E, Shared.Xval, Matrix.single, Matrix.one_apply]

lemma sd_E23 : sd (E 2 3 (by decide)) = .ofAdd ![0, 0, 1] := by
  apply Multiplicative.toAdd.injective
  funext i; fin_cases i <;> simp [sd, E, Shared.Xval, Matrix.single, Matrix.one_apply]

lemma sd_surj : Function.Surjective sd := by
  intro v
  refine ⟨E 0 1 (by decide) ^ (v.toAdd 0).val * E 1 2 (by decide) ^ (v.toAdd 1).val *
    E 2 3 (by decide) ^ (v.toAdd 2).val, ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, sd_E01, sd_E12, sd_E23]
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd]
  funext i
  fin_cases i <;> simp

lemma sd_ker : sd.ker = _root_.commutator U4 := by
  refine le_antisymm (fun g hg => ?_) (Group.Abelianization.commutator_le_ker sd)
  have h := congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 hg)
  have h0 : g.val.val 0 1 = 0 := congrFun h 0
  have h1 : g.val.val 1 2 = 0 := congrFun h 1
  have h2 : g.val.val 2 3 = 0 := congrFun h 2
  have gl := g.2.1
  have gd := g.2.2
  have eq : g = Shared.X (a := 0) (b := 2) (by decide) (g.val.val 0 2) *
      Shared.X (a := 1) (b := 3) (by decide) (g.val.val 1 3) *
      Shared.X (a := 0) (b := 3) (by decide) (g.val.val 0 3) := by
    apply Subtype.ext
    apply Units.ext
    simp only [Subgroup.coe_mul, Units.val_mul, Shared.Xval]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.single, Matrix.one_apply, h0, h1, h2, gd,
        gl 1 0 (by decide), gl 2 0 (by decide), gl 2 1 (by decide), gl 3 0 (by decide),
        gl 3 1 (by decide), gl 3 2 (by decide)]
  have m (a b : Fin 4) (h : a < b) (x : ZMod 2) (e : a.val + 2 ≤ b.val) :
      Shared.X h x ∈ _root_.commutator U4 :=
    Shared.Xmem h x 1 e
  rw [eq]
  exact mul_mem (mul_mem (m 0 2 _ _ (by decide)) (m 1 3 _ _ (by decide))) (m 0 3 _ _ (by decide))

lemma gen_U (S : Set U4) : Subgroup.closure S = ⊤ ↔ Subgroup.closure (sd '' S) = ⊤ := by
  have : Group.IsNilpotent U4 := (Delete.byDeletion (R := ZMod 2) 4 (by decide)).1
  constructor
  · intro h
    rw [← MonoidHom.map_closure, h, map_top_of_surjective _ sd_surj]
  · intro h
    rw [← MonoidHom.map_closure] at h
    have top : Subgroup.closure S ⊔ _root_.commutator U4 = ⊤ := by
      rw [← sd_ker, ← comap_map_eq, h, comap_top]
    refine ((Arche.Lessons.Nilpotent.GeneratorsModuloDerived.applyToTheGeneratedSubgroup
      U4).1 S).2 ?_
    have im : Subgroup.closure ((fun x : U4 => (x : U4 ⧸ _root_.commutator U4)) '' S) =
        (Subgroup.closure S).map (QuotientGroup.mk' (_root_.commutator U4)) :=
      (MonoidHom.map_closure (QuotientGroup.mk' (_root_.commutator U4)) S).symm
    rw [im, eq_top_iff]
    rintro q -
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (_root_.commutator U4) q
    have : g ∈ Subgroup.closure S ⊔ _root_.commutator U4 := top ▸ mem_top g
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_right.1 this
    refine ⟨a, ha, ?_⟩
    rw [map_mul, (QuotientGroup.eq_one_iff b).2 hb |> fun e =>
      (show QuotientGroup.mk' (_root_.commutator U4) b = 1 from e), mul_one]

lemma closure_top_iff_span (T : Set (Multiplicative (Fin 3 → ZMod 2))) :
    Subgroup.closure T = ⊤ ↔
      Submodule.span (ZMod 2) (Multiplicative.toAdd '' T) = ⊤ := by
  let W := Submodule.span (ZMod 2) (Multiplicative.toAdd '' T)
  have le : Subgroup.closure T ≤ AddSubgroup.toSubgroup W.toAddSubgroup :=
    (closure_le _).2 fun x hx => show Multiplicative.toAdd x ∈ W from Submodule.subset_span ⟨x, hx, rfl⟩
  have ge : ∀ w ∈ W, Multiplicative.ofAdd w ∈ Subgroup.closure T := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, rfl⟩ := hw
      exact subset_closure hx
    | zero => exact one_mem _
    | add a b _ _ ha hb => exact mul_mem ha hb
    | smul c a _ ha =>
      have : c • a = c.val • a := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_zmod_val]
      rw [this]
      exact pow_mem ha _
  constructor
  · intro h
    rw [eq_top_iff]
    intro w _
    exact le (h ▸ mem_top (Multiplicative.ofAdd w))
  · intro h
    rw [eq_top_iff]
    intro x _
    exact ge x.toAdd (show x.toAdd ∈ W by change _ ∈ Submodule.span _ _; rw [h]; trivial)

lemma card_sd_ker : Nat.card sd.ker = 8 := by
  have h := card_eq_card_quotient_mul_card_subgroup sd.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective sd sd_surj).toEquiv] at h
  have c8 : Nat.card (Multiplicative (Fin 3 → ZMod 2)) = 8 := by
    rw [Nat.card_eq_fintype_card]; decide
  have c64 : Nat.card U4 = 64 := by
    let f : (Fin 6 → ZMod 2) → Matrix (Fin 4) (Fin 4) (ZMod 2) := fun v =>
      !![1, v 0, v 1, v 2; 0, 1, v 3, v 4; 0, 0, 1, v 5; 0, 0, 0, 1]
    have unit : ∀ v, IsUnit (f v) := by
      intro v
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular]
      · simp [f, Fin.prod_univ_four]
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    have mem : ∀ v, (unit v).unit ∈ Shared.U (ZMod 2) 4 := by
      intro v
      refine ⟨fun i j hij => ?_, fun i => ?_⟩
      · rw [IsUnit.unit_spec]
        fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      · rw [IsUnit.unit_spec]
        fin_cases i <;> simp [f]
    let F : (Fin 6 → ZMod 2) → U4 := fun v => ⟨(unit v).unit, mem v⟩
    have bij : Function.Bijective F := by
      constructor
      · intro v w h
        have h' : f v = f w := by
          have := congrArg (fun z : U4 => z.val.val) h
          simpa only [F, IsUnit.unit_spec] using this
        funext i
        fin_cases i
        exacts [congrFun (congrFun h' 0) 1, congrFun (congrFun h' 0) 2,
          congrFun (congrFun h' 0) 3, congrFun (congrFun h' 1) 2, congrFun (congrFun h' 1) 3,
          congrFun (congrFun h' 2) 3]
      · intro g
        let m := g.val.val
        refine ⟨![m 0 1, m 0 2, m 0 3, m 1 2, m 1 3, m 2 3], ?_⟩
        apply Subtype.ext
        apply Units.ext
        simp only [F, IsUnit.unit_spec]
        have gl := g.2.1
        have gd := g.2.2
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [f, m, gd, gl 1 0 (by decide), gl 2 0 (by decide), gl 2 1 (by decide),
            gl 3 0 (by decide), gl 3 1 (by decide), gl 3 2 (by decide)]
    rw [← Nat.card_eq_of_bijective F bij, Nat.card_eq_fintype_card]; decide
  rw [c8, c64] at h
  omega

/-- `x.grp.nilpotent.normaliser-condition.07.solution` -/
theorem ex07 :
    (_root_.commutator (DihedralGroup 8) = zpowers (DihedralGroup.r 2) ∧
      cls.ker = zpowers (DihedralGroup.r 2) ∧
      ∀ x y : DihedralGroup 8, Subgroup.closure ({x, y} : Set (DihedralGroup 8)) = ⊤ ↔
        cls x ≠ 1 ∧ cls y ≠ 1 ∧ cls x ≠ cls y) ∧
    (_root_.commutator U4 = sd.ker ∧ Nat.card (_root_.commutator U4) = 8 ∧
      (∀ S : Finset U4, Subgroup.closure (S : Set U4) = ⊤ → 3 ≤ S.card) ∧
      Subgroup.closure ({E 0 1 (by decide), E 1 2 (by decide), E 2 3 (by decide)} : Set U4) = ⊤ ∧
      ∀ x : Fin 3 → U4, Subgroup.closure (Set.range x) = ⊤ ↔
        LinearIndependent (ZMod 2) (fun i => Multiplicative.toAdd (sd (x i)))) := by
  refine ⟨?_, sd_ker.symm, sd_ker ▸ card_sd_ker, ?_, ?_, ?_⟩
  · have ker : cls.ker = zpowers (DihedralGroup.r 2) := by
      ext g
      rw [MonoidHom.mem_ker, mem_zpowers_iff]
      constructor
      · intro h
        have : ∀ g : DihedralGroup 8, cls g = 1 → ∃ k : Fin 4, DihedralGroup.r 2 ^ (k : ℕ) = g := by
          decide
        obtain ⟨k, hk⟩ := this g h
        exact ⟨(k : ℕ), by rw [zpow_natCast]; exact hk⟩
      · rintro ⟨k, rfl⟩
        rw [map_zpow, show cls (.r 2) = 1 by decide, one_zpow]
    refine ⟨le_antisymm (ker ▸ Group.Abelianization.commutator_le_ker cls) ?_, ker, gen_d8⟩
    rw [zpowers_le]
    have e : (DihedralGroup.r 2 : DihedralGroup 8) =
        ⁅(DihedralGroup.sr 0 : DihedralGroup 8), DihedralGroup.r 7⁆ := by decide
    rw [e]
    exact commutator_mem_commutator (mem_top _) (mem_top _)
  · intro S h
    have h2 := (closure_top_iff_span _).1 ((gen_U _).1 h)
    classical
    have := finrank_span_le_card (R := ZMod 2) (Multiplicative.toAdd '' (sd '' (S : Set U4)))
    rw [h2, finrank_top, Module.finrank_fin_fun] at this
    refine this.trans ?_
    rw [Set.toFinset_image, Set.toFinset_image, Finset.toFinset_coe]
    exact Finset.card_image_le.trans Finset.card_image_le
  · rw [gen_U, eq_top_iff]
    rintro v -
    rw [Set.image_insert_eq, Set.image_pair, sd_E01, sd_E12, sd_E23]
    have : v = .ofAdd ![1, 0, 0] ^ (v.toAdd 0).val * .ofAdd ![0, 1, 0] ^ (v.toAdd 1).val *
        .ofAdd ![0, 0, 1] ^ (v.toAdd 2).val := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd]
      funext i
      fin_cases i <;> simp
    rw [this]
    refine mul_mem (mul_mem (pow_mem (subset_closure ?_) _) (pow_mem (subset_closure ?_) _))
      (pow_mem (subset_closure ?_) _)
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  · intro x
    rw [gen_U, closure_top_iff_span, ← Set.range_comp, ← Set.range_comp,
      linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    change Submodule.span (ZMod 2) (Set.range fun i => Multiplicative.toAdd (sd (x i))) = ⊤ ↔
      3 = Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range fun i => Multiplicative.toAdd (sd (x i))))
    constructor
    · intro h; rw [h, finrank_top, Module.finrank_fin_fun]
    · intro h
      exact Submodule.eq_top_of_finrank_eq (by rw [← h, Module.finrank_fin_fun])

/-! ### Exercise 8 -/

/-- `x.grp.nilpotent.normaliser-condition.08.solution` -/
theorem ex08 :
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G],
      (_root_.commutator G = ⊤ → Subsingleton G) ∧
      (IsCyclic (G ⧸ _root_.commutator G) → IsCyclic G) ∧
      (∀ (N : Subgroup G) [N.Normal], N ≤ _root_.commutator G → ∀ X : Set G,
        Subgroup.closure X = ⊤ ↔ Subgroup.closure ((QuotientGroup.mk' N) '' X) = ⊤)) ∧
    (_root_.commutator (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) ∧
      Nat.card (Equiv.Perm (Fin 3) ⧸ _root_.commutator (Equiv.Perm (Fin 3))) = 2 ∧
      IsCyclic (Equiv.Perm (Fin 3) ⧸ _root_.commutator (Equiv.Perm (Fin 3))) ∧
      (¬ ∀ a b : Equiv.Perm (Fin 3), a * b = b * a) ∧ ¬ IsCyclic (Equiv.Perm (Fin 3))) := by
  constructor
  · intro G _ _
    have gen := Arche.Lessons.Nilpotent.GeneratorsModuloDerived.applyToTheGeneratedSubgroup G
    refine ⟨fun h => ?_, gen.2.2, fun N _ hN X => ?_⟩
    · rcases subsingleton_or_nontrivial G with s | s
      · exact s
      · exact absurd h (Arche.Lessons.Nilpotent.SupplementsAndMaximalSubgroups.commutator_ne_top G)
    · have onto := QuotientGroup.mk'_surjective N
      constructor
      · intro h
        rw [← MonoidHom.map_closure, h, map_top_of_surjective _ onto]
      · intro h
        refine (gen.1 X).2 ?_
        rw [← MonoidHom.map_closure] at h
        have top : Subgroup.closure X ⊔ N = ⊤ := by
          conv_lhs => rw [← QuotientGroup.ker_mk' N]
          rw [← comap_map_eq, h, comap_top]
        have im : Subgroup.closure ((fun x : G => (x : G ⧸ _root_.commutator G)) '' X) =
            (Subgroup.closure X).map (QuotientGroup.mk' (_root_.commutator G)) :=
          (MonoidHom.map_closure (QuotientGroup.mk' (_root_.commutator G)) X).symm
        rw [im, eq_top_iff]
        rintro q -
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (_root_.commutator G) q
        have : g ∈ Subgroup.closure X ⊔ N := top ▸ mem_top g
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_right.1 this
        refine ⟨a, ha, ?_⟩
        have e : QuotientGroup.mk' (_root_.commutator G) b = 1 :=
          (QuotientGroup.eq_one_iff b).2 (hN hb)
        rw [map_mul, e, mul_one]
  · have comm : _root_.commutator (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) := by
      refine le_antisymm alternatingGroup.commutator_perm_le fun g hg => ?_
      have : ∀ g : Equiv.Perm (Fin 3), Equiv.Perm.sign g = 1 →
          ∃ a b : Equiv.Perm (Fin 3), g = a * b * a⁻¹ * b⁻¹ := by decide
      obtain ⟨a, b, rfl⟩ := this g (Equiv.Perm.mem_alternatingGroup.1 hg)
      exact commutator_mem_commutator (mem_top a) (mem_top b)
    have c2 : Nat.card (Equiv.Perm (Fin 3) ⧸ _root_.commutator (Equiv.Perm (Fin 3))) = 2 := by
      rw [comm, ← index_eq_card, alternatingGroup.index_eq_two]
    have nab : ¬ ∀ a b : Equiv.Perm (Fin 3), a * b = b * a := by decide
    refine ⟨comm, c2, isCyclic_of_prime_card (p := 2) c2, nab, fun h => nab fun a b => ?_⟩
    letI := IsCyclic.commGroup (α := Equiv.Perm (Fin 3))
    obtain ⟨g, hg⟩ := h.exists_generator
    obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 (hg a)
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 (hg b)
    exact ((Commute.refl g).zpow_zpow m n).eq

/-! ### Exercise 9 -/

/-- `A` is abelian. -/
def Ab {G : Type*} [Group G] (A : Subgroup G) : Prop := ∀ x ∈ A, ∀ y ∈ A, x * y = y * x

/-- `A` is contained in no larger abelian subgroup. -/
def MaxAb {G : Type*} [Group G] (A : Subgroup G) : Prop := Maximal Ab A

lemma ab_closure {G : Type*} [Group G] {S : Set G} (h : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) :
    Ab (Subgroup.closure S) := by
  have := isMulCommutative_closure (G := G) (k := S) (fun x hx y hy _ => h x hx y hy)
  intro x hx y hy
  exact congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : Subgroup.closure S) ⟨y, hy⟩)

lemma ab_adjoin {G : Type*} [Group G] {A : Subgroup G} (hA : Ab A) {g : G}
    (hg : ∀ a ∈ A, a * g = g * a) : Ab (Subgroup.closure (insert g (A : Set G))) := by
  refine ab_closure ?_
  rintro x (rfl | hx) y (rfl | hy)
  · rfl
  · exact (hg y hy).symm
  · exact hg x hx
  · exact hA x hx y hy

lemma max_center {G : Type*} [Group G] {A : Subgroup G} (hA : MaxAb A) {g : G}
    (hg : ∀ a ∈ A, a * g = g * a) : g ∈ A :=
  hA.le_of_ge (ab_adjoin hA.prop hg) (fun _ ha => subset_closure (Or.inr ha))
    (subset_closure (Or.inl rfl))

/-- In a non-abelian group of order 8, every maximal abelian subgroup has order 4. -/
lemma maxab_eight {G : Type*} [Group G] (h8 : Nat.card G = 8) (na : ¬ ∀ a b : G, a * b = b * a)
    {A : Subgroup G} (hA : MaxAb A) : Nat.card A = 4 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have p : IsPGroup 2 G := IsPGroup.of_card (n := 3) h8
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  have zn := p.center_nontrivial
  obtain ⟨⟨z, hz⟩, z1⟩ := exists_ne (1 : center G)
  have zA : z ∈ A := max_center hA fun a _ => mem_center_iff.1 hz a
  have dvd : Nat.card A ∣ 2 ^ 3 := by
    have := card_subgroup_dvd_card A
    rwa [h8] at this
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 dvd
  have nt : A ≠ ⊥ := fun h => z1 (Subtype.ext (by rw [h, mem_bot] at zA; exact zA))
  have nT : A ≠ ⊤ := fun h => na fun a b => hA.prop a (h ▸ mem_top a) b (h ▸ mem_top b)
  interval_cases k
  · exact absurd (card_eq_one.1 (by simpa using e)) nt
  · exfalso
    have zz : zpowers z = A := by
      have z1' : z ≠ 1 := fun h => z1 (Subtype.ext h)
      refine eq_of_le_of_card_ge (zpowers_le.2 zA) ?_
      have := (zpowers z).one_lt_card_iff_ne_bot.2 (mt zpowers_eq_bot.1 z1')
      simp [e] at this ⊢
      omega
    have all (g : G) : g ∈ A := by
      refine max_center hA fun a ha => ?_
      rw [← zz] at ha
      obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 ha
      have : Commute g z := mem_center_iff.1 hz g
      exact (this.symm.zpow_left m).eq
    exact nT (eq_top_iff.2 fun g _ => all g)
  · simpa using e
  · exact absurd (eq_top_of_card_eq A (by rw [e, h8]; norm_num)) nT

lemma ab_of_card_le_four {G : Type*} [Group G] [Finite G]
    (h : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 4) : ∀ a b : G, a * b = b * a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases h with h | h | h
  · have := (Nat.card_eq_one_iff_unique.1 h).1
    intro a b; exact Subsingleton.elim _ _
  · have := isCyclic_of_prime_card (p := 2) h
    letI := IsCyclic.commGroup (α := G)
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    intro a b
    obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 (hg a)
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 (hg b)
    exact ((Commute.refl g).zpow_zpow m n).eq
  · have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G) (by simpa using h)
    exact fun a b => mul_comm' a b

/-- The maximal abelian subgroups of `D₈`. -/
def Bsub (i : ZMod 8) : Subgroup (DihedralGroup 8) := Subgroup.closure {.r 4, .sr i}

lemma Bsub_ab (i : ZMod 8) : Ab (Bsub i) := by
  refine ab_closure ?_
  have : ∀ i : ZMod 8, (DihedralGroup.r 4 : DihedralGroup 8) * .sr i = .sr i * .r 4 := by decide
  rintro x (rfl | rfl) y (rfl | rfl)
  exacts [rfl, this i, (this i).symm, rfl]

lemma cent_sr (i : ZMod 8) (x : DihedralGroup 8) (h : x * .sr i = .sr i * x) : x ∈ Bsub i := by
  have : ∀ (i : ZMod 8) (x : DihedralGroup 8), x * .sr i = .sr i * x →
      x = 1 ∨ x = .r 4 ∨ x = .sr i ∨ x = .sr i * .r 4 := by decide
  have r4 : (DihedralGroup.r 4 : DihedralGroup 8) ∈ Bsub i := subset_closure (Or.inl rfl)
  have s : (DihedralGroup.sr i : DihedralGroup 8) ∈ Bsub i := subset_closure (Or.inr rfl)
  rcases this i x h with rfl | rfl | rfl | rfl
  exacts [one_mem _, r4, s, mul_mem s r4]

lemma Bsub_max (i : ZMod 8) : MaxAb (Bsub i) := by
  refine ⟨Bsub_ab i, fun A hA le x hx => ?_⟩
  exact cent_sr i x (hA x hx _ (le (subset_closure (Or.inr rfl))))

lemma Cab : Ab (zpowers (DihedralGroup.r 1 : DihedralGroup 8)) := by
  rw [zpowers_eq_closure]
  refine ab_closure ?_
  rintro x rfl y rfl
  rfl

lemma mem_C (i : ZMod 8) : DihedralGroup.r i ∈ zpowers (DihedralGroup.r 1 : DihedralGroup 8) := by
  have : ∀ i : ZMod 8, (DihedralGroup.r 1 : DihedralGroup 8) ^ i.val = .r i := by decide
  exact this i ▸ pow_mem (mem_zpowers _) _

lemma Cmax : MaxAb (zpowers (DihedralGroup.r 1 : DihedralGroup 8)) := by
  refine ⟨Cab, fun A hA le x hx => ?_⟩
  have h := hA x hx _ (le (mem_zpowers _))
  cases x with
  | r i => exact mem_C i
  | sr i =>
    have : ∀ i : ZMod 8, (DihedralGroup.sr i : DihedralGroup 8) * .r 1 ≠ .r 1 * .sr i := by decide
    exact absurd h (this i)

lemma maxab_d8 (A : Subgroup (DihedralGroup 8)) :
    MaxAb A ↔ A = zpowers (.r 1) ∨ ∃ i, A = Bsub i := by
  constructor
  · intro hA
    by_cases h : ∃ i, DihedralGroup.sr i ∈ A
    · obtain ⟨i, hi⟩ := h
      have le : A ≤ Bsub i := fun x hx => cent_sr i x (hA.prop x hx _ hi)
      exact Or.inr ⟨i, hA.eq_of_le (Bsub_ab i) le⟩
    · have le : A ≤ zpowers (.r 1) := by
        intro x hx
        cases x with
        | r i => exact mem_C i
        | sr i => exact absurd ⟨i, hx⟩ h
      exact Or.inl (hA.eq_of_le Cab le)
  · rintro (rfl | ⟨i, rfl⟩)
    exacts [Cmax, Bsub_max i]

lemma card_Bsub0 : Nat.card (Bsub 0) = 4 := by
  let s : Finset (DihedralGroup 8) := {.r 0, .r 4, .sr 0, .sr 4}
  have r4 : (DihedralGroup.r 4 : DihedralGroup 8) ∈ Bsub 0 := subset_closure (Or.inl rfl)
  have s0 : (DihedralGroup.sr 0 : DihedralGroup 8) ∈ Bsub 0 := subset_closure (Or.inr rfl)
  have e : Bsub 0 = ofF s (by decide) (by decide) (by decide) := by
    refine closure_pair_eq (by decide) (by decide) fun x hx => ?_
    have : ∀ x ∈ s, x = 1 ∨ x = .r 4 ∨ x = .sr 0 ∨ x = .sr 0 * .r 4 := by decide
    rcases this x hx with rfl | rfl | rfl | rfl
    exacts [one_mem _, r4, s0, mul_mem s0 r4]
  rw [e, card_ofF]; rfl

/-- Three distinct abelian subgroups of order 4 generated by the given elements. -/
def Three (G : Type*) [Group G] : Prop :=
  ∃ A B C : Subgroup G, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ (Ab A ∧ Nat.card A = 4) ∧
    (Ab B ∧ Nat.card B = 4) ∧ (Ab C ∧ Nat.card C = 4) ∧
    ∀ D : Subgroup G, Ab D → Nat.card D ≤ 4

lemma le_four {G : Type*} [Group G] (h8 : Nat.card G = 8) (na : ¬ ∀ a b : G, a * b = b * a)
    (D : Subgroup G) (hD : Ab D) : Nat.card D ≤ 4 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨M, le, hM⟩ := (Set.toFinite {B : Subgroup G | Ab B}).exists_le_maximal hD
  have m : MaxAb M := hM
  exact (card_le_of_le le).trans (maxab_eight h8 na m).le

lemma cyc4 {G : Type*} [Group G] (g : G) (h4 : g ^ 4 = 1) (h2 : g ^ 2 ≠ 1) :
    Ab (zpowers g) ∧ Nat.card (zpowers g) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_⟩
  · rw [zpowers_eq_closure]
    refine ab_closure ?_
    rintro x rfl y rfl
    rfl
  · rw [Nat.card_zpowers]
    exact orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4

lemma three_d4 : Three (DihedralGroup 4) := by
  have c8 : Nat.card (DihedralGroup 4) = 8 := DihedralGroup.nat_card
  have na : ¬ ∀ a b : DihedralGroup 4, a * b = b * a := by decide
  have klein (i : ZMod 4) (s : Finset (DihedralGroup 4)) (h1 hm hi)
      (ha : (DihedralGroup.r 2 : DihedralGroup 4) ∈ s) (hb : DihedralGroup.sr i ∈ s)
      (hs : ∀ x ∈ s, x = 1 ∨ x = .r 2 ∨ x = .sr i ∨ x = .sr i * .r 2) (card : s.card = 4)
      (comm : (DihedralGroup.r 2 : DihedralGroup 4) * .sr i = .sr i * .r 2) :
      Subgroup.closure {.r 2, .sr i} = ofF s h1 hm hi ∧ Ab (Subgroup.closure {.r 2, (.sr i : DihedralGroup 4)}) ∧
        Nat.card (Subgroup.closure {.r 2, (.sr i : DihedralGroup 4)}) = 4 := by
    have r : (DihedralGroup.r 2 : DihedralGroup 4) ∈ Subgroup.closure {.r 2, .sr i} :=
      subset_closure (Or.inl rfl)
    have t : (DihedralGroup.sr i : DihedralGroup 4) ∈ Subgroup.closure {.r 2, .sr i} :=
      subset_closure (Or.inr rfl)
    have e : Subgroup.closure {.r 2, .sr i} = ofF s h1 hm hi := by
      refine closure_pair_eq ha hb fun x hx => ?_
      rcases hs x hx with rfl | rfl | rfl | rfl
      exacts [one_mem _, r, t, mul_mem t r]
    refine ⟨e, ab_closure ?_, by rw [e, card_ofF, card]⟩
    rintro x (rfl | rfl) y (rfl | rfl)
    exacts [rfl, comm, comm.symm, rfl]
  have B := klein 0 {.r 0, .r 2, .sr 0, .sr 2} (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have C := klein 1 {.r 0, .r 2, .sr 1, .sr 3} (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have A := cyc4 (DihedralGroup.r 1 : DihedralGroup 4) (by decide) (by decide)
  have ne (j : ZMod 4) : zpowers (DihedralGroup.r 1 : DihedralGroup 4) ≠
      Subgroup.closure {.r 2, .sr j} := by
    intro h
    have m : (DihedralGroup.sr j : DihedralGroup 4) ∈ zpowers (.r 1) :=
      h ▸ subset_closure (Or.inr rfl)
    have r : (DihedralGroup.r 1 : DihedralGroup 4) ∈ zpowers (.r 1) := mem_zpowers _
    have := A.1 _ m _ r
    have no : ∀ j : ZMod 4, (DihedralGroup.sr j : DihedralGroup 4) * .r 1 ≠ .r 1 * .sr j := by
      decide
    exact no j this
  refine ⟨_, _, _, ne 0, ne 1, ?_, A, B.2, C.2, le_four c8 na⟩
  intro h
  have m : (DihedralGroup.sr 1 : DihedralGroup 4) ∈ Subgroup.closure {.r 2, .sr 1} :=
    subset_closure (Or.inr rfl)
  rw [← h, B.1, mem_ofF] at m
  revert m; decide

lemma three_q8 : Three (QuaternionGroup 2) := by
  have c8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have na : ¬ ∀ a b : QuaternionGroup 2, a * b = b * a := by decide
  have A := cyc4 (QuaternionGroup.a 1 : QuaternionGroup 2) (by decide) (by decide)
  have B := cyc4 (QuaternionGroup.xa 0 : QuaternionGroup 2) (by decide) (by decide)
  have C := cyc4 (QuaternionGroup.xa 1 : QuaternionGroup 2) (by decide) (by decide)
  have ne (x y : QuaternionGroup 2) (hy : Ab (zpowers y)) (h : x * y ≠ y * x) :
      zpowers x ≠ zpowers y := fun e => h (hy x (e ▸ mem_zpowers x) y (mem_zpowers y))
  exact ⟨_, _, _, ne _ _ B.1 (by decide), ne _ _ C.1 (by decide), ne _ _ C.1 (by decide),
    A, B, C, le_four c8 na⟩

lemma abel_top (G : Type*) [Group G] (h : ∀ a b : G, a * b = b * a) (A : Subgroup G) :
    MaxAb A ↔ A = ⊤ := by
  constructor
  · intro hA
    exact eq_top_iff.2 fun g _ => max_center hA fun a _ => h a g
  · rintro rfl
    exact ⟨fun x _ y _ => h x y, fun B _ _ => le_top⟩

lemma same_eight (G : Type*) [Group G] (h8 : Nat.card G = 8) (A B : Subgroup G) (hA : MaxAb A)
    (hB : MaxAb B) : Nat.card A = Nat.card B := by
  by_cases h : ∀ a b : G, a * b = b * a
  · rw [(abel_top G h A).1 hA, (abel_top G h B).1 hB]
  · rw [maxab_eight h8 h hA, maxab_eight h8 h hB]

/-- `x.grp.nilpotent.normaliser-condition.09.solution` -/
theorem ex09 :
    -- (a) the witness
    (Nat.card (DihedralGroup 8) = 16 ∧ IsPGroup 2 (DihedralGroup 8) ∧
      MaxAb (Subgroup.closure {.sr 0, (.r 4 : DihedralGroup 8)}) ∧
      Nat.card (Subgroup.closure {.sr 0, (.r 4 : DihedralGroup 8)}) = 4 ∧
      Ab (zpowers (.r 1 : DihedralGroup 8)) ∧ Nat.card (zpowers (.r 1 : DihedralGroup 8)) = 8 ∧
      ∀ A : Subgroup (DihedralGroup 8), MaxAb A ↔
        A = zpowers (.r 1) ∨ ∃ i : ZMod 8, A = Subgroup.closure {.r 4, .sr i}) ∧
    -- no group of order at most 8 serves
    (∀ (G : Type*) [Group G], (Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 4 ∨ Nat.card G = 8) →
      ∀ A B : Subgroup G, MaxAb A → Ab B → Nat.card B ≤ Nat.card A) ∧
    -- (b)
    (Three (DihedralGroup 4) ∧ Three (QuaternionGroup 2)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 8 →
      ((¬ ∀ a b : G, a * b = b * a) →
        Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2)) ∧
      ((∀ a b : G, a * b = b * a) → ∀ A : Subgroup G, MaxAb A ↔ A = ⊤) ∧
      ((¬ ∀ a b : G, a * b = b * a) → ∀ A : Subgroup G, MaxAb A → Nat.card A = 4) ∧
      (∀ A B : Subgroup G, MaxAb A → MaxAb B → Nat.card A = Nat.card B)) := by
  refine ⟨?_, ?_, ⟨three_d4, three_q8⟩, ?_⟩
  · have c16 : Nat.card (DihedralGroup 8) = 16 := DihedralGroup.nat_card
    have e : Subgroup.closure {.sr 0, (.r 4 : DihedralGroup 8)} = Bsub 0 := by rw [Set.pair_comm]; rfl
    refine ⟨c16, IsPGroup.of_card (n := 4) c16, e ▸ Bsub_max 0, e ▸ card_Bsub0, Cab, ?_, maxab_d8⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime_pow (p := 2) (n := 2) (by decide) (by decide)
  · intro G _ h A B hA hB
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    by_cases ha : ∀ a b : G, a * b = b * a
    · rw [(abel_top G ha A).1 hA, card_top]
      exact card_le_card_group B
    · have h8 : Nat.card G = 8 := by
        rcases h with h | h | h | h
        exacts [absurd (ab_of_card_le_four (Or.inl h)) ha,
          absurd (ab_of_card_le_four (Or.inr (Or.inl h))) ha,
          absurd (ab_of_card_le_four (Or.inr (Or.inr h))) ha, h]
      rw [maxab_eight h8 ha hA]
      exact le_four h8 ha B hB
  · intro G _ h8
    refine ⟨fun na => ?_, fun h A => abel_top G h A, fun na A => maxab_eight h8 na, same_eight G h8⟩
    rcases (Arche.Lessons.Astra.PgroupsOrderPCubed1.Eight.certificate h8).1.complete with
      e | e | e | h | h
    · obtain ⟨f⟩ := e
      exact absurd (fun a b => f.injective (by rw [map_mul, map_mul, mul_comm])) na
    · obtain ⟨f⟩ := e
      exact absurd (fun a b => f.injective (by rw [map_mul, map_mul, mul_comm])) na
    · obtain ⟨f⟩ := e
      exact absurd (fun a b => f.injective (by rw [map_mul, map_mul, mul_comm])) na
    · exact Or.inl h
    · exact Or.inr h

/-! ### Exercise 10 -/

lemma abelian_normal (p n a0 : ℕ) (hp : p.Prime) (G : Type*) [Group G]
    (hG : Nat.card G = p ^ n) (h : ∀ a, n ≤ a * (a + 1) / 2 → a0 ≤ a) :
    ∃ A : Subgroup G, A.Normal ∧ Ab A ∧ p ^ a0 ≤ Nat.card A := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ pow_ne_zero _ hp.ne_zero)
  have : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  have m := Arche.Lessons.Nilpotent.MaximalAbelianNormal.maximalAbelianNormal G
  obtain ⟨A, hA⟩ := m.1
  have dvd := card_subgroup_dvd_card A
  rw [hG] at dvd
  obtain ⟨a, -, e⟩ := (Nat.dvd_prime_pow hp).1 dvd
  refine ⟨A, hA.prop.1, hA.prop.2, ?_⟩
  rw [e]
  exact Nat.pow_le_pow_right hp.pos (h a ((m.2 A hA).2.2 p n a hp hG e))

/-- `x.grp.nilpotent.normaliser-condition.10.solution` -/
theorem ex10 (p : ℕ) (hp : p.Prime) (G : Type*) [Group G] :
    (Nat.card G = p ^ 6 → ∃ A : Subgroup G, A.Normal ∧ Ab A ∧ p ^ 3 ≤ Nat.card A) ∧
    (Nat.card G = p ^ 10 → ∃ A : Subgroup G, A.Normal ∧ Ab A ∧ p ^ 4 ≤ Nat.card A) ∧
    (Nat.card G = p ^ 11 → ∃ A : Subgroup G, A.Normal ∧ Ab A ∧ p ^ 5 ≤ Nat.card A) ∧
    (∀ n, Nat.card G = p ^ n → ∃ A : Subgroup G, A.Normal ∧ Ab A ∧
      ∃ a : ℕ, Nat.card A = p ^ a ∧ n ≤ a * (a + 1) / 2 ∧
        Real.sqrt (2 * n) - 1 / 2 ≤ a) := by
  have small (n a0 : ℕ) (hb : ∀ a < a0, a * (a + 1) / 2 < n) :
      ∀ a, n ≤ a * (a + 1) / 2 → a0 ≤ a := by
    intro a h
    by_contra hc
    exact absurd h (not_le.2 (hb a (not_le.1 hc)))
  refine ⟨fun h => abelian_normal p 6 3 hp G h (small _ _ (by decide)),
    fun h => abelian_normal p 10 4 hp G h (small _ _ (by decide)),
    fun h => abelian_normal p 11 5 hp G h (small _ _ (by decide)), fun n hG => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ pow_ne_zero _ hp.ne_zero)
  have : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  have m := Arche.Lessons.Nilpotent.MaximalAbelianNormal.maximalAbelianNormal G
  obtain ⟨A, hA⟩ := m.1
  have dvd := card_subgroup_dvd_card A
  rw [hG] at dvd
  obtain ⟨a, -, e⟩ := (Nat.dvd_prime_pow hp).1 dvd
  have le := (m.2 A hA).2.2 p n a hp hG e
  refine ⟨A, hA.prop.1, hA.prop.2, a, e, le, ?_⟩
  have h2 : 2 * n ≤ a * (a + 1) := by omega
  have h3 : (2 * n : ℝ) ≤ (a + 1 / 2) ^ 2 := by
    have : ((2 * n : ℕ) : ℝ) ≤ ((a * (a + 1) : ℕ) : ℝ) := Nat.cast_le.2 h2
    push_cast at this
    nlinarith
  have := Real.sqrt_le_sqrt h3
  rw [Real.sqrt_sq (by positivity)] at this
  linarith

/-! ### Exercise 11 -/

/-- The Prüfer 2-group `ℤ[1/2]/ℤ`, as the elements of `ℚ/ℤ` of 2-power order. -/
def Prufer : AddSubgroup (AddCircle (1 : ℚ)) where
  carrier := {x | ∃ k : ℕ, 2 ^ k • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [smul_add, pow_add, mul_comm, mul_smul, hk, mul_comm, mul_smul, hl, smul_zero, smul_zero,
      add_zero]
  neg_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by rw [smul_neg, hk, neg_zero]⟩

/-- The class of `q`. -/
abbrev cl (q : ℚ) : AddCircle (1 : ℚ) := (q : AddCircle (1 : ℚ))

lemma cl_int (m : ℤ) : cl m = 0 := by
  rw [cl, AddCircle.coe_eq_zero_iff]
  exact ⟨m, by simp⟩

/-- `Prufer` is the image of the dyadic rationals. -/
lemma mem_Prufer (x : AddCircle (1 : ℚ)) :
    x ∈ Prufer ↔ ∃ (m : ℤ) (k : ℕ), x = cl (m / 2 ^ k) := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    change 2 ^ k • cl q = 0 at hk
    rw [cl, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hk
    obtain ⟨m, hm⟩ := hk
    refine ⟨m, k, congrArg cl ?_⟩
    simp at hm
    field_simp
    linarith
  · rintro ⟨m, k, rfl⟩
    refine ⟨k, ?_⟩
    rw [cl, ← AddCircle.coe_nsmul]
    have : (2 ^ k : ℕ) • ((m : ℚ) / 2 ^ k) = m := by
      rw [nsmul_eq_mul]; push_cast; field_simp
    rw [this]
    exact cl_int m

lemma halve (a : Prufer) : ∃ b : Prufer, a = 2 • b := by
  obtain ⟨m, k, h⟩ := (mem_Prufer _).1 a.2
  refine ⟨⟨cl (m / 2 ^ (k + 1)), (mem_Prufer _).2 ⟨m, k + 1, rfl⟩⟩, Subtype.ext ?_⟩
  change (a : AddCircle (1 : ℚ)) = 2 • cl (m / 2 ^ (k + 1))
  rw [h, cl, cl, ← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul, pow_succ]; push_cast; field_simp

lemma ord (a : Prufer) : ∃ k : ℕ, 2 ^ k • a = 0 := by
  obtain ⟨k, hk⟩ := a.2
  exact ⟨k, Subtype.ext hk⟩

lemma no_prime_index (K : AddSubgroup Prufer) : ¬ K.index.Prime := by
  intro hp
  have mul (a : Prufer) : K.index • a ∈ K := K.nsmul_index_mem a
  have : K = ⊤ := by
    rw [eq_top_iff]
    intro a _
    rcases hp.eq_two_or_odd' with h | h
    · obtain ⟨b, rfl⟩ := halve a
      exact h ▸ mul b
    · obtain ⟨k, hk⟩ := ord a
      have co : Nat.Coprime K.index (2 ^ k) :=
        (Nat.coprime_two_right.2 h).pow_right k
      have bz := Nat.gcd_eq_gcd_ab K.index (2 ^ k)
      rw [co] at bz
      have : a = K.index.gcdA (2 ^ k) • (K.index • a) + K.index.gcdB (2 ^ k) • (2 ^ k • a) := by
        rw [← natCast_zsmul a K.index, ← natCast_zsmul a (2 ^ k), smul_smul, smul_smul, ← add_smul,
          mul_comm, mul_comm (K.index.gcdB _), ← bz]
        simp
      rw [this, hk, smul_zero, add_zero]
      exact K.zsmul_mem (mul a) _
  rw [this, AddSubgroup.index_top] at hp
  exact Nat.not_prime_one hp

/-- The finite subgroup `A_k`. -/
def Ak (k : ℕ) : AddSubgroup Prufer where
  carrier := {x | 2 ^ k • x = 0}
  zero_mem' := smul_zero _
  add_mem' {x y} hx hy := by
    change 2 ^ k • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  neg_mem' {x} hx := by
    change 2 ^ k • (-x) = 0
    rw [smul_neg, hx, neg_zero]

def gk (k : ℕ) : Prufer := ⟨cl (1 / 2 ^ k), (mem_Prufer _).2 ⟨1, k, by simp⟩⟩

lemma gk_zero_iff (k j : ℕ) : 2 ^ j • gk k = 0 ↔ k ≤ j := by
  rw [← ZeroMemClass.coe_eq_zero]
  change 2 ^ j • cl (1 / 2 ^ k) = 0 ↔ k ≤ j
  rw [cl, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    by_contra hc
    have hk : k = j + (k - j) := by omega
    rw [hk, pow_add] at hm
    have e : (m : ℚ) * 2 ^ (k - j) = 1 := by
      simp at hm
      rw [hm]; field_simp
    have e' : m * 2 ^ (k - j) = 1 := by exact_mod_cast e
    have d : (2 : ℤ) ∣ 1 := e' ▸ dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) m
    omega
  · intro h
    refine ⟨2 ^ (j - k), ?_⟩
    have hj : j = k + (j - k) := by omega
    conv_rhs => rw [hj, pow_add]
    simp
    field_simp

/-- An element of exact order `2^k` generates `A_k`. -/
lemma Ak_le (k : ℕ) (K : AddSubgroup Prufer) (x : Prufer) (hx : x ∈ K) (h0 : 2 ^ k • x = 0)
    (h1 : ∀ j < k, 2 ^ j • x ≠ 0) : Ak k ≤ K := by
  have form (y : Prufer) (hy : 2 ^ k • y = 0) : ∃ m : ℤ, y = m • gk k := by
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (y : AddCircle (1 : ℚ))
    change cl q = y at hq
    have h := congrArg Subtype.val hy
    change 2 ^ k • (y : AddCircle (1 : ℚ)) = 0 at h
    rw [← hq, cl, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, Subtype.ext ?_⟩
    change (y : AddCircle (1 : ℚ)) = m • cl (1 / 2 ^ k)
    rw [← hq, cl, cl, ← AddCircle.coe_zsmul]
    congr 1
    simp at hm ⊢
    field_simp
    linarith
  intro y hy
  obtain ⟨m, rfl⟩ := form x h0
  have gK : gk k ∈ K := by
    rcases Nat.eq_zero_or_pos k with rfl | kpos
    · have : gk 0 = 0 := by
        have := (gk_zero_iff 0 0).2 le_rfl
        simpa using this
      rw [this]; exact K.zero_mem
    have odd : Odd m := by
      rw [← Int.not_even_iff_odd]
      rintro ⟨t, rfl⟩
      apply h1 (k - 1) (by omega)
      have : 2 ^ (k - 1) • ((t + t) • gk k) = t • (2 ^ k • gk k) := by
        rw [← natCast_zsmul, ← natCast_zsmul (gk k), smul_smul, smul_smul]
        congr 1
        have : (2 : ℤ) ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ]; congr 1; omega
        push_cast
        rw [this]; ring
      rw [this, (gk_zero_iff k k).2 le_rfl, smul_zero]
    have co : IsCoprime m (2 ^ k) := by
      refine IsCoprime.pow_right ?_
      obtain ⟨t, rfl⟩ := odd
      exact ⟨1, -t, by ring⟩
    obtain ⟨u, v, e⟩ := co
    have z : ((2 : ℤ) ^ k) • gk k = 0 := by
      have := (gk_zero_iff k k).2 le_rfl
      rw [← natCast_zsmul] at this
      exact_mod_cast this
    have : gk k = u • (m • gk k) + v • (((2 : ℤ) ^ k) • gk k) := by
      rw [smul_smul, smul_smul, ← add_smul, e, one_smul]
    rw [this, z, smul_zero, add_zero]
    exact K.zsmul_mem hx u
  obtain ⟨n, rfl⟩ := form y hy
  exact K.zsmul_mem gK n

lemma proper_is_Ak (K : AddSubgroup Prufer) (hK : K ≠ ⊤) : ∃ k, K = Ak k := by
  classical
  let o (x : Prufer) := Nat.find (ord x)
  have o0 (x : Prufer) : 2 ^ o x • x = 0 := Nat.find_spec (ord x)
  have o1 (x : Prufer) : ∀ j < o x, 2 ^ j • x ≠ 0 := fun j hj => Nat.find_min (ord x) hj
  have mono (x : Prufer) (i j : ℕ) (h : i ≤ j) (hx : 2 ^ i • x = 0) : 2 ^ j • x = 0 := by
    have : j = (j - i) + i := by omega
    rw [this, pow_add, mul_smul, hx, smul_zero]
  have bdd : ∃ N, ∀ x ∈ K, o x ≤ N := by
    by_contra h
    push_neg at h
    apply hK
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, hx, lt⟩ := h (o y)
    exact Ak_le (o x) K x hx (o0 x) (o1 x) (mono y _ _ lt.le (o0 y))
  obtain ⟨N, hN⟩ := bdd
  let S := {n | ∃ x ∈ K, o x = n}
  have fin : S.Finite := (Set.finite_Iic N).subset (by rintro n ⟨x, hx, rfl⟩; exact hN x hx)
  have ne : S.Nonempty := ⟨o 0, 0, K.zero_mem, rfl⟩
  obtain ⟨k, ⟨x, hx, rfl⟩, max⟩ := Set.exists_max_image S id fin ne
  refine ⟨o x, le_antisymm (fun y hy => ?_) (Ak_le (o x) K x hx (o0 x) (o1 x))⟩
  exact mono y _ _ (max _ ⟨y, hy, rfl⟩) (o0 y)

lemma Ak_lt (k : ℕ) : Ak k < Ak (k + 1) := by
  refine lt_of_le_of_ne (fun x (hx : 2 ^ k • x = 0) => ?_) fun h => ?_
  · change 2 ^ (k + 1) • x = 0
    rw [pow_succ', mul_smul, hx, smul_zero]
  · have : gk (k + 1) ∈ Ak k := h ▸ (gk_zero_iff (k + 1) (k + 1)).2 le_rfl
    have := (gk_zero_iff (k + 1) k).1 this
    omega

lemma Ak_finite (k : ℕ) : (Ak k : Set Prufer).Finite := by
  have : (Ak k : Set Prufer) ⊆ (fun m : ℕ => m • gk k) '' Set.Iio (2 ^ k) := by
    intro y hy
    have le : Ak k ≤ AddSubgroup.zmultiples (gk k) :=
      Ak_le k _ (gk k) (AddSubgroup.mem_zmultiples _) ((gk_zero_iff k k).2 le_rfl)
        fun j hj h => by
          have := (gk_zero_iff k j).1 h
          omega
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (le hy)
    have z : ((2 : ℤ) ^ k) • gk k = 0 := by
      have := (gk_zero_iff k k).2 le_rfl
      rw [← natCast_zsmul] at this
      exact_mod_cast this
    have pos : (0 : ℤ) < 2 ^ k := by positivity
    have nn := Int.emod_nonneg n pos.ne'
    have lt := Int.emod_lt_of_pos n pos
    refine ⟨(n % 2 ^ k).toNat, ?_, ?_⟩
    · have : ((n % 2 ^ k).toNat : ℤ) < 2 ^ k := by rw [Int.toNat_of_nonneg nn]; exact lt
      exact_mod_cast this
    · change (n % 2 ^ k).toNat • gk k = n • gk k
      rw [← natCast_zsmul, Int.toNat_of_nonneg nn]
      conv_rhs => rw [← Int.emod_add_ediv_mul n (2 ^ k), add_smul, mul_smul, z, smul_zero,
        add_zero]
  exact ((Set.finite_Iio _).image _).subset this

/-- `x.grp.nilpotent.normaliser-condition.11.solution` -/
theorem ex11 :
    (∀ (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G] (H : Subgroup G), H ≠ ⊤ →
      ∃ M : Subgroup G, H ≤ M ∧ IsCoatom M ∧ M.Normal ∧ M.index.Prime) ∧
    ((∀ (m : ℤ) (k : ℕ), cl (m / 2 ^ k) ∈ Prufer) ∧
      (∀ x ∈ Prufer, ∃ (m : ℤ) (k : ℕ), x = cl (m / 2 ^ k)) ∧
      (∀ a : Prufer, ∃ b : Prufer, a = 2 • b) ∧
      Group.IsNilpotent (Multiplicative Prufer) ∧
      (⊥ : AddSubgroup Prufer) ≠ ⊤ ∧
      (∀ K : AddSubgroup Prufer, ¬ K.index.Prime) ∧
      (∀ K : AddSubgroup Prufer, ¬ IsCoatom K) ∧
      (∀ K : AddSubgroup Prufer, K ≠ ⊤ → ∃ k, K = Ak k) ∧
      (∀ k, (Ak k : Set Prufer).Finite ∧ Ak k < Ak (k + 1))) := by
  refine ⟨fun G _ _ _ H hH => ?_, fun m k => (mem_Prufer _).2 ⟨m, k, rfl⟩,
    fun x => (mem_Prufer x).1, halve, inferInstance, ?_, no_prime_index, ?_, proper_is_Ak,
    fun k => ⟨Ak_finite k, Ak_lt k⟩⟩
  · obtain h | ⟨M, hM, le⟩ := eq_top_or_exists_le_coatom H
    · exact absurd h hH
    have := Arche.Lessons.Nilpotent.SupplementsAndMaximalSubgroups.normaliser_of_a_maximal_subgroup
      G M hM
    exact ⟨M, le, hM, this.1, this.2.1⟩
  · intro h
    have : gk 1 ∈ (⊥ : AddSubgroup Prufer) := h ▸ AddSubgroup.mem_top _
    rw [AddSubgroup.mem_bot] at this
    have := (gk_zero_iff 1 0).1 (by simpa using this)
    omega
  · intro K hK
    obtain ⟨k, rfl⟩ := proper_is_Ak K hK.1
    have := hK.2 _ (Ak_lt k)
    have m : gk (k + 2) ∈ Ak (k + 1) := this ▸ AddSubgroup.mem_top _
    have := (gk_zero_iff (k + 2) (k + 1)).1 m
    omega

/-! ### Exercise 12 -/

lemma z0 (j : ZMod 0) (h : -(2 * j) = 0 ∨ 2 * j = 0) : j = 0 := by
  change ℤ at j
  change -(2 * j) = 0 ∨ 2 * j = (0 : ℤ) at h
  change j = (0 : ℤ)
  omega

/-- The rotation `r^a` of `D_∞`. -/
def R (a : ℤ) : DihedralGroup 0 := .r a

lemma R_zpow (a k : ℤ) : R a ^ k = R (a * k) := by
  have h (m : ℤ) : (DihedralGroup.r 1 : DihedralGroup 0) ^ m = R m := DihedralGroup.r_one_zpow m
  rw [← h a, ← zpow_mul, h]

lemma mem_R (a x : ℤ) : R x ∈ zpowers (R a) ↔ a ∣ x := by
  rw [mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [R_zpow] at hk
    exact ⟨k, (DihedralGroup.r.inj hk).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, R_zpow a k⟩

def f3 : DihedralGroup 0 →* DihedralGroup 3 where
  toFun
    | .r i => .r (ZMod.castHom (dvd_zero 3) (ZMod 3) i)
    | .sr i => .sr (ZMod.castHom (dvd_zero 3) (ZMod 3) i)
  map_one' := by
    change DihedralGroup.r (ZMod.castHom (dvd_zero 3) (ZMod 3) 0) = .r 0
    rw [map_zero]
  map_mul' := by
    rintro (a | a) (b | b)
    · change DihedralGroup.r _ = DihedralGroup.r _
      rw [map_add]
    · change DihedralGroup.sr _ = DihedralGroup.sr _
      rw [map_sub]
    · change DihedralGroup.sr _ = DihedralGroup.sr _
      rw [map_add]
    · change DihedralGroup.r _ = DihedralGroup.r _
      rw [map_sub]

lemma f3_surj : Function.Surjective f3 := by
  rintro (a | a) <;> obtain ⟨b, hb⟩ := ZMod.intCast_surjective a
  · exact ⟨.r b, congrArg DihedralGroup.r ((map_intCast _ b).trans hb)⟩
  · exact ⟨.sr b, congrArg DihedralGroup.sr ((map_intCast _ b).trans hb)⟩

lemma lcs (n : ℕ) : lowerCentralSeries (⊤ : Subgroup (DihedralGroup 0)) (n + 1) =
    zpowers (R (2 ^ (n + 1))) := by
  have inv_r (k : ℤ) : (R k)⁻¹ = R (-k) := rfl
  have rr (a b : ℤ) : R a * R b = R (a + b) := rfl
  have c1 (k j : ℤ) : ⁅R k, (DihedralGroup.sr j : DihedralGroup 0)⁆ = R (2 * k) := by
    have e : ⁅R k, (DihedralGroup.sr j : DihedralGroup 0)⁆ = R (j - (j - k + -k)) := by
      rw [commutatorElement_def]; rfl
    rw [e]; congr 1; omega
  have c2 (k j : ℤ) : ⁅(DihedralGroup.sr j : DihedralGroup 0), R k⁆ = R (-(2 * k)) := by
    rw [← commutatorElement_inv, c1, inv_r]
  have c3 (a b : ℤ) : ⁅R a, R b⁆ = 1 := by
    rw [commutatorElement_eq_one_iff_mul_comm, rr, rr, add_comm]
  have c4 (i j : ℤ) : ⁅(DihedralGroup.sr i : DihedralGroup 0), .sr j⁆ = R (2 * (j - i)) := by
    have e : ⁅(DihedralGroup.sr i : DihedralGroup 0), .sr j⁆ = R (j - (i - (j - i))) := by
      rw [commutatorElement_def]; rfl
    rw [e]; congr 1; omega
  have gen (k : ℤ) : R (2 * k) = ⁅R k, (DihedralGroup.sr 0 : DihedralGroup 0)⁆ := (c1 k 0).symm
  induction n with
  | zero =>
    change ⁅(⊤ : Subgroup (DihedralGroup 0)), ⊤⁆ = zpowers (R (2 ^ 1))
    rw [pow_one]
    refine le_antisymm ?_ (zpowers_le.2 ?_)
    · rw [commutator_le]
      rintro (a | a) - (b | b) -
      · exact Eq.subst (motive := (· ∈ zpowers (R 2))) (c3 a b).symm (one_mem _)
      · exact Eq.subst (motive := (· ∈ zpowers (R 2))) (c1 a b).symm
          ((mem_R _ _).2 (dvd_mul_right _ _))
      · exact Eq.subst (motive := (· ∈ zpowers (R 2))) (c2 b a).symm
          ((mem_R _ _).2 (dvd_mul_right _ _).neg_right)
      · exact Eq.subst (motive := (· ∈ zpowers (R 2))) (c4 a b).symm
          ((mem_R _ _).2 (dvd_mul_right _ _))
    · have h := gen 1
      rw [mul_one] at h
      rw [h]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
  | succ n ih =>
    change ⁅lowerCentralSeries (⊤ : Subgroup (DihedralGroup 0)) (n + 1), ⊤⁆ = _
    rw [ih]
    refine le_antisymm ?_ (zpowers_le.2 ?_)
    · rw [commutator_le]
      intro x hx g _
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
      rw [R_zpow]
      rcases g with b | b
      · exact Eq.subst (motive := (· ∈ zpowers (R (2 ^ (n + 1 + 1))))) (c3 _ b).symm (one_mem _)
      · refine Eq.subst (motive := (· ∈ zpowers (R (2 ^ (n + 1 + 1))))) (c1 _ b).symm
          ((mem_R _ _).2 ?_)
        rw [pow_succ' (2 : ℤ) (n + 1)]
        exact mul_dvd_mul_left 2 (dvd_mul_right _ _)
    · rw [pow_succ' (2 : ℤ) (n + 1), gen]
      exact commutator_mem_commutator (mem_zpowers _) (mem_top _)

/-- `x.grp.nilpotent.normaliser-condition.12.solution` -/
theorem ex12 :
    -- (a) is false
    (∀ H : Subgroup (DihedralGroup 0), H = zpowers (.sr 0) →
      H ≠ ⊤ ∧ normalizer (H : Set (DihedralGroup 0)) = H) ∧
    -- (b) is false
    (∀ M : Subgroup (DihedralGroup 0), M = Subgroup.closure {.r 3, .sr 0} →
      IsCoatom M ∧ ¬ M.Normal ∧ M.index = 3) ∧
    -- hence not nilpotent, in agreement with the lower central series
    (¬ Group.IsNilpotent (DihedralGroup 0) ∧
      ∀ n : ℕ, 1 ≤ n → lowerCentralSeries (⊤ : Subgroup (DihedralGroup 0)) n =
        zpowers (R (2 ^ n)) ∧ lowerCentralSeries (⊤ : Subgroup (DihedralGroup 0)) n ≠ ⊥) := by
  have partA : (zpowers (.sr 0 : DihedralGroup 0)) ≠ ⊤ ∧
      normalizer ((zpowers (.sr 0 : DihedralGroup 0)) : Set (DihedralGroup 0)) =
        zpowers (.sr 0) := by
    have two : (DihedralGroup.sr 0 : DihedralGroup 0) * .sr 0 = 1 := DihedralGroup.sr_mul_self 0
    have mem (x : DihedralGroup 0) (hx : x ∈ zpowers (.sr 0 : DihedralGroup 0)) :
        x = 1 ∨ x = .sr 0 := by
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
      have s2 : (DihedralGroup.sr 0 : DihedralGroup 0) ^ (2 : ℤ) = 1 := by rw [zpow_two, two]
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · left; rw [zpow_mul, s2, one_zpow]
      · right; rw [zpow_add, zpow_mul, s2, one_zpow, one_mul, zpow_one]
    constructor
    · intro h
      have : R 1 ∈ zpowers (.sr 0 : DihedralGroup 0) := h ▸ mem_top _
      rcases mem _ this with e | e
      · change DihedralGroup.r (1 : ℤ) = R 0 at e
        exact one_ne_zero (DihedralGroup.r.inj e)
      · cases e
    · refine le_antisymm (fun x hx => ?_) le_normalizer
      have h := (mem_normalizer_iff.1 hx (.sr 0)).1 (mem_zpowers _)
      rcases mem _ h with e | e
      · rw [conj_eq_one_iff] at e; cases e
      rw [mul_inv_eq_iff_eq_mul] at e
      cases x with
      | r j =>
        rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at e
        have := z0 j (Or.inr (by
          have h := DihedralGroup.sr.inj e
          change ℤ at j
          change (0 : ℤ) - j = 0 + j at h
          change 2 * j = (0 : ℤ)
          omega))
        subst this
        exact one_mem _
      | sr j =>
        rw [DihedralGroup.sr_mul_sr, DihedralGroup.sr_mul_sr] at e
        have := z0 j (Or.inr (by
          have h := DihedralGroup.r.inj e
          change ℤ at j
          change (0 : ℤ) - j = j - 0 at h
          change 2 * j = (0 : ℤ)
          omega))
        subst this
        exact mem_zpowers _
  refine ⟨fun H hH => hH ▸ partA, ?_, ?_, ?_⟩
  · intro M hM
    let T : Subgroup (DihedralGroup 3) := zpowers (.sr 0)
    have r3 : (DihedralGroup.r 3 : DihedralGroup 0) ∈ M := hM ▸ subset_closure (Or.inl rfl)
    have s0 : (DihedralGroup.sr 0 : DihedralGroup 0) ∈ M :=
      hM ▸ subset_closure (Or.inr rfl)
    have Tmem (y : DihedralGroup 3) (hy : y ∈ T) : y = 1 ∨ y = .sr 0 := by
      have : ∀ k : Fin 2, (DihedralGroup.sr 0 : DihedralGroup 3) ^ (k : ℕ) = 1 ∨
          (DihedralGroup.sr 0 : DihedralGroup 3) ^ (k : ℕ) = .sr 0 := by decide
      have o : orderOf (DihedralGroup.sr 0 : DihedralGroup 3) = 2 := DihedralGroup.orderOf_sr 0
      obtain ⟨k, hk⟩ := (IsOfFinOrder.mem_powers_iff_mem_zpowers
        (isOfFinOrder_of_finite _)).2 hy
      rw [← hk]
      change (DihedralGroup.sr 0 : DihedralGroup 3) ^ k = 1 ∨
        (DihedralGroup.sr 0 : DihedralGroup 3) ^ k = .sr 0
      rw [← pow_mod_orderOf, o]
      exact this ⟨k % 2, Nat.mod_lt _ (by omega)⟩
    have rot (i : ℤ) (hi : (3 : ℤ) ∣ i) : R i ∈ M := by
      have le : zpowers (R 3) ≤ M := zpowers_le.2 r3
      exact le ((mem_R 3 i).2 hi)
    have cast0 (i : ℤ) (h : ZMod.castHom (dvd_zero 3) (ZMod 3) (i : ZMod 0) = 0) :
        (3 : ℤ) ∣ i := by
      have h' : ((i : ℤ) : ZMod 3) = 0 := (map_intCast _ i).symm.trans h
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd i 3).1 h'
    have Meq : M = T.comap f3 := by
      refine le_antisymm (hM.le.trans ((Subgroup.closure_le _).2 ?_)) fun x hx => ?_
      · rintro x (rfl | rfl)
        · have : f3 (.r 3) = 1 := by
            change DihedralGroup.r (ZMod.castHom (dvd_zero 3) (ZMod 3) 3) = .r 0
            rw [map_ofNat]; rfl
          change f3 (.r 3) ∈ T
          rw [this]; exact one_mem _
        · have : f3 (.sr 0) = .sr 0 := by
            change DihedralGroup.sr (ZMod.castHom (dvd_zero 3) (ZMod 3) 0) = .sr 0
            rw [map_zero]
          change f3 (.sr 0) ∈ T
          rw [this]; exact mem_zpowers _
      · rcases Tmem _ hx with e | e
        · cases x with
          | r i =>
            exact rot i (cast0 i (DihedralGroup.r.inj (e.trans DihedralGroup.one_def)))
          | sr i => cases e.trans DihedralGroup.one_def
        · cases x with
          | r i => cases e
          | sr i =>
            have h := rot i (cast0 i (DihedralGroup.sr.inj e))
            have : DihedralGroup.sr i = .sr 0 * R i := by
              change _ = DihedralGroup.sr 0 * DihedralGroup.r i
              rw [DihedralGroup.sr_mul_r, zero_add]
            exact this ▸ mul_mem s0 h
    have idx : M.index = 3 := by
      rw [Meq, index_comap_of_surjective _ f3_surj]
      have h := card_mul_index T
      rw [Nat.card_zpowers, DihedralGroup.orderOf_sr, DihedralGroup.nat_card] at h
      omega
    refine ⟨⟨fun h => ?_, fun K hK => ?_⟩, fun h => ?_, idx⟩
    · rw [h, index_top] at idx; omega
    · have m := relIndex_mul_index hK.le
      rw [idx] at m
      rcases Nat.prime_three.eq_one_or_self_of_dvd _ (Dvd.intro_left _ m) with e | e
      · exact index_eq_one.1 e
      · rw [e] at m
        have : M.relIndex K = 1 := by omega
        exact absurd (relIndex_eq_one.1 this) (not_le_of_gt hK)
    · have h2 := h.conj_mem _ s0 (R 1)
      rw [Meq, mem_comap] at h2
      have e : R 1 * .sr 0 * (R 1)⁻¹ = (.sr (-2 : ℤ) : DihedralGroup 0) := rfl
      rw [e] at h2
      have v : f3 (.sr (-2 : ℤ)) = .sr 1 := by
        have m2 : ZMod.castHom (dvd_zero 3) (ZMod 3) (-2 : ZMod 0) = 1 := by
          rw [map_neg, map_ofNat]; decide
        exact congrArg DihedralGroup.sr m2
      rw [v] at h2
      rcases Tmem _ h2 with e | e
      · cases e.trans DihedralGroup.one_def
      · exact absurd (DihedralGroup.sr.inj e) (by decide)
  · intro h
    exact (Group.normalizerCondition_of_isNilpotent _ (lt_top_iff_ne_top.2 partA.1)).ne'
      partA.2
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine ⟨lcs m, fun h => ?_⟩
    rw [lcs, zpowers_eq_bot] at h
    change DihedralGroup.r (2 ^ (m + 1) : ℤ) = R 0 at h
    exact pow_ne_zero (m + 1) two_ne_zero (DihedralGroup.r.inj h)

/-! ### Exercise 13 -/

/-- `x.grp.nilpotent.normaliser-condition.13.solution` -/
theorem ex13 :
    (∀ (Q : Type*) [Group Q] [Nontrivial Q], (∀ K : Subgroup Q, K = ⊥ ∨ K = ⊤) →
      IsCyclic Q ∧ Finite Q ∧ (Nat.card Q).Prime) ∧
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G] (M : Subgroup G), IsCoatom M →
      M.Normal ∧ M.index.Prime) := by
  refine ⟨fun Q _ _ h => ?_, fun G _ _ M hM => ?_⟩
  · have := Arche.Lessons.Nilpotent.SupplementsAndMaximalSubgroups.prime_of_two_subgroups h
    exact ⟨this.1, Nat.finite_of_card_ne_zero this.2.ne_zero, this.2⟩
  · have := Arche.Lessons.Nilpotent.SupplementsAndMaximalSubgroups.normaliser_of_a_maximal_subgroup
      G M hM
    exact ⟨this.1, this.2.1⟩

end Arche.Lessons.Sol.L6.B29
