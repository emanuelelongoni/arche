import Mathlib
import Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Levels
import Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Solvable
import Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Orders
import Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Fixed
import Arche.Lessons.CertFour.LinEuclidean.HeisenbergIntegers

/-!
Certificates for the worked solutions of the exercises on unitriangular and Heisenberg groups.
`heis R` is the Heisenberg group of triples; `heis_eq_U` identifies it with `U_3(R)`.
-/

namespace Arche.Lessons.Sol.L4.B40

open Matrix Subgroup
open scoped MatrixGroups commutatorElement
open Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Shared
open Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Powers
open Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1
open Arche.Lessons.CertFour.LinEuclidean.HeisenbergGroup

abbrev Bo (F : Type*) [Field F] (n : ℕ) := Solvable.B F n
abbrev emb (F : Type*) [Field F] (n : ℕ) := Solvable.emb F n

lemma heis_eq_U (R : Type*) [CommRing R] : heis R = U R 3 := by
  ext g
  constructor
  · rintro ⟨a, b, c, h⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [h]; fin_cases i <;> fin_cases j <;> simp [tri] at hij ⊢
    · rw [h]; fin_cases i <;> simp [tri]
  · rintro ⟨h0, h1⟩
    refine ⟨g.val 0 1, g.val 1 2, g.val 0 2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tri, h1, h0 1 0 (by decide), h0 2 0 (by decide),
      h0 2 1 (by decide)]

lemma card_heis (F : Type*) [CommRing F] : Nat.card (heis F) = Nat.card F ^ 3 := by
  rw [← Nat.card_congr (Arche.Lessons.CertFour.LinEuclidean.HeisenbergPowers.triples F),
    Nat.card_prod, Nat.card_prod]
  ring

set_option linter.unusedSectionVars false
section counting
variable (F : Type*) [Field F] [Finite F]

lemma level_one (n : ℕ) : level F n 1 = ⊤ := by
  rw [eq_top_iff]; intro g _; exact unit g

lemma card_level (n k : ℕ) (hk : 1 ≤ k) :
    Nat.card (level F n k) = (Nat.card F) ^ ((n - k) * (n - k + 1) / 2) :=
  Levels.count n k hk

lemma card_U (n : ℕ) : Nat.card (U F n) = (Nat.card F) ^ ((n - 1) * (n - 1 + 1) / 2) := by
  rw [← card_level F n 1 le_rfl, level_one]
  exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm

lemma card_B (n : ℕ) :
    Nat.card (Bo F n) = (Nat.card F - 1) ^ n * (Nat.card F) ^ ((n - 1) * (n - 1 + 1) / 2) := by
  have h := card_ker_mul_card_of_surjective (f := Solvable.diagMap F n)
    (Arche.Lessons.Astra.LinearGlAndSl1.Split.onto _ _)
  have e : Nat.card (Solvable.diagMap F n).ker = Nat.card (U F n) := by
    rw [← Solvable.range]
    exact (Nat.card_congr (MonoidHom.ofInjective Solvable.inj).toEquiv).symm
  have t : Nat.card (Fin n → Fˣ) = (Nat.card F - 1) ^ n := by
    rw [Nat.card_fun, Nat.card_units, Nat.card_fin]
  rw [e, card_U, t] at h
  rw [← h, mul_comm]

lemma card_map (n : ℕ) (H : Subgroup (U F n)) :
    Nat.card (H.map (emb F n)) = Nat.card H :=
  (Nat.card_congr (H.equivMapOfInjective _ Solvable.inj).toEquiv).symm

end counting

lemma least {G : Type*} [Group G] (d : ℕ) (h : Subgroup.derivedSeries G (d + 1) = ⊥)
    (h1 : Nat.card (Subgroup.derivedSeries G d) ≠ 1) :
    IsLeast {k | Subgroup.derivedSeries G k = ⊥} (d + 1) := by
  refine ⟨h, fun k hk => ?_⟩
  by_contra! c
  have : Subgroup.derivedSeries G d ≤ ⊥ := by
    rw [← (show Subgroup.derivedSeries G k = ⊥ from hk)]
    exact Subgroup.derivedSeries_antitone G (by omega)
  rw [le_bot_iff] at this
  rw [this] at h1
  exact h1 Subgroup.card_bot

lemma rng (F : Type*) [Field F] (n : ℕ) : (emb F n).range = (level F n 1).map (emb F n) := by
  rw [MonoidHom.range_eq_map]
  congr 1
  symm; rw [eq_top_iff]; intro g _; exact unit g

lemma unit_ne (F : Type*) [Field F] [Finite F] (hq : 2 < Nat.card F) :
    ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
  classical
  by_contra! h
  have : Nat.card F ≤ Nat.card (Fin 2) :=
    Nat.card_le_card_of_injective (fun x : F => if x = 0 then (0 : Fin 2) else 1) (by
      intro x y e
      by_cases hx : x = 0 <;> by_cases hy : y = 0
      · rw [hx, hy]
      · simp [hx, hy] at e
      · simp [hx, hy] at e
      · rw [h x hx, h y hy])
  simp at this; omega

/-- x.grp.linear.unitriangular-and-heisenberg.05.solution -/
theorem s05 :
    (∀ (F : Type*) [Field F] [Finite F], 2 < Nat.card F →
      -- B_2 > U_2 > 1
      (Subgroup.derivedSeries (Bo F 2) 1 = (emb F 2).range ∧
        Subgroup.derivedSeries (Bo F 2) 2 = ⊥ ∧
        Nat.card (Bo F 2) = Nat.card F * (Nat.card F - 1) ^ 2 ∧
        Nat.card (Subgroup.derivedSeries (Bo F 2) 1) = Nat.card F ∧
        IsLeast {k | Subgroup.derivedSeries (Bo F 2) k = ⊥} 2) ∧
      -- B_3 > U_3 > U_{3,2} > 1
      (Subgroup.derivedSeries (Bo F 3) 1 = (emb F 3).range ∧
        Subgroup.derivedSeries (Bo F 3) 2 = (level F 3 2).map (emb F 3) ∧
        Subgroup.derivedSeries (Bo F 3) 3 = ⊥ ∧
        Nat.card (Bo F 3) = Nat.card F ^ 3 * (Nat.card F - 1) ^ 3 ∧
        Nat.card (Subgroup.derivedSeries (Bo F 3) 1) = Nat.card F ^ 3 ∧
        Nat.card (Subgroup.derivedSeries (Bo F 3) 2) = Nat.card F ∧
        IsLeast {k | Subgroup.derivedSeries (Bo F 3) k = ⊥} 3) ∧
      level F 3 2 = Subgroup.center (U F 3) ∧
      (∀ x : U F 3, x ∈ level F 3 2 ↔ ∃ c : F, x.val.val = 1 + single 0 2 c)) ∧
    -- B_3(F_2) > U_{3,2} > 1
    (Subgroup.derivedSeries (Bo (ZMod 2) 3) 1 = (level (ZMod 2) 3 2).map (emb (ZMod 2) 3) ∧
      Subgroup.derivedSeries (Bo (ZMod 2) 3) 2 = ⊥ ∧
      Nat.card (Bo (ZMod 2) 3) = 8 ∧
      Nat.card (Subgroup.derivedSeries (Bo (ZMod 2) 3) 1) = 2 ∧
      IsLeast {k | Subgroup.derivedSeries (Bo (ZMod 2) 3) k = ⊥} 2) ∧
    (emb (ZMod 2) 3).range = ⊤ ∧
    -- the general facts used, for every n
    (∀ (F : Type*) [Field F] [Finite F] (n : ℕ),
      Nat.card (Bo F n) = (Nat.card F - 1) ^ n * Nat.card F ^ (n * (n - 1) / 2) ∧
      (∀ k, 1 ≤ k → Nat.card (level F n k) = Nat.card F ^ ((n - k) * (n - k + 1) / 2)) ∧
      (∀ d, Subgroup.derivedSeries (U F n) d = level F n (2 ^ d)) ∧
      (2 < Nat.card F → Subgroup.derivedSeries (Bo F n) 1 = (emb F n).range)) := by
  refine ⟨?_, ?_, (Solvable.binary (n := 3)).1, ?_⟩
  · intro F _ _ hq
    obtain ⟨a, ha, h1⟩ := unit_ne F hq
    have ser : ∀ n d, Subgroup.derivedSeries (Bo F n) (d + 1) = (level F n (2 ^ d)).map (emb F n) := by
      intro n d
      rw [Solvable.series_eq a ha h1, Solvable.unipotent]
    have bot : ∀ n k, 1 ≤ k → n ≤ k → (level F n k).map (emb F n) = ⊥ := by
      intro n k hk h
      rw [(Shared.top_test F n k hk).mpr h, Subgroup.map_bot]
    have q1 : Nat.card F - 1 ≠ 0 := by omega
    have c1 : ∀ n, Nat.card (Subgroup.derivedSeries (Bo F n) 1) = Nat.card F ^ ((n - 1) * (n - 1 + 1) / 2) := by
      intro n
      rw [ser n 0, card_map, card_level F n _ (by simp)]
      simp
    have D22 : Subgroup.derivedSeries (Bo F 2) 2 = ⊥ := by
      rw [ser 2 1]; exact bot 2 _ (by norm_num) (by norm_num)
    have D33 : Subgroup.derivedSeries (Bo F 3) 3 = ⊥ := by
      rw [ser 3 2]; exact bot 3 _ (by norm_num) (by norm_num)
    have D32 : Nat.card (Subgroup.derivedSeries (Bo F 3) 2) = Nat.card F := by
      rw [ser 3 1, card_map, card_level F 3 _ (by norm_num)]
      simp
    have c13 : Nat.card (Subgroup.derivedSeries (Bo F 3) 1) = Nat.card F ^ 3 := c1 3
    have c12 : Nat.card (Subgroup.derivedSeries (Bo F 2) 1) = Nat.card F := by rw [c1 2]; simp
    have ne1 : Nat.card F ≠ 1 := by omega
    have cen := Series.centre F 3 (by norm_num)
    refine ⟨⟨?_, D22, ?_, c12, ?_⟩, ⟨?_, ser 3 1, D33, ?_, c13, D32, ?_⟩, cen.1.symm, ?_⟩
    · rw [ser 2 0, rng, pow_zero]
    · rw [card_B]; norm_num [mul_comm]
    · exact least 1 D22 (by rw [c12]; exact ne1)
    · rw [ser 3 0, rng, pow_zero]
    · rw [card_B]; norm_num [mul_comm]
    · exact least 2 D33 (by rw [D32]; exact ne1)
    · intro x
      have h2 : level F 3 2 = Subgroup.center (U F 3) := cen.1.symm
      rw [h2]
      exact cen.2 x
  · have all : (emb (ZMod 2) 3).range = ⊤ := (Solvable.binary (n := 3)).1
    have step (d : ℕ) : Subgroup.derivedSeries (Bo (ZMod 2) 3) d =
        (level (ZMod 2) 3 (2^d)).map (emb (ZMod 2) 3) := by
      rw [← Solvable.unipotent,
        Subgroup.map_derivedSeries_eq (MonoidHom.range_eq_top.mp all)]
    have z : Nat.card (ZMod 2) = 2 := by simp
    have c1 : Nat.card (Subgroup.derivedSeries (Bo (ZMod 2) 3) 1) = 2 := by
      rw [step, card_map, card_level _ 3 _ (by norm_num), z]; norm_num
    have D2 : Subgroup.derivedSeries (Bo (ZMod 2) 3) 2 = ⊥ := by
      rw [step, (Shared.top_test (ZMod 2) 3 _ (by norm_num)).mpr (by norm_num), Subgroup.map_bot]
    refine ⟨step 1, D2, ?_, c1, least 1 D2 (by rw [c1]; norm_num)⟩
    rw [card_B, z]; norm_num
  · intro F _ _ n
    refine ⟨?_, fun k hk => card_level F n k hk, Solvable.unipotent F n, fun hq => ?_⟩
    · have e : (n - 1) * (n - 1 + 1) / 2 = n * (n - 1) / 2 := by
        rcases n with _ | k
        · rfl
        · rw [Nat.add_sub_cancel, mul_comm]
      rw [card_B, e]
    · obtain ⟨a, ha, h1⟩ := unit_ne F hq
      rw [Solvable.series_eq a ha h1, Solvable.unipotent, rng, pow_zero]

section s06
variable {F : Type*} [Field F]

lemma conj_el (a' b' c' a b c : F) :
    el a' b' c' * el a b c * (el a' b' c')⁻¹ = el a b (c + (a' * b - a * b')) := by
  have h : el a' b' c' * el a b c * (el a' b' c')⁻¹ = ⁅el a' b' c', el a b c⁆ * el a b c := by
    rw [commutatorElement_def]; group
  rw [h, el_comm, el_mul, el_inj]
  exact ⟨by ring, by ring, by ring⟩

lemma conj_iff (a b c : F) (hab : a ≠ 0 ∨ b ≠ 0) (y : heis F) :
    IsConj (el a b c) y ↔ ∃ d, y = el a b d := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨a', b', c', rfl⟩ := exists_el g
    exact ⟨_, conj_el ..⟩
  · rintro ⟨d, rfl⟩
    by_cases hb : b = 0
    · have ha : a ≠ 0 := by rcases hab with h | h; exacts [h, absurd hb h]
      refine ⟨el 0 (-(d - c) / a) 0, ?_⟩
      rw [conj_el, el_inj]; refine ⟨rfl, rfl, ?_⟩; field_simp; ring
    · refine ⟨el ((d - c) / b) 0 0, ?_⟩
      rw [conj_el, el_inj]; refine ⟨rfl, rfl, ?_⟩; field_simp; ring

lemma conj_central (c : F) (y : heis F) : IsConj (el 0 0 c) y ↔ y = el 0 0 c := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨a', b', c', rfl⟩ := exists_el g
    rw [conj_el, el_inj]; simp
  · rintro rfl; exact ⟨1, by simp⟩

def rep : F ⊕ {v : F × F // v ≠ 0} → ConjClasses (heis F)
  | .inl c => ConjClasses.mk (el 0 0 c)
  | .inr v => ConjClasses.mk (el v.val.1 v.val.2 0)

lemma ne0 (v : {v : F × F // v ≠ 0}) : v.val.1 ≠ 0 ∨ v.val.2 ≠ 0 := by
  by_contra! h
  exact v.property (Prod.ext h.1 h.2)

lemma rep_bij : Function.Bijective (rep (F := F)) := by
  constructor
  · rintro (c | v) (c' | w) h <;> simp only [rep, ConjClasses.mk_eq_mk_iff_isConj] at h
    · rw [conj_central, el_inj] at h; rw [h.2.2]
    · rw [isConj_comm, conj_iff _ _ _ (ne0 w)] at h
      obtain ⟨d, hd⟩ := h
      rw [el_inj] at hd
      exact ((ne0 w).elim (fun h => h hd.1.symm) (fun h => h hd.2.1.symm)).elim
    · rw [conj_iff _ _ _ (ne0 v)] at h
      obtain ⟨d, hd⟩ := h
      rw [el_inj] at hd
      exact ((ne0 v).elim (fun h => h hd.1.symm) (fun h => h hd.2.1.symm)).elim
    · rw [conj_iff _ _ _ (ne0 v)] at h
      obtain ⟨d, hd⟩ := h
      rw [el_inj] at hd
      exact congrArg Sum.inr (Subtype.ext (Prod.ext hd.1.symm hd.2.1.symm))
  · intro C
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective C
    obtain ⟨a, b, c, rfl⟩ := exists_el g
    by_cases h : a = 0 ∧ b = 0
    · exact ⟨.inl c, by simp [rep, h.1, h.2]⟩
    · have hv : (a, b) ≠ 0 := fun e => h ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
      refine ⟨.inr ⟨(a, b), hv⟩, ?_⟩
      simp only [rep, ConjClasses.mk_eq_mk_iff_isConj]
      exact (conj_iff a b 0 (ne0 ⟨(a, b), hv⟩) _).mpr ⟨c, rfl⟩

lemma size_inl (c : F) : Nat.card (rep (.inl c : F ⊕ {v : F × F // v ≠ 0})).carrier = 1 := by
  have : (rep (.inl c : F ⊕ {v : F × F // v ≠ 0})).carrier = {el 0 0 c} := by
    ext y
    rw [ConjClasses.mem_carrier_iff_mk_eq, rep, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
      conj_central, Set.mem_singleton_iff]
  rw [this]; simp

lemma size_inr (v : {v : F × F // v ≠ 0}) : Nat.card (rep (.inr v)).carrier = Nat.card F := by
  have : (rep (.inr v)).carrier = Set.range (fun d => el v.val.1 v.val.2 d) := by
    ext y
    rw [ConjClasses.mem_carrier_iff_mk_eq, rep, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
      conj_iff _ _ _ (ne0 v)]
    simp [eq_comm]
  rw [this]
  exact Nat.card_range_of_injective (fun d d' h => (el_inj.mp h).2.2)

end s06

/-- x.grp.linear.unitriangular-and-heisenberg.06.solution -/
theorem s06 (F : Type*) [Field F] [Finite F] :
    heis F = U F 3 ∧
    Nat.card (ConjClasses (heis F)) = Nat.card F ^ 2 + Nat.card F - 1 ∧
    Nat.card {C : ConjClasses (heis F) // Nat.card C.carrier = 1} = Nat.card F ∧
    Nat.card {C : ConjClasses (heis F) // Nat.card C.carrier = Nat.card F} = Nat.card F ^ 2 - 1 := by
  have q : 1 < Nat.card F := Finite.one_lt_card
  have nz : Nat.card {v : F × F // v ≠ 0} = Nat.card F ^ 2 - 1 := by
    classical
    have := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_prod, Nat.card_eq_fintype_card, sq]
  let e := Equiv.ofBijective _ (rep_bij (F := F))
  have one : {C : ConjClasses (heis F) | Nat.card C.carrier = 1} =
      Set.range (fun c : F => rep (.inl c : F ⊕ {v : F × F // v ≠ 0})) := by
    ext C
    obtain ⟨x, rfl⟩ := e.surjective C
    change Nat.card (rep x).carrier = 1 ↔ rep x ∈ _
    rcases x with c | v
    · exact iff_of_true (size_inl c) ⟨c, rfl⟩
    · rw [size_inr]
      refine iff_of_false q.ne' ?_
      rintro ⟨c, h⟩
      exact Sum.inl_ne_inr (rep_bij.1 h)
  have big : {C : ConjClasses (heis F) | Nat.card C.carrier = Nat.card F} =
      Set.range (fun v : {v : F × F // v ≠ 0} => rep (.inr v)) := by
    ext C
    obtain ⟨x, rfl⟩ := e.surjective C
    change Nat.card (rep x).carrier = _ ↔ rep x ∈ _
    rcases x with c | v
    · rw [size_inl]
      refine iff_of_false q.ne ?_
      rintro ⟨v, h⟩
      exact Sum.inr_ne_inl (rep_bij.1 h)
    · exact iff_of_true (size_inr v) ⟨v, rfl⟩
  refine ⟨heis_eq_U F, ?_, ?_, ?_⟩
  · rw [← Nat.card_congr e, Nat.card_sum, nz]
    have : 1 ≤ Nat.card F ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  · change Nat.card ({C : ConjClasses (heis F) | Nat.card C.carrier = 1} : Set _) = _
    rw [one]
    exact Nat.card_range_of_injective (fun a b h => Sum.inl_injective (rep_bij.1 h))
  · change Nat.card ({C : ConjClasses (heis F) | Nat.card C.carrier = Nat.card F} : Set _) = _
    rw [big, ← nz]
    exact Nat.card_range_of_injective (fun a b h => Sum.inr_injective (rep_bij.1 h))

section s07

abbrev M4 := Matrix (Fin 4) (Fin 4) (ZMod 2)
abbrev M3 := Matrix (Fin 3) (Fin 3) (ZMod 2)

def mi : M4 := 1 + single 0 2 1 + single 2 3 1
def mj : M4 := 1 + single 0 1 1 + single 1 3 1 + single 2 3 1
def mc : M3 := !![1, 1, 0; 0, 1, 1; 0, 0, 1]

def qm : QuaternionGroup 2 → M4
  | .a k => mi ^ k.val
  | .xa k => mj * mi ^ k.val

def qHom : QuaternionGroup 2 →* M4 where
  toFun := qm
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

def cHom : Multiplicative (ZMod 4) →* M3 where
  toFun m := mc ^ (Multiplicative.toAdd m).val
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

def toU {G : Type*} [Group G] {n : ℕ} (f : G →* Matrix (Fin n) (Fin n) (ZMod 2))
    (h : ∀ g, (∀ i j, j < i → f g i j = 0) ∧ ∀ i, f g i i = 1) : G →* U (ZMod 2) n :=
  f.toHomUnits.codRestrict (U (ZMod 2) n) h

lemma toU_inj {G : Type*} [Group G] {n : ℕ} (f : G →* Matrix (Fin n) (Fin n) (ZMod 2))
    (h : ∀ g, (∀ i j, j < i → f g i j = 0) ∧ ∀ i, f g i i = 1)
    (i : Function.Injective f) : Function.Injective (toU f h) := fun a b e =>
  i (congrArg (fun x : U (ZMod 2) n => x.val.val) e)

lemma card_U2 (n : ℕ) : Nat.card (U (ZMod 2) n) = 2 ^ ((n - 1) * (n - 1 + 1) / 2) := by
  rw [card_U, Nat.card_zmod]

lemma small {G : Type*} [Group G] (n : ℕ) (f : G →* U (ZMod 2) n) (hf : Function.Injective f) :
    Nat.card G ≤ 2 ^ ((n - 1) * (n - 1 + 1) / 2) := by
  rw [← card_U2]
  exact Nat.card_le_card_of_injective f hf

lemma tri_of {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (h : ∀ p : Fin n × Fin n, (p.2 < p.1 → M p.1 p.2 = 0) ∧ M p.1 p.1 = 1) :
    (∀ i j, j < i → M i j = 0) ∧ ∀ i, M i i = 1 :=
  ⟨fun i j => (h (i, j)).1, fun i => (h (i, i)).2⟩

lemma cHom_tri (g : ZMod 4) :
    (∀ i j : Fin 3, j < i → (mc ^ g.val) i j = 0) ∧ ∀ i : Fin 3, (mc ^ g.val) i i = 1 := by
  refine tri_of _ ?_
  revert g
  decide +kernel

lemma qm_tri (g : QuaternionGroup 2) :
    (∀ i j : Fin 4, j < i → qm g i j = 0) ∧ ∀ i : Fin 4, qm g i i = 1 := by
  refine tri_of _ ?_
  revert g
  decide +kernel

end s07

/-- x.grp.linear.unitriangular-and-heisenberg.07.solution -/
theorem s07 :
    IsLeast {n : ℕ | ∃ f : Multiplicative (ZMod 4) →* U (ZMod 2) n, Function.Injective f} 3 ∧
    IsLeast {n : ℕ | ∃ f : QuaternionGroup 2 →* U (ZMod 2) n, Function.Injective f} 4 ∧
    -- the explicit generators
    (∃ f : Multiplicative (ZMod 4) →* U (ZMod 2) 3, Function.Injective f ∧
      (f (.ofAdd 1)).val.val = !![1, 1, 0; 0, 1, 1; 0, 0, 1]) ∧
    (∃ f : QuaternionGroup 2 →* U (ZMod 2) 4, Function.Injective f ∧
      (f (.a 1)).val.val = 1 + single 0 2 1 + single 2 3 1 ∧
      (f (.xa 0)).val.val = 1 + single 0 1 1 + single 1 3 1 + single 2 3 1 ∧
      f.range = Subgroup.closure {f (.a 1), f (.xa 0)}) := by
  have C : ∃ f : Multiplicative (ZMod 4) →* U (ZMod 2) 3, Function.Injective f ∧
      (f (.ofAdd 1)).val.val = !![1, 1, 0; 0, 1, 1; 0, 0, 1] := by
    refine ⟨toU cHom (fun g => cHom_tri g.toAdd), toU_inj _ _ (by decide +kernel), ?_⟩
    change mc ^ (1 : ZMod 4).val = mc
    rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]
  have Q : ∃ f : QuaternionGroup 2 →* U (ZMod 2) 4, Function.Injective f ∧
      (f (.a 1)).val.val = 1 + single 0 2 1 + single 2 3 1 ∧
      (f (.xa 0)).val.val = 1 + single 0 1 1 + single 1 3 1 + single 2 3 1 ∧
      f.range = Subgroup.closure {f (.a 1), f (.xa 0)} := by
    let f := toU qHom qm_tri
    refine ⟨f, toU_inj _ _ (by decide +kernel), ?_, ?_, ?_⟩
    · change mi ^ (1 : ZMod 4).val = mi
      rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]
    · change mj * mi ^ (0 : ZMod 4).val = mj
      rw [show (0 : ZMod 4).val = 0 from rfl, pow_zero, mul_one]
    · apply le_antisymm
      · rintro _ ⟨g, rfl⟩
        have ha : f (.a 1) ∈ Subgroup.closure {f (.a 1), f (.xa 0)} :=
          Subgroup.subset_closure (Set.mem_insert _ _)
        have hb : f (.xa 0) ∈ Subgroup.closure {f (.a 1), f (.xa 0)} :=
          Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
        have pa : ∀ k : ZMod (2 * 2), QuaternionGroup.a (n := 2) k = (.a 1) ^ k.val := by decide
        have px : ∀ k : ZMod (2 * 2),
            QuaternionGroup.xa (n := 2) k = .xa 0 * (.a 1) ^ k.val := by decide
        cases g with
        | a k => rw [pa k, map_pow]; exact pow_mem ha _
        | xa k => rw [px k, map_mul, map_pow]; exact mul_mem hb (pow_mem ha _)
      · rw [Subgroup.closure_le]
        rintro _ (rfl | rfl)
        exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  have c4 : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have q8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, C, Q⟩
  · obtain ⟨f, hf, _⟩ := C
    exact ⟨f, hf⟩
  · rintro n ⟨f, hf⟩
    by_contra! h
    have := small n f hf
    rw [c4] at this
    interval_cases n <;> simp at this
  · obtain ⟨f, hf, _⟩ := Q
    exact ⟨f, hf⟩
  · rintro n ⟨f, hf⟩
    by_contra! h
    have h' := small n f hf
    rw [q8] at h'
    have : n = 3 := by interval_cases n <;> simp at h' ⊢
    subst this
    obtain ⟨e⟩ := Arche.Lessons.CertFour.LinEuclidean.HeisenbergPowers.isoD4
    let g : QuaternionGroup 2 →* DihedralGroup 4 :=
      (e.toMonoidHom.comp (MulEquiv.subgroupCongr (heis_eq_U (ZMod 2)).symm).toMonoidHom).comp f
    have gi : Function.Injective g :=
      e.injective.comp ((MulEquiv.injective _).comp hf)
    have gb : Function.Bijective g := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨gi, by rw [QuaternionGroup.card, DihedralGroup.card]⟩
    have k : Fintype.card {x : QuaternionGroup 2 // x * x = 1} =
        Fintype.card {x : DihedralGroup 4 // x * x = 1} :=
      Fintype.card_congr ((Equiv.ofBijective g gb).subtypeEquiv (fun x => by
        change _ ↔ g x * g x = 1
        rw [← map_mul, map_eq_one_iff g gi]))
    revert k
    decide

lemma powp (p : ℕ) [Fact p.Prime] {n : ℕ} (g : U (ZMod p) n) :
    V (g ^ p) = 1 + (V g - 1) ^ p := by
  change (g ^ p).val.val = _
  rw [SubmonoidClass.coe_pow]
  have h := Orders.powers (n := n) (F := ZMod p) p g.val 1
  rwa [pow_one] at h

lemma uni_nil {F : Type*} [Field F] {n : ℕ} (g : U F n) : (V g - 1) ^ n = 0 :=
  Orders.nil _ (by
    rw [show (1 : Matrix (Fin n) (Fin n) F) + (V g - 1) = V g by abel]; exact g.property)

/-- x.grp.linear.unitriangular-and-heisenberg.08.solution -/
theorem s08 :
    -- steps (2), (3)
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (g : U (ZMod p) n),
      (1 + (V g - 1)) ^ p = ∑ i ∈ Finset.range (p + 1), (p.choose i) • (V g - 1) ^ i ∧
      (∀ i, 0 < i → i < p → (p.choose i : ZMod p) = 0) ∧
      V (g ^ p) = 1 + (V g - 1) ^ p ∧ (V g - 1) ^ n = 0) ∧
    -- step (4) is false, with the witness N = e12 + e23
    (∃ g : U (ZMod 2) 3, V g - 1 = single 0 1 1 + single 1 2 1 ∧
      (V g - 1) ^ 2 = single 0 2 1 ∧ (V g - 1) ^ 2 ≠ 0 ∧ g ^ 2 ≠ 1 ∧ g ^ 4 = 1 ∧ orderOf g = 4) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ), p < n → ∃ g : U (ZMod p) n, (V g - 1) ^ p ≠ 0) ∧
    -- step (5) follows from (4)
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (_ : 2 ≤ n), (∀ g : U (ZMod p) n, (V g - 1) ^ p = 0) →
      (∀ g : U (ZMod p) n, g ^ p = 1) ∧
      (∀ h : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩, orderOf (X h (1 : ZMod p)) = p) ∧
      Monoid.exponent (U (ZMod p) n) = p) ∧
    -- the argument does work when n ≤ p
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ), n ≤ p → ∀ g : U (ZMod p) n,
      (V g - 1) ^ p = 0 ∧ g ^ p = 1) := by
  have npow : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (g : U (ZMod p) n),
      (V g - 1) ^ p = 0 → g ^ p = 1 := by
    intro p _ n g h
    apply extV
    rw [powp, h, add_zero, Vone]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp n g
    refine ⟨?_, fun i h0 h1 => ?_, powp p g, uni_nil g⟩
    · rw [add_comm, (Commute.one_right _).add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_pow, mul_one, nsmul_eq_mul, Nat.cast_comm]
    · rw [ZMod.natCast_eq_zero_iff]
      exact hp.out.dvd_choose_self h0.ne' h1
  · obtain ⟨f, _, hf⟩ := (s07.2.2.1)
    let g := f (.ofAdd 1)
    have e : V g - 1 = single 0 1 1 + single 1 2 1 := by
      change (f (.ofAdd 1)).val.val - 1 = _
      rw [hf]
      ext i j; revert i j; 
      intro i j; fin_cases i <;> fin_cases j <;> simp [single, mc]
    have e2 : (V g - 1) ^ 2 = single 0 2 1 := by
      rw [e, sq]
      simp [Matrix.add_mul, Matrix.mul_add]
    have ne : (V g - 1) ^ 2 ≠ 0 := by
      rw [e2]; intro h
      have := congrFun (congrFun h 0) 2
      simp at this
    have g2 : g ^ 2 ≠ 1 := by
      intro h
      have := powp 2 g
      rw [h, Vone] at this
      exact ne (left_eq_add.mp this)
    have g4 : g ^ 4 = 1 := by
      change (f (.ofAdd 1)) ^ 4 = 1
      rw [← map_pow, show (Multiplicative.ofAdd (1 : ZMod 4)) ^ 4 = 1 by decide, map_one]
    refine ⟨g, e, e2, ne, g2, g4, ?_⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using g2) (by simpa using g4)
  · intro p hp n h
    refine ⟨Orders.jordan n (ZMod p), fun e => ?_⟩
    have : V (Orders.jordan n (ZMod p)) - 1 = Orders.shift n (ZMod p) := by
      change 1 + Orders.shift n (ZMod p) - 1 = _; abel
    rw [this, Orders.exact_nil] at e
    omega
  · intro p hp n hn h
    have all : ∀ g : U (ZMod p) n, g ^ p = 1 := fun g => npow p n g (h g)
    have ox : ∀ hh : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩, orderOf (X hh (1 : ZMod p)) = p := by
      intro hh
      refine orderOf_eq_prime (all _) (fun e => ?_)
      have := congrFun (congrFun (congrArg V e) ⟨0, by omega⟩) ⟨1, by omega⟩
      rw [Vone, show V (X hh (1 : ZMod p)) = 1 + single ⟨0, by omega⟩ ⟨1, by omega⟩ 1 from rfl,
        Matrix.add_apply, single_apply_same, Matrix.one_apply_ne (by simp), zero_add] at this
      exact one_ne_zero this
    refine ⟨all, ox, Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one all) ?_⟩
    have hh : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Nat.zero_lt_one
    have d := Monoid.order_dvd_exponent (X hh (1 : ZMod p))
    rwa [ox hh] at d
  · intro p hp n h g
    have z : (V g - 1) ^ p = 0 := by
      exact pow_eq_zero_of_le h (uni_nil g)
    exact ⟨z, npow p n g z⟩

section s09
variable {F : Type*} [Field F]

lemma diff_mul {n : ℕ} (x y : U F n) :
    (V x * V y - V y * V x) * V (x⁻¹ * y⁻¹) = V ⁅x, y⁆ - 1 := by
  have h : V y * V x * V (x⁻¹ * y⁻¹) = 1 := by
    rw [← Vmul, ← Vmul, show y * x * (x⁻¹ * y⁻¹) = 1 by group, Vone]
  rw [Matrix.sub_mul, h, ← Vmul, ← Vmul,
    show x * y * (x⁻¹ * y⁻¹) = ⁅x, y⁆ by rw [commutatorElement_def]; group]

lemma E_comm {n : ℕ} {a b c : Fin n} (h : a < b) (t : b < c) (x y : F) :
    ⁅X h x, X t y⁆ = X (h.trans t) (x * y) := by
  have e : X h x * X t y = X (h.trans t) (x * y) * X t y * X h x := by
    apply extV
    simp only [Vmul]
    simp only [V, Xval, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      single_mul_single_same, single_mul_single_of_ne _ _ _ _ (h.trans t).ne',
      single_mul_single_of_ne _ _ _ _ h.ne', single_mul_single_of_ne _ _ _ _ t.ne', add_zero]
    abel
  rw [commutatorElement_def, e]; group

end s09

/-- x.grp.linear.unitriangular-and-heisenberg.09.solution -/
theorem s09 (F : Type*) [Field F] :
    -- lines C, D, B, A, E, F in this order
    (∀ (n i j : ℕ) (x y : U F n), x ∈ level F n i → y ∈ level F n j →
      let A := V x - 1
      let B := V y - 1
      let C := V (x⁻¹ * y⁻¹) - 1
      V x * V y - V y * V x = A * B - B * A ∧
      (V x * V y - V y * V x) * V (x⁻¹ * y⁻¹) = V ⁅x, y⁆ - 1 ∧
      (V (x⁻¹ * y⁻¹) = 1 + C ∧ Gap 1 C) ∧
      V ⁅x, y⁆ - 1 = (A * B - B * A) * (1 + C) ∧
      (A * B - B * A) * (1 + C) = (A * B - B * A) + (A * B - B * A) * C ∧
      (Gap (i + j) (A * B - B * A) ∧ Gap (i + j + 1) ((A * B - B * A) * C)) ∧
      ⁅x, y⁆ ∈ level F n (i + j) ∧ Gap (i + j + 1) ((V ⁅x, y⁆ - 1) - (A * B - B * A))) ∧
    -- line G is false
    (∀ n : ℕ, ∀ h : 3 ≤ n,
      let e12 : Matrix (Fin n) (Fin n) F := single ⟨0, by omega⟩ ⟨1, by omega⟩ 1
      let e23 : Matrix (Fin n) (Fin n) F := single ⟨1, by omega⟩ ⟨2, by omega⟩ 1
      e12 * e23 = single ⟨0, by omega⟩ ⟨2, by omega⟩ 1 ∧ e23 * e12 = 0 ∧ e12 * e23 ≠ e23 * e12) ∧
    -- line H is false
    (∃ x y : U F 4,
      let A := V x - 1
      let B := V y - 1
      A = single 0 1 1 ∧ B = single 1 2 1 + single 2 3 1 + single 1 3 1 ∧
      A * B - B * A = single 0 2 1 + single 0 3 1 ∧
      V ⁅x, y⁆ = 1 + single 0 2 1 ∧
      (A * B - B * A) * (V (x⁻¹ * y⁻¹) - 1) = -single 0 3 1 ∧
      (A * B - B * A) * (V (x⁻¹ * y⁻¹) - 1) ≠ 0 ∧
      V ⁅x, y⁆ ≠ 1 + (A * B - B * A)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n i j x y hx hy A B C
    have cC : V x * V y - V y * V x = A * B - B * A := by
      simp only [A, B]; noncomm_ring
    have dD : (V x * V y - V y * V x) * V (x⁻¹ * y⁻¹) = V ⁅x, y⁆ - 1 := diff_mul x y
    have bB : V (x⁻¹ * y⁻¹) = 1 + C := by simp only [C]; abel
    have gC : Gap 1 C := unit (x⁻¹ * y⁻¹)
    have aA : V ⁅x, y⁆ - 1 = (A * B - B * A) * (1 + C) := by rw [← dD, cC, bB]
    have d2 : (A * B - B * A) * (1 + C) = (A * B - B * A) + (A * B - B * A) * C := by
      rw [Matrix.mul_add, Matrix.mul_one]
    have g1 : Gap (i + j) (A * B - B * A) := by
      have h1 := (level_mem.mp hx).mul (level_mem.mp hy)
      have h2 := (level_mem.mp hy).mul (level_mem.mp hx)
      rw [Nat.add_comm j i] at h2
      rw [sub_eq_add_neg]; exact h1.add h2.neg
    have g2 : Gap (i + j + 1) ((A * B - B * A) * C) := g1.mul gC
    have e : V ⁅x, y⁆ - 1 - (A * B - B * A) = (A * B - B * A) * C := by
      rw [aA, d2]; abel
    refine ⟨cC, dD, ⟨bB, gC⟩, aA, d2, ⟨g1, g2⟩, ?_, e ▸ g2⟩
    rw [level_mem, aA, d2]
    exact g1.add (g2.weaken (by omega))
  · intro n h e12 e23
    have a : e12 * e23 = single ⟨0, by omega⟩ ⟨2, by omega⟩ 1 := by
      simp [e12, e23]
    have b : e23 * e12 = 0 :=
      single_mul_single_of_ne _ _ _ _ (by simp [Fin.ext_iff]) _
    refine ⟨a, b, fun c => ?_⟩
    rw [a, b] at c
    have := congrFun (congrFun c ⟨0, by omega⟩) ⟨2, by omega⟩
    simp at this
  · have h01 : (0 : Fin 4) < 1 := by decide
    have h12 : (1 : Fin 4) < 2 := by decide
    have h23 : (2 : Fin 4) < 3 := by decide
    let x : U F 4 := X h01 1
    let a : U F 4 := X h12 1
    let b : U F 4 := X h23 1
    let y := a * b
    have vx : V x = 1 + single 0 1 1 := rfl
    have vy : V y = (1 + single 1 2 1) * (1 + single 2 3 1) := rfl
    have hA : V x - 1 = single 0 1 1 := by rw [vx]; abel
    have hB : V y - 1 = single 1 2 1 + single 2 3 1 + single 1 3 1 := by
      rw [vy, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, single_mul_single_same, mul_one]
      abel
    have br : (V x - 1) * (V y - 1) - (V y - 1) * (V x - 1) = single 0 2 1 + single 0 3 1 := by
      rw [hA, hB]
      simp [Matrix.add_mul, Matrix.mul_add]
    have xb : Commute x b := by
      apply extV
      simp only [Vmul]
      rw [vx, show V b = 1 + single 2 3 1 from rfl]
      simp [Matrix.add_mul, Matrix.mul_add]
      abel
    have cxy : ⁅x, y⁆ = X (h01.trans h12) 1 := by
      have : ⁅x, a * b⁆ = ⁅x, a⁆ * (a * ⁅x, b⁆ * a⁻¹) := by
        simp only [commutatorElement_def]; group
      rw [show y = a * b from rfl, this, commutatorElement_eq_one_iff_commute.mpr xb, mul_one,
        mul_inv_cancel, mul_one]
      have := E_comm (F := F) h01 h12 1 1
      rwa [mul_one] at this
    have vc : V ⁅x, y⁆ = 1 + single 0 2 1 := by rw [cxy]; rfl
    have key : V ⁅x, y⁆ - 1 = (V x - 1) * (V y - 1) - (V y - 1) * (V x - 1) +
        ((V x - 1) * (V y - 1) - (V y - 1) * (V x - 1)) * (V (x⁻¹ * y⁻¹) - 1) := by
      rw [← diff_mul x y]; noncomm_ring
    have prod : ((V x - 1) * (V y - 1) - (V y - 1) * (V x - 1)) * (V (x⁻¹ * y⁻¹) - 1)
        = -single 0 3 1 := by
      have := eq_sub_of_add_eq' key.symm
      rw [this, br, vc]; abel
    have nz : (-single 0 3 1 : Matrix (Fin 4) (Fin 4) F) ≠ 0 := by
      intro h
      have := congrFun (congrFun h 0) 3
      simp at this
    refine ⟨x, y, hA, hB, br, vc, prod, ?_, ?_⟩
    · rw [prod]; exact nz
    · intro h
      rw [h, add_sub_cancel_left] at key
      have z := left_eq_add.mp key
      rw [prod] at z
      exact nz z

open Arche.Lessons.CertFour.LinEuclidean.HeisenbergIntegers in
/-- x.grp.linear.unitriangular-and-heisenberg.10.solution -/
theorem s10 (m : ℕ) (hm : 2 ≤ m) :
    let K : Subgroup (heis ℤ) := Subgroup.closure {x ^ m, y ^ m}
    let L : Subgroup (heis ℤ) := (reduce m).ker
    -- (a)
    (∀ g, g ∈ K ↔ ∃ a b c : ℤ, g = el (m * a) (m * b) ((m : ℤ) ^ 2 * c)) ∧
    -- (b)
    (∀ g, g ∈ L ↔ ∃ a b c : ℤ, g = el (m * a) (m * b) (m * c)) ∧
    K ≠ L ∧ K ≤ L ∧ K.relIndex L = m ∧
    -- (c)
    y * x ^ m * y⁻¹ = el (m : ℤ) 0 (-(m : ℤ)) ∧ y * x ^ m * y⁻¹ ∉ K ∧ ¬ K.Normal := by
  intro K L
  have m0 : (m : ℤ) ≠ 0 := by omega
  have hX : x ^ m = el (m : ℤ) 0 0 := by rw [← zpow_natCast, x_zpow]
  have hY : y ^ m = el 0 (m : ℤ) 0 := by rw [← zpow_natCast, y_zpow]
  have hxK : x ^ m ∈ K := Subgroup.subset_closure (Set.mem_insert _ _)
  have hyK : y ^ m ∈ K := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  let S : Subgroup (heis ℤ) :=
    { carrier := {g | ∃ a b c : ℤ, g = el (m * a) (m * b) ((m : ℤ) ^ 2 * c)}
      one_mem' := ⟨0, 0, 0, by simp [el_one]⟩
      mul_mem' := by
        rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
        refine ⟨a + a', b + b', c + c' + a * b', ?_⟩
        rw [el_mul, el_inj]; exact ⟨by ring, by ring, by ring⟩
      inv_mem' := by
        rintro _ ⟨a, b, c, rfl⟩
        refine ⟨-a, -b, -c + a * b, ?_⟩
        rw [el_inv, el_inj]; exact ⟨by ring, by ring, by ring⟩ }
  have KS : K = S := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact ⟨1, 0, 0, by rw [hX, el_inj]; simp⟩
      · exact ⟨0, 1, 0, by rw [hY, el_inj]; simp⟩
    · rintro _ ⟨a, b, c, rfl⟩
      have w : ⁅x ^ m, y ^ m⁆ = el 0 0 ((m : ℤ) ^ 2) := by
        rw [hX, hY, el_comm, el_inj]; exact ⟨rfl, rfl, by ring⟩
      have wK : el 0 0 ((m : ℤ) ^ 2) ∈ K := by
        rw [← w, commutatorElement_def]
        exact mul_mem (mul_mem (mul_mem hxK hyK) (inv_mem hxK)) (inv_mem hyK)
      have px : (x ^ m) ^ a = el ((m : ℤ) * a) 0 0 := by
        rw [← zpow_natCast, ← _root_.zpow_mul, x_zpow]
      have py : (y ^ m) ^ b = el 0 ((m : ℤ) * b) 0 := by
        rw [← zpow_natCast, ← _root_.zpow_mul, y_zpow]
      have pz (k : ℤ) : el 0 0 ((m : ℤ) ^ 2) ^ k = el 0 0 ((m : ℤ) ^ 2 * k) := by
        have h : el 0 0 ((m : ℤ) ^ 2) = z ^ ((m : ℤ) ^ 2) := (z_zpow _).symm
        rw [h, ← _root_.zpow_mul, z_zpow]
      have e : el ((m : ℤ) * a) ((m : ℤ) * b) ((m : ℤ) ^ 2 * c)
          = (x ^ m) ^ a * (y ^ m) ^ b * el 0 0 ((m : ℤ) ^ 2) ^ (c - a * b) := by
        rw [px, py, pz, el_mul, el_mul, el_inj]; exact ⟨by ring, by ring, by ring⟩
      rw [e]
      exact mul_mem (mul_mem (zpow_mem hxK _) (zpow_mem hyK _)) (zpow_mem wK _)
  have memK : ∀ g, g ∈ K ↔ ∃ a b c : ℤ, g = el (m * a) (m * b) ((m : ℤ) ^ 2 * c) := by
    intro g; rw [KS]; rfl
  have memL : ∀ g, g ∈ L ↔ ∃ a b c : ℤ, g = el (m * a) (m * b) (m * c) := by
    intro g
    obtain ⟨a, b, c, rfl⟩ := exists_el g
    change reduce m (el a b c) = 1 ↔ _
    rw [reduce_el, el_one, el_inj]
    simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩⟩
      exact ⟨a', b', c', by rw [ha, hb, hc]⟩
    · rintro ⟨a', b', c', h⟩
      rw [el_inj] at h
      exact ⟨⟨a', h.1⟩, ⟨b', h.2.1⟩, ⟨c', h.2.2⟩⟩
  have KL : K ≤ L := by
    intro g hg
    obtain ⟨a, b, c, rfl⟩ := (memK g).1 hg
    exact (memL _).2 ⟨a, b, m * c, by rw [el_inj]; exact ⟨rfl, rfl, by ring⟩⟩
  have idx : K.relIndex L = m := by
    haveI : NeZero m := ⟨by omega⟩
    have rd : ∀ g : L, ∃ a b c : ℤ, g.val = el (m * a) (m * b) (m * c) := fun g => (memL _).1 g.2
    let f : L →* Multiplicative (ZMod m) :=
      MonoidHom.mk' (fun g => .ofAdd (((g.val.val.val 0 2) / (m : ℤ) : ℤ) : ZMod m)) (by
        intro g h
        obtain ⟨a, b, c, hg⟩ := rd g
        obtain ⟨a', b', c', hh⟩ := rd h
        have q : ∀ (k : L) (u v w : ℤ), k.val = el u v (m * w) → k.val.val.val 0 2 / (m : ℤ) = w := by
          intro k u v w e
          rw [e, coe_el]
          change (m : ℤ) * w / m = w
          exact Int.mul_ediv_cancel_left _ m0
        have gh : (g * h).val = el (m * a + m * a') (m * b + m * b') (m * (c + c' + m * a * b')) := by
          rw [Subgroup.coe_mul, hg, hh, el_mul, el_inj]; exact ⟨rfl, rfl, by ring⟩
        rw [q _ _ _ _ gh, q _ _ _ _ hg, q _ _ _ _ hh, ← ofAdd_add]
        congr 1
        push_cast
        rw [ZMod.natCast_self]; ring)
    have val : ∀ (g : L) (u v w : ℤ), g.val = el u v (m * w) → f g = .ofAdd (w : ZMod m) := by
      intro g u v w e
      change Multiplicative.ofAdd (((g.val.val.val 0 2) / (m : ℤ) : ℤ) : ZMod m) = _
      rw [e, coe_el]
      change Multiplicative.ofAdd ((((m : ℤ) * w / m : ℤ)) : ZMod m) = _
      rw [Int.mul_ediv_cancel_left _ m0]
    have ker : f.ker = K.subgroupOf L := by
      ext g
      obtain ⟨a, b, c, hg⟩ := rd g
      rw [MonoidHom.mem_ker, val g _ _ _ hg, Subgroup.mem_subgroupOf, memK, ofAdd_eq_one,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨d, rfl⟩
        exact ⟨a, b, d, by rw [hg, el_inj]; exact ⟨rfl, rfl, by ring⟩⟩
      · rintro ⟨a', b', c', h⟩
        rw [hg, el_inj] at h
        refine ⟨c', mul_left_cancel₀ m0 ?_⟩
        rw [h.2.2]; ring
    have surj : Function.Surjective f := by
      intro t
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective t.toAdd
      have mem : el 0 0 ((m : ℤ) * k) ∈ L := (memL _).2 ⟨0, 0, k, by simp⟩
      refine ⟨⟨_, mem⟩, ?_⟩
      rw [val ⟨_, mem⟩ 0 0 k rfl, hk]; rfl
    rw [Subgroup.relIndex, ← ker, Subgroup.index_ker, MonoidHom.range_eq_top.2 surj,
      Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have conj : y * x ^ m * y⁻¹ = el (m : ℤ) 0 (-(m : ℤ)) := by
    rw [hX, show y = el 0 1 0 from rfl, el_mul, el_inv, el_mul, el_inj]
    exact ⟨by ring, by ring, by ring⟩
  have out : y * x ^ m * y⁻¹ ∉ K := by
    rw [conj, memK]
    rintro ⟨a, b, c, h⟩
    rw [el_inj] at h
    have d : (m : ℤ) * (m * c) = m * (-1) := by rw [mul_neg_one, h.2.2]; ring
    have e := mul_left_cancel₀ m0 d
    have : (m : ℤ) ∣ 1 := ⟨-c, by rw [mul_neg, e, neg_neg]⟩
    have := Int.le_of_dvd one_pos this
    omega
  refine ⟨memK, memL, ?_, KL, idx, conj, out, fun h => out (h.conj_mem _ hxK y)⟩
  intro h
  rw [h, Subgroup.relIndex_self] at idx
  omega

section s11
open Arche.Lessons.CertFour.LinEuclidean.HeisenbergPowers

/-- The image of a triple in `F²`. -/
def vv {F : Type*} [CommRing F] (g : heis F) : Fin 2 → F := ![g.val.val 0 1, g.val.val 1 2]

lemma vv_el {F : Type*} [CommRing F] (a b c : F) : vv (el a b c) = ![a, b] := by
  unfold vv; rw [coe_el]; rfl

lemma vv_mul {F : Type*} [CommRing F] (g h : heis F) : vv (g * h) = vv g + vv h := by
  obtain ⟨a, b, c, rfl⟩ := exists_el g
  obtain ⟨a', b', c', rfl⟩ := exists_el h
  rw [el_mul, vv_el, vv_el, vv_el]
  ext i; fin_cases i <;> simp

def vh (F : Type*) [CommRing F] : heis F →* Multiplicative (Fin 2 → F) :=
  MonoidHom.mk' (fun g => .ofAdd (vv g)) (fun g h => congrArg Multiplicative.ofAdd (vv_mul g h))

lemma vv_pow {F : Type*} [CommRing F] (g : heis F) (k : ℕ) : vv (g ^ k) = k • vv g := by
  induction k with
  | zero =>
    rw [pow_zero, zero_smul, el_one, vv_el]
    ext i; fin_cases i <;> rfl
  | succ k ih => rw [pow_succ, vv_mul, ih, succ_nsmul]

lemma center_vv {F : Type*} [CommRing F] (g : heis F) :
    g ∈ Subgroup.center (heis F) ↔ vv g = 0 := by
  obtain ⟨a, b, c, rfl⟩ := exists_el g
  rw [center_eq, mem_corner, vv_el]
  constructor
  · rintro ⟨d, h⟩
    rw [el_inj] at h
    ext i; fin_cases i <;> simp [h.1, h.2.1]
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    exact ⟨c, by rw [h0, h1]⟩

variable {p : ℕ} [Fact p.Prime]

lemma decomp (a b c : ZMod p) :
    el a b c = el 1 0 0 ^ a.val * el 0 1 0 ^ b.val * ⁅el (1 : ZMod p) 0 0, el 0 1 0⁆ ^ (c - a * b).val := by
  haveI : NeZero p := ⟨(Fact.out (p := p.Prime)).ne_zero⟩
  rw [e_comm, power, power, power, el_mul, el_mul, el_inj]
  simp [ZMod.natCast_zmod_val]

lemma vv_z (φ : MulAut (heis (ZMod p))) : vv (φ ⁅el (1 : ZMod p) 0 0, el 0 1 0⁆) = 0 := by
  rw [map_commutatorElement, commutatorElement_def]
  have inv (g : heis (ZMod p)) : vv g⁻¹ = -vv g := by
    exact congrArg Multiplicative.toAdd (map_inv (vh (ZMod p)) g)
  rw [vv_mul, vv_mul, vv_mul, inv, inv]; abel

def Mf (φ : MulAut (heis (ZMod p))) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![vv (φ (el 1 0 0)) 0, vv (φ (el 0 1 0)) 0; vv (φ (el 1 0 0)) 1, vv (φ (el 0 1 0)) 1]

lemma vv_word (φ : MulAut (heis (ZMod p))) (i j k : ℕ) :
    vv (φ (el 1 0 0 ^ i * el 0 1 0 ^ j * ⁅el (1 : ZMod p) 0 0, el 0 1 0⁆ ^ k)) =
      i • vv (φ (el 1 0 0)) + j • vv (φ (el 0 1 0)) := by
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, vv_mul, vv_mul, vv_pow, vv_pow, vv_pow, vv_z,
    smul_zero, add_zero]

lemma two_cols {R : Type*} [CommRing R] (u w : Fin 2 → R) (a b : R) :
    (fun r => a * u r + b * w r) = !![u 0, w 0; u 1, w 1] *ᵥ ![a, b] := by
  funext r
  fin_cases r <;> simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

lemma cast_smul {m : ℕ} (i : ℕ) (a : ZMod m) (h : (i : ZMod m) = a) (u : Fin 2 → ZMod m) :
    i • u = fun r => a * u r := by
  funext r; rw [Pi.smul_apply, nsmul_eq_mul, h]

lemma Mf_vec (φ : MulAut (heis (ZMod p))) (a b : ZMod p) (i j : ℕ) (hi : (i : ZMod p) = a)
    (hj : (j : ZMod p) = b) :
    i • vv (φ (el 1 0 0)) + j • vv (φ (el 0 1 0)) = Mf φ *ᵥ ![a, b] := by
  rw [cast_smul i a hi, cast_smul j b hj]
  exact two_cols _ _ a b

lemma Mf_spec (φ : MulAut (heis (ZMod p))) (g : heis (ZMod p)) : vv (φ g) = Mf φ *ᵥ vv g := by
  haveI : NeZero p := ⟨(Fact.out (p := p.Prime)).ne_zero⟩
  obtain ⟨a, b, c, rfl⟩ := exists_el g
  rw [vv_el]
  refine (congrArg (fun u => vv (φ u)) (decomp a b c)).trans ?_
  exact (vv_word φ _ _ _).trans (Mf_vec φ a b _ _ (ZMod.natCast_zmod_val a) (ZMod.natCast_zmod_val b))

lemma vv_surj (v : Fin 2 → ZMod p) : ∃ g : heis (ZMod p), vv g = v :=
  ⟨el (v 0) (v 1) 0, by rw [vv_el]; ext i; fin_cases i <;> rfl⟩

lemma mat_ext {M N : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ g : heis (ZMod p), M *ᵥ vv g = N *ᵥ vv g) : M = N := by
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨g, rfl⟩ := vv_surj v
  exact h g

def Phi (p : ℕ) [Fact p.Prime] : MulAut (heis (ZMod p)) →* GL (Fin 2) (ZMod p) :=
  MonoidHom.toHomUnits
    { toFun := Mf
      map_one' := mat_ext (fun g => by rw [← Mf_spec, one_mulVec]; rfl)
      map_mul' := fun φ ψ => mat_ext (fun g => by
        rw [← mulVec_mulVec, ← Mf_spec, ← Mf_spec, ← Mf_spec]; rfl) }

lemma Phi_spec (φ : MulAut (heis (ZMod p))) (g : heis (ZMod p)) :
    vv (φ g) = (Phi p φ).val *ᵥ vv g := Mf_spec φ g

lemma Phi_ker_iff (φ : MulAut (heis (ZMod p))) :
    φ ∈ (Phi p).ker ↔ ∀ g, vv (φ g) = vv g := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h g
    rw [Phi_spec, h, Units.val_one, one_mulVec]
  · intro h
    apply Units.ext
    exact mat_ext (fun g => by rw [← Phi_spec, h, Units.val_one, one_mulVec])

lemma conj_card : Nat.card (MulAut.conj : heis (ZMod p) →* MulAut (heis (ZMod p))).range = p ^ 2 := by
  have hp := (Fact.out (p := p.Prime))
  have k : (MulAut.conj : heis (ZMod p) →* MulAut (heis (ZMod p))).ker = Subgroup.center _ := by
    ext h
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro e g
      have := DFunLike.congr_fun e g
      rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at this
      exact this.symm
    · intro e
      ext g : 1
      rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul]
      exact (e g).symm
  have h := card_ker_mul_card_of_surjective
    (f := (MulAut.conj : heis (ZMod p) →* MulAut (heis (ZMod p))).rangeRestrict)
    (MonoidHom.rangeRestrict_surjective _)
  rw [MonoidHom.ker_rangeRestrict, k, card_center, card] at h
  exact Nat.eq_of_mul_eq_mul_left hp.pos (h.trans (by ring))

lemma ker_eq : (Phi p).ker = (MulAut.conj : heis (ZMod p) →* MulAut (heis (ZMod p))).range := by
  haveI : NeZero p := ⟨(Fact.out (p := p.Prime)).ne_zero⟩
  have le : (MulAut.conj : heis (ZMod p) →* MulAut (heis (ZMod p))).range ≤ (Phi p).ker := by
    rintro _ ⟨h, rfl⟩
    rw [Phi_ker_iff]
    intro g
    rw [MulAut.conj_apply]
    have inv : vv h⁻¹ = -vv h := congrArg Multiplicative.toAdd (map_inv (vh (ZMod p)) h)
    rw [vv_mul, vv_mul, inv]; abel
  have small : Nat.card (Phi p).ker ≤ p ^ 2 := by
    have inj : Function.Injective (fun φ : (Phi p).ker =>
        ((φ.val (el 1 0 0)).val.val 0 2, (φ.val (el 0 1 0)).val.val 0 2)) := by
      intro φ ψ e
      have same : ∀ u : heis (ZMod p), (φ.val u).val.val 0 2 = (ψ.val u).val.val 0 2 →
          φ.val u = ψ.val u := by
        intro u h
        have v : vv (φ.val u) = vv (ψ.val u) := by
          rw [(Phi_ker_iff _).1 φ.2, (Phi_ker_iff _).1 ψ.2]
        obtain ⟨a, b, c, h1⟩ := exists_el (φ.val u)
        obtain ⟨a', b', c', h2⟩ := exists_el (ψ.val u)
        rw [h1, h2, vv_el, vv_el] at v
        rw [h1, h2] at h ⊢
        rw [el_inj]
        refine ⟨congrFun v 0, congrFun v 1, ?_⟩
        rw [coe_el, coe_el] at h
        exact h
      have ex := same _ (congrArg Prod.fst e)
      have ey := same _ (congrArg Prod.snd e)
      apply Subtype.ext
      ext g : 1
      obtain ⟨a, b, c, rfl⟩ := exists_el g
      rw [decomp a b c]
      simp only [map_mul, map_pow, map_commutatorElement, ex, ey]
    refine (Nat.card_le_card_of_injective _ inj).trans_eq ?_
    rw [Nat.card_prod, Nat.card_zmod, sq]
  haveI : Finite (heis (ZMod p)) := Nat.finite_of_card_ne_zero (by
    rw [card]; exact pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero)
  haveI : Finite (MulAut (heis (ZMod p))) :=
    Finite.of_injective (fun φ => (φ : heis (ZMod p) → heis (ZMod p))) DFunLike.coe_injective
  exact (Subgroup.eq_of_le_of_card_ge le (by rw [conj_card]; exact small)).symm

def phiM (t : ZMod p) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (g : heis (ZMod p)) : heis (ZMod p) :=
  el (M 0 0 * g.val.val 0 1 + M 0 1 * g.val.val 1 2) (M 1 0 * g.val.val 0 1 + M 1 1 * g.val.val 1 2)
    (M.det * (g.val.val 0 2 - t * g.val.val 0 1 * g.val.val 1 2) +
      t * (M 0 0 * g.val.val 0 1 + M 0 1 * g.val.val 1 2) *
        (M 1 0 * g.val.val 0 1 + M 1 1 * g.val.val 1 2))

lemma phiM_el (t : ZMod p) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b c : ZMod p) :
    phiM t M (el a b c) = el (M 0 0 * a + M 0 1 * b) (M 1 0 * a + M 1 1 * b)
      (M.det * (c - t * a * b) + t * (M 0 0 * a + M 0 1 * b) * (M 1 0 * a + M 1 1 * b)) := by
  unfold phiM; rw [coe_el]; rfl

lemma phiM_mul (t : ZMod p) (ht : 2 * t = 1) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (g h : heis (ZMod p)) : phiM t M (g * h) = phiM t M g * phiM t M h := by
  obtain ⟨a, b, c, rfl⟩ := exists_el g
  obtain ⟨a', b', c', rfl⟩ := exists_el h
  rw [el_mul, phiM_el, phiM_el, phiM_el, el_mul, el_inj]
  refine ⟨by ring, by ring, ?_⟩
  rw [det_fin_two]
  linear_combination ((M 0 0 * a + M 0 1 * b) * (M 1 0 * a' + M 1 1 * b')
    - (M 0 0 * M 1 1 - M 0 1 * M 1 0) * a * b') * ht

lemma Phi_surj (hp : Odd p) : Function.Surjective (Phi p) := by
  have prime := (Fact.out (p := p.Prime))
  haveI : NeZero p := ⟨prime.ne_zero⟩
  haveI : Finite (heis (ZMod p)) := Nat.finite_of_card_ne_zero (by
    rw [card]; exact pow_ne_zero _ prime.ne_zero)
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).1 this
    subst this; exact absurd hp (by decide)
  have ht : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ two
  intro M
  let f : heis (ZMod p) →* heis (ZMod p) := MonoidHom.mk' (phiM 2⁻¹ M.val) (phiM_mul _ ht _)
  have fv (g) : vv (f g) = M.val *ᵥ vv g := by
    obtain ⟨a, b, c, rfl⟩ := exists_el g
    change vv (phiM _ _ _) = _
    rw [phiM_el, vv_el, vv_el]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have d0 : M.val.det ≠ 0 := GeneralLinearGroup.det_ne_zero M
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have v0 : vv g = 0 := by
      have h := fv g
      rw [hg] at h
      have one : vv (1 : heis (ZMod p)) = 0 := congrArg Multiplicative.toAdd (map_one (vh (ZMod p)))
      rw [one] at h
      exact eq_zero_of_mulVec_eq_zero d0 h.symm
    obtain ⟨a, b, c, rfl⟩ := exists_el g
    rw [vv_el] at v0
    have ha : a = 0 := congrFun v0 0
    have hb : b = 0 := congrFun v0 1
    subst ha hb
    change phiM _ _ _ = 1 at hg
    rw [phiM_el, el_one, el_inj] at hg
    have := hg.2.2
    simp [d0] at this
    rw [this]; exact el_one.symm
  refine ⟨MulEquiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩, Units.ext ?_⟩
  exact mat_ext (fun g => by rw [← Phi_spec]; exact fv g)

lemma stab2 : ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), A * B = 1 → A *ᵥ ![1, 1] = ![1, 1] →
    A = 1 ∨ A = !![0, 1; 1, 0] := by
  decide +kernel

lemma two_case : ¬ Function.Surjective (Phi 2) ∧ Nat.card (Phi 2).range = 2 := by
  have sq1 (a b c : ZMod 2) : el a b c ^ 2 ≠ 1 ↔ a = 1 ∧ b = 1 := by
    rw [sq2, el_one, Ne, el_inj]
    revert a b; decide
  obtain ⟨sw, swe⟩ : ∃ sw : heis (ZMod 2) → heis (ZMod 2),
      ∀ a b c : ZMod 2, sw (el a b c) = el b a (c + a * b) :=
    ⟨fun g => el (g.val.val 1 2) (g.val.val 0 1) (g.val.val 0 2 + g.val.val 0 1 * g.val.val 1 2),
      fun a b c => by simp only [coe_el]; rfl⟩
  have two : (2 : ZMod 2) = 0 := by decide
  have inv (g : heis (ZMod 2)) : sw (sw g) = g := by
    obtain ⟨a, b, c, rfl⟩ := exists_el g
    rw [swe, swe, el_inj]; exact ⟨rfl, rfl, by linear_combination (a * b) * two⟩
  have hom (g h : heis (ZMod 2)) : sw (g * h) = sw g * sw h := by
    obtain ⟨a, b, c, rfl⟩ := exists_el g
    obtain ⟨a', b', c', rfl⟩ := exists_el h
    rw [el_mul, swe, swe, swe, el_mul, el_inj]
    exact ⟨rfl, rfl, by linear_combination (a * b') * two⟩
  let ψ : MulAut (heis (ZMod 2)) :=
    { toFun := sw, invFun := sw, left_inv := inv, right_inv := inv, map_mul' := hom }
  have fix (φ : MulAut (heis (ZMod 2))) : (Phi 2 φ).val *ᵥ ![1, 1] = ![1, 1] := by
    have h := Phi_spec φ (el 1 1 0)
    rw [vv_el] at h
    rw [← h]
    have n : (φ (el 1 1 0)) ^ 2 ≠ 1 := by
      rw [← map_pow, Ne, map_eq_one_iff φ φ.injective]
      exact (sq1 1 1 0).2 ⟨rfl, rfl⟩
    obtain ⟨a, b, c, e⟩ := exists_el (φ (el 1 1 0))
    rw [e] at n ⊢
    obtain ⟨ha, hb⟩ := (sq1 a b c).1 n
    rw [vv_el, ha, hb]
  have swM : (Phi 2 ψ).val = !![0, 1; 1, 0] := by
    refine mat_ext (fun g => ?_)
    rw [← Phi_spec]
    obtain ⟨a, b, c, rfl⟩ := exists_el g
    change vv (sw _) = _
    rw [swe, vv_el, vv_el]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have one : (Phi 2 ψ) ≠ 1 := by
    intro h
    have := congrArg Units.val h
    rw [swM, Units.val_one] at this
    have := congrFun (congrFun this 0) 0
    simp at this
  have rng : ((Phi 2).range : Set (GL (Fin 2) (ZMod 2))) = {1, Phi 2 ψ} := by
    ext M
    constructor
    · rintro ⟨φ, rfl⟩
      rcases stab2 _ _ (Phi 2 φ).val_inv (fix φ) with h | h
      · exact Or.inl (Units.ext h)
      · exact Or.inr (Units.ext (h.trans swM.symm))
    · rintro (rfl | rfl)
      exacts [one_mem _, ⟨ψ, rfl⟩]
  refine ⟨fun h => ?_, ?_⟩
  · let N : GL (Fin 2) (ZMod 2) := ⟨!![1, 1; 0, 1], !![1, 1; 0, 1], by decide, by decide⟩
    obtain ⟨φ, hφ⟩ := h N
    have := fix φ
    rw [hφ] at this
    have := congrFun this 0
    revert this; decide
  · change Nat.card ((Phi 2).range : Set (GL (Fin 2) (ZMod 2))) = 2
    rw [rng, Nat.card_coe_set_eq, Set.ncard_pair one.symm]

end s11

/-- x.grp.linear.unitriangular-and-heisenberg.11.solution -/
theorem s11 (p : ℕ) [Fact p.Prime] :
    -- H/Z is F_p^2
    (∀ g h : heis (ZMod p), vv (g * h) = vv g + vv h) ∧
    Function.Surjective (vv : heis (ZMod p) → Fin 2 → ZMod p) ∧
    (∀ g : heis (ZMod p), g ∈ Subgroup.center (heis (ZMod p)) ↔ vv g = 0) ∧
    ∃ Φ : MulAut (heis (ZMod p)) →* GL (Fin 2) (ZMod p),
      -- (a)
      (∀ φ g, vv (φ g) = (Φ φ).val *ᵥ vv g) ∧
      -- (b)
      Φ.ker = (MulAut.conj : heis (ZMod p) →* MulAut (heis (ZMod p))).range ∧
      Nat.card Φ.ker = p ^ 2 ∧
      -- (c)
      (Odd p → Function.Surjective Φ ∧
        Nat.card (MulAut (heis (ZMod p))) = p ^ 2 * Nat.card (GL (Fin 2) (ZMod p)) ∧
        Nat.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) ∧
        Nat.card (MulAut (heis (ZMod p))) = p ^ 3 * (p - 1) ^ 2 * (p + 1) ∧
        (p = 3 → Nat.card (MulAut (heis (ZMod p))) = 432)) ∧
      -- (d)
      (p = 2 → ¬ Function.Surjective Φ ∧ Nat.card (MulAut (heis (ZMod p))) = 8) := by
  have prime := (Fact.out (p := p.Prime))
  haveI : NeZero p := ⟨prime.ne_zero⟩
  have kc : Nat.card (Phi p).ker = p ^ 2 := by rw [ker_eq, conj_card]
  have total : Nat.card (MulAut (heis (ZMod p))) = p ^ 2 * Nat.card (Phi p).range := by
    rw [← kc, ← Subgroup.index_ker, Subgroup.card_mul_index]
  refine ⟨vv_mul, vv_surj, center_vv, Phi p, Phi_spec, ker_eq, kc, fun hp => ?_, ?_⟩
  · have s := Phi_surj hp
    have t : Nat.card (MulAut (heis (ZMod p))) = p ^ 2 * Nat.card (GL (Fin 2) (ZMod p)) := by
      rw [total, MonoidHom.range_eq_top.2 s, Subgroup.card_top]
    have gl : Nat.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
      rw [Matrix.card_GL_field, Fin.prod_univ_two, ZMod.card]
      simp
    have f : Nat.card (MulAut (heis (ZMod p))) = p ^ 3 * (p - 1) ^ 2 * (p + 1) := by
      rw [t, gl]
      obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := prime.pos; omega⟩
      have a : (k + 1) ^ 2 - 1 = k * (k + 2) := by
        rw [show (k + 1) ^ 2 = k * (k + 2) + 1 by ring, Nat.add_sub_cancel]
      have b : (k + 1) ^ 2 - (k + 1) = k * (k + 1) := by
        rw [show (k + 1) ^ 2 = k * (k + 1) + (k + 1) by ring, Nat.add_sub_cancel]
      rw [a, b, Nat.add_sub_cancel]; ring
    exact ⟨s, t, gl, f, fun h => by rw [f, h]; rfl⟩
  · intro h
    subst h
    refine ⟨two_case.1, ?_⟩
    rw [total, two_case.2]; rfl

section s12

lemma card_pre {G H : Type*} [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f)
    (P : H → Prop) :
    Nat.card {g : G // P (f g)} = Nat.card {h : H // P h} * Nat.card f.ker := by
  choose sec hsec using hf
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun g => (⟨f g.1, g.2⟩, ⟨(sec (f g.1))⁻¹ * g.1, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hsec, inv_mul_cancel]⟩)
      invFun := fun x => ⟨sec x.1.1 * x.2.1, by
        rw [map_mul, MonoidHom.mem_ker.1 x.2.2, mul_one, hsec]; exact x.1.2⟩
      left_inv := fun g => Subtype.ext (mul_inv_cancel_left _ _)
      right_inv := fun x => by
        have e : f (sec x.1.1 * x.2.1) = x.1.1 := by
          rw [map_mul, MonoidHom.mem_ker.1 x.2.2, mul_one, hsec]
        refine Prod.ext (Subtype.ext e) (Subtype.ext ?_)
        change (sec (f (sec x.1.1 * x.2.1)))⁻¹ * (sec x.1.1 * x.2.1) = x.2.1
        rw [e, inv_mul_cancel_left] }

variable {p : ℕ} [Fact p.Prime]

lemma pow_one_iff {n : ℕ} (g : U (ZMod p) n) : g ^ p = 1 ↔ (V g - 1) ^ p = 0 := by
  constructor
  · intro h
    have := powp p g
    rw [h, Vone] at this
    exact left_eq_add.mp this
  · intro h
    apply extV
    rw [powp, h, add_zero, Vone]

lemma ord_iff {G : Type*} [Group G] (g : G) : orderOf g = p ↔ g ^ p = 1 ∧ g ≠ 1 := by
  have hp := Fact.out (p := p.Prime)
  refine ⟨fun h => ⟨h ▸ pow_orderOf_eq_one g, fun e => ?_⟩, fun h => orderOf_eq_prime h.1 h.2⟩
  rw [e, orderOf_one] at h
  exact hp.ne_one h.symm

lemma card_pow_one {G : Type*} [Group G] [Finite G] :
    Nat.card {g : G // g ^ p = 1} = Nat.card {g : G // orderOf g = p} + 1 := by
  have e : {g : G | g ^ p = 1} = insert 1 {g : G | orderOf g = p} := by
    ext g
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, ord_iff]
    by_cases h : g = 1
    · simp [h]
    · simp [h]
  change Nat.card ({g : G | g ^ p = 1} : Set G) = Nat.card ({g : G | orderOf g = p} : Set G) + 1
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, e, Set.ncard_insert_of_notMem]
  change ¬ orderOf (1 : G) = p
  rw [orderOf_one]
  exact (Fact.out (p := p.Prime)).ne_one.symm

lemma gap_pow {F : Type*} [Field F] {n : ℕ} (N : Matrix (Fin n) (Fin n) F) (h : Gap 1 N) (k : ℕ) :
    Gap k (N ^ k) := by
  induction k with
  | zero => intro r l hl; rw [pow_zero, Matrix.one_apply_ne (by omega)]
  | succ k ih => rw [pow_succ]; exact ih.mul h

lemma chain_entry {F : Type*} [Field F] {n : ℕ} (N : Matrix (Fin n) (Fin n) F) (h : Gap 1 N)
    (f : ℕ → F) (hf : ∀ a b : Fin n, b.val = a.val + 1 → f a.val = N a b) (k : ℕ)
    (i j : Fin n) (e : j.val = i.val + k) :
    (N ^ k) i j = ∏ t ∈ Finset.range k, f (i.val + t) := by
  induction k generalizing j with
  | zero =>
    have : i = j := Fin.ext (by omega)
    subst this; simp
  | succ k ih =>
    let l : Fin n := ⟨i.val + k, by omega⟩
    have lv : l.val = i.val + k := rfl
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single l, ih l lv, Finset.prod_range_succ,
      ← lv, hf l j (by omega)]
    · intro b _ hb
      have : b.val ≠ i.val + k := fun c => hb (Fin.ext c)
      rcases lt_or_gt_of_ne this with c | c
      · rw [gap_pow N h k i b c, zero_mul]
      · rw [h b j (by omega), mul_zero]
    · simp

lemma top_power (g : U (ZMod p) (p + 1)) :
    (V g - 1) ^ p = 0 ↔ ¬ ∀ a : Fin p, V g a.castSucc a.succ ≠ 0 := by
  let f : ℕ → ZMod p := fun t => if h : t < p then V g (⟨t, h⟩ : Fin p).castSucc (⟨t, h⟩ : Fin p).succ else 0
  have hN : Gap 1 (V g - 1) := unit g
  have off (a b : Fin (p + 1)) (h : b.val = a.val + 1) : f a.val = (V g - 1) a b := by
    have ha : a.val < p := by omega
    have e1 : (⟨a.val, ha⟩ : Fin p).castSucc = a := Fin.ext rfl
    have e2 : (⟨a.val, ha⟩ : Fin p).succ = b := Fin.ext h.symm
    have ne : a ≠ b := fun c => by rw [c] at h; omega
    simp only [f, dite_eq_left ha, e1, e2, Matrix.sub_apply, Matrix.one_apply_ne ne, sub_zero]
  have key : ((V g - 1) ^ p) 0 (Fin.last p) = ∏ a : Fin p, V g a.castSucc a.succ := by
    rw [chain_entry _ hN f off p 0 (Fin.last p) (by simp), ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [Fin.val_zero, zero_add, f, dite_eq_left a.isLt]
  have pn : (V g - 1) ^ p = 0 ↔ ∏ a : Fin p, V g a.castSucc a.succ = 0 := by
    constructor
    · intro h; rw [← key, h]; rfl
    · intro h
      ext i j
      by_cases c : j.val < i.val + p
      · exact gap_pow _ hN p i j c
      · have hi : i = 0 := Fin.ext (show i.val = 0 by omega)
        have hj : j = Fin.last p := Fin.ext (show j.val = p by omega)
        rw [hi, hj, key, h]; rfl
  rw [pn, Finset.prod_eq_zero_iff]
  simp

lemma ord_sq (g : U (ZMod p) (p + 1)) : orderOf g = p ^ 2 ↔ ¬ g ^ p = 1 := by
  have hp := Fact.out (p := p.Prime)
  have all : g ^ p ^ 2 = 1 := by
    have h : (V g - 1) ^ p ^ 2 = 0 := by
      refine pow_eq_zero_of_le ?_ (uni_nil g)
      have := hp.two_le
      nlinarith
    apply extV
    have e := Orders.powers (n := p + 1) (F := ZMod p) p g.val 2
    change (g ^ p ^ 2).val.val = _
    rw [SubmonoidClass.coe_pow, e]
    change 1 + (V g - 1) ^ p ^ 2 = _
    rw [h, add_zero, Vone]
  constructor
  · intro h c
    have d := orderOf_dvd_of_pow_eq_one c
    rw [h] at d
    have := Nat.le_of_dvd hp.pos d
    have := hp.two_le
    nlinarith
  · intro h
    exact orderOf_eq_prime_pow (p := p) (n := 1) (by simpa using h) all

lemma card_sq : Nat.card {g : U (ZMod p) (p + 1) // orderOf g = p ^ 2} =
    (p - 1) ^ p * p ^ ((p + 1) * p / 2 - p) := by
  have hp := Fact.out (p := p.Prime)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have t : level (ZMod p) (p + 1) 1 = ⊤ := level_one _ _
  let r := Levels.read (ZMod p) (p + 1) 0
  have e1 : {g : U (ZMod p) (p + 1) // orderOf g = p ^ 2} ≃
      {g : level (ZMod p) (p + 1) (0 + 1) // ∀ a, Multiplicative.toAdd (r g) a ≠ 0} :=
    ((Equiv.subtypeUnivEquiv (p := fun g => g ∈ level (ZMod p) (p + 1) (0 + 1))
      (fun g => by rw [Nat.zero_add, t]; trivial)).symm.subtypeEquiv (fun g => by
        rw [ord_sq, pow_one_iff, top_power, not_not]; rfl))
  have c1 : Nat.card {h : Multiplicative (Fin (p + 1 - (0 + 1)) → ZMod p) //
      ∀ a, Multiplicative.toAdd h a ≠ 0} = (p - 1) ^ p := by
    have e : {h : Multiplicative (Fin (p + 1 - (0 + 1)) → ZMod p) //
        ∀ a, Multiplicative.toAdd h a ≠ 0} ≃ (Fin p → (ZMod p)ˣ) :=
      (Multiplicative.toAdd.subtypeEquiv (q := fun f : Fin p → ZMod p => ∀ a, f a ≠ 0)
        (fun _ => Iff.rfl)).trans
        ((Equiv.subtypePiEquivPi (p := fun _ (v : ZMod p) => v ≠ 0)).trans
          (Equiv.piCongrRight fun _ => unitsEquivNeZero.symm))
    rw [Nat.card_congr e, Nat.card_fun, Nat.card_units, Nat.card_zmod, Nat.card_fin]
  have c2 : Nat.card r.ker = p ^ ((p - 1) * p / 2) := by
    change Nat.card (Levels.read (ZMod p) (p + 1) 0).ker = _
    rw [Levels.kernel, Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (Shared.incl (Nat.le_succ 1))).toEquiv, card_level _ _ _ (by omega), Nat.card_zmod]
    have a : p + 1 - (0 + 2) = p - 1 := by omega
    have b : p - 1 + 1 = p := by have := hp.pos; omega
    rw [a, b]
  rw [Nat.card_congr e1,
    card_pre r Levels.onto (fun h => ∀ a, Multiplicative.toAdd h a ≠ 0), c1, c2]
  congr 2
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [Nat.add_sub_cancel, show (k + 1 + 1) * (k + 1) = k * (k + 1) + 2 * (k + 1) by ring,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 2), Nat.add_sub_cancel]

lemma card_top_p : Nat.card {g : U (ZMod p) (p + 1) // orderOf g = p} =
    p ^ ((p + 1) * p / 2) - (p - 1) ^ p * p ^ ((p + 1) * p / 2 - p) - 1 := by
  classical
  haveI : NeZero p := ⟨(Fact.out (p := p.Prime)).ne_zero⟩
  have total : Nat.card (U (ZMod p) (p + 1)) = p ^ ((p + 1) * p / 2) := by
    rw [card_U, Nat.card_zmod, Nat.add_sub_cancel, mul_comm]
  have split := Nat.card_congr (Equiv.sumCompl (fun g : U (ZMod p) (p + 1) => g ^ p = 1))
  rw [Nat.card_sum, card_pow_one, total] at split
  have c : Nat.card {g : U (ZMod p) (p + 1) // ¬ g ^ p = 1} =
      Nat.card {g : U (ZMod p) (p + 1) // orderOf g = p ^ 2} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun g => (ord_sq g).symm))
  rw [c, card_sq] at split
  omega

lemma conj1 (n : ℕ) (h : n ≤ p) :
    (∀ g : U (ZMod p) n, g ≠ 1 → orderOf g = p) ∧
    Nat.card {g : U (ZMod p) n // orderOf g = p} = p ^ (n * (n - 1) / 2) - 1 := by
  haveI : NeZero p := ⟨(Fact.out (p := p.Prime)).ne_zero⟩
  have all (g : U (ZMod p) n) : g ^ p = 1 :=
    (pow_one_iff g).2 (pow_eq_zero_of_le h (uni_nil g))
  refine ⟨fun g hg => (ord_iff g).2 ⟨all g, hg⟩, ?_⟩
  have c := card_pow_one (p := p) (G := U (ZMod p) n)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv all), card_U, Nat.card_zmod] at c
  have e : (n - 1) * (n - 1 + 1) / 2 = n * (n - 1) / 2 := by
    rcases n with _ | k
    · rfl
    · rw [Nat.add_sub_cancel, mul_comm]
  rw [e] at c
  omega

lemma conj3 (n : ℕ) (hn : 2 ≤ n) : p ∣ Nat.card {g : U (ZMod p) n // g ^ p = 1} := by
  have hp := Fact.out (p := p.Prime)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let X := {g : U (ZMod p) n // g ^ p = 1}
  letI : MulAction (U (ZMod p) n) X :=
    { smul := fun h x => ⟨h * x.1 * h⁻¹, by rw [conj_pow, x.2, mul_one, mul_inv_cancel]⟩
      one_smul := fun x => Subtype.ext (by change 1 * x.1 * 1⁻¹ = x.1; group)
      mul_smul := fun a b x => Subtype.ext
        (by change a * b * x.1 * (a * b)⁻¹ = a * (b * x.1 * b⁻¹) * a⁻¹; group) }
  have pg : IsPGroup p (U (ZMod p) n) :=
    IsPGroup.of_card (n := (n - 1) * (n - 1 + 1) / 2) (by rw [card_U, Nat.card_zmod])
  have m := pg.card_modEq_card_fixedPoints X
  have cen := Series.centre (ZMod p) n hn
  have cp (g : U (ZMod p) n) (hg : g ∈ Subgroup.center (U (ZMod p) n)) : g ^ p = 1 := by
    obtain ⟨c, hc⟩ := (cen.2 g).1 hg
    rw [pow_one_iff, hc, add_sub_cancel_left]
    refine pow_eq_zero_of_le hp.two_le ?_
    rw [sq]
    exact single_mul_single_of_ne _ _ _ _ (by simp [Fin.ext_iff]; omega) _
  have fx : MulAction.fixedPoints (U (ZMod p) n) X ≃ Subgroup.center (U (ZMod p) n) :=
    { toFun := fun x => ⟨x.1.1, Subgroup.mem_center_iff.2 (fun h => by
        have := congrArg Subtype.val (x.2 h)
        change h * x.1.1 * h⁻¹ = x.1.1 at this
        exact mul_inv_eq_iff_eq_mul.1 this)⟩
      invFun := fun z => ⟨⟨z.1, cp _ z.2⟩, fun h => Subtype.ext (by
        change h * z.1 * h⁻¹ = z.1
        exact mul_inv_eq_iff_eq_mul.2 (Subgroup.mem_center_iff.1 z.2 h))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have cc : Nat.card (Subgroup.center (U (ZMod p) n)) = p := by
    rw [cen.1, card_level _ _ _ (by omega), Nat.card_zmod, show n - (n - 1) = 1 by omega]
    simp
  rw [Nat.card_congr fx, cc] at m
  exact Nat.modEq_zero_iff_dvd.1 (m.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))

def m4 (t : Fin 6 → ZMod 2) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![1, t 0, t 1, t 2; 0, 1, t 3, t 4; 0, 0, 1, t 5; 0, 0, 0, 1]

lemma m4_count : Fintype.card {t : Fin 6 → ZMod 2 // m4 t * m4 t = 1} = 28 := by
  decide +kernel

lemma m4_tri (t : Fin 6 → ZMod 2) :
    (∀ i j, j < i → m4 t i j = 0) ∧ ∀ i, m4 t i i = 1 := by
  refine tri_of _ ?_
  revert t
  decide +kernel

lemma m4_unit (t : Fin 6 → ZMod 2) : IsUnit (m4 t) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular
    (show (m4 t).BlockTriangular id from fun i j h => (m4_tri t).1 i j h)]
  simp [(m4_tri t).2]

noncomputable def u4 (t : Fin 6 → ZMod 2) : U (ZMod 2) 4 := ⟨(m4_unit t).unit, m4_tri t⟩

lemma u4_bij : Function.Bijective u4 := by
  constructor
  · intro a b h
    have e : m4 a = m4 b := congrArg V h
    have q (i j : Fin 4) := congrFun (congrFun e i) j
    funext k
    fin_cases k
    exacts [q 0 1, q 0 2, q 0 3, q 1 2, q 1 3, q 2 3]
  · intro g
    refine ⟨![V g 0 1, V g 0 2, V g 0 3, V g 1 2, V g 1 3, V g 2 3], extV ?_⟩
    have h0 (i j : Fin 4) (h : j < i) : V g i j = 0 := g.property.1 i j h
    have h1 (i : Fin 4) : V g i i = 1 := g.property.2 i
    change m4 _ = V g
    ext i j
    fin_cases i <;> fin_cases j <;> simp [m4, h1, h0 1 0 (by decide), h0 2 0 (by decide),
      h0 2 1 (by decide), h0 3 0 (by decide), h0 3 1 (by decide), h0 3 2 (by decide)]

lemma u42 : Nat.card {g : U (ZMod 2) 4 // orderOf g = 2} = 27 := by
  have c := card_pow_one (p := 2) (G := U (ZMod 2) 4)
  have e : {t : Fin 6 → ZMod 2 // m4 t * m4 t = 1} ≃ {g : U (ZMod 2) 4 // g ^ 2 = 1} :=
    (Equiv.ofBijective u4 u4_bij).subtypeEquiv (fun t => by
      change _ ↔ u4 t ^ 2 = 1
      rw [sq]
      constructor
      · intro h; exact extV h
      · intro h; exact congrArg V h)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, m4_count] at c
  omega

end s12

/-- x.grp.linear.unitriangular-and-heisenberg.12.solution -/
theorem s12 :
    -- the table: orders of the groups
    (Nat.card (U (ZMod 2) 3) = 8 ∧ Nat.card (U (ZMod 3) 3) = 27 ∧ Nat.card (U (ZMod 5) 3) = 125 ∧
      Nat.card (U (ZMod 2) 4) = 64 ∧ Nat.card (U (ZMod 3) 4) = 729 ∧
      Nat.card (U (ZMod 5) 4) = 15625) ∧
    -- the table: elements of order p
    (Nat.card {g : U (ZMod 2) 3 // orderOf g = 2} = 5 ∧
      Nat.card {g : U (ZMod 3) 3 // orderOf g = 3} = 26 ∧
      Nat.card {g : U (ZMod 5) 3 // orderOf g = 5} = 124 ∧
      Nat.card {g : U (ZMod 2) 4 // orderOf g = 2} = 27 ∧
      Nat.card {g : U (ZMod 3) 4 // orderOf g = 3} = 512 ∧
      Nat.card {g : U (ZMod 5) 4 // orderOf g = 5} = 15624) ∧
    -- conjecture 1
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ), n ≤ p →
      (∀ g : U (ZMod p) n, g ≠ 1 → orderOf g = p) ∧
      Nat.card {g : U (ZMod p) n // orderOf g = p} = p ^ (n * (n - 1) / 2) - 1) ∧
    -- conjecture 2
    (∀ (p : ℕ) [Fact p.Prime],
      (∀ g : U (ZMod p) (p + 1), orderOf g = p ^ 2 ↔ ∀ a : Fin p, V g a.castSucc a.succ ≠ 0) ∧
      Nat.card {g : U (ZMod p) (p + 1) // orderOf g = p ^ 2} =
        (p - 1) ^ p * p ^ ((p + 1) * p / 2 - p)) ∧
    -- conjecture 3
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 2 ≤ n →
      p ∣ Nat.card {g : U (ZMod p) n // g ^ p = 1} ∧
      Nat.card {g : U (ZMod p) n // g ^ p = 1} = Nat.card {g : U (ZMod p) n // orderOf g = p} + 1) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨?_, ⟨?_, ?_, ?_, u42, ?_, ?_⟩, fun p _ n h => conj1 n h, fun p _ => ⟨fun g => ?_, card_sq⟩,
    fun p hp n hn => ⟨conj3 n hn, ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [card_U, Nat.card_zmod] <;> norm_num
  · exact (card_top_p (p := 2)).trans (by norm_num)
  · exact (conj1 (p := 3) 3 le_rfl).2.trans (by norm_num)
  · exact (conj1 (p := 5) 3 (by norm_num)).2.trans (by norm_num)
  · exact (card_top_p (p := 3)).trans (by norm_num)
  · exact (conj1 (p := 5) 4 (by norm_num)).2.trans (by norm_num)
  · rw [ord_sq, pow_one_iff, top_power, not_not]
  · haveI : NeZero p := ⟨hp.out.ne_zero⟩
    exact card_pow_one

/-- x.grp.linear.unitriangular-and-heisenberg.13.solution -/
theorem s13 (F : Type*) [Field F] :
    (∀ a b c a' b' c' : F,
      el a b c * el a' b' c' = el (a + a') (b + b') (c + c' + a * b') ∧
      el a' b' c' * el a b c = el (a + a') (b + b') (c + c' + a' * b) ∧
      (el a b c * el a' b' c' = el a' b' c' * el a b c ↔ c + c' + a * b' = c + c' + a' * b) ∧
      (el a b c * el a' b' c' = el a' b' c' * el a b c ↔ a * b' - a' * b = 0) ∧
      (!![a, a'; b, b'] : Matrix (Fin 2) (Fin 2) F).det = a * b' - a' * b ∧
      (a * b' - a' * b = 0 ↔ ¬ LinearIndependent F ![![a, b], ![a', b']]) ∧
      (el a b c * el a' b' c' = el a' b' c' * el a b c ↔
        ¬ LinearIndependent F ![![a, b], ![a', b']]) ∧
      ⁅el a b c, el a' b' c'⁆ = el 0 0 (a * b' - a' * b)) ∧
    -- the commutator read on H/Z = F²
    Function.Surjective (vv : heis F → Fin 2 → F) ∧
    (∀ g : heis F, g ∈ Subgroup.center (heis F) ↔ vv g = 0) ∧
    ∃ B : (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] F,
      (∀ g h : heis F, ⁅g, h⁆ = el 0 0 (B (vv g) (vv h))) ∧
      (∀ u v, B u v = -B v u) ∧
      (∀ u v : Fin 2 → F, B u v = (!![u 0, v 0; u 1, v 1] : Matrix (Fin 2) (Fin 2) F).det) := by
  have det : ∀ a b a' b' : F, (!![a, a'; b, b'] : Matrix (Fin 2) (Fin 2) F).det = a * b' - a' * b :=
    fun a b a' b' => det_fin_two_of _ _ _ _
  refine ⟨fun a b c a' b' c' => ?_, fun v => ⟨el (v 0) (v 1) 0, ?_⟩, center_vv, ?_⟩
  · have h1 := el_mul a b c a' b' c'
    have h2 : el a' b' c' * el a b c = el (a + a') (b + b') (c + c' + a' * b) := by
      rw [el_mul, el_inj]; exact ⟨add_comm _ _, add_comm _ _, by ring⟩
    have c1 : el a b c * el a' b' c' = el a' b' c' * el a b c ↔ c + c' + a * b' = c + c' + a' * b := by
      rw [h1, h2, el_inj]; simp
    have c2 : el a b c * el a' b' c' = el a' b' c' * el a b c ↔ a * b' - a' * b = 0 := by
      rw [c1, add_right_inj, sub_eq_zero]
    have li : a * b' - a' * b = 0 ↔ ¬ LinearIndependent F ![![a, b], ![a', b']] := by
      have r : (!![a, b; a', b'] : Matrix (Fin 2) (Fin 2) F).row = ![![a, b], ![a', b']] := rfl
      rw [← r, Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, not_not, det_fin_two_of, mul_comm b a']
    exact ⟨h1, h2, c1, c2, det _ _ _ _, li, c2.trans li, el_comm ..⟩
  · rw [vv_el]; ext i; fin_cases i <;> rfl
  · let B : (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] F :=
      LinearMap.mk₂ F (fun u v => u 0 * v 1 - v 0 * u 1)
        (fun _ _ _ => by simp only [Pi.add_apply]; ring)
        (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ => by simp only [Pi.add_apply]; ring)
        (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    have Bv (u v : Fin 2 → F) : B u v = u 0 * v 1 - v 0 * u 1 := rfl
    refine ⟨B, fun g h => ?_, fun u v => by rw [Bv, Bv]; ring, fun u v => by rw [Bv, det]⟩
    obtain ⟨a, b, c, rfl⟩ := exists_el g
    obtain ⟨a', b', c', rfl⟩ := exists_el h
    rw [el_comm, Bv, vv_el, vv_el]; rfl

section s14
variable {n : ℕ} {F : Type*} [Field F]

/-- `V^O`: the vectors fixed by every element of `O`. -/
def fixedSpace (O : Subgroup (GL (Fin n) F)) : Submodule F (Fin n → F) where
  carrier := {v | ∀ o ∈ O, o.val *ᵥ v = v}
  add_mem' h k o ho := by rw [mulVec_add, h o ho, k o ho]
  zero_mem' _ _ := mulVec_zero _
  smul_mem' c v h o ho := by rw [mulVec_smul, h o ho]

lemma fixed_ne_bot (p : ℕ) [Fact p.Prime] [CharP F p] (hn : 0 < n) (O : Subgroup (GL (Fin n) F))
    (k : ℕ) (hO : Nat.card O = p ^ k) : fixedSpace O ≠ ⊥ := by
  haveI : Finite O := Nat.finite_of_card_ne_zero (by
    rw [hO]; exact pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero)
  have u : (Pi.single ⟨0, hn⟩ 1 : Fin n → F) ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hn⟩
    simp at this
  obtain ⟨v, hv, fv⟩ := Fixed.fixed (p := p) (Fixed.action O) (IsPGroup.of_card hO) _ u
  intro h
  refine hv ((Submodule.eq_bot_iff _).1 h v (fun o ho => ?_))
  exact fv ⟨o, ho⟩

lemma stable (G O : Subgroup (GL (Fin n) F)) (le : O ≤ G) (no : (O.subgroupOf G).Normal)
    (g : GL (Fin n) F) (hg : g ∈ G) (v : Fin n → F) (hv : v ∈ fixedSpace O) :
    g.val *ᵥ v ∈ fixedSpace O := by
  intro o ho
  have m : g⁻¹ * o * g ∈ O := by
    have := no.conj_mem ⟨o, le ho⟩ (Subgroup.mem_subgroupOf.2 ho) ⟨g⁻¹, inv_mem hg⟩
    simpa [Subgroup.mem_subgroupOf] using this
  have e : o * g = g * (g⁻¹ * o * g) := by group
  rw [mulVec_mulVec, ← Units.val_mul, e, Units.val_mul, ← mulVec_mulVec, hv _ m]

end s14

/-- x.grp.linear.unitriangular-and-heisenberg.14.solution -/
theorem s14 (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Finite F] [CharP F p] (n : ℕ) :
    -- (a)
    (0 < n → ∀ G O : Subgroup (GL (Fin n) F), O ≤ G → (O.subgroupOf G).Normal →
      (∃ k, Nat.card O = p ^ k) →
      (∀ v, v ∈ fixedSpace O ↔ ∀ o ∈ O, o.val *ᵥ v = v) ∧ fixedSpace O ≠ ⊥ ∧
        ∀ g ∈ G, ∀ v ∈ fixedSpace O, g.val *ᵥ v ∈ fixedSpace O) ∧
    -- (b)
    (∀ G : Subgroup (GL (Fin n) F),
      (∀ W : Submodule F (Fin n → F), (∀ g ∈ G, ∀ v ∈ W, g.val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
      ∀ O : Subgroup (GL (Fin n) F), O ≤ G → (O.subgroupOf G).Normal →
        ∀ k, Nat.card O = p ^ k → O = ⊥ ∧ k = 0) ∧
    -- (c)
    (∀ hn : 0 < n,
      let B := Arche.Lessons.Astra.LinearGlAndSl1.Shared.B n F
      let Un := Arche.Lessons.Astra.LinearGlAndSl1.Shared.U n F
      Un ≤ B ∧ (Un.subgroupOf B).Normal ∧ (∃ k, Nat.card Un = p ^ k) ∧
      fixedSpace Un = Submodule.span F {Pi.single (⟨0, hn⟩ : Fin n) 1} ∧
      (2 ≤ n → ¬ ∀ W : Submodule F (Fin n → F),
        (∀ g ∈ B, ∀ v ∈ W, g.val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)) := by
  refine ⟨fun hn G O le no ⟨k, hk⟩ => ⟨fun _ => Iff.rfl, fixed_ne_bot p hn O k hk, stable G O le no⟩,
    fun G irr O le no k hk => ?_, fun hn => ?_⟩
  · have triv : O = ⊥ := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        rw [Subgroup.eq_bot_iff_forall]
        intro x _
        exact Units.ext (Subsingleton.elim _ _)
      · rcases irr _ (stable G O le no) with c | c
        · exact absurd c (fixed_ne_bot p h O k hk)
        · rw [Subgroup.eq_bot_iff_forall]
          intro x hx
          apply Units.ext
          apply Matrix.mulVec_injective
          funext v
          have : v ∈ fixedSpace O := by rw [c]; trivial
          rw [this x hx, Units.val_one, one_mulVec]
    refine ⟨triv, ?_⟩
    rw [triv, Subgroup.card_bot] at hk
    exact (Nat.pow_eq_one.1 hk.symm).resolve_left (Fact.out (p := p.Prime)).one_lt.ne'
  · intro B Un
    have le : Un ≤ B := fun g hg => hg.1
    have no : (Un.subgroupOf B).Normal := by
      have e : Un.subgroupOf B = (Solvable.diagMap F n).ker := by
        ext g
        rw [Subgroup.mem_subgroupOf]
        refine Iff.trans ?_ (Arche.Lessons.Astra.LinearGlAndSl1.Split.unitriangular B
          (fun _ => Iff.rfl) g).symm
        exact ⟨fun h => h.2, fun h => ⟨g.property, h⟩⟩
      rw [e]; infer_instance
    have pk : ∃ k, Nat.card Un = p ^ k := by
      have := Fintype.ofFinite F
      obtain ⟨m, _, hm⟩ := FiniteField.card F p
      have e : Un ≃ U F n :=
        { toFun := fun g => ⟨g.1, g.2⟩, invFun := fun g => ⟨g.1, g.2⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      refine ⟨(m : ℕ) * ((n - 1) * (n - 1 + 1) / 2), ?_⟩
      rw [Nat.card_congr e, card_U, Nat.card_eq_fintype_card (α := F), pow_mul]
      congr 1
    have fx : fixedSpace Un = Submodule.span F {Pi.single (⟨0, hn⟩ : Fin n) 1} := by
      apply le_antisymm
      · intro v hv
        have z : ∀ j : Fin n, j ≠ ⟨0, hn⟩ → v j = 0 := by
          intro j hj
          have j0 : j.val ≠ 0 := fun c => hj (Fin.ext c)
          let i : Fin n := ⟨j.val - 1, by omega⟩
          have ij : i < j := show j.val - 1 < j.val by omega
          have mem : (X ij (1 : F)).val ∈ Un :=
            ⟨(X ij (1 : F)).property.1, (X ij (1 : F)).property.2⟩
          have h := congrFun (hv _ mem) i
          rw [show (X ij (1 : F)).val.val = 1 + single i j 1 from rfl, add_mulVec, one_mulVec,
            Pi.add_apply] at h
          have s : (single i j (1 : F) *ᵥ v) i = v j := by
            rw [single_mulVec]; simp
          rw [s] at h
          exact left_eq_add.mp h.symm
        rw [Submodule.mem_span_singleton]
        refine ⟨v ⟨0, hn⟩, ?_⟩
        funext j
        by_cases h : j = ⟨0, hn⟩
        · subst h; simp
        · simp [h, z j h]
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        intro o ho
        funext i
        rw [mulVec_single_one]
        change o.val i ⟨0, hn⟩ = Pi.single (M := fun _ => F) ⟨0, hn⟩ 1 i
        by_cases h : i = ⟨0, hn⟩
        · subst h; rw [Pi.single_eq_same]; exact ho.2 _
        · rw [Pi.single_eq_of_ne h]
          have : i.val ≠ 0 := fun c => h (Fin.ext c)
          exact ho.1 i ⟨0, hn⟩ (show 0 < i.val by omega)
    refine ⟨le, no, pk, fx, fun h2 irr => ?_⟩
    have s := stable B Un le no
    rw [fx] at s
    have e1 : (Pi.single (⟨0, hn⟩ : Fin n) 1 : Fin n → F) ≠ 0 := by
      intro h
      have := congrFun h ⟨0, hn⟩
      simp at this
    rcases irr _ s with c | c
    · exact e1 (Submodule.span_singleton_eq_bot.1 c)
    · have m : (Pi.single (⟨1, h2⟩ : Fin n) 1 : Fin n → F) ∈
          Submodule.span F {Pi.single (⟨0, hn⟩ : Fin n) (1 : F)} := by rw [c]; trivial
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 m
      have := congrFun ha ⟨1, h2⟩
      rw [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by simp [Fin.ext_iff]), smul_zero] at this
      exact zero_ne_one this

open Arche.Lessons.CertFour.LinEuclidean.HeisenbergPowers in
/-- x.grp.linear.unitriangular-and-heisenberg.15.solution -/
theorem s15 :
    -- (a) true
    (∀ (p : ℕ) [Fact p.Prime], Odd p →
      let C := Multiplicative (ZMod p × ZMod p × ZMod p)
      Nat.card {g : U (ZMod p) 3 // orderOf g = p} = p ^ 3 - 1 ∧
      Nat.card {g : C // orderOf g = p} = p ^ 3 - 1 ∧
      (∀ d, Nat.card {g : U (ZMod p) 3 // orderOf g = d} = Nat.card {g : C // orderOf g = d}) ∧
      IsEmpty (U (ZMod p) 3 ≃* C)) ∧
    -- (b) true
    (∀ (p : ℕ) [Fact p.Prime] (S : Subgroup (heis (ZMod p))), Nat.card S = p ^ 2 →
      Subgroup.center (heis (ZMod p)) ≤ S ∧ S.Normal) ∧
    -- (c) false
    (¬ ∀ (p : ℕ) [Fact p.Prime], ∃ g : heis (ZMod p), orderOf g = p ^ 2) ∧
    (∀ g : heis (ZMod 3), g ≠ 1 → orderOf g = 3) ∧
    orderOf (el 1 1 0 : heis (ZMod 2)) = 4 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have three : ∀ g : heis (ZMod 3), g ≠ 1 → orderOf g = 3 := fun g h =>
    orderOf_eq_prime (pow_p 3 (by norm_num) g) h
  refine ⟨?_, ?_, ?_, three, (order_four 1 1 0).2 (by decide)⟩
  · intro p hp ho C
    have prime := hp.out
    haveI : NeZero p := ⟨prime.ne_zero⟩
    have p2 : p ≠ 2 := by rintro rfl; exact absurd ho (by decide)
    have key : ∀ (G : Type) [Group G] [Finite G], Nat.card G = p ^ 3 → (∀ g : G, g ^ p = 1) →
        ∀ d, Nat.card {g : G // orderOf g = d} =
          if d = 1 then 1 else if d = p then p ^ 3 - 1 else 0 := by
      intro G _ _ hc hx d
      have o (g : G) (h : g ≠ 1) : orderOf g = p := orderOf_eq_prime (hx g) h
      split_ifs with h1 h2
      · subst h1
        have : {g : G // orderOf g = 1} ≃ {g : G // g = 1} :=
          Equiv.subtypeEquivRight (fun g => orderOf_eq_one_iff)
        rw [Nat.card_congr this, Nat.card_unique]
      · subst h2
        have c := card_pow_one (p := d) (G := G)
        rw [Nat.card_congr (Equiv.subtypeUnivEquiv hx), hc] at c
        omega
      · have : IsEmpty {g : G // orderOf g = d} := by
          constructor
          rintro ⟨g, hg⟩
          by_cases e : g = 1
          · rw [e, orderOf_one] at hg; exact h1 hg.symm
          · rw [o g e] at hg; exact h2 hg.symm
        exact Nat.card_of_isEmpty
    have hU : ∀ g : U (ZMod p) 3, g ^ p = 1 := by
      intro g
      let e := MulEquiv.subgroupCongr (heis_eq_U (ZMod p))
      have := congrArg e (pow_p p p2 (e.symm g))
      rwa [map_pow, map_one, MulEquiv.apply_symm_apply] at this
    have cU : Nat.card (U (ZMod p) 3) = p ^ 3 := by rw [card_U, Nat.card_zmod]
    have hC : ∀ g : C, g ^ p = 1 := by
      intro g
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    have cC : Nat.card C = p ^ 3 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, Nat.card_zmod]; ring
    haveI : Finite (U (ZMod p) 3) := Nat.finite_of_card_ne_zero (by
      rw [cU]; exact pow_ne_zero _ prime.ne_zero)
    haveI : Finite C := Nat.finite_of_card_ne_zero (by rw [cC]; exact pow_ne_zero _ prime.ne_zero)
    have a := key _ cU hU
    have b := key _ cC hC
    have p1 : p ≠ 1 := prime.ne_one
    refine ⟨by rw [a, if_neg p1, if_pos rfl], by rw [b, if_neg p1, if_pos rfl],
      fun d => by rw [a, b], ⟨fun e => ?_⟩⟩
    refine not_comm (R := ZMod p) (fun g h => ?_)
    let f := (MulEquiv.subgroupCongr (heis_eq_U (ZMod p))).trans e
    apply f.injective
    rw [map_mul, map_mul, mul_comm]
  · intro p hp S hS
    have prime := hp.out
    have hc : Nat.card (heis (ZMod p)) = p ^ 3 := card p
    haveI : Finite (heis (ZMod p)) := Nat.finite_of_card_ne_zero (by
      rw [hc]; exact pow_ne_zero _ prime.ne_zero)
    have idx : S.index = p := by
      have := S.card_mul_index
      rw [hS, hc, pow_succ p 2] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos prime.pos 2) this
    have no : S.Normal := by
      apply Subgroup.normal_of_index_eq_minFac_card
      rw [idx, hc, prime.pow_minFac (by norm_num)]
    refine ⟨?_, no⟩
    haveI : IsCyclic (heis (ZMod p) ⧸ S) := isCyclic_of_prime_card (p := p) idx
    letI : CommGroup (heis (ZMod p) ⧸ S) := IsCyclic.commGroup
    have h := Group.Abelianization.commutator_le_ker (QuotientGroup.mk' S)
    rw [QuotientGroup.ker_mk', commutator_eq] at h
    rwa [center_eq]
  · intro h
    obtain ⟨g, hg⟩ := h 3
    by_cases e : g = 1
    · rw [e, orderOf_one] at hg; norm_num at hg
    · rw [three g e] at hg; norm_num at hg

/-- x.grp.linear.unitriangular-and-heisenberg.16.solution -/
theorem s16 :
    -- (a) `J_n` is `1` plus ones just above the diagonal
    (∀ (p n : ℕ) [Fact p.Prime], ∀ i j : Fin n,
      V (Orders.jordan n (ZMod p)) i j = if i = j then 1 else if i.val + 1 = j.val then 1 else 0) ∧
    orderOf (Orders.jordan 4 (ZMod 2)) = 4 ∧ orderOf (Orders.jordan 5 (ZMod 2)) = 8 ∧
    orderOf (Orders.jordan 9 (ZMod 2)) = 16 ∧
    (∀ [Fact (Nat.Prime 3)], orderOf (Orders.jordan 4 (ZMod 3)) = 9 ∧
      orderOf (Orders.jordan 10 (ZMod 3)) = 27) ∧
    -- (b)
    (∀ (p : ℕ) [Fact p.Prime],
      IsLeast {n : ℕ | Monoid.exponent (U (ZMod p) n) = p ^ 2} (p + 1) ∧
      IsLeast {n : ℕ | Monoid.exponent (U (ZMod p) n) = p ^ 3} (p ^ 2 + 1) ∧
      ∀ n : ℕ, (∃ e, Monoid.exponent (U (ZMod p) n) = p ^ e ∧ IsLeast {j : ℕ | n ≤ p ^ j} e) ∧
        (Monoid.exponent (U (ZMod p) n) = p ^ 2 ↔ p < n ∧ n ≤ p ^ 2) ∧
        (Monoid.exponent (U (ZMod p) n) = p ^ 3 ↔ p ^ 2 < n ∧ n ≤ p ^ 3)) := by
  have cl : ∀ b n k : ℕ, 1 < b → b ^ k < n → n ≤ b ^ (k + 1) → Nat.clog b n = k + 1 := by
    intro b n k hb h1 h2
    have u := (Nat.clog_le_iff_le_pow hb).2 h2
    have l : ¬ Nat.clog b n ≤ k := fun c => absurd ((Nat.clog_le_iff_le_pow hb).1 c) (by omega)
    omega
  have oj : ∀ (p n k : ℕ) [Fact p.Prime], p ^ k < n → n ≤ p ^ (k + 1) →
      orderOf (Orders.jordan n (ZMod p)) = p ^ (k + 1) := by
    intro p n k hp h1 h2
    rw [Orders.order_jordan p, cl p n k hp.out.one_lt h1 h2]
  refine ⟨?_, oj 2 4 1 (by norm_num) (by norm_num), oj 2 5 2 (by norm_num) (by norm_num),
    oj 2 9 3 (by norm_num) (by norm_num),
    ⟨oj 3 4 1 (by norm_num) (by norm_num), oj 3 10 2 (by norm_num) (by norm_num)⟩, ?_⟩
  · intro p n _ i j
    change (1 + Orders.shift n (ZMod p)) i j = _
    rw [Matrix.add_apply, Matrix.one_apply]
    simp only [Orders.shift, of_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  · intro p hp
    have one := hp.out.one_lt
    have ex : ∀ n, Monoid.exponent (U (ZMod p) n) = p ^ Nat.clog p n := fun n =>
      Orders.exponent p (n := n) (F := ZMod p)
    have key : ∀ k : ℕ, IsLeast {n : ℕ | Monoid.exponent (U (ZMod p) n) = p ^ (k + 1)} (p ^ k + 1) := by
      intro k
      refine ⟨?_, fun n hn => ?_⟩
      · change Monoid.exponent _ = _
        rw [ex, cl p _ k one (Nat.lt_succ_self _)
          (Nat.pow_lt_pow_succ one)]
      · have e : Nat.clog p n = k + 1 :=
          Nat.pow_right_injective hp.out.two_le ((ex n).symm.trans hn)
        by_contra! c
        have := (Nat.clog_le_iff_le_pow one (x := n) (y := k)).2 (by omega)
        omega
    have iff : ∀ n k, Monoid.exponent (U (ZMod p) n) = p ^ (k + 1) ↔ p ^ k < n ∧ n ≤ p ^ (k + 1) := by
      intro n k
      rw [ex]
      constructor
      · intro h
        have e : Nat.clog p n = k + 1 := Nat.pow_right_injective hp.out.two_le h
        refine ⟨?_, (Nat.clog_le_iff_le_pow one).1 e.le⟩
        by_contra! c
        have := (Nat.clog_le_iff_le_pow one (x := n) (y := k)).2 c
        omega
      · intro h
        rw [cl p n k one h.1 h.2]
    refine ⟨?_, key 2, fun n => ⟨⟨_, ex n, ?_⟩, ?_, iff n 2⟩⟩
    · have := key 1
      rwa [pow_one] at this
    · exact ⟨(Nat.clog_le_iff_le_pow one).1 le_rfl, fun j hj => (Nat.clog_le_iff_le_pow one).2 hj⟩
    · have := iff n 1
      rwa [pow_one] at this

end Arche.Lessons.Sol.L4.B40
