import Arche.Lessons.GeoCoordinates.Finite
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.NinePlayers

/-!
Certificates for the drills of
`library/drills/dev.geo.affine.coordinates.nine-players.yaml`.

An affine plane is `AffinePlane P` of `Arche.Lessons.GeoCoordinates.Plane`: its lines are sets of
points, and the three rules of the drills hold. `Par l m` says that `l` and `m` are equal or have no
common point. `coord K` is the plane of the pairs over the division ring `K`, with the lines `p + Kv`.
-/

open Arche.Lessons.GeoCoordinates.Plane
open Arche.Lessons.GeoCoordinates.Plane.AffinePlane hiding F G T K V IsTrans

/-! ### Is it a plane? -/

/-- A timetable: `E` is the set of the evenings, `P` the set of the people, `T` the set of the four
tables. `seat e p` is the table of `p` on the evening `e`. Every table has four people on every
evening, and any two people sit at one table exactly once. -/
structure Timetable (E P T : Type*) where
  seat : E → P → T
  four : ∀ e t, Nat.card {p // seat e p = t} = 4
  once : ∀ p q, p ≠ q → ∃! e, seat e p = seat e q

/-- The people at the table `t` on the evening `e`. -/
def Timetable.table {E P T : Type*} (s : Timetable E P T) (x : E × T) : Set P :=
  {p | s.seat x.1 p = x.2}

/-- Multiplication in the field with the four elements `0`, `1`, `w = 2`, `w + 1 = 3`. -/
def mul4 : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 0, 0, 0], ![0, 1, 2, 3], ![0, 2, 3, 1], ![0, 3, 1, 2]]

/-- Addition in this field. -/
def add4 : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

/-- A timetable for sixteen people: on the evening `m < 4` the tables are `y = mx + b`, and on the
last evening they are `x = c`, all in the field with four elements. -/
def sixteen : Timetable (Fin 5) (Fin 4 × Fin 4) (Fin 4) where
  seat e p := if h : e.1 < 4 then add4 p.2 (mul4 ⟨e.1, h⟩ p.1) else p.1
  four := by simp only [Nat.card_eq_fintype_card]; decide +kernel
  once := by unfold ExistsUnique; decide +kernel

/-- Drill `dev.geo.affine.coordinates.nine-players/sixteen-players`. In every timetable for sixteen
people and four tables for four there are `5` evenings and `20` tables over all evenings. These are
also `20` different sets of four people. One player meets `15` others, and `3` on each evening. There
are `120` pairs, each table has `6`, and `20 · 6 = 120`. Such a timetable exists. -/
theorem sixteen_players :
    (∀ (E P T : Type*) (s : Timetable E P T), Nat.card P = 16 → Nat.card T = 4 →
      Nat.card E = 5 ∧ Nat.card (E × T) = 20 ∧ (Set.range s.table).ncard = 20 ∧
      ∀ p : P, Nat.card {q // q ≠ p} = 15 ∧
        ∀ e, Nat.card {q // q ≠ p ∧ s.seat e q = s.seat e p} = 3) ∧
    (15 / 3 = 5 ∧ 5 * 4 = 20 ∧ 16 * 15 / 2 = 120 ∧ Nat.choose 16 2 = 120 ∧ Nat.choose 4 2 = 6 ∧
      20 * 6 = 120) ∧
    Nonempty (Timetable (Fin 5) (Fin 4 × Fin 4) (Fin 4)) := by
  classical
  refine ⟨fun E P T s hP hT => ?_, by decide, ⟨sixteen⟩⟩
  have : Finite P := Nat.finite_of_card_ne_zero (by omega)
  have : Finite T := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype P := Fintype.ofFinite P
  have others : ∀ p : P, Nat.card {q // q ≠ p} = 15 := fun p => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, hP]
  have three' : ∀ e p, ((Finset.univ.filter fun q => s.seat e q = s.seat e p).erase p).card = 3 :=
    fun e p => by
      have := s.four e (s.seat e p)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
      rw [Finset.card_erase_of_mem (by simp), this]
  have three : ∀ p e, Nat.card {q // q ≠ p ∧ s.seat e q = s.seat e p} = 3 := fun p e => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← three' e p]
    congr 1; ext q; simp
  have mate : ∀ e p, ∃ q, q ≠ p ∧ s.seat e q = s.seat e p := fun e p => by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by rw [three' e p]; norm_num :
      0 < ((Finset.univ.filter fun q => s.seat e q = s.seat e p).erase p).card)
    exact ⟨q, by simpa using hq⟩
  obtain ⟨p⟩ : Nonempty P := (Nat.card_pos_iff.mp (by omega)).1
  have : Nonempty E := by
    obtain ⟨q, n⟩ := (Nat.card_pos_iff.mp (by rw [others p]; norm_num : 0 < Nat.card {q // q ≠ p})).1
    exact ⟨(s.once q p n).choose⟩
  choose! f hf uf using fun q (h : q ≠ p) => s.once q p h
  have sur : Function.Surjective f := fun e => by
    obtain ⟨q, n, h⟩ := mate e p
    exact ⟨q, (uf q n e h).symm⟩
  have : Finite E := Finite.of_surjective f sur
  let _ : Fintype E := Fintype.ofFinite E
  have count : 15 = Fintype.card E * 3 := by
    have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ.erase p)
      (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, hP] at h
    rw [show 15 = 16 - 1 from rfl, h, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← three' e p]
    congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact and_congr_right fun n => ⟨fun h => h ▸ hf q n, fun h => (uf q n e h).symm⟩
  have cE : Nat.card E = 5 := by rw [Nat.card_eq_fintype_card]; omega
  have cET : Nat.card (E × T) = 20 := by rw [Nat.card_prod, cE, hT]
  refine ⟨cE, cET, ?_, fun p => ⟨others p, three p⟩⟩
  rw [← cET, ← Nat.card_coe_set_eq]
  refine Nat.card_range_of_injective ?_
  rintro ⟨e, t⟩ ⟨e', t'⟩ h
  obtain ⟨⟨a, ha⟩⟩ : Nonempty {p // s.seat e p = t} :=
    (Nat.card_pos_iff.mp (by rw [s.four]; norm_num)).1
  obtain ⟨b, n, hb⟩ := mate e a
  have a' : s.seat e' a = t' := (Set.ext_iff.mp h a).mp ha
  have b' : s.seat e' b = t' := (Set.ext_iff.mp h b).mp (hb.trans ha)
  obtain rfl := (s.once b a n).unique hb (b'.trans a'.symm)
  exact Prod.ext rfl (ha.symm.trans a')

/-- The sets in `L`, as lines, make the set `P` of points an affine plane. -/
def IsPlane {P : Type*} (L : Set (Set P)) : Prop := ∃ A : AffinePlane P, A.lines = L

/-- The lines `ax + by = c` with `a, b` not both `0`. -/
def eqLines (F : Type*) [Field F] : Set (Set (F × F)) :=
  {l | ∃ a b c : F, (a ≠ 0 ∨ b ≠ 0) ∧ l = {x | a * x.1 + b * x.2 = c}}

/-- The solution sets of the equations are the lines `p + Kv`. -/
theorem eqLines_eq (F : Type*) [Field F] : (coord F).lines = eqLines F := by
  have key : ∀ (p v : F × F), v ≠ 0 →
      L p v = {x | v.2 * x.1 + -v.1 * x.2 = v.2 * p.1 + -v.1 * p.2} := by
    intro p v hv
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    · intro h
      simp only [Set.mem_ofPred_eq] at h
      by_cases h1 : v.1 = 0
      · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
        refine ⟨(x.2 - p.2) / v.2, Prod.ext ?_ ?_⟩
        · simp only [h1, neg_zero, zero_mul, add_zero] at h
          simp [h1, mul_left_cancel₀ h2 h]
        · simp [h2]
      · refine ⟨(x.1 - p.1) / v.1, Prod.ext ?_ ?_⟩
        · simp [h1]
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          field_simp
          linear_combination -h
  ext l
  constructor
  · rintro ⟨p, v, hv, rfl⟩
    refine ⟨v.2, -v.1, v.2 * p.1 + -v.1 * p.2, ?_, key p v hv⟩
    by_contra k
    push Not at k
    exact hv (Prod.ext (neg_eq_zero.mp k.2) k.1)
  · rintro ⟨a, b, c, h, rfl⟩
    have hv : ((-b, a) : F × F) ≠ 0 := fun e => by
      simp only [Prod.mk_eq_zero, neg_eq_zero] at e
      exact h.elim (fun k => k e.2) fun k => k e.1
    obtain ⟨p, hp⟩ : ∃ p : F × F, a * p.1 + b * p.2 = c := by
      rcases h with h | h
      · exact ⟨(c / a, 0), by simp [mul_div_cancel₀ c h]⟩
      · exact ⟨(0, c / b), by simp [mul_div_cancel₀ c h]⟩
    refine ⟨p, _, hv, ?_⟩
    rw [key p _ hv]
    simp [hp]

/-- The pairs over a field with the lines `ax + by = c` are an affine plane. -/
theorem field_plane (F : Type*) [Field F] : IsPlane (eqLines F) := ⟨coord F, eqLines_eq F⟩

/-- With four points and all sets of two points as lines, the parallel to a line through a point
outside it is the pair of the two other points. -/
theorem four_parallel {P : Type*} (hP : Nat.card P = 4) (l : Set P) (hl : l.ncard = 2) (p : P)
    (hp : p ∉ l) (m : Set P) : (m.ncard = 2 ∧ p ∈ m ∧ ∀ x ∈ m, x ∉ l) ↔ m = lᶜ := by
  have : Finite P := Nat.finite_of_card_ne_zero (by omega)
  have hc : lᶜ.ncard = 2 := by rw [Set.ncard_compl, hP, hl]
  constructor
  · rintro ⟨a, -, b⟩
    exact Set.eq_of_subset_of_ncard_le b (by omega)
  · rintro rfl
    exact ⟨hc, hp, fun _ h => h⟩

/-- Two different points lie on exactly one set of two points. -/
theorem pair_join {P : Type*} (p q : P) (h : p ≠ q) :
    ∃! l : Set P, l ∈ {l : Set P | l.ncard = 2} ∧ p ∈ l ∧ q ∈ l := by
  refine ⟨{p, q}, ⟨Set.ncard_pair h, by simp, by simp⟩, ?_⟩
  rintro m ⟨hm, a, b⟩
  have hm : m.ncard = 2 := hm
  refine (Set.eq_of_subset_of_ncard_le (Set.insert_subset a (by simpa using b)) ?_
    (Set.finite_of_ncard_ne_zero (by omega))).symm
  rw [hm, Set.ncard_pair h]

/-- Four points with all pairs as lines are an affine plane. -/
theorem four_plane {P : Type*} (hP : Nat.card P = 4) : IsPlane {l : Set P | l.ncard = 2} := by
  have : Finite P := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨⟨_, pair_join, fun l hl p hp => ⟨lᶜ, (four_parallel hP l hl p hp _).mpr rfl,
    fun m hm => (four_parallel hP l hl p hp m).mp hm⟩, ?_⟩, rfl⟩
  have h : 2 < (Set.univ : Set P).ncard := by rw [Set.ncard_univ, hP]; norm_num
  obtain ⟨a, b, c, -, -, -, ab, ac, bc⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).mp h
  refine ⟨a, b, c, ab, ac, bc, fun l hl k => ?_⟩
  have : ({a, b, c} : Set P).ncard ≤ l.ncard := Set.ncard_le_ncard (by
    rintro x (rfl | rfl | rfl)
    exacts [k.1, k.2.1, k.2.2])
  rw [Set.ncard_eq_three.mpr ⟨a, b, c, ab, ac, bc, rfl⟩] at this
  have hl : l.ncard = 2 := hl
  omega

/-- With five points there are two pairs through `C` that miss `{A, B}`. -/
theorem five_parallels {P : Type*} (hP : Nat.card P = 5) (A B C : P) (hAB : A ≠ B)
    (hC : C ∉ ({A, B} : Set P)) :
    {m : Set P | m.ncard = 2 ∧ C ∈ m ∧ ∀ x ∈ m, x ∉ ({A, B} : Set P)}.ncard = 2 := by
  have : Finite P := Nat.finite_of_card_ne_zero (by omega)
  have e : {m : Set P | m.ncard = 2 ∧ C ∈ m ∧ ∀ x ∈ m, x ∉ ({A, B} : Set P)} =
      (fun x => ({C, x} : Set P)) '' (insert C {A, B})ᶜ := by
    ext m
    constructor
    · rintro ⟨h, c, d⟩
      obtain ⟨x, y, xy, rfl⟩ := Set.ncard_eq_two.mp h
      rcases c with rfl | c
      · refine ⟨y, ?_, rfl⟩
        rintro (k | k)
        exacts [xy k.symm, d y (by simp) k]
      · obtain rfl : C = y := c
        refine ⟨x, ?_, Set.pair_comm _ _⟩
        rintro (k | k)
        exacts [xy k, d x (by simp) k]
    · rintro ⟨x, hx, rfl⟩
      rw [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hx
      refine ⟨Set.ncard_pair (Ne.symm hx.1), by simp, ?_⟩
      rintro y (rfl | rfl)
      exacts [hC, hx.2]
  rw [e, Set.InjOn.ncard_image, Set.ncard_compl, hP, Set.ncard_insert_of_notMem hC,
    Set.ncard_pair hAB]
  intro x hx y _ h
  rw [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hx
  have h : ({C, x} : Set P) = {C, y} := h
  have : x ∈ ({C, y} : Set P) := h ▸ (by simp : x ∈ ({C, x} : Set P))
  exact this.resolve_left hx.1

/-- Drill `dev.geo.affine.coordinates.nine-players/is-it-a-plane`.
Option 0: any four points with all pairs as lines are an affine plane.
Option 1: any five points with all pairs as lines are not.
Option 2: seven points with seven lines of three points, any two of which have exactly one common
point, are never an affine plane. Such lines exist: the sets `{i, i + 1, i + 3}` modulo `7`.
Option 3: the pairs over any field with the lines `ax + by = c` are an affine plane, in particular
modulo `5`.
The last four parts are the reasons: the parallel is the other pair; two pairs through `C` miss
`{A, B}`; and of the seven lines no two different ones are parallel, so that no line through a point
outside a line misses it. -/
theorem is_it_a_plane :
    ((∀ P : Type*, Nat.card P = 4 → IsPlane {l : Set P | l.ncard = 2}) ∧
      (∀ P : Type*, Nat.card P = 5 → ¬ IsPlane {l : Set P | l.ncard = 2}) ∧
      (∀ (P : Type*) (L : Set (Set P)), Nat.card P = 7 → L.ncard = 7 → (∀ l ∈ L, l.ncard = 3) →
        (∀ l ∈ L, ∀ m ∈ L, l ≠ m → ∃! x, x ∈ l ∧ x ∈ m) → ¬ IsPlane L) ∧
      (∀ (F : Type*) [Field F], IsPlane (eqLines F)) ∧
      IsPlane (@eqLines (ZMod 5) (@ZMod.instField 5 ⟨by norm_num⟩))) ∧
    (∀ P : Type*, Nat.card P = 4 → ∀ l : Set P, l.ncard = 2 → ∀ p ∉ l, ∀ m : Set P,
      (m.ncard = 2 ∧ p ∈ m ∧ ∀ x ∈ m, x ∉ l) ↔ m = lᶜ) ∧
    (∀ P : Type*, Nat.card P = 5 → ∀ A B C : P, A ≠ B → C ∉ ({A, B} : Set P) →
      {m : Set P | m.ncard = 2 ∧ C ∈ m ∧ ∀ x ∈ m, x ∉ ({A, B} : Set P)}.ncard = 2) ∧
    (∀ (P : Type*) (L : Set (Set P)), (∀ l ∈ L, ∀ m ∈ L, l ≠ m → ∃! x, x ∈ l ∧ x ∈ m) →
      ∀ l ∈ L, ∀ m ∈ L, l ≠ m → ¬ Par l m) ∧
    (∃ L : Fin 7 → Finset (ZMod 7), Function.Injective L ∧ (∀ i, (L i).card = 3) ∧
      (∀ i j, i ≠ j → ∃! x, x ∈ L i ∧ x ∈ L j) ∧ ∀ x y, x ≠ y → ∃! i, x ∈ L i ∧ y ∈ L i) := by
  refine ⟨⟨fun P h => four_plane h, fun P h => ?_, fun P L hP _ h3 h1 => ?_, fun F _ => field_plane F,
    @field_plane (ZMod 5) (@ZMod.instField 5 ⟨by norm_num⟩)⟩, fun P h => four_parallel h,
    fun P h => five_parallels h, fun P L h l hl m hm n p => ?_,
    fun i => {(i.1 : ZMod 7), (i.1 : ZMod 7) + 1, (i.1 : ZMod 7) + 3}, ?_⟩
  · rintro ⟨A, hA⟩
    obtain ⟨a, b, c, ab, ac, bc, -⟩ := A.triangle
    have hc : c ∉ ({a, b} : Set P) := by
      rintro (k | k)
      exacts [ac k.symm, bc k.symm]
    obtain ⟨m, hm, u⟩ := A.playfair {a, b} (by rw [hA]; exact Set.ncard_pair ab) c hc
    have two := five_parallels h a b c ab hc
    have : {m : Set P | m.ncard = 2 ∧ c ∈ m ∧ ∀ x ∈ m, x ∉ ({a, b} : Set P)} ⊆ {m} :=
      fun k hk => u k ⟨by rw [hA]; exact hk.1, hk.2⟩
    have := Set.ncard_le_ncard this
    rw [two, Set.ncard_singleton] at this
    omega
  · rintro ⟨A, rfl⟩
    obtain ⟨a, b, -, ab, -⟩ := A.triangle
    obtain ⟨p, hp⟩ := off (A := A) (ln_line ab)
    obtain ⟨m, ⟨hm, pm, d⟩, -⟩ := A.playfair _ (ln_line ab) p hp
    obtain ⟨x, ⟨x1, x2⟩, -⟩ := h1 m hm _ (ln_line ab) fun e => hp (e ▸ pm)
    exact d x x1 x2
  · obtain ⟨x, ⟨a, b⟩, -⟩ := h l hl m hm n
    exact n (p.eq a b)
  · unfold ExistsUnique Function.Injective
    decide +kernel

/-! ### Shifts -/

/-- The words of the drills: a dilatation is a bijection of the points that sends every line to a
parallel line. -/
def Dilatation {P : Type*} (A : AffinePlane P) (σ : Equiv.Perm P) : Prop :=
  ∀ l ∈ A.lines, σ '' l ∈ A.lines ∧ Par (σ '' l) l

/-- A shift is a dilatation without a fixed point, or the identity. -/
def Shift {P : Type*} (A : AffinePlane P) (σ : Equiv.Perm P) : Prop :=
  Dilatation A σ ∧ ((∀ p, σ p ≠ p) ∨ σ = 1)

/-- The same dilatations as in the lesson on affine planes. -/
theorem dilatation_iff {P : Type*} {A : AffinePlane P} {σ : Equiv.Perm P} :
    Dilatation A σ ↔ A.IsDil σ := by
  refine ⟨fun h p q pq => ?_, fun h l hl => dil_image h hl⟩
  have := h _ (ln_line pq)
  rw [ln_eq this.1 (σ.injective.ne pq) ⟨p, ln_left pq, rfl⟩ ⟨q, ln_right pq, rfl⟩]
  exact this.2

/-- The same shifts as the translations of that lesson. -/
theorem shift_iff {P : Type*} {A : AffinePlane P} {σ : Equiv.Perm P} :
    Shift A σ ↔ A.IsTrans σ := by
  unfold Shift AffinePlane.IsTrans; rw [dilatation_iff, or_comm]

/-- The nine players. -/
inductive Player | A | B | C | D | E | F | G | H | I
  deriving DecidableEq, Fintype

open Player in
/-- The tables of the four evenings. -/
def evening : Fin 4 → Finset (Finset Player) :=
  ![{{A, B, C}, {D, E, F}, {G, H, I}}, {{A, D, G}, {B, E, H}, {C, F, I}},
    {{A, E, I}, {B, F, G}, {C, D, H}}, {{A, F, H}, {B, D, I}, {C, E, G}}]

/-- The players `p` and `q` sit at one table on the evening `n`. -/
def Together (n : Fin 4) (p q : Player) : Prop := ∃ t ∈ evening n, p ∈ t ∧ q ∈ t

instance (n : Fin 4) (p q : Player) : Decidable (Together n p q) := by
  unfold Together; infer_instance

/-- Two different players sit at exactly one table. -/
theorem nine_join : ∀ p q : Player, p ≠ q → ∃ n, ∃ t ∈ evening n, (p ∈ t ∧ q ∈ t) ∧
    ∀ m, ∀ u ∈ evening m, p ∈ u → q ∈ u → u = t := by decide +kernel

/-- For a player outside a table there is exactly one table with this player and with nobody from
the first table. -/
theorem nine_playfair : ∀ n, ∀ t ∈ evening n, ∀ p ∉ t, ∃ m, ∃ u ∈ evening m,
    (p ∈ u ∧ ∀ x ∈ u, x ∉ t) ∧
      ∀ k, ∀ v ∈ evening k, p ∈ v → (∀ x ∈ v, x ∉ t) → v = u := by decide +kernel

/-- The timetable is an affine plane. -/
def nine : AffinePlane Player where
  lines := {l | ∃ n, ∃ t ∈ evening n, l = ↑t}
  join p q h := by
    obtain ⟨n, t, ht, a, u⟩ := nine_join p q h
    refine ⟨(t : Set Player), ⟨⟨n, t, ht, rfl⟩, a⟩, ?_⟩
    rintro _ ⟨⟨m, v, hv, rfl⟩, b, c⟩
    exact congrArg _ (u m v hv b c)
  playfair := by
    rintro _ ⟨n, t, ht, rfl⟩ p hp
    obtain ⟨m, u, hu, a, un⟩ := nine_playfair n t ht p hp
    refine ⟨(u : Set Player), ⟨⟨m, u, hu, rfl⟩, a⟩, ?_⟩
    rintro _ ⟨⟨k, v, hv, rfl⟩, b, c⟩
    exact congrArg _ (un k v hv b c)
  triangle := by
    refine ⟨.A, .B, .D, by decide, by decide, by decide, ?_⟩
    rintro _ ⟨n, t, ht, rfl⟩
    have key : ∀ n, ∀ t ∈ evening n, ¬ (Player.A ∈ t ∧ Player.B ∈ t ∧ Player.D ∈ t) := by
      decide +kernel
    exact key n t ht

/-- Two tables are parallel exactly if they belong to the same evening. -/
theorem nine_par (n m : Fin 4) (t u : Finset Player) (ht : t ∈ evening n) (hu : u ∈ evening m) :
    Par (t : Set Player) u ↔ n = m := by
  have key : ∀ n m, ∀ t ∈ evening n, ∀ u ∈ evening m, (t = u ∨ ∀ x ∈ t, x ∉ u) ↔ n = m := by
    decide +kernel
  rw [← key n m t ht u hu, Par, Finset.coe_inj]
  rfl

open Player in
/-- The shift that takes `A` to `E`: `A → E → I → A`, `B → F → G → B`, `C → D → H → C`. -/
def shiftAE : Equiv.Perm Player where
  toFun | A => E | E => I | I => A | B => F | F => G | G => B | C => D | D => H | H => C
  invFun | E => A | I => E | A => I | F => B | G => F | B => G | D => C | H => D | C => H
  left_inv := by decide
  right_inv := by decide

theorem shiftAE_shift : Shift nine shiftAE := by
  refine ⟨?_, Or.inl (by decide)⟩
  have key : ∀ n, ∀ t ∈ evening n, t.image shiftAE ∈ evening n := by decide +kernel
  rintro _ ⟨n, t, ht, rfl⟩
  rw [← Finset.coe_image]
  exact ⟨⟨n, _, key n t ht, rfl⟩, (nine_par n n _ _ (key n t ht) ht).mpr rfl⟩

open Player in
/-- Drill `dev.geo.affine.coordinates.nine-players/where-does-b-go`. The timetable is an affine plane
in which parallel means "on the same evening". There is a shift that takes `A` to `E`, and every such
shift takes `B` to `F`, so to none of the players `C`, `D`, `G`, `H`. If `A` and `B` meet on the
evening `n`, and `A` and `E` on the evening `m`, then `F` is the only player who meets `E` on the
evening `n` and `B` on the evening `m`. These are evening 1 with `DEF` and evening 3 with `BFG`
(counted from `0` here). On these evenings `E` meets neither `C` nor `G`, and `B` meets neither `D`
nor `H`. The last part says that `A`, `B`, `E` are corners of two more parallelograms: with `G`, where
`AG ∥ BE` and `BG ∥ AE`, and with `D`, where `AD ∥ BE` and `ED ∥ AB`. -/
theorem where_does_b_go :
    ((∃ σ, Shift nine σ ∧ σ A = E) ∧ ∀ σ, Shift nine σ → σ A = E → σ B = F) ∧
    (∀ n m, ∀ t ∈ evening n, ∀ u ∈ evening m, Par (t : Set Player) u ↔ n = m) ∧
    (∀ n m, Together n A B → Together m A E → (n = 0 ∧ m = 2) ∧
      (∀ X, Together n E X ∧ Together m B X ↔ X = F) ∧
      ¬ Together n E C ∧ ¬ Together m B D ∧ ¬ Together n E G ∧ ¬ Together m B H) ∧
    (({D, E, F} ∈ evening 0 ∧ {B, F, G} ∈ evening 2) ∧ ({D, E, F} ∩ {B, F, G} : Finset _) = {F}) ∧
    (∀ n m k, Together n A B → Together m A E → Together k B E →
      (∀ X, Together k A X ∧ Together m B X ↔ X = G) ∧
      ∀ X, Together k A X ∧ Together n E X ↔ X = D) := by
  refine ⟨⟨⟨shiftAE, shiftAE_shift, rfl⟩, fun σ h e => ?_⟩, fun n m t ht u hu => nine_par n m t u ht hu,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [trans_ext (p := A) (shift_iff.mp h) (shift_iff.mp shiftAE_shift) e]
  rfl

/-- The reflection `(x, y) ↦ (x, -y)` of the real plane. -/
def flip : Equiv.Perm (ℝ × ℝ) where
  toFun v := (v.1, -v.2)
  invFun v := (v.1, -v.2)
  left_inv v := by simp
  right_inv v := by simp

/-- Drill `dev.geo.affine.coordinates.nine-players/two-fixed-points`, for every affine plane and
every dilatation with two different fixed points.
Option 3: it is the identity.
Options 0 and 1: so in no plane does it move a point, on the line `PQ` or outside. There is always a
third fixed point, and one outside the line `PQ`.
Option 2: the second case never happens, for no such map fixes the points of the line `PQ` and no
others, as a reflection in this line would. The reflection of the real plane in the first axis fixes
exactly the points of a line, and it is not a dilatation.
The last part has the steps of the explanation: for `R` outside the line, the lines `PR` and `QR` go to
themselves, and `R` is their only common point. And a point of the line `PQ` other than `P` is outside
the line `PR`, so that the same argument applies with `P` and `R` in place of `P` and `Q`. -/
theorem two_fixed_points :
    (∀ {P : Type*} (A : AffinePlane P) (σ : Equiv.Perm P) (p q : P), Dilatation A σ → p ≠ q →
      σ p = p → σ q = q →
      σ = 1 ∧ (∃ r, r ≠ p ∧ r ≠ q ∧ σ r = r) ∧ (∃ r, r ∉ A.ln p q ∧ σ r = r) ∧
      ¬ (∀ x, σ x = x ↔ x ∈ A.ln p q)) ∧
    ((∀ v, flip v = v ↔ v ∈ L (0 : ℝ × ℝ) (1, 0)) ∧ L (0 : ℝ × ℝ) (1, 0) ∈ (coord ℝ).lines ∧
      ¬ Dilatation (coord ℝ) flip) ∧
    (∀ {P : Type*} (A : AffinePlane P) (σ : Equiv.Perm P) (p q r : P), Dilatation A σ → p ≠ q →
      σ p = p → σ q = q → r ∉ A.ln p q →
      σ '' A.ln p r = A.ln p r ∧ σ '' A.ln q r = A.ln q r ∧
      (∀ x, x ∈ A.ln p r ∧ x ∈ A.ln q r ↔ x = r) ∧
      ∀ x ∈ A.ln p q, x ≠ p → x ∉ A.ln p r) := by
  refine ⟨fun A σ p q h pq hp hq => ?_, ⟨fun v => ?_, L_line (by simp), fun h => ?_⟩,
    fun A σ p q r h pq hp hq hr => ?_⟩
  · obtain rfl : σ = 1 := dil_ext (dilatation_iff.mp h) dil_one pq hp hq
    obtain ⟨r, hr⟩ := off (A := A) (ln_line pq)
    refine ⟨rfl, ⟨r, ?_, ?_, rfl⟩, ⟨r, hr, rfl⟩, fun k => hr ((k r).mp rfl)⟩
    · rintro rfl; exact hr (ln_left pq)
    · rintro rfl; exact hr (ln_right pq)
  · constructor
    · intro h
      have h2 : -v.2 = v.2 := congrArg Prod.snd h
      exact ⟨v.1, Prod.ext (by simp) (by simp; linarith)⟩
    · rintro ⟨t, rfl⟩
      simp [flip]
  · have := dil_ext (dilatation_iff.mp h) dil_one (p := (0, 0)) (q := (1, 0)) (by simp)
      (by simp [flip]) (by simp [flip])
    have := congrArg Prod.snd (DFunLike.congr_fun this ((0, 1) : ℝ × ℝ))
    simp only [flip, Equiv.coe_fn_mk, Equiv.Perm.one_apply] at this
    norm_num at this
  · have pr : p ≠ r := by rintro rfl; exact hr (ln_left pq)
    have qr : q ≠ r := by rintro rfl; exact hr (ln_right pq)
    refine ⟨(h _ (ln_line pr)).2.eq ⟨p, ln_left pr, hp⟩ (ln_left pr),
      (h _ (ln_line qr)).2.eq ⟨q, ln_left qr, hq⟩ (ln_left qr), fun x => ⟨fun k => ?_, ?_⟩,
      fun x hx n k => hr ?_⟩
    · refine one (ln_line pr) (ln_line qr) (fun e => hr ?_) k.1 k.2 (ln_right pr) (ln_right qr)
      rw [ln_eq (ln_line pr) pq (ln_left pr) (e ▸ ln_left qr)]
      exact ln_right pr
    · rintro rfl
      exact ⟨ln_right pr, ln_right qr⟩
    · rw [← ln_eq (ln_line pq) n.symm (ln_left pq) hx, ln_eq (ln_line pr) n.symm (ln_left pr) k]
      exact ln_right pr

/-- The map `v ↦ av + b` with `a ≠ 0`. -/
def affineMap {K : Type*} [Field K] (a : Kˣ) (b : K × K) : Equiv.Perm (K × K) where
  toFun v := (a : K) • v + b
  invFun v := ((a⁻¹ : Kˣ) : K) • (v - b)
  left_inv v := by simp [smul_smul]
  right_inv v := by simp [smul_smul]

theorem affineMap_dil {K : Type*} [Field K] (a : Kˣ) (b : K × K) :
    (coord K).IsDil (affineMap a b) := fun p q pq => by
  refine (ln_par ((affineMap a b).injective.ne pq) pq).mpr ⟨((a⁻¹ : Kˣ) : K), a⁻¹.ne_zero, ?_⟩
  change ((a⁻¹ : Kˣ) : K) • ((a : K) • q + b - ((a : K) • p + b)) = q - p
  rw [add_sub_add_right_eq_sub, ← smul_sub, smul_smul, Units.inv_mul, one_smul]

/-- The dilatations of the plane over a field are the maps `v ↦ av + b` with `a ≠ 0`. -/
theorem dilatation_coord {K : Type*} [Field K] (σ : Equiv.Perm (K × K)) :
    Dilatation (coord K) σ ↔ ∃ a b, σ = affineMap a b := by
  rw [dilatation_iff]
  constructor
  · intro h
    have n : ((1, 0) : K × K) ≠ 0 := by simp
    obtain ⟨t, t0, ht⟩ := (ln_par n.symm (σ.injective.ne n.symm)).mp (h 0 (1, 0) n.symm).symm
    refine ⟨Units.mk0 t t0, σ 0, dil_ext h (affineMap_dil _ _) n.symm ?_ ?_⟩
    · simp [affineMap]
    · rw [sub_zero] at ht
      simp only [affineMap, Units.val_mk0, Equiv.coe_fn_mk, ht]
      abel
  · rintro ⟨a, b, rfl⟩
    exact affineMap_dil a b

/-- For `a ≠ 1` the only fixed point of `v ↦ av + b` is `b / (1 - a)`. -/
theorem affineMap_fixed {K : Type*} [Field K] (a : Kˣ) (b : K × K) (h : (a : K) ≠ 1)
    (v : K × K) : affineMap a b v = v ↔ v = (1 - (a : K))⁻¹ • b := by
  have h' : 1 - (a : K) ≠ 0 := sub_ne_zero.mpr h.symm
  rw [eq_inv_smul_iff₀ h', sub_smul, one_smul, sub_eq_iff_eq_add']
  exact eq_comm

/-- The shifts of the plane over a field are the maps `v ↦ v + b`. -/
theorem shift_coord {K : Type*} [Field K] (σ : Equiv.Perm (K × K)) :
    Shift (coord K) σ ↔ ∃ b, σ = affineMap 1 b := by
  constructor
  · rintro ⟨h, k⟩
    obtain ⟨a, b, rfl⟩ := (dilatation_coord σ).mp h
    by_cases a1 : (a : K) = 1
    · obtain rfl : a = 1 := Units.ext a1
      exact ⟨b, rfl⟩
    · refine ⟨0, ?_⟩
      rcases k with k | k
      · exact (k _ ((affineMap_fixed a b a1 _).mpr rfl)).elim
      · rw [k]; ext v <;> simp [affineMap]
  · rintro ⟨b, rfl⟩
    refine ⟨(dilatation_coord _).mpr ⟨1, b, rfl⟩, ?_⟩
    by_cases b0 : b = 0
    · right; subst b0; ext v <;> simp [affineMap]
    · left; intro v; simpa [affineMap] using b0

theorem affineMap_injective {K : Type*} [Field K] :
    Function.Injective fun x : Kˣ × (K × K) => affineMap x.1 x.2 := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h ((1, 0) : K × K)
  simp only [affineMap, Equiv.coe_fn_mk, smul_zero, zero_add] at h0 h1
  subst h0
  have := congrArg Prod.fst (add_right_cancel h1)
  exact Prod.ext (Units.ext (by simpa using this)) rfl

/-- The shift by `b`, done `n` times, is the shift by `nb`. -/
theorem shift_iterate {K : Type*} [Field K] (b : K × K) (n : ℕ) (v : K × K) :
    (affineMap 1 b)^[n] v = v + n • b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [affineMap, add_smul, add_assoc]

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Drill `dev.geo.affine.coordinates.nine-players/count-the-maps`. The plane of the pairs modulo `5`
has `25` points, `25` shifts and `100` dilatations. For every shift other than the identity, `5` is the
smallest positive number of times after which every point is back. The other parts hold over every
field: the dilatations are the maps `v ↦ av + b` with `a ≠ 0`; the shifts are those with `a = 1`, one for
each `b`; for `a ≠ 1` the point `b / (1 - a)` is the only fixed point; and a shift by `b`, done `n`
times, is the shift by `nb`. -/
theorem count_the_maps :
    (Nat.card (ZMod 5 × ZMod 5) = 25 ∧
      Nat.card {σ : Equiv.Perm (ZMod 5 × ZMod 5) // Shift (coord (ZMod 5)) σ} = 25 ∧
      Nat.card {σ : Equiv.Perm (ZMod 5 × ZMod 5) // Dilatation (coord (ZMod 5)) σ} = 100 ∧
      ∀ σ, Shift (coord (ZMod 5)) σ → σ ≠ 1 →
        IsLeast {n : ℕ | 0 < n ∧ ∀ v, σ^[n] v = v} 5) ∧
    (∀ (K : Type*) [Field K],
      (∀ σ, Dilatation (coord K) σ ↔ ∃ a : Kˣ, ∃ b, ∀ v, σ v = (a : K) • v + b) ∧
      (∀ σ, Shift (coord K) σ ↔ ∃! b, ∀ v, σ v = v + b) ∧
      (∀ (a : Kˣ) (b v : K × K), (a : K) ≠ 1 →
        ((a : K) • v + b = v ↔ v = (1 - (a : K))⁻¹ • b)) ∧
      ∀ (b v : K × K) (n : ℕ), (fun x => x + b)^[n] v = v + n • b) := by
  have c25 : Nat.card (ZMod 5 × ZMod 5) = 25 := by simp
  refine ⟨⟨c25, ?_, ?_, fun σ h n => ?_⟩, fun K _ => ⟨fun σ => ?_, fun σ => ?_,
    fun a b v h => affineMap_fixed a b h v, fun b v n => ?_⟩⟩
  · rw [← c25]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun b => ⟨affineMap 1 b, (shift_coord _).mpr ⟨b, rfl⟩⟩) ⟨fun b b' e => ?_, ?_⟩)).symm
    · exact congrArg Prod.snd (affineMap_injective (a₁ := (1, b)) (a₂ := (1, b'))
        (congrArg Subtype.val e))
    · rintro ⟨σ, h⟩
      obtain ⟨b, rfl⟩ := (shift_coord σ).mp h
      exact ⟨b, rfl⟩
  · have : Nat.card ((ZMod 5)ˣ × (ZMod 5 × ZMod 5)) = 100 := by
      rw [Nat.card_prod, c25, Nat.card_eq_fintype_card, ZMod.card_units]
    rw [← this]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun x => ⟨affineMap x.1 x.2, (dilatation_coord _).mpr ⟨x.1, x.2, rfl⟩⟩)
      ⟨fun x y e => affineMap_injective (congrArg Subtype.val e), ?_⟩)).symm
    rintro ⟨σ, h⟩
    obtain ⟨a, b, rfl⟩ := (dilatation_coord σ).mp h
    exact ⟨(a, b), rfl⟩
  · obtain ⟨b, rfl⟩ := (shift_coord σ).mp h
    have b0 : b ≠ 0 := by rintro rfl; exact n (by ext v <;> simp [affineMap])
    have key : ∀ b : ZMod 5 × ZMod 5, b ≠ 0 → 5 • b = 0 ∧ 1 • b ≠ 0 ∧ 2 • b ≠ 0 ∧ 3 • b ≠ 0 ∧
        4 • b ≠ 0 := by decide +kernel
    obtain ⟨k5, k1, k2, k3, k4⟩ := key b b0
    refine ⟨⟨by norm_num, fun v => by rw [shift_iterate, k5, add_zero]⟩, ?_⟩
    rintro n ⟨n0, hn⟩
    have := hn 0
    rw [shift_iterate, zero_add] at this
    by_contra lt
    push Not at lt
    interval_cases n <;> contradiction
  · rw [dilatation_coord]
    exact exists_congr fun a => exists_congr fun b =>
      ⟨fun h v => by rw [h]; rfl, fun h => Equiv.ext h⟩
  · rw [shift_coord]
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨b, fun v => by simp [affineMap], fun c hc => ?_⟩
      simpa [affineMap] using (hc 0).symm
    · rintro ⟨b, hb, -⟩
      exact ⟨b, Equiv.ext fun v => by rw [hb]; simp [affineMap]⟩
  · have : (fun x => x + b) = ⇑(affineMap (1 : Kˣ) b) := by funext x; simp [affineMap]
    rw [this, shift_iterate]

/-! ### Numbers that act -/

/-- The two tests: `f` respects sums, and it sends every shift to `(0, 0)` or to a shift `cv` with
`c > 0` (the same direction) or `c < 0` (the opposite direction). -/
def IsNumber (f : ℝ × ℝ → ℝ × ℝ) : Prop :=
  (∀ v w, f (v + w) = f v + f w) ∧ ∀ v, f v = 0 ∨ ∃ c : ℝ, (0 < c ∨ c < 0) ∧ v ≠ 0 ∧ f v = c • v

/-- Drill `dev.geo.affine.coordinates.nine-players/which-are-numbers`. Options 1 and 3 pass both tests,
and they multiply by `-3` and by `0`. The first map respects sums, but `(2, 1)` is no multiple of
`(1, 1)`. The third respects sums, is a quarter turn (the image is perpendicular and has the same
length), and sends no shift except `(0, 0)` to a multiple of itself. The last sends every shift other
than `(0, 0)` to a positive multiple, but the image of `(1, 0) + (1, 0)` is `(4, 0)` and not
`(2, 0)`. -/
theorem which_are_numbers :
    let f₀ : ℝ × ℝ → ℝ × ℝ := fun v => (2 * v.1, v.2)
    let f₁ : ℝ × ℝ → ℝ × ℝ := fun v => (-3 * v.1, -3 * v.2)
    let f₂ : ℝ × ℝ → ℝ × ℝ := fun v => (-v.2, v.1)
    let f₃ : ℝ × ℝ → ℝ × ℝ := fun _ => (0, 0)
    let f₄ : ℝ × ℝ → ℝ × ℝ := fun v => (v.1 * √(v.1 ^ 2 + v.2 ^ 2), v.2 * √(v.1 ^ 2 + v.2 ^ 2))
    (¬ IsNumber f₀ ∧ IsNumber f₁ ∧ ¬ IsNumber f₂ ∧ IsNumber f₃ ∧ ¬ IsNumber f₄) ∧
    ((∀ v w, f₀ (v + w) = f₀ v + f₀ w) ∧ f₀ (1, 1) = (2, 1) ∧
      ∀ c : ℝ, ((2, 1) : ℝ × ℝ) ≠ c • ((1, 1) : ℝ × ℝ)) ∧
    ((∀ v w, f₂ (v + w) = f₂ v + f₂ w) ∧ (∀ v, v.1 * (f₂ v).1 + v.2 * (f₂ v).2 = 0) ∧
      (∀ v, (f₂ v).1 ^ 2 + (f₂ v).2 ^ 2 = v.1 ^ 2 + v.2 ^ 2) ∧ f₂ (1, 0) = (0, 1) ∧
      ∀ v, v ≠ 0 → ∀ c : ℝ, f₂ v ≠ c • v) ∧
    ((∀ v, v ≠ 0 → ∃ c : ℝ, 0 < c ∧ f₄ v = c • v) ∧ f₄ (1, 0) = (1, 0) ∧ f₄ (2, 0) = (4, 0)) ∧
    (∀ v, f₁ v = (-3 : ℝ) • v) ∧ (∀ v, f₃ v = (0 : ℝ) • v) := by
  intro f₀ f₁ f₂ f₃ f₄
  have zero : ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 ≤ 0 → v = 0 := fun v h =>
    Prod.ext (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith [sq_nonneg v.2])
        (sq_nonneg v.1)))
      (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith [sq_nonneg v.1])
        (sq_nonneg v.2)))
  have s0 : ∀ v w, f₀ (v + w) = f₀ v + f₀ w := fun v w => by
    simp only [f₀, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; ring_nf
  have s2 : ∀ v w, f₂ (v + w) = f₂ v + f₂ w := fun v w => by
    simp only [f₂, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; ring_nf
  have n0 : ∀ c : ℝ, ((2, 1) : ℝ × ℝ) ≠ c • ((1, 1) : ℝ × ℝ) := fun c h => by
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at h
    linarith [h.1, h.2]
  have n2 : ∀ v, v ≠ 0 → ∀ c : ℝ, f₂ v ≠ c • v := fun v hv c h => by
    have h1 : -v.2 = c * v.1 := congrArg Prod.fst h
    have h2 : v.1 = c * v.2 := congrArg Prod.snd h
    have : v.1 ^ 2 + v.2 ^ 2 = 0 := by linear_combination v.1 * h2 - v.2 * h1
    exact hv (zero v (by linarith))
  have e10 : f₄ (1, 0) = (1, 0) := by simp [f₄]
  have e20 : f₄ (2, 0) = (4, 0) := by
    simp only [f₄]
    rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨⟨fun h => ?_, ⟨fun v w => ?_, fun v => ?_⟩, fun h => ?_, ⟨fun _ _ => by simp [f₃],
    fun _ => Or.inl rfl⟩, fun h => ?_⟩, ⟨s0, by norm_num [f₀], n0⟩,
    ⟨s2, fun v => by simp only [f₂]; ring, fun v => by simp only [f₂]; ring, by simp [f₂], n2⟩,
    ⟨fun v hv => ⟨√(v.1 ^ 2 + v.2 ^ 2), ?_, ?_⟩, e10, e20⟩, fun v => rfl,
    fun v => (zero_smul ℝ v).symm⟩
  · have e : f₀ (1, 1) = (2, 1) := by norm_num [f₀]
    rcases h.2 (1, 1) with k | ⟨c, -, -, k⟩
    · rw [e] at k; norm_num at k
    · exact n0 c (e.symm.trans k)
  · simp only [f₁, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; ring_nf
  · by_cases hv : v = 0
    · left; simp [f₁, hv]
    · exact Or.inr ⟨-3, Or.inr (by norm_num), hv, rfl⟩
  · rcases h.2 (1, 0) with k | ⟨c, -, n, k⟩
    · simp [f₂] at k
    · exact n2 _ n c k
  · have := h.1 (1, 0) (1, 0)
    rw [e10, show ((1, 0) : ℝ × ℝ) + (1, 0) = (2, 0) by norm_num, e20] at this
    norm_num at this
  · refine Real.sqrt_pos.mpr ?_
    by_contra k
    exact hv (zero v (by linarith))
  · simp only [f₄, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact ⟨mul_comm _ _, mul_comm _ _⟩

/-- Drill `dev.geo.affine.coordinates.nine-players/one-value`. For every map of the pairs modulo `5`
that respects sums, sends every pair to a multiple of itself, and sends `(1, 2)` to `(3, 1)`, the
numbers from `0` to `4` for the image of `(2, 1)` are `1` and `3` and no others. Such a map multiplies
every pair by `3`, and multiplication by `3` is such a map. -/
theorem one_value :
    (∀ α : ZMod 5 × ZMod 5 → ZMod 5 × ZMod 5, (∀ v w, α (v + w) = α v + α w) →
      (∀ v, ∃ c : ZMod 5, α v = c • v) → α (1, 2) = (3, 1) →
      (∀ m n : ℕ, m < 5 → n < 5 → (α (2, 1) = ((m : ZMod 5), (n : ZMod 5)) ↔ m = 1 ∧ n = 3)) ∧
      ∀ v, α v = (3 : ZMod 5) • v) ∧
    (∃ α : ZMod 5 × ZMod 5 → ZMod 5 × ZMod 5, (∀ v, α v = (3 : ZMod 5) • v) ∧
      (∀ v w, α (v + w) = α v + α w) ∧ (∀ v, ∃ c : ZMod 5, α v = c • v) ∧ α (1, 2) = (3, 1)) ∧
    (((3, 1) : ZMod 5 × ZMod 5) = (3 : ZMod 5) • (1, 2) ∧ (3 * 2 : ZMod 5) = 6 ∧
      (6 : ZMod 5) = 1 ∧ (3 : ZMod 5) • ((2, 1) : ZMod 5 × ZMod 5) = (6, 3) ∧
      ((6, 3) : ZMod 5 × ZMod 5) = (1, 3)) := by
  refine ⟨fun α add mul h => ?_, ⟨fun v => (3 : ZMod 5) • v, fun _ => rfl,
    fun v w => smul_add _ _ _, fun v => ⟨3, rfl⟩, by decide⟩,
    by decide⟩
  have all : ∀ v, α v = (3 : ZMod 5) • v := by
    obtain ⟨c, hc⟩ := is_mult (AddMonoidHom.mk' α add) fun v _ => mul v
    have hc : ∀ v, α v = c • v := hc
    have key : ∀ c : ZMod 5, c • ((1, 2) : ZMod 5 × ZMod 5) = (3, 1) → c = 3 := by decide
    rw [← key c ((hc _).symm.trans h)]
    exact hc
  refine ⟨fun m n hm hn => ?_, all⟩
  rw [all]
  interval_cases m <;> interval_cases n <;> decide

/-! ### Pictures and rules -/

open Quaternion in
/-- Drill `dev.geo.affine.coordinates.nine-players/what-follows`. In the first part `A` is any affine
plane with both figures of Desargues, and `K` is any division ring such that the points of `A` are the
pairs over `K` with the lines `p + Kv`; and there always is such a `K`.
Option 0: the figure of Pappus always closes exactly when `ab = ba` in `K`.
Option 2: if the plane has finitely many points, then `ab = ba` in `K`.
Options 1 and 3: the plane over the quaternions has both figures of Desargues and infinitely many
points, and `1 + 1 ≠ 0` in the quaternions, but `ij = -ji ≠ ji`, and its figure of Pappus does not
always close.
The last part is the theorem of Wedderburn: a finite division ring obeys `ab = ba`. -/
theorem what_follows :
    (∀ (P : Type*) (A : AffinePlane P) [D1 A] [D2 A],
      (∃ φ : P ≃ A.K × A.K, Coll A (coord A.K) φ) ∧
      ∀ (K : Type*) [DivisionRing K] (φ : P ≃ K × K), Coll A (coord K) φ →
        (Pappian A ↔ ∀ a b : K, a * b = b * a) ∧ (Finite P → ∀ a b : K, a * b = b * a)) ∧
    ((D1 (coord ℍ[ℝ]) ∧ D2 (coord ℍ[ℝ])) ∧ Infinite (ℍ[ℝ] × ℍ[ℝ]) ∧ (1 + 1 : ℍ[ℝ]) ≠ 0 ∧
      (let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
        let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
        i * j = -(j * i) ∧ i * j ≠ j * i) ∧
      ¬ (∀ a b : ℍ[ℝ], a * b = b * a) ∧ ¬ Pappian (coord ℍ[ℝ])) ∧
    (∀ (K : Type*) [DivisionRing K] [Finite K], ∀ a b : K, a * b = b * a) := by
  have ij : (⟨0, 1, 0, 0⟩ * ⟨0, 0, 1, 0⟩ : ℍ[ℝ]) = -(⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩) := by
    ext <;> simp
  have ne : (⟨0, 1, 0, 0⟩ * ⟨0, 0, 1, 0⟩ : ℍ[ℝ]) ≠ ⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩ := fun h => by
    have := congrArg QuaternionAlgebra.imK h
    simp at this
    norm_num at this
  have inf : Infinite ℍ[ℝ] :=
    Infinite.of_injective (fun x : ℝ => (x : ℍ[ℝ])) Quaternion.coe_injective
  refine ⟨fun P A _ _ => ⟨?_, fun K _ φ h => ⟨?_, fun fin => ?_⟩⟩,
    ⟨⟨inferInstance, inferInstance⟩, inferInstance, ?_, ⟨ij, ne⟩, fun h => ne (h _ _),
      fun h => ne (pappian_coord.mp h _ _)⟩,
    fun K _ _ => Arche.Lessons.NoncommutativeRings.WedderburnLittle.commutative K⟩
  · obtain ⟨o, e₁, e₂, n1, n2, -, h⟩ := A.triangle
    obtain ⟨φ, col, -⟩ := coordinates n1 n2 fun k =>
      h _ (ln_line n1) ⟨ln_left n1, ln_right n1, k⟩
    exact ⟨φ, col⟩
  · rw [← pappian_coord]
    exact ⟨Pappian.transfer h.symm, Pappian.transfer h⟩
  · have : Finite K := Finite.of_injective (fun k : K => φ.symm (k, k)) fun x y e =>
      congrArg Prod.fst (φ.symm.injective e)
    exact Arche.Lessons.NoncommutativeRings.WedderburnLittle.commutative K
  · intro h
    have := congrArg QuaternionAlgebra.re h
    simp at this

/-- The number `n` is the number of points of a finite affine plane in which both figures of
Desargues always close. -/
def IsNumberOfPoints (n : ℕ) : Prop :=
  ∃ (P : Type) (_ : Finite P) (A : AffinePlane P), D1 A ∧ D2 A ∧ Nat.card P = n

/-- Drill `dev.geo.affine.coordinates.nine-players/how-many-points`. Of the six numbers exactly `16`,
`49` and `81` occur. These are the numbers of pairs over a finite field, as in the question, and also
the numbers of points of the finite affine planes in which both figures of Desargues always close.
The reasons: every such plane has as many points as there are pairs over some
finite field; there is a field with `q` elements exactly when `q` is a power of a prime; so the numbers
are the `q²`; `36` and `100` are the squares of `6` and `10`, which are no powers of a prime; and `27` is
not a square. -/
theorem how_many_points.{u} :
    (IsNumberOfPoints 16 ∧ ¬ IsNumberOfPoints 36 ∧ IsNumberOfPoints 49 ∧ ¬ IsNumberOfPoints 100 ∧
      IsNumberOfPoints 81 ∧ ¬ IsNumberOfPoints 27) ∧
    (∀ n, (∃ (F : Type) (_ : Field F), Finite F ∧ Nat.card (F × F) = n) ↔ IsNumberOfPoints n) ∧
    (∀ (P : Type u) [Finite P] (A : AffinePlane P) [D1 A] [D2 A],
      ∃ (F : Type u) (_ : Field F), Finite F ∧ Nat.card P = Nat.card (F × F)) ∧
    (∀ q : ℕ, (∃ (F : Type) (_ : Field F), Finite F ∧ Nat.card F = q) ↔ IsPrimePow q) ∧
    (∀ n, IsNumberOfPoints n ↔ ∃ q, IsPrimePow q ∧ n = q ^ 2) ∧
    ((16 = 4 ^ 2 ∧ 49 = 7 ^ 2 ∧ 81 = 9 ^ 2 ∧ 36 = 6 ^ 2 ∧ 100 = 10 ^ 2) ∧
      (IsPrimePow 4 ∧ IsPrimePow 7 ∧ IsPrimePow 9 ∧ ¬ IsPrimePow 6 ∧ ¬ IsPrimePow 10) ∧
      ¬ IsSquare 27) := by
  have fields : ∀ q : ℕ, (∃ (F : Type) (_ : Field F), Finite F ∧ Nat.card F = q) ↔
      IsPrimePow q := fun q => by
    constructor
    · rintro ⟨F, _, _, rfl⟩
      let _ : Fintype F := Fintype.ofFinite F
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card F
    · intro h
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp h
      have : Fact p.Prime := ⟨hp⟩
      have c := GaloisField.card p k (by omega)
      exact ⟨GaloisField p k, inferInstance,
        Nat.finite_of_card_ne_zero (by rw [c]; exact (pow_pos hp.pos k).ne'), c⟩
  have numbers : ∀ n, IsNumberOfPoints n ↔ ∃ q, IsPrimePow q ∧ n = q ^ 2 := fun n => by
    constructor
    · rintro ⟨P, fin, A, _, _, rfl⟩
      exact ((Arche.Lessons.GeoCoordinates.Finite.finite_planes A).2 fin).2
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨F, _, _, rfl⟩ := (fields q).mpr hq
      exact ⟨F × F, inferInstance, coord F, inferInstance, inferInstance, by
        rw [Nat.card_prod, sq]⟩
  have p4 : IsPrimePow 4 := (isPrimePow_nat_iff 4).mpr ⟨2, 2, by norm_num, by norm_num, by norm_num⟩
  have p7 : IsPrimePow 7 := (by norm_num : Nat.Prime 7).isPrimePow
  have p9 : IsPrimePow 9 := (isPrimePow_nat_iff 9).mpr ⟨3, 2, by norm_num, by norm_num, by norm_num⟩
  have two : ∀ q p : ℕ, p.Prime → p ≠ 2 → 2 ∣ q → p ∣ q → ¬ IsPrimePow q := by
    rintro q p hp n a b h
    obtain ⟨r, k, hr, -, rfl⟩ := (isPrimePow_nat_iff q).mp h
    exact n (((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow b)).trans
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp (Nat.prime_two.dvd_of_dvd_pow a)).symm)
  have p6 : ¬ IsPrimePow 6 := two 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p10 : ¬ IsPrimePow 10 := two 10 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s27 : ¬ IsSquare 27 := by
    rintro ⟨r, h⟩
    have : r < 6 := by nlinarith
    interval_cases r <;> omega
  refine ⟨⟨(numbers _).mpr ⟨4, p4, rfl⟩, fun h => ?_, (numbers _).mpr ⟨7, p7, rfl⟩, fun h => ?_,
    (numbers _).mpr ⟨9, p9, rfl⟩, fun h => ?_⟩, fun n => ⟨?_, fun h => ?_⟩, fun P _ A _ _ => ?_, fields, numbers, by norm_num,
    ⟨p4, p7, p9, p6, p10⟩, s27⟩
  · obtain ⟨q, hq, e⟩ := (numbers _).mp h
    obtain rfl : 6 = q := Nat.pow_left_injective (by norm_num : 2 ≠ 0) e
    exact p6 hq
  · obtain ⟨q, hq, e⟩ := (numbers _).mp h
    obtain rfl : 10 = q := Nat.pow_left_injective (by norm_num : 2 ≠ 0) e
    exact p10 hq
  · obtain ⟨q, -, e⟩ := (numbers _).mp h
    exact s27 ⟨q, e.trans (sq q)⟩
  · rintro ⟨F, _, _, rfl⟩
    exact ⟨F × F, inferInstance, coord F, inferInstance, inferInstance, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := (numbers n).mp h
    obtain ⟨F, _, _, rfl⟩ := (fields q).mpr hq
    exact ⟨F, inferInstance, inferInstance, by rw [Nat.card_prod, sq]⟩
  · obtain ⟨o, e₁, e₂, n1, n2, -, h⟩ := A.triangle
    obtain ⟨φ, -, -⟩ := coordinates n1 n2 fun k =>
      h _ (ln_line n1) ⟨ln_left n1, ln_right n1, k⟩
    have : Finite A.K := Finite.of_injective (fun k : A.K => φ.symm (k, k)) fun x y e =>
      congrArg Prod.fst (φ.symm.injective e)
    exact ⟨A.K, { (inferInstance : DivisionRing A.K) with
      mul_comm := Arche.Lessons.NoncommutativeRings.WedderburnLittle.commutative A.K }, this,
      Nat.card_congr φ⟩

/-- The evenings of a timetable whose players are the pairs over `R`: on the evening `some m` the
players `p` and `q` meet if both are on `y = mx + b` for some `b`, and on the last evening, `none`, if
both are on `x = c` for some `c`. -/
def Meet {R : Type*} [CommRing R] : Option R → R × R → R × R → Prop
  | some m, p, q => ∃ b, p.2 = m * p.1 + b ∧ q.2 = m * q.1 + b
  | none, p, q => ∃ c, p.1 = c ∧ q.1 = c

/-- Drill `dev.geo.affine.coordinates.nine-players/four-by-four`. With the remainders modulo `4` it is
false that any two different players meet exactly once: `(0, 0)` and `(2, 0)` meet on the evenings `0`
and `2`, and `(0, 0)` and `(2, 1)` never meet, for `2m` is never `1`. The last part is about any
commutative ring in place of the remainders: any two players meet exactly once if and only if one can
divide by every number except `0`. -/
theorem four_by_four :
    ¬ (∀ p q : ZMod 4 × ZMod 4, p ≠ q → ∃! e, Meet e p q) ∧
    (Meet (some (0 : ZMod 4)) (0, 0) (2, 0) ∧ Meet (some (2 : ZMod 4)) (0, 0) (2, 0) ∧
      (2 * 2 : ZMod 4) = 0) ∧
    ((∀ e, ¬ Meet e ((0, 0) : ZMod 4 × ZMod 4) (2, 1)) ∧ ∀ m : ZMod 4, 2 * m ≠ 1) ∧
    (∀ (R : Type*) [CommRing R], (∀ p q : R × R, p ≠ q → ∃! e, Meet e p q) ↔
      ∀ a : R, a ≠ 0 → ∃ b, a * b = 1) := by
  have m0 : Meet (some (0 : ZMod 4)) (0, 0) (2, 0) := ⟨0, by decide, by decide⟩
  have m2 : Meet (some (2 : ZMod 4)) (0, 0) (2, 0) := ⟨0, by decide, by decide⟩
  have no : ∀ m : ZMod 4, 2 * m ≠ 1 := by decide
  refine ⟨fun h => ?_, ⟨m0, m2, by decide⟩, ⟨?_, no⟩, fun R _ => ⟨fun h a a0 => ?_, ?_⟩⟩
  · have := (h (0, 0) (2, 0) (by decide)).unique m0 m2
    exact absurd (Option.some.inj this) (by decide)
  · rintro (_ | m)
    · rintro ⟨c, h, k⟩
      exact absurd (h.trans k.symm) (by decide)
    · rintro ⟨b, h, k⟩
      simp only [mul_zero, zero_add] at h k
      rw [← h, add_zero, mul_comm] at k
      exact no m k.symm
  · obtain ⟨e, he, -⟩ := h (0, 0) (a, 1) fun e => a0 (congrArg Prod.fst e).symm
    rcases e with _ | m
    · obtain ⟨c, h, k⟩ := he
      exact (a0 (k.trans h.symm)).elim
    · obtain ⟨b, h, k⟩ := he
      simp only [mul_zero, zero_add] at h k
      exact ⟨m, by rw [mul_comm, k, ← h, add_zero]⟩
  · rintro inv ⟨x, y⟩ ⟨x', y'⟩ n
    by_cases hx : x = x'
    · subst hx
      refine ⟨none, ⟨x, rfl, rfl⟩, ?_⟩
      rintro (_ | m) h
      · rfl
      · obtain ⟨b, h, k⟩ := h
        exact (n (Prod.ext rfl (h.trans k.symm))).elim
    · obtain ⟨d, hd⟩ := inv (x - x') (sub_ne_zero.mpr hx)
      refine ⟨some ((y - y') * d), ⟨y - (y - y') * d * x, by ring, ?_⟩, ?_⟩
      · change y' = (y - y') * d * x' + (y - (y - y') * d * x)
        linear_combination (y - y') * hd
      · rintro (_ | m) h
        · obtain ⟨c, h, k⟩ := h
          exact (hx (h.trans k.symm)).elim
        · obtain ⟨b, h, k⟩ := h
          have h : y = m * x + b := h
          have k : y' = m * x' + b := k
          congr 1
          linear_combination (-d) * h + d * k - m * hd

end Arche.Drills.Items.NinePlayers
