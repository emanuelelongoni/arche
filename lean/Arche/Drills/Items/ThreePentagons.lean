import Arche.Lessons.Linear.RotationGroupsOfSolids
import Arche.Lessons.SurfaceWords.Symmetries
import Mathlib.Analysis.Complex.Angle
import Mathlib.Geometry.Euclidean.Triangle

set_option autoImplicit false

/-!
Certificates for the drills of
`library/drills/dev.geo.motions.solids.three-pentagons.yaml`.

Angles are in degrees. A closed surface that is divided into countries is a map as in
`comb.graphs.maps`: a finite set of darts (one for each border and each of its two ends) with two
permutations, `σ` (turn to the next dart at the same corner) and `α` (go to the other end of the
border). The corners of the surface are the cycles of `σ`, the borders those of `α`, the countries those
of `σ * α`. A dart stands also for the corner of a country: the country is the cycle of the dart under
`σ * α`, the corner its cycle under `σ`. `HasGenus σ α 0` says `V - E + F = 2` (a ball), and
`HasGenus σ α 1` says `V - E + F = 0` (a ring).
-/

noncomputable section
namespace Arche.Drills.Items.ThreePentagons

/-! ### Is there room? -/

/-- An angle in degrees. -/
def deg (t : ℝ) : ℝ := t * 180 / Real.pi

/-- A regular polygon with `p ≥ 3` corners, anywhere in the plane and of any size. -/
structure Regular (p : ℕ) where
  three : 3 ≤ p
  centre : ℂ
  spoke : ℂ
  spoke_ne : spoke ≠ 0

/-- The corners of a regular polygon. The numbers `k` and `k + p` give the same corner. -/
def Regular.corner {p : ℕ} (P : Regular p) (k : ℤ) : ℂ :=
  P.centre + P.spoke * Complex.exp (2 * Real.pi / p * Complex.I) ^ k

/-- The angle of a regular polygon at the corner `k`, in degrees. -/
def Regular.angle {p : ℕ} (P : Regular p) (k : ℤ) : ℝ :=
  deg (EuclideanGeometry.angle (P.corner (k - 1)) (P.corner k) (P.corner (k + 1)))

/-- The angle of a regular polygon with `p` corners is `180° - 360°/p`. -/
theorem Regular.angle_eq {p : ℕ} (P : Regular p) (k : ℤ) : P.angle k = 180 - 360 / p := by
  have p3 : (3 : ℝ) ≤ p := by exact_mod_cast P.three
  have p0 : (0 : ℝ) < p := by linarith
  have pi := Real.pi_pos
  set z := Complex.exp (2 * Real.pi / p * Complex.I) with hz
  have z0 : z ≠ 0 := Complex.exp_ne_zero _
  have z1 : z ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    have e : (2 * Real.pi / p : ℂ) = n * (2 * Real.pi) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hn]; ring
    have e' : 2 * Real.pi / p = n * (2 * Real.pi) := by exact_mod_cast e
    have e2 : (1 : ℝ) = n * p := by
      field_simp at e'
      linarith
    have e3 : (1 : ℤ) = n * p := by exact_mod_cast e2
    have := Int.eq_one_or_neg_one_of_mul_eq_one' e3.symm
    have := P.three
    omega
  have s0 := P.spoke_ne
  have a : P.corner (k - 1) - P.corner k = P.spoke * z ^ k * (z⁻¹ - 1) := by
    simp only [corner, ← hz, zpow_sub_one₀ z0]; ring
  have b : P.corner (k + 1) - P.corner k = P.spoke * z ^ k * (z - 1) := by
    simp only [corner, ← hz, zpow_add_one₀ z0]; ring
  have zk : z ^ k ≠ 0 := zpow_ne_zero _ z0
  have i1 : z⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr fun h => z1 (inv_eq_one.mp h)
  have i2 : z - 1 ≠ 0 := sub_ne_zero.mpr z1
  have q : P.spoke * z ^ k * (z⁻¹ - 1) / (P.spoke * z ^ k * (z - 1)) =
      Complex.exp ((Real.pi - 2 * Real.pi / p : ℝ) * Complex.I) := by
    rw [mul_div_mul_left _ _ (mul_ne_zero s0 zk)]
    have : Complex.exp ((Real.pi - 2 * Real.pi / p : ℝ) * Complex.I) = -z⁻¹ := by
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, ← hz]; ring
    rw [this]
    field_simp
    ring
  have small : 2 * Real.pi / p ≤ Real.pi := by
    rw [div_le_iff₀ p0]; nlinarith
  have pos : 0 < 2 * Real.pi / p := by positivity
  have ang : EuclideanGeometry.angle (P.corner (k - 1)) (P.corner k) (P.corner (k + 1)) =
      Real.pi - 2 * Real.pi / p := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, a, b, Complex.angle_eq_abs_arg
      (mul_ne_zero (mul_ne_zero s0 zk) i1) (mul_ne_zero (mul_ne_zero s0 zk) i2), q,
      Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by linarith⟩,
      abs_of_nonneg (by linarith)]
  rw [angle, ang, deg]
  field_simp
  ring

/-- A corner of a regular polygon of some kind: the kind, the polygon and the number of the corner. -/
abbrev Piece := Σ p : ℕ, Regular p × ℤ

/-- The kinds of the polygons that meet at a point, and the sum of their angles there. -/
def kinds (l : List Piece) : List ℕ := l.map Sigma.fst
/-- The sum of the angles, in degrees. -/
def total (l : List Piece) : ℝ := (l.map fun x => x.2.1.angle x.2.2).sum

theorem total_eq (l : List Piece) (m : List ℕ) (h : (kinds l).Perm m) :
    total l = (m.map fun p : ℕ => 180 - 360 / (p : ℝ)).sum := by
  rw [← (h.map _).sum_eq, kinds, List.map_map, total]
  exact congrArg List.sum (List.map_congr_left fun x _ => x.2.1.angle_eq x.2.2)

/-- Drill `dev.geo.motions.solids.three-pentagons/two-gaps`. However three squares, or five triangles
with equal sides, meet around a point, the gap is `90°`, or `60°`. The angle of every regular polygon
with `p` corners is `180° (p - 2) / p`; it is `90°` for a square and `60°` for a triangle with equal
sides. -/
theorem two_gaps :
    ((∀ l : List Piece, kinds l = [4, 4, 4] → 360 - total l = 90) ∧
      (∀ l : List Piece, kinds l = [3, 3, 3, 3, 3] → 360 - total l = 60)) ∧
    (∀ (p : ℕ) (P : Regular p) (k : ℤ), P.angle k = 180 * (p - 2) / p) ∧
    (∀ (P : Regular 4) (k : ℤ), P.angle k = 90) ∧
    (∀ (P : Regular 3) (k : ℤ), P.angle k = 60) ∧
    (∃ l : List Piece, kinds l = [4, 4, 4]) ∧ ∃ l : List Piece, kinds l = [3, 3, 3, 3, 3] := by
  refine ⟨⟨fun l h => ?_, fun l h => ?_⟩, fun p P k => ?_, fun P k => ?_, fun P k => ?_, ?_, ?_⟩
  · rw [total_eq l _ (List.Perm.of_eq h)]; norm_num
  · rw [total_eq l _ (List.Perm.of_eq h)]; norm_num
  · have : (p : ℝ) ≠ 0 := by have := P.three; positivity
    rw [P.angle_eq]; field_simp; ring
  · rw [P.angle_eq]; norm_num
  · rw [P.angle_eq]; norm_num
  · exact ⟨List.replicate 3 ⟨4, ⟨by norm_num, 0, 1, one_ne_zero⟩, 0⟩, rfl⟩
  · exact ⟨List.replicate 5 ⟨3, ⟨by norm_num, 0, 1, one_ne_zero⟩, 0⟩, rfl⟩

/-- The five options of the next drill. -/
def options : Fin 5 → List ℕ := ![[5, 6, 6], [4, 6, 6], [3, 3, 3, 4, 4], [3, 12, 12], [4, 6, 8]]

/-- Drill `dev.geo.motions.solids.three-pentagons/mixed-corners`. For regular polygons of the kinds of
an option, in any order, the angles add up to less than `360°` exactly for the first, the second and the
fifth option. The sums are `348`, `330`, `360`, `360` and `345`. -/
theorem mixed_corners :
    (∀ (i : Fin 5) (l : List Piece), (kinds l).Perm (options i) →
      (total l < 360 ↔ i ∈ ({0, 1, 4} : Finset (Fin 5))) ∧
      total l = ![348, 330, 360, 360, 345] i) ∧
    (∀ i, ∃ l : List Piece, (kinds l).Perm (options i)) ∧
    (∀ (P : Regular 3) (k : ℤ), P.angle k = 60) ∧ (∀ (P : Regular 4) (k : ℤ), P.angle k = 90) ∧
    (∀ (P : Regular 5) (k : ℤ), P.angle k = 108) ∧ (∀ (P : Regular 6) (k : ℤ), P.angle k = 120) ∧
    (∀ (P : Regular 8) (k : ℤ), P.angle k = 135) ∧
    (∀ (P : Regular 12) (k : ℤ), P.angle k = 150) := by
  refine ⟨fun i l h => ?_, fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : total l = ![348, 330, 360, 360, 345] i := by
      rw [total_eq l _ h]
      fin_cases i <;> norm_num [options]
    refine ⟨?_, e⟩
    rw [e]
    fin_cases i <;> norm_num [Fin.ext_iff]
  · have make (m : List ℕ) (hm : ∀ p ∈ m, 3 ≤ p) : ∃ l : List Piece, kinds l = m := by
      induction m with
      | nil => exact ⟨[], rfl⟩
      | cons p m ih =>
        obtain ⟨l, hl⟩ := ih fun q hq => hm q (List.mem_cons_of_mem _ hq)
        exact ⟨⟨p, ⟨hm p List.mem_cons_self, 0, 1, one_ne_zero⟩, 0⟩ :: l, congrArg (p :: ·) hl⟩
    obtain ⟨l, hl⟩ := make (options i) (by revert i; decide)
    exact ⟨l, List.Perm.of_eq hl⟩
  all_goals intro P k; rw [P.angle_eq]; norm_num

/-! ### Surfaces as maps -/

open Equiv Equiv.Perm Finset
open Arche.Lessons.Graphs.Genus Arche.Lessons.SurfaceWords.Orbits
open Arche.Lessons.SurfaceWords.Symmetries

section Maps
variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The number of the cycles of length `k`. -/
def many (p : Perm D) (k : ℕ) : ℕ := Nat.card {c : Cyc p // len p c = k}

omit [DecidableEq D] in
/-- The cycles of length `k` contain together `k` times as many darts. -/
theorem many_mul (p : Perm D) (k : ℕ) : Nat.card {x // len p (cyc p x) = k} = many p k * k := by
  refine uniform (A := {x // len p (cyc p x) = k}) (B := {c : Cyc p // len p c = k})
    (fun x => ⟨cyc p x.1, x.2⟩) k fun ⟨c, hc⟩ => ?_
  refine Eq.trans ?_ hc
  exact Nat.card_congr ⟨fun a => ⟨a.1.1, congrArg Subtype.val a.2⟩,
    fun y => ⟨⟨y.1, by rw [y.2, hc]⟩, Subtype.ext y.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- If all cycles have the length `k`, they contain `k` times as many darts. -/
theorem all_mul (p : Perm D) (k : ℕ) (h : ∀ x, len p (cyc p x) = k) :
    Fintype.card D = z p * k := by
  rw [z_eq, ← Nat.card_eq_fintype_card]
  refine uniform (cyc p) k fun c => ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  exact h x

/-- If only two lengths occur, one counts the cycles of the one and of the other length. -/
theorem two_kinds (p : Perm D) (j k : ℕ) (jk : j ≠ k)
    (h : ∀ x, len p (cyc p x) = j ∨ len p (cyc p x) = k) : z p = many p j + many p k := by
  classical
  have := Fintype.ofFinite (Cyc p)
  rw [z_eq, many, many, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype, ← card_union_of_disjoint]
  · rw [← card_univ]
    congr 1
    ext c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    simpa using h x
  · rw [disjoint_filter]
    rintro c - rfl
    exact jk

/-- Each border has two darts. -/
theorem borders {σ α : Perm D} (m : IsMap σ α) : Fintype.card D = z α * 2 := by
  refine all_mul α 2 fun x => ?_
  rw [len_mk]
  refine Function.minimalPeriod_eq_prime (hp := ⟨Nat.prime_two⟩) ?_ (m.free x)
  exact DFunLike.congr_fun m.sq x

omit [DecidableEq D] in
/-- A cycle of length `3`. -/
theorem len_three {p : Perm D} {x : D} (h : (p ^ 3) x = x) (n : p x ≠ x) :
    len p (cyc p x) = 3 := by
  rw [len_mk]
  refine Function.minimalPeriod_eq_prime (hp := ⟨Nat.prime_three⟩) ?_ n
  rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_eq_pow, h]

omit [DecidableEq D] in
/-- A cycle of length `7`. -/
theorem len_seven {p : Perm D} {x : D} (h : (p ^ 7) x = x) (n : p x ≠ x) :
    len p (cyc p x) = 7 := by
  rw [len_mk]
  refine Function.minimalPeriod_eq_prime (hp := ⟨by norm_num⟩) ?_ n
  rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_eq_pow, h]

omit [DecidableEq D] in
/-- A cycle of length `4`. -/
theorem len_four {p : Perm D} {x : D} (h : (p ^ 4) x = x) (n : (p ^ 2) x ≠ x) :
    len p (cyc p x) = 4 := by
  rw [len_mk]
  refine Function.minimalPeriod_eq_prime_pow (p := 2) (k := 1) (hp := ⟨Nat.prime_two⟩) ?_ ?_
  · rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_eq_pow]; exact n
  · rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_eq_pow]; exact h

omit [DecidableEq D] in
/-- Whoever can walk from `x` to `y` can walk back. -/
theorem back {σ α : Perm D} {x y : D}
    (h : Relation.ReflTransGen (fun a b => σ a = b ∨ α a = b) x y) :
    Relation.ReflTransGen (fun a b => σ a = b ∨ α a = b) y x := by
  have run (p : Perm D) (hp : ∀ a b, p a = b → σ a = b ∨ α a = b) (n : ℕ) (a : D) :
      Relation.ReflTransGen (fun a b => σ a = b ∨ α a = b) a ((p ^ n) a) := by
    induction n with
    | zero => exact .refl
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ih.tail (hp _ _ rfl)
  have one (p : Perm D) (hp : ∀ a b, p a = b → σ a = b ∨ α a = b) (a : D) :
      Relation.ReflTransGen (fun a b => σ a = b ∨ α a = b) (p a) a := by
    have s : p.SameCycle (p a) a := (sameCycle_apply_left.mpr (SameCycle.refl p a))
    obtain ⟨n, hn⟩ := s.exists_nat_pow_eq
    rw [← hn]
    simpa [hn] using run p hp n (p a)
  induction h with
  | refl => exact .refl
  | tail _ s ih =>
    rcases s with rfl | rfl
    · exact (one σ (fun _ _ => Or.inl) _).trans ih
    · exact (one α (fun _ _ => Or.inr) _).trans ih

/-! ### All gaps together -/

/-- A closed surface that is put together from plane polygons: a map, and an angle in degrees for each
corner of a face, so that the angles of a face with `k` corners add up to `180° (k - 2)`. -/
structure Polyhedral (σ α : Perm D) (ang : D → ℝ) : Prop where
  map : IsMap σ α
  face : ∀ c : Cyc (σ * α), ∑ᶠ x : {x // cyc (σ * α) x = c}, ang x.1 = 180 * (len (σ * α) c - 2)

/-- The gap at a corner of the surface: `360°` minus the sum of all angles of faces there. -/
def gap (σ : Perm D) (ang : D → ℝ) (v : Cyc σ) : ℝ := 360 - ∑ᶠ x : {x // cyc σ x = v}, ang x.1

omit [DecidableEq D] in
/-- Add up over the cycles. -/
theorem by_cycles (p : Perm D) (f : D → ℝ) :
    ∑ᶠ c : Cyc p, ∑ᶠ x : {x // cyc p x = c}, f x.1 = ∑ x, f x := by
  classical
  have := Fintype.ofFinite (Cyc p)
  simp_rw [finsum_eq_sum_of_fintype]
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv (Equiv.sigmaFiberEquiv (cyc p)) _ _ fun _ => rfl

omit [DecidableEq D] in
/-- The lengths of all cycles together. -/
theorem lengths (p : Perm D) : ∑ᶠ c : Cyc p, (len p c : ℝ) = Fintype.card D := by
  have h := by_cycles p (fun _ => (1 : ℝ))
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  rw [← h]
  congr 1; ext c
  have := Fintype.ofFinite {x // cyc p x = c}
  rw [finsum_eq_sum_of_fintype]
  simp [len, Nat.card_eq_fintype_card]

/-- All gaps of a closed surface of polygons are together `360° (V - E + F)`. -/
theorem all_gaps {σ α : Perm D} {ang : D → ℝ} (s : Polyhedral σ α ang) :
    ∑ᶠ v, gap σ ang v = 360 * ((z σ : ℝ) - z α + z (σ * α)) := by
  have const (p : Perm D) (a : ℝ) : ∑ᶠ _ : Cyc p, a = z p * a := by
    have := Fintype.ofFinite (Cyc p)
    rw [finsum_eq_sum_of_fintype, z_eq]
    simp [Nat.card_eq_fintype_card]
  have faces : ∑ x, ang x = 180 * (Fintype.card D - 2 * z (σ * α)) := by
    rw [← by_cycles (σ * α) ang, ← lengths (σ * α)]
    simp_rw [s.face]
    rw [← mul_finsum, finsum_sub_distrib (Set.toFinite _) (Set.toFinite _), const]
    ring
  unfold gap
  rw [finsum_sub_distrib (Set.toFinite _) (Set.toFinite _), const, by_cycles, faces, borders s.map]
  push_cast
  ring

/-- For `V - E + F = 2` the gaps are together `720°`. -/
theorem all_gaps_ball {σ α : Perm D} {ang : D → ℝ} (s : Polyhedral σ α ang)
    (euler : HasGenus σ α 0) : ∑ᶠ v, gap σ ang v = 720 := by
  have e : (z σ : ℝ) - z α + z (σ * α) = 2 := by
    have := euler; unfold HasGenus at this; exact_mod_cast this
  rw [all_gaps s, e]; norm_num

end Maps

/-! ### Surfaces given by a table -/

section Tables
variable {n d : ℕ} [NeZero n] [NeZero d]

/-- Darts are pairs: a corner and a number modulo `d`. The next dart at the corner has the next
number. -/
def next (n d : ℕ) [NeZero d] : Perm (Fin n × Fin d) where
  toFun x := (x.1, x.2 + 1)
  invFun x := (x.1, x.2 - 1)
  left_inv x := by simp
  right_inv x := by simp

/-- A table that says for each dart where the other end of its border is. -/
def glue (t : Fin n → Fin d → Fin n × Fin d) (h : ∀ v i, t (t v i).1 (t v i).2 = (v, i)) :
    Perm (Fin n × Fin d) where
  toFun x := t x.1 x.2
  invFun x := t x.1 x.2
  left_inv x := h x.1 x.2
  right_inv x := h x.1 x.2

omit [NeZero n] in
theorem next_pow (k : ℕ) (x : Fin n × Fin d) : ((next n d) ^ k) x = (x.1, x.2 + Fin.ofNat d k) := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    change (x.1, _) = _
    rw [add_assoc]
    congr 2
    apply Fin.ext
    simp [Fin.val_add]

omit [NeZero n] in
/-- Two darts are at the same corner if and only if they have the same first entry. -/
theorem next_cyc (x y : Fin n × Fin d) : cyc (next n d) x = cyc (next n d) y ↔ x.1 = y.1 := by
  rw [cyc_eq]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [next_pow] at hk
    have := congrArg Prod.fst hk
    exact this
  · intro h
    refine ⟨((y.2 - x.2 : Fin d) : ℕ), ?_⟩
    rw [zpow_natCast, next_pow]
    ext
    · simp [h]
    · simp

/-- A table gives a map if no border joins a dart to itself, and if from each corner except the first
one some border leads to a corner with a smaller number `r`. -/
theorem table_map (t : Fin n → Fin d → Fin n × Fin d) (h : ∀ v i, t (t v i).1 (t v i).2 = (v, i))
    (free : ∀ v i, t v i ≠ (v, i)) (r : Fin n → ℕ) (hr : ∀ v, v ≠ 0 → ∃ i, r (t v i).1 < r v) :
    IsMap (next n d) (glue t h) := by
  refine ⟨⟨(0, 0)⟩, ?_, fun x => free x.1 x.2, fun x y => ?_⟩
  · ext1 x
    rw [pow_two, Perm.mul_apply]
    exact h x.1 x.2
  · have turn (v : Fin n) (i j : Fin d) : Relation.ReflTransGen
        (fun a b => next n d a = b ∨ glue t h a = b) (v, i) (v, j) := by
      have run (k : ℕ) : Relation.ReflTransGen
          (fun a b => next n d a = b ∨ glue t h a = b) (v, i) ((next n d ^ k) (v, i)) := by
        induction k with
        | zero => exact .refl
        | succ k ih => rw [pow_succ', Perm.mul_apply]; exact ih.tail (.inl rfl)
      have := run ((j - i : Fin d) : ℕ)
      rw [next_pow] at this
      simpa using this
    have go (m : ℕ) : ∀ (v : Fin n) (i : Fin d), r v = m → Relation.ReflTransGen
        (fun a b => next n d a = b ∨ glue t h a = b) (v, i) (0, 0) := by
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        rintro v i rfl
        by_cases hv : v = 0
        · subst hv; exact turn 0 i 0
        · obtain ⟨j, hj⟩ := hr v hv
          exact ((turn v i j).tail (.inr rfl)).trans (ih _ hj _ (t v j).2 rfl)
    exact (go _ x.1 x.2 rfl).trans (back (go _ y.1 y.2 rfl))

end Tables

/-! ### Triangles and squares -/

/-- A sum in which only two values occur. -/
theorem two_values {ι : Type*} [Finite ι] (f : ι → ℝ) (P Q : ι → Prop) (a b : ℝ)
    (h : ∀ x, P x ∧ ¬ Q x ∧ f x = a ∨ Q x ∧ ¬ P x ∧ f x = b) :
    ∑ᶠ x, f x = Nat.card {x // P x} * a + Nat.card {x // Q x} * b := by
  classical
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype, ← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_const,
    ← sum_const, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases h x with ⟨p, q, e⟩ | ⟨q, p, e⟩ <;> simp [p, q, e]

/-- A map on which only triangles and squares occur, with the angles `60°` and `90°`, and two of each
at every corner. -/
structure TrianglesAndSquares {D : Type*} [Fintype D] [DecidableEq D] (σ α : Perm D)
    (ang : D → ℝ) : Prop where
  surface : Polyhedral σ α ang
  euler : HasGenus σ α 0
  kind : ∀ x, len (σ * α) (cyc (σ * α) x) = 3 ∧ ang x = 60 ∨
    len (σ * α) (cyc (σ * α) x) = 4 ∧ ang x = 90
  corner : ∀ v : Cyc σ,
    Nat.card {x : {x // cyc σ x = v} // len (σ * α) (cyc (σ * α) x.1) = 3} = 2 ∧
    Nat.card {x : {x // cyc σ x = v} // len (σ * α) (cyc (σ * α) x.1) = 4} = 2

/-- For triangles and squares with these angles, the angles of each face have the right sum. -/
theorem polyhedral_of_kind {D : Type*} [Fintype D] [DecidableEq D] {σ α : Perm D} (m : IsMap σ α)
    {ang : D → ℝ} (kind : ∀ x, len (σ * α) (cyc (σ * α) x) = 3 ∧ ang x = 60 ∨
      len (σ * α) (cyc (σ * α) x) = 4 ∧ ang x = 90) : Polyhedral σ α ang := by
  refine ⟨m, fun c => ?_⟩
  have := Fintype.ofFinite {x // cyc (σ * α) x = c}
  obtain ⟨y, rfl⟩ := Quotient.exists_rep c
  have e (x : {x // cyc (σ * α) x = cyc (σ * α) y}) : ang x.1 = ang y := by
    have h1 := kind x.1
    rw [x.2] at h1
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases kind y with ⟨c, d⟩ | ⟨c, d⟩ <;>
      first | omega | rw [b, d]
  change ∑ᶠ x : {x // cyc (σ * α) x = cyc (σ * α) y}, ang x.1 = 180 * (len _ (cyc (σ * α) y) - 2)
  rw [finsum_congr e, finsum_eq_sum_of_fintype, sum_const, card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  change (len (σ * α) (cyc (σ * α) y) : ℝ) * _ = _
  rcases kind y with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> norm_num

theorem triangles_and_squares_count {D : Type*} [Fintype D] [DecidableEq D] {σ α : Perm D}
    {ang : D → ℝ} (s : TrianglesAndSquares σ α ang) :
    (∀ v, gap σ ang v = 60) ∧ ∑ᶠ v, gap σ ang v = 720 ∧
    (z σ = 12 ∧ many (σ * α) 3 = 8 ∧ many (σ * α) 4 = 6) ∧ z (σ * α) = 14 ∧
    Nat.card {x // len (σ * α) (cyc (σ * α) x) = 3} = 24 ∧
    Nat.card {x // len (σ * α) (cyc (σ * α) x) = 4} = 24 := by
  have g (v : Cyc σ) : gap σ ang v = 60 := by
    rw [gap, two_values _ (fun x => len (σ * α) (cyc (σ * α) x.1) = 3)
      (fun x => len (σ * α) (cyc (σ * α) x.1) = 4) 60 90, (s.corner v).1, (s.corner v).2]
    · norm_num
    · rintro x
      rcases s.kind x.1 with ⟨a, b⟩ | ⟨a, b⟩
      · exact .inl ⟨a, by rw [a]; decide, b⟩
      · exact .inr ⟨a, by rw [a]; decide, b⟩
  have t := all_gaps_ball s.surface s.euler
  have V : z σ = 12 := by
    have := Fintype.ofFinite (Cyc σ)
    have t' := t
    rw [finsum_congr g, finsum_eq_sum_of_fintype, sum_const, card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, ← z_eq] at t'
    have : (z σ : ℝ) = 12 := by linarith
    exact_mod_cast this
  have count (k : ℕ) (h : ∀ v : Cyc σ,
      Nat.card {x : {x // cyc σ x = v} // len (σ * α) (cyc (σ * α) x.1) = k} = 2) :
      Nat.card {x // len (σ * α) (cyc (σ * α) x) = k} = 24 := by
    rw [uniform (fun x : {x // len (σ * α) (cyc (σ * α) x) = k} => cyc σ x.1) 2 fun v => ?_,
      ← z_eq, V]
    rw [← h v]
    exact Nat.card_congr ⟨fun a => ⟨⟨a.1.1, a.2⟩, a.1.2⟩, fun a => ⟨⟨a.1.1, a.2⟩, a.1.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have c3 := count 3 fun v => (s.corner v).1
  have c4 := count 4 fun v => (s.corner v).2
  have m3 := many_mul (σ * α) 3
  have m4 := many_mul (σ * α) 4
  have f := two_kinds (σ * α) 3 4 (by decide) fun x => (s.kind x).imp And.left And.left
  exact ⟨g, t, ⟨V, by omega, by omega⟩, by omega, c3, c4⟩

/-- The middles of the twelve edges of the cube with the corners `(±1, ±1, ±1)`. -/
def middle : Fin 12 → Fin 3 → ℤ :=
  ![![-1, -1, 0], ![-1, 0, -1], ![-1, 0, 1], ![-1, 1, 0], ![0, -1, -1], ![0, -1, 1],
    ![0, 1, -1], ![0, 1, 1], ![1, -1, 0], ![1, 0, -1], ![1, 0, 1], ![1, 1, 0]]

/-- For each middle its four neighbours, in the order around it, and the place of the border back. -/
def cutTable : Fin 12 → Fin 4 → Fin 12 × Fin 4 :=
  ![![(1, 0), (4, 0), (5, 0), (2, 0)],
    ![(0, 0), (3, 0), (6, 0), (4, 1)],
    ![(0, 3), (5, 3), (7, 0), (3, 1)],
    ![(1, 1), (2, 3), (7, 3), (6, 1)],
    ![(0, 1), (1, 3), (9, 0), (8, 0)],
    ![(0, 2), (8, 3), (10, 0), (2, 1)],
    ![(1, 2), (3, 3), (11, 0), (9, 1)],
    ![(2, 2), (10, 3), (11, 1), (3, 2)],
    ![(4, 3), (9, 3), (10, 1), (5, 1)],
    ![(4, 2), (6, 3), (11, 3), (8, 1)],
    ![(5, 2), (8, 2), (11, 2), (7, 1)],
    ![(6, 2), (7, 2), (10, 2), (9, 2)]]

/-- The other end of an edge of the cube with cut corners. -/
def cutEdge : Perm (Fin 12 × Fin 4) := glue cutTable (by decide +kernel)

/-- The next corner of the same face. -/
def cutFace : Perm (Fin 12 × Fin 4) := next 12 4 * cutEdge

/-- The inner product of `a - o` and `b - o`. -/
def inner3 (o a b : Fin 3 → ℤ) : ℤ :=
  (a 0 - o 0) * (b 0 - o 0) + (a 1 - o 1) * (b 1 - o 1) + (a 2 - o 2) * (b 2 - o 2)

/-- The determinant of `a - o`, `b - o`, `c - o`. It is zero exactly if `c` lies in the plane of
`o, a, b`, and its sign says on which side of the plane `c` lies. -/
def side3 (o a b c : Fin 3 → ℤ) : ℤ :=
  ((a 1 - o 1) * (b 2 - o 2) - (a 2 - o 2) * (b 1 - o 1)) * (c 0 - o 0) +
  ((a 2 - o 2) * (b 0 - o 0) - (a 0 - o 0) * (b 2 - o 2)) * (c 1 - o 1) +
  ((a 0 - o 0) * (b 1 - o 1) - (a 1 - o 1) * (b 0 - o 0)) * (c 2 - o 2)

/-- The kind of the face at each dart. -/
theorem cut_face (x : Fin 12 × Fin 4) :
    (len cutFace (cyc cutFace x) = 3 ↔ (cutFace ^ 3) x = x) ∧
    (len cutFace (cyc cutFace x) = 4 ↔ ¬ (cutFace ^ 3) x = x) := by
  have a : ∀ x, cutFace x ≠ x := by decide +kernel
  have b : ∀ x, (cutFace ^ 3) x = x ∨ (cutFace ^ 4) x = x ∧ (cutFace ^ 2) x ≠ x ∧
      (cutFace ^ 3) x ≠ x := by decide +kernel
  rcases b x with h | ⟨h, k, l⟩
  · have := len_three h (a x); simp [this, h]
  · have := len_four h k; simp [this, l]

/-- The angles of the faces. -/
def cutAngle (x : Fin 12 × Fin 4) : ℝ := if (cutFace ^ 3) x = x then 60 else 90

theorem cut_cube : TrianglesAndSquares (next 12 4) cutEdge cutAngle := by
  have m : IsMap (next 12 4) cutEdge := table_map cutTable (by decide +kernel) (by decide +kernel)
    ![0, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 3] (by decide +kernel)
  have kind (x : Fin 12 × Fin 4) : len cutFace (cyc cutFace x) = 3 ∧ cutAngle x = 60 ∨
      len cutFace (cyc cutFace x) = 4 ∧ cutAngle x = 90 := by
    by_cases h : (cutFace ^ 3) x = x
    · exact .inl ⟨(cut_face x).1.mpr h, by simp [cutAngle, h]⟩
    · exact .inr ⟨(cut_face x).2.mpr h, by simp [cutAngle, h]⟩
  have at_corner (P : Fin 12 × Fin 4 → Prop) [DecidablePred P] (k : ℕ)
      (hP : ∀ x, len cutFace (cyc cutFace x) = k ↔ P x)
      (c : ∀ v : Fin 12, #{i : Fin 4 | P (v, i)} = 2) (v : Cyc (next 12 4)) :
      Nat.card {x : {x // cyc (next 12 4) x = v} // len cutFace (cyc cutFace x.1) = k} = 2 := by
    obtain ⟨⟨w, j⟩, rfl⟩ := Quotient.exists_rep v
    rw [← c w, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ⟨fun x => ⟨x.1.1.2, ?_⟩, fun i => ⟨⟨(w, i.1), (next_cyc _ _).mpr rfl⟩,
      (hP _).mpr i.2⟩, fun x => ?_, fun _ => rfl⟩
    · have e : x.1.1.1 = w := (next_cyc _ (w, j)).mp x.1.2
      have q : x.1.1 = (w, x.1.1.2) := Prod.ext e rfl
      rw [← q]
      exact (hP _).mp x.2
    · have e : x.1.1.1 = w := (next_cyc _ (w, j)).mp x.1.2
      exact Subtype.ext (Subtype.ext (Prod.ext e.symm rfl))
  have V : z (next 12 4) = 12 := by
    have := all_mul (next 12 4) 4 fun x => len_four (by revert x; decide) (by revert x; decide)
    simp at this; omega
  have three : Nat.card {x // len cutFace (cyc cutFace x) = 3} = 24 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x => (cut_face x).1), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    decide +kernel
  have four : Nat.card {x // len cutFace (cyc cutFace x) = 4} = 24 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x => (cut_face x).2), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    decide +kernel
  refine ⟨polyhedral_of_kind m kind, ?_, kind, fun v => ⟨?_, ?_⟩⟩
  · have e := borders m
    have f := two_kinds cutFace 3 4 (by decide) fun x => (kind x).imp And.left And.left
    rw [many_mul] at three four
    simp only [Fintype.card_prod, Fintype.card_fin] at e
    change ((z (next 12 4) : ℤ) - z cutEdge + z cutFace) = _
    rw [V, f]
    push_cast
    omega
  · exact at_corner _ 3 (fun x => (cut_face x).1) (by decide +kernel) v
  · exact at_corner _ 4 (fun x => (cut_face x).2) (by decide +kernel) v

/-- Drill `dev.geo.motions.solids.three-pentagons/triangles-and-squares`. Take a closed surface of
triangles with the angles `60°` and squares, two of each at every corner, for which `V - E + F = 2`
(Euler's formula for a convex solid). Then the gap at each corner is `60°`, all gaps together are
`720°`, and there are `12` corners, `8` triangles and `6` squares; the triangles have together `24`
corners, and so have the squares. The middles of the edges of a cube give such a solid: all its edges
are equally long (the square of the length is `2`), the angles of the faces are those of triangles with
equal sides (inner product `1`) and of squares (inner product `0`), and for each face all twelve
corners lie on one side of its plane, and exactly the corners of the face lie on it. -/
theorem triangles_and_squares :
    (∀ (D : Type*) [Fintype D] [DecidableEq D] (σ α : Perm D) (ang : D → ℝ),
      TrianglesAndSquares σ α ang →
        (z σ = 12 ∧ many (σ * α) 3 = 8 ∧ many (σ * α) 4 = 6) ∧
        (∀ v, gap σ ang v = 60) ∧ ∑ᶠ v, gap σ ang v = 720 ∧
        Nat.card {x // len (σ * α) (cyc (σ * α) x) = 3} = 24 ∧
        Nat.card {x // len (σ * α) (cyc (σ * α) x) = 4} = 24) ∧
    TrianglesAndSquares (next 12 4) cutEdge cutAngle ∧
    Function.Injective middle ∧
    (∀ p : Fin 3 → Fin 3, (∃ v, middle v = fun i => (p i : ℤ) - 1) ↔
      ∃ i, p i = 1 ∧ ∀ j, j ≠ i → p j ≠ 1) ∧
    (∀ x, inner3 (middle x.1) (middle (cutEdge x).1) (middle (cutEdge x).1) = 2) ∧
    (∀ x, inner3 (middle x.1) (middle (cutFace x).1) (middle (cutFace.symm x).1) =
      if (cutFace ^ 3) x = x then 1 else 0) ∧
    ∀ x w, 0 ≤ side3 (middle x.1) (middle (cutFace x).1) (middle (cutFace (cutFace x)).1) (middle w) ∧
      (side3 (middle x.1) (middle (cutFace x).1) (middle (cutFace (cutFace x)).1) (middle w) = 0 ↔
        ∃ k : Fin 4, ((cutFace ^ (k : ℕ)) x).1 = w) := by
  refine ⟨fun D _ _ σ α ang s => ?_, cut_cube, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain ⟨g, t, c, _, d⟩ := triangles_and_squares_count s
  exact ⟨c, g, t, d⟩

/-! ### Count on a ball -/

/-- Squared paper with `n` times `m` fields whose opposite sides are glued. A dart is a corner and one
of the four directions right, up, left, down. This is the step in the first coordinate, and `step₂` the
one in the second. -/
def step₁ (n : ℕ) : ZMod 4 → ZMod n := ![1, 0, -1, 0]
/-- The step in the second coordinate. -/
def step₂ (m : ℕ) : ZMod 4 → ZMod m := ![0, 1, 0, -1]

/-- A quarter turn at a corner. -/
def quarter (n m : ℕ) : Perm (ZMod n × ZMod m × ZMod 4) where
  toFun x := (x.1, x.2.1, x.2.2 + 1)
  invFun x := (x.1, x.2.1, x.2.2 - 1)
  left_inv x := by simp
  right_inv x := by simp

theorem steps (n m : ℕ) (d : ZMod 4) :
    step₁ n (d + 2) = -step₁ n d ∧ step₂ m (d + 2) = -step₂ m d := by
  fin_cases d <;> constructor <;> first | exact neg_zero.symm | exact (neg_neg _).symm | rfl

theorem two_two (d : ZMod 4) : d + 2 + 2 = d := by revert d; decide

/-- Go along the dart to the next corner, and look back. -/
def along (n m : ℕ) : Perm (ZMod n × ZMod m × ZMod 4) where
  toFun x := (x.1 + step₁ n x.2.2, x.2.1 + step₂ m x.2.2, x.2.2 + 2)
  invFun x := (x.1 + step₁ n x.2.2, x.2.1 + step₂ m x.2.2, x.2.2 + 2)
  left_inv x := by simp [(steps n m x.2.2).1, (steps n m x.2.2).2, two_two]
  right_inv x := by simp [(steps n m x.2.2).1, (steps n m x.2.2).2, two_two]

theorem paper_map (n m : ℕ) [NeZero n] [NeZero m] : IsMap (quarter n m) (along n m) := by
  refine ⟨⟨(0, 0, 0)⟩, ?_, fun x h => ?_, fun x y => ?_⟩
  · ext1 x
    exact (along n m).left_inv x
  · have := congrArg (fun y => y.2.2) h
    change x.2.2 + 2 = x.2.2 at this
    generalize x.2.2 = d at this
    revert this; revert d; decide
  · let R := Relation.ReflTransGen fun a b => quarter n m a = b ∨ along n m a = b
    have turn (a : ZMod n) (b : ZMod m) (d e : ZMod 4) : R (a, b, d) (a, b, e) := by
      have run (k : ℕ) : R (a, b, d) (a, b, d + k) := by
        induction k with
        | zero => simpa using Relation.ReflTransGen.refl
        | succ k ih =>
          refine ih.tail (.inl ?_)
          change (a, b, d + k + 1) = _
          push_cast; rw [add_assoc]
      have := run (e - d).val
      rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
    have right (a : ZMod n) (b : ZMod m) (d : ZMod 4) (k : ℕ) : R (a, b, d) (a + k, b, d) := by
      induction k with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ k ih =>
        refine (ih.trans ((turn _ _ d 0).tail (.inr rfl))).trans ?_
        have e : along n m (a + k, b, 0) = (a + (k + 1 : ℕ), b, 0 + 2) := by
          change (a + k + 1, b + 0, _) = _
          push_cast; rw [add_zero, add_assoc]
        rw [e]; exact turn _ _ _ _
    have up (a : ZMod n) (b : ZMod m) (d : ZMod 4) (k : ℕ) : R (a, b, d) (a, b + k, d) := by
      induction k with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ k ih =>
        refine (ih.trans ((turn _ _ d 1).tail (.inr rfl))).trans ?_
        have e : along n m (a, b + k, 1) = (a, b + (k + 1 : ℕ), 1 + 2) := by
          change (a + 0, b + k + 1, _) = _
          push_cast; rw [add_zero, add_assoc]
        rw [e]; exact turn _ _ _ _
    obtain ⟨a, b, d⟩ := x
    obtain ⟨a', b', d'⟩ := y
    have h1 := right a b d (a' - a).val
    have h2 := up a' b d (b' - b).val
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at h1 h2
    exact (h1.trans h2).trans (turn _ _ _ _)

/-- Four fields meet at each corner of the paper, and each field has four corners. -/
theorem paper_even (n m : ℕ) [NeZero n] [NeZero m] (x : ZMod n × ZMod m × ZMod 4) :
    len (quarter n m) (cyc _ x) = 4 ∧ len (quarter n m * along n m) (cyc _ x) = 4 := by
  obtain ⟨a, b, d⟩ := x
  constructor
  · apply len_four
    · change (a, b, d + 1 + 1 + 1 + 1) = _
      congr 2; revert d; decide
    · intro h
      have := congrArg (fun y => y.2.2) h
      change d + 1 + 1 = d at this
      clear h
      revert this; revert d; decide
  · have four : ∀ d : ZMod 4, d + 2 + 1 = d + 3 := by decide
    apply len_four
    · change (a + step₁ n d + step₁ n (d + 2 + 1) + step₁ n (d + 2 + 1 + 2 + 1) +
        step₁ n (d + 2 + 1 + 2 + 1 + 2 + 1), b + step₂ m d + step₂ m (d + 2 + 1) +
        step₂ m (d + 2 + 1 + 2 + 1) + step₂ m (d + 2 + 1 + 2 + 1 + 2 + 1),
        d + 2 + 1 + 2 + 1 + 2 + 1 + 2 + 1) = _
      have e1 : ∀ d : ZMod 4, d + 2 + 1 + 2 + 1 = d + 2 := by decide
      have e2 : ∀ d : ZMod 4, d + 2 + 1 + 2 + 1 + 2 + 1 = d + 2 + 1 + 2 := by decide
      have e3 : ∀ d : ZMod 4, d + 2 + 1 + 2 + 1 + 2 + 1 + 2 + 1 = d := by decide
      rw [e3, e2, e1, (steps n m d).1, (steps n m d).2, (steps n m (d + 2 + 1)).1,
        (steps n m (d + 2 + 1)).2]
      ext <;> dsimp only <;> ring
    · intro h
      have := congrArg (fun y => y.2.2) h
      change d + 2 + 1 + 2 + 1 = d at this
      clear h
      revert this; revert d; decide

/-- Drill `dev.geo.motions.solids.three-pentagons/which-surface`. If each country has four borders and
corners and four countries meet at each corner, then `4F = 2E = 4V`, so `V - E + F = 0`: this is never a
ball. Squared paper with `n` times `m` fields and glued opposite sides is such a surface with
`V - E + F = 0`, a ring, for all `n, m ≥ 1`. -/
theorem which_surface :
    (∀ (D : Type*) [Fintype D] [DecidableEq D] (σ α : Perm D), IsMap σ α →
      (∀ x, len σ (cyc σ x) = 4) → (∀ x, len (σ * α) (cyc (σ * α) x) = 4) →
      (4 * z (σ * α) = 2 * z α ∧ 2 * z α = 4 * z σ) ∧ (z σ : ℤ) - z α + z (σ * α) = 0 ∧
      HasGenus σ α 1 ∧ ¬ HasGenus σ α 0) ∧
    (∀ V E F : ℤ, 4 * F = 2 * E → 2 * E = 4 * V → V = F ∧ V - E + F = 0 ∧ V - E + F ≠ 2) ∧
    (∀ (n m : ℕ) [NeZero n] [NeZero m], IsMap (quarter n m) (along n m) ∧
      (∀ x, len (quarter n m) (cyc _ x) = 4) ∧ (∀ x, len (quarter n m * along n m) (cyc _ x) = 4) ∧
      z (quarter n m * along n m) = n * m ∧ HasGenus (quarter n m) (along n m) 1) := by
  have key (D : Type _) [Fintype D] [DecidableEq D] (σ α : Perm D) (m : IsMap σ α)
      (h : ∀ x, len σ (cyc σ x) = 4) (k : ∀ x, len (σ * α) (cyc (σ * α) x) = 4) :
      (4 * z (σ * α) = 2 * z α ∧ 2 * z α = 4 * z σ) ∧ (z σ : ℤ) - z α + z (σ * α) = 0 ∧
      HasGenus σ α 1 ∧ ¬ HasGenus σ α 0 := by
    have a := all_mul σ 4 h
    have b := all_mul (σ * α) 4 k
    have c := borders m
    unfold HasGenus
    refine ⟨⟨by omega, by omega⟩, by omega, by push_cast; omega, by push_cast; omega⟩
  refine ⟨key, fun V E F h k => ⟨by omega, by omega, by omega⟩, fun n m _ _ => ?_⟩
  have p := paper_map n m
  have e := paper_even n m
  refine ⟨p, fun x => (e x).1, fun x => (e x).2, ?_, ?_⟩
  · have := all_mul (quarter n m * along n m) 4 fun x => (e x).2
    simp only [Fintype.card_prod, ZMod.card] at this
    linarith
  · have a := all_mul _ 4 fun x => (e x).1
    have b := all_mul _ 4 fun x => (e x).2
    have c := borders p
    unfold HasGenus
    push_cast; omega

/-- The drum: its corners are the seven on the rim of the top and the seven below them. -/
def drumTable : Fin 14 → Fin 3 → Fin 14 × Fin 3 :=
  ![![(1, 1), (6, 0), (7, 2)],
    ![(2, 1), (0, 0), (8, 2)],
    ![(3, 1), (1, 0), (9, 2)],
    ![(4, 1), (2, 0), (10, 2)],
    ![(5, 1), (3, 0), (11, 2)],
    ![(6, 1), (4, 0), (12, 2)],
    ![(0, 1), (5, 0), (13, 2)],
    ![(13, 1), (8, 0), (0, 2)],
    ![(7, 1), (9, 0), (1, 2)],
    ![(8, 1), (10, 0), (2, 2)],
    ![(9, 1), (11, 0), (3, 2)],
    ![(10, 1), (12, 0), (4, 2)],
    ![(11, 1), (13, 0), (5, 2)],
    ![(12, 1), (7, 0), (6, 2)]]

/-- The other end of a border of the drum. -/
def drumEdge : Perm (Fin 14 × Fin 3) := glue drumTable (by decide +kernel)

/-- Three countries meet at every corner, two countries have `7` borders, all others have `4`, and
`V - E + F = 2`. -/
structure TwoLarge {D : Type*} [Fintype D] [DecidableEq D] (σ α : Perm D) : Prop where
  map : IsMap σ α
  ball : HasGenus σ α 0
  corner : ∀ x, len σ (cyc σ x) = 3
  border : ∀ x, len (σ * α) (cyc (σ * α) x) = 4 ∨ len (σ * α) (cyc (σ * α) x) = 7
  large : many (σ * α) 7 = 2

theorem drum : TwoLarge (next 14 3) drumEdge := by
  have m : IsMap (next 14 3) drumEdge := table_map drumTable (by decide +kernel) (by decide +kernel)
    ![0, 1, 2, 3, 3, 2, 1, 1, 2, 3, 4, 4, 3, 2] (by decide +kernel)
  let f := next 14 3 * drumEdge
  have a : ∀ x, f x ≠ x := by decide +kernel
  have b : ∀ x, (f ^ 4) x = x ∧ (f ^ 2) x ≠ x ∧ (f ^ 7) x ≠ x ∨ (f ^ 7) x = x ∧ (f ^ 4) x ≠ x := by
    decide +kernel
  have c (x) : (len f (cyc f x) = 4 ↔ (f ^ 4) x = x) ∧ (len f (cyc f x) = 7 ↔ (f ^ 7) x = x) := by
    rcases b x with ⟨h, k, l⟩ | ⟨h, k⟩
    · have := len_four h k; simp [this, h, l]
    · have := len_seven h (a x); simp [this, h, k]
  have border (x) : len f (cyc f x) = 4 ∨ len f (cyc f x) = 7 := by
    rcases b x with h | h
    · exact .inl ((c x).1.mpr h.1)
    · exact .inr ((c x).2.mpr h.1)
  have corner (x) : len (next 14 3) (cyc _ x) = 3 :=
    len_three (by revert x; decide) (by revert x; decide)
  have s7 : many f 7 * 7 = 14 := by
    rw [← many_mul, Nat.card_congr (Equiv.subtypeEquivRight fun x => (c x).2),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  have s4 : many f 4 * 4 = 28 := by
    rw [← many_mul, Nat.card_congr (Equiv.subtypeEquivRight fun x => (c x).1),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  have F := two_kinds f 4 7 (by decide) border
  have V := all_mul _ 3 corner
  have E := borders m
  simp only [Fintype.card_prod, Fintype.card_fin] at V E
  refine ⟨m, ?_, corner, border, ?_⟩
  · change ((z (next 14 3) : ℤ) - z drumEdge + z f) = _
    rw [F]; push_cast; omega
  · change many f 7 = 2
    omega

/-- Drill `dev.geo.motions.solids.three-pentagons/two-large-countries`. On a ball where three countries
meet at every corner, two countries have `7` borders and all others `4`, exactly `7` countries have `4`
borders. Then there are `14` corners, `21` borders and `9` countries. The drum with `7` fields around
its side is such a division. -/
theorem two_large_countries :
    (∀ (D : Type*) [Fintype D] [DecidableEq D] (σ α : Perm D), TwoLarge σ α →
      many (σ * α) 4 = 7 ∧ (z σ = 14 ∧ z α = 21 ∧ z (σ * α) = 9)) ∧
    (∀ x V E F : ℤ, V - E + F = 2 → F = x + 2 → 2 * E = 4 * x + 14 → 3 * V = 2 * E →
      6 = 3 * V - 3 * E + 3 * F ∧ 3 * V - 3 * E + 3 * F = 3 * F - E ∧ 3 * F - E = x - 1 ∧ x = 7) ∧
    TwoLarge (next 14 3) drumEdge := by
  refine ⟨fun D _ _ σ α s => ?_, fun x V E F h1 h2 h3 h4 => ⟨by omega, by omega, by omega, by omega⟩,
    drum⟩
  have a := all_mul σ 3 s.corner
  have b := borders s.map
  have f := two_kinds (σ * α) 4 7 (by decide) s.border
  have g := s.large
  have h := s.ball
  have i4 := many_mul (σ * α) 4
  have i7 := many_mul (σ * α) 7
  have split : Nat.card {x // len (σ * α) (cyc (σ * α) x) = 4} +
      Nat.card {x // len (σ * α) (cyc (σ * α) x) = 7} = Fintype.card D := by
    have := two_values (fun _ : D => (1 : ℝ)) (fun x => len (σ * α) (cyc (σ * α) x) = 4)
      (fun x => len (σ * α) (cyc (σ * α) x) = 7) 1 1 fun x => by
        rcases s.border x with h | h <;> simp [h]
    rw [finsum_eq_sum_of_fintype, sum_const, card_univ, nsmul_eq_mul] at this
    simp only [mul_one] at this
    exact_mod_cast this.symm
  unfold HasGenus at h
  push_cast at h
  omega

/-! ### Building -/

/-- Space with its distance. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The number `1` or `-1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

/-- The corners `(±1, ±1, ±1)` of the cube. -/
def cubeCorner (b : Fin 3 → Bool) : Space := !₂[sgn (b 0), sgn (b 1), sgn (b 2)]

/-- The corners of the cube whose coordinates have the product `1`. -/
def tetraCorners : Set Space := {x | (∃ b, x = cubeCorner b) ∧ x 0 * x 1 * x 2 = 1}

/-- The centre of the face of the cube on which the coordinate `i` is `1` (for `true`) or `-1`: the
mean of its four corners. -/
def faceCentre (i : Fin 3) (s : Bool) : Space :=
  (1 / 4 : ℝ) • ∑ b : Fin 3 → Bool with b i = s, cubeCorner b

theorem faceCentre_eq (i : Fin 3) (s : Bool) :
    faceCentre i s = !₂[if i = 0 then sgn s else 0, if i = 1 then sgn s else 0,
      if i = 2 then sgn s else 0] := by
  have sets : ∀ (i : Fin 3) (s : Bool), ({b : Fin 3 → Bool | b i = s} : Finset _) =
      if i = 0 then {![s, true, true], ![s, true, false], ![s, false, true], ![s, false, false]}
      else if i = 1 then
        {![true, s, true], ![true, s, false], ![false, s, true], ![false, s, false]}
      else {![true, true, s], ![true, false, s], ![false, true, s], ![false, false, s]} := by
    decide
  rw [faceCentre, sets]
  fin_cases i <;> cases s <;> ext j <;> fin_cases j <;>
    simp [cubeCorner, sgn, sum_insert, Finset.sum_singleton, funext_iff, Fin.forall_fin_succ] <;>
    norm_num

theorem dist_sq (x y : Space) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

/-- Drill `dev.geo.motions.solids.three-pentagons/inside-the-cube`. The corners of the cube with the
product `1` are four points, and any two of them have the distance with the square `8`. The centres of
two faces of the cube with a common corner (and so with a common edge) have the distance with the square
`2`; those of opposite faces have the distance with the square `4`. The corners and centres named in the
explanation are among them. -/
theorem inside_the_cube :
    (∀ x ∈ tetraCorners, ∀ y ∈ tetraCorners, x ≠ y → dist x y ^ 2 = 8) ∧
    (∀ i j s t, (i, s) ≠ (j, t) → (∃ b : Fin 3 → Bool, b i = s ∧ b j = t) →
      dist (faceCentre i s) (faceCentre j t) ^ 2 = 2) ∧
    (tetraCorners = {!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]} ∧
      tetraCorners.ncard = 4) ∧
    (∀ i s t, s ≠ t → dist (faceCentre i s) (faceCentre i t) ^ 2 = 4) ∧
    faceCentre 0 true = !₂[1, 0, 0] ∧ faceCentre 1 true = !₂[0, 1, 0] := by
  have T : tetraCorners = {!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]} := by
    ext x
    simp only [tetraCorners, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨b, rfl⟩, h⟩
      rcases h0 : b 0 <;> rcases h1 : b 1 <;> rcases h2 : b 2 <;>
        simp [cubeCorner, sgn, h0, h1, h2] at h ⊢ <;> norm_num at h
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨![true, true, true], by simp [cubeCorner, sgn]⟩, by simp⟩
      · exact ⟨⟨![true, false, false], by simp [cubeCorner, sgn]⟩, by simp⟩
      · exact ⟨⟨![false, true, false], by simp [cubeCorner, sgn]⟩, by simp⟩
      · exact ⟨⟨![false, false, true], by simp [cubeCorner, sgn]⟩, by simp⟩
  have D : ∀ x ∈ tetraCorners, ∀ y ∈ tetraCorners, x ≠ y → dist x y ^ 2 = 8 := by
    rw [T]
    rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) h <;>
      first | exact absurd rfl h | (rw [dist_sq]; simp; norm_num)
  refine ⟨D, ?_, ⟨T, ?_⟩, ?_, ?_, ?_⟩
  · rintro i j s t ne ⟨b, hi, hj⟩
    have ij : i ≠ j := by rintro rfl; exact ne (by rw [← hi, hj])
    have a := sgn_sq s
    have c := sgn_sq t
    rw [dist_sq, faceCentre_eq, faceCentre_eq]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | (simp; nlinarith)
  · let v : Fin 4 → Space := ![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]]
    have r : tetraCorners = Set.range v := by
      rw [T]; ext x; simp [v]; tauto
    have inj : Function.Injective v := by
      intro i j h
      have h0 := congrArg (fun x : Space => x 0) h
      have h1 := congrArg (fun x : Space => x 1) h
      revert h0 h1
      fin_cases i <;> fin_cases j <;> simp [v] <;> norm_num
    rw [r, ← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ]
    simp
  · intro i s t st
    rw [dist_sq, faceCentre_eq, faceCentre_eq]
    fin_cases i <;> cases s <;> cases t <;>
      first | exact absurd rfl st | (simp [sgn]; norm_num)
  · rw [faceCentre_eq]; simp [sgn]
  · rw [faceCentre_eq]; simp [sgn]

/-! ### The centres of the faces -/

/-- The new surface has a corner for each old country, and a border for each old border, which joins the
countries on its two sides. A turn at a new corner is a walk around an old country. -/
theorem centres_map {D : Type*} [Fintype D] [DecidableEq D] {σ α : Perm D} (m : IsMap σ α) :
    IsMap (σ * α) α ∧ σ * α * α = σ := by
  have s : σ * α * α = σ := by rw [mul_assoc, ← pow_two, m.sq, mul_one]
  refine ⟨⟨m.nonempty, m.sq, m.free, fun x y => ?_⟩, s⟩
  induction m.conn x y with
  | refl => exact .refl
  | tail _ h ih =>
    rename_i b c _
    rcases h with h | h
    · refine (ih.tail (.inr rfl)).tail (.inl ?_)
      rw [← Perm.mul_apply, s, h]
    · exact ih.tail (.inr h)

local notation "φ" => Real.goldenRatio

/-- The number `a + b φ`, where `φ` is the golden ratio. -/
def val (a : ℤ × ℤ) : ℝ := a.1 + a.2 * φ

/-- The product of such numbers, with `φ² = φ + 1`. -/
def times (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1 + a.2 * b.2)

theorem val_times (a b : ℤ × ℤ) : val (times a b) = val a * val b := by
  simp only [val, times]
  push_cast
  linear_combination (-(a.2 : ℝ) * b.2) * Real.goldenRatio_sq

theorem val_add (a b : ℤ × ℤ) : val (a + b) = val a + val b := by
  simp only [val, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem val_sub (a b : ℤ × ℤ) : val (a - b) = val a - val b := by
  simp only [val, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem val_injective : Function.Injective val := by
  intro a b h
  have e : ((a.2 - b.2 : ℤ) : ℝ) * φ = ((b.1 - a.1 : ℤ) : ℝ) := by
    simp only [val] at h; push_cast; linarith
  have z : a.2 - b.2 = 0 := by
    by_contra n
    exact (Real.goldenRatio_irrational.intCast_mul n).ne_int _ e
  rw [z] at e
  have z' : b.1 - a.1 = 0 := by
    have : ((b.1 - a.1 : ℤ) : ℝ) = 0 := by rw [← e]; simp
    exact_mod_cast this
  ext <;> omega

/-- The twelve corners `(0, ±1, ±φ)`, `(±1, ±φ, 0)`, `(±φ, 0, ±1)` of the icosahedron. The pair
`(a, b)` stands for `a + b φ`. -/
def icoTable : Fin 12 → Fin 3 → ℤ × ℤ :=
  ![![(0, 0), (1, 0), (0, 1)], ![(1, 0), (0, 1), (0, 0)], ![(0, 1), (0, 0), (1, 0)],
    ![(0, 0), (1, 0), (0, -1)], ![(1, 0), (0, -1), (0, 0)], ![(0, -1), (0, 0), (1, 0)],
    ![(0, 0), (-1, 0), (0, 1)], ![(-1, 0), (0, 1), (0, 0)], ![(0, 1), (0, 0), (-1, 0)],
    ![(0, 0), (-1, 0), (0, -1)], ![(-1, 0), (0, -1), (0, 0)], ![(0, -1), (0, 0), (-1, 0)]]

/-- The twenty triangles. -/
def icoFace : Fin 20 → Fin 3 → Fin 12 :=
  ![![0, 1, 2], ![0, 1, 7], ![0, 2, 6], ![0, 5, 6], ![0, 5, 7], ![1, 2, 8], ![1, 3, 7],
    ![1, 3, 8], ![2, 4, 6], ![2, 4, 8], ![3, 7, 11], ![3, 8, 9], ![3, 9, 11], ![4, 6, 10],
    ![4, 8, 9], ![4, 9, 10], ![5, 6, 10], ![5, 7, 11], ![5, 10, 11], ![9, 10, 11]]

/-- The five triangles around each corner, in their order. -/
def icoRing : Fin 12 → Fin 5 → Fin 20 :=
  ![![0, 1, 4, 3, 2], ![0, 1, 6, 7, 5], ![0, 2, 8, 9, 5], ![6, 7, 11, 12, 10],
    ![8, 9, 14, 15, 13], ![3, 4, 17, 18, 16], ![2, 3, 16, 13, 8], ![1, 4, 17, 10, 6],
    ![5, 7, 11, 14, 9], ![11, 12, 19, 15, 14], ![13, 15, 19, 18, 16], ![10, 12, 19, 18, 17]]

/-- A corner of the icosahedron in space. -/
def icoCorner (v : Fin 12) : Space := !₂[val (icoTable v 0), val (icoTable v 1), val (icoTable v 2)]

/-- The centre of a triangle: the mean of its corners. -/
def icoCentre (f : Fin 20) : Space :=
  (1 / 3 : ℝ) • (icoCorner (icoFace f 0) + icoCorner (icoFace f 1) + icoCorner (icoFace f 2))

/-- Three times the centre, in whole numbers and `φ`. -/
def triple (f : Fin 20) (i : Fin 3) : ℤ × ℤ :=
  icoTable (icoFace f 0) i + icoTable (icoFace f 1) i + icoTable (icoFace f 2) i

theorem icoCentre_apply (f : Fin 20) (i : Fin 3) : icoCentre f i = 1 / 3 * val (triple f i) := by
  fin_cases i <;> simp [icoCentre, icoCorner, triple, val_add] <;> ring

/-- The square of a distance in whole numbers and `φ`. -/
def square (a b : Fin 3 → ℤ × ℤ) : ℤ × ℤ :=
  times (a 0 - b 0) (a 0 - b 0) + times (a 1 - b 1) (a 1 - b 1) + times (a 2 - b 2) (a 2 - b 2)

theorem dist_corner (v w : Fin 12) :
    dist (icoCorner v) (icoCorner w) ^ 2 = val (square (icoTable v) (icoTable w)) := by
  rw [dist_sq]
  simp only [icoCorner, square, val_add, val_times, val_sub]
  simp; ring

theorem dist_centre (f g : Fin 20) :
    dist (icoCentre f) (icoCentre g) ^ 2 = 1 / 9 * val (square (triple f) (triple g)) := by
  rw [dist_sq]
  simp only [icoCentre_apply, square, val_add, val_times, val_sub]
  ring

theorem near_iff (v w : Fin 12) :
    dist (icoCorner v) (icoCorner w) = 2 ↔ square (icoTable v) (icoTable w) = (4, 0) := by
  rw [← val_injective.eq_iff, ← dist_corner, show val (4, 0) = 2 ^ 2 by norm_num [val]]
  exact (sq_eq_sq₀ dist_nonneg (by norm_num)).symm

/-- Drill `dev.geo.motions.solids.three-pentagons/centres-of-faces`. For every closed surface: if all
countries have `p` corners and `q` countries meet at every corner, then the surface of the centres has
countries with `q` corners, and `p` of them meet at each corner. For triangles, `5` at each corner, this
gives pentagons, `3` at each corner, and none of the three other options. In coordinates: the twelve
corners of the icosahedron have exactly the listed twenty triples of points with all distances `2`; the
centres of the five triangles at a corner `v` have equal sides, equal diagonals (`φ` times as long as the
sides) and lie in one plane at a right angle to `v`, so they form a regular pentagon; and each centre
lies on exactly three of these pentagons. -/
theorem centres_of_faces :
    (∀ (D : Type*) [Fintype D] [DecidableEq D] (σ α : Perm D) (p q : ℕ), IsMap σ α →
      (∀ x, len (σ * α) (cyc (σ * α) x) = p) → (∀ x, len σ (cyc σ x) = q) →
      IsMap (σ * α) α ∧ (∀ x, len (σ * α * α) (cyc (σ * α * α) x) = q) ∧
        (∀ x, len (σ * α) (cyc (σ * α) x) = p) ∧
        z (σ * α * α) = z σ) ∧
    (∀ (D : Type*) [Fintype D] [DecidableEq D] (σ α : Perm D), IsMap σ α →
      (∀ x, len (σ * α) (cyc (σ * α) x) = 3) → (∀ x, len σ (cyc σ x) = 5) →
      ∀ p q : ℕ, (∀ x, len (σ * α * α) (cyc (σ * α * α) x) = p) →
        (∀ x, len (σ * α) (cyc (σ * α) x) = q) →
        (p, q) = (5, 3) ∧ (p, q) ≠ (3, 5) ∧ (p, q) ≠ (3, 3) ∧ (p, q) ≠ (5, 5)) ∧
    (∀ a b c : Fin 12, a < b → b < c →
      (dist (icoCorner a) (icoCorner b) = 2 ∧ dist (icoCorner a) (icoCorner c) = 2 ∧
        dist (icoCorner b) (icoCorner c) = 2 ↔ ∃ f, icoFace f = ![a, b, c])) ∧
    (∀ v f, (∃ i, icoFace f i = v) ↔ ∃ k, icoRing v k = f) ∧
    (∀ v, Function.Injective (icoRing v)) ∧
    (∃ s : ℝ, 0 < s ∧ ∀ v k,
      dist (icoCentre (icoRing v k)) (icoCentre (icoRing v (k + 1))) = s ∧
      dist (icoCentre (icoRing v k)) (icoCentre (icoRing v (k + 2))) = φ * s) ∧
    (∃ t : ℝ, ∀ v k, icoCentre (icoRing v k) 0 * icoCorner v 0 +
      icoCentre (icoRing v k) 1 * icoCorner v 1 + icoCentre (icoRing v k) 2 * icoCorner v 2 = t) ∧
    (∀ f, #{v | ∃ k, icoRing v k = f} = 3) := by
  refine ⟨fun D _ _ σ α p q m h k => ?_, fun D _ _ σ α m h k p q hp hq => ?_, fun a b c ab bc => ?_,
    by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel⟩
  · obtain ⟨n, s⟩ := centres_map m
    rw [s]
    exact ⟨n, k, h, rfl⟩
  · obtain ⟨x⟩ := m.nonempty
    rw [(centres_map m).2] at hp
    obtain rfl : 5 = p := (k x).symm.trans (hp x)
    obtain rfl : 3 = q := (h x).symm.trans (hq x)
    decide
  · rw [near_iff, near_iff, near_iff]
    revert a b c
    decide +kernel
  · have one : ∀ v k, square (triple (icoRing v k)) (triple (icoRing v (k + 1))) = (4, 4) := by
      decide +kernel
    have two : ∀ v k, square (triple (icoRing v k)) (triple (icoRing v (k + 2))) =
        times (0, 1) (times (0, 1) (4, 4)) := by
      decide +kernel
    have g := Real.goldenRatio_pos
    have pos : 0 < 1 / 9 * val (4, 4) := by simp only [val]; push_cast; linarith
    refine ⟨√(1 / 9 * val (4, 4)), Real.sqrt_pos.mpr pos, fun v k => ⟨?_, ?_⟩⟩
    · rw [← one v k, ← dist_centre, Real.sqrt_sq dist_nonneg]
    · rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt pos.le, dist_centre, two,
        val_times, val_times]
      simp only [show val (0, 1) = φ by simp [val]]
      ring
  · have flat : ∀ v k, times (triple (icoRing v k) 0) (icoTable v 0) +
        times (triple (icoRing v k) 1) (icoTable v 1) +
        times (triple (icoRing v k) 2) (icoTable v 2) = (2, 3) := by
      decide +kernel
    refine ⟨1 / 3 * val (2, 3), fun v k => ?_⟩
    rw [← flat v k]
    simp only [icoCentre_apply, val_add, val_times, icoCorner]
    simp; ring

/-! ### The pyramid -/

section Pyramid
open EuclideanGeometry

/-- Three distances determine an angle. -/
theorem sss {X Y Z X' Y' Z' : Space} (h1 : dist X Y = dist X' Y') (h2 : dist Z Y = dist Z' Y')
    (h3 : dist X Z = dist X' Z') : ∠ X Y Z = ∠ X' Y' Z' := by
  simp only [dist_eq_norm] at h1 h2 h3
  have e (x y z : Space) : x - z = (x - y) - (z - y) := by abel
  rw [e X Y Z, e X' Y' Z'] at h3
  simp only [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub,
    real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two, h1, h2, h3]

/-- The three side lengths of the triangle `S X Y`. -/
def sides (S X Y : Space) : Multiset ℝ := {dist S X, dist S Y, dist X Y}

/-- A pyramid with the top `S` over the square `A B C D`. Its four triangles are equal: they have the
same three side lengths, in whatever order. -/
structure SquarePyramid (A B C D S : Space) : Prop where
  proper : A ≠ B
  parallel : C - D = B - A
  equal : dist A B = dist A D
  right : ∠ D A B = Real.pi / 2
  triangles : sides S A B = sides S B C ∧ sides S B C = sides S C D ∧ sides S C D = sides S D A

theorem pyramid_shape {A B C D S : Space} (p : SquarePyramid A B C D S) :
    (dist B C = dist A B ∧ dist C D = dist A B ∧ dist D A = dist A B ∧ dist A C = dist D B) ∧
    dist S B = dist S A ∧ dist S C = dist S A ∧ dist S D = dist S A := by
  obtain ⟨_, par, eq, right, t1, t2, _⟩ := p
  have perp : inner ℝ (D - A) (B - A) = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr right
  set u := B - A with hu
  set w := D - A with hw
  set h := S - A with hh
  have eB : B = A + u := by rw [hu]; abel
  have eD : D = A + w := by rw [hw]; abel
  have eC : C = A + u + w := by rw [← par, hw]; abel
  have eS : S = A + h := by rw [hh]; abel
  have n : ‖u‖ = ‖w‖ := by
    rw [dist_comm A B, dist_comm A D, dist_eq_norm, dist_eq_norm] at eq; exact eq
  have AB : dist A B = ‖u‖ := by rw [dist_comm, dist_eq_norm]
  have BC : dist B C = ‖u‖ := by
    rw [dist_comm, dist_eq_norm, n]; congr 1; rw [eB, eC]; abel
  have CD : dist C D = ‖u‖ := by rw [dist_eq_norm, par]
  have DA : dist D A = ‖u‖ := by rw [dist_eq_norm, n]
  have SA : dist S A = ‖h‖ := dist_eq_norm _ _
  clear_value u w h
  have diag : dist A C = dist D B := by
    have a : dist A C = ‖u + w‖ := by
      rw [dist_comm, dist_eq_norm]; congr 1; rw [eC]; abel
    have b : dist D B = ‖w - u‖ := by
      rw [dist_eq_norm]; congr 1; rw [eB, eD]; abel
    rw [a, b, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, norm_sub_sq_real,
      real_inner_comm, perp]
    ring
  have ac : dist S A = dist S C := by
    have : dist S A ::ₘ dist S B ::ₘ {‖u‖} = dist S C ::ₘ dist S B ::ₘ {‖u‖} := by
      rw [Multiset.cons_swap (dist S C)]
      rw [sides, sides, AB, BC] at t1
      exact t1
    exact (Multiset.cons_inj_left _).mp this
  have bd : dist S B = dist S D := by
    have : dist S B ::ₘ dist S C ::ₘ {‖u‖} = dist S D ::ₘ dist S C ::ₘ {‖u‖} := by
      rw [Multiset.cons_swap (dist S D)]
      rw [sides, sides, CD, BC] at t2
      exact t2
    exact (Multiset.cons_inj_left _).mp this
  have SB : dist S B = ‖h - u‖ := by rw [dist_eq_norm]; congr 1; rw [eB, eS]; abel
  have SD : dist S D = ‖h - w‖ := by rw [dist_eq_norm]; congr 1; rw [eD, eS]; abel
  have SC : dist S C = ‖h - (u + w)‖ := by rw [dist_eq_norm]; congr 1; rw [eC, eS]; abel
  have e1 : ‖h‖ ^ 2 = ‖h - (u + w)‖ ^ 2 := by rw [← SA, ← SC, ac]
  have e2 : ‖h - u‖ ^ 2 = ‖h - w‖ ^ 2 := by rw [← SB, ← SD, bd]
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, real_inner_comm w u, perp, n] at e1
  rw [norm_sub_sq_real, norm_sub_sq_real, n] at e2
  have ab : dist S B = dist S A := by
    rw [SA, SB, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, n]
    linarith
  exact ⟨⟨by rw [AB, BC], by rw [AB, CD], by rw [AB, DA], diag⟩, ab, ac.symm, bd ▸ ab⟩

/-- An angle in degrees. -/
def dang (X Y Z : Space) : ℝ := deg (∠ X Y Z)

theorem pyramid_angles {A B C D S : Space} (p : SquarePyramid A B C D S)
    (top : dang A S B + dang B S C + dang C S D + dang D S A = 200) :
    (dang A S B = 50 ∧ dang B S C = 50 ∧ dang C S D = 50 ∧ dang D S A = 50) ∧
    (dang S A B = 65 ∧ dang S B A = 65 ∧ dang S B C = 65 ∧ dang S C B = 65 ∧
      dang S C D = 65 ∧ dang S D C = 65 ∧ dang S D A = 65 ∧ dang S A D = 65) ∧
    dang D A B = 90 ∧ dang A B C = 90 ∧ dang B C D = 90 ∧ dang C D A = 90 := by
  obtain ⟨⟨bc, cd, da, diag⟩, sb, sc, sd⟩ := pyramid_shape p
  have cb := (dist_comm C B).trans bc
  have dc := (dist_comm D C).trans cd
  have ad := (dist_comm A D).trans da
  have ba := dist_comm B A
  have bs := (dist_comm B S).trans sb
  have cs := (dist_comm C S).trans sc
  have ds := (dist_comm D S).trans sd
  have as := dist_comm A S
  have ca := (dist_comm C A).trans diag
  have bd := dist_comm B D
  have t1 : ∠ B S C = ∠ A S B := sss (by rw [bs, as]) (by rw [cs, bs]) bc
  have t2 : ∠ C S D = ∠ A S B := sss (by rw [cs, as]) (by rw [ds, bs]) cd
  have t3 : ∠ D S A = ∠ A S B := sss (by rw [ds, as]) (by rw [as, bs]) da
  have b0 : ∠ S B A = ∠ S A B := sss sb (by rw [ba]) (by rw [sb])
  have b1 : ∠ S B C = ∠ S A B := sss sb (by rw [cb, ba]) (by rw [sc, sb])
  have b2 : ∠ S C B = ∠ S A B := sss sc (by rw [bc, ba]) rfl
  have b3 : ∠ S C D = ∠ S A B := sss sc (by rw [dc, ba]) (by rw [sd, sb])
  have b4 : ∠ S D C = ∠ S A B := sss sd (by rw [cd, ba]) (by rw [sc, sb])
  have b5 : ∠ S D A = ∠ S A B := sss sd (by rw [ad, ba]) (by rw [sb])
  have b6 : ∠ S A D = ∠ S A B := sss rfl (by rw [da, ba]) (by rw [sd, sb])
  have r1 : ∠ A B C = ∠ D A B := sss da.symm (by rw [cb, ba]) diag
  have r2 : ∠ B C D = ∠ D A B := sss (by rw [bc, da]) (by rw [dc, ba]) bd
  have r3 : ∠ C D A = ∠ D A B := sss (by rw [cd, da]) (by rw [ad, ba]) ca
  have sum := angle_add_angle_add_angle_eq_pi S p.proper.symm
  rw [angle_comm A B S, b0, angle_comm B S A] at sum
  have right := p.right
  have pi := Real.pi_pos
  simp only [dang, t1, t2, t3, b0, b1, b2, b3, b4, b5, b6, r1, r2, r3, right] at top ⊢
  have one : deg (∠ A S B) = 50 := by linarith
  have half : deg (Real.pi / 2) = 90 := by simp only [deg]; field_simp; norm_num
  have two : deg (∠ S A B) = 65 := by
    have : deg (∠ A S B) + 2 * deg (∠ S A B) = 180 := by
      simp only [deg]
      field_simp
      linarith
    linarith
  exact ⟨⟨one, one, one, one⟩, ⟨two, two, two, two, two, two, two, two⟩, half, half, half, half⟩

/-- A pyramid with `50°` at the top in each triangle. Half a side of the square is `1`. -/
theorem pyramid_exists : ∃ A B C D S : Space, SquarePyramid A B C D S ∧
    dang A S B + dang B S C + dang C S D + dang D S A = 200 := by
  have pi := Real.pi_pos
  set s := Real.sin (5 * Real.pi / 36) with hs
  have s0 : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have s1 : 2 * s ^ 2 < 1 := by
    have : s < Real.sin (Real.pi / 4) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_pi_div_four] at this
    have q : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have pos : 0 ≤ 1 / s ^ 2 - 2 := by
    rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  set h := √(1 / s ^ 2 - 2) with hh
  have hsq : h ^ 2 = 1 / s ^ 2 - 2 := Real.sq_sqrt pos
  let A : Space := !₂[1, 1, 0]
  let B : Space := !₂[-1, 1, 0]
  let C : Space := !₂[-1, -1, 0]
  let D : Space := !₂[1, -1, 0]
  let S : Space := !₂[0, 0, h]
  have d (X Y : Space) (r : ℝ) (e : dist X Y ^ 2 = r) : dist X Y = √r := by
    rw [← e, Real.sqrt_sq dist_nonneg]
  have SA : dist S A = √(1 / s ^ 2) := d _ _ _ (by rw [dist_sq]; simp [S, A, hsq]; ring)
  have SB : dist S B = √(1 / s ^ 2) := d _ _ _ (by rw [dist_sq]; simp [S, B, hsq]; ring)
  have SC : dist S C = √(1 / s ^ 2) := d _ _ _ (by rw [dist_sq]; simp [S, C, hsq]; ring)
  have SD : dist S D = √(1 / s ^ 2) := d _ _ _ (by rw [dist_sq]; simp [S, D, hsq]; ring)
  have AB : dist A B = √4 := d _ _ _ (by rw [dist_sq]; simp [A, B]; norm_num)
  have BC : dist B C = √4 := d _ _ _ (by rw [dist_sq]; simp [B, C]; norm_num)
  have CD : dist C D = √4 := d _ _ _ (by rw [dist_sq]; simp [C, D]; norm_num)
  have DA : dist D A = √4 := d _ _ _ (by rw [dist_sq]; simp [D, A]; norm_num)
  have angle : ∠ A S B = 5 * Real.pi / 18 := by
    have inn : inner ℝ (A - S) (B - S) = h ^ 2 := by
      simp [A, B, S, PiLp.inner_apply, Fin.sum_univ_three]; ring
    have na : ‖A - S‖ = √(1 / s ^ 2) := by rw [← dist_eq_norm, dist_comm, SA]
    have nb : ‖B - S‖ = √(1 / s ^ 2) := by rw [← dist_eq_norm, dist_comm, SB]
    have c : h ^ 2 / (1 / s ^ 2) = Real.cos (5 * Real.pi / 18) := by
      rw [show 5 * Real.pi / 18 = 2 * (5 * Real.pi / 36) by ring, Real.cos_two_mul,
        Real.cos_sq', ← hs, hsq]
      field_simp; ring
    rw [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub, vsub_eq_sub, inn, na, nb,
      Real.mul_self_sqrt (by positivity), c, Real.arccos_cos (by positivity) (by linarith)]
  have AS := (dist_comm A S).trans SA
  have BS := (dist_comm B S).trans SB
  have CS := (dist_comm C S).trans SC
  have DS := (dist_comm D S).trans SD
  have t1 : ∠ B S C = ∠ A S B := sss (by rw [BS, AS]) (by rw [CS, BS]) (by rw [BC, AB])
  have t2 : ∠ C S D = ∠ A S B := sss (by rw [CS, AS]) (by rw [DS, BS]) (by rw [CD, AB])
  have t3 : ∠ D S A = ∠ A S B := sss (by rw [DS, AS]) (by rw [AS, BS]) (by rw [DA, AB])
  refine ⟨A, B, C, D, S, ⟨?_, ?_, by rw [AB, dist_comm, DA], ?_, ?_⟩, ?_⟩
  · intro e
    have := congrArg (fun x : Space => x 0) e
    simp [A, B] at this
    norm_num at this
  · ext i; fin_cases i <;> simp [A, B, C, D]
  · rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [A, B, D, PiLp.inner_apply, Fin.sum_univ_three]
  · simp only [sides, SA, SB, SC, SD, AB, BC, CD, DA, and_self]
  · simp only [dang, t1, t2, t3, angle, deg]
    field_simp
    norm_num

/-- Drill `dev.geo.motions.solids.three-pentagons/pyramid`. In every pyramid over a square whose four
triangles are equal and whose angles at the top add up to `200°`, the gap at each corner of the square
is `140°`. The gap at the top is `160°`, and all five gaps together are `720°`, here without Euler's
formula; each triangle has the angles `50°`, `65°`, `65°`. Such pyramids exist. -/
theorem pyramid :
    (∀ A B C D S : Space, SquarePyramid A B C D S →
      dang A S B + dang B S C + dang C S D + dang D S A = 200 →
      (360 - (dang D A B + dang S A B + dang S A D) = 140 ∧
        360 - (dang A B C + dang S B C + dang S B A) = 140 ∧
        360 - (dang B C D + dang S C D + dang S C B) = 140 ∧
        360 - (dang C D A + dang S D A + dang S D C) = 140) ∧
      360 - (dang A S B + dang B S C + dang C S D + dang D S A) = 160 ∧
      (160 + 4 * 140 = 720) ∧
      (dang A S B = 50 ∧ dang B S C = 50 ∧ dang C S D = 50 ∧ dang D S A = 50) ∧
      (dang S A B = 65 ∧ dang S B A = 65 ∧ dang S B C = 65 ∧ dang S C B = 65 ∧
        dang S C D = 65 ∧ dang S D C = 65 ∧ dang S D A = 65 ∧ dang S A D = 65) ∧
      dang D A B = 90 ∧ dang A B C = 90 ∧ dang B C D = 90 ∧ dang C D A = 90) ∧
    ∃ A B C D S : Space, SquarePyramid A B C D S ∧
      dang A S B + dang B S C + dang C S D + dang D S A = 200 := by
  refine ⟨fun A B C D S p top => ?_, pyramid_exists⟩
  have h := pyramid_angles p top
  obtain ⟨t, ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, r1, r2, r3, r4⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by rw [top]; norm_num, by norm_num, t,
    ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, r1, r2, r3, r4⟩ <;> linarith

end Pyramid

/-! ### A box on a box -/

/-- The body is cut along the planes of its faces into blocks. The large box consists of the nine
blocks `(i, j, 0)` with `i, j ≤ 2`, and the small one is the block `(1, 1, 1)`. -/
def inBody (i j k : ℤ) : Prop := (0 ≤ i ∧ i ≤ 2 ∧ 0 ≤ j ∧ j ≤ 2 ∧ k = 0) ∨ (i = 1 ∧ j = 1 ∧ k = 1)

instance (i j k : ℤ) : Decidable (inBody i j k) := by unfold inBody; infer_instance

/-- The points where the cutting planes meet. -/
abbrev Node := Fin 4 × Fin 4 × Fin 3

/-- The first block on the one side, or on the other side, of a plane. -/
def beside (p : ℤ) (s : Bool) : ℤ := if s then p else p - 1

/-- The neighbour in the one direction or the other. -/
def nextTo (p : ℤ) (s : Bool) : ℤ := if s then p + 1 else p - 1

/-- At a node there are twelve quarters of planes: `c` says which coordinate is constant on it, and
`s, t` the directions in the two others. It is a rectangle of the surface if exactly one of the blocks
on its two sides belongs to the body. -/
def onSurface (p : Node) : Fin 3 × Bool × Bool → Prop
  | (0, s, t) => Xor (inBody (p.1 - 1) (beside p.2.1 s) (beside p.2.2 t))
      (inBody p.1 (beside p.2.1 s) (beside p.2.2 t))
  | (1, s, t) => Xor (inBody (beside p.1 s) (p.2.1 - 1) (beside p.2.2 t))
      (inBody (beside p.1 s) p.2.1 (beside p.2.2 t))
  | (2, s, t) => Xor (inBody (beside p.1 s) (beside p.2.1 t) (p.2.2 - 1))
      (inBody (beside p.1 s) (beside p.2.1 t) p.2.2)

instance (p : Node) : DecidablePred (onSurface p)
  | (0, _, _) => inferInstanceAs (Decidable (Xor _ _))
  | (1, _, _) => inferInstanceAs (Decidable (Xor _ _))
  | (2, _, _) => inferInstanceAs (Decidable (Xor _ _))

section Box
variable (X Y Z : ℤ → ℝ)

/-- The point with the numbers `i, j, k`. -/
def spot (i j k : ℤ) : Space := !₂[X i, Y j, Z k]

/-- The angle of such a rectangle at the node `p`, in degrees. -/
def quarterAngle (p : Node) : Fin 3 × Bool × Bool → ℝ
  | (0, s, t) => dang (spot X Y Z p.1 (nextTo p.2.1 s) p.2.2) (spot X Y Z p.1 p.2.1 p.2.2)
      (spot X Y Z p.1 p.2.1 (nextTo p.2.2 t))
  | (1, s, t) => dang (spot X Y Z (nextTo p.1 s) p.2.1 p.2.2) (spot X Y Z p.1 p.2.1 p.2.2)
      (spot X Y Z p.1 p.2.1 (nextTo p.2.2 t))
  | (2, s, t) => dang (spot X Y Z (nextTo p.1 s) p.2.1 p.2.2) (spot X Y Z p.1 p.2.1 p.2.2)
      (spot X Y Z p.1 (nextTo p.2.1 t) p.2.2)

theorem quarterAngle_eq (p : Node) (q : Fin 3 × Bool × Bool) : quarterAngle X Y Z p q = 90 := by
  have r (A B C : Space) (h : inner ℝ (A - B) (C - B) = 0) : dang A B C = 90 := by
    have : EuclideanGeometry.angle A B C = Real.pi / 2 :=
      (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp h
    have pi := Real.pi_pos
    rw [dang, this, deg]; field_simp; norm_num
  obtain ⟨c, s, t⟩ := q
  fin_cases c <;> exact r _ _ _ (by simp [spot, PiLp.inner_apply, Fin.sum_univ_three])

/-- The gap at a node: `360°` minus all angles of the surface there. -/
def boxGap (p : Node) : ℝ := 360 - ∑ q with onSurface p q, quarterAngle X Y Z p q

theorem boxGap_eq (p : Node) : boxGap X Y Z p = 360 - 90 * #{q | onSurface p q} := by
  rw [boxGap, sum_congr rfl fun q _ => quarterAngle_eq X Y Z p q, sum_const, nsmul_eq_mul]
  ring

end Box

/-- The eight corners of the large box. -/
def largeCorners : Finset Node := {p | (p.1 = 0 ∨ p.1 = 3) ∧ (p.2.1 = 0 ∨ p.2.1 = 3) ∧ p.2.2 ≠ 2}
/-- The four upper corners of the small box. -/
def upperCorners : Finset Node :=
  {p | (p.1 = 1 ∨ p.1 = 2) ∧ (p.2.1 = 1 ∨ p.2.1 = 2) ∧ p.2.2 = 2}
/-- The four lower corners of the small box. -/
def lowerCorners : Finset Node :=
  {p | (p.1 = 1 ∨ p.1 = 2) ∧ (p.2.1 = 1 ∨ p.2.1 = 2) ∧ p.2.2 = 1}

/-- Drill `dev.geo.motions.solids.three-pentagons/box-on-a-box`. The planes of the faces have the
coordinates `X 0 < X 1 < X 2 < X 3`, `Y 0 < … < Y 3` and `Z 0 < Z 1 < Z 2`; the large box reaches from
the first to the last `X` and `Y` and from `Z 0` to `Z 1`, the small one stands on it between the inner
planes. All gaps on the surface together are `720°`, and no other option. The gaps are `90°` at the
eight corners of the large box and at the four upper corners of the small one, and `-90°` at its four
lower corners, where the angles are `270°` on the top of the large box and twice `90°`, together `450°`;
at all other points where the planes meet on the surface the gap is `0°`. For every closed surface of
polygons with `V - E + F = 2` the sum is `720°`. -/
theorem box_on_a_box :
    (∀ X Y Z : ℤ → ℝ, StrictMono X → StrictMono Y → StrictMono Z →
      ((∑ p with ∃ q, onSurface p q, boxGap X Y Z p = 720) ∧
        (∑ p with ∃ q, onSurface p q, boxGap X Y Z p ∉ ({360, 1080, 1440} : Set ℝ))) ∧
      (∀ p ∈ largeCorners, boxGap X Y Z p = 90) ∧ (∀ p ∈ upperCorners, boxGap X Y Z p = 90) ∧
      (∀ p ∈ lowerCorners, boxGap X Y Z p = -90 ∧
        ∑ q with onSurface p q, quarterAngle X Y Z p q = 450 ∧
        ∑ q with onSurface p q ∧ q.1 = 2, quarterAngle X Y Z p q = 270 ∧
        ∑ q with onSurface p q ∧ q.1 ≠ 2, quarterAngle X Y Z p q = 2 * 90) ∧
      (∀ p, (∃ q, onSurface p q) → p ∉ largeCorners ∪ upperCorners ∪ lowerCorners →
        boxGap X Y Z p = 0) ∧
      ∑ p ∈ largeCorners ∪ upperCorners ∪ lowerCorners, boxGap X Y Z p = 720) ∧
    (#largeCorners = 8 ∧ #upperCorners = 4 ∧ #lowerCorners = 4) ∧
    (8 * 90 = 720 ∧ 4 * 90 = 360 ∧ 4 * (-90) = -360 ∧ 720 + 360 + -360 = (720 : ℤ)) ∧
    (∀ (D : Type*) [Fintype D] [DecidableEq D] (σ α : Perm D) (ang : D → ℝ),
      Polyhedral σ α ang → HasGenus σ α 0 → ∑ᶠ v, gap σ ang v = 720) := by
  refine ⟨fun X Y Z _ _ _ => ?_, by decide +kernel, by decide,
    fun D _ _ σ α ang s e => all_gaps_ball s e⟩
  have count (A : Finset Node) (k : ℕ) (h : ∀ p ∈ A, #{q | onSurface p q} = k) :
      ∀ p ∈ A, boxGap X Y Z p = 360 - 90 * k := fun p hp => by rw [boxGap_eq, h p hp]
  have l := count largeCorners 3 (by decide +kernel)
  have u := count upperCorners 3 (by decide +kernel)
  have w := count lowerCorners 5 (by decide +kernel)
  have some (p : Node) (P : Fin 3 × Bool × Bool → Prop) [DecidablePred P] (k : ℕ) (h : #{q | P q} = k) :
      ∑ q with P q, quarterAngle X Y Z p q = 90 * k := by
    rw [sum_congr rfl fun q _ => quarterAngle_eq X Y Z p q, sum_const, h, nsmul_eq_mul, mul_comm]
  have rest : ∀ p, (∃ q, onSurface p q) → p ∉ largeCorners ∪ upperCorners ∪ lowerCorners →
      boxGap X Y Z p = 0 := fun p hp hn => by
    have : ∀ p : Node, (∃ q, onSurface p q) → p ∉ largeCorners ∪ upperCorners ∪ lowerCorners →
        #{q | onSurface p q} = 4 := by decide +kernel
    rw [boxGap_eq, this p hp hn]; norm_num
  have sixteen : ∑ p ∈ largeCorners ∪ upperCorners ∪ lowerCorners, boxGap X Y Z p = 720 := by
    rw [sum_union (by decide +kernel), sum_union (by decide +kernel), sum_congr rfl l,
      sum_congr rfl u, sum_congr rfl w, sum_const, sum_const, sum_const,
      show #largeCorners = 8 by decide +kernel, show #upperCorners = 4 by decide +kernel,
      show #lowerCorners = 4 by decide +kernel]
    norm_num
  have all : ∑ p with ∃ q, onSurface p q, boxGap X Y Z p = 720 := by
    rw [← sixteen]
    symm
    apply sum_subset (by decide +kernel)
    intro p hp hn
    exact rest p (mem_filter.mp hp).2 hn
  refine ⟨⟨all, by rw [all]; norm_num⟩, fun p hp => by rw [l p hp]; norm_num,
    fun p hp => by rw [u p hp]; norm_num, fun p hp => ⟨by rw [w p hp]; norm_num, ?_, ?_, ?_⟩,
    rest, sixteen⟩
  · rw [some p _ 5 (by revert p; decide +kernel)]; norm_num
  · rw [some p _ 3 (by revert p; decide +kernel)]; norm_num
  · rw [some p _ 2 (by revert p; decide +kernel)]; norm_num

/-! ### Counting turns -/

section Turns
open Matrix Arche.Lessons.Linear Arche.Lessons.Linear.RotationGroupsOfSolids
open Arche.Lessons.Linear.PolesOfRotationGroup Arche.Lessons.Linear.PoleCountingEquation

local notation "V" => (Fin 3 → ℝ)
local notation "SO" => specialOrthogonalGroup (Fin 3) ℝ

/-- A motion of space that reflects nothing: `x ↦ g x + t` with a rotation matrix `g`. -/
def motion (m : SO × V) (x : V) : V := m.1.val *ᵥ x + m.2

/-- Four points form a regular tetrahedron if their six distances are equal (and not zero). -/
def IsRegularTetrahedron (v : Fin 4 → V) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ i j, i ≠ j → (v i - v j) ⬝ᵥ (v i - v j) = a

/-- The motion sends the four corners to the four corners. -/
def Keeps (v : Fin 4 → V) (m : SO × V) : Prop := motion m '' Set.range v = Set.range v

/-- A half turn that keeps the solid: done twice it moves nothing, done once it does. -/
def IsHalf (v : Fin 4 → V) (m : SO × V) : Prop :=
  Keeps v m ∧ motion m ≠ id ∧ motion m ∘ motion m = id

/-- A turn by a third that keeps the solid: done three times it moves nothing, done once it does. -/
def IsThird (v : Fin 4 → V) (m : SO × V) : Prop :=
  Keeps v m ∧ motion m ≠ id ∧ motion m ∘ motion m ∘ motion m = id

/-- The tetrahedron in the cube. -/
abbrev std : Fin 4 → V := Arche.Lessons.Zoo.TetrahedronRotations.v

theorem std_gram (i j : Fin 4) : std i ⬝ᵥ std j = if i = j then 3 else -1 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [std, Arche.Lessons.Zoo.TetrahedronRotations.v, dotProduct, Fin.sum_univ_three]

theorem std_frame (x : V) : ∑ i, (std i ⬝ᵥ x) • std i = (4 : ℝ) • x := by
  ext k
  fin_cases k <;>
    simp [std, Arche.Lessons.Zoo.TetrahedronRotations.v, dotProduct, Fin.sum_univ_succ] <;> ring

theorem std_sum : ∑ i, std i = 0 := by
  ext k
  fin_cases k <;> simp [std, Arche.Lessons.Zoo.TetrahedronRotations.v, Fin.sum_univ_succ]

/-- Two vectors with the same products with the four corners are equal. -/
theorem std_ext {x y : V} (h : ∀ i, std i ⬝ᵥ x = std i ⬝ᵥ y) : x = y := by
  have : (4 : ℝ) • x = (4 : ℝ) • y := by
    rw [← std_frame, ← std_frame]; exact Finset.sum_congr rfl fun i _ => by rw [h i]
  exact smul_right_injective V (by norm_num : (4 : ℝ) ≠ 0) this

/-- Every regular tetrahedron is a copy of the one in the cube, moved, stretched and perhaps
reflected. -/
theorem similar {v : Fin 4 → V} (h : IsRegularTetrahedron v) :
    ∃ A ∈ orthogonalGroup (Fin 3) ℝ, ∃ c : ℝ, c ≠ 0 ∧ ∃ b : V, ∀ i, v i = b + c • (A *ᵥ std i) := by
  obtain ⟨a, a0, ha⟩ := h
  let b : V := (1 / 4 : ℝ) • ∑ i, v i
  let w (i : Fin 4) : V := v i - b
  let c := √(a / 8)
  have c0 : c ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have cc : c * c = a / 8 := Real.mul_self_sqrt (by positivity)
  have ws : ∑ i, w i = 0 := by
    simp only [w, b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  have wd (i j : Fin 4) : (w i - w j) ⬝ᵥ (w i - w j) = if i = j then 0 else a := by
    have : w i - w j = v i - v j := by simp only [w]; abel
    rw [this]
    split_ifs with e
    · subst e; simp
    · exact ha i j e
  have vw (i : Fin 4) : v i = b + w i := by simp only [w]; abel
  clear_value w
  have pol (i j : Fin 4) : 2 * (w i ⬝ᵥ w j) = w i ⬝ᵥ w i + w j ⬝ᵥ w j - if i = j then 0 else a := by
    rw [← wd, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (w j) (w i)]; ring
  have zero (i : Fin 4) : ∑ j, w i ⬝ᵥ w j = 0 := by rw [← dotProduct_sum, ws, dotProduct_zero]
  have gram (i j : Fin 4) : w i ⬝ᵥ w j = a / 8 * (std i ⬝ᵥ std j) := by
    have z (i : Fin 4) := zero i
    simp only [Fin.sum_univ_four] at z
    have p01 := pol 0 1
    have p02 := pol 0 2
    have p03 := pol 0 3
    have p12 := pol 1 2
    have p13 := pol 1 3
    have p23 := pol 2 3
    have z0 := z 0
    have z1 := z 1
    have z2 := z 2
    have z3 := z 3
    simp only [dotProduct_comm (w 1) (w 0), dotProduct_comm (w 2) (w 0),
      dotProduct_comm (w 3) (w 0), dotProduct_comm (w 2) (w 1), dotProduct_comm (w 3) (w 1),
      dotProduct_comm (w 3) (w 2)] at z0 z1 z2 z3
    norm_num [Fin.ext_iff] at p01 p02 p03 p12 p13 p23
    rw [std_gram]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff] <;>
      (try simp only [dotProduct_comm (w 1) (w 0), dotProduct_comm (w 2) (w 0),
        dotProduct_comm (w 3) (w 0), dotProduct_comm (w 2) (w 1), dotProduct_comm (w 3) (w 1),
        dotProduct_comm (w 3) (w 2)]) <;> linarith
  let A : Matrix (Fin 3) (Fin 3) ℝ := (1 / (4 * c)) • ∑ i, vecMulVec (w i) (std i)
  have act (x : V) : A *ᵥ x = (1 / (4 * c)) • ∑ i, (std i ⬝ᵥ x) • w i := by
    simp only [A, smul_mulVec, sum_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  have Astd (j : Fin 4) : c • (A *ᵥ std j) = w j := by
    have e : ∑ i, (std i ⬝ᵥ std j) • w i = (4 : ℝ) • w j - ∑ i, w i := by
      have : ∀ i, (std i ⬝ᵥ std j) • w i = (if i = j then (4 : ℝ) • w i else 0) - w i := by
        intro i
        rw [std_gram]
        split_ifs <;> module
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib]
      simp
    rw [act, e, ws, sub_zero, smul_smul, smul_smul]
    have : c * (1 / (4 * c)) * 4 = 1 := by field_simp
    rw [this, one_smul]
  refine ⟨A, ?_, c, c0, b, fun i => by rw [Astd, vw]⟩
  rw [mem_orthogonalGroup_iff']
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [one_mulVec]
  generalize (Pi.single k 1 : V) = x
  -- it is enough to test the products with the four corners
  have inner (j : Fin 4) (l : Fin 4) : (A *ᵥ std j) ⬝ᵥ (A *ᵥ std l) = std j ⬝ᵥ std l := by
    have := gram j l
    rw [← Astd, ← Astd, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← cc] at this
    have cc0 : c * c ≠ 0 := mul_ne_zero c0 c0
    apply mul_left_cancel₀ cc0
    linarith
  have onStd (l : Fin 4) : (Aᵀ * A) *ᵥ std l = std l := by
    apply std_ext
    intro j
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, inner]
  have lin : (4 : ℝ) • ((Aᵀ * A) *ᵥ x) = (4 : ℝ) • x := by
    rw [← mulVec_smul, ← std_frame x, mulVec_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mulVec_smul, onStd]
  exact smul_right_injective V (by norm_num : (4 : ℝ) ≠ 0) lin

theorem motion_injective : Function.Injective motion := by
  rintro ⟨g, t⟩ ⟨h, s⟩ e
  have z : t = s := by simpa [motion] using congrFun e 0
  subst z
  have : g = h := by
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro k
    simpa [motion] using congrFun e (Pi.single k 1)
  rw [this]

/-- The turns of the tetrahedron in the cube are the even permutations of its corners. -/
theorem labelled : ∃ F : alternatingGroup (Fin 4) ≃* Rot tetra,
    ∀ p i, (F p).val.val *ᵥ std i = std (p.1 i) := by
  obtain ⟨f, u, hf⟩ := Arche.Lessons.Zoo.TetrahedronRotations.tetraAction_proved
  have rng : Set.range std = tetra := Arche.Lessons.Zoo.TetrahedronRotations.vertices
  have inj : Function.Injective std := Arche.Lessons.Zoo.TetrahedronRotations.distinct
  have mem (i : Fin 4) : std i ∈ tetra := rng ▸ Set.mem_range_self i
  let τ : Perm (Fin 4) := Equiv.ofBijective (fun i => u.symm ⟨std i, mem i⟩)
    (Finite.injective_iff_bijective.mp fun i j e =>
      inj (congrArg Subtype.val (u.symm.injective e)))
  have hτ (i : Fin 4) : (u (τ i)).val = std i := by
    change (u (u.symm ⟨std i, mem i⟩)).val = _
    rw [Equiv.apply_symm_apply]
  let F : alternatingGroup (Fin 4) ≃* Rot tetra := (MulAut.conjNormal τ).trans f.symm
  refine ⟨F, fun p i => ?_⟩
  have a := hf (F p) (τ i)
  have e : f (F p) = MulAut.conjNormal τ p := f.apply_symm_apply _
  rw [hτ, e, MulAut.conjNormal_apply] at a
  rw [a]
  change (u (τ (p.1 (τ⁻¹ (τ i))))).val = _
  rw [show τ⁻¹ (τ i) = i from τ.symm_apply_apply i, hτ]

/-- The motions that keep a regular tetrahedron are described by the even permutations of its corners:
each of them belongs to exactly one motion, and doing two motions after each other belongs to doing the
permutations after each other. The trace of the matrix is the number of the fixed corners minus `1`. -/
theorem even_permutations {v : Fin 4 → V} (h : IsRegularTetrahedron v) :
    ∃ E : alternatingGroup (Fin 4) ≃ {m // Keeps v m},
      (∀ p i, motion (E p).1 (v i) = v (p.1 i)) ∧ motion (E 1).1 = id ∧
      (∀ p q, motion (E p).1 ∘ motion (E q).1 = motion (E (p * q)).1) ∧
      ∀ p, (E p).1.1.val.trace = #{i | p.1 i = i} - 1 := by
  obtain ⟨A, hA, c, c0, b, hv⟩ := similar h
  have l : Aᵀ * A = 1 := (mem_orthogonalGroup_iff' _ _).mp hA
  have r : A * Aᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hA
  have dA : A.det * A.det = 1 := by
    have := congrArg Matrix.det r
    rwa [det_mul, det_transpose, det_one] at this
  have hA' : Aᵀ ∈ orthogonalGroup (Fin 3) ℝ := (mem_orthogonalGroup_iff _ _).mpr (by
    rw [transpose_transpose, l])
  -- the similarity, and the motion that belongs to a turn of the tetrahedron in the cube
  let ψ (x : V) : V := b + c • (A *ᵥ x)
  have ψi : Function.Injective ψ := by
    intro x y e
    have e' : A *ᵥ x = A *ᵥ y := smul_right_injective V c0 (add_left_cancel e)
    have := congrArg (Aᵀ *ᵥ ·) e'
    simpa only [mulVec_mulVec, l, one_mulVec] using this
  have ψs : Function.Surjective ψ := fun x => ⟨c⁻¹ • (Aᵀ *ᵥ (x - b)), by
    simp only [ψ, mulVec_smul, mulVec_mulVec, r, one_mulVec, smul_smul, mul_inv_cancel₀ c0,
      one_smul, add_sub_cancel]⟩
  have up (k : SO) : A * k.val * Aᵀ ∈ SO := by
    obtain ⟨k1, k2⟩ := mem_specialOrthogonalGroup_iff.mp k.property
    rw [mem_specialOrthogonalGroup_iff]
    refine ⟨mul_mem (mul_mem hA k1) hA', ?_⟩
    rw [det_mul, det_mul, k2, det_transpose, mul_one, dA]
  have down (g : SO) : Aᵀ * g.val * A ∈ SO := by
    obtain ⟨k1, k2⟩ := mem_specialOrthogonalGroup_iff.mp g.property
    rw [mem_specialOrthogonalGroup_iff]
    refine ⟨mul_mem (mul_mem hA' k1) hA, ?_⟩
    rw [det_mul, det_mul, k2, det_transpose, mul_one, dA]
  obtain ⟨Φ, Φt, Φm⟩ : ∃ Φ : SO → SO × V, (∀ k, (Φ k).1.val = A * k.val * Aᵀ) ∧
      ∀ (k : SO) (x : V), motion (Φ k) (ψ x) = ψ (k.val *ᵥ x) := by
    refine ⟨fun k => (⟨_, up k⟩, b - (A * k.val * Aᵀ) *ᵥ b), fun _ => rfl, fun k x => ?_⟩
    simp only [motion, ψ, mulVec_add, mulVec_smul, mulVec_mulVec]
    rw [Matrix.mul_assoc (A * k.val) Aᵀ A, l, Matrix.mul_one]
    abel
  obtain ⟨F, hF⟩ := labelled
  have rng : Set.range std = tetra := Arche.Lessons.Zoo.TetrahedronRotations.vertices
  have inj : Function.Injective std := Arche.Lessons.Zoo.TetrahedronRotations.distinct
  have hv' (i : Fin 4) : v i = ψ (std i) := hv i
  have move (p : alternatingGroup (Fin 4)) (i : Fin 4) :
      motion (Φ (F p).val) (v i) = v (p.1 i) := by rw [hv', Φm, hF, ← hv']
  have keep (p : alternatingGroup (Fin 4)) : Keeps v (Φ (F p).val) := by
    rw [Keeps, ← Set.range_comp, show motion (Φ (F p).val) ∘ v = v ∘ p.1 from funext (move p)]
    exact p.1.surjective.range_comp v
  let E₀ (p : alternatingGroup (Fin 4)) : {m // Keeps v m} := ⟨Φ (F p).val, keep p⟩
  have vi : Function.Injective v := fun i j e => inj (ψi (by rw [← hv', ← hv', e]))
  have bij : Function.Bijective E₀ := by
    constructor
    · intro p q e
      apply Subtype.ext
      apply Equiv.ext
      intro i
      apply vi
      rw [← move p, ← move q]
      exact congrArg (fun m => motion m.1 (v i)) e
    · rintro ⟨⟨g, t⟩, hm⟩
      let k : SO := ⟨_, down g⟩
      let d : V := c⁻¹ • (Aᵀ *ᵥ (g.val *ᵥ b + t - b))
      have s (x : V) : motion (g, t) (ψ x) = ψ (k.val *ᵥ x + d) := by
        simp only [motion, ψ, k, d, mulVec_add, mulVec_smul, mulVec_mulVec, smul_add, smul_smul,
          mul_inv_cancel₀ c0, one_smul, r, one_mulVec, ← Matrix.mul_assoc, Matrix.one_mul]
        abel
      have ex (i : Fin 4) : ∃ j, k.val *ᵥ std i + d = std j := by
        have hm' : motion (g, t) '' Set.range v = Set.range v := hm
        obtain ⟨j, hj⟩ := hm'.subset (Set.mem_image_of_mem _ (Set.mem_range_self i))
        exact ⟨j, ψi (by rw [← s, ← hv', ← hv', hj])⟩
      choose σ hσ using ex
      have ki : Function.Injective fun x : V => k.val *ᵥ x := by
        intro x y e
        have o := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp k.2).1
        have := congrArg (k.valᵀ *ᵥ ·) e
        simpa only [mulVec_mulVec, o, one_mulVec] using this
      have σi : Function.Injective σ := fun i j e => inj (ki (by
        have := (hσ i).trans ((congrArg std e).trans (hσ j).symm)
        exact add_right_cancel this))
      have d0 : d = 0 := by
        have a : ∑ i, (k.val *ᵥ std i + d) = 0 := by
          rw [Finset.sum_congr rfl fun i _ => hσ i,
            (Finite.injective_iff_bijective.mp σi).sum_comp std, std_sum]
        rw [Finset.sum_add_distrib, ← mulVec_sum, std_sum, mulVec_zero, zero_add, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ] at a
        exact (smul_eq_zero.mp a).resolve_left (by norm_num)
      have kr : k ∈ Rot tetra :=
        Arche.Lessons.Zoo.TetrahedronRotations.preserves k fun i => ⟨σ i, by
          have := hσ i
          rw [d0, add_zero] at this
          exact this⟩
      refine ⟨F.symm ⟨k, kr⟩, Subtype.ext (motion_injective (funext fun x => ?_))⟩
      obtain ⟨y, rfl⟩ := ψs x
      change motion (Φ (F (F.symm ⟨k, kr⟩)).val) (ψ y) = motion (g, t) (ψ y)
      rw [MulEquiv.apply_symm_apply, Φm, s, d0, add_zero]
  refine ⟨Equiv.ofBijective E₀ bij, move, ?_, fun p q => ?_, fun p => ?_⟩
  · funext x
    obtain ⟨y, rfl⟩ := ψs x
    change motion (Φ (F 1).val) (ψ y) = ψ y
    rw [Φm, map_one]
    exact congrArg ψ (one_mulVec y)
  · funext x
    obtain ⟨y, rfl⟩ := ψs x
    change motion (Φ (F p).val) (motion (Φ (F q).val) (ψ y)) = motion (Φ (F (p * q)).val) (ψ y)
    rw [Φm, Φm, Φm, map_mul, mulVec_mulVec]
    rfl
  · change (Φ (F p).val).1.val.trace = _
    rw [Φt, trace_mul_comm, ← Matrix.mul_assoc, l, Matrix.one_mul]
    have a : ∑ i, std i ⬝ᵥ ((F p).val.val *ᵥ std i) = 4 * (F p).val.val.trace := by
      generalize (F p).val.val = B
      simp [std, Arche.Lessons.Zoo.TetrahedronRotations.v, dotProduct, mulVec, Fin.sum_univ_succ,
        trace]
      ring
    have e : ∀ i, std i ⬝ᵥ ((F p).val.val *ᵥ std i) = 4 * (if p.1 i = i then 1 else 0) - 1 := by
      intro i
      rw [hF, std_gram]
      by_cases h : p.1 i = i
      · rw [h]; norm_num
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]; norm_num
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_boole] at a
    simp at a
    linarith

theorem motion_mean {v : Fin 4 → V} (m : SO × V) (s : Finset (Fin 4)) (n : ℝ) (hn : n ≠ 0)
    (hs : (#s : ℝ) = n) :
    motion m ((1 / n) • ∑ j ∈ s, v j) = (1 / n) • ∑ j ∈ s, motion m (v j) := by
  simp only [motion, mulVec_smul, mulVec_sum, Finset.sum_add_distrib, Finset.sum_const, smul_add,
    ← Nat.cast_smul_eq_nsmul ℝ, hs, smul_smul]
  rw [one_div_mul_cancel hn, one_smul]

/-- Drill `dev.geo.motions.solids.three-pentagons/turns-of-the-tetrahedron`. For every regular
tetrahedron, anywhere in space and of any size, exactly `12` motions without a reflection keep it: the
one that moves nothing, `3` half turns and `8` turns by a third. Each turn by a third leaves exactly one
corner in its place, and the centre of the opposite face; each corner belongs to two of them, and the
one undoes the other. Each half turn moves every corner and leaves the middle of the edge from it to
its image in its place, and for any two corners exactly one half turn sends the one to the other: so
there is one for each of the three pairs of opposite edges. The trace of the matrix, which is
`1 + 2 cos t` for a turn by the angle `t`, is `-1` and `0`. -/
theorem turns_of_the_tetrahedron :
    (∀ v : Fin 4 → V, IsRegularTetrahedron v →
      ({m | IsHalf v m}.ncard = 3 ∧ {m | IsThird v m}.ncard = 8) ∧
      {m | Keeps v m}.ncard = 12 ∧
      (∀ m, Keeps v m → motion m = id ∨ IsHalf v m ∨ IsThird v m) ∧
      (∀ m, IsThird v m → ∃! i, motion m (v i) = v i) ∧
      (∀ m i, IsThird v m → motion m (v i) = v i →
        motion m ((1 / 3 : ℝ) • ∑ j ∈ univ.erase i, v j) = (1 / 3 : ℝ) • ∑ j ∈ univ.erase i, v j) ∧
      (∀ i, {m | IsThird v m ∧ motion m (v i) = v i}.ncard = 2) ∧
      (∀ m m' i, IsThird v m → IsThird v m' → motion m (v i) = v i → motion m' (v i) = v i →
        m ≠ m' → motion m ∘ motion m' = id) ∧
      (∀ m i, IsHalf v m → motion m (v i) ≠ v i ∧
        motion m ((1 / 2 : ℝ) • (v i + motion m (v i))) = (1 / 2 : ℝ) • (v i + motion m (v i))) ∧
      (∀ i j, i ≠ j → ∃! m, IsHalf v m ∧ motion m (v i) = v j) ∧
      (∀ m, IsHalf v m → m.1.val.trace = -1) ∧ (∀ m, IsThird v m → m.1.val.trace = 0)) ∧
    ∃ v, IsRegularTetrahedron v := by
  refine ⟨fun v h => ?_, std, 8, by norm_num, fun i j ij => ?_⟩
  swap
  · rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, std_gram, std_gram, std_gram, std_gram,
      ite_eq_left rfl, ite_eq_left rfl, ite_eq_right ij, ite_eq_right ij.symm]
    norm_num
  have vi : Function.Injective v := by
    obtain ⟨a, a0, ha⟩ := h
    intro i j e
    by_contra ne
    have := ha i j ne
    rw [e, sub_self, zero_dotProduct] at this
    linarith
  obtain ⟨E, move, one, comp, tr⟩ := even_permutations h
  have isOne (p) : motion (E p).1 = id ↔ p = 1 := by
    rw [← one]
    exact ⟨fun e => E.injective (Subtype.ext (motion_injective e)), fun e => by rw [e]⟩
  have half (p) : IsHalf v (E p).1 ↔ p ≠ 1 ∧ p * p = 1 := by
    rw [IsHalf, comp, isOne, Ne, isOne]
    exact ⟨fun h => h.2, fun h => ⟨(E p).2, h⟩⟩
  have third (p) : IsThird v (E p).1 ↔ p ≠ 1 ∧ p * (p * p) = 1 := by
    rw [IsThird, comp, comp, isOne, Ne, isOne]
    exact ⟨fun h => h.2, fun h => ⟨(E p).2, h⟩⟩
  have fixes (p) (i j : Fin 4) : motion (E p).1 (v i) = v j ↔ p.1 i = j := by
    rw [move]; exact vi.eq_iff
  have all (P : SO × V → Prop) (hP : ∀ m, P m → Keeps v m) (n : ℕ)
      (Q : alternatingGroup (Fin 4) → Prop) [DecidablePred Q] (hQ : ∀ p, P (E p).1 ↔ Q p)
      (c : #{p | Q p} = n) : {m | P m}.ncard = n := by
    have e : {m | P m} = (fun p => (E p).1) '' {p | Q p} := by
      ext m
      constructor
      · intro hm
        obtain ⟨p, hp⟩ := E.surjective ⟨m, hP m hm⟩
        have hp' : (E p).1 = m := congrArg Subtype.val hp
        exact ⟨p, (hQ p).mp (by rw [hp']; exact hm), hp'⟩
      · rintro ⟨p, hp, rfl⟩
        exact (hQ p).mpr hp
    rw [e, Set.ncard_image_of_injective _ fun p q e => E.injective (Subtype.ext e), ← c,
      ← Set.ncard_coe_finset]
    simp
  have get {m : SO × V} (hm : Keeps v m) : ∃ p, (E p).1 = m := by
    obtain ⟨p, hp⟩ := E.surjective ⟨m, hm⟩
    exact ⟨p, congrArg Subtype.val hp⟩
  refine ⟨⟨all _ (fun m h => h.1) 3 _ half (by decide +kernel),
    all _ (fun m h => h.1) 8 _ third (by decide +kernel)⟩,
    all _ (fun m h => h) 12 (fun _ => True) (fun p => ⟨fun _ => trivial, fun _ => (E p).2⟩)
      (by decide +kernel), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨p, rfl⟩ := get hm
    rw [isOne, half, third]
    clear hm
    revert p; decide +kernel
  · intro m hm
    obtain ⟨p, rfl⟩ := get hm.1
    have : ∀ p : alternatingGroup (Fin 4), p ≠ 1 ∧ p * (p * p) = 1 →
        ∃ i, p.1 i = i ∧ ∀ j, p.1 j = j → j = i := by decide +kernel
    obtain ⟨i, hi, uniq⟩ := this p ((third p).mp hm)
    exact ⟨i, (fixes p i i).mpr hi, fun j hj => uniq j ((fixes p j j).mp hj)⟩
  · intro m i hm hi
    obtain ⟨p, rfl⟩ := get hm.1
    rw [fixes] at hi
    rw [motion_mean _ _ 3 (by norm_num) (by simp)]
    congr 1
    simp only [move]
    refine Finset.sum_bij (fun j _ => p.1 j) (fun j hj => ?_) (fun _ _ _ _ e => p.1.injective e)
      (fun j hj => ⟨p.1.symm j, ?_, by simp⟩) fun _ _ => rfl
    · rw [Finset.mem_erase] at hj ⊢
      exact ⟨fun e => hj.1 (p.1.injective (e.trans hi.symm)), Finset.mem_univ _⟩
    · rw [Finset.mem_erase] at hj ⊢
      exact ⟨fun e => hj.1 (by rw [← hi, ← e]; simp), Finset.mem_univ _⟩
  · intro i
    refine all _ (fun m h => h.1.1) 2 (fun p => (p ≠ 1 ∧ p * (p * p) = 1) ∧ p.1 i = i)
      (fun p => by rw [third, fixes]) ?_
    revert i; decide +kernel
  · intro m m' i hm hm' hi hi' ne
    obtain ⟨p, rfl⟩ := get hm.1
    obtain ⟨q, rfl⟩ := get hm'.1
    have ne' : p ≠ q := by rintro rfl; exact ne rfl
    rw [third] at hm hm'
    rw [fixes] at hi hi'
    rw [comp, isOne]
    have : ∀ (p q : alternatingGroup (Fin 4)) (i : Fin 4), (p ≠ 1 ∧ p * (p * p) = 1) ∧
        (q ≠ 1 ∧ q * (q * q) = 1) ∧ p.1 i = i ∧ q.1 i = i ∧ p ≠ q → p * q = 1 := by decide +kernel
    exact this p q i ⟨hm, hm', hi, hi', ne'⟩
  · intro m i hm
    have h2 := congrFun hm.2.2 (v i)
    obtain ⟨p, rfl⟩ := get hm.1
    constructor
    · rw [Ne, fixes]
      rw [half] at hm
      clear h2
      revert p i; decide +kernel
    · change motion _ (motion _ (v i)) = v i at h2
      have e (x y : V) : motion (E p).1 ((1 / 2 : ℝ) • (x + y)) =
          (1 / 2 : ℝ) • (motion (E p).1 x + motion (E p).1 y) := by
        simp only [motion, mulVec_smul, mulVec_add]
        module
      rw [e, h2, add_comm]
  · intro i j ij
    have : ∀ i j : Fin 4, i ≠ j → ∃ p : alternatingGroup (Fin 4), ((p ≠ 1 ∧ p * p = 1) ∧ p.1 i = j) ∧
        ∀ q : alternatingGroup (Fin 4), (q ≠ 1 ∧ q * q = 1) ∧ q.1 i = j → q = p := by decide +kernel
    obtain ⟨p, hp, uniq⟩ := this i j ij
    refine ⟨(E p).1, ⟨(half p).mpr hp.1, (fixes p i j).mpr hp.2⟩, ?_⟩
    rintro m ⟨hm, hi⟩
    obtain ⟨q, rfl⟩ := get hm.1
    rw [uniq q ⟨(half q).mp hm, (fixes q i j).mp hi⟩]
  · intro m hm
    obtain ⟨p, rfl⟩ := get hm.1
    rw [half] at hm
    rw [tr, show #{i | p.1 i = i} = 0 by revert p; decide +kernel]
    norm_num
  · intro m hm
    obtain ⟨p, rfl⟩ := get hm.1
    rw [third] at hm
    rw [tr, show #{i | p.1 i = i} = 1 by revert p; decide +kernel]
    norm_num

/-! ### Poles -/

attribute [local instance] poleAction finitePoles

/-- The turns of the group that leave the pole alone. -/
def alone (G : Subgroup SO) [Finite G] (p : poles G) : ℕ := Nat.card (MulAction.stabilizer G p)

/-- The class of a pole: all poles to which the group sends it. -/
def classSize (G : Subgroup SO) [Finite G] (p : poles G) : ℕ := Nat.card (MulAction.orbit G p)

theorem class_mul (G : Subgroup SO) [Finite G] (p : poles G) :
    classSize G p * alone G p = Nat.card G := by
  rw [classSize, alone, ← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G p)

/-- For each pole of the class as many turns send `p` there as there are turns that leave `p` alone. -/
theorem senders (G : Subgroup SO) [Finite G] (p q : poles G) (h : q ∈ MulAction.orbit G p) :
    Nat.card {g : G // g • p = q} = alone G p := by
  obtain ⟨k, rfl⟩ := h
  refine Nat.card_congr ⟨fun g => ⟨k⁻¹ * g.1, ?_⟩, fun g => ⟨k * g.1, ?_⟩, fun g => ?_, fun g => ?_⟩
  · rw [MulAction.mem_stabilizer_iff, mul_smul, g.2]; exact inv_smul_smul k p
  · rw [mul_smul, MulAction.mem_stabilizer_iff.mp g.2]
  · simp
  · simp

theorem ico_row : ∃ _ : Finite (Rot ico), Nat.card (Rot ico) = 60 ∧
    ∃ a b c : poles (Rot ico), alone _ a = 2 ∧ alone _ b = 3 ∧ alone _ c = 5 ∧
      ∀ p, p ∈ MulAction.orbit (Rot ico) a ∨ p ∈ MulAction.orbit (Rot ico) b ∨
        p ∈ MulAction.orbit (Rot ico) c := by
  classical
  obtain ⟨_, _, size, _, _, spec⟩ := catalogue
  have fin : Finite (Rot ico) := Nat.finite_of_card_ne_zero (by rw [size]; norm_num)
  refine ⟨fin, size, ?_⟩
  obtain ⟨_, _, _, table⟩ := poleCountingEquation (Rot ico) (by rw [size]; norm_num)
  have cyclic (p : V) (hp : p ⬝ᵥ p = 1) : IsCyclic (stab (Rot ico) p) := by
    rw [((polesOfRotationGroup (Rot ico)).2.2.2.1 p hp).2.1]
    infer_instance
  have no (n : ℕ) (hn : n ∈ sortedOrders (Rot ico)) : n ∈ ({1, 2, 3, 5} : Set ℕ) := by
    obtain ⟨p, hp, hs⟩ := poleSize (Rot ico) n hn
    have := cyclic p hp
    obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := stab (Rot ico) p)
    let b : Rot ico := ⟨a.val, a.property.1⟩
    have h : orderOf b ∈ orders (Rot ico) := ⟨b, rfl⟩
    rwa [spec, ← Subgroup.orderOf_coe b, show b.val = a.val from rfl, Subgroup.orderOf_coe, ha,
      hs] at h
  have row : sortedOrders (Rot ico) = [2, 3, 5] := by
    rcases table with ⟨row, _⟩ | ⟨n, _, row, card, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨row, _⟩
    · have := no 60 (by rw [row, size]; simp)
      norm_num at this
    · have := no n (by rw [row]; simp)
      obtain rfl : n = 30 := by omega
      norm_num at this
    · omega
    · omega
    · exact row
  let Ω := MulAction.orbitRel.Quotient (Rot ico) (poles (Rot ico))
  have := Fintype.ofFinite Ω
  have ms : (Finset.univ : Finset Ω).val.map (orderAt (Rot ico)) = ({2, 3, 5} : Multiset ℕ) := by
    have e := congrArg (fun l : List ℕ => (l : Multiset ℕ)) row
    simp only [sortedOrders, Multiset.sort_eq] at e
    convert e
    rfl
  have pick (n : ℕ) (hn : n ∈ ({2, 3, 5} : Multiset ℕ)) : ∃ q : Ω, orderAt (Rot ico) q = n := by
    rw [← ms, Multiset.mem_map] at hn
    obtain ⟨q, _, h⟩ := hn
    exact ⟨q, h⟩
  obtain ⟨a, ha⟩ := pick 2 (by simp)
  obtain ⟨b, hb⟩ := pick 3 (by simp)
  obtain ⟨c, hc⟩ := pick 5 (by simp)
  have three : Fintype.card Ω = 3 := by
    have := congrArg Multiset.card ms
    simpa using this
  have full : ({a, b, c} : Finset Ω) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [three, Finset.card_eq_three]
    exact ⟨a, b, c, by rintro rfl; omega, by rintro rfl; omega, by rintro rfl; omega, rfl⟩
  refine ⟨a.out, b.out, c.out, ha, hb, hc, fun p => ?_⟩
  have h : (Quotient.mk _ p : Ω) ∈ ({a, b, c} : Finset Ω) := by rw [full]; exact Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  have back (q : Ω) (e : (Quotient.mk _ p : Ω) = q) : p ∈ MulAction.orbit (Rot ico) q.out := by
    rw [← e]
    exact MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (Quotient.mk _ p)).symm)
  exact h.imp (back a) (Or.imp (back b) (back c))

/-- Drill `dev.geo.motions.solids.three-pentagons/poles-of-sixty`. In every group of `60` turns, a pole
that is left alone by `2`, `3` or `5` turns has a class of `30`, `20` or `12` poles, because each pole
of its class is reached by equally many turns. If these three classes are all, there are `62` poles. The
turns of the icosahedron are such a group. A solid with `20` triangles and no other faces, for which
`V - E + F = 2`, has `30` edges, `20` faces and `12` corners. -/
theorem poles_of_sixty :
    (∀ (G : Subgroup SO) [Finite G], Nat.card G = 60 → ∀ a b c : poles G,
      alone G a = 2 → alone G b = 3 → alone G c = 5 →
      (classSize G a = 30 ∧ classSize G b = 20 ∧ classSize G c = 12) ∧
      (∀ q ∈ MulAction.orbit G c, Nat.card {g : G // g • c = q} = 5) ∧
      ((∀ p, p ∈ MulAction.orbit G a ∨ p ∈ MulAction.orbit G b ∨ p ∈ MulAction.orbit G c) →
        Nat.card (poles G) = 62)) ∧
    (∀ (G : Subgroup SO) [Finite G] (p q : poles G), q ∈ MulAction.orbit G p →
      Nat.card {g : G // g • p = q} = alone G p) ∧
    (∃ _ : Finite (Rot ico), Nat.card (Rot ico) = 60 ∧
      ∃ a b c : poles (Rot ico), alone _ a = 2 ∧ alone _ b = 3 ∧ alone _ c = 5 ∧
        ∀ p, p ∈ MulAction.orbit (Rot ico) a ∨ p ∈ MulAction.orbit (Rot ico) b ∨
          p ∈ MulAction.orbit (Rot ico) c) ∧
    ∀ v e f : ℤ, f = 20 → 3 * f = 2 * e → v - e + f = 2 → e = 30 ∧ f = 20 ∧ v = 12 := by
  refine ⟨fun G _ size a b c ha hb hc => ?_, fun G _ p q h => senders G p q h, ico_row,
    fun v e f h1 h2 h3 => ⟨by omega, h1, by omega⟩⟩
  · have ea := class_mul G a
    have eb := class_mul G b
    have ec := class_mul G c
    rw [ha, size] at ea
    rw [hb, size] at eb
    rw [hc, size] at ec
    have n1 : classSize G a = 30 := by omega
    have n2 : classSize G b = 20 := by omega
    have n3 : classSize G c = 12 := by omega
    refine ⟨⟨n1, n2, n3⟩, fun q hq => (senders G c q hq).trans hc, fun cover => ?_⟩
    have same (p q r : poles G) (h : r ∈ MulAction.orbit G p) (k : r ∈ MulAction.orbit G q) :
        classSize G p = classSize G q := by
      rw [classSize, classSize, ← MulAction.orbit_eq_iff.mpr h, ← MulAction.orbit_eq_iff.mpr k]
    have d1 : Disjoint (MulAction.orbit G a) (MulAction.orbit G b) :=
      Set.disjoint_left.mpr fun r h k => by have := same a b r h k; omega
    have d2 : Disjoint (MulAction.orbit G a ∪ MulAction.orbit G b) (MulAction.orbit G c) :=
      Set.disjoint_left.mpr fun r h k => by
        rcases h with h | h
        · have := same a c r h k; omega
        · have := same b c r h k; omega
    have e : (Set.univ : Set (poles G)) =
        MulAction.orbit G a ∪ MulAction.orbit G b ∪ MulAction.orbit G c := by
      ext p; simpa [or_assoc] using cover p
    rw [← Set.ncard_univ, e, Set.ncard_union_eq d2, Set.ncard_union_eq d1]
    simp only [classSize, Nat.card_coe_set_eq] at n1 n2 n3
    omega

end Turns

end Arche.Drills.Items.ThreePentagons
