import Arche.Lessons.ClassicalVarieties.Secant
import Arche.Lessons.ProjectivePlanes.Pencil

/-!
# Conics through four points that touch a line
-/

namespace Arche.Lessons.ClassicalVarieties.Chow

open MvPolynomial hiding C
open Module Shared Quadric Secant

variable {K : Type*} [Field K]

abbrev Vec (K : Type*) := Fin 3 → K
abbrev Poly (K : Type*) [Field K] := MvPolynomial (Fin 3) K

/-- `q` is not 0 on all of `ℓ` and has exactly one zero on `ℓ`. -/
def Touches (q : Poly K) (l : Submodule K (Vec K)) : Prop :=
  ¬ ZeroOn q l ∧ ∃ z ∈ l, z ≠ 0 ∧ eval z q = 0 ∧
    ∀ z' ∈ l, z' ≠ 0 → eval z' q = 0 → ∃ c : K, z' = c • z

/-- The quadratic forms that are 0 at the four points. -/
def through (P : Fin 4 → Vec K) : Submodule K (Poly K) where
  carrier := {q | q.IsHomogeneous 2 ∧ ∀ i, eval (P i) q = 0}
  zero_mem' := ⟨isHomogeneous_zero .., by simp⟩
  add_mem' := fun a b => ⟨a.1.add b.1, fun i => by simp [a.2 i, b.2 i]⟩
  smul_mem' := fun c q h => ⟨(homogeneousSubmodule (Fin 3) K 2).smul_mem c h.1,
    fun i => by simp [smul_eval, h.2 i]⟩

/-- No three of the four points lie on a line. -/
def General (P : Fin 4 → Vec K) : Prop := (∀ i, P i ≠ 0) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ M, IsLine M → ¬ (P i ∈ M ∧ P j ∈ M ∧ P k ∈ M)

/-- The conics, as forms up to a factor, through the four points that touch `ℓ`. -/
def touching (P : Fin 4 → Vec K) (l : Submodule K (Vec K)) : Set (Submodule K (Poly K)) :=
  {W | ∃ q ∈ through P, q ≠ 0 ∧ Touches q l ∧ W = Submodule.span K {q}}

/-- The point common to the lines `P_iP_j` and `P_kP_l`. -/
def diagonal (P : Fin 4 → Vec K) (i j k l : Fin 4) : Submodule K (Vec K) :=
  Submodule.span K {P i, P j} ⊓ Submodule.span K {P k, P l}

/-! ### Points and lines of the plane -/

lemma ker_isLine {f : Vec K →ₗ[K] K} (h : f ≠ 0) : IsLine (LinearMap.ker f) := by
  have r := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective h), finrank_top] at r
  simp only [finrank_self, finrank_fin_fun] at r
  change finrank K (LinearMap.ker f) = 2
  omega

lemma General.independent {P : Fin 4 → Vec K} (h : General P) {i j k : Fin 4} (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) : LinearIndependent K ![P i, P j, P k] := by
  by_contra n
  have lt : Submodule.span K (Set.range ![P i, P j, P k]) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun e => n ?_
    exact linearIndependent_of_top_le_span_of_card_eq_finrank e.ge (by simp)
  obtain ⟨f, nf, le⟩ := Submodule.exists_le_ker_of_lt_top _ lt
  have m (a : Fin 3) := le (Submodule.subset_span ⟨a, rfl⟩)
  exact h.2 i j k ij ik jk _ (ker_isLine nf) ⟨m 0, m 1, m 2⟩

lemma General.off {P : Fin 4 → Vec K} (h : General P) {i j k : Fin 4} (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) : ¬ ProjectivePlanes.Pencil.On (P i) (P j) (P k) := by
  rintro ⟨a, b, e⟩
  have := Fintype.linearIndependent_iff.mp (h.independent ij ik jk) ![a, b, -1]
    (by rw [Fin.sum_univ_three]; simp [e]; abel) 2
  simp at this

lemma General.pair {P : Fin 4 → Vec K} (h : General P) {i j : Fin 4} (ij : i ≠ j) :
    LinearIndependent K ![P i, P j] := by
  obtain ⟨k, ik, jk⟩ : ∃ k, i ≠ k ∧ j ≠ k := by revert i j; decide
  rw [LinearIndependent.pair_iff]
  intro a b e
  have := Fintype.linearIndependent_iff.mp (h.independent ij ik jk) ![a, b, 0]
    (by simpa [Fin.sum_univ_three] using e)
  exact ⟨this 0, this 1⟩

lemma span_pair_isLine {n : ℕ} {x y : Fin n → K} (h : LinearIndependent K ![x, y]) :
    IsLine (Submodule.span K {x, y}) := by
  have := finrank_span_eq_card h
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Fintype.card_fin] at this

lemma eq_of_le_line {n : ℕ} {L M : Submodule K (Fin n → K)} (hL : IsLine L) (hM : IsLine M)
    (le : L ≤ M) : L = M := Submodule.eq_of_le_of_finrank_eq le (hL.trans hM.symm)

/-! ### Step 1: coordinates, and the plane of the forms through the four points -/

/-- In the coordinates `T` the points are `[1:0:0]`, `[0:1:0]`, `[0:0:1]` and `[1:1:1]`. -/
structure Frame (P : Fin 4 → Vec K) (T : Vec K ≃ₗ[K] Vec K) : Prop where
  zero : ∃ r : K, r ≠ 0 ∧ T (P 0) = ![r, 0, 0]
  one : ∃ r : K, r ≠ 0 ∧ T (P 1) = ![0, r, 0]
  two : ∃ r : K, r ≠ 0 ∧ T (P 2) = ![0, 0, r]
  three : T (P 3) = ![1, 1, 1]

theorem frame {P : Fin 4 → Vec K} (h : General P) : ∃ T, Frame P T := by
  obtain ⟨T, -, h0, h1, h2, h3⟩ := ProjectivePlanes.Pencil.adapt (P 0) (P 1) (P 2) (P 3) (h.1 0)
    (h.off (by decide) (by decide) (by decide)) (h.off (by decide) (by decide) (by decide))
    (h.off (by decide) (by decide) (by decide)) (h.off (by decide) (by decide) (by decide))
    (h.off (by decide) (by decide) (by decide))
  have n (i) : T (P i) ≠ 0 := T.map_ne_zero_iff.mpr (h.1 i)
  refine ⟨T, ⟨T (P 0) 0, fun z => n 0 ?_, ?_⟩, ⟨T (P 1) 1, fun z => n 1 ?_, ?_⟩,
    ⟨T (P 2) 2, fun z => n 2 ?_, ?_⟩, h3⟩ <;> ext i <;> fin_cases i <;> simp [*]

/-- `a yz + b zx + c xy`. -/
def form (a b c : K) (y : Vec K) : K := a * (y 1 * y 2) + b * (y 2 * y 0) + c * (y 0 * y 1)

/-- The polynomial `λ z(x-y) + μ x(y-z)` in the coordinates `T`. -/
noncomputable def member (T : Vec K ≃ₗ[K] Vec K) (a c : K) : Poly K :=
  pull (T : Vec K →ₗ[K] Vec K) (a • (X 2 * (X 0 - X 1)) + c • (X 0 * (X 1 - X 2)))

lemma eval_member (T : Vec K ≃ₗ[K] Vec K) (a c : K) (x : Vec K) :
    eval x (member T a c) = form (-a) (a - c) c (T x) := by
  simp [member, eval_pull, smul_eval, form]; ring

lemma member_homogeneous (T : Vec K ≃ₗ[K] Vec K) (a c : K) : (member T a c).IsHomogeneous 2 := by
  refine pull_homogeneous _ (IsHomogeneous.add ?_ ?_) <;>
    refine (homogeneousSubmodule (Fin 3) K 2).smul_mem _ ?_
  · exact (isHomogeneous_X K 2).mul ((isHomogeneous_X K 0).sub (isHomogeneous_X K 1))
  · exact (isHomogeneous_X K 0).mul ((isHomogeneous_X K 1).sub (isHomogeneous_X K 2))

/-- Step 1: the forms through the points are `a yz + b zx + c xy` with `a + b + c = 0`. -/
theorem through_iff [CharZero K] {P : Fin 4 → Vec K} {T : Vec K ≃ₗ[K] Vec K} (hT : Frame P T)
    {q : Poly K} : q ∈ through P ↔ ∃ a c : K, q = member T a c := by
  constructor
  · rintro ⟨h, z⟩
    obtain ⟨B, sym, val, -⟩ := bilinear h
    let e : Fin 3 → Vec K := fun i => T.symm (Pi.single i 1)
    have expand (x : Vec K) : eval x q = ∑ i, ∑ j, T x i * T x j * B (e i) (e j) := by
      have d : x = ∑ i, T x i • e i := by
        apply T.injective
        simp only [e, map_sum, map_smul, T.apply_symm_apply]
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [val]
      conv_lhs => rw [d]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring)
    obtain ⟨r0, n0, h0⟩ := hT.zero
    obtain ⟨r1, n1, h1⟩ := hT.one
    obtain ⟨r2, n2, h2⟩ := hT.two
    have z0 := (expand (P 0)).symm.trans (z 0)
    have z1 := (expand (P 1)).symm.trans (z 1)
    have z2 := (expand (P 2)).symm.trans (z 2)
    have z3 := (expand (P 3)).symm.trans (z 3)
    simp [Fin.sum_univ_three, h0, n0] at z0
    simp [Fin.sum_univ_three, h1, n1] at z1
    simp [Fin.sum_univ_three, h2, n2] at z2
    simp [Fin.sum_univ_three, hT.three, z0, z1, z2] at z3
    refine ⟨-(2 * B (e 1) (e 2)), 2 * B (e 0) (e 1), MvPolynomial.funext fun x => ?_⟩
    rw [eval_member, expand]
    simp only [Fin.sum_univ_three, z0, z1, z2, form]
    have s10 := sym (e 1) (e 0)
    have s21 := sym (e 2) (e 1)
    linear_combination T x 0 * T x 1 * s10 + T x 1 * T x 2 * s21 +
      T x 0 * T x 2 * (z3 - s10 - s21)
  · rintro ⟨a, c, rfl⟩
    refine ⟨member_homogeneous T a c, fun i => ?_⟩
    rw [eval_member]
    obtain ⟨r0, n0, h0⟩ := hT.zero
    obtain ⟨r1, n1, h1⟩ := hT.one
    obtain ⟨r2, n2, h2⟩ := hT.two
    fin_cases i <;> simp [form, h0, h1, h2, hT.three]
    ring

lemma member_linear [CharZero K] (T : Vec K ≃ₗ[K] Vec K) (a c : K) :
    member T a c = a • member T 1 0 + c • member T 0 1 := by
  refine MvPolynomial.funext fun x => ?_
  simp only [map_add, smul_eval, eval_member, form]
  ring

lemma member_eq_zero {T : Vec K ≃ₗ[K] Vec K} {a c : K} (h : member T a c = 0) :
    a = 0 ∧ c = 0 := by
  have e (y : Vec K) : form (-a) (a - c) c y = 0 := by
    have := eval_member T a c (T.symm y)
    rwa [h, map_zero, T.apply_symm_apply, eq_comm] at this
  have h1 := e ![0, 1, 1]
  have h2 := e ![1, 1, 0]
  simp [form] at h1 h2
  exact ⟨h1, h2⟩

/-- The space of these forms has dimension 2. -/
theorem through_finrank [CharZero K] {P : Fin 4 → Vec K} (h : General P) :
    finrank K (through P) = 2 := by
  obtain ⟨T, hT⟩ := frame h
  have ind : LinearIndependent K ![member T 1 0, member T 0 1] := by
    rw [LinearIndependent.pair_iff]
    intro a c e
    rw [← member_linear] at e
    exact member_eq_zero e
  have e : through P = Submodule.span K (Set.range ![member T 1 0, member T 0 1]) := by
    ext q
    rw [through_iff hT, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Submodule.mem_span_pair]
    exact exists_congr fun a => exists_congr fun c => by rw [member_linear, eq_comm]
  rw [e, finrank_span_eq_card ind, Fintype.card_fin]

/-- The four points are the only common zeros of the forms. -/
theorem common_zero [CharZero K] {P : Fin 4 → Vec K} (h : General P) {x : Vec K} (nx : x ≠ 0)
    (z : ∀ q ∈ through P, eval x q = 0) : ∃ i, ∃ c : K, c ≠ 0 ∧ x = c • P i := by
  obtain ⟨T, hT⟩ := frame h
  have z0 := z _ ((through_iff hT).mpr ⟨1, 0, rfl⟩)
  have z1 := z _ ((through_iff hT).mpr ⟨0, 1, rfl⟩)
  rw [eval_member] at z0 z1
  have e0 : T x 2 * (T x 0 - T x 1) = 0 := by
    have := z0; simp only [form] at this; linear_combination this
  have e1 : T x 0 * (T x 1 - T x 2) = 0 := by
    have := z1; simp only [form] at this; linear_combination this
  have ny : T x ≠ 0 := T.map_ne_zero_iff.mpr nx
  have finish (i : Fin 4) (c : K) (e : T x = c • T (P i)) : ∃ i, ∃ c : K, c ≠ 0 ∧ x = c • P i :=
    ⟨i, c, fun z => ny (by rw [e, z, zero_smul]), T.injective (by rw [e, map_smul])⟩
  obtain ⟨r0, n0, h0⟩ := hT.zero
  obtain ⟨r1, n1, h1⟩ := hT.one
  obtain ⟨r2, n2, h2⟩ := hT.two
  rcases mul_eq_zero.mp e0 with a | a <;> rcases mul_eq_zero.mp e1 with b | b
  · refine finish 1 (T x 1 / r1) ?_
    rw [h1]; ext i; fin_cases i <;> simp [a, b, n1]
  · refine finish 0 (T x 0 / r0) ?_
    have c : T x 1 = 0 := by rw [sub_eq_zero.mp b, a]
    rw [h0]; ext i; fin_cases i <;> simp [a, c, n0]
  · refine finish 2 (T x 2 / r2) ?_
    have c : T x 1 = 0 := by rw [← sub_eq_zero.mp a, b]
    rw [h2]; ext i; fin_cases i <;> simp [b, c, n2]
  · refine finish 3 (T x 2) ?_
    have c : T x 1 = T x 2 := sub_eq_zero.mp b
    have d : T x 0 = T x 2 := (sub_eq_zero.mp a).trans c
    rw [hT.three]; ext i; fin_cases i <;> simp [c, d]

lemma no_common_zero [CharZero K] {P : Fin 4 → Vec K} (h : General P)
    {l : Submodule K (Vec K)} (off : ∀ i, P i ∉ l) {x : Vec K} (hx : x ∈ l) (nx : x ≠ 0) :
    ∃ q ∈ through P, eval x q ≠ 0 := by
  by_contra! z
  obtain ⟨i, c, hc, rfl⟩ := common_zero h nx z
  exact off i ((l.smul_mem_iff hc).mp hx)

/-! ### Step 2: the restriction to the line -/

/-- The coefficients of `q(s z' + t z)` as a form in `s` and `t`. -/
def restr (z' z : Vec K) (q : Poly K) : Fin 3 → K :=
  ![eval z' q, eval (z' + z) q - eval z' q - eval z q, eval z q]

lemma val_restr [CharZero K] {q : Poly K} (h : q.IsHomogeneous 2) (z' z : Vec K)
    (w : Fin 2 → K) : val (restr z' z q) w = eval (w 0 • z' + w 1 • z) q := by
  obtain ⟨B, sym, ev, -⟩ := bilinear h
  simp only [val, restr, Matrix.cons_val, ev, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  linear_combination (w 0 * w 1 - w 0 * w 1) * sym z z'

/-- `z'` and `z` are different points of the line `l`. -/
structure Coord (l : Submodule K (Vec K)) (z' z : Vec K) : Prop where
  ind : LinearIndependent K ![z', z]
  span : l = Submodule.span K {z', z}

lemma Coord.mem {l : Submodule K (Vec K)} {z' z : Vec K} (h : Coord l z' z) {x : Vec K} :
    x ∈ l ↔ ∃ w : Fin 2 → K, x = w 0 • z' + w 1 • z := by
  rw [h.span, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, e⟩; exact ⟨![a, b], e.symm⟩
  · rintro ⟨w, e⟩; exact ⟨w 0, w 1, e.symm⟩

lemma Coord.zero {l : Submodule K (Vec K)} {z' z : Vec K} (h : Coord l z' z) {w : Fin 2 → K} :
    w 0 • z' + w 1 • z = 0 ↔ w = 0 := by
  constructor
  · intro e
    obtain ⟨a, b⟩ := LinearIndependent.pair_iff.mp h.ind _ _ e
    ext i; fin_cases i <;> assumption
  · rintro rfl; simp

/-- Every point of a line is the second of two coordinate points. -/
lemma coord {l : Submodule K (Vec K)} (h : IsLine l) {z : Vec K} (hz : z ∈ l) (nz : z ≠ 0) :
    ∃ z', Coord l z' z := by
  obtain ⟨z', hz', n⟩ : ∃ z' ∈ l, z' ∉ Submodule.span K {z} := by
    by_contra! le
    have := Submodule.finrank_mono (show l ≤ Submodule.span K {z} from le)
    rw [finrank_span_singleton nz, show finrank K l = 2 from h] at this
    omega
  have ind : LinearIndependent K ![z', z] := by
    rw [LinearIndependent.pair_symm_iff, LinearIndependent.pair_iff' nz]
    exact fun a e => n (Submodule.mem_span_singleton.mpr ⟨a, e⟩)
  refine ⟨z', ind, (eq_of_le_line (span_pair_isLine ind) h (Submodule.span_le.mpr ?_)).symm⟩
  rintro _ (rfl | rfl) <;> assumption

/-- A form in two variables over an algebraically closed field has a zero. -/
lemma binary_zero [IsAlgClosed K] [CharZero K] (f : Fin 3 → K) : ∃ w, w ≠ 0 ∧ val f w = 0 := by
  by_cases h : f = 0
  · exact ⟨![1, 0], one_ne, by simp [h, val]⟩
  · obtain ⟨c, u, u', -, hu, -, rfl⟩ := factor h
    exact ⟨u, hu, by rw [val_prod]; ring⟩

lemma line_zero [IsAlgClosed K] [CharZero K] {q : Poly K} (h : q.IsHomogeneous 2)
    {l : Submodule K (Vec K)} (hl : IsLine l) : ∃ z ∈ l, z ≠ 0 ∧ eval z q = 0 := by
  obtain ⟨z, hz, nz⟩ := (Submodule.ne_bot_iff l).mp (by
    rintro rfl; rw [IsLine, finrank_bot] at hl; omega)
  obtain ⟨z', c⟩ := coord hl hz nz
  obtain ⟨w, nw, e⟩ := binary_zero (restr z' z q)
  exact ⟨_, c.mem.mpr ⟨w, rfl⟩, c.zero.not.mpr nw, (val_restr h z' z w).symm.trans e⟩

/-- Two forms that are not proportional span the space of dimension 2. -/
lemma pencil_span [CharZero K] {P : Fin 4 → Vec K} (h : General P) {q q' : Poly K}
    (hq : q ∈ through P) (hq' : q' ∈ through P) (ind : LinearIndependent K ![q, q']) {p : Poly K}
    (hp : p ∈ through P) : ∃ a b : K, p = a • q + b • q' := by
  have d := through_finrank h
  have : FiniteDimensional K (through P) := FiniteDimensional.of_finrank_eq_succ d
  have e : Submodule.span K (Set.range ![q, q']) = through P := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
    · rw [finrank_span_eq_card ind, d, Fintype.card_fin]
  rw [← e, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at hp
  obtain ⟨a, b, e⟩ := hp
  exact ⟨a, b, e.symm⟩

lemma pencil_other [CharZero K] {P : Fin 4 → Vec K} (h : General P) {q : Poly K}
    (nq : q ≠ 0) : ∃ q' ∈ through P, LinearIndependent K ![q, q'] := by
  obtain ⟨q', hq', n⟩ : ∃ q' ∈ through P, q' ∉ Submodule.span K {q} := by
    by_contra! le
    have := Submodule.finrank_mono (show through P ≤ Submodule.span K {q} from le)
    rw [finrank_span_singleton nq, through_finrank h] at this
    omega
  refine ⟨q', hq', ?_⟩
  rw [LinearIndependent.pair_iff' nq]
  exact fun a e => n (Submodule.mem_span_singleton.mpr ⟨a, e⟩)

/-- Step 2: no form through the four points other than 0 is 0 on the line. -/
theorem restriction_injective [IsAlgClosed K] [CharZero K] {P : Fin 4 → Vec K} (h : General P)
    {l : Submodule K (Vec K)} (hl : IsLine l) (off : ∀ i, P i ∉ l) {q : Poly K}
    (hq : q ∈ through P) (nq : q ≠ 0) : ¬ ZeroOn q l := by
  intro zero
  obtain ⟨q', hq', ind⟩ := pencil_other h nq
  obtain ⟨z, hz, nz, e⟩ := line_zero hq'.1 hl
  obtain ⟨p, hp, n⟩ := no_common_zero h off hz nz
  obtain ⟨a, b, rfl⟩ := pencil_span h hq hq' ind hp
  exact n (by simp [smul_eval, zero z hz, e])

/-! ### Step 3: two squares -/

/-- A form in two variables has exactly one zero if its discriminant is 0. -/
lemma one_zero_iff [IsAlgClosed K] [CharZero K] {f : Fin 3 → K} (h : f ≠ 0) :
    (∃ w, w ≠ 0 ∧ val f w = 0 ∧ ∀ w', w' ≠ 0 → val f w' = 0 → ∃ c : K, w' = c • w) ↔
      f 1 ^ 2 = 4 * f 0 * f 2 := by
  obtain ⟨c, u, u', hc, hu, hu', rfl⟩ := factor h
  have d := disc_prod c u u'
  constructor
  · rintro ⟨w, -, -, only⟩
    obtain ⟨a, rfl⟩ := only u hu (by rw [val_prod]; ring)
    obtain ⟨b, rfl⟩ := only u' hu' (by rw [val_prod]; ring)
    simp only [Pi.smul_apply _ w, smul_eq_mul] at d
    linear_combination d
  · intro e
    rw [e, sub_self, eq_comm, sq_eq_zero_iff, mul_eq_zero] at d
    obtain ⟨a, -, rfl⟩ := proportional hu hu' (sub_eq_zero.mp (d.resolve_left hc))
    refine ⟨u, hu, by rw [val_prod]; ring, fun w' nw' z => ?_⟩
    rcases (zeros hc hu hu' nw').mp z with ⟨b, -, e⟩ | ⟨b, -, e⟩
    · exact ⟨b, e⟩
    · exact ⟨b * a, by rw [e, smul_smul]⟩

theorem touches_iff [IsAlgClosed K] [CharZero K] {q : Poly K} (h : q.IsHomogeneous 2)
    {l : Submodule K (Vec K)} {z' z : Vec K} (c : Coord l z' z) (nz : ¬ ZeroOn q l) :
    Touches q l ↔ restr z' z q 1 ^ 2 = 4 * restr z' z q 0 * restr z' z q 2 := by
  have nf : restr z' z q ≠ 0 := by
    intro e
    apply nz
    intro x hx
    obtain ⟨w, rfl⟩ := c.mem.mp hx
    rw [← val_restr h, e]; simp [val]
  rw [← one_zero_iff nf, Touches, and_iff_right nz]
  constructor
  · rintro ⟨x, hx, nx, ex, only⟩
    obtain ⟨w, rfl⟩ := c.mem.mp hx
    refine ⟨w, c.zero.not.mp nx, (val_restr h ..).trans ex, fun w' nw' ew' => ?_⟩
    obtain ⟨a, e⟩ := only _ (c.mem.mpr ⟨w', rfl⟩) (c.zero.not.mpr nw')
      ((val_restr h ..).symm.trans ew')
    refine ⟨a, sub_eq_zero.mp (c.zero.mp ?_)⟩
    have : w' 0 • z' + w' 1 • z - a • (w 0 • z' + w 1 • z) = 0 := sub_eq_zero.mpr e
    rw [← this]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    module
  · rintro ⟨w, nw, ew, only⟩
    refine ⟨_, c.mem.mpr ⟨w, rfl⟩, c.zero.not.mpr nw, (val_restr h ..).symm.trans ew, ?_⟩
    intro x hx nx ex
    obtain ⟨w', rfl⟩ := c.mem.mp hx
    obtain ⟨a, rfl⟩ := only w' (c.zero.not.mp nx) ((val_restr h ..).trans ex)
    exact ⟨a, by simp only [Pi.smul_apply, smul_eq_mul]; module⟩

lemma restr_linear (z' z : Vec K) (a b : K) (q q' : Poly K) :
    restr z' z (a • q + b • q') = a • restr z' z q + b • restr z' z q' := by
  ext i; fin_cases i <;> simp [restr, smul_eval]; ring

/-- The discriminant of `λf + μg` is a quadratic form in `λ, μ`, so some form touches. -/
theorem some_touches [IsAlgClosed K] [CharZero K] {P : Fin 4 → Vec K} (h : General P)
    {l : Submodule K (Vec K)} (hl : IsLine l) (off : ∀ i, P i ∉ l) :
    ∃ q ∈ through P, q ≠ 0 ∧ Touches q l := by
  have d := through_finrank h
  obtain ⟨q, hq, nq⟩ := (Submodule.ne_bot_iff (through P)).mp (by
    intro e; rw [e, finrank_bot] at d; omega)
  obtain ⟨q', hq', ind⟩ := pencil_other h nq
  obtain ⟨z, hz, nz, -⟩ := line_zero hq.1 hl
  obtain ⟨z', c⟩ := coord hl hz nz
  let f := restr z' z q
  let g := restr z' z q'
  obtain ⟨w, nw, e⟩ := binary_zero ![f 1 ^ 2 - 4 * f 0 * f 2,
    2 * f 1 * g 1 - 4 * (f 0 * g 2 + g 0 * f 2), g 1 ^ 2 - 4 * g 0 * g 2]
  have hp : w 0 • q + w 1 • q' ∈ through P :=
    add_mem (Submodule.smul_mem _ _ hq) (Submodule.smul_mem _ _ hq')
  have np : w 0 • q + w 1 • q' ≠ 0 := by
    intro e
    obtain ⟨a, b⟩ := LinearIndependent.pair_iff.mp ind _ _ e
    exact nw (by ext i; fin_cases i <;> assumption)
  refine ⟨_, hp, np, (touches_iff hp.1 c (restriction_injective h hl off hp np)).mpr ?_⟩
  rw [restr_linear]
  simp only [val, Matrix.cons_val] at e
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination e

/-- Step 3: exactly two conics through the four points touch the line. -/
theorem two_conics [IsAlgClosed K] [CharZero K] {P : Fin 4 → Vec K} (h : General P)
    {l : Submodule K (Vec K)} (hl : IsLine l) (off : ∀ i, P i ∉ l) :
    (touching P l).encard = 2 := by
  have two : (2 : K) ≠ 0 := two_ne_zero
  have four : (4 : K) ≠ 0 := by norm_num
  obtain ⟨q₁, h₁, n₁, t₁⟩ := some_touches h hl off
  -- coordinates in which the square is `α s²`
  obtain ⟨z, hz, nz, ez, only⟩ := t₁.2
  obtain ⟨z', c⟩ := coord hl hz nz
  have d₁ := (touches_iff h₁.1 c t₁.1).mp t₁
  let α := restr z' z q₁ 0
  have r2 : restr z' z q₁ 2 = 0 := ez
  have r1 : restr z' z q₁ 1 = 0 := by simpa [r2] using d₁
  have nα : α ≠ 0 := by
    intro e
    apply t₁.1
    intro x hx
    obtain ⟨w, rfl⟩ := c.mem.mp hx
    rw [← val_restr h₁.1, val, r1, r2, show restr z' z q₁ 0 = 0 from e]; ring
  -- the second element of the basis becomes `β st + γ t²`
  obtain ⟨p, hp, ind'⟩ := pencil_other h n₁
  let δ := restr z' z p 0
  let q₂ := (-(δ / α)) • q₁ + (1 : K) • p
  have h₂ : q₂ ∈ through P := add_mem (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ hp)
  have ind : LinearIndependent K ![q₁, q₂] := by
    rw [LinearIndependent.pair_iff] at ind' ⊢
    intro a b e
    have := ind' (a - b * (δ / α)) b (by rw [← e]; simp only [q₂]; module)
    exact ⟨by simpa [this.2] using this.1, this.2⟩
  let β := restr z' z q₂ 1
  let γ := restr z' z q₂ 2
  have s0 : restr z' z q₂ 0 = 0 := by
    simp only [q₂, restr_linear, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change -(δ / α) * α + 1 * δ = 0
    field_simp; ring
  have nγ : γ ≠ 0 := by
    intro e
    obtain ⟨q, hq, n⟩ := no_common_zero h off hz nz
    obtain ⟨a, b, rfl⟩ := pencil_span h h₁ h₂ ind hq
    have e' : eval z q₂ = 0 := e
    exact n (by simp [smul_eval, ez, e'])
  -- the discriminant is `μ(β²μ - 4αγλ)`
  have disc (a b : K) (n : a • q₁ + b • q₂ ≠ 0) :
      Touches (a • q₁ + b • q₂) l ↔ b * (β ^ 2 * b - 4 * α * γ * a) = 0 := by
    have m : a • q₁ + b • q₂ ∈ through P :=
      add_mem (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)
    rw [touches_iff m.1 c (restriction_injective h hl off m n), restr_linear]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, r1, r2, s0]
    change (a * 0 + b * β) ^ 2 = 4 * (a * α + b * 0) * (a * 0 + b * γ) ↔ _
    constructor <;> intro e <;> linear_combination e
  let q₃ := (β ^ 2) • q₁ + (4 * α * γ) • q₂
  have n₃ : q₃ ≠ 0 := by
    intro e
    have := (LinearIndependent.pair_iff.mp ind _ _ e).2
    simp [nα, nγ] at this
  have h₃ : q₃ ∈ through P := add_mem (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)
  have t₃ : Touches q₃ l := (disc _ _ n₃).mpr (by ring)
  have ne : Submodule.span K {q₁} ≠ Submodule.span K {q₃} := by
    intro e
    have : q₃ ∈ Submodule.span K {q₁} := e ▸ Submodule.mem_span_singleton_self q₃
    obtain ⟨a, ea⟩ := Submodule.mem_span_singleton.mp this
    have := (LinearIndependent.pair_iff.mp ind (β ^ 2 - a) (4 * α * γ) (by
      rw [sub_smul, ea]; simp only [q₃]; abel)).2
    simp [nα, nγ] at this
  have set : touching P l = {Submodule.span K {q₁}, Submodule.span K {q₃}} := by
    ext W
    constructor
    · rintro ⟨q, hq, nq, tq, rfl⟩
      obtain ⟨a, b, rfl⟩ := pencil_span h h₁ h₂ ind hq
      rcases mul_eq_zero.mp ((disc a b nq).mp tq) with e | e
      · left
        subst e
        have na : a ≠ 0 := by rintro rfl; simp at nq
        rw [zero_smul, add_zero]
        exact Submodule.span_singleton_smul_eq (IsUnit.mk0 a na) q₁
      · right
        have nb : b ≠ 0 := by
          rintro rfl
          have : a = 0 := by simpa [nα, nγ] using e
          simp [this] at nq
        have k : a • q₁ + b • q₂ = (b / (4 * α * γ)) • q₃ := by
          simp only [q₃, smul_add, smul_smul]
          congr 2
          · field_simp; linear_combination -e
          · field_simp
        rw [k]
        exact Submodule.span_singleton_smul_eq
          (IsUnit.mk0 _ (div_ne_zero nb (by simp [nα, nγ]))) q₃
    · rintro (rfl | rfl)
      exacts [⟨q₁, h₁, n₁, t₁, rfl⟩, ⟨q₃, h₃, n₃, t₃, rfl⟩]
  rw [set, Set.encard_pair ne]

/-! ### Step 4: smooth conics -/

/-- The determinant of the partial derivatives of `a yz + b zx + c xy` is `2abc`. -/
theorem smooth_member [CharZero K] {T : Vec K ≃ₗ[K] Vec K} {a c : K}
    (h : a ≠ 0 ∧ a - c ≠ 0 ∧ c ≠ 0) : Smooth (member T a c) := by
  intro x hx
  have two : (2 : K) ≠ 0 := two_ne_zero
  have polar (y : Vec K) := (critical_iff (member_homogeneous T a c) x).mp hx (T.symm y)
  simp only [eval_member, map_add, T.apply_symm_apply] at polar
  have e0 := polar (Pi.single 0 1)
  have e1 := polar (Pi.single 1 1)
  have e2 := polar (Pi.single 2 1)
  simp [form] at e0 e1 e2
  obtain ⟨ha, hb, hc⟩ := h
  apply T.injective
  rw [map_zero]
  ext i
  fin_cases i
  · change T x 0 = 0
    apply (mul_eq_zero.mp (show 2 * (a - c) * c * T x 0 = 0 by
      linear_combination a * e0 + (a - c) * e1 + c * e2)).resolve_left (by simp [two, hb, hc])
  · change T x 1 = 0
    apply (mul_eq_zero.mp (show 2 * a * c * T x 1 = 0 by
      linear_combination a * e0 + (a - c) * e1 - c * e2)).resolve_left (by simp [two, ha, hc])
  · change T x 2 = 0
    apply (mul_eq_zero.mp (show 2 * a * (a - c) * T x 2 = 0 by
      linear_combination a * e0 - (a - c) * e1 + c * e2)).resolve_left (by simp [two, ha, hb])

/-- Two different lines of the plane have exactly one common point. -/
lemma inf_lines {M N : Submodule K (Vec K)} (hM : IsLine M) (hN : IsLine N) (ne : M ≠ N) :
    finrank K ↥(M ⊓ N) = 1 := by
  have s := Submodule.finrank_sup_add_finrank_inf_eq M N
  have lt : M < M ⊔ N := by
    refine lt_of_le_of_ne le_sup_left fun e => ne ?_
    exact (eq_of_le_line hN hM (e ▸ le_sup_right)).symm
  have a := Submodule.finrank_lt_finrank_of_lt lt
  have b := (M ⊔ N).finrank_le
  simp only [finrank_fin_fun] at b
  have cM : finrank K M = 2 := hM
  have cN : finrank K N = 2 := hN
  rw [cM, cN] at s
  rw [cM] at a
  omega

lemma multiple {W : Submodule K (Vec K)} (h : finrank K W = 1) {d x : Vec K} (hd : d ∈ W)
    (nd : d ≠ 0) (hx : x ∈ W) : ∃ c : K, x = c • d := by
  have n : (⟨d, hd⟩ : W) ≠ 0 := fun e => nd (congrArg Subtype.val e)
  obtain ⟨c, e⟩ := (finrank_eq_one_iff_of_ne_zero' _ n).mp h ⟨x, hx⟩
  exact ⟨c, (congrArg Subtype.val e).symm⟩

lemma point {W : Submodule K (Vec K)} (h : finrank K W = 1) : ∃ d ∈ W, d ≠ 0 :=
  (Submodule.ne_bot_iff W).mp (by rintro rfl; simp at h)

/-- A product of the equations of `P_iP_j` and `P_kP_l` is not smooth, and it touches the line
exactly if the line contains the common point of the two lines. -/
theorem product [IsAlgClosed K] [CharZero K] {P : Fin 4 → Vec K} (h : General P)
    {l : Submodule K (Vec K)} (hl : IsLine l) (off : ∀ i, P i ∉ l) {q : Poly K}
    (hq : q ∈ through P) (nq : q ≠ 0) (f g : Vec K →ₗ[K] K) (e : ∀ x, eval x q = f x * g x)
    {i j k m : Fin 4} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (km : k ≠ m)
    (fi : f (P i) = 0) (fj : f (P j) = 0) (gk : g (P k) = 0) (gm : g (P m) = 0) :
    finrank K (diagonal P i j k m) = 1 ∧ ¬ Smooth q ∧ (Touches q l ↔ diagonal P i j k m ≤ l) := by
  have nz := restriction_injective h hl off hq nq
  have nf : f ≠ 0 := by rintro rfl; exact nz fun x _ => by simp [e]
  have ng : g ≠ 0 := by rintro rfl; exact nz fun x _ => by simp [e]
  have lM := span_pair_isLine (h.pair ij)
  have lN := span_pair_isLine (h.pair km)
  have eM : Submodule.span K {P i, P j} = LinearMap.ker f :=
    eq_of_le_line lM (ker_isLine nf) (Submodule.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption))
  have eN : Submodule.span K {P k, P m} = LinearMap.ker g :=
    eq_of_le_line lN (ker_isLine ng) (Submodule.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption))
  have mi : P i ∈ Submodule.span K {P i, P j} := Submodule.subset_span (by simp)
  have mj : P j ∈ Submodule.span K {P i, P j} := Submodule.subset_span (by simp)
  have mk : P k ∈ Submodule.span K {P k, P m} := Submodule.subset_span (by simp)
  have ne : Submodule.span K {P i, P j} ≠ Submodule.span K {P k, P m} := fun s =>
    h.2 i j k ij ik jk _ lM ⟨mi, mj, s ▸ mk⟩
  have one : finrank K (diagonal P i j k m) = 1 := inf_lines lM lN ne
  obtain ⟨d, hd, nd⟩ := point one
  have fd : f d = 0 := by have := hd.1; rw [eM] at this; exact this
  have gd : g d = 0 := by have := hd.2; rw [eN] at this; exact this
  -- neither of the two lines is `l`
  have oneM := inf_lines hl lM fun s => off i (s ▸ mi)
  have oneN := inf_lines hl lN fun s => off k (s ▸ mk)
  refine ⟨one, fun smooth => nd (smooth d ((critical_iff hq.1 d).mpr fun v => ?_)), ?_, ?_⟩
  · simp [e, fd, gd]
  · rintro ⟨-, z, hz, nz', ez, only⟩
    obtain ⟨a, ha, na⟩ := point oneM
    obtain ⟨b, hb, nb⟩ := point oneN
    have fa : f a = 0 := by have := ha.2; rw [eM] at this; exact this
    have gb : g b = 0 := by have := hb.2; rw [eN] at this; exact this
    obtain ⟨s, es⟩ := only a ha.1 na (by rw [e, fa, zero_mul])
    obtain ⟨t, et⟩ := only b hb.1 nb (by rw [e, gb, mul_zero])
    have ns : s ≠ 0 := by rintro rfl; exact na (by rw [es, zero_smul])
    have nt : t ≠ 0 := by rintro rfl; exact nb (by rw [et, zero_smul])
    have dz : z ∈ diagonal P i j k m :=
      ⟨(Submodule.smul_mem_iff _ ns).mp (es ▸ ha.2), (Submodule.smul_mem_iff _ nt).mp (et ▸ hb.2)⟩
    intro x hx
    obtain ⟨c, rfl⟩ := multiple one dz nz' hx
    exact l.smul_mem c hz
  · intro le
    refine ⟨nz, d, le hd, nd, by rw [e, fd, zero_mul], fun z hz _ ez => ?_⟩
    rcases mul_eq_zero.mp ((e z).symm.trans ez) with s | s
    · exact multiple oneM ⟨le hd, hd.1⟩ nd ⟨hz, by rw [eM]; exact s⟩
    · exact multiple oneN ⟨le hd, hd.2⟩ nd ⟨hz, by rw [eN]; exact s⟩

lemma touches_smul {q : Poly K} {l : Submodule K (Vec K)} {c : K} (hc : c ≠ 0) :
    Touches (c • q) l ↔ Touches q l := by
  simp [Touches, ZeroOn, smul_eval, hc]

/-- Step 4: the conics that touch the line are smooth if and only if the line contains none of
the three diagonal points. -/
theorem all_smooth [IsAlgClosed K] [CharZero K] {P : Fin 4 → Vec K} (h : General P)
    {l : Submodule K (Vec K)} (hl : IsLine l) (off : ∀ i, P i ∉ l) :
    (finrank K (diagonal P 0 1 2 3) = 1 ∧ finrank K (diagonal P 0 2 1 3) = 1 ∧
      finrank K (diagonal P 0 3 1 2) = 1) ∧
    ((∀ q ∈ through P, q ≠ 0 → Touches q l → Smooth q) ↔
      ¬ diagonal P 0 1 2 3 ≤ l ∧ ¬ diagonal P 0 2 1 3 ≤ l ∧ ¬ diagonal P 0 3 1 2 ≤ l) := by
  obtain ⟨T, hT⟩ := frame h
  let y (i : Fin 3) : Vec K →ₗ[K] K := (LinearMap.proj i).comp (T : Vec K →ₗ[K] Vec K)
  have hy (i x) : y i x = T x i := rfl
  have mem (a c : K) : member T a c ∈ through P := (through_iff hT).mpr ⟨a, c, rfl⟩
  have n₁ : member T 1 0 ≠ 0 := fun e => one_ne_zero (member_eq_zero e).1
  have n₂ : member T 1 1 ≠ 0 := fun e => one_ne_zero (member_eq_zero e).1
  have n₃ : member T 0 1 ≠ 0 := fun e => one_ne_zero (member_eq_zero e).2
  obtain ⟨r0, m0, h0⟩ := hT.zero
  obtain ⟨r1, m1, h1⟩ := hT.one
  obtain ⟨r2, m2, h2⟩ := hT.two
  have h3 := hT.three
  -- `z(x-y)`, `y(x-z)` and `x(y-z)`
  obtain ⟨d₁, s₁, t₁⟩ := product h hl off (mem 1 0) n₁ (y 2) (y 0 - y 1)
    (fun x => by simp only [eval_member, form, LinearMap.sub_apply, hy]; ring)
    (i := 0) (j := 1) (k := 2) (m := 3) (by decide) (by decide) (by decide) (by decide)
    (by simp [hy, h0]) (by simp [hy, h1]) (by simp [hy, h2]) (by simp [hy, h3])
  obtain ⟨d₂, s₂, t₂⟩ := product h hl off (mem 1 1) n₂ (y 1) (y 0 - y 2)
    (fun x => by simp only [eval_member, form, LinearMap.sub_apply, hy]; ring)
    (i := 0) (j := 2) (k := 1) (m := 3) (by decide) (by decide) (by decide) (by decide)
    (by simp [hy, h0]) (by simp [hy, h2]) (by simp [hy, h1]) (by simp [hy, h3])
  obtain ⟨d₃, s₃, t₃⟩ := product h hl off (mem 0 1) n₃ (y 1 - y 2) (y 0)
    (fun x => by simp only [eval_member, form, LinearMap.sub_apply, hy]; ring)
    (i := 0) (j := 3) (k := 1) (m := 2) (by decide) (by decide) (by decide) (by decide)
    (by simp [hy, h0]) (by simp [hy, h3]) (by simp [hy, h1]) (by simp [hy, h2])
  refine ⟨⟨d₁, d₂, d₃⟩, ?_, ?_⟩
  · intro all
    exact ⟨fun le => s₁ (all _ (mem 1 0) n₁ (t₁.mpr le)),
      fun le => s₂ (all _ (mem 1 1) n₂ (t₂.mpr le)), fun le => s₃ (all _ (mem 0 1) n₃ (t₃.mpr le))⟩
  · rintro ⟨u₁, u₂, u₃⟩ q hq nq tq
    obtain ⟨a, c, rfl⟩ := (through_iff hT).mp hq
    apply smooth_member
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have nc : c ≠ 0 := by rintro rfl; apply nq; rw [member_linear]; simp
      rw [member_linear, zero_smul, zero_add, touches_smul nc] at tq
      exact u₃ (t₃.mp tq)
    · intro e
      obtain rfl := sub_eq_zero.mp e
      have na : a ≠ 0 := by rintro rfl; apply nq; rw [member_linear]; simp
      have k : member T a a = a • member T 1 1 := by
        rw [member_linear, member_linear T 1 1, one_smul, one_smul, smul_add]
      rw [k, touches_smul na] at tq
      exact u₂ (t₂.mp tq)
    · rintro rfl
      have na : a ≠ 0 := by rintro rfl; apply nq; rw [member_linear]; simp
      rw [member_linear, zero_smul, add_zero, touches_smul na] at tq
      exact u₁ (t₁.mp tq)

/-- `geo.classical-varieties.chow.proof`. For any four points, no three on a line, and any line
that contains none of them: (a) exactly two conics are 0 at the four points and touch the line;
(b) both are smooth if and only if the line contains none of the three points in which `P_iP_j`
meets `P_kP_l`. -/
theorem chow [IsAlgClosed K] [CharZero K] {P : Fin 4 → Vec K} (h : General P)
    {l : Submodule K (Vec K)} (hl : IsLine l) (off : ∀ i, P i ∉ l) :
    (touching P l).encard = 2 ∧
    (finrank K (diagonal P 0 1 2 3) = 1 ∧ finrank K (diagonal P 0 2 1 3) = 1 ∧
      finrank K (diagonal P 0 3 1 2) = 1) ∧
    ((∀ q ∈ through P, q ≠ 0 → Touches q l → Smooth q) ↔
      ¬ diagonal P 0 1 2 3 ≤ l ∧ ¬ diagonal P 0 2 1 3 ≤ l ∧ ¬ diagonal P 0 3 1 2 ≤ l) :=
  ⟨two_conics h hl off, all_smooth h hl off⟩

end Arche.Lessons.ClassicalVarieties.Chow
