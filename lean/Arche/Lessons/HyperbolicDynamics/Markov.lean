import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic
import Arche.Lessons.HyperbolicDynamics.Zeta

namespace Arche.Lessons.HyperbolicDynamics.Markov
open Function Filter Topology Set
open Zeta (σ)
noncomputable section

/-- The golden ratio. -/
def φ : ℝ := (1 + √5)/2
/-- Its inverse. -/
def q : ℝ := φ⁻¹

lemma φ_sq : φ^2 = φ + 1 := by
  have := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  unfold φ; nlinarith
lemma φ_lo : 1.6 < φ := by
  have : (2.2:ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold φ; linarith
lemma φ_hi : φ < 1.65 := by
  have : √5 < (2.3:ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold φ; linarith
lemma φ_pos : 0 < φ := by linarith [φ_lo]
lemma φq : φ * q = 1 := mul_inv_cancel₀ φ_pos.ne'
lemma q_eq : q = φ - 1 := by
  have h := φ_sq
  have : φ * (q - (φ-1)) = 0 := by rw [mul_sub, φq]; nlinarith
  linarith [(mul_eq_zero.mp this).resolve_left φ_pos.ne']
lemma q_sq : q^2 = 1 - q := by rw [q_eq]; nlinarith [φ_sq]
lemma q_pos : 0 < q := inv_pos.mpr φ_pos
lemma q_lt : q < 1 := by rw [q_eq]; linarith [φ_hi]

/-- The points `γ_{m,l}`, for real numbers `m`, `l`: the coordinates `m`, `l` of the plane. -/
def coord (m l : ℝ) : ℝ × ℝ := (m + l*φ, m - l*q)

/-- The group `Γ`. -/
def Γ : AddSubgroup (ℝ × ℝ) where
  carrier := {p | ∃ m l : ℤ, p = coord m l}
  zero_mem' := ⟨0, 0, by ext <;> simp [coord]⟩
  add_mem' := by
    rintro _ _ ⟨m,l,rfl⟩ ⟨m',l',rfl⟩
    exact ⟨m+m', l+l', by ext <;> simp [coord] <;> ring⟩
  neg_mem' := by
    rintro _ ⟨m,l,rfl⟩
    exact ⟨-m, -l, by ext <;> simp [coord] <;> ring⟩

/-- The linear map `B(x,y) = (φx, -y/φ)`. -/
def B : (ℝ × ℝ) →+ (ℝ × ℝ) where
  toFun p := (φ * p.1, -(q * p.2))
  map_zero' := by simp
  map_add' p r := by ext <;> simp <;> ring

/-- The inverse of `B`. -/
def B' : (ℝ × ℝ) →+ (ℝ × ℝ) where
  toFun p := (q * p.1, -(φ * p.2))
  map_zero' := by simp
  map_add' p r := by ext <;> simp <;> ring

lemma BB' (p : ℝ × ℝ) : B (B' p) = p := by
  have := φq
  ext <;> simp only [B, B', AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  · linear_combination p.1 * this
  · linear_combination p.2 * this
lemma B'B (p : ℝ × ℝ) : B' (B p) = p := by
  have := φq
  ext <;> simp only [B, B', AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  · linear_combination p.1 * this
  · linear_combination p.2 * this

/-- In the coordinates `m`, `l` the map `B` has the matrix with the rows `(0,1)`, `(1,1)`. -/
lemma B_coord (m l : ℝ) : B (coord m l) = coord l (m+l) := by
  have h := φ_sq
  have k := q_eq
  ext <;> simp only [B, coord, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  · linear_combination l * h
  · linear_combination l * q_sq

lemma B_Γ {p : ℝ × ℝ} : B p ∈ Γ ↔ p ∈ Γ := by
  constructor
  · rintro ⟨m,l,h⟩
    refine ⟨l-m, m, ?_⟩
    rw [← B'B p, h, ← B'B (coord ((l-m:ℤ):ℝ) m), B_coord]
    push_cast; congr 2; ring
  · rintro ⟨m,l,rfl⟩
    exact ⟨l, m+l, by rw [B_coord]; push_cast; rfl⟩

/-- The torus `ℝ²/Γ`. -/
abbrev T := (ℝ × ℝ) ⧸ Γ
abbrev mk (p : ℝ × ℝ) : T := QuotientAddGroup.mk p

lemma mk_eq {p r : ℝ × ℝ} : mk p = mk r ↔ r - p ∈ Γ := by
  rw [QuotientAddGroup.eq, neg_add_eq_sub]

/-- The map `f` of the torus that is induced by `B`. -/
def f : T ≃ T where
  toFun := QuotientAddGroup.map Γ Γ B fun _ h => B_Γ.mpr h
  invFun := QuotientAddGroup.map Γ Γ B' fun p h => B_Γ.mp (by rwa [BB'])
  left_inv := by rintro ⟨p⟩; exact congrArg mk (B'B p)
  right_inv := by rintro ⟨p⟩; exact congrArg mk (BB' p)

lemma f_mk (p : ℝ × ℝ) : f (mk p) = mk (B p) := rfl

/-- The rectangles `P₀` (`false`) and `P₁` (`true`). -/
def P (i : Bool) : Set (ℝ × ℝ) :=
  if i then Icc q 1 ×ˢ Icc (-q) 1 else Icc 0 q ×ˢ Icc (-φ) 1

lemma P0 : P false = Icc 0 q ×ˢ Icc (-φ) 1 := rfl
lemma P1 : P true = Icc q 1 ×ˢ Icc (-q) 1 := rfl
lemma P_closed (i : Bool) : IsClosed (P i) := by
  cases i
  · exact isClosed_Icc.prod isClosed_Icc
  · exact isClosed_Icc.prod isClosed_Icc

/-! ### Step 1: the next point above -/

/-- The height of the rectangle over `x`. -/
def H (x : ℝ) : ℝ := if x < q then φ^2 else φ

lemma H_ge (x : ℝ) : 1 ≤ H x := by unfold H; split_ifs <;> nlinarith [φ_lo, φ_sq]

/-- Step 1: among the points of the coset of `(x,y)` in the strip that are higher, the lowest one is
higher by `H x`. -/
theorem next {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    IsLeast {c' : ℝ | ∃ c, (c,c') ∈ Γ ∧ 0 ≤ x + c ∧ x + c < 1 ∧ 0 < c'} (H x) := by
  have lo := φ_lo
  have hi := φ_hi
  have qe := q_eq
  have sq := φ_sq
  constructor
  · unfold H
    split_ifs with h
    · refine ⟨2-φ, ⟨2, -1, ?_⟩, by linarith, by linarith, by nlinarith⟩
      ext <;> simp [coord] <;> linarith
    · refine ⟨1-φ, ⟨1, -1, ?_⟩, by linarith, by linarith, by linarith⟩
      ext <;> simp [coord] <;> linarith
  · rintro c' ⟨c,⟨m,l,e⟩,p0,p1,cp⟩
    simp only [coord, Prod.mk.injEq] at e
    obtain ⟨e1,e2⟩ := e
    have diff : c - c' = l * (2*φ-1) := by rw [e1, e2, qe]; ring
    have lneg : l ≤ 0 := by
      by_contra! hl
      have : (1:ℝ) ≤ l := by exact_mod_cast hl
      nlinarith
    have Hle : H x ≤ φ + 1 := by unfold H; split_ifs <;> linarith
    rcases (by omega : l = 0 ∨ l = -1 ∨ l ≤ -2) with rfl|rfl|hl
    · exfalso
      simp only [Int.cast_zero, zero_mul, add_zero, sub_zero] at e1 e2
      have a : (m:ℝ) < 1 := by linarith
      have b : (0:ℝ) < m := by linarith
      have a' : m < 1 := by exact_mod_cast a
      have b' : 0 < m := by exact_mod_cast b
      omega
    · push_cast at e1 e2
      have a : (m:ℝ) < 3 := by linarith
      have b : (0:ℝ) < m := by linarith
      have a' : m < 3 := by exact_mod_cast a
      have b' : 0 < m := by exact_mod_cast b
      rcases (by omega : m = 1 ∨ m = 2) with rfl|rfl
      · push_cast at e1 e2
        have : ¬ x < q := by linarith
        simp only [H, this, ite_false]
        linarith
      · push_cast at e1 e2; linarith
    · have : (l:ℝ) ≤ -2 := by exact_mod_cast hl
      nlinarith

/-! ### Step 2: the tiling -/

/-- The fundamental domain `D`. -/
def D : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 < 1 ∧ 1 - H p.1 ≤ p.2 ∧ p.2 < 1}

lemma height_zero {g : ℝ × ℝ} (hg : g ∈ Γ) (h : g.2 = 0) : g = 0 := by
  obtain ⟨m,l,rfl⟩ := hg
  simp only [coord] at h
  have l0 : l = 0 := by
    by_contra hl
    have hl' : (l:ℝ) ≠ 0 := by exact_mod_cast hl
    apply Real.goldenRatio_irrational
    refine ⟨(m:ℚ)/l + 1, ?_⟩
    push_cast
    change _ = φ
    have : q = m/l := by rw [eq_div_iff hl']; linarith
    rw [← this, q_eq]; ring
  subst l0
  simp only [Int.cast_zero, zero_mul, sub_zero] at h
  simp [coord, h]

/-- Step 2: two points of `D` in one coset are equal. -/
lemma D_unique {p r : ℝ × ℝ} (hp : p ∈ D) (hr : r ∈ D) (h : mk p = mk r) : p = r := by
  have main {p r : ℝ × ℝ} (hp : p ∈ D) (hr : r ∈ D) (h : r - p ∈ Γ) : ¬ 0 < (r-p).2 := by
    intro pos
    have := (next hp.1 hp.2.1).2 ⟨(r-p).1, h, by simpa using hr.1, by simpa using hr.2.1, pos⟩
    have a := hp.2.2.1
    have b := hr.2.2.2
    linarith
  have a := main hp hr (mk_eq.mp h)
  have b := main hr hp (mk_eq.mp h.symm)
  simp only [Prod.snd_sub] at a b
  have := height_zero (mk_eq.mp h) (by simp only [Prod.snd_sub]; linarith)
  exact (sub_eq_zero.mp this).symm

lemma mk_add {p g : ℝ × ℝ} (hg : g ∈ Γ) : mk (p+g) = mk p :=
  mk_eq.mpr (by simpa using Γ.neg_mem hg)

/-- Step 2: go up until the next point is at least at the height 1. -/
lemma up (k : ℕ) (p : ℝ × ℝ) (h0 : 0 ≤ p.1) (h1 : p.1 < 1) (h : p.2 < 1) (hk : 1 ≤ p.2 + k) :
    ∃ r ∈ D, mk r = mk p := by
  induction k generalizing p with
  | zero => simp at hk; linarith
  | succ k ih =>
    by_cases hd : 1 - H p.1 ≤ p.2
    · exact ⟨p, ⟨h0,h1,hd,h⟩, rfl⟩
    · obtain ⟨c,hc,a,b,_⟩ := (next h0 h1).1
      push_cast at hk
      obtain ⟨r,hr,e⟩ := ih (p + (c, H p.1)) a b (by simp; linarith)
        (by simp; linarith [H_ge p.1])
      exact ⟨r, hr, e.trans (mk_add hc)⟩

/-- Step 2: there is also a point below. -/
lemma down (k : ℕ) (p : ℝ × ℝ) (h0 : 0 ≤ p.1) (h1 : p.1 < 1) (hk : p.2 < 1 + k) :
    ∃ r : ℝ × ℝ, 0 ≤ r.1 ∧ r.1 < 1 ∧ r.2 < 1 ∧ mk r = mk p := by
  have lo := φ_lo
  have hi := φ_hi
  have qe := q_eq
  induction k generalizing p with
  | zero => exact ⟨p, h0, h1, by simpa using hk, rfl⟩
  | succ k ih =>
    push_cast at hk
    by_cases h : 2-φ ≤ p.1
    · have m : (φ-2, -(φ+1)) ∈ Γ := ⟨-2, 1, by ext <;> simp [coord] <;> linarith⟩
      obtain ⟨r,a,b,c,e⟩ := ih (p + (φ-2, -(φ+1))) (by simp; linarith) (by simp; linarith)
        (by simp; linarith)
      exact ⟨r, a, b, c, e.trans (mk_add m)⟩
    · have m : (φ-1, -φ) ∈ Γ := ⟨-1, 1, by ext <;> simp [coord] <;> linarith⟩
      obtain ⟨r,a,b,c,e⟩ := ih (p + (φ-1, -φ)) (by simp; linarith) (by simp; linarith)
        (by simp; linarith)
      exact ⟨r, a, b, c, e.trans (mk_add m)⟩

/-- Step 2: every coset has a point in `D`. -/
lemma D_exists (p : ℝ × ℝ) : ∃ r ∈ D, mk r = mk p := by
  have m : (-(⌊p.1⌋:ℝ), -(⌊p.1⌋:ℝ)) ∈ Γ := ⟨-⌊p.1⌋, 0, by ext <;> simp [coord]⟩
  have a := Int.floor_le p.1
  have b := Int.lt_floor_add_one p.1
  obtain ⟨k,hk⟩ := exists_nat_gt (p.2 - ⌊p.1⌋)
  obtain ⟨r,r0,r1,r2,e⟩ := down k (p + (-(⌊p.1⌋:ℝ), -(⌊p.1⌋:ℝ))) (by simp; linarith)
    (by simp; linarith) (by simp; linarith)
  obtain ⟨j,hj⟩ := exists_nat_gt (1 - r.2)
  obtain ⟨t,ht,e'⟩ := up j r r0 r1 r2 (by linarith)
  exact ⟨t, ht, (e'.trans e).trans (mk_add m)⟩

lemma D_sub {p : ℝ × ℝ} (h : p ∈ D) : ∃ i, p ∈ P i := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  have sq := φ_sq
  have qe := q_eq
  unfold H at h2
  split_ifs at h2 with hx
  · exact ⟨false, ⟨h0,hx.le⟩, by linarith, h3.le⟩
  · exact ⟨true, ⟨not_lt.mp hx,h1.le⟩, by linarith, h3.le⟩

/-- The interior of a rectangle lies in `D`, over the proper part of the unit interval. -/
lemma int_D {i : Bool} {p : ℝ × ℝ} (h : p ∈ interior (P i)) : p ∈ D ∧ (i = true ↔ q ≤ p.1) := by
  have sq := φ_sq
  have qe := q_eq
  have qp := q_pos
  have ql := q_lt
  cases i
  · rw [P0, interior_prod_eq, interior_Icc, interior_Icc] at h
    obtain ⟨⟨a,b⟩,c,d⟩ := h
    refine ⟨⟨a.le, by linarith, ?_, d⟩, by simpa using b⟩
    simp only [H, b, ite_true]; linarith
  · rw [P1, interior_prod_eq, interior_Icc, interior_Icc] at h
    obtain ⟨⟨a,b⟩,c,d⟩ := h
    refine ⟨⟨by linarith, b, ?_, d⟩, by simpa using a.le⟩
    simp only [H, a.le.not_gt, ite_false]; linarith

lemma int_unique {i j : Bool} {p r : ℝ × ℝ} (hp : p ∈ interior (P i)) (hr : r ∈ interior (P j))
    (h : mk p = mk r) : p = r ∧ i = j := by
  obtain ⟨a,b⟩ := int_D hp
  obtain ⟨c,d⟩ := int_D hr
  have e := D_unique a c h
  subst e
  exact ⟨rfl, Bool.eq_iff_iff.mpr (b.trans d.symm)⟩

/-- Part (a). -/
theorem tiling : (∀ p, ∃ g ∈ Γ, ∃ i, p ∈ (g + ·) '' P i) ∧
    ∀ g ∈ Γ, ∀ g' ∈ Γ, ∀ i i', (g,i) ≠ (g',i') →
      Disjoint (interior ((g + ·) '' P i)) (interior ((g' + ·) '' P i')) := by
  constructor
  · intro p
    obtain ⟨r,hr,e⟩ := D_exists p
    obtain ⟨i,hi⟩ := D_sub hr
    exact ⟨p-r, mk_eq.mp e, i, r, hi, by simp⟩
  · intro g hg g' hg' i i' ne
    have int (g : ℝ × ℝ) (i : Bool) : interior ((g + ·) '' P i) = (g + ·) '' interior (P i) :=
      ((Homeomorph.addLeft g).image_interior (P i)).symm
    rw [int, int, Set.disjoint_left]
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,e⟩
    simp only at e
    have c : mk a = mk b := by
      rw [← mk_add (p := a) hg, ← mk_add (p := b) hg', add_comm a, add_comm b, e]
    obtain ⟨ab,ii⟩ := int_unique ha hb c
    subst ab
    exact ne (Prod.ext (add_right_cancel e).symm ii)

/-! ### Step 3: the images -/

lemma image_box {a b c d : ℝ} :
    B '' (Icc a b ×ˢ Icc c d) = Icc (φ*a) (φ*b) ×ˢ Icc (-(q*d)) (-(q*c)) := by
  have fp := φ_pos
  have qp := q_pos
  have e (t : ℝ) : q*(φ*t) = t := by linear_combination t*φq
  have e' (t : ℝ) : φ*(-(q*t)) = -t := by linear_combination -t*φq
  ext p
  constructor
  · rintro ⟨r,⟨⟨h1,h2⟩,h3,h4⟩,rfl⟩
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp only [B, AddMonoidHom.coe_mk, ZeroHom.coe_mk] <;> nlinarith
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    refine ⟨B' p, ⟨⟨?_,?_⟩,?_,?_⟩, BB' p⟩ <;>
      simp only [B', AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    · linarith [mul_le_mul_of_nonneg_left h1 qp.le, e a]
    · linarith [mul_le_mul_of_nonneg_left h2 qp.le, e b]
    · linarith [mul_le_mul_of_nonneg_left h4 fp.le, e' c]
    · linarith [mul_le_mul_of_nonneg_left h3 fp.le, e' d]

/-- Part (b). -/
theorem images : B '' P false = Icc 0 1 ×ˢ Icc (-q) 1 ∧ P true ⊆ B '' P false ∧
    P false ∩ {p | -q ≤ p.2} ⊆ B '' P false ∧
    (· - coord 1 0) '' (B '' P true) = Icc 0 q ×ˢ Icc (-φ) (-q) ∧
    P false = (P false ∩ {p | -q ≤ p.2}) ∪ (· - coord 1 0) '' (B '' P true) := by
  have qp := q_pos
  have ql := q_lt
  have qe := q_eq
  have fq := φq
  have qs := q_sq
  have a : B '' P false = Icc 0 1 ×ˢ Icc (-q) 1 := by
    rw [P0, image_box, mul_zero, φq, mul_neg, neg_neg, mul_comm q φ, φq, mul_one]
  have b : (· - coord 1 0) '' (B '' P true) = Icc 0 q ×ˢ Icc (-φ) (-q) := by
    rw [P1, image_box]
    ext p
    constructor
    · rintro ⟨r,⟨⟨h1,h2⟩,h3,h4⟩,rfl⟩
      refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp [coord] <;> nlinarith
    · rintro ⟨⟨h1,h2⟩,h3,h4⟩
      refine ⟨p + coord 1 0, ⟨⟨?_,?_⟩,?_,?_⟩, by simp⟩ <;> simp [coord] <;> nlinarith
  refine ⟨a, ?_, ?_, b, ?_⟩
  · rw [a, P1]; exact prod_mono (Icc_subset_Icc_left qp.le) le_rfl
  · rw [a, P0]
    rintro p ⟨⟨h1,h2⟩,h3⟩
    exact ⟨⟨h1.1, h1.2.trans ql.le⟩, h3, h2.2⟩
  · rw [b, P0]
    ext p
    constructor
    · rintro ⟨h1,h2⟩
      rcases le_total (-q) p.2 with h|h
      · exact Or.inl ⟨⟨h1,h2⟩,h⟩
      · exact Or.inr ⟨h1,h2.1,h⟩
    · rintro (h|⟨h1,h2⟩)
      · exact h.1
      · exact ⟨h1, h2.1, by linarith [h2.2]⟩

/-! ### Step 3: the series -/

abbrev Seq := ℤ → Bool
/-- The symbols as numbers. -/
def dig (b : Bool) : ℝ := if b then 1 else 0

lemma dig_mem (b : Bool) : 0 ≤ dig b ∧ dig b ≤ 1 := by cases b <;> simp [dig]

/-- `∑ a_j r^j`. -/
def G (a : ℕ → Bool) (r : ℝ) : ℝ := ∑' j, dig (a j) * r^j

lemma G_summable (a : ℕ → Bool) {r : ℝ} (hr : |r| < 1) : Summable fun j => dig (a j) * r^j := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg r) hr) fun j => ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (dig_mem _).1]
  exact mul_le_of_le_one_left (by positivity) (dig_mem _).2

lemma G_step (a : ℕ → Bool) {r : ℝ} (hr : |r| < 1) :
    G a r = dig (a 0) + r * G (fun j => a (j+1)) r := by
  rw [G, (G_summable a hr).tsum_eq_zero_add, G, ← tsum_mul_left]
  simp only [pow_zero, mul_one, pow_succ]
  congr 2
  ext j; ring

lemma aq : |q| < 1 := by rw [abs_of_pos q_pos]; exact q_lt
lemma aq' : |-q| < 1 := by rw [abs_neg]; exact aq

/-- The sum of the even powers of `1/φ` is `φ`. -/
lemma even_sum : HasSum (fun i : ℕ => q^(2*i)) φ := by
  have h := hasSum_geometric_of_lt_one (r := q^2) (by positivity)
    (by rw [q_sq]; linarith [q_pos])
  have : (1 - q^2)⁻¹ = φ := by rw [q_sq, sub_sub_cancel, q, inv_inv]
  rw [this] at h
  simpa only [← pow_mul] using h

lemma pairs' (g : ℕ → ℝ) (s : Summable g) (h : ∀ i, g (2*i) + g (2*i+1) ≤ q^(2*i)) :
    ∑' j, g j ≤ φ := by
  have e : Summable fun i : ℕ => g (2*i) :=
    s.comp_injective (i := fun i : ℕ => 2*i) (fun _ _ h => by simpa using h)
  have o : Summable fun i : ℕ => g (2*i+1) :=
    s.comp_injective (i := fun i : ℕ => 2*i+1) (fun _ _ h => by simpa using h)
  rw [← tsum_even_add_odd e o, ← e.tsum_add o]
  exact hasSum_le h (e.add o).hasSum even_sum

/-- For each pair of neighbouring terms the sum is at most the first power. -/
lemma pairs (a : ℕ → Bool) (r : ℝ) (hr : |r| < 1)
    (h : ∀ i, dig (a (2*i)) * r^(2*i) + dig (a (2*i+1)) * r^(2*i+1) ≤ q^(2*i)) : G a r ≤ φ :=
  pairs' _ (G_summable a hr) h

/-- The sequences without two neighbouring ones. -/
def X : Set Seq := {s | ∀ k, ¬ (s k = true ∧ s (k+1) = true)}

lemma G_nonneg (a : ℕ → Bool) : 0 ≤ G a q :=
  tsum_nonneg fun _ => mul_nonneg (dig_mem _).1 (pow_nonneg q_pos.le _)

lemma G_le {a : ℕ → Bool} (ha : ∀ j, ¬ (a j = true ∧ a (j+1) = true)) : G a q ≤ φ := by
  refine pairs a q aq fun i => ?_
  have p : 0 < q^(2*i) := pow_pos q_pos _
  have h := ha (2*i)
  have ql := q_lt
  rw [pow_succ]
  cases h1 : a (2*i) <;> cases h2 : a (2*i+1) <;> simp_all [dig] <;> nlinarith

/-- With alternating signs only the even terms are positive. -/
lemma G_neg_le (a : ℕ → Bool) : G a (-q) ≤ φ := by
  refine pairs a (-q) aq' fun i => ?_
  have p : 0 < q^(2*i) := pow_pos q_pos _
  rw [Odd.neg_pow ⟨i,rfl⟩, Even.neg_pow ⟨i, by ring⟩, pow_succ]
  have b := dig_mem (a (2*i))
  have c := dig_mem (a (2*i+1))
  have : 0 ≤ dig (a (2*i+1)) * (q^(2*i) * q) := mul_nonneg c.1 (mul_pos p q_pos).le
  nlinarith

lemma G_neg_ge (a : ℕ → Bool) : -1 ≤ G a (-q) := by
  rw [G_step a aq']
  have := G_neg_le fun j => a (j+1)
  have b := dig_mem (a 0)
  nlinarith [φq, q_pos]

/-- The point `p(s)`, with the two series of the text. -/
def pt (s : Seq) : ℝ × ℝ :=
  (∑' j : ℕ, dig (s j) * (φ^(j+1))⁻¹, -∑' j : ℕ, dig (s (-(j:ℤ)-1)) * ((-φ)^j)⁻¹)

lemma pt_eq (s : Seq) : pt s = (q * G (fun j => s j) q, -G (fun j => s (-(j:ℤ)-1)) (-q)) := by
  ext
  · simp only [pt, G, ← tsum_mul_left]
    congr 1; ext j
    rw [← inv_pow, pow_succ]; simp only [q]; ring
  · simp only [pt, G]
    congr 2; ext j
    rw [← inv_pow, inv_neg]; rfl

/-- Step 3: `p(s)` lies in the rectangle with the number `s₀`. -/
lemma pt_mem {s : Seq} (hs : s ∈ X) : pt s ∈ P (s 0) := by
  have qp := q_pos
  have fq := φq
  have qe := q_eq
  have qs := q_sq
  rw [pt_eq]
  have x1 : G (fun j : ℕ => s j) q ≤ φ := G_le fun j => by exact_mod_cast hs j
  have x2 : G (fun j : ℕ => s (j+1:ℕ)) q ≤ φ := G_le fun j => by exact_mod_cast hs (j+1)
  have x0 := G_nonneg fun j : ℕ => s j
  have x3 := G_nonneg fun j : ℕ => s (j+1:ℕ)
  have x4 := G_step (fun j : ℕ => s j) aq
  have y1 := G_neg_le fun j : ℕ => s (-(j:ℤ)-1)
  have y2 := G_neg_ge fun j : ℕ => s (-(j:ℤ)-1)
  have y3 := G_neg_ge fun j : ℕ => s (-((j+1:ℕ):ℤ)-1)
  have y4 := G_step (fun j : ℕ => s (-(j:ℤ)-1)) aq'
  simp only [Nat.cast_zero] at x4
  simp only [Nat.cast_zero, neg_zero, zero_sub] at y4
  cases h : s 0
  · rw [h] at x4
    simp only [dig, Bool.false_eq_true, ite_false, zero_add] at x4
    refine ⟨⟨by positivity, ?_⟩, by simp only; linarith, by simp only; linarith⟩
    simp only
    rw [x4]
    nlinarith [mul_le_mul_of_nonneg_left x2 (mul_pos qp qp).le]
  · rw [h] at x4
    have h' : s (-1) = false := by
      have := hs (-1)
      simp only [neg_add_cancel, h, and_true] at this
      simpa using this
    rw [h'] at y4
    simp only [dig, ite_true] at x4
    simp only [dig, Bool.false_eq_true, ite_false, zero_add] at y4
    refine ⟨⟨?_, ?_⟩, ?_, by simp only; linarith⟩ <;> simp only
    · rw [x4]; nlinarith [mul_nonneg qp.le (mul_nonneg qp.le x3)]
    · nlinarith
    · rw [y4]; nlinarith

/-- Step 3: the equation `B p(s) - s₀ γ_{1,0} = p(σ s)`. -/
lemma pt_shift (s : Seq) : B (pt s) - dig (s 0) • coord 1 0 = pt (σ s) := by
  have fq := φq
  rw [pt_eq, pt_eq]
  have x := G_step (fun j : ℕ => s j) aq
  have y := G_step (fun j : ℕ => σ s (-(j:ℤ)-1)) aq'
  have e1 : (fun j : ℕ => σ s j) = fun j : ℕ => s (j+1:ℕ) := by
    funext j; simp only [σ]; push_cast; rfl
  have e2 : (fun j : ℕ => σ s (-((j+1:ℕ):ℤ)-1)) = fun j : ℕ => s (-(j:ℤ)-1) := by
    funext j; simp only [σ]; congr 1; push_cast; ring
  rw [e2] at y
  simp only [Nat.cast_zero] at x
  have e3 : σ s (-((0:ℕ):ℤ)-1) = s 0 := by simp [σ]
  rw [e3] at y
  rw [e1]
  ext
  · simp only [B, coord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    rw [x]
    linear_combination (dig (s 0) + q * G (fun j : ℕ => s (j+1:ℕ)) q) * fq
  · simp only [B, coord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    rw [y]; ring

/-! ### Step 4: the coding map -/

/-- The map `π`. -/
def π (s : X) : T := mk (pt s)

lemma pt_continuous : Continuous pt := by
  have dc (k : ℤ) : Continuous fun s : Seq => dig (s k) :=
    (continuous_of_discreteTopology (f := dig)).comp (continuous_apply k)
  have gc (e : ℕ → ℤ) {r : ℝ} (hr : |r| < 1) : Continuous fun s : Seq => G (fun j => s (e j)) r := by
    refine continuous_tsum (fun j => (dc (e j)).mul continuous_const)
      (summable_geometric_of_lt_one (abs_nonneg r) hr) fun j s => ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (dig_mem _).1]
    exact mul_le_of_le_one_left (by positivity) (dig_mem _).2
  rw [show pt = _ from funext pt_eq]
  exact (continuous_const.mul (gc (fun j => j) aq)).prodMk (gc (fun j => -(j:ℤ)-1) aq').neg

lemma π_continuous : Continuous π :=
  QuotientAddGroup.continuous_mk.comp (pt_continuous.comp continuous_subtypeVal)

lemma σ_X {s : Seq} (hs : s ∈ X) : σ s ∈ X := fun k => hs (k+1)

lemma dig_Γ (b : Bool) : dig b • coord 1 0 ∈ Γ := by
  cases b
  · simp [dig, Γ.zero_mem]
  · exact ⟨1, 0, by simp [dig]⟩

/-- Step 4: `π ∘ σ = f ∘ π`. -/
lemma π_σ (s : X) : π ⟨σ s, σ_X s.2⟩ = f (π s) := by
  change mk (pt (σ s)) = mk (B (pt s))
  rw [← pt_shift, sub_eq_add_neg, mk_add (Γ.neg_mem (dig_Γ _))]

/-- The shift by `k` places, for every integer `k`. -/
def sh (k : ℤ) (s : X) : X := ⟨fun j => s.1 (j+k), fun j => by
  have := s.2 (j+k); rwa [show j+k+1 = j+1+k by ring] at this⟩

lemma π_sh (k : ℤ) (s : X) : π (sh k s) = (f^k : Equiv.Perm T) (π s) := by
  have one (k : ℤ) : π (sh (k+1) s) = f (π (sh k s)) := by
    rw [← π_σ]
    congr 1
    apply Subtype.ext; funext j
    change s.1 (j+(k+1)) = s.1 (j+1+k)
    rw [show j+(k+1) = j+1+k by ring]
  induction k using Int.induction_on with
  | zero => simp [sh]
  | succ k ih => rw [one, ih, add_comm, zpow_add, zpow_one]; rfl
  | pred k ih =>
    apply f.injective
    rw [← one, sub_add_cancel, ih]
    change _ = (f * f^(-(k:ℤ)-1) : Equiv.Perm T) (π s)
    rw [← zpow_one_add]; congr 2; ring

/-- No point of the orbit of `z` lies on the boundary of a rectangle. -/
def Inner (z : T) : Prop := ∀ (k : ℤ) (i : Bool) (p : ℝ × ℝ), mk p = (f^k : Equiv.Perm T) z →
  p ∉ frontier (P i)

lemma inner_int {z : T} (hz : Inner z) {k : ℤ} {i : Bool} {p : ℝ × ℝ}
    (hp : mk p = (f^k : Equiv.Perm T) z) (h : p ∈ P i) : p ∈ interior (P i) := by
  by_contra hn
  exact hz k i p hp ⟨subset_closure h, hn⟩

/-! ### Step 5: the points inside -/

/-- A bounded solution of `e_k = r e_(k+1)` vanishes. -/
lemma zero_of_bounded {e : ℕ → ℝ} {C r : ℝ} (hr : |r| < 1) (hC : ∀ k, |e k| ≤ C)
    (h : ∀ k, e k = r * e (k+1)) : e 0 = 0 := by
  have it (k : ℕ) : e 0 = r^k * e k := by
    induction k with
    | zero => simp
    | succ k ih => rw [ih, h k]; ring
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hr).mul_const C
  rw [zero_mul] at t
  refine abs_nonpos_iff.mp (ge_of_tendsto' t fun k => ?_)
  rw [it k, abs_mul, abs_pow]
  gcongr; exact hC k

lemma G_bdd (a : ℕ → Bool) {r : ℝ} (hr : |r| < 1) : |G a r| ≤ (1-|r|)⁻¹ := by
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (hasSum_geometric_of_lt_one (abs_nonneg r) hr) fun j => ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (dig_mem _).1]
  exact mul_le_of_le_one_left (by positivity) (dig_mem _).2

/-- A bounded solution of `v_j = a_j + r v_(j+1)` is given by the series. -/
lemma series_of_bounded {a : ℕ → Bool} {v : ℕ → ℝ} {C r : ℝ} (hr : |r| < 1) (hC : ∀ k, |v k| ≤ C)
    (h : ∀ k, v k = dig (a k) + r * v (k+1)) : v 0 = G a r := by
  have := zero_of_bounded (e := fun k => v k - G (fun j => a (k+j)) r) (C := C + (1-|r|)⁻¹) hr
    (fun k => (abs_sub _ _).trans (add_le_add (hC k) (G_bdd _ hr))) (fun k => by
      rw [h k, G_step _ hr]
      have e : (fun j => a (k+(j+1))) = fun j => a (k+1+j) := by
        funext j; rw [show k+(j+1) = k+1+j by ring]
      rw [e, add_zero]
      ring)
  simpa [sub_eq_zero] using this

lemma P_bdd {i : Bool} {p : ℝ × ℝ} (h : p ∈ P i) : |p.1| ≤ 2 ∧ |p.2| ≤ 2 := by
  have a := φ_hi
  have b := q_pos
  have c := q_lt
  cases i
  · obtain ⟨⟨h1,h2⟩,h3,h4⟩ := h
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · obtain ⟨⟨h1,h2⟩,h3,h4⟩ := h
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Step 5: an inner point has exactly one preimage. -/
theorem unique_code {z : T} (hz : Inner z) : ∃! s : X, π s = z := by
  have rep (k : ℤ) : ∃ (p : ℝ × ℝ) (i : Bool), mk p = (f^k : Equiv.Perm T) z ∧ p ∈ P i := by
    obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective ((f^k : Equiv.Perm T) z)
    obtain ⟨r,hr,e⟩ := D_exists v
    obtain ⟨i,hi⟩ := D_sub hr
    exact ⟨r, i, e.trans hv, hi⟩
  choose w s hw hs using rep
  have uniq {k : ℤ} {i : Bool} {p : ℝ × ℝ} (hp : mk p = (f^k : Equiv.Perm T) z) (h : p ∈ P i) :
      p = w k ∧ i = s k :=
    int_unique (inner_int hz hp h) (inner_int hz (hw k) (hs k)) (hp.trans (hw k).symm)
  obtain ⟨b1,b2,b3,b4,b5⟩ := images
  have qp := q_pos
  have ql := q_lt
  have step (k : ℤ) : B (w k) - dig (s k) • coord 1 0 = w (k+1) ∧ (s k = true → s (k+1) = false) := by
    have c : mk (B (w k) - dig (s k) • coord 1 0) = (f^(k+1) : Equiv.Perm T) z := by
      rw [sub_eq_add_neg, mk_add (Γ.neg_mem (dig_Γ _)), ← f_mk, hw, add_comm k 1, zpow_add, zpow_one]
      rfl
    have hk := hs k
    cases h : s k
    · rw [h] at hk c
      have m : B (w k) ∈ B '' P false := mem_image_of_mem _ hk
      rw [b1] at m
      have : ∃ i, B (w k) - dig false • coord 1 0 ∈ P i := by
        simp only [dig, Bool.false_eq_true, ite_false, zero_smul, sub_zero]
        rcases le_total (B (w k)).1 q with h'|h'
        · exact ⟨false, ⟨m.1.1,h'⟩, by linarith [m.2.1, q_eq, φ_lo], m.2.2⟩
        · exact ⟨true, ⟨h',m.1.2⟩, m.2⟩
      obtain ⟨i,hi⟩ := this
      exact ⟨(uniq c hi).1, by simp⟩
    · rw [h] at hk c
      have m : B (w k) - dig true • coord 1 0 ∈ P false := by
        rw [b5]
        exact Or.inr ⟨B (w k), mem_image_of_mem _ hk, by simp [dig]⟩
      exact ⟨(uniq c m).1, fun _ => (uniq c m).2.symm⟩
  have sX : s ∈ X := fun k h => by
    have := (step k).2 h.1
    rw [this] at h; exact absurd h.2 (by simp)
  have bd (k : ℤ) := P_bdd (hs k)
  have p0 : pt s = w 0 := by
    have fq := φq
    rw [pt_eq]
    ext
    · have := series_of_bounded (a := fun j : ℕ => s j) (v := fun j : ℕ => φ * (w j).1) (C := φ*2) aq
        (fun k => by rw [abs_mul, abs_of_pos φ_pos]; exact mul_le_mul_of_nonneg_left (bd k).1 φ_pos.le)
        (fun k => by
          have := congrArg Prod.fst (step k).1
          simp only [B, coord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_sub, Prod.smul_fst,
            smul_eq_mul] at this
          push_cast
          linear_combination this - (w ((k:ℤ)+1)).1 * fq)
      simp only [Nat.cast_zero] at this
      simp only
      rw [← this]; linear_combination (w 0).1 * fq
    · have := series_of_bounded (a := fun j : ℕ => s (-(j:ℤ)-1)) (v := fun j : ℕ => -(w (-(j:ℤ))).2)
        (C := 2) aq' (fun k => by rw [abs_neg]; exact (bd _).2)
        (fun k => by
          have := congrArg Prod.snd (step (-(k:ℤ)-1)).1
          simp only [B, coord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_sub, Prod.smul_snd,
            smul_eq_mul, sub_add_cancel] at this
          have e : -((k+1:ℕ):ℤ) = -(k:ℤ)-1 := by push_cast; ring
          rw [e, ← this]; ring)
      simp only [Nat.cast_zero, neg_zero] at this
      simp only
      rw [← this, neg_neg]
  refine ⟨⟨s,sX⟩, ?_, ?_⟩
  · change mk (pt s) = z
    rw [p0, hw]; simp
  · intro t ht
    apply Subtype.ext
    funext k
    have c : mk (pt (sh k t)) = (f^k : Equiv.Perm T) z := by rw [← ht]; exact π_sh k t
    have := (uniq c (pt_mem (sh k t).2)).2
    simpa [sh] using this

/-- `Γ` is closed, as the image of `ℤ²` under a homeomorphism of the plane. -/
lemma Γ_closed : IsClosed (Γ : Set (ℝ × ℝ)) := by
  have sq := φ_sq
  have qe := q_eq
  have ne : φ + q ≠ 0 := (add_pos φ_pos q_pos).ne'
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun p => ((q*p.1+φ*p.2)/(φ+q), (p.1-p.2)/(φ+q))
      invFun := fun p => coord p.1 p.2
      left_inv := fun p => by ext <;> simp only [coord] <;> field_simp <;> ring
      right_inv := fun p => by ext <;> simp only [coord] <;> field_simp <;> ring
      continuous_toFun := by fun_prop
      continuous_invFun := by unfold coord; fun_prop }
  have c : IsClosed (range (Prod.map ((↑) : ℤ → ℝ) ((↑) : ℤ → ℝ))) :=
    (Int.isClosedEmbedding_coe_real.prodMap Int.isClosedEmbedding_coe_real).isClosed_range
  have : (Γ : Set (ℝ × ℝ)) = e ⁻¹' range (Prod.map ((↑) : ℤ → ℝ) ((↑) : ℤ → ℝ)) := by
    ext p
    constructor
    · rintro ⟨m,l,rfl⟩
      exact ⟨(m,l), (e.right_inv ((m:ℝ),(l:ℝ))).symm⟩
    · rintro ⟨⟨m,l⟩,h⟩
      exact ⟨m, l, by rw [← e.left_inv p]; exact congrArg e.symm h.symm⟩
  rw [this]
  exact c.preimage e.continuous

/-- The powers of `f` in the plane. -/
lemma f_zpow (k : ℤ) (p : ℝ × ℝ) : (f^k : Equiv.Perm T) (mk p) = mk (φ^k * p.1, (-q)^k * p.2) := by
  have qn : (-q) ≠ 0 := neg_ne_zero.mpr q_pos.ne'
  have one (k : ℤ) : f (mk (φ^k * p.1, (-q)^k * p.2)) = mk (φ^(k+1) * p.1, (-q)^(k+1) * p.2) := by
    rw [f_mk, zpow_add_one₀ φ_pos.ne', zpow_add_one₀ qn]
    congr 1
    ext <;> simp only [B, AddMonoidHom.coe_mk, ZeroHom.coe_mk] <;> ring
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [← one, ← ih, add_comm, zpow_add, zpow_one]; rfl
  | pred k ih =>
    apply f.injective
    rw [one, sub_add_cancel, ← ih]
    change (f * f^(-(k:ℤ)-1) : Equiv.Perm T) (mk p) = _
    rw [← zpow_one_add]; congr 2; ring

lemma frontier_lines {i : Bool} {p : ℝ × ℝ} (h : p ∈ frontier (P i)) :
    (p.1 = 0 ∨ p.1 = q ∨ p.1 = 1) ∨ (p.2 = -φ ∨ p.2 = -q ∨ p.2 = 1) := by
  have box {a b c d : ℝ} (h : p ∈ frontier (Icc a b ×ˢ Icc c d)) :
      (p.1 = a ∨ p.1 = b) ∨ (p.2 = c ∨ p.2 = d) := by
    rw [(isClosed_Icc.prod isClosed_Icc).frontier_eq, interior_prod_eq, interior_Icc, interior_Icc] at h
    obtain ⟨⟨⟨h1,h2⟩,h3,h4⟩,hn⟩ := h
    by_contra! hc
    exact hn ⟨⟨lt_of_le_of_ne h1 (Ne.symm hc.1.1), lt_of_le_of_ne h2 hc.1.2⟩,
      lt_of_le_of_ne h3 (Ne.symm hc.2.1), lt_of_le_of_ne h4 hc.2.2⟩
  cases i
  · have := box h; tauto
  · have := box h; tauto

/-- Step 5: the boundaries of all translates and their images lie on countably many lines, so the
inner points are dense. -/
lemma inner_dense : Dense {z : T | Inner z} := by
  let C1 : Set ℝ := range fun x : ℤ × ℤ × ℤ × Fin 3 =>
    (φ^x.1)⁻¹ * (![0,q,1] x.2.2.2 - (coord x.2.1 x.2.2.1).1)
  let C2 : Set ℝ := range fun x : ℤ × ℤ × ℤ × Fin 3 =>
    ((-q)^x.1)⁻¹ * (![-φ,-q,1] x.2.2.2 - (coord x.2.1 x.2.2.1).2)
  have d : Dense (C1ᶜ ×ˢ C2ᶜ) :=
    ((countable_range _).dense_compl ℝ).prod ((countable_range _).dense_compl ℝ)
  have := (QuotientAddGroup.mk_surjective (s := Γ)).denseRange.dense_image
    QuotientAddGroup.continuous_mk d
  refine this.mono ?_
  rintro _ ⟨v,⟨h1,h2⟩,rfl⟩ k i p hp hf
  change mk p = (f^k : Equiv.Perm T) (mk v) at hp
  rw [f_zpow] at hp
  obtain ⟨m,l,e⟩ := mk_eq.mp hp.symm
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [Prod.fst_sub, Prod.snd_sub] at e1 e2
  have n1 : φ^k ≠ 0 := zpow_ne_zero _ φ_pos.ne'
  have n2 : (-q)^k ≠ 0 := zpow_ne_zero _ (neg_ne_zero.mpr q_pos.ne')
  rcases frontier_lines hf with h|h
  · apply h1
    have g (j : Fin 3) (hj : p.1 = ![0,q,1] j) : v.1 ∈ C1 := by
      refine ⟨(k,m,l,j), ?_⟩
      simp only
      rw [← hj, ← e1]; field_simp; ring
    rcases h with h|h|h
    exacts [g 0 h, g 1 h, g 2 h]
  · apply h2
    have g (j : Fin 3) (hj : p.2 = ![-φ,-q,1] j) : v.2 ∈ C2 := by
      refine ⟨(k,m,l,j), ?_⟩
      simp only
      rw [← hj, ← e2]; field_simp; ring
    rcases h with h|h|h
    exacts [g 0 h, g 1 h, g 2 h]

/-- Step 5: `π` is surjective, as its image is compact and contains the inner points. -/
lemma π_surjective : Surjective π := by
  have : IsClosed (Γ : Set (ℝ × ℝ)) := Γ_closed
  have Xc : IsClosed X := by
    have : X = ⋂ k : ℤ, {s : Seq | (s k, s (k+1)) ∈ ({(true,true)}ᶜ : Set (Bool × Bool))} := by
      ext s; simp [X]
    rw [this]
    refine isClosed_iInter fun k => (isClosed_discrete _).preimage ?_
    exact (continuous_apply k).prodMk (continuous_apply (k+1))
  have : CompactSpace X := isCompact_iff_compactSpace.mp Xc.isCompact
  have cl : IsClosed (range π) := (isCompact_range π_continuous).isClosed
  rw [← range_eq_univ, ← cl.closure_eq]
  exact (inner_dense.mono fun z hz => (unique_code hz).exists).closure_eq

/-- top.hyperbolic-dynamics.markov.proof. The map `B` and the lattice; (a) the tiling; (b) the images
of the rectangles; (c) the coding map: `p(s)` lies in the rectangle `s₀`, `π` is continuous and
surjective, `π ∘ σ = f ∘ π`, and a point whose orbit avoids the boundaries has exactly one preimage. -/
theorem markov :
    ((∀ m l : ℝ, B (coord m l) = coord l (m+l)) ∧ B '' (Γ : Set (ℝ × ℝ)) = Γ) ∧
    ((∀ p, ∃ g ∈ Γ, ∃ i, p ∈ (g + ·) '' P i) ∧
      ∀ g ∈ Γ, ∀ g' ∈ Γ, ∀ i i', (g,i) ≠ (g',i') →
        Disjoint (interior ((g + ·) '' P i)) (interior ((g' + ·) '' P i'))) ∧
    (B '' P false = Icc 0 1 ×ˢ Icc (-q) 1 ∧ P true ⊆ B '' P false ∧
      P false ∩ {p | -q ≤ p.2} ⊆ B '' P false ∧
      (· - coord 1 0) '' (B '' P true) = Icc 0 q ×ˢ Icc (-φ) (-q) ∧
      P false = (P false ∩ {p | -q ≤ p.2}) ∪ (· - coord 1 0) '' (B '' P true)) ∧
    ((∀ s ∈ X, pt s ∈ P (s 0)) ∧ Continuous π ∧ Surjective π ∧
      (∀ s : X, π ⟨σ s, σ_X s.2⟩ = f (π s)) ∧
      ∀ z, Inner z → ∃! s : X, π s = z) := by
  refine ⟨⟨B_coord, ?_⟩, tiling, images, fun s => pt_mem, π_continuous, π_surjective, π_σ,
    fun z => unique_code⟩
  ext p
  constructor
  · rintro ⟨r,hr,rfl⟩; exact B_Γ.mpr hr
  · intro hp
    exact ⟨B' p, B_Γ.mp (by rwa [BB']), BB' p⟩

end
end Arche.Lessons.HyperbolicDynamics.Markov
