import Arche.Lessons.GeoPlane.Heptagon
import Arche.Lessons.GeoPlane.TriangleAngles
import Arche.Lessons.Hyperbolic.AreaTriangle

/-! The hyperbolic triangle with the angles `π/2`, `π/3`, `π/7` and the tiling by heptagons
(geo.tilings.eg-smallest). -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Smallest
open Set Metric Topology Real Reflect UpperHalfPlane Form PoincareHyperbolic Heptagon
open Arche.Lessons.Hyperbolic Arche.Lessons.Hyperbolic.Parallels
open Triangles.Corner MeasureTheory

/-- The triangle with the corners `A 0`, `A 1`, `A 2`. -/
def tri (A : Fin 3 → ℍ) : Set ℍ := Triangles.tri (pt (A 0)) (pt (A 1)) (pt (A 2))

/-- The largest value of `1/p + 1/q + 1/r` below `1` is `41/42`. -/
lemma largest {p q r : ℕ} (pq : q ≤ p) (qr : r ≤ q) (r2 : 2 ≤ r) (h : (1:ℚ)/p + 1/q + 1/r < 1) :
    (1:ℚ)/p + 1/q + 1/r ≤ 41/42 := by
  have inv : ∀ {a b : ℕ}, 0 < a → a ≤ b → (1:ℚ)/b ≤ 1/a := fun a0 ab =>
    one_div_le_one_div_of_le (by exact_mod_cast a0) (by exact_mod_cast ab)
  have p0 : (0:ℚ) < 1/p := one_div_pos.mpr (by exact_mod_cast (by omega : 0 < p))
  rcases (by omega : r = 2 ∨ r = 3 ∨ 4 ≤ r) with rfl | rfl | r4
  · rcases (by omega : q = 2 ∨ q = 3 ∨ q = 4 ∨ 5 ≤ q) with rfl | rfl | rfl | q5
    · exfalso; push_cast at h; linarith
    · have : 7 ≤ p := by
        by_contra! k
        interval_cases p <;> norm_num at h
      have := inv (by norm_num) this
      norm_num at this ⊢; linarith
    · have : 5 ≤ p := by
        by_contra! k
        interval_cases p; norm_num at h
      have := inv (by norm_num) this
      norm_num at this ⊢; linarith
    · have a := inv (by norm_num) q5
      have b := inv (by norm_num) (q5.trans pq)
      norm_num at a b ⊢; linarith
  · rcases (by omega : q = 3 ∨ 4 ≤ q) with rfl | q4
    · have : 4 ≤ p := by
        by_contra! k
        interval_cases p; norm_num at h
      have := inv (by norm_num) this
      norm_num at this ⊢; linarith
    · have a := inv (by norm_num) q4
      have b := inv (by norm_num) (q4.trans pq)
      norm_num at a b ⊢; linarith
  · have a := inv (by norm_num) r4
    have b := inv (by norm_num) (r4.trans qr)
    have c := inv (by norm_num) ((r4.trans qr).trans pq)
    norm_num at a b c ⊢; linarith

/-- The area from the angles at the corners. -/
lemma tri_area {A : Fin 3 → ℍ} (T : AnglesTangent.Noncollinear (A 0) (A 1) (A 2)) :
    volume (tri A) = ENNReal.ofReal (π - Laws.angle (A 1) (A 2) (A 0) - Laws.angle (A 2) (A 0) (A 1)
      - Laws.angle (A 0) (A 1) (A 2)) := by
  have h := (AreaTriangle.area.2.2.2.1 (pt (A 0)) (pt (A 1)) (pt (A 2))
    (fun h => T ((Triangles.collinear_inner _ _ _).mp h))).1
  have p := Laws.proper_of_noncollinear T
  have ne : ∀ {A B C : ℍ}, Laws.Proper A B C → A ≠ B := by
    rintro A B C h rfl
    have := Laws.positiveSide h
    have c := (Geodesics.formula A A).2.2
    rw [Geodesics.rhs, sub_self, norm_zero] at c
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at c
    exact (one_lt_cosh.mpr this.ne').ne' c
  have n01 := ne p
  have n12 := ne (Laws.cycle p)
  have n20 := ne (Laws.cycle (Laws.cycle p))
  rw [tri, h, Triangles.angle_eq n01 n20.symm, Triangles.angle_eq n12 n01.symm, Triangles.angle_eq n20 n12.symm]

/-- The triangle exists, with the reflections in the lines of its sides. -/
theorem exists_triangle : ∃ A : Fin 3 → ℍ, AnglesTangent.Noncollinear (A 0) (A 1) (A 2) ∧
    (∀ k, Laws.angle (A (k+1)) (A (k+2)) (A k) = π / N k) ∧
    ∃ (s : Fin 3 → ℍ ≃ᵢ ℍ) (m : Fin 3 → Set ℍ), (∀ i, IsMirror (s i) (m i)) ∧
      (∀ i, A (i+1) ∈ m i) ∧ (∀ i, A (i+2) ∈ m i) := by
  obtain ⟨P, Q, R, n, h1, h2, h3⟩ := (TriangleAngles.triangle (p := 7) (q := 3) (r := 2) (by norm_num) (by norm_num)
    le_rfl).1.2.2.mpr (by norm_num)
  let A : Fin 3 → ℍ := ![R, Q, P]
  have T : AnglesTangent.Noncollinear (A 0) (A 1) (A 2) := fun ⟨m, hm, a, b, c⟩ => n ⟨m, hm, c, b, a⟩
  have inj : ∀ i : Fin 3, A (i+1) ≠ A (i+2) := by
    intro i e
    have := sn_pos T i
    have c := (Geodesics.formula (A (i+1)) (A (i+2))).2.2
    rw [e, Geodesics.rhs, sub_self, norm_zero] at c
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at c
    rw [sn, e, sinh_pos_iff] at this
    exact (one_lt_cosh.mpr this.ne').ne' c
  have sw : ∀ {A B C : ℍ}, C ≠ A → C ≠ B → Laws.angle A B C = Laws.angle B A C := fun a b => by
    rw [← Triangles.angle_eq a b, ← Triangles.angle_eq b a, Triangles.angle_comm]
  refine ⟨A, T, fun k => ?_, ?_⟩
  · have i0 := inj 0
    have i1 := inj 1
    have i2 := inj 2
    change Q ≠ P at i0
    change P ≠ R at i1
    change R ≠ Q at i2
    fin_cases k
    · change Laws.angle Q P R = π / (2:ℕ); rw [sw i2 i1.symm]; exact h3
    · change Laws.angle P R Q = π / (3:ℕ); rw [sw i0 i2.symm]; exact h2
    · change Laws.angle R Q P = π / (7:ℕ); rw [sw i1 i0.symm]; exact h1
  · have ln : ∀ i : Fin 3, ∃ m, Line m ∧ A (i+1) ∈ m ∧ A (i+2) ∈ m := fun i => by
      obtain ⟨g, a, b, -, l, -⟩ := Geodesics.uniqueLine (inj i)
      exact ⟨_, l, a, b⟩
    choose m hm a b using ln
    choose s hs using fun i => exists_mirror (hm i)
    exact ⟨s, m, hs, a, b⟩

/-- The triangles around the corner `A 2`, taken together. -/
def heptagon (A : Fin 3 → ℍ) (s : Fin 3 → ℍ ≃ᵢ ℍ) : Set ℍ :=
  ⋃₀ {T | ∃ g ∈ Subgroup.closure (range s), T = g '' tri A ∧ A 2 ∈ T}

section
variable {A : Fin 3 → ℍ} (T : AnglesTangent.Noncollinear (A 0) (A 1) (A 2))
  (ang : ∀ k, Laws.angle (A (k+1)) (A (k+2)) (A k) = π / N k)

include T in
lemma corner_pos (i : Fin 3) : 0 < ht A i (vec (A i)) := by
  have := ht_wt T i (vec (A i))
  rw [(wt_corner A i).1, div_self (vol_ne T), div_eq_one_iff_eq (abs_pos.mpr (vol_ne T)).ne'] at this
  have s := sn_pos T i
  exact pos_of_mul_pos_right (this ▸ abs_pos.mpr (vol_ne T)) (by positivity)

lemma heptagon_eq : heptagon A (data T N hN ang).s = (data T N hN ang).poly := by
  let D := data T N hN ang
  have tr : tri A = D.tri := by ext x; exact (mem_tri T).symm
  have cs : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have z0 : D.φ 0 (A 2) = 0 := (ht_zero T).mpr (wt_corner A 0).2.2
  have z1 : D.φ 1 (A 2) = 0 := (ht_zero T).mpr (wt_corner A 1).2.1
  have z2 : 0 < D.φ 2 (A 2) := corner_pos T 2
  have hP : A 2 ∈ D.tri := fun k => by
    rcases cs k with rfl | rfl | rfl
    · exact z0.ge
    · exact z1.ge
    · exact z2.le
  ext x
  rw [D.mem_poly]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl, z, hz, k⟩, y, hy, rfl⟩
    rw [tr] at hz hy
    have a := (Reflect.poincare D).2.1 1 (one_mem _) g hg _ hP z hz k.symm
    exact ⟨g, (D.at_stab cs z0 z1 z2 g).mpr ⟨hg, by rw [a.1]; exact k.trans a.1⟩, y, hy, rfl⟩
  · rintro ⟨g, hg, z, hz, rfl⟩
    obtain ⟨a, b⟩ := (D.at_stab cs z0 z1 z2 g).mp hg
    exact ⟨_, ⟨g, a, rfl, A 2, tr ▸ hP, b⟩, z, tr ▸ hz, rfl⟩

/-- The union of the triangles around `A 2` is a regular heptagon: it is the intersection of the
seven images of a half plane under the powers of a rotation `r` around `A 2` with the order `7`. -/
lemma regular {s : Fin 3 → ℍ ≃ᵢ ℍ} (e : (data T N hN ang).s = s) :
    (s 1 * s 0) (A 2) = A 2 ∧ orderOf (s 1 * s 0) = 7 ∧
    heptagon A s = ⋂ k : Fin 7, ((s 1 * s 0)^(k:ℕ) : ℍ ≃ᵢ ℍ) '' Triangles.half (pt (A 0)) (pt (A 1)) (pt (A 2)) ∧
    s 1 (A 1) = (s 1 * s 0) (A 1) ∧
    Function.Injective fun k : Fin 7 => ((s 1 * s 0)^(k:ℕ) : ℍ ≃ᵢ ℍ) (A 1) := by
  subst e
  rw [heptagon_eq T ang]
  let D := data T N hN ang
  change (D.s 1 * D.s 0) (A 2) = A 2 ∧ orderOf (D.s 1 * D.s 0) = 7 ∧
    D.poly = ⋂ k : Fin 7, ((D.s 1 * D.s 0)^(k:ℕ) : ℍ ≃ᵢ ℍ) '' Triangles.half (pt (A 0)) (pt (A 1)) (pt (A 2)) ∧
    D.s 1 (A 1) = (D.s 1 * D.s 0) (A 1) ∧ Function.Injective fun k : Fin 7 => ((D.s 1 * D.s 0)^(k:ℕ) : ℍ ≃ᵢ ℍ) (A 1)
  have z0 : D.φ 0 (A 2) = 0 := (ht_zero T).mpr (wt_corner A 0).2.2
  have z1 : D.φ 1 (A 2) = 0 := (ht_zero T).mpr (wt_corner A 1).2.1
  have b0 : D.φ 0 (A 1) = 0 := (ht_zero T).mpr (wt_corner A 0).2.1
  have b1 : 0 < D.φ 1 (A 1) := corner_pos T 1
  have P := D.pair (by decide : (0 : Fin 3) ≠ 1)
  have inj := D.word_inj (by decide : (0 : Fin 3) ≠ 1)
  set r := D.s 1 * D.s 0 with hr
  have r7 : r^7 = 1 := D.rel 1 0
  have ord : orderOf r = 7 := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    refine orderOf_eq_prime r7 fun h => ?_
    have := inj (a₁ := ((1 : Fin 7), false)) (a₂ := ((0 : Fin 7), false)) (by
      change r^1 = r^0
      rw [pow_one, pow_zero, h])
    exact absurd (congrArg Prod.fst this) (by decide)
  have fB : D.s 0 (A 1) = A 1 := D.fix _ _ b0
  refine ⟨?_, ord, ?_, ?_, ?_⟩
  · change D.s 1 (D.s 0 (A 2)) = A 2
    rw [D.fix _ _ z0, D.fix _ _ z1]
  · have s11 : D.s 1 * D.s 1 = 1 := IsometryEquiv.ext fun x => D.invol 1 x
    have s00 : D.s 0 * D.s 0 = 1 := IsometryEquiv.ext fun x => D.invol 0 x
    have ri : r⁻¹ = D.s 0 * D.s 1 := by
      rw [hr, mul_inv_rev, inv_eq_of_mul_eq_one_right s11, inv_eq_of_mul_eq_one_right s00]
    -- the reflection in the side `1` does not change the distance to the side `2`
    have sym : ∀ x, D.φ 2 (D.s 1 x) = D.φ 2 x := fun x => by
      rw [D.mix 1 2 (by decide)]
      have : ((cox N hN 1 2 : ℕ) : ℝ) = 2 := by norm_num [cox_apply, third, N]
      rw [this, cos_pi_div_two]; ring
    have conj : ∀ k : ℕ, D.s 1 * (r^k * D.s 0) = r^(1 - (k:ℤ)) := by
      intro k
      induction k with
      | zero => simp [hr]
      | succ k ih =>
        have : D.s 1 * (r^(k+1) * D.s 0) = r⁻¹ * (D.s 1 * (r^k * D.s 0)) := by
          have c : ∀ y, D.s 1 * (D.s 1 * y) = y := fun y => by rw [← mul_assoc, s11, one_mul]
          rw [ri, pow_succ', hr]
          simp only [mul_assoc, c]
        rw [this, ih, ← zpow_neg_one, ← zpow_add]
        congr 1; push_cast; ring
    rw [D.poly_eq]
    ext x
    rw [mem_iInter]
    have half : ∀ (k : ℕ), x ∈ (r^k : ℍ ≃ᵢ ℍ) '' Triangles.half (pt (A 0)) (pt (A 1)) (pt (A 2)) ↔
        0 ≤ D.φ 2 ((r^k)⁻¹ x) := fun k => by
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [show (r^k)⁻¹ ((r^k) y) = y from (r^k).symm_apply_apply y]
        exact (mem_half T 2).mpr hy
      · exact fun h => ⟨_, (mem_half T 2).mp h, (r^k).apply_symm_apply x⟩
    constructor
    · intro h k
      exact (half k).mpr (h _ (inv_mem (D.word_mem 0 1 (k, false))))
    · intro h w hw
      have all : ∀ n : ℤ, 0 ≤ D.φ 2 ((r^n) x) := fun n => by
        have a := Int.emod_nonneg (-n) (by norm_num : (7:ℤ) ≠ 0)
        have b := Int.emod_lt_of_pos (-n) (by norm_num : (0:ℤ) < 7)
        have := (half _).mp (h ⟨((-n) % 7).toNat, by omega⟩)
        have q : (r^((-n) % 7).toNat)⁻¹ = r^n := by
          rw [← zpow_natCast, Int.toNat_of_nonneg a]
          have := zpow_mod_orderOf r (-n)
          rw [ord] at this
          push_cast at this
          rw [this, zpow_neg, inv_inv]
        rwa [q] at this
      obtain ⟨k, -, q | q⟩ := P.words hw
      · rw [q, ← zpow_natCast]; exact all k
      · rw [← sym, q]
        change 0 ≤ D.φ 2 ((D.s 1 * (r^k * D.s 0)) x)
        rw [conj]; exact all _
  · change _ = D.s 1 (D.s 0 (A 1)); rw [fB]
  · -- a word that fixes `A 1` is `1` or the reflection in the side `0`
    intro k k' h
    change (r^(k:ℕ)) (A 1) = (r^(k':ℕ)) (A 1) at h
    have fx : ((r^(k':ℕ))⁻¹ * r^(k:ℕ)) (A 1) = A 1 := by
      change (r^(k':ℕ)).symm ((r^(k:ℕ)) (A 1)) = A 1
      rw [h]; exact (r^(k':ℕ)).symm_apply_apply _
    have m := P.meet (mul_mem (inv_mem (D.word_mem 0 1 (k', false))) (D.word_mem 0 1 (k, false))) (x := A 1) b0.ge b1.le
      (by change 0 ≤ D.φ 0 (((r^(k':ℕ))⁻¹ * r^(k:ℕ)) (A 1)); rw [fx]; exact b0.ge)
      (by change 0 ≤ D.φ 1 (((r^(k':ℕ))⁻¹ * r^(k:ℕ)) (A 1)); rw [fx]; exact b1.le)
    rcases m with m | m | m | m
    · exact absurd m.2 b1.ne'
    · exact (congrArg Prod.fst (inj (inv_mul_eq_one.mp m))).symm
    · have := inj (a₁ := (k, false)) (a₂ := (k', true)) (inv_mul_eq_iff_eq_mul.mp m.1)
      exact absurd (congrArg Prod.snd this) (by simp)
    · exact absurd m.2 b1.ne'

end

/-- geo.tilings.eg-smallest. The triangle has the corners `A 0`, `A 1`, `A 2` with the angles `π/2`,
`π/3`, `π/7`; `s i` is the reflection in the line `m i` of the side opposite to `A i`, and
`r = s 1 * s 0` is a rotation around `A 2`. -/
theorem smallest {A : Fin 3 → ℍ} (T : AnglesTangent.Noncollinear (A 0) (A 1) (A 2))
    (ang : ∀ k, Laws.angle (A (k+1)) (A (k+2)) (A k) = π / N k) (s : Fin 3 → ℍ ≃ᵢ ℍ) (m : Fin 3 → Set ℍ)
    (hs : ∀ i, IsMirror (s i) (m i)) (h1 : ∀ i, A (i+1) ∈ m i) (h2 : ∀ i, A (i+2) ∈ m i) :
    -- the area, and the tiling
    volume (tri A) = ENNReal.ofReal (π/42) ∧
    Tiles (tri A) s m (cox N hN) ∧
    -- fourteen triangles at the corner with the angle `π/7`
    {T | ∃ g ∈ Subgroup.closure (range s), T = g '' tri A ∧ A 2 ∈ T}.ncard = 14 ∧
    -- they form a regular heptagon with the corners `r^k (A 1)`; the side number `k` lies on the
    -- line `r^k (m 2)` and joins the corners `k` and `k+1`, and the angle at the corners is `2π/3`
    ((s 1 * s 0) (A 2) = A 2 ∧ orderOf (s 1 * s 0) = 7 ∧
      heptagon A s = ⋂ k : Fin 7, ((s 1 * s 0)^(k:ℕ) : ℍ ≃ᵢ ℍ) '' Triangles.half (pt (A 0)) (pt (A 1)) (pt (A 2)) ∧
      A 1 ∈ m 2 ∧ (s 1 * s 0) (A 1) ∈ m 2 ∧
      (Function.Injective fun k : Fin 7 => ((s 1 * s 0)^(k:ℕ) : ℍ ≃ᵢ ℍ) (A 1)) ∧
      Laws.angle ((s 1 * s 0) (A 1)) ((s 1 * s 0)⁻¹ (A 1)) (A 1) = 2*π/3) ∧
    -- the images of the heptagon tile the plane, three at each corner
    ((⋃ g ∈ Subgroup.closure (range s), g '' heptagon A s = univ) ∧
      (∀ g ∈ Subgroup.closure (range s), ∀ g' ∈ Subgroup.closure (range s),
        g '' heptagon A s ≠ g' '' heptagon A s →
        Disjoint (interior (g '' heptagon A s)) (interior (g' '' heptagon A s))) ∧
      ∀ g ∈ Subgroup.closure (range s),
        {K | ∃ h ∈ Subgroup.closure (range s), K = h '' heptagon A s ∧ g (A 1) ∈ K}.ncard = 3) ∧
    -- the angle `5π/7` of a Euclidean regular heptagon is too large for that
    (2*π/3 < (7-2)*π/7 ∧ 2*π < 3*((7-2)*π/7)) ∧
    -- no triangle of this kind has a smaller area
    ∀ (B : Fin 3 → ℍ) (n : Fin 3 → ℕ), AnglesTangent.Noncollinear (B 0) (B 1) (B 2) → (∀ k, 2 ≤ n k) →
      (∀ k, Laws.angle (B (k+1)) (B (k+2)) (B k) = π / n k) → volume (tri A) ≤ volume (tri B) := by
  have a0 : Laws.angle (A 1) (A 2) (A 0) = π/2 := by have := ang 0; exact_mod_cast this
  have a1 : Laws.angle (A 2) (A 0) (A 1) = π/3 := by have := ang 1; exact_mod_cast this
  have a2 : Laws.angle (A 0) (A 1) (A 2) = π/7 := by have := ang 2; exact_mod_cast this
  have ar : volume (tri A) = ENNReal.ofReal (π/42) := by
    rw [tri_area T, a0, a1, a2]; congr 1; ring
  let D := data T N hN ang
  have e : D.s = s := funext fun i => IsometryEquiv.ext fun z => ((mirror_side T i (hs i) (h1 i) (h2 i)).1 z).symm
  have tr : tri A = D.tri := by ext x; exact (mem_tri T).symm
  have gr : Subgroup.closure (range s) = D.group := by rw [← e]; rfl
  have hep : heptagon A s = D.poly := by rw [← e]; exact heptagon_eq T ang
  obtain ⟨r1, r2, r3, r4, r5⟩ := regular T ang e
  have z0 : D.φ 0 (A 2) = 0 := (ht_zero T).mpr (wt_corner A 0).2.2
  have z1 : D.φ 1 (A 2) = 0 := (ht_zero T).mpr (wt_corner A 1).2.1
  have z2 : 0 < D.φ 2 (A 2) := corner_pos T 2
  have b0 : D.φ 0 (A 1) = 0 := (ht_zero T).mpr (wt_corner A 0).2.1
  have b1 : 0 < D.φ 1 (A 1) := corner_pos T 1
  have b2 : D.φ 2 (A 1) = 0 := (ht_zero T).mpr (wt_corner A 2).2.2
  have c10 : ((cox N hN 1 2 : ℕ) : ℝ) = 2 := by norm_num [cox_apply, third, N]
  refine ⟨ar, PoincareHyperbolic.poincare T N hN ang s m hs h1 h2, ?_, ⟨r1, r2, r3, h2 2, ?_, r5, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_⟩
  · rw [gr, tr]
    exact D.around (by decide : (0 : Fin 3) ≠ 1) (by decide) z0 z1 z2
  · -- the reflection in the side `1` maps the line of the side `2` to itself
    rw [← r4, (mirror_side T 2 (hs 2) (h1 2) (h2 2)).2, ← e]
    change D.φ 2 (D.s 1 (A 1)) = 0
    rw [D.mix 1 2 (by decide), b2, c10, cos_pi_div_two]; ring
  · have q0 : s 0 = D.s 0 := by rw [e]
    have q1 : s 1 = D.s 1 := by rw [e]
    have inv : (s 1 * s 0)⁻¹ (A 1) = mirror (nor A 0) (mirror (nor A 1) (A 1)) := by
      change (s 0).symm ((s 1).symm (A 1)) = _
      rw [q0, q1]; rfl
    have fwd : (s 1 * s 0) (A 1) = mirror (nor A 1) (A 1) := by rw [← r4, q1]; rfl
    rw [inv, fwd]
    refine interior_angle T a0 a1 a2 (nor_one T 0) (nor_one T 1) ?_ b0 b1.ne' (foot T ?_)
    · have := nor_next T 0
      change L (nor A 0) (nor A 1) = -cos (Laws.angle (A 0) (A 1) (A 2)) at this
      rw [this, a2]
    · have := nor_next T 1
      change L (nor A 1) (nor A 2) = -cos (Laws.angle (A 1) (A 2) (A 0)) at this
      rw [L_comm, this, a0, cos_pi_div_two, neg_zero]
  · rw [gr, hep]; exact D.poly_cover
  · rw [gr, hep]
    exact fun g hg g' hg' ne => D.poly_disjoint (fun x hx => dense T hx) hg hg' ne
  · rw [gr, hep]
    intro g hg
    have c := D.poly_around b0 b1 b2 z0 z1 z2
    have im : {K | ∃ h ∈ D.group, K = h '' D.poly ∧ g (A 1) ∈ K} =
        (fun K => g '' K) '' {K | ∃ h ∈ D.group, K = h '' D.poly ∧ A 1 ∈ K} := by
      ext K
      constructor
      · rintro ⟨h, hh, rfl, y, hy, k⟩
        refine ⟨(g⁻¹ * h : ℍ ≃ᵢ ℍ) '' D.poly, ⟨_, mul_mem (inv_mem hg) hh, rfl, y, hy, ?_⟩, ?_⟩
        · change g.symm (h y) = _; rw [k]; exact g.symm_apply_apply _
        · change g '' _ = _
          rw [← image_comp]
          congr 1
          funext x; exact g.apply_symm_apply (h x)
      · rintro ⟨_, ⟨h, hh, rfl, k⟩, rfl⟩
        exact ⟨g*h, mul_mem hg hh, by change g '' _ = _; rw [← image_comp]; rfl, A 1, k, rfl⟩
    rw [im, ncard_image_of_injective _ (image_injective.mpr g.injective), c]
    rfl
  · intro B n T' hn angB
    have an0 : Laws.angle (B 1) (B 2) (B 0) = π/n 0 := angB 0
    have an1 : Laws.angle (B 2) (B 0) (B 1) = π/n 1 := angB 1
    have an2 : Laws.angle (B 0) (B 1) (B 2) = π/n 2 := angB 2
    rw [ar, tri_area T', an0, an1, an2]
    refine ENNReal.ofReal_le_ofReal ?_
    have pos : ∀ k, (0:ℝ) < n k := fun k => by have := hn k; positivity
    have half : ∀ k, π/n k ≤ π/2 := fun k =>
      div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by exact_mod_cast hn k)
    have lt : π/n 0 + π/n 1 + π/n 2 < π := TriangleAngles.hyperbolic_sum ⟨B 0, B 1, B 2, T', an0, an1, an2⟩
      (by have := pos 0; positivity) (by have := pos 1; positivity) (by have := pos 2; positivity)
      (by linarith [half 0, half 1]) (by linarith [half 2, pi_pos])
    have sum : (1:ℚ)/n 0 + 1/n 1 + 1/n 2 < 1 := by
      have : ((1:ℝ)/n 0 + 1/n 1 + 1/n 2) < 1 := by
        rw [← mul_lt_mul_iff_right₀ pi_pos]
        calc π * (1/n 0 + 1/n 1 + 1/n 2) = π/n 0 + π/n 1 + π/n 2 := by ring
          _ < π * 1 := by rw [mul_one]; exact lt
      exact (Rat.cast_lt (K := ℝ)).mp (by push_cast; exact this)
    have le : (1:ℚ)/n 0 + 1/n 1 + 1/n 2 ≤ 41/42 := by
      have n0 := hn 0
      have n1 := hn 1
      have n2 := hn 2
      rcases le_total (n 0) (n 1) with a | a <;> rcases le_total (n 1) (n 2) with b | b <;>
        rcases le_total (n 0) (n 2) with c | c
      · linarith [largest b a n0 (by linarith)]
      · linarith [largest b a n0 (by linarith)]
      · linarith [largest b c n0 (by linarith)]
      · linarith [largest a c n2 (by linarith)]
      · linarith [largest c a n1 (by linarith)]
      · linarith [largest c b n1 (by linarith)]
      · linarith [largest a b n2 (by linarith)]
      · linarith [largest a b n2 (by linarith)]
    have le : (1:ℝ)/n 0 + 1/n 1 + 1/n 2 ≤ 41/42 := by
      have := (Rat.cast_le (K := ℝ)).mpr le
      push_cast at this; exact this
    have := mul_le_mul_of_nonneg_left le pi_pos.le
    have ex : π * (1/n 0 + 1/n 1 + 1/n 2) = π/n 0 + π/n 1 + π/n 2 := by ring
    linarith

end Arche.Lessons.GeoPlane.Smallest
