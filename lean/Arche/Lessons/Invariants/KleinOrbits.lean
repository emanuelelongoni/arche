import Arche.Lessons.Invariants.KleinRotations
namespace Arche.Lessons.Invariants.KleinOrbits
noncomputable section
open Matrix Arche.Lessons.Invariants.KleinGroup
open Arche.Lessons.Invariants.KleinSphere (G_le norm_row unitary)
open scoped ComplexConjugate

/-! ### Elements of `A₅` -/

/-- An element of order `2`, of order `3` and of order `5`. -/
def e2 : A5 := ⟨tB, Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩
def e3 : A5 := ⟨tA * tB, Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩
def e5 : A5 := ⟨tA, Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩

lemma orders : ∀ s : A5, s = 1 ∨ s ^ 2 = 1 ∨ s ^ 3 = 1 ∨ s ^ 5 = 1 := by decide +kernel

lemma conj_two : ∀ s : A5, s ≠ 1 → s ^ 2 = 1 → ∃ h : A5, h * s * h⁻¹ = e2 := by decide +kernel
lemma conj_three : ∀ s : A5, s ≠ 1 → s ^ 3 = 1 → ∃ h : A5, h * s * h⁻¹ = e3 := by decide +kernel
lemma conj_five : ∀ s : A5, s ≠ 1 → s ^ 5 = 1 →
    ∃ h : A5, h * s * h⁻¹ = e5 ∨ h * s * h⁻¹ = e5 ^ 2 := by decide +kernel

/-- Each of the three cyclic groups is normalised by an element outside of it. -/
lemma normaliser : ∀ r : A5, r = e2 ∨ r = e3 ∨ r = e5 →
    ∃ n : A5, n⁻¹ * r * n = r⁻¹ ∧ ∀ k : Fin 5, n ≠ r ^ k.val := by decide +kernel

lemma order_two : orderOf e2 = 2 := orderOf_eq_prime (by decide +kernel) (by decide +kernel)
lemma order_three : orderOf e3 = 3 := orderOf_eq_prime (by decide +kernel) (by decide +kernel)
lemma order_five : orderOf e5 = 5 :=
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  orderOf_eq_prime (by decide +kernel) (by decide +kernel)

/-- Every cyclic subgroup that is not trivial is conjugate to one of the three. -/
lemma conj_cyclic (s : A5) (hs : s ≠ 1) : ∃ h r : A5, (r = e2 ∨ r = e3 ∨ r = e5) ∧
    Subgroup.zpowers (h * s * h⁻¹) = Subgroup.zpowers r := by
  rcases orders s with h | h | h | h
  · exact absurd h hs
  · obtain ⟨g, hg⟩ := conj_two s hs h; exact ⟨g, e2, by simp, by rw [hg]⟩
  · obtain ⟨g, hg⟩ := conj_three s hs h; exact ⟨g, e3, by simp, by rw [hg]⟩
  · obtain ⟨g, hg | hg⟩ := conj_five s hs h
    · exact ⟨g, e5, by simp, by rw [hg]⟩
    · refine ⟨g, e5, by simp, ?_⟩
      rw [hg]
      apply le_antisymm
      · rw [Subgroup.zpowers_le]; exact ⟨2, by simp only [zpow_ofNat]⟩
      · rw [Subgroup.zpowers_le]
        have : (e5 ^ 2) ^ 3 = e5 := by decide +kernel
        exact ⟨3, by simp only [zpow_ofNat]; exact this⟩

/-! ### Stabilisers -/

/-- The rotations of the icosahedron that fix the point `p`, as elements of `A₅`. -/
def fixer (p : Pt) : Subgroup A5 := (MulAction.stabilizer G p).map π

lemma mem_fixer (g : G) (p : Pt) : π g ∈ fixer p ↔ g • p = p := by
  constructor
  · rintro ⟨h, hh, e⟩
    have : π (h⁻¹ * g) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
    have t : (h⁻¹ * g) • p = p := by
      rcases (π_eq_one _).mp this with k | k
      · change (h⁻¹ * g).1 • p = p; rw [k, one_smul]
      · change (h⁻¹ * g).1 • p = p; rw [k, smul_neg_one]
    rw [mul_smul, inv_smul_eq_iff] at t
    rw [t]; exact hh
  · intro h; exact ⟨g, h, rfl⟩

lemma card_orbit (p : Pt) : Nat.card (MulAction.orbit G p) * Nat.card (fixer p) = 60 := by
  have card : Nat.card A5 = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have e : (fixer p).comap π = MulAction.stabilizer G p := by
    ext g; exact mem_fixer g p
  have i := (fixer p).index_comap_of_surjective π_surjective
  rw [e, MulAction.index_stabilizer] at i
  rw [← card, ← (fixer p).card_mul_index, ← i, mul_comm]
  rfl

/-- An element of `G` with the eigenvalue `1` is `1`. -/
lemma eq_one_of_fixed (g : G) {v : Fin 2 → ℂ} (hv : v ≠ 0) (h : g.1.val.mulVec v = v) : g = 1 := by
  have d : (g.1.val - 1).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, by rw [Matrix.sub_mulVec, h, Matrix.one_mulVec, sub_self]⟩
  have hd := g.1.det_coe
  rw [Matrix.det_fin_two] at d hd
  obtain ⟨h1, h2⟩ := G_le g.2
  have n := norm_row (G_le g.2)
  have tr : g.1.val 0 0 + conj (g.1.val 0 0) = 2 := by
    rw [← h2]
    simp at d
    linear_combination hd - d
  have re : (g.1.val 0 0).re = 1 := by
    have := congrArg Complex.re tr
    simp at this
    linarith
  rw [re] at n
  have a2 : (g.1.val 0 0).im = 0 := by nlinarith [sq_nonneg (g.1.val 0 0).im, sq_nonneg (g.1.val 0 1).re, sq_nonneg (g.1.val 0 1).im]
  have b1 : (g.1.val 0 1).re = 0 := by nlinarith [sq_nonneg (g.1.val 0 0).im, sq_nonneg (g.1.val 0 1).re, sq_nonneg (g.1.val 0 1).im]
  have b2 : (g.1.val 0 1).im = 0 := by nlinarith [sq_nonneg (g.1.val 0 0).im, sq_nonneg (g.1.val 0 1).re, sq_nonneg (g.1.val 0 1).im]
  have a : g.1.val 0 0 = 1 := Complex.ext re a2
  have b : g.1.val 0 1 = 0 := Complex.ext b1 b2
  rw [b, map_zero, neg_zero] at h1
  rw [a, map_one] at h2
  apply Subtype.ext
  apply Matrix.SpecialLinearGroup.ext
  intro i j; fin_cases i <;> fin_cases j <;> simp [a, b, h1, h2]

/-- The rotations that fix a point have one axis, so they form a cyclic group: the eigenvalue is an
injective character. -/
lemma fixer_cyclic (p : Pt) : ∃ s, fixer p = Subgroup.zpowers s := by
  obtain ⟨i, hi⟩ : ∃ i, p.rep i ≠ 0 := by
    by_contra! h
    exact p.rep_ne_zero (funext h)
  have ev (g : MulAction.stabilizer G p) :
      g.1.1.val.mulVec p.rep = (g.1.1.val.mulVec p.rep i / p.rep i) • p.rep := by
    have h : g.1.1 • Projectivization.mk ℂ p.rep p.rep_ne_zero = Projectivization.mk ℂ p.rep p.rep_ne_zero := by
      rw [p.mk_rep]; exact g.2
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff'] at h
    obtain ⟨a, ha⟩ := h
    have ha : a • p.rep = g.1.1.val.mulVec p.rep := ha
    rw [← ha, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hi]
  let χ : MulAction.stabilizer G p →* ℂ :=
    { toFun := fun g => g.1.1.val.mulVec p.rep i / p.rep i
      map_one' := by simp [hi]
      map_mul' := fun g h => by
        have : (g * h).1.1.val.mulVec p.rep = g.1.1.val.mulVec (h.1.1.val.mulVec p.rep) := by
          rw [Matrix.mulVec_mulVec]; rfl
        rw [this, ev h, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp }
  have inj : Function.Injective χ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have := ev g
    rw [show g.1.1.val.mulVec p.rep i / p.rep i = 1 from hg, one_smul] at this
    exact Subtype.ext (eq_one_of_fixed g.1 p.rep_ne_zero this)
  have cyc : IsCyclic (MulAction.stabilizer G p) := isCyclic_of_injective_ringHom χ inj
  obtain ⟨g, hg⟩ := cyc.exists_generator
  refine ⟨π g.1, le_antisymm ?_ ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    obtain ⟨k, hk⟩ := hg ⟨h, hh⟩
    refine ⟨k, ?_⟩
    change π g.1 ^ k = π h
    rw [← map_zpow]; exact congrArg π (congrArg Subtype.val hk)
  · rw [Subgroup.zpowers_le]
    exact ⟨g.1, g.2, rfl⟩

/-- Every point with a nontrivial stabiliser can be moved to one whose stabiliser is generated by
one of the three elements. -/
lemma normal_form (p : Pt) (hp : fixer p ≠ ⊥) : ∃ (g : G) (r : A5), (r = e2 ∨ r = e3 ∨ r = e5) ∧
    fixer (g • p) = Subgroup.zpowers r := by
  obtain ⟨s, hs⟩ := fixer_cyclic p
  obtain ⟨h, r, hr, e⟩ := conj_cyclic s (by
    rintro rfl; exact hp (by rw [hs, Subgroup.zpowers_one_eq_bot]))
  obtain ⟨g, rfl⟩ := π_surjective h
  refine ⟨g, r, hr, ?_⟩
  rw [← e]
  ext x
  obtain ⟨y, rfl⟩ := π_surjective x
  have t : y • g • p = g • p ↔ (g⁻¹ * y * g) • p = p := by
    rw [mul_smul, mul_smul, inv_smul_eq_iff]
  rw [mem_fixer, t, ← mem_fixer, hs, map_mul, map_mul, map_inv, Subgroup.mem_zpowers_iff,
    Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [conj_zpow, hk]; group⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [← hk, conj_zpow]; group⟩

/-- The two points on one axis are exchanged by a rotation. -/
lemma same_axis {p q : Pt} {r : A5} (hr : r = e2 ∨ r = e3 ∨ r = e5)
    (hp : fixer p = Subgroup.zpowers r) (hq : fixer q = Subgroup.zpowers r) : ∃ g : G, g • p = q := by
  by_cases hpq : p = q
  · exact ⟨1, by rw [one_smul, hpq]⟩
  obtain ⟨n, hn, out⟩ := normaliser r hr
  obtain ⟨y, hy⟩ := π_surjective r
  obtain ⟨g, rfl⟩ := π_surjective n
  refine ⟨g, ?_⟩
  have ord : orderOf r ≤ 5 := by
    rcases hr with rfl | rfl | rfl
    · rw [order_two]; norm_num
    · rw [order_three]; norm_num
    · rw [order_five]
  have r1 : r ≠ 1 := by
    rintro rfl
    rcases hr with h | h | h
    · have := order_two; rw [← h, orderOf_one] at this; omega
    · have := order_three; rw [← h, orderOf_one] at this; omega
    · have := order_five; rw [← h, orderOf_one] at this; omega
  have move : g • p ≠ p := by
    rw [ne_eq, ← mem_fixer, hp]
    intro hm
    rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at hm
    obtain ⟨k, hk, e⟩ := hm
    exact out ⟨k, by have := Finset.mem_range.mp hk; omega⟩ e.symm
  have f1 : y • p = p := by rw [← mem_fixer, hp, hy]; exact Subgroup.mem_zpowers r
  have f2 : y • q = q := by rw [← mem_fixer, hq, hy]; exact Subgroup.mem_zpowers r
  have f3 : y • g • p = g • p := by
    have : (g⁻¹ * y * g) • p = p := by
      rw [← mem_fixer, hp, map_mul, map_mul, map_inv, hy, hn]
      exact Subgroup.inv_mem _ (Subgroup.mem_zpowers r)
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this
  by_contra hne
  have := fix_three hpq move.symm (fun h => hne h.symm) f1 f2 f3
  exact r1 (by rw [← hy]; exact (π_eq_one y).mpr this)

/-! ### The orbits -/

/-- An orbit has `12`, `20`, `30` or `60` points. -/
lemma orbit_card (p : Pt) : Nat.card (MulAction.orbit G p) = 12 ∨ Nat.card (MulAction.orbit G p) = 20 ∨
    Nat.card (MulAction.orbit G p) = 30 ∨ Nat.card (MulAction.orbit G p) = 60 := by
  have h := card_orbit p
  by_cases hp : fixer p = ⊥
  · rw [hp, Subgroup.card_bot] at h; omega
  obtain ⟨g, r, hr, e⟩ := normal_form p hp
  have h := card_orbit (g • p)
  rw [MulAction.orbit_smul, e, Nat.card_zpowers] at h
  rcases hr with rfl | rfl | rfl
  · rw [order_two] at h; omega
  · rw [order_three] at h; omega
  · rw [order_five] at h; omega

/-- There is only one orbit with `12`, one with `20` and one with `30` points. -/
lemma orbit_unique {p q : Pt} (h : Nat.card (MulAction.orbit G p) = Nat.card (MulAction.orbit G q))
    (h60 : Nat.card (MulAction.orbit G p) ≠ 60) : ∃ g : G, g • p = q := by
  have key {p : Pt} (h : Nat.card (MulAction.orbit G p) ≠ 60) : fixer p ≠ ⊥ := by
    intro e
    have := card_orbit p
    rw [e, Subgroup.card_bot, mul_one] at this
    exact h this
  obtain ⟨g, r, hr, e⟩ := normal_form p (key h60)
  obtain ⟨g', r', hr', e'⟩ := normal_form q (key (h ▸ h60))
  have c := card_orbit (g • p)
  have c' := card_orbit (g' • q)
  rw [MulAction.orbit_smul, e, Nat.card_zpowers] at c
  rw [MulAction.orbit_smul, e', Nat.card_zpowers, ← h] at c'
  have o : orderOf r = orderOf r' := by
    apply Nat.eq_of_mul_eq_mul_left (n := Nat.card (MulAction.orbit G p)) _ (c.trans c'.symm)
    by_contra h0
    rw [show Nat.card (MulAction.orbit G p) = 0 by omega] at c
    omega
  have rr : r = r' := by
    rcases hr with rfl | rfl | rfl <;> rcases hr' with rfl | rfl | rfl <;>
      simp only [order_two, order_three, order_five] at o <;> first | rfl | omega
  subst rr
  obtain ⟨k, hk⟩ := same_axis hr e e'
  exact ⟨g'⁻¹ * k * g, by rw [mul_smul, mul_smul, hk, inv_smul_smul]⟩

/-- The twelve vertices are one orbit. -/
lemma orbit_vertices : MulAction.orbit G (pt 0) = Set.range pt := by
  ext p
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨j, h, -⟩ := π_rel g 0
    exact ⟨j, h.symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨g, hg⟩ := KleinRotations.transitive i
    exact ⟨g, hg⟩

lemma card_vertices : Nat.card (MulAction.orbit G (pt 0)) = 12 := by
  rw [orbit_vertices, Nat.card_coe_set_eq, ← Set.image_univ, Set.ncard_image_of_injective _ pt_injective,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end
end Arche.Lessons.Invariants.KleinOrbits
