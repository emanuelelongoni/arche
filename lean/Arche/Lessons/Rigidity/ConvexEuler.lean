import Arche.Lessons.Rigidity.ConvexFaces
import Mathlib.Algebra.Module.Submodule.Union

/-! Euler's formula in dimension 3 and step 2 of geo.rigidity.convex.proof. Euler's formula is
proved by a sweep with a linear function that has different values at the vertices: each edge and
each facet is counted at its highest vertex. -/

open scoped Classical

noncomputable section
namespace Arche.Lessons.Rigidity.ConvexEuler
open ConvexPolygon ConvexVertex ConvexSigns ConvexFaces

/-- The number of the edges at `v`, of those that go down from `v`, and of the facets with the
highest vertex `v`. -/
def deg (V : Finset E) (v : E) : ℕ := (V.filter (Adj V v)).card
def down (V : Finset E) (c : D) (v : E) : ℕ := (V.filter fun w => Adj V v w ∧ c w < c v).card
def top (V : Finset E) (c : D) (v : E) : ℕ :=
  ((facets V).filter fun f => v ∈ f ∧ ∀ w ∈ f, c w ≤ c v).card

variable {V : Finset E}

/-- Numbers `0`, `1`, `2` add up to the number of the ones and an even number. -/
lemma sum_ones {α : Type*} (A : Finset α) (g : α → ℕ) (p : α → Prop) (hp : ∀ a, p a ↔ g a = 1)
    (hg : ∀ a ∈ A, g a ≤ 2) {m : ℕ} (h : ∑ a ∈ A, g a = 2 * m) :
    ∃ k, (A.filter p).card + 2 * k = 2 * m := by
  obtain rfl : p = fun a => g a = 1 := funext fun a => propext (hp a)
  refine ⟨(A.filter fun a => g a = 2).card, ?_⟩
  rw [← h, sum_le_two A g hg]
  congr 2
  ext a; simp

/-- A linear function with different values at the vertices. -/
lemma exists_generic (V : Finset E) : ∃ c : D, ∀ v ∈ V, ∀ w ∈ V, c v = c w → v = w := by
  obtain ⟨c, hc⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun p : {p : V × V // p.1 ≠ p.2} => (p.1.1 : E) - p.1.2)
    (fun p => sub_ne_zero.2 fun e => p.2 (Subtype.ext e))
  refine ⟨c, fun v hv w hw e => by_contra fun hne => ?_⟩
  exact hc ⟨(⟨v, hv⟩, ⟨w, hw⟩), fun k => hne (congrArg Subtype.val k)⟩ (by simp [e])

/-- Each pair of a symmetric relation is counted at both ends, and once at the higher end. -/
lemma handshake (A : Finset E) {c : D} (hc : ∀ v ∈ A, ∀ w ∈ A, c v = c w → v = w)
    (R : E → E → Prop) (hR : ∀ v w, R v w → R w v) (hirr : ∀ v, ¬ R v v) :
    ∑ v ∈ A, (A.filter (R v)).card = 2 * ∑ v ∈ A, (A.filter fun w => R v w ∧ c w < c v).card := by
  have h1 : ∑ v ∈ A, (A.filter fun w => R v w ∧ c w < c v).card =
      ∑ v ∈ A, (A.filter fun w => R v w ∧ c v < c w).card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := A)
      (fun v w => R v w ∧ c w < c v)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
    rw [this]
    refine Finset.sum_congr rfl fun v _ => congrArg _ (Finset.filter_congr fun w _ => ?_)
    exact and_congr_left fun _ => ⟨hR _ _, hR _ _⟩
  rw [two_mul]
  nth_rw 2 [h1]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext w
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hw, h⟩
      rcases lt_trichotomy (c w) (c v) with k | k | k
      · exact .inl ⟨hw, h, k⟩
      · exact absurd (hc w hw v hv k ▸ h) (hirr _)
      · exact .inr ⟨hw, h, k⟩
    · rintro (h | h) <;> exact ⟨h.1, h.2.1⟩
  · rw [Finset.disjoint_filter]
    exact fun w _ h k => lt_asymm h.2 k.2

section
variable (hV : Body V) {c : D} (hc : ∀ v ∈ V, ∀ w ∈ V, c v = c w → v = w)
include hV hc

/-- At a vertex between the lowest and the highest one, the edges that go down are the corners of
`Q` on one side of a line, and there is one side of `Q` less there. -/
lemma middle {v a b : E} (hv : v ∈ V) (ha : a ∈ V) (hb : b ∈ V) (hav : c a < c v)
    (hvb : c v < c b) : top V c v + 1 = down V c v := by
  obtain ⟨u, hu⟩ := hV.exposed v hv
  have h := isSection hu hV hv
  obtain ⟨x, hx, hxv⟩ := exists_lower hV hv c ha hav
  obtain ⟨y, hy, hyv⟩ := exists_lower hV hv (-c) hb (by simpa using hvb)
  have hyv' : c v < c y := by simpa using hyv
  have sgn : ∀ i ∈ V.erase v, (c (ray u v i) < 0 ↔ c i < c v) := fun i hi =>
    (ray_sign hu c (Finset.mem_erase.1 hi).2 (Finset.mem_erase.1 hi).1).2.1
  have two := crossed h (l := c) (fun i hi e => (Finset.mem_erase.1 hi.1).1
      (hc i (Finset.mem_erase.1 hi.1).2 v hv ((ray_sign hu c (Finset.mem_erase.1 hi.1).2
        (Finset.mem_erase.1 hi.1).1).1.1 e)))
    ((corner_iff hu hv).2 hx) ((corner_iff hu hv).2 hy)
    ((sgn x (Finset.mem_erase.2 ⟨hx.2.2.1.symm, hx.2.1⟩)).2 hxv)
    ((ray_sign hu c hy.2.1 hy.2.2.1.symm).2.2.2 hyv')
  have total := sum_plus h fun i => c (ray u v i) < 0
  rw [sum_le_two _ _ (plus_le h _)] at total
  change (changes _ _ _).card + _ = _ at total
  rw [two, corners_ray hu hv] at total
  have e1 : ((V.filter (Adj V v)).filter fun i => c (ray u v i) < 0).card = down V c v := by
    rw [down, Finset.filter_filter]
    refine congrArg _ (Finset.filter_congr fun i hi => and_congr_right fun k => ?_)
    exact sgn i (Finset.mem_erase.2 ⟨k.2.2.1.symm, hi⟩)
  have e2 : top V c v = ((sides (V.erase v) (ray u v)).filter fun s =>
      (plus (V.erase v) (ray u v) (fun i => c (ray u v i) < 0) s).card = 2).card := by
    have e3 := card_facets_at hu hv fun f => ∀ w ∈ f, c w ≤ c v
    refine Eq.trans (by rw [top]; convert e3) (b :=
      ((sides (V.erase v) (ray u v)).filter fun s => ∀ w ∈ insert v s, c w ≤ c v).card) ?_
    refine congrArg _ (Finset.filter_congr fun s hs => ?_)
    have hsub := Finset.mem_powerset.1 (Finset.mem_filter.1 hs).1
    obtain ⟨p, q, hpq, hp, hq, hps, hqs, -, seg, e⟩ :=
      plus_eq h (mem_sides.1 hs) fun i => c (ray u v i) < 0
    rw [e]
    constructor
    · intro k
      have neg : ∀ i ∈ s, c (ray u v i) < 0 := fun i hi => by
        have hi' := Finset.mem_erase.1 (hsub hi)
        exact (sgn i (hsub hi)).2 (lt_of_le_of_ne (k i (Finset.mem_insert_of_mem hi))
          fun e => hi'.1 (hc i hi'.2 v hv e))
      rw [Finset.filter_insert, Finset.filter_singleton, ite_eq_left (neg p hps), ite_eq_left (neg q hqs),
        Finset.card_pair hpq]
    · intro k i hi
      have full : ({p, q} : Finset E).filter (fun i => c (ray u v i) < 0) = {p, q} :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [k, Finset.card_pair hpq])
      have hp0 : c (ray u v p) < 0 :=
        (Finset.mem_filter.1 (full.ge (Finset.mem_insert_self p {q}))).2
      have hq0 : c (ray u v q) < 0 := (Finset.mem_filter.1
        (full.ge (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))).2
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact le_rfl
      · obtain ⟨α, β, hα, hβ, hαβ, e'⟩ := seg i hi
        refine ((sgn i (hsub hi)).1 ?_).le
        rw [← e', map_add, map_smul, map_smul]
        exact mean_neg hα hβ hαβ hp0 hq0
  omega

/-- Euler's formula `V - E + F = 2` (geo.polytopes.euler for `d = 3`), with `2E` written as the sum
of the numbers of the edges at the vertices. -/
theorem euler_sum : 2 * V.card + 2 * (facets V).card = ∑ v ∈ V, deg V v + 4 := by
  -- `V` has a lowest and a highest vertex, and they are different
  have hne : V.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    obtain ⟨l, hl, -⟩ := exists_line 0 0
    exact hl (hV.solid l 0 (by simp))
  obtain ⟨a, ha, ham⟩ := Finset.exists_min_image V c hne
  obtain ⟨b, hb, hbm⟩ := Finset.exists_max_image V c hne
  have hab : a ≠ b := by
    rintro rfl
    have all : ∀ v ∈ V, v = a := fun v hv => hc v hv a ha (le_antisymm (hbm v hv) (ham v hv))
    obtain ⟨l, hl, -⟩ := exists_line 0 0
    exact hl (hV.solid l (l a) fun v hv => by rw [all v hv])
  have lt_a : ∀ v ∈ V, v ≠ a → c a < c v := fun v hv h =>
    lt_of_le_of_ne (ham v hv) fun e => h (hc a ha v hv e).symm
  have lt_b : ∀ v ∈ V, v ≠ b → c v < c b := fun v hv h =>
    lt_of_le_of_ne (hbm v hv) fun e => h (hc v hv b hb e)
  -- the number `1 - down + top` is `1` at these two and `0` at the others
  have loc : ∀ v ∈ V, 1 + top V c v = down V c v + ((if v = a then 1 else 0) +
      (if v = b then 1 else 0)) := by
    intro v hv
    by_cases h1 : v = a
    · subst h1
      have d0 : down V c v = 0 := by
        rw [down, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun w hw k => (ham w hw).not_gt k.2
      have t0 : top V c v = 0 := by
        rw [top, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro f hf ⟨k1, k2⟩
        obtain ⟨_, _, -, -, -, h3⟩ := mem_facets.1 hf
        obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < f.card) v
        exact (lt_a w (facet_subset hf hw) hwv).not_ge (k2 w hw)
      simp [d0, t0, hab]
    by_cases h2 : v = b
    · subst h2
      have dt : top V c v = down V c v := by
        have h3 := card_at hV hv
        rw [top, down]
        convert h3 using 2
        · exact Finset.filter_congr fun f hf => and_iff_left fun w hw => hbm w (facet_subset hf hw)
        · exact Finset.filter_congr fun w hw => and_iff_left_of_imp fun k =>
            lt_b w hw k.2.2.1.symm
      simp [dt, h1, add_comm]
    · have := middle hV hc hv ha hb (lt_a v hv h1) (lt_b v hv h2)
      simp only [h1, h2, ite_false]; omega
  have hsum := Finset.sum_congr rfl loc
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' V a, Finset.sum_ite_eq' V b, ite_eq_left ha, ite_eq_left hb, Finset.sum_const,
    smul_eq_mul, mul_one] at hsum
  -- each facet has one highest vertex
  have hF : ∑ v ∈ V, top V c v = (facets V).card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := V) (t := facets V)
      (fun v f => v ∈ f ∧ ∀ w ∈ f, c w ≤ c v)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
    unfold top
    rw [this, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun f hf => ?_
    obtain ⟨_, _, -, -, -, h3⟩ := mem_facets.1 hf
    obtain ⟨t, ht, htm⟩ := Finset.exists_max_image f c (Finset.card_pos.1 (by omega))
    rw [Finset.card_eq_one]
    refine ⟨t, ?_⟩
    ext w
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h4⟩
      exact hc w h1 t (facet_subset hf ht) (le_antisymm (htm w h2) (h4 t ht))
    · rintro rfl; exact ⟨facet_subset hf ht, ht, htm⟩
  -- each edge has one higher end
  have hE : ∑ v ∈ V, deg V v = 2 * ∑ v ∈ V, down V c v :=
    handshake V hc (Adj V) (fun _ _ k => k.symm) fun v k => k.2.2.1 rfl
  omega

omit hc in
/-- The numbers of vertices of the facets add up to `2E`. -/
lemma sum_facets : ∑ f ∈ facets V, f.card = ∑ v ∈ V, deg V v := by
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := V) (t := facets V)
    (fun v f => v ∈ f)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
  rw [Finset.sum_congr rfl fun v hv => card_at hV hv] at this
  unfold deg
  rw [this]
  refine Finset.sum_congr rfl fun f hf => congrArg _ ?_
  ext v
  simp only [Finset.mem_filter]
  exact ⟨fun k => ⟨facet_subset hf k, k⟩, fun k => k.2⟩

/-- At a facet with `l` vertices the number of changes is even and at most `l`, so it is at most
`2l-4`. -/
lemma facet_changes {f : Finset E} (hf : f ∈ facets V) (σ : E → E → Prop)
    (hσ : ∀ v w, σ v w → σ w v) :
    (f.filter fun v => Change V (σ v) v f).card + 4 ≤ 2 * f.card := by
  have hs := handshake f (fun v hv w hw => hc v (facet_subset hf hv) w (facet_subset hf hw))
    (fun v w => Adj V v w ∧ σ v w) (fun v w k => ⟨k.1.symm, hσ _ _ k.2⟩) fun v k => k.1.2.2.1 rfl
  have le2 : ∀ v ∈ f, (f.filter fun w => Adj V v w ∧ σ v w).card ≤ 2 := fun v hv => by
    rw [← two_edges hV hf hv]
    exact Finset.card_le_card fun w hw => Finset.mem_filter.2
      ⟨(Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2.1⟩
  obtain ⟨k, hk⟩ := sum_ones f _ (fun v => Change V (σ v) v f)
    (fun v => by unfold Change; convert Iff.rfl) (fun v hv => by convert le2 v hv) hs
  have := Finset.card_filter_le f fun v => Change V (σ v) v f
  obtain ⟨_, _, -, -, -, h3⟩ := mem_facets.1 hf
  omega

end
end Arche.Lessons.Rigidity.ConvexEuler
