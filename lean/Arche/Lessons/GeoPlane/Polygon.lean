import Arche.Lessons.GeoPlane.Corner
import Mathlib.Data.Set.Card

/-! The `2m` triangles around a corner form a polygon, and the images of the polygon tile the
space. The corner lies between the sides `0` and `1`. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Reflect
open Set Real Metric Topology

universe u
variable {X : Type u} [MetricSpace X] {M : CoxeterMatrix (Fin 3)} (D : Data X M)

lemma Data.at_finite {i j : Fin 3} (h : i ≠ j) : Finite (D.at i j) :=
  Nat.finite_of_card_ne_zero (by rw [D.at_card h]; have := D.two i j h; omega)

lemma Data.at_le (i j : Fin 3) : D.at i j ≤ D.group :=
  Subgroup.closure_mono (by rintro x (rfl | rfl) <;> exact ⟨_, rfl⟩)

/-- Among the images of a point of the sector the point itself is the nearest one to the third
side. -/
theorem Data.nearest {i j l : Fin 3} (h : i ≠ j) (hi : i ≠ l) (hj : j ≠ l) {x : X} (xi : 0 ≤ D.φ i x)
    (xj : 0 ≤ D.φ j x) {w : X ≃ᵢ X} (hw : w ∈ D.at i j) : D.φ l x ≤ D.φ l (w x) := by
  have fin := D.at_finite h
  have P := D.pair h
  have si : D.s i ∈ D.at i j := Subgroup.subset_closure (by simp)
  have sj : D.s j ∈ D.at i j := Subgroup.subset_closure (by simp)
  have m2 : ∀ {i j}, i ≠ j → 0 ≤ cos (π / M i j) ∧ cos (π / M i j) < 1 := fun {i j} h => by
    have : (2:ℝ) ≤ M i j := by exact_mod_cast D.two i j h
    have p := pi_pos
    have a : 0 < π / M i j := by positivity
    have b : π / M i j ≤ π/2 := div_le_div_of_nonneg_left p.le (by norm_num) this
    refine ⟨cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) b, ?_⟩
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl b a
  -- a small change of the distance makes the nearest point unique
  have key : ∀ ε > 0, D.φ l x - ε*(D.φ i x + D.φ j x) ≤ D.φ l (w x) - ε*(D.φ i (w x) + D.φ j (w x)) := by
    intro ε ε0
    obtain ⟨⟨u, hu⟩, hmin⟩ := Finite.exists_min fun u : D.at i j =>
      D.φ l (u.1 x) - ε*(D.φ i (u.1 x) + D.φ j (u.1 x))
    have a := hmin ⟨D.s i * u, mul_mem si hu⟩
    have b := hmin ⟨D.s j * u, mul_mem sj hu⟩
    change D.φ l (u x) - ε*(D.φ i (u x) + D.φ j (u x)) ≤
      D.φ l (D.s i (u x)) - ε*(D.φ i (D.s i (u x)) + D.φ j (D.s i (u x))) at a
    change D.φ l (u x) - ε*(D.φ i (u x) + D.φ j (u x)) ≤
      D.φ l (D.s j (u x)) - ε*(D.φ i (D.s j (u x)) + D.φ j (D.s j (u x))) at b
    rw [D.neg, D.mix i l hi, D.mix i j h] at a
    rw [D.neg, D.mix j l hj, D.mix j i (Ne.symm h), M.symmetric j i] at b
    have ci := (m2 hi).1
    have cj := (m2 hj).1
    have c := mul_pos ε0 (sub_pos.mpr (m2 h).2)
    have ui : 0 ≤ D.φ i (u x) := by
      refine nonneg_of_mul_nonneg_left (b := cos (π / M i l) + ε*(1 - cos (π / M i j))) ?_ (by linarith)
      linarith
    have uj : 0 ≤ D.φ j (u x) := by
      refine nonneg_of_mul_nonneg_left (b := cos (π / M j l) + ε*(1 - cos (π / M i j))) ?_ (by linarith)
      linarith
    have e : u x = x := by
      rcases P.meet hu xi xj ui uj with k | rfl | ⟨rfl, k⟩ | ⟨rfl, k⟩
      · obtain ⟨Q, -, -, sep⟩ := D.sep i j h
        have : ∀ v ∈ D.at i j, v x = x := by
          intro v hv
          induction hv using Subgroup.closure_induction with
          | mem y hy =>
            rcases hy with rfl | rfl
            · exact D.fix _ _ k.1
            · exact D.fix _ _ k.2
          | one => rfl
          | mul y z _ _ hy hz => change y (z x) = x; rw [hz, hy]
          | inv y _ hy => nth_rw 1 [← hy]; exact y.symm_apply_apply x
        exact this u hu
      · rfl
      · exact D.fix _ _ k
      · exact D.fix _ _ k
    have := hmin ⟨w, hw⟩
    change D.φ l (u x) - _ ≤ _ at this
    rwa [e] at this
  by_contra! lt
  set a := D.φ i x + D.φ j x
  set b := D.φ i (w x) + D.φ j (w x)
  have := key ((D.φ l x - D.φ l (w x))/(2*(|a - b| + 1))) (div_pos (by linarith) (by positivity))
  have q : (D.φ l x - D.φ l (w x))/(2*(|a - b| + 1)) * (a - b) ≤ (D.φ l x - D.φ l (w x))/2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [le_abs_self (a - b)]
  linarith

/-- The union of the triangles around the corner. -/
def Data.poly : Set X := ⋃ g ∈ D.at 0 1, g '' D.tri

lemma Data.mem_poly {x : X} : x ∈ D.poly ↔ ∃ g ∈ D.at 0 1, ∃ z ∈ D.tri, g z = x := by
  simp only [Data.poly, mem_iUnion₂, exists_prop, mem_image]

/-- The polygon is the intersection of half planes. -/
theorem Data.poly_eq : D.poly = {x | ∀ w ∈ D.at 0 1, 0 ≤ D.φ 2 (w x)} := by
  ext x
  rw [D.mem_poly]
  constructor
  · rintro ⟨g, hg, z, hz, rfl⟩ w hw
    exact (hz 2).trans (D.nearest (by decide) (by decide) (by decide) (hz 0) (hz 1) (mul_mem hw hg))
  · intro h
    obtain ⟨u, hu, a, b⟩ := (D.pair (by decide : (0 : Fin 3) ≠ 1)).reach x
    refine ⟨u⁻¹, inv_mem hu, u x, fun k => ?_, u.symm_apply_apply x⟩
    fin_cases k
    · exact a
    · exact b
    · exact h u hu

lemma Data.poly_inv {g : X ≃ᵢ X} (hg : g ∈ D.at 0 1) : g '' D.poly = D.poly := by
  have sub : ∀ g ∈ D.at 0 1, g '' D.poly ⊆ D.poly := by
    rintro g hg _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, z, hz, rfl⟩ := D.mem_poly.mp hx
    exact D.mem_poly.mpr ⟨g*u, mul_mem hg hu, z, hz, rfl⟩
  refine (sub g hg).antisymm fun x hx => ⟨g⁻¹ x, sub _ (inv_mem hg) ⟨x, hx, rfl⟩, g.apply_symm_apply x⟩

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

lemma Data.tri_inj {g g' : X ≃ᵢ X} (hg : g ∈ D.group) (hg' : g' ∈ D.group)
    (e : g '' D.tri = g' '' D.tri) : g = g' := by
  obtain ⟨p, hp⟩ := D.inner
  obtain ⟨z, hz, k⟩ : g p ∈ g' '' D.tri := by rw [← e]; exact ⟨p, fun i => (hp i).le, rfl⟩
  exact same_triangle D hg hg' (fun i => (hp i).le) hz k.symm fun i => (hp i).ne'

/-- The number of the triangles at a corner. -/
theorem Data.around {i j l : Fin 3} (h : i ≠ j) (cs : ∀ k, k = i ∨ k = j ∨ k = l) {P : X} (hi : D.φ i P = 0)
    (hj : D.φ j P = 0) (hl : 0 < D.φ l P) :
    {T | ∃ g ∈ D.group, T = g '' D.tri ∧ P ∈ T}.ncard = 2 * M i j := by
  have hP : P ∈ D.tri := fun k => by
    rcases cs k with rfl | rfl | rfl
    · exact hi.ge
    · exact hj.ge
    · exact hl.le
  have e : {T | ∃ g ∈ D.group, T = g '' D.tri ∧ P ∈ T} = (fun g : X ≃ᵢ X => g '' D.tri) '' (D.at i j : Set (X ≃ᵢ X)) := by
    ext T
    constructor
    · rintro ⟨g, hg, rfl, z, hz, k⟩
      have a := (poincare D).2.1 1 (one_mem _) g hg P hP z hz k.symm
      exact ⟨g, (D.at_stab cs hi hj hl g).mpr ⟨hg, by rw [a.1]; exact k.trans a.1⟩, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨a, b⟩ := (D.at_stab cs hi hj hl g).mp hg
      exact ⟨g, a, rfl, P, hP, b⟩
  rw [e, InjOn.ncard_image fun g hg g' hg' k => D.tri_inj (D.at_le i j hg) (D.at_le i j hg') k,
    ← Nat.card_coe_set_eq]
  exact D.at_card h

theorem Data.poly_cover : ⋃ g ∈ D.group, g '' D.poly = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨g, hg, z, hz, e⟩ := mem_iUnion₂.mp ((poincare D).1 ▸ mem_univ x)
  exact mem_iUnion₂.mpr ⟨g, hg, z, D.mem_poly.mpr ⟨1, one_mem _, z, hz, rfl⟩, e⟩

/-- Two images of the polygon with a common inner point are equal. -/
theorem Data.poly_disjoint (dense : D.tri ⊆ closure {x | ∀ i, 0 < D.φ i x}) {g g' : X ≃ᵢ X}
    (hg : g ∈ D.group) (hg' : g' ∈ D.group) (ne : g '' D.poly ≠ g' '' D.poly) :
    Disjoint (interior (g '' D.poly)) (interior (g' '' D.poly)) := by
  refine disjoint_left.mpr fun x hx hx' => ne ?_
  obtain ⟨y, hy, rfl⟩ := interior_subset hx
  obtain ⟨u, hu, z, hz, rfl⟩ := D.mem_poly.mp hy
  obtain ⟨p, a, hp⟩ := mem_closure_iff.mp (dense hz) ((g*u) ⁻¹' interior (g' '' D.poly))
    (isOpen_interior.preimage (g*u).continuous) hx'
  obtain ⟨y', hy', e⟩ := interior_subset a
  obtain ⟨u', hu', z', hz', rfl⟩ := D.mem_poly.mp hy'
  have := same_triangle D (mul_mem hg (D.at_le _ _ hu)) (mul_mem hg' (D.at_le _ _ hu')) (fun i => (hp i).le) hz'
    e.symm fun i => (hp i).ne'
  have im : ∀ (g u : X ≃ᵢ X), u ∈ D.at 0 1 → (g*u) '' D.poly = g '' D.poly := fun g u hu => by
    rw [show ((g*u : X ≃ᵢ X) : X → X) = g ∘ u from rfl, image_comp, D.poly_inv hu]
  rw [← im g u hu, this, im g' u' hu']

/-- The number of the polygons at the corner `P` between the sides `0` and `2`. The other corner
`Q` lies between the sides `0` and `1`. -/
theorem Data.poly_around {P Q : X} (P0 : D.φ 0 P = 0) (P1 : 0 < D.φ 1 P) (P2 : D.φ 2 P = 0)
    (Q0 : D.φ 0 Q = 0) (Q1 : D.φ 1 Q = 0) (Q2 : 0 < D.φ 2 Q) :
    {K | ∃ g ∈ D.group, K = g '' D.poly ∧ P ∈ K}.ncard = M 0 2 := by
  have cs : ∀ k : Fin 3, k = 0 ∨ k = 2 ∨ k = 1 := by decide
  have cs' : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have hP : P ∈ D.tri := fun k => by
    rcases cs k with rfl | rfl | rfl
    · exact P0.ge
    · exact P2.ge
    · exact P1.le
  have im : ∀ (g u : X ≃ᵢ X), u ∈ D.at 0 1 → (g*u) '' D.poly = g '' D.poly := fun g u hu => by
    rw [show ((g*u : X ≃ᵢ X) : X → X) = g ∘ u from rfl, image_comp, D.poly_inv hu]
  have s0 : D.s 0 ∈ D.at 0 1 := Subgroup.subset_closure (by simp)
  let f : Fin (M 0 2) → Set X := fun k => D.word 0 2 (k, false) '' D.poly
  have e : {K | ∃ g ∈ D.group, K = g '' D.poly ∧ P ∈ K} = range f := by
    ext K
    constructor
    · rintro ⟨g, hg, rfl, y, hy, k⟩
      obtain ⟨u, hu, z, hz, rfl⟩ := D.mem_poly.mp hy
      have a := (poincare D).2.1 1 (one_mem _) (g*u) (mul_mem hg (D.at_le _ _ hu)) P hP z hz k.symm
      have st := (D.at_stab cs P0 P2 P1 (g*u)).mpr ⟨mul_mem hg (D.at_le _ _ hu), by rw [a.1]; exact k.trans a.1⟩
      obtain ⟨n, hn, w | w⟩ := (D.pair (by decide : (0 : Fin 3) ≠ 2)).words st
      · exact ⟨⟨n, hn⟩, by rw [← im g u hu, w]; rfl⟩
      · refine ⟨⟨n, hn⟩, ?_⟩
        rw [← im g u hu, w, im _ _ s0]; rfl
    · rintro ⟨k, rfl⟩
      obtain ⟨a, b⟩ := (D.at_stab cs P0 P2 P1 _).mp (D.word_mem 0 2 (k, false))
      exact ⟨_, a, rfl, P, D.mem_poly.mpr ⟨1, one_mem _, P, hP, rfl⟩, b⟩
  have inj : Function.Injective f := by
    intro k k' h
    obtain ⟨p, hp⟩ := D.inner
    have hk := D.word_mem 0 2 (k, false)
    have hk' := D.word_mem 0 2 (k', false)
    have mem : D.word 0 2 (k, false) p ∈ f k' :=
      h ▸ ⟨p, D.mem_poly.mpr ⟨1, one_mem _, p, fun i => (hp i).le, rfl⟩, rfl⟩
    obtain ⟨y, hy, e⟩ := mem
    obtain ⟨u, hu, z, hz, rfl⟩ := D.mem_poly.mp hy
    have eq := same_triangle D (D.at_le _ _ hk) (mul_mem (D.at_le _ _ hk') (D.at_le _ _ hu))
      (fun i => (hp i).le) hz e.symm fun i => (hp i).ne'
    -- `u` belongs to both corners
    have hu2 : u ∈ D.at 0 2 := by
      have : u = (D.word 0 2 (k', false))⁻¹ * D.word 0 2 (k, false) := by rw [eq]; group
      rw [this]; exact mul_mem (inv_mem hk') hk
    have fQ : u Q = Q := ((D.at_stab cs' Q0 Q1 Q2 u).mp hu).2
    have m := (D.pair (by decide : (0 : Fin 3) ≠ 2)).meet hu2 (x := Q) Q0.ge Q2.le
      (by change 0 ≤ D.φ 0 (u Q); rw [fQ, Q0]) (by change 0 ≤ D.φ 2 (u Q); rw [fQ]; exact Q2.le)
    rcases m with m | m | m | m
    · exact absurd m.2 Q2.ne'
    · rw [m, mul_one] at eq
      exact congrArg Prod.fst (D.word_inj (by decide) eq)
    · rw [m.1] at eq
      have := D.word_inj (by decide : (0 : Fin 3) ≠ 2) (a₂ := (k', true)) eq
      exact absurd (congrArg Prod.snd this) (by simp)
    · exact absurd m.2 Q2.ne'
  rw [e, ← Nat.card_coe_set_eq, Nat.card_range_of_injective inj, Nat.card_eq_fintype_card, Fintype.card_fin]

end Arche.Lessons.GeoPlane.Reflect
