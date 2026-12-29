import Mathlib
import Arche.Lessons.Knots.FalseLinking
import Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Rigidity
import Arche.Lessons.Polytopes.EulerSweep
import Arche.Lessons.Simplicial.MayerVietoris
import Arche.Lessons.Simplicial.Components

/-!
Certificates for batch B85: the Whitehead link, four solutions on problems with two ends, the
octahedron, two tubes meeting in two rings, and element orders in `A_5` and `S_5`.
-/

namespace Arche.Lessons.Sol.L8.B85

/-! ### A5 and S5 -/

set_option maxRecDepth 20000 in
open Equiv in
/-- `x.grp.zoo.a5-and-s5.03.solution` -/
theorem a5_s5 :
    (¬ ∃ g : alternatingGroup (Fin 5), orderOf g = 6) ∧
    (∃ g : Perm (Fin 5), g = c[0, 1, 2] * c[3, 4] ∧ orderOf g = 6) ∧
    (¬ ∃ g : alternatingGroup (Fin 5), orderOf g = 4) ∧
    (∀ g : alternatingGroup (Fin 5), orderOf g = 2 →
      ∃! i : Fin 5, (g : Perm (Fin 5)) i = i) ∧
    (∀ g : Perm (Fin 5), orderOf g = 6 → g.cycleType = {3, 2} ∧ Perm.sign g = -1) ∧
    (∀ g : Perm (Fin 5), orderOf g = 4 → g.cycleType = {4} ∧ Perm.sign g = -1) ∧
    (∀ g : alternatingGroup (Fin 5), orderOf g = 2 → (g : Perm (Fin 5)).cycleType = {2, 2}) := by
  have t6 : ∀ g : Perm (Fin 5), g ^ 6 = 1 → g ^ 2 ≠ 1 → g ^ 3 ≠ 1 →
      g.cycleType = {3, 2} ∧ Perm.sign g = -1 := by decide
  have t4 : ∀ g : Perm (Fin 5), g ^ 4 = 1 → g ^ 2 ≠ 1 → g.cycleType = {4} ∧ Perm.sign g = -1 := by
    decide
  have t2 : ∀ g : Perm (Fin 5), Perm.sign g = 1 → g ^ 2 = 1 → g ≠ 1 → g.cycleType = {2, 2} := by
    decide
  have pw : ∀ (g : Perm (Fin 5)) (n m : ℕ), orderOf g = n → 0 < m → m < n → g ^ m ≠ 1 :=
    fun g n m h m0 mn e => by
      have := Nat.le_of_dvd m0 (h ▸ orderOf_dvd_of_pow_eq_one e)
      omega
  refine ⟨?_, ⟨_, rfl, ?_⟩, ?_, ?_,
    fun g h => t6 g (h ▸ pow_orderOf_eq_one g) (pw g 6 2 h (by norm_num) (by norm_num))
      (pw g 6 3 h (by norm_num) (by norm_num)),
    fun g h => t4 g (h ▸ pow_orderOf_eq_one g) (pw g 4 2 h (by norm_num) (by norm_num)),
    fun g h => by
      rw [← Subgroup.orderOf_coe] at h
      exact t2 g g.2 (h ▸ pow_orderOf_eq_one _) (fun e => by rw [e, orderOf_one] at h; omega)⟩
  · rintro ⟨g, hg⟩
    have key : ∀ g : Perm (Fin 5), Perm.sign g = 1 → g ^ 6 = 1 → g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide
    rw [← Subgroup.orderOf_coe] at hg
    rcases key g g.2 (hg ▸ pow_orderOf_eq_one _) with h | h
    · have := orderOf_dvd_of_pow_eq_one h; rw [hg] at this; omega
    · have := orderOf_dvd_of_pow_eq_one h; rw [hg] at this; omega
  · rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm h0 => ?_⟩
    interval_cases m <;> decide
  · rintro ⟨g, hg⟩
    have key : ∀ g : Perm (Fin 5), Perm.sign g = 1 → g ^ 4 = 1 → g ^ 2 = 1 := by decide
    rw [← Subgroup.orderOf_coe] at hg
    have := orderOf_dvd_of_pow_eq_one (key g g.2 (hg ▸ pow_orderOf_eq_one _))
    rw [hg] at this; omega
  · intro g hg
    have key : ∀ g : Perm (Fin 5), Perm.sign g = 1 → g ^ 2 = 1 → g ≠ 1 →
        ∃ i, g i = i ∧ ∀ j, g j = j → j = i := by decide
    rw [← Subgroup.orderOf_coe] at hg
    obtain ⟨i, hi, hu⟩ := key g g.2 (hg ▸ pow_orderOf_eq_one _)
      (fun h => by rw [h, orderOf_one] at hg; omega)
    exact ⟨i, hi, hu⟩

/-! ### The Whitehead link -/

section Whitehead
open Arche.Lessons.Knots Arche.Lessons.Knots.Diagram Arche.Lessons.Knots.Colouring
open Arche.Lessons.Knots.FalseLinking

/-- The wires on which a patch lies. -/
def wires {A : Type} : Patch A → List (Wire A)
  | .straight x y | .curl _ x y => [x, y]
  | .cross _ x y z | .pair _ x y z => [x, y, z]
  | .slide _ _ _ x y z v w => [x, y, z, v, w]

/-- `top.knots.false-linking.witness` -/
theorem whitehead_witness :
    whitehead = [.cross true a c d, .cross true d e c, .cross true c b a,
      .cross false e a b, .cross false b d e] ∧
    (∀ {A : Type} (D : Code A) (k l : ℕ) (g : A → Bool), (∀ p ∈ D, isolated g p) →
      (∀ p ∈ D, ∀ x ∈ wires p, ∀ y ∈ wires p, x.component = k → y.component = l →
        g x.label ≠ g y.label) → Linking.lk k l D = 0) ∧
    (∀ f : Fin 5 → ZMod 3, Valid fox whitehead f ↔
      2*f 0 = f 2 + f 3 ∧ 2*f 3 = f 2 + f 4 ∧ 2*f 2 = f 0 + f 1 ∧
      2*f 4 = f 0 + f 1 ∧ 2*f 1 = f 3 + f 4) ∧
    Linking.lk 0 1 whitehead = 0 ∧
    (∀ f : Fin 5 → ZMod 3, Valid fox whitehead f → ∀ i j, f i = f j) ∧
    count 3 whitehead = 3 ∧
    (∀ {A : Type} [Finite A] (D : Code A), Split D → 9 ≤ count 3 D) ∧
    (∀ {A : Type} (D : Code A), Chain whitehead D → ¬ Split D) ∧
    ¬ (∀ {A : Type} (D : Code A), Linking.lk 0 1 D = 0 →
      ∃ (B : Type) (E : Code B), Chain D E ∧ Split E) := by
  have sides : ∀ {A : Type} (D : Code A) (k l : ℕ) (g : A → Bool), (∀ p ∈ D, isolated g p) →
      (∀ p ∈ D, ∀ x ∈ wires p, ∀ y ∈ wires p, x.component = k → y.component = l →
        g x.label ≠ g y.label) → Linking.lk k l D = 0 := by
    intro A D k l g iso sep
    have nil : ∀ p ∈ D, Linking.trace k l p = [] := by
      intro p hp
      have ev : ∀ (s : Bool) (x y : Wire A), x ∈ wires p → y ∈ wires p → g x.label = g y.label →
          Linking.event k l s x y = [] := by
        intro s x y hx hy e
        unfold Linking.event
        rw [ite_eq_right]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact sep p hp x hx y hy h1 h2 e
        · exact sep p hp y hy x hx h2 h1 e.symm
      have i := iso p hp
      cases p with
      | straight => rfl
      | cross s x y z => exact ev _ _ _ (by simp [wires]) (by simp [wires]) i.1
      | curl s x y => exact ev _ _ _ (by simp [wires]) (by simp [wires]) rfl
      | pair s x y z =>
        simp only [Linking.trace]
        rw [ev _ x y (by simp [wires]) (by simp [wires]) i.1,
          ev _ x y (by simp [wires]) (by simp [wires]) i.1, List.append_nil]
      | slide side s t x y z v w =>
        simp only [Linking.trace]
        rw [ev _ x y (by simp [wires]) (by simp [wires]) i.1,
          ev _ x z (by simp [wires]) (by simp [wires]) (i.1.trans i.2.1),
          ev _ y z (by simp [wires]) (by simp [wires]) i.2.1]
        simp
    have : Linking.signs k l D = [] := List.flatMap_eq_nil_iff.mpr nil
    simp [Linking.lk, this, Linking.total]
  refine ⟨rfl, sides, fun f => ?_, FalseLinking.zero, fun f hf i j => ?_, obstruction.1, ?_,
    obstruction.2, ?_⟩
  · rw [equations]
    simp only [sub_eq_iff_eq_add]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3,
        by linear_combination h4, by linear_combination h5⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3,
        by linear_combination h4, by linear_combination h5⟩
  · exact (same ⟨f, hf⟩ i).trans (same ⟨f, hf⟩ j).symm
  · intro A _ D h
    have e := Nat.card_le_card_of_injective _ (independent h).some.injective
    have : Nat.card (Bool → FalseLinking.F) = 9 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [this] at e
    exact e
  · intro h
    obtain ⟨B, E, c, s⟩ := h whitehead FalseLinking.zero
    exact obstruction.2 E c s

end Whitehead

/-! ### Against the push -/

/-- `x.ana.ends.against-the-push.solution` -/
theorem against_the_push :
    (∀ (a b : ℝ), a < b → ∀ (p p' q u u' u'' : ℝ → ℝ),
      (∀ x ∈ Set.Icc a b, 0 < p x) → (∀ x ∈ Set.Icc a b, 0 ≤ q x) →
      (∀ x ∈ Set.Icc a b, HasDerivWithinAt p (p' x) (Set.Icc a b) x) →
      (∀ x ∈ Set.Icc a b, HasDerivWithinAt u (u' x) (Set.Icc a b) x) →
      (∀ x ∈ Set.Icc a b, HasDerivWithinAt u' (u'' x) (Set.Icc a b) x) →
      (∀ x ∈ Set.Icc a b, 0 ≤ -(p' x * u' x + p x * u'' x) + q x * u x) →
      u a = 0 → u b = 0 → ∀ x ∈ Set.Icc a b, 0 ≤ u x) ∧
    (∀ ω : ℝ, 0 < ω → (∀ k : ℤ, ω ≠ k * Real.pi) →
      ∀ G : ℝ → ℝ → ℝ, (∀ x s, G x s =
        if x ≤ s then Real.sin (ω*x) * Real.sin (ω*(1-s)) / (ω * Real.sin ω)
        else Real.sin (ω*s) * Real.sin (ω*(1-x)) / (ω * Real.sin ω)) →
      (∀ x s, G x s = G s x) ∧
      ∀ f : ℝ → ℝ, Continuous f →
        (∃ u u' : ℝ → ℝ, (∀ x, HasDerivAt u (u' x) x) ∧
          (∀ x, HasDerivAt u' (-(ω^2 * u x) - f x) x) ∧ u 0 = 0 ∧ u 1 = 0 ∧
          ∀ x ∈ Set.Icc (0:ℝ) 1, u x = ∫ s in (0:ℝ)..1, G x s * f s) ∧
        (∀ v v' : ℝ → ℝ,
          (∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt v (v' x) (Set.Icc 0 1) x) →
          (∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt v' (-(ω^2 * v x) - f x) (Set.Icc 0 1) x) →
          v 0 = 0 → v 1 = 0 → ∀ x ∈ Set.Icc (0:ℝ) 1, v x = ∫ s in (0:ℝ)..1, G x s * f s)) ∧
    (∀ ω : ℝ, ω = 3 * Real.pi / 2 →
      Real.sin (ω*(1/2)) * Real.sin (ω*(1-1/2)) / (ω * Real.sin ω) = -(1 / (3 * Real.pi)) ∧
      -(1 / (3 * Real.pi)) < 0) ∧
    (∀ ω : ℝ, Real.pi < ω → ω < 2 * Real.pi →
      Real.sin (ω*(1/2)) * Real.sin (ω*(1-1/2)) / (ω * Real.sin ω) < 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 3
  · intro ω h1 h2
    have p := Real.pi_pos
    have a : 0 < Real.sin (ω*(1/2)) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have b : Real.sin ω < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := ω - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this
      linarith
    rw [show (1:ℝ) - 1/2 = 1/2 by norm_num]
    exact div_neg_of_pos_of_neg (mul_pos a a) (mul_neg_of_pos_of_neg (by linarith) b)
  · intro a b hab p p' q u u' u'' hp hq dp du du' hL ha hb x₀ hx₀
    by_contra hneg
    rw [not_le] at hneg
    have cu : ContinuousOn u (Set.Icc a b) := fun x hx => (du x hx).continuousWithinAt
    set S := Set.Icc a x₀ ∩ u ⁻¹' Set.Ici 0 with hS
    set T := Set.Icc x₀ b ∩ u ⁻¹' Set.Ici 0 with hT
    have sub1 : Set.Icc a x₀ ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx₀.2
    have sub2 : Set.Icc x₀ b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hx₀.1
    have cS : IsClosed S := (cu.mono sub1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have cT : IsClosed T := (cu.mono sub2).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have neS : S.Nonempty := ⟨a, ⟨le_rfl, hx₀.1⟩, by simp [ha]⟩
    have neT : T.Nonempty := ⟨b, ⟨hx₀.2, le_rfl⟩, by simp [hb]⟩
    have bS : BddAbove S := ⟨x₀, fun y hy => hy.1.2⟩
    have bT : BddBelow T := ⟨x₀, fun y hy => hy.1.1⟩
    have mc := cS.csSup_mem neS bS
    have md := cT.csInf_mem neT bT
    set c := sSup S with hc
    set d := sInf T with hd
    have cx : c < x₀ := lt_of_le_of_ne mc.1.2 (fun h => by
      have : 0 ≤ u c := mc.2
      rw [h] at this; linarith)
    have xd : x₀ < d := lt_of_le_of_ne md.1.1 (fun h => by
      have : 0 ≤ u d := md.2
      rw [← h] at this; linarith)
    have subcd : Set.Icc c d ⊆ Set.Icc a b := Set.Icc_subset_Icc mc.1.1 md.1.2
    have inside : ∀ y ∈ Set.Ioo c d, u y < 0 := by
      intro y hy
      by_contra h
      rw [not_lt] at h
      rcases le_total y x₀ with hyx | hyx
      · have : y ≤ c := le_csSup bS ⟨⟨mc.1.1.trans hy.1.le, hyx⟩, h⟩
        exact absurd hy.1 (not_lt.mpr this)
      · have : d ≤ y := csInf_le bT ⟨⟨hyx, hy.2.le.trans md.1.2⟩, h⟩
        exact absurd hy.2 (not_lt.mpr this)
    have uc : u c = 0 := by
      refine le_antisymm ?_ mc.2
      by_contra h
      rw [not_le] at h
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo' cx.le
        (cu.mono ((Set.Icc_subset_Icc_right xd.le).trans subcd)) ⟨hneg, h⟩
      have := inside y ⟨hy.1, hy.2.trans xd⟩
      linarith
    have ud : u d = 0 := by
      refine le_antisymm ?_ md.2
      by_contra h
      rw [not_le] at h
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo xd.le
        (cu.mono ((Set.Icc_subset_Icc_left cx.le).trans subcd)) ⟨hneg, h⟩
      have := inside y ⟨cx.trans hy.1, hy.2⟩
      linarith
    have nhds : ∀ y ∈ Set.Ioo a b, Set.Icc a b ∈ nhds y := fun y hy => Icc_mem_nhds hy.1 hy.2
    have inab : ∀ y ∈ Set.Ioo c d, y ∈ Set.Ioo a b := fun y hy =>
      ⟨mc.1.1.trans_lt hy.1, hy.2.trans_le md.1.2⟩
    have anti : AntitoneOn (fun y => p y * u' y) (Set.Icc c d) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c d)
        (f' := fun y => p' y * u' y + p y * u'' y)
      · exact fun y hy => (((dp y (subcd hy)).mul (du' y (subcd hy))).continuousWithinAt).mono subcd
      · intro y hy
        rw [interior_Icc] at hy
        have m := inab y hy
        exact (((dp y ⟨m.1.le, m.2.le⟩).hasDerivAt (nhds y m)).mul
          ((du' y ⟨m.1.le, m.2.le⟩).hasDerivAt (nhds y m))).hasDerivWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have m := inab y hy
        have h1 := hL y ⟨m.1.le, m.2.le⟩
        have h2 : q y * u y ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hq y ⟨m.1.le, m.2.le⟩) (inside y hy).le
        linarith
    have at_in : ∀ l r, c ≤ l → r ≤ d → l < r →
        ∃ y ∈ Set.Ioo l r, u' y = (u r - u l) / (r - l) := by
      intro l r hl hr hlr
      refine exists_hasDerivAt_eq_slope u u' hlr
        (cu.mono ((Set.Icc_subset_Icc hl hr).trans subcd)) (fun y hy => ?_)
      have m := inab y ⟨hl.trans_lt hy.1, hy.2.trans_le hr⟩
      exact (du y ⟨m.1.le, m.2.le⟩).hasDerivAt (nhds y m)
    obtain ⟨y, hy, ey⟩ := at_in c x₀ le_rfl xd.le cx
    obtain ⟨z, hz, ez⟩ := at_in x₀ d cx.le le_rfl xd
    have ny : u' y < 0 := by
      rw [ey, uc]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have pz : 0 < u' z := by
      rw [ez, ud]; exact div_pos (by linarith) (by linarith)
    have ycd : y ∈ Set.Icc c d := ⟨hy.1.le, (hy.2.trans xd).le⟩
    have zcd : z ∈ Set.Icc c d := ⟨(cx.trans hz.1).le, hz.2.le⟩
    have := anti ycd zcd (hy.2.trans hz.1).le
    have h1 : p y * u' y < 0 := mul_neg_of_pos_of_neg (hp y (subcd ycd)) ny
    have h2 : 0 < p z * u' z := mul_pos (hp z (subcd zcd)) pz
    simp only at this
    linarith
  · intro ω hω hk G hG
    have sn : Real.sin ω ≠ 0 := by
      intro h
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
      exact hk n hn.symm
    have W : ω * Real.sin ω ≠ 0 := mul_ne_zero hω.ne' sn
    constructor
    · intro x s
      rw [hG, hG]
      rcases lt_trichotomy x s with h | h | h
      · rw [if_pos h.le, if_neg (not_le.mpr h)]
      · rw [h]
      · rw [if_neg (not_le.mpr h), if_pos h.le]
    intro f hf
    have d1 : ∀ x : ℝ, HasDerivAt (fun t => Real.sin (ω*t)) (ω * Real.cos (ω*x)) x := fun x => by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul ω).sin
    have c1 : ∀ x : ℝ, HasDerivAt (fun t => Real.cos (ω*t)) (-(ω * Real.sin (ω*x))) x := fun x => by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul ω).cos
    have d2 : ∀ x : ℝ, HasDerivAt (fun t => Real.sin (ω*(1-t))) (-(ω * Real.cos (ω*(1-x)))) x :=
      fun x => by
        simpa [mul_comm] using (((hasDerivAt_id x).const_sub 1).const_mul ω).sin
    have c2 : ∀ x : ℝ, HasDerivAt (fun t => Real.cos (ω*(1-t))) (ω * Real.sin (ω*(1-x))) x :=
      fun x => by
        simpa [mul_comm] using (((hasDerivAt_id x).const_sub 1).const_mul ω).cos
    set g1 := fun s => Real.sin (ω*s) * f s with hg1
    set g2 := fun s => Real.sin (ω*(1-s)) * f s with hg2
    have cg1 : Continuous g1 := by fun_prop
    have cg2 : Continuous g2 := by fun_prop
    set I := fun x => ∫ s in (0:ℝ)..x, g1 s with hI
    set J := fun x => ∫ s in x..(1:ℝ), g2 s with hJ
    have dI : ∀ x, HasDerivAt I (g1 x) x := fun x => (cg1.integral_hasStrictDerivAt 0 x).hasDerivAt
    have dJ : ∀ x, HasDerivAt J (-(g2 x)) x := fun x =>
      intervalIntegral.integral_hasDerivAt_left (cg2.intervalIntegrable _ _)
        cg2.aestronglyMeasurable.stronglyMeasurableAtFilter cg2.continuousAt
    set u := fun x => (Real.sin (ω*(1-x)) * I x + Real.sin (ω*x) * J x) / (ω * Real.sin ω) with hu
    set u' := fun x => (-(ω * Real.cos (ω*(1-x))) * I x + ω * Real.cos (ω*x) * J x) /
      (ω * Real.sin ω) with hu'
    have du : ∀ x, HasDerivAt u (u' x) x := by
      intro x
      have h := (((d2 x).mul (dI x)).add ((d1 x).mul (dJ x))).div_const (ω * Real.sin ω)
      refine h.congr_deriv ?_
      simp only [hu', hg1, hg2]; ring
    have wr : ∀ x, Real.cos (ω*(1-x)) * Real.sin (ω*x) + Real.cos (ω*x) * Real.sin (ω*(1-x))
        = Real.sin ω := by
      intro x
      have := Real.sin_add (ω*x) (ω*(1-x))
      rw [show ω*x + ω*(1-x) = ω by ring] at this
      rw [this]; ring
    have du' : ∀ x, HasDerivAt u' (-(ω^2 * u x) - f x) x := by
      intro x
      have h := ((((c2 x).const_mul ω).neg.mul (dI x)).add
        (((c1 x).const_mul ω).mul (dJ x))).div_const (ω * Real.sin ω)
      refine h.congr_deriv ?_
      simp only [hu, hg1, hg2, Pi.neg_apply]
      field_simp
      linear_combination (-(f x)) * wr x
    have u0 : u 0 = 0 := by simp [hu, hI]
    have u1 : u 1 = 0 := by simp [hu, hJ]
    have formula : ∀ x ∈ Set.Icc (0:ℝ) 1, u x = ∫ s in (0:ℝ)..1, G x s * f s := by
      intro x hx
      have e1 : Set.EqOn (fun s => G x s * f s)
          (fun s => Real.sin (ω*(1-x)) / (ω * Real.sin ω) * g1 s) (Set.uIcc 0 x) := by
        intro s hs
        rw [Set.uIcc_of_le hx.1] at hs
        simp only [hG, hg1]
        rcases eq_or_lt_of_le hs.2 with h | h
        · rw [if_pos h.ge, h]; ring
        · rw [if_neg (not_le.mpr h)]; ring
      have e2 : Set.EqOn (fun s => G x s * f s)
          (fun s => Real.sin (ω*x) / (ω * Real.sin ω) * g2 s) (Set.uIcc x 1) := by
        intro s hs
        rw [Set.uIcc_of_le hx.2] at hs
        simp only [hG, hg2, if_pos hs.1]
        ring
      have i1 : IntervalIntegrable (fun s => G x s * f s) MeasureTheory.volume 0 x :=
        ((continuous_const.mul cg1).intervalIntegrable _ _).congr
          (fun s hs => (e1 (Set.uIoc_subset_uIcc hs)).symm)
      have i2 : IntervalIntegrable (fun s => G x s * f s) MeasureTheory.volume x 1 :=
        ((continuous_const.mul cg2).intervalIntegrable _ _).congr
          (fun s hs => (e2 (Set.uIoc_subset_uIcc hs)).symm)
      rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
        intervalIntegral.integral_congr e1, intervalIntegral.integral_congr e2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp only [hu, hI, hJ]; ring
    refine ⟨⟨u, u', du, du', u0, u1, formula⟩, ?_⟩
    intro v v' dv dv' v0 v1 x hx
    rw [← formula x hx]
    set e := fun t => v t - u t with he
    set e' := fun t => v' t - u' t with he'
    have de : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt e (e' t) (Set.Icc 0 1) t := fun t ht =>
      (dv t ht).sub (du t).hasDerivWithinAt
    have de' : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt e' (-(ω^2 * e t)) (Set.Icc 0 1) t := by
      intro t ht
      refine ((dv' t ht).sub (du' t).hasDerivWithinAt).congr_deriv ?_
      simp only [he]; ring
    have const : ∀ h : ℝ → ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt h 0 (Set.Icc 0 1) t) →
        ∀ t ∈ Set.Icc (0:ℝ) 1, h t = h 0 := by
      intro h dh
      refine constant_of_has_deriv_right_zero (fun t ht => (dh t ht).continuousWithinAt)
        (fun t ht => ?_)
      exact (dh t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    have k1 := const (fun t => e' t * Real.sin (ω*t) - ω * e t * Real.cos (ω*t)) (fun t ht => by
      refine (((de' t ht).mul (d1 t).hasDerivWithinAt).sub
        (((de t ht).const_mul ω).mul (c1 t).hasDerivWithinAt)).congr_deriv ?_
      ring)
    have k2 := const (fun t => e' t * Real.cos (ω*t) + ω * e t * Real.sin (ω*t)) (fun t ht => by
      refine (((de' t ht).mul (c1 t).hasDerivWithinAt).add
        (((de t ht).const_mul ω).mul (d1 t).hasDerivWithinAt)).congr_deriv ?_
      ring)
    have e0 : e 0 = 0 := by simp [he, v0, u0]
    have e1 : e 1 = 0 := by simp [he, v1, u1]
    have all : ∀ t ∈ Set.Icc (0:ℝ) 1, ω * e t = e' 0 * Real.sin (ω*t) := by
      intro t ht
      have a1 := k1 t ht
      have a2 := k2 t ht
      simp only [mul_zero, Real.sin_zero, Real.cos_zero, e0, sub_zero, add_zero, zero_mul,
        mul_one] at a1 a2
      linear_combination (Real.sin (ω*t)) * a2 - (Real.cos (ω*t)) * a1
        - (ω * e t) * Real.sin_sq_add_cos_sq (ω*t)
    have s0 : e' 0 = 0 := by
      have := all 1 ⟨zero_le_one, le_rfl⟩
      rw [e1, mul_zero, mul_one] at this
      exact (mul_eq_zero.mp this.symm).resolve_right sn
    have := all x hx
    rw [s0, zero_mul] at this
    have := (mul_eq_zero.mp this).resolve_left hω.ne'
    simp only [he] at this
    linarith
  · rintro ω rfl
    have h1 : Real.sin (3 * Real.pi / 2 * (1/2)) = Real.sqrt 2 / 2 := by
      rw [show 3 * Real.pi / 2 * (1/2) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four]
    have h2 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    refine ⟨?_, ?_⟩
    · rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, h1, h2]
      have := Real.pi_ne_zero
      field_simp
      nlinarith [s2]
    · have := Real.pi_pos
      rw [neg_lt_zero]; positivity

/-! ### A rope that nobody holds -/

/-- `x.ana.ends.free-ends.solution` -/
theorem free_ends :
    (∀ u u' : ℝ → ℝ, (∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt u (u' x) (Set.Icc 0 1) x) →
      (∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt u' 0 (Set.Icc 0 1) x) → u' 0 = 0 → u' 1 = 0 →
      ∃ t : ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1, u x = t) ∧
    (∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) →
      let Sol : (ℝ → ℝ) → Prop := fun u => ∃ u' : ℝ → ℝ,
        (∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt u (u' x) (Set.Icc 0 1) x) ∧
        (∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt u' (-(f x)) (Set.Icc 0 1) x) ∧
        u' 0 = 0 ∧ u' 1 = 0
      ((∃ u, Sol u) ↔ ∫ x in (0:ℝ)..1, f x = 0) ∧
      (∀ u, Sol u → ∀ t : ℝ, Sol (fun x => u x + t)) ∧
      (∀ u v, Sol u → Sol v → ∃ t : ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1, v x = u x + t)) ∧
    (∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) → (∀ x ∈ Set.Icc (0:ℝ) (1/2), f x = 1) →
      (∫ x in (0:ℝ)..1, f x = 0) → ∫ x in (1/2:ℝ)..1, f x = -(1/2)) ∧
    (∃ f : ℝ → ℝ, Continuous f ∧ (∀ x ∈ Set.Icc (0:ℝ) (1/2), f x = 1) ∧
      ∫ x in (0:ℝ)..1, f x = 0) := by
  have half : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) → (∀ x ∈ Set.Icc (0:ℝ) (1/2), f x = 1) →
      (∫ x in (0:ℝ)..1, f x) = 1/2 + ∫ x in (1/2:ℝ)..1, f x := by
    intro f hf h1
    have i1 : IntervalIntegrable f MeasureTheory.volume 0 (1/2) :=
      (hf.mono (Set.Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    have i2 : IntervalIntegrable f MeasureTheory.volume (1/2) 1 :=
      (hf.mono (Set.Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_congr (g := fun _ => (1:ℝ))
        (fun x hx => h1 x (by rwa [Set.uIcc_of_le (by norm_num)] at hx))]
    norm_num
  have const : ∀ h : ℝ → ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt h 0 (Set.Icc 0 1) t) →
      ∀ t ∈ Set.Icc (0:ℝ) 1, h t = h 0 := by
    intro h dh
    refine constant_of_has_deriv_right_zero (fun t ht => (dh t ht).continuousWithinAt)
      (fun t ht => ?_)
    exact (dh t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  refine ⟨fun u u' du du' a _ => ?_, fun f hf => ?_, fun f hf h1 h0 => ?_, ?_⟩
  · have z : ∀ t ∈ Set.Icc (0:ℝ) 1, u' t = 0 := fun t ht => (const u' du' t ht).trans a
    exact ⟨u 0, const u (fun t ht => (du t ht).congr_deriv (z t ht))⟩
  swap
  · have := half f hf h1
    linarith
  swap
  · refine ⟨fun x => 1 - 8 * max (x - 1/2) 0, by fun_prop, fun x hx => ?_, ?_⟩
    · have : x - 1/2 ≤ 0 := by linarith [hx.2]
      simp only [max_eq_right this, mul_zero, sub_zero]
    · have cf : Continuous (fun x : ℝ => 1 - 8 * max (x - 1/2) 0) := by fun_prop
      rw [half _ cf.continuousOn (fun x hx => by
          have : x - 1/2 ≤ 0 := by linarith [hx.2]
          simp only [max_eq_right this, mul_zero, sub_zero]),
        intervalIntegral.integral_congr (g := fun x => 5 - 8 * x) (fun x hx => by
          rw [Set.uIcc_of_le (by norm_num)] at hx
          simp only [max_eq_left (sub_nonneg.mpr hx.1)]
          ring)]
      rw [intervalIntegral.integral_sub (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul, integral_id]
      norm_num
  intro Sol
  have zeroone : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 ∧ (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  set g := Set.IccExtend (zero_le_one' ℝ) ((Set.Icc (0:ℝ) 1).domRestrict f) with hg
  have cg : Continuous g := hf.domRestrict.Icc_extend'
  have gf : ∀ x ∈ Set.Icc (0:ℝ) 1, g x = f x := fun x hx => by
    rw [hg, Set.IccExtend_of_mem _ _ hx]; rfl
  have intg : (∫ x in (0:ℝ)..1, g x) = ∫ x in (0:ℝ)..1, f x :=
    intervalIntegral.integral_congr (fun x hx => gf x (by rwa [Set.uIcc_of_le zero_le_one] at hx))
  set P := fun x => ∫ s in (0:ℝ)..x, g s with hP
  have dP : ∀ x, HasDerivAt P (g x) x := fun x => (cg.integral_hasStrictDerivAt 0 x).hasDerivAt
  have cP : Continuous P := continuous_iff_continuousAt.mpr fun x => (dP x).continuousAt
  have P0 : P 0 = 0 := by simp [hP]
  have P1 : P 1 = ∫ x in (0:ℝ)..1, f x := intg
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨u, u', du, du', a, b⟩
    have k := const (fun t => u' t + P t) (fun t ht => by
      refine ((du' t ht).add (dP t).hasDerivWithinAt).congr_deriv ?_
      rw [gf t ht]; ring) 1 zeroone.2
    rw [b, a, P0, P1] at k
    simpa using k
  · intro h
    refine ⟨fun x => -∫ t in (0:ℝ)..x, P t, fun x => -(P x), fun x _ => ?_, fun x hx => ?_,
      by simp [P0], by simp [P1, h]⟩
    · exact ((cP.integral_hasStrictDerivAt 0 x).hasDerivAt).neg.hasDerivWithinAt
    · rw [← gf x hx]
      exact (dP x).neg.hasDerivWithinAt
  · rintro u ⟨u', du, du', a, b⟩ t
    exact ⟨u', fun x hx => (du x hx).add_const t, du', a, b⟩
  · rintro u v ⟨u', du, du', a, -⟩ ⟨v', dv, dv', c, -⟩
    have k := const (fun t => v' t - u' t) (fun t ht => by
      refine ((dv' t ht).sub (du' t ht)).congr_deriv ?_
      ring)
    have eq : ∀ t ∈ Set.Icc (0:ℝ) 1, v' t = u' t := by
      intro t ht
      have := k t ht
      rw [a, c, sub_zero] at this
      linarith
    have m := const (fun t => v t - u t) (fun t ht => by
      refine ((dv t ht).sub (du t ht)).congr_deriv ?_
      rw [eq t ht, sub_self])
    refine ⟨v 0 - u 0, fun x hx => ?_⟩
    have := m x hx
    linarith

/-! ### Harmonic numbers -/

private lemma summ {a : ℕ → ℝ} {M : ℝ} (ha : ∀ n, |a n| ≤ M / n.factorial) (x : ℝ) :
    Summable (fun n => a n * x^n) := by
  refine Summable.of_norm_bounded (g := fun n => M * (|x|^n / n.factorial))
    ((Real.summable_pow_div_factorial |x|).mul_left M) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |a n| * |x|^n ≤ M / n.factorial * |x|^n :=
        mul_le_mul_of_nonneg_right (ha n) (by positivity)
    _ = M * (|x|^n / n.factorial) := by ring

private lemma shift_bound {a : ℕ → ℝ} {M : ℝ} (ha : ∀ n, |a n| ≤ M / n.factorial) (n : ℕ) :
    |((n:ℝ)+1) * a (n+1)| ≤ M / n.factorial := by
  have h := ha (n+1)
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)+1)]
  rw [Nat.factorial_succ] at h
  push_cast at h
  have hp : (0:ℝ) < (n:ℝ)+1 := by positivity
  calc ((n:ℝ)+1) * |a (n+1)| ≤ ((n:ℝ)+1) * (M / (((n:ℝ)+1) * n.factorial)) :=
        mul_le_mul_of_nonneg_left h hp.le
    _ = M / n.factorial := by field_simp

private lemma deriv_series {a : ℕ → ℝ} {M : ℝ} (ha : ∀ n, |a n| ≤ M / n.factorial) (x : ℝ) :
    HasDerivAt (fun x => ∑' n, a n * x^n) (∑' n : ℕ, ((n:ℝ)+1) * a (n+1) * x^n) x := by
  set R := |x| + 1 with hR
  have R0 : 0 < R := by positivity
  set b := fun n : ℕ => (n:ℝ) * a n with hb
  have key : HasDerivAt (fun x => ∑' n, a n * x^n) (∑' n, b n * x^(n-1)) x := by
    have bsum : Summable (fun n => |b n| * R^(n-1)) := by
      rw [← summable_nat_add_iff 1]
      have h := (summ (a := fun n : ℕ => ((n:ℝ)+1) * a (n+1)) (M := M) (shift_bound ha) R).abs
      refine h.congr (fun n => ?_)
      rw [abs_mul, abs_of_pos (pow_pos R0 n), Nat.add_sub_cancel]
      simp only [hb]; push_cast; rfl
    have mem : x ∈ Metric.ball (0:ℝ) R := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith
    refine hasDerivAt_tsum_of_isPreconnected (g := fun n x => a n * x^n)
      (g' := fun n x => b n * x^(n-1)) bsum Metric.isOpen_ball
      (convex_ball (0:ℝ) R).isPreconnected (fun n y _ => ?_) (fun n y hy => ?_) mem
      (summ ha x) mem
    · refine ((hasDerivAt_pow n y).const_mul (a n)).congr_deriv ?_
      simp only [hb]; ring
    · rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy.le _) (abs_nonneg _)
  refine key.congr_deriv ?_
  have s : Summable (fun n => b n * x^(n-1)) := by
    rw [← summable_nat_add_iff 1]
    refine (summ (a := fun n : ℕ => ((n:ℝ)+1) * a (n+1)) (M := M) (shift_bound ha) x).congr
      (fun n => ?_)
    simp only [hb, Nat.add_sub_cancel]; push_cast; rfl
  rw [s.tsum_eq_zero_add]
  simp only [hb, CharP.cast_eq_zero, zero_mul, zero_add, Nat.add_sub_cancel]
  push_cast; rfl

/-- `x.ana.ends.harmonic-numbers.solution` -/
theorem harmonic_numbers :
    ∀ (d : ℕ → ℝ), (∀ n, d n = -2 * (∑ k ∈ Finset.range n, 1/((k:ℝ)+1)) *
        ((-1)^n / (n.factorial:ℝ)^2)) →
    ∀ B : ℝ → ℝ, (∀ x, B x = ∑' n : ℕ, (-x)^n / (n.factorial:ℝ)^2) →
    ∀ u : ℝ → ℝ, (∀ x, u x = B x * Real.log x + ∑' n, d n * x^n) →
    d 0 = 0 ∧ d 1 = 2 ∧ d 2 = -(3/4) ∧
    (∀ n : ℕ, 1 ≤ n → (n:ℝ)^2 * d n + d (n-1) = -2 * n * ((-1)^n / (n.factorial:ℝ)^2)) ∧
    (∀ e : ℕ → ℝ, e 0 = 0 → (∀ n : ℕ, 1 ≤ n → (n:ℝ)^2 * e n + e (n-1) =
      -2 * n * ((-1)^n / (n.factorial:ℝ)^2)) → e = d) ∧
    (∀ x, Summable (fun n => d n * x^n) ∧ Summable (fun n : ℕ => (-x)^n / (n.factorial:ℝ)^2)) ∧
    ∃ B' u' : ℝ → ℝ, ∀ x, 0 < x →
      HasDerivAt B (B' x) x ∧ HasDerivAt (fun t => t * B' t) (-(B x)) x ∧
      HasDerivAt u (u' x) x ∧ HasDerivAt (fun t => t * u' t) (-(u x)) x := by
  intro d hd B hB u hu
  set b : ℕ → ℝ := fun n => (-1)^n / (n.factorial:ℝ)^2 with hb
  have brec : ∀ m : ℕ, ((m:ℝ)+1)^2 * b (m+1) = -(b m) := by
    intro m
    have : (m.factorial:ℝ) ≠ 0 := by positivity
    have : (m:ℝ)+1 ≠ 0 := by positivity
    simp only [hb, Nat.factorial_succ, pow_succ (-1:ℝ) m]
    push_cast
    field_simp
  have recd : ∀ m : ℕ, ((m:ℝ)+1)^2 * d (m+1) + d m = -2 * ((m:ℝ)+1) * b (m+1) := by
    intro m
    have h := brec m
    have e1 : d (m+1) = -2 * (∑ k ∈ Finset.range m, 1/((k:ℝ)+1) + 1/((m:ℝ)+1)) * b (m+1) := by
      rw [hd, Finset.sum_range_succ]
    have e0 : d m = -2 * (∑ k ∈ Finset.range m, 1/((k:ℝ)+1)) * b m := hd m
    have hm : (m:ℝ)+1 ≠ 0 := by positivity
    have c : ((m:ℝ)+1)^2 * (1/((m:ℝ)+1)) = (m:ℝ)+1 := by field_simp
    rw [e1, e0]
    linear_combination (-2 * (∑ k ∈ Finset.range m, 1/((k:ℝ)+1))) * h - 2 * b (m+1) * c
  have d0 : d 0 = 0 := by simp [hd]
  have bb : ∀ n, |b n| ≤ 2 / n.factorial := by
    intro n
    have h1 : (1:ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
    simp only [hb, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have db : ∀ n, |d n| ≤ 2 / n.factorial := by
    intro n
    have h1 : (1:ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
    have hH : ∑ k ∈ Finset.range n, 1/((k:ℝ)+1) ≤ n := by
      refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) (fun k _ => ?_)).trans (by simp)
      rw [div_le_one (by positivity)]
      have : (0:ℝ) ≤ k := by positivity
      linarith
    have hH0 : 0 ≤ ∑ k ∈ Finset.range n, 1/((k:ℝ)+1) :=
      Finset.sum_nonneg (fun k _ => by positivity)
    have hn : (n:ℝ) ≤ n.factorial := by exact_mod_cast n.self_le_factorial
    rw [hd]
    simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast, abs_two,
      abs_of_nonneg hH0, mul_one_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ∑ k ∈ Finset.range n, 1/((k:ℝ)+1) ≤ n.factorial := hH.trans hn
    have := mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ n.factorial)
    nlinarith
  have Bs : ∀ x, B x = ∑' n, b n * x^n := by
    intro x
    rw [hB]
    exact tsum_congr (fun n => by simp only [hb]; rw [neg_pow]; ring)
  refine ⟨d0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd]; norm_num
  · rw [hd]; norm_num [Finset.sum_range_succ, Nat.factorial]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel]
    push_cast
    exact recd m
  · intro e e0 h
    funext n
    induction n with
    | zero => rw [e0, d0]
    | succ m ih =>
      have h1 := h (m+1) (by omega)
      rw [Nat.add_sub_cancel] at h1
      push_cast at h1
      have h2 := recd m
      simp only [hb] at h2
      have hm : ((m:ℝ)+1)^2 ≠ 0 := by positivity
      apply mul_left_cancel₀ hm
      linear_combination h1 - h2 - ih
  · intro x
    refine ⟨summ db x, (summ bb x).congr (fun n => ?_)⟩
    simp only [hb]; rw [neg_pow x]; ring
  set b1 := fun n : ℕ => ((n:ℝ)+1) * b (n+1) with hb1
  set d1 := fun n : ℕ => ((n:ℝ)+1) * d (n+1) with hd1
  have b1b := shift_bound bb
  have d1b := shift_bound db
  set B1 := fun x => ∑' n, b1 n * x^n with hB1
  set D0 := fun x => ∑' n, d n * x^n with hD0
  set D1 := fun x => ∑' n, d1 n * x^n with hD1
  set B2 := fun x => ∑' n : ℕ, ((n:ℝ)+1) * b1 (n+1) * x^n with hB2
  set D2 := fun x => ∑' n : ℕ, ((n:ℝ)+1) * d1 (n+1) * x^n with hD2
  have dB : ∀ x, HasDerivAt B (B1 x) x := fun x =>
    (deriv_series bb x).congr_of_eventuallyEq (Filter.Eventually.of_forall Bs)
  have dB1 : ∀ x, HasDerivAt B1 (B2 x) x := fun x => deriv_series b1b x
  have dD0 : ∀ x, HasDerivAt D0 (D1 x) x := fun x => deriv_series db x
  have dD1 : ∀ x, HasDerivAt D1 (D2 x) x := fun x => deriv_series d1b x
  have s1 : ∀ x, Summable (fun n => b1 n * x^n) := summ b1b
  have s2 : ∀ x, Summable (fun n : ℕ => ((n:ℝ)+1) * b1 (n+1) * x^n) := summ (shift_bound b1b)
  have t2 : ∀ x, Summable (fun n : ℕ => ((n:ℝ)+1) * d1 (n+1) * x^n) := summ (shift_bound d1b)
  have euler : ∀ (c1 : ℕ → ℝ) (x : ℝ), Summable (fun n => c1 n * x^n) →
      Summable (fun n : ℕ => ((n:ℝ)+1) * c1 (n+1) * x^n) →
      (∑' n, c1 n * x^n) + x * ∑' n : ℕ, ((n:ℝ)+1) * c1 (n+1) * x^n
        = ∑' n : ℕ, ((n:ℝ)+1) * c1 n * x^n := by
    intro c1 x h1 h2
    have h3 : Summable (fun n : ℕ => (n:ℝ) * c1 n * x^n) := by
      rw [← summable_nat_add_iff 1]
      refine (h2.mul_left x).congr (fun n => ?_)
      push_cast; rw [pow_succ]; ring
    have e : x * ∑' n : ℕ, ((n:ℝ)+1) * c1 (n+1) * x^n = ∑' n : ℕ, (n:ℝ) * c1 n * x^n := by
      rw [h3.tsum_eq_zero_add, ← tsum_mul_left]
      simp only [CharP.cast_eq_zero, zero_mul, zero_add]
      exact tsum_congr (fun n => by push_cast; rw [pow_succ]; ring)
    rw [e, ← h1.tsum_add h3]
    exact tsum_congr (fun n => by ring)
  have Bode : ∀ x, B1 x + x * B2 x = -(B x) := by
    intro x
    rw [hB1, hB2]
    simp only
    rw [euler b1 x (s1 x) (s2 x), Bs, ← tsum_neg]
    refine tsum_congr (fun n => ?_)
    have h := brec n
    simp only [hb1]
    linear_combination (x^n) * h
  have Dode : ∀ x, D1 x + x * D2 x + D0 x = -2 * B1 x := by
    intro x
    rw [hD1, hD2, hD0, hB1]
    simp only
    rw [euler d1 x (summ d1b x) (t2 x)]
    have s3 : Summable (fun n : ℕ => ((n:ℝ)+1) * d1 n * x^n) := by
      refine (((s1 x).mul_left (-2)).sub (summ db x)).congr (fun n => ?_)
      have h := recd n
      simp only [hd1, hb1]
      linear_combination (-(x^n)) * h
    rw [← s3.tsum_add (summ db x), ← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    have h := recd n
    simp only [hd1, hb1]
    linear_combination (x^n) * h
  refine ⟨B1, fun x => B1 x * Real.log x + B x * x⁻¹ + D1 x, fun x hx => ?_⟩
  have ux : ∀ y, u y = B y * Real.log y + D0 y := hu
  have du : ∀ y, 0 < y → HasDerivAt u (B1 y * Real.log y + B y * y⁻¹ + D1 y) y := by
    intro y hy
    exact (((dB y).mul (Real.hasDerivAt_log hy.ne')).add (dD0 y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall ux)
  have tB : HasDerivAt (fun t => t * B1 t) (-(B x)) x := by
    refine ((hasDerivAt_id x).mul (dB1 x)).congr_deriv ?_
    simp only [id_eq, one_mul]; exact Bode x
  refine ⟨dB x, tB, du x hx, ?_⟩
  have eq : (fun t => t * (B1 t * Real.log t + B t * t⁻¹ + D1 t)) =ᶠ[nhds x]
      (fun t => (t * B1 t) * Real.log t + B t + t * D1 t) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    have : t ≠ 0 := ht.ne'
    field_simp
  refine HasDerivAt.congr_of_eventuallyEq ?_ eq
  refine (((tB.mul (Real.hasDerivAt_log hx.ne')).add (dB x)).add
    ((hasDerivAt_id x).mul (dD1 x))).congr_deriv ?_
  have h := Dode x
  have c : x * B1 x * x⁻¹ = B1 x := by field_simp
  rw [ux]
  simp only [id_eq, one_mul]
  linear_combination h + c

/-! ### The walk -/

/-- One step of the walker: stopped at `0` and `N`, otherwise one place right or left. -/
def step (N y : ℕ) (b : Bool) : ℕ := if y = 0 ∨ y = N then y else if b then y+1 else y-1

/-- The chance that the walker who starts at `x` is at `s` after `t` steps. -/
noncomputable def chance (N s t x : ℕ) : ℝ :=
  ((Finset.univ.filter (fun w : Fin t → Bool => (List.ofFn w).foldl (step N) x = s)).card : ℝ) / 2^t

private lemma chance_zero (N s x : ℕ) : chance N s 0 x = if x = s then 1 else 0 := by
  simp [chance, Finset.filter_const]
  split <;> simp

private lemma chance_succ (N s t x : ℕ) :
    chance N s (t+1) x = (chance N s t (step N x true) + chance N s t (step N x false)) / 2 := by
  unfold chance
  have : (Finset.univ.filter (fun w : Fin (t+1) → Bool => (List.ofFn w).foldl (step N) x = s)).card
      = (Finset.univ.filter (fun w : Fin t → Bool =>
          (List.ofFn w).foldl (step N) (step N x true) = s)).card +
        (Finset.univ.filter (fun w : Fin t → Bool =>
          (List.ofFn w).foldl (step N) (step N x false) = s)).card := by
    have key : ∀ (p : (Fin (t+1) → Bool) → Prop) [DecidablePred p],
        (Finset.univ.filter p).card =
          (Finset.univ.filter (fun w => p (Fin.cons true w))).card +
          (Finset.univ.filter (fun w => p (Fin.cons false w))).card := by
      intro p _
      simp only [Finset.card_filter]
      rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
      rfl
    rw [key]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.foldl_cons]
  rw [this]
  push_cast
  rw [pow_succ]
  field_simp

/-- `x.ana.ends.walk.solution` -/
theorem walk (N : ℕ) (hN : 2 ≤ N)
    (fin : ∀ x s, 0 < x → x < N → 0 < s → s < N → Summable (fun t => chance N s t x))
    (g : ℕ → ℕ → ℝ) (hg : ∀ x s, g x s = ∑' t, chance N s t x) :
    (∀ s, 0 < s → s < N → ∀ h : ℕ → ℝ, h 0 = 0 → h N = 0 → (∀ x, 0 < x → x < N → h x = g x s) →
      (∀ x, 0 < x → x < N → h x = (h (x-1) + h (x+1)) / 2 + if x = s then 1 else 0) ∧
      (∀ k : ℕ → ℝ, k 0 = 0 → k N = 0 →
        (∀ x, 0 < x → x < N → k x = (k (x-1) + k (x+1)) / 2 + if x = s then 1 else 0) →
        ∀ x, x ≤ N → k x = h x)) ∧
    (∀ x s, 0 < x → x < N → 0 < s → s < N →
      (x ≤ s → g x s = 2 * x * ((N:ℝ) - s) / N) ∧
      (s ≤ x → g x s = 2 * s * ((N:ℝ) - x) / N) ∧
      g x s = g s x ∧
      g x s = 2 * N * (if (x:ℝ)/N ≤ (s:ℝ)/N then (x:ℝ)/N * (1 - (s:ℝ)/N)
        else (s:ℝ)/N * (1 - (x:ℝ)/N))) := by
  have Nr : (0:ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have stuck : ∀ s, 0 < s → s < N → ∀ x, x = 0 ∨ x = N → ∀ t, chance N s t x = 0 := by
    intro s s0 sN x hx t
    have : ∀ l : List Bool, l.foldl (step N) x = x := by
      intro l
      induction l with
      | nil => rfl
      | cons b l ih => rw [List.foldl_cons, show step N x b = x by simp [step, hx]]; exact ih
    unfold chance
    rw [Finset.filter_false_of_mem, Finset.card_empty]
    · simp
    · intro w _
      rw [this]; omega
  have part : ∀ s, 0 < s → s < N → ∀ h : ℕ → ℝ, h 0 = 0 → h N = 0 →
      (∀ x, 0 < x → x < N → h x = g x s) →
      (∀ x, 0 < x → x < N → h x = (h (x-1) + h (x+1)) / 2 + if x = s then 1 else 0) := by
    intro s s0 sN h h0 hNN hh x x0 xN
    have sm : ∀ y, y ≤ N → Summable (fun t => chance N s t y) ∧ h y = ∑' t, chance N s t y := by
      intro y hy
      rcases Nat.eq_zero_or_pos y with rfl | yp
      · have z := stuck s s0 sN 0 (Or.inl rfl)
        exact ⟨summable_zero.congr (fun t => (z t).symm), by rw [h0, tsum_congr z, tsum_zero]⟩
      rcases eq_or_lt_of_le hy with rfl | yN
      · have z := stuck s s0 sN y (Or.inr rfl)
        exact ⟨summable_zero.congr (fun t => (z t).symm), by rw [hNN, tsum_congr z, tsum_zero]⟩
      exact ⟨fin y s yp yN s0 sN, (hh y yp yN).trans (hg y s)⟩
    have a := sm (x+1) (by omega)
    have b := sm (x-1) (by omega)
    have c := sm x xN.le
    have e : ∀ t, chance N s (t+1) x = (chance N s t (x+1) + chance N s t (x-1)) / 2 := by
      intro t
      rw [chance_succ]
      have n : ¬ (x = 0 ∨ x = N) := by omega
      simp [step, n]
    rw [c.2, c.1.tsum_eq_zero_add, tsum_congr e, tsum_div_const, a.1.tsum_add b.1, ← a.2, ← b.2,
      chance_zero]
    ring
  have uniq : ∀ s, ∀ h k : ℕ → ℝ, h 0 = 0 → h N = 0 → k 0 = 0 → k N = 0 →
      (∀ x, 0 < x → x < N → h x = (h (x-1) + h (x+1)) / 2 + if x = s then (1:ℝ) else 0) →
      (∀ x, 0 < x → x < N → k x = (k (x-1) + k (x+1)) / 2 + if x = s then 1 else 0) →
      ∀ x, x ≤ N → k x = h x := by
    intro s h k h0 hNN k0 kN eh ek
    set e := fun x => k x - h x with he
    have lin : ∀ x, x ≤ N → e x = x * e 1 := by
      intro x
      induction x using Nat.strong_induction_on with
      | _ x ih =>
        intro hx
        match x with
        | 0 => simp [he, h0, k0]
        | 1 => simp
        | m+2 =>
          have a := ih m (by omega) (by omega)
          have b := ih (m+1) (by omega) (by omega)
          have c := eh (m+1) (by omega) (by omega)
          have d := ek (m+1) (by omega) (by omega)
          rw [Nat.add_sub_cancel] at c d
          have r : e (m+2) = 2 * e (m+1) - e m := by
            simp only [he]; linear_combination 2 * c - 2 * d
          rw [r, a, b]; push_cast; ring
    have z : e 1 = 0 := by
      have := lin N le_rfl
      rw [show e N = 0 by simp [he, hNN, kN]] at this
      exact (mul_eq_zero.mp this.symm).resolve_left Nr.ne'
    intro x hx
    have := lin x hx
    rw [z, mul_zero] at this
    exact sub_eq_zero.mp this
  have val : ∀ x s, 0 < x → x < N → 0 < s → s < N →
      g x s = if x ≤ s then 2 * x * ((N:ℝ) - s) / N else 2 * s * ((N:ℝ) - x) / N := by
    intro x s x0 xN s0 sN
    set h := fun y => if y = 0 ∨ N ≤ y then (0:ℝ) else g y s with hh
    have h0 : h 0 = 0 := by simp [hh]
    have hNN : h N = 0 := by simp [hh]
    have hin : ∀ y, 0 < y → y < N → h y = g y s := fun y y0 yN => by
      simp only [hh, if_neg (show ¬ (y = 0 ∨ N ≤ y) by omega)]
    set k := fun y : ℕ => if y ≤ s then 2 * y * ((N:ℝ) - s) / N else 2 * s * ((N:ℝ) - y) / N with hk
    have k0 : k 0 = 0 := by simp [hk]
    have kN : k N = 0 := by simp [hk, not_le.mpr sN]
    have ek : ∀ y, 0 < y → y < N → k y = (k (y-1) + k (y+1)) / 2 + if y = s then 1 else 0 := by
      intro y y0 yN
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' y0
      simp only [hk, Nat.add_sub_cancel]
      rcases lt_trichotomy (m+1) s with c | c | c
      · rw [if_pos c.le, if_pos (by omega : m ≤ s), if_pos (by omega : m+1+1 ≤ s), if_neg c.ne]
        push_cast; ring
      · rw [if_pos c.le, if_pos (by omega : m ≤ s), if_neg (by omega : ¬ m+1+1 ≤ s), if_pos c]
        subst c
        push_cast; field_simp; ring
      · rw [if_neg (by omega : ¬ m+1 ≤ s), if_neg (by omega : ¬ m+1+1 ≤ s), if_neg (by omega : m+1 ≠ s)]
        by_cases cm : m ≤ s
        · have : m = s := by omega
          subst this
          rw [if_pos le_rfl]; push_cast; ring
        · rw [if_neg cm]; push_cast; ring
    have := uniq s h k h0 hNN k0 kN (part s s0 sN h h0 hNN hin) ek x xN.le
    rw [← hin x x0 xN, ← this]
  refine ⟨fun s s0 sN h h0 hNN hh => ⟨part s s0 sN h h0 hNN hh, fun k k0 kN ek =>
    uniq s h k h0 hNN k0 kN (part s s0 sN h h0 hNN hh) ek⟩, fun x s x0 xN s0 sN => ?_⟩
  have le : x ≤ s → g x s = 2 * x * ((N:ℝ) - s) / N := fun c => by
    rw [val x s x0 xN s0 sN, if_pos c]
  have ge : s ≤ x → g x s = 2 * s * ((N:ℝ) - x) / N := fun c => by
    rw [val x s x0 xN s0 sN]
    split
    · have : x = s := by omega
      subst this; rfl
    · rfl
  refine ⟨le, ge, ?_, ?_⟩
  · rcases le_total x s with c | c
    · rw [le c, val s x s0 sN x0 xN]
      split
      · have : s = x := by omega
        subst this; rfl
      · rfl
    · rw [ge c, val s x s0 sN x0 xN, if_pos c]
  · have iff : (x:ℝ)/N ≤ (s:ℝ)/N ↔ x ≤ s := by
      rw [div_le_div_iff_of_pos_right Nr, Nat.cast_le]
    rw [val x s x0 xN s0 sN]
    simp only [iff]
    split <;> field_simp

/-! ### The octahedron -/

section Octahedron
open Arche.Lessons.GeoCauchy.Shared Arche.Lessons.Polytopes.Shared Arche.Lessons.Polytopes.Faces
open Arche.Lessons.Polytopes.TwoDescriptions Arche.Lessons.Polytopes.Shared2
open Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Opening
open Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Complete
open Arche.Lessons.Astra.GeoCauchyNMissingGeometry1
open Set

variable {P : Set E}

/-- Every facet is the triangle spanned by three points. -/
def Triangles (P : Set E) : Prop := ∀ K, Facet P K → ∃ x y z : E, K = convexHull ℝ {x, y, z}

private lemma face_hull (h : IsPolytope P) {K : Set E} (hK : IsFace P K) :
    K = convexHull ℝ (P.extremePoints ℝ ∩ K) := by
  rw [← face_vertices hK]
  exact ((twoDescriptions K).2 (face_polytope h hK)).2

private lemma nbrs (h : IsPolytope P) (d : dim P = 3) (tri : Triangles P) (x : Vert P) :
    {K | Facet P K ∧ x.val ∈ K}.ncard = {y : Vert P | (edgeGraph P).Adj x y}.ncard ∧
    ∀ K, Facet P K → x.val ∈ K → {w : Vert P | w.val ∈ K}.ncard = 3 ∧
      ∀ y : Vert P, y.val ∈ K → y ≠ x → (edgeGraph P).Adj x y := by
  obtain ⟨D⟩ := fan h d x
  have ne1 : ∀ i < D.n, D.e i ≠ x := fun i hi => (D.adj i hi).ne.symm
  have three := D.three
  have nn : ∀ i < D.n, nxt D.n i < D.n ∧ nxt D.n i ≠ i ∧ nxt D.n (nxt D.n i) ≠ i := by
    intro i hi
    unfold nxt
    split_ifs <;> omega
  have einj : ∀ i < D.n, ∀ j < D.n, D.e i = D.e j → i = j := by
    intro i hi j hj e
    by_contra ne
    have a := D.only i hi j hj (e ▸ (D.facets i hi).2.2.1)
    have b := D.only j hj i hi (e ▸ (D.facets j hj).2.2.1)
    rcases a with a | a
    · exact ne a.symm
    rcases b with b | b
    · exact ne b
    exact (nn i hi).2.2 (by rw [← a, ← b])
  have Hinj : ∀ i < D.n, ∀ j < D.n, D.H i = D.H j → i = j := by
    intro i hi j hj e
    by_contra ne
    have a := D.only j hj i hi (e ▸ (D.facets i hi).2.2.1)
    have b := D.only j hj (nxt D.n i) (nn i hi).1 (e ▸ (D.facets i hi).2.2.2)
    rcases a with a | a
    · exact ne a
    rcases b with b | b
    · exact (nn j hj).2.2 (by rw [← a, b])
    · rw [a] at b
      exact (nn _ (nn j hj).1).2.1 (by
        have := (nn j hj).1
        unfold nxt at b this ⊢; split_ifs at b this ⊢ <;> omega)
  constructor
  · have a : {K | Facet P K ∧ x.val ∈ K} = D.H '' Iio D.n := by
      ext K
      constructor
      · rintro ⟨hk, hx⟩
        obtain ⟨i, hi, e⟩ := D.allFaces K hk hx
        exact ⟨i, hi, e⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(D.facets i hi).1, (D.facets i hi).2.1⟩
    have b : {y : Vert P | (edgeGraph P).Adj x y} = D.e '' Iio D.n := by
      ext y
      constructor
      · intro hy
        obtain ⟨i, hi, e⟩ := D.covers y hy
        exact ⟨i, hi, e⟩
      · rintro ⟨i, hi, rfl⟩
        exact D.adj i hi
    rw [a, b, InjOn.ncard_image (fun i hi j hj e => Hinj i hi j hj e),
      InjOn.ncard_image (fun i hi j hj e => einj i hi j hj e)]
  · intro K hk hx
    obtain ⟨i, hi, rfl⟩ := D.allFaces K hk hx
    obtain ⟨a, b, c, eq⟩ := tri _ hk
    set S := {w : Vert P | w.val ∈ D.H i} with hS
    have sub : Subtype.val '' S ⊆ {a, b, c} := by
      rintro _ ⟨w, hw, rfl⟩
      have : w.val ∈ (D.H i).extremePoints ℝ := by
        rw [face_vertices hk.1]; exact ⟨w.property, hw⟩
      rw [eq] at this
      exact extremePoints_convexHull_subset this
    have fin : ({a, b, c} : Set E).Finite := by simp
    have finS : S.Finite := Finite.of_finite_image (fin.subset sub) Subtype.val_injective.injOn
    have le3 : S.ncard ≤ 3 := by
      rw [← ncard_image_of_injective S Subtype.val_injective]
      refine (ncard_le_ncard sub fin).trans ?_
      refine (ncard_insert_le _ _).trans (Nat.succ_le_succ ((ncard_insert_le _ _).trans ?_))
      rw [ncard_singleton]
    have ni := nn i hi
    have tsub : ({x, D.e i, D.e (nxt D.n i)} : Set (Vert P)) ⊆ S := by
      rintro w (rfl | rfl | rfl)
      · exact hx
      · exact (D.facets i hi).2.2.1
      · exact (D.facets i hi).2.2.2
    have t3 : ({x, D.e i, D.e (nxt D.n i)} : Set (Vert P)).ncard = 3 := by
      rw [ncard_insert_of_notMem, ncard_pair]
      · exact fun e => ni.2.1 (einj _ ni.1 i hi e.symm)
      · rintro (e | e)
        · exact ne1 i hi e.symm
        · exact ne1 _ ni.1 e.symm
    have eqS := eq_of_subset_of_ncard_le tsub (t3 ▸ le3) finS
    refine ⟨by rw [← eqS, t3], fun y hy ne => ?_⟩
    have : y ∈ S := hy
    rw [← eqS] at this
    rcases this with rfl | rfl | rfl
    · exact (ne rfl).elim
    · exact D.adj i hi
    · exact D.adj _ ni.1

private lemma pattern (h : IsPolytope P) (d : dim P = 3) (tri : Triangles P)
    (four : ∀ v ∈ P.extremePoints ℝ, {K | Facet P K ∧ v ∈ K}.ncard = 4) :
    (P.extremePoints ℝ).ncard = 6 ∧ faceNumber P 1 = 12 ∧ faceNumber P 2 = 8 ∧
    ∃ e : Fin 3 × Bool ≃ Vert P, (∀ a b, (edgeGraph P).Adj (e a) (e b) ↔ a.1 ≠ b.1) ∧
      ∀ K, Facet P K ↔ ∃ σ : Fin 3 → Bool,
        K = convexHull ℝ (range fun i => (e (i, σ i)).val) := by
  classical
  have fv : (P.extremePoints ℝ).Finite := ((twoDescriptions P).2 h).1
  let : Fintype (Vert P) := fv.fintype
  have ffin : {F : Set E | IsFace P F ∧ dim F = 2}.Finite := by
    have : {F : Set E | IsFace P F}.Finite := by
      refine Finite.of_finite_image (f := fun F => P.extremePoints ℝ ∩ F)
        (fv.finite_subsets.subset ?_) (fun F hF G hG e => ?_)
      · rintro _ ⟨F, -, rfl⟩; exact inter_subset_left
      · have e : P.extremePoints ℝ ∩ F = P.extremePoints ℝ ∩ G := e
        rw [face_hull h hF, face_hull h hG, e]
    exact this.subset fun F hF => hF.1
  set Fs := ffin.toFinset with hFs
  have memF : ∀ K, K ∈ Fs ↔ Facet P K := fun K => ffin.mem_toFinset
  have deg : ∀ x : Vert P, (edgeGraph P).degree x = 4 := by
    intro x
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
    change {y : Vert P | (edgeGraph P).Adj x y}.ncard = 4
    rw [← (nbrs h d tri x).1]
    exact four _ x.property
  have verts3 : ∀ K, Facet P K → {w : Vert P | w.val ∈ K}.ncard = 3 := by
    intro K hk
    obtain ⟨v, hv, -⟩ := Arche.Lessons.Polytopes.Sections.highest (face_polytope h hk.1) hk.1.1 0
    rw [face_vertices hk.1] at hv
    exact ((nbrs h d tri ⟨v, hv.1⟩).2 K hk hv.2).1
  have inc : Fintype.card (Vert P) * 4 = Fs.card * 3 := by
    rw [← Finset.card_univ]
    refine Finset.card_mul_eq_card_mul (fun (v : Vert P) (K : Set E) => v.val ∈ K) ?_ ?_
    · intro v _
      rw [← four _ v.property, ← ncard_coe_finset]
      congr 1
      ext K
      simp [Finset.bipartiteAbove, memF]
    · intro K hK
      refine Eq.trans ?_ (verts3 K ((memF K).mp hK))
      rw [← ncard_coe_finset]
      congr 1
      ext v
      simp [Finset.bipartiteBelow]
  have hand : (edgeGraph P).edgeFinset.card * 2 = Fintype.card (Vert P) * 4 := by
    have := (edgeGraph P).sum_degrees_eq_twice_card_edges
    rw [Finset.sum_congr rfl (fun x _ => deg x), Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at this
    omega
  have f2 : faceNumber P 2 = Fs.card := ncard_eq_toFinset_card _ ffin
  have f0 : faceNumber P 0 = Fintype.card (Vert P) := by
    have : {F | IsFace P F ∧ dim F = 0} = (fun v => ({v} : Set E)) '' P.extremePoints ℝ := by
      ext F
      rw [mem_ofPred_eq, face_dim_zero h]
      simp only [mem_image, eq_comm]
    rw [faceNumber, this, ncard_image_of_injective _ singleton_injective,
      ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have f1 : faceNumber P 1 = (edgeGraph P).edgeFinset.card := by
    let seg : Sym2 (Vert P) → Set E :=
      Sym2.lift ⟨fun a b => segment ℝ a.val b.val, fun a b => segment_symm _ _ _⟩
    have : {F | IsFace P F ∧ dim F = 1} = seg '' (edgeGraph P).edgeSet := by
      ext F
      constructor
      · rintro ⟨hk, e1⟩
        obtain ⟨a, rfl⟩ := Darts.exists_edge h F hk e1
        exact ⟨s(a.fst, a.snd), a.adj, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        induction s using Sym2.ind with
        | _ a b => exact ⟨(show Adj P a.val b.val from hs).2,
            dim_segment (show Adj P a.val b.val from hs).1⟩
    rw [faceNumber, this, InjOn.ncard_image, ← SimpleGraph.coe_edgeFinset, ncard_coe_finset]
    intro s hs t ht e
    induction s using Sym2.ind with
    | _ a b =>
      induction t using Sym2.ind with
      | _ c d' =>
        rcases Darts.ends (P := P) ⟨(a, b), hs⟩ ⟨(c, d'), ht⟩ e with k | k
        · have k := congrArg (fun z : (edgeGraph P).Dart => z.toProd) k
          simp only [Prod.mk.injEq] at k
          rw [k.1, k.2]
        · have k := congrArg (fun z : (edgeGraph P).Dart => z.toProd) k
          change (a, b) = (d', c) at k
          simp only [Prod.mk.injEq] at k
          rw [k.1, k.2, Sym2.eq_swap]
  have ne : P.Nonempty := by
    rcases P.eq_empty_or_nonempty with e | ne
    · rw [e, dim, vectorSpan_empty, finrank_bot] at d; omega
    · exact ne
  have eu := (Arche.Lessons.Polytopes.EulerSweep.euler h ne).2.2 d
  rw [f0, f1, f2] at eu
  have V6 : Fintype.card (Vert P) = 6 := by omega
  have E12 : (edgeGraph P).edgeFinset.card = 12 := by omega
  have F8 : Fs.card = 8 := by omega
  refine ⟨?_, f1.trans E12, f2.trans F8, ?_⟩
  · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, V6]
  have opp : ∀ x : Vert P, ∃ y, y ≠ x ∧ ¬ (edgeGraph P).Adj x y ∧
      ∀ z, z ≠ x → ¬ (edgeGraph P).Adj x z → z = y := by
    intro x
    have card : (Finset.univ \ insert x ((edgeGraph P).neighborFinset x)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_insert_of_notMem
        (by simp), SimpleGraph.card_neighborFinset_eq_degree, deg, Finset.card_univ, V6]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp card
    have m : ∀ z, (z ≠ x ∧ ¬ (edgeGraph P).Adj x z) ↔ z = y := by
      intro z
      have := Finset.ext_iff.mp hy z
      simpa [not_or] using this
    exact ⟨y, ((m y).mpr rfl).1, ((m y).mpr rfl).2, fun z a b => (m z).mp ⟨a, b⟩⟩
  choose op opne opadj opu using opp
  have opop : ∀ x, op (op x) = x := fun x =>
    (opu (op x) x (opne x).symm (fun k => opadj x k.symm)).symm
  have opinj : ∀ x y, op x = op y → x = y := fun x y e => by rw [← opop x, e, opop]
  have fresh : ∀ s : Finset (Vert P), s.card < 6 → ∃ z, z ∉ s := by
    intro s hs
    by_contra! all
    have : s = Finset.univ := Finset.eq_univ_iff_forall.mpr all
    rw [this, Finset.card_univ, V6] at hs
    omega
  obtain ⟨a, -⟩ := fresh ∅ (by simp)
  obtain ⟨b, hb⟩ := fresh {a, op a} (lt_of_le_of_lt Finset.card_le_two (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  obtain ⟨c, hc⟩ := fresh {a, op a, b, op b}
    (lt_of_le_of_lt Finset.card_le_four (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  let rep : Fin 3 → Vert P := ![a, b, c]
  let f : Fin 3 × Bool → Vert P := fun u => if u.2 then rep u.1 else op (rep u.1)
  have sep : ∀ i j : Fin 3, i ≠ j → rep i ≠ rep j ∧ rep i ≠ op (rep j) := by
    have s1 : ∀ x y : Vert P, y ≠ x → y ≠ op x → x ≠ y ∧ x ≠ op y := fun x y p q =>
      ⟨p.symm, fun k => q (by rw [k, opop])⟩
    have ab := s1 a b hb.1 hb.2
    have ac := s1 a c hc.1 hc.2.1
    have bc := s1 b c hc.2.2.1 hc.2.2.2
    intro i j ij
    fin_cases i <;> fin_cases j <;> simp [rep] at ij ⊢
    · exact ab
    · exact ac
    · exact ⟨hb.1, hb.2⟩
    · exact bc
    · exact ⟨hc.1, hc.2.1⟩
    · exact ⟨hc.2.2.1, hc.2.2.2⟩
  have finj : Function.Injective f := by
    rintro ⟨i, s⟩ ⟨j, t⟩ e
    by_cases ij : i = j
    · subst ij
      cases s <;> cases t <;> simp [f] at e ⊢
      · exact opne _ e
      · exact opne _ e.symm
    · exfalso
      cases s <;> cases t <;> simp only [f, Bool.false_eq_true, ite_true, ite_false] at e
      · exact (sep i j ij).1 (opinj _ _ e)
      · exact (sep j i (Ne.symm ij)).2 e.symm
      · exact (sep i j ij).2 e
      · exact (sep i j ij).1 e
  have fbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨finj, by rw [V6]; rfl⟩
  let e := Equiv.ofBijective f fbij
  have partner : ∀ u : Fin 3 × Bool, op (f u) = f (u.1, !u.2) := by
    rintro ⟨i, s⟩
    cases s <;> simp [f, opop]
  have adj : ∀ u w, (edgeGraph P).Adj (e u) (e w) ↔ u.1 ≠ w.1 := by
    intro u w
    change (edgeGraph P).Adj (f u) (f w) ↔ _
    constructor
    · intro k same
      have : w = u ∨ w = (u.1, !u.2) := by
        obtain ⟨i, s⟩ := u
        obtain ⟨j, t⟩ := w
        simp only at same
        subst same
        cases s <;> cases t <;> simp
      rcases this with rfl | rfl
      · exact k.ne rfl
      · rw [← partner] at k
        exact opadj _ k
    · intro ne
      by_contra k
      have wu : f w ≠ f u := fun q => ne (congrArg Prod.fst (finj q)).symm
      have := opu (f u) (f w) wu k
      rw [partner] at this
      exact ne (congrArg Prod.fst (finj this)).symm
  refine ⟨e, adj, ?_⟩
  let T : (Fin 3 → Bool) → Set E := fun σ => convexHull ℝ (range fun i => (e (i, σ i)).val)
  have into : ∀ K ∈ Fs, K ∈ Finset.univ.image T := by
    intro K hK
    have hk := (memF K).mp hK
    have h3 := verts3 K hk
    set S := {w : Vert P | w.val ∈ K} with hS
    let g : Vert P → Fin 3 := fun w => (e.symm w).1
    have ginj : InjOn g S := by
      intro u hu w hw q
      by_contra ne
      have k := ((nbrs h d tri u).2 K hk hu).2 w hw (Ne.symm ne)
      have := (adj (e.symm u) (e.symm w)).mp (by rwa [e.apply_symm_apply, e.apply_symm_apply])
      exact this q
    have gim : g '' S = univ := by
      refine eq_of_subset_of_ncard_le (subset_univ _) ?_ finite_univ
      rw [ginj.ncard_image, h3, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have pick : ∀ i, ∃ w ∈ S, g w = i := fun i => by
      have : i ∈ g '' S := gim ▸ mem_univ i
      exact this
    choose w wS wg using pick
    refine Finset.mem_image.mpr ⟨fun i => (e.symm (w i)).2, Finset.mem_univ _, ?_⟩
    have we : ∀ i, e (i, (e.symm (w i)).2) = w i := by
      intro i
      have : (i, (e.symm (w i)).2) = e.symm (w i) := Prod.ext (wg i).symm rfl
      rw [this, e.apply_symm_apply]
    have : (range fun i => (e (i, (e.symm (w i)).2)).val) = P.extremePoints ℝ ∩ K := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        simp only [we]
        exact ⟨(w i).property, wS i⟩
      · rintro ⟨zp, zk⟩
        have zS : (⟨z, zp⟩ : Vert P) ∈ S := zk
        refine ⟨g ⟨z, zp⟩, ?_⟩
        simp only [we]
        exact congrArg Subtype.val (ginj (wS _) zS (wg _))
    change convexHull ℝ _ = K
    rw [this]
    exact (face_hull h hk.1).symm
  have eqF : Fs = Finset.univ.image T := by
    refine Finset.eq_of_subset_of_card_le into ?_
    refine Finset.card_image_le.trans ?_
    rw [F8]; rfl
  intro K
  rw [← memF, eqF, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, eq_comm (a := K)]
  rfl

private noncomputable def rad : ℝ := Real.sqrt 2 / 2
private noncomputable def pt (u : Fin 3 × Bool) : E :=
  EuclideanSpace.single u.1 (if u.2 then rad else -rad)

/-- The regular octahedron with side `1`, with vertices `±(√2/2) e_i`. -/
noncomputable def octahedron : Set E :=
  convexHull ℝ (range fun u : Fin 3 × Bool =>
    (EuclideanSpace.single u.1 (if u.2 then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2)) : E))

private lemma oct_eq : octahedron = convexHull ℝ (range pt) := rfl

private lemma rad_pos : 0 < rad := by unfold rad; positivity
private lemma rad_sq : rad * rad = 1/2 := by
  unfold rad
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma pt_apply (u : Fin 3 × Bool) (i : Fin 3) :
    pt u i = if i = u.1 then (if u.2 then rad else -rad) else 0 := by
  simp [pt]

private lemma pt_inj : Function.Injective pt := by
  rintro ⟨i, s⟩ ⟨j, t⟩ e
  have h := congrArg (fun v : E => v i) e
  simp only [pt_apply, if_true] at h
  have := rad_pos
  by_cases ij : i = j
  · subst ij
    cases s <;> cases t <;> simp at h ⊢ <;> linarith
  · rw [if_neg ij] at h
    cases s <;> simp at h <;> linarith

private lemma pt_dist (u w : Fin 3 × Bool) (ne : u.1 ≠ w.1) : dist (pt u) (pt w) = 1 := by
  have : dist (pt u) (pt w) ^ 2 = 1 := by
    rw [EuclideanSpace.dist_sq_eq]
    obtain ⟨i, s⟩ := u
    obtain ⟨j, t⟩ := w
    have r := rad_sq
    fin_cases i <;> fin_cases j <;> simp at ne <;> cases s <;> cases t <;>
      simp [Fin.sum_univ_three, pt_apply] <;> linear_combination 2 * r
  nlinarith [dist_nonneg (x := pt u) (y := pt w)]

private noncomputable def fn (c : Fin 3 → ℝ) : E →ₗ[ℝ] ℝ where
  toFun x := ∑ i, c i * x i
  map_add' x y := by
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' t x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm]

private lemma fn_pt (c : Fin 3 → ℝ) (u : Fin 3 × Bool) :
    fn c (pt u) = c u.1 * (if u.2 then rad else -rad) := by
  change ∑ i, c i * pt u i = _
  simp [pt_apply]

private lemma oct_poly : IsPolytope octahedron := ⟨_, finite_range pt, oct_eq⟩

private lemma face_eq (c : Fin 3 → ℝ) (M : ℝ) (top : ∀ u, fn c (pt u) ≤ M)
    (att : ∃ u, fn c (pt u) = M) :
    let F := {x | x ∈ octahedron ∧ ∀ y ∈ octahedron, fn c y ≤ fn c x}
    IsFace octahedron F ∧ F = convexHull ℝ (pt '' {u | fn c (pt u) = M}) := by
  intro F
  have le : ∀ y ∈ octahedron, fn c y ≤ M := by
    have : octahedron ⊆ {y | fn c y ≤ M} := by
      rw [oct_eq]
      refine convexHull_min ?_ (convex_halfSpace_le (fn c).isLinear M)
      rintro _ ⟨u, rfl⟩
      exact top u
    exact fun y hy => this hy
  have memo : ∀ u, pt u ∈ octahedron := fun u => subset_convexHull ℝ _ (mem_range_self u)
  have memF : ∀ u, pt u ∈ F ↔ fn c (pt u) = M := by
    intro u
    constructor
    · intro h
      obtain ⟨w, hw⟩ := att
      exact le_antisymm (top u) (hw ▸ h.2 _ (memo w))
    · intro h
      exact ⟨memo u, fun y hy => h ▸ le y hy⟩
  have face : IsFace octahedron F := by
    obtain ⟨u, hu⟩ := att
    exact ⟨⟨_, (memF u).mpr hu⟩, fn c, rfl⟩
  refine ⟨face, ?_⟩
  apply Subset.antisymm
  · conv_lhs => rw [face_hull oct_poly face]
    apply convexHull_mono
    rintro z ⟨zv, zF⟩
    have : z ∈ range pt := by
      rw [oct_eq] at zv
      exact extremePoints_convexHull_subset zv
    obtain ⟨u, rfl⟩ := this
    exact ⟨u, (memF u).mp zF, rfl⟩
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact (memF u).mpr hu
    · have : F = octahedron ∩ {x | M ≤ fn c x} := by
        ext x
        constructor
        · rintro ⟨hx, h⟩
          obtain ⟨u, hu⟩ := att
          exact ⟨hx, show M ≤ fn c x from hu ▸ h _ (memo u)⟩
        · rintro ⟨hx, h⟩
          exact ⟨hx, fun y hy => (le y hy).trans h⟩
      rw [this]
      exact (convex_convexHull ℝ _).inter (convex_halfSpace_ge (fn c).isLinear M)

private lemma oct_vert : octahedron.extremePoints ℝ = range pt := by
  apply Subset.antisymm
  · rw [oct_eq]; exact extremePoints_convexHull_subset
  rintro _ ⟨u, rfl⟩
  set c : Fin 3 → ℝ := fun i => if i = u.1 then (if u.2 then 1 else -1) else 0 with hc
  have r := rad_pos
  have val : ∀ w, fn c (pt w) ≤ rad ∧ (fn c (pt w) = rad ↔ w = u) := by
    intro w
    rw [fn_pt]
    obtain ⟨i, s⟩ := u
    obtain ⟨j, t⟩ := w
    by_cases ij : j = i
    · subst ij
      cases s <;> cases t <;> simp [hc] <;> constructor <;> linarith
    · have z : c j = 0 := by simp [hc, ij]
      rw [z, zero_mul]
      exact ⟨r.le, ⟨fun h => absurd h r.ne, fun h => absurd (congrArg Prod.fst h) ij⟩⟩
  obtain ⟨face, eq⟩ := face_eq c rad (fun w => (val w).1) ⟨u, (val u).2.mpr rfl⟩
  have : {w | fn c (pt w) = rad} = {u} := by
    ext w; exact (val w).2
  rw [this, image_singleton, convexHull_singleton] at eq
  rw [eq] at face
  have k : pt u ∈ ({pt u} : Set E).extremePoints ℝ := by simp
  rw [face_vertices face] at k
  exact k.1

private noncomputable def tri (σ : Fin 3 → Bool) : Set E := convexHull ℝ (range fun i => pt (i, σ i))

private lemma tri_facet (σ : Fin 3 → Bool) : Facet octahedron (tri σ) := by
  set c : Fin 3 → ℝ := fun i => if σ i then 1 else -1 with hc
  have r := rad_pos
  have val : ∀ w, fn c (pt w) ≤ rad ∧ (fn c (pt w) = rad ↔ σ w.1 = w.2) := by
    intro w
    rw [fn_pt]
    obtain ⟨j, t⟩ := w
    cases h : σ j <;> cases t <;> simp [hc, h] <;>
      first
        | linarith
        | exact ⟨by linarith, fun k => by linarith⟩
  obtain ⟨face, eq⟩ := face_eq c rad (fun w => (val w).1) ⟨(0, σ 0), (val _).2.mpr rfl⟩
  have img : pt '' {w | fn c (pt w) = rad} = range fun i => pt (i, σ i) := by
    ext z
    constructor
    · rintro ⟨⟨j, t⟩, hw, rfl⟩
      have := (val (j, t)).2.mp hw
      simp only at this
      exact ⟨j, by rw [← this]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(i, σ i), (val _).2.mpr rfl, rfl⟩
  rw [img] at eq
  rw [eq] at face
  refine ⟨face, ?_⟩
  have li : LinearIndependent ℝ (fun i => pt (i, σ i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun v : E => v i) hg
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, pt_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, PiLp.zero_apply] at h
    refine (mul_eq_zero.mp (show g i * (if σ i then rad else -rad) = 0 by
      simpa using h)).resolve_right ?_
    split <;> linarith
  have := li.affineIndependent.finrank_vectorSpan (n := 2) (by simp)
  unfold tri dim
  rw [vectorSpan_hull]
  exact this

private lemma oct_dim : dim octahedron = 3 := by
  unfold dim
  have top : vectorSpan ℝ octahedron = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have mem : ∀ i, (EuclideanSpace.single i (1:ℝ) : E) ∈ vectorSpan ℝ octahedron := by
      intro i
      have m := vsub_mem_vectorSpan ℝ (s := octahedron)
        (subset_convexHull ℝ _ (mem_range_self (i, true)))
        (subset_convexHull ℝ _ (mem_range_self (i, false)))
      have r := rad_pos
      have e : (EuclideanSpace.single i (1:ℝ) : E) = (2*rad)⁻¹ • (pt (i, true) - pt (i, false)) := by
        ext j
        simp only [PiLp.smul_apply, PiLp.sub_apply, pt_apply, smul_eq_mul, PiLp.single_apply]
        split
        · simp; field_simp; ring
        · simp
      rw [e]
      exact Submodule.smul_mem _ _ m
    have : x = ∑ i, x i • (EuclideanSpace.single i (1:ℝ) : E) := by
      ext j
      simp [Fin.sum_univ_three, PiLp.single_apply]
      fin_cases j <;> simp
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem i)
  rw [top, finrank_top, finrank_euclideanSpace_fin]

private lemma pt_mem_tri (σ : Fin 3 → Bool) (u : Fin 3 × Bool) : pt u ∈ tri σ ↔ σ u.1 = u.2 := by
  constructor
  · intro h
    have v : pt u ∈ octahedron.extremePoints ℝ := oct_vert ▸ mem_range_self u
    have k : pt u ∈ (tri σ).extremePoints ℝ := by
      rw [face_vertices (tri_facet σ).1]; exact ⟨v, h⟩
    obtain ⟨i, hi⟩ := extremePoints_convexHull_subset k
    have := pt_inj hi
    rw [← this]
  · intro h
    refine subset_convexHull ℝ _ ⟨u.1, ?_⟩
    simp only [h]

private lemma oct_facets (K : Set E) (hk : Facet octahedron K) : ∃ σ, K = tri σ := by
  have r := rad_pos
  have hull := face_hull oct_poly hk.1
  obtain ⟨⟨x0, hx0⟩, c0, eqK⟩ := hk.1
  set c : Fin 3 → ℝ := fun i => c0 (EuclideanSpace.single i 1) with hc
  have cfn : c0 = fn c := by
    apply LinearMap.ext
    intro x
    have : x = ∑ i, x i • (EuclideanSpace.single i (1:ℝ) : E) := by
      ext j
      simp [Fin.sum_univ_three, PiLp.single_apply]
      fin_cases j <;> simp
    conv_lhs => rw [this]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    change _ = ∑ i, c i * x i
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  obtain ⟨w, -, wmax⟩ := Finset.exists_max_image Finset.univ (fun u => fn c (pt u))
    Finset.univ_nonempty
  set M := fn c (pt w) with hM
  obtain ⟨-, eq⟩ := face_eq c M (fun u => wmax u (Finset.mem_univ _)) ⟨w, rfl⟩
  rw [cfn] at eqK
  rw [← eqK] at eq
  have neg : ∀ i s, fn c (pt (i, !s)) = -fn c (pt (i, s)) := by
    intro i s
    cases s <;> simp [fn_pt]
  have M0 : 0 ≤ M := by
    have a := wmax (w.1, !w.2) (Finset.mem_univ _)
    rw [neg] at a
    simp only [Prod.mk.eta] at a
    linarith
  have dk : dim K = 2 := hk.2
  have Mpos : 0 < M := by
    refine lt_of_le_of_ne M0 (fun z => ?_)
    have all : ∀ u, fn c (pt u) = M := by
      intro u
      have a := wmax u (Finset.mem_univ _)
      have b := wmax (u.1, !u.2) (Finset.mem_univ _)
      rw [neg] at b
      simp only [Prod.mk.eta] at b
      linarith
    have : K = octahedron := by
      rw [eq, oct_eq, show {u | fn c (pt u) = M} = univ from eq_univ_of_forall all, image_univ]
    rw [this, oct_dim] at dk
    omega
  have each : ∀ i : Fin 3, ∃ s, fn c (pt (i, s)) = M := by
    intro i
    by_contra! none
    have two : ∃ a b : E, pt '' {u | fn c (pt u) = M} ⊆ {a, b} := by
      have one : ∀ j : Fin 3, ∃ a : E, ∀ s, fn c (pt (j, s)) = M → pt (j, s) = a := by
        intro j
        by_cases h : fn c (pt (j, true)) = M
        · refine ⟨pt (j, true), fun s hs => ?_⟩
          cases s
          · have := neg j true
            simp only [Bool.not_true] at this
            linarith
          · rfl
        · refine ⟨pt (j, false), fun s hs => ?_⟩
          cases s
          · rfl
          · exact absurd hs h
      obtain ⟨j, k, jk⟩ : ∃ j k : Fin 3, ∀ l, l ≠ i → l = j ∨ l = k := by
        fin_cases i
        · exact ⟨1, 2, by decide⟩
        · exact ⟨0, 2, by decide⟩
        · exact ⟨0, 1, by decide⟩
      obtain ⟨a, ha⟩ := one j
      obtain ⟨b, hb⟩ := one k
      refine ⟨a, b, ?_⟩
      rintro _ ⟨⟨l, s⟩, hu, rfl⟩
      have li : l ≠ i := by
        rintro rfl
        exact none s hu
      rcases jk l li with rfl | rfl
      · exact Or.inl (ha s hu)
      · exact Or.inr (hb s hu)
    obtain ⟨a, b, sub⟩ := two
    have le : K ⊆ segment ℝ a b := by
      rw [eq, ← convexHull_pair]
      exact convexHull_mono sub
    have m := Submodule.finrank_mono (vectorSpan_mono ℝ le)
    have s1 : dim (segment ℝ a b) ≤ 1 := by
      by_cases ab : a = b
      · subst ab
        rw [segment_same, dim_singleton]; omega
      · exact (dim_segment ab).le
    unfold dim at s1 dk
    omega
  choose σ hσ using each
  refine ⟨σ, ?_⟩
  rw [eq]
  unfold tri
  congr 1
  ext z
  constructor
  · rintro ⟨⟨i, s⟩, hu, rfl⟩
    have : s = σ i := by
      by_contra ne
      have : s = !(σ i) := by
        cases s <;> cases h : σ i <;> simp [h] at ne ⊢
      have hu : fn c (pt (i, s)) = M := hu
      rw [this, neg, hσ] at hu
      linarith
    exact ⟨i, by rw [this]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(i, σ i), hσ i, rfl⟩

private lemma oct_triangles (K : Set E) (hk : Facet octahedron K) :
    ∃ x y z : E, dist x y = 1 ∧ dist y z = 1 ∧ dist x z = 1 ∧ K = convexHull ℝ {x, y, z} := by
  obtain ⟨σ, rfl⟩ := oct_facets K hk
  refine ⟨pt (0, σ 0), pt (1, σ 1), pt (2, σ 2), pt_dist _ _ (by simp),
    pt_dist _ _ (by simp), pt_dist _ _ (by simp), ?_⟩
  unfold tri
  congr 1
  ext z
  simp only [mem_range, mem_insert_iff, mem_singleton_iff, Fin.exists_fin_succ, Fin.exists_fin_zero,
    or_false, eq_comm]
  rfl

private lemma oct_four (v : E) (hv : v ∈ octahedron.extremePoints ℝ) :
    {K | Facet octahedron K ∧ v ∈ K}.ncard = 4 := by
  rw [oct_vert] at hv
  obtain ⟨⟨i, s⟩, rfl⟩ := hv
  have : {K | Facet octahedron K ∧ pt (i, s) ∈ K} = tri '' {σ | σ i = s} := by
    ext K
    constructor
    · rintro ⟨hk, m⟩
      obtain ⟨σ, rfl⟩ := oct_facets K hk
      exact ⟨σ, (pt_mem_tri σ (i, s)).mp m, rfl⟩
    · rintro ⟨σ, hs, rfl⟩
      exact ⟨tri_facet σ, (pt_mem_tri σ (i, s)).mpr hs⟩
  rw [this, ncard_image_of_injective]
  · have count : ∀ (i : Fin 3) (s : Bool),
        (Finset.univ.filter (fun σ : Fin 3 → Bool => σ i = s)).card = 4 := by decide
    rw [← count i s, ← ncard_coe_finset, Finset.coe_filter]
    simp
  · intro σ τ e
    funext j
    have : pt (j, σ j) ∈ tri τ := e ▸ (pt_mem_tri σ (j, σ j)).mpr rfl
    exact ((pt_mem_tri τ (j, σ j)).mp this).symm

private lemma preserves (h : IsPolytope P) (d : dim P = 3) (t : Triangles P)
    (f : Vert P → E) (hf : ∀ x y : Vert P, (edgeGraph P).Adj x y → dist (f x) (f y) = dist x.val y.val) :
    Preserves f := by
  rintro x y ⟨H, hH, hx, hy⟩
  by_cases e : x = y
  · subst e; simp
  · exact hf x y (((nbrs h d t x).2 H hH hx).2 y hy (Ne.symm e))

/-- `x.geo.cauchy.octahedron.solution`: part (a), then part (b). -/
theorem octahedron_solution :
    (∀ P : Set E, IsPolytope P → dim P = 3 →
      (∀ K, Facet P K → ∃ x y z : E, dist x y = 1 ∧ dist y z = 1 ∧ dist x z = 1 ∧
        K = convexHull ℝ {x, y, z}) →
      (∀ v ∈ P.extremePoints ℝ, {K | Facet P K ∧ v ∈ K}.ncard = 4) →
      (P.extremePoints ℝ).ncard = 6 ∧ faceNumber P 1 = 12 ∧ faceNumber P 2 = 8 ∧
      (∃ e : Fin 3 × Bool ≃ Vert P, (∀ a b, (edgeGraph P).Adj (e a) (e b) ↔ a.1 ≠ b.1) ∧
        ∀ K, Facet P K ↔ ∃ σ : Fin 3 → Bool,
          K = convexHull ℝ (range fun i => (e (i, σ i)).val)) ∧
      ∃ g : E → E, Isometry g ∧ g '' P = octahedron) ∧
    (IsPolytope octahedron ∧ dim octahedron = 3 ∧
      (∀ K, Facet octahedron K → ∃ x y z : E, dist x y = 1 ∧ dist y z = 1 ∧ dist x z = 1 ∧
        K = convexHull ℝ {x, y, z}) ∧
      (∀ v ∈ octahedron.extremePoints ℝ, {K | Facet octahedron K ∧ v ∈ K}.ncard = 4)) ∧
    (∀ P : Set E, IsPolytope P → dim P = 3 → Triangles P →
      ∀ ψ : Vert P ≃ Vert P,
        (∀ S : Set (Vert P), Rigidity.Cell S ↔ Rigidity.Cell (ψ '' S)) →
        (∀ x y : Vert P, (edgeGraph P).Adj x y → dist (ψ x).val (ψ y).val = dist x.val y.val) →
        ∃ g : E → E, Isometry g ∧ (∀ x : Vert P, g x.val = (ψ x).val) ∧ g '' P = P) := by
  refine ⟨?_, ⟨oct_poly, oct_dim, oct_triangles, oct_four⟩, ?_⟩
  swap
  · intro P h d t ψ inc len
    exact Rigidity.certificate h d h d ψ inc (preserves h d t _ len)
  intro P h d t4 four
  have t : Triangles P := fun K hk => by
    obtain ⟨x, y, z, -, -, -, e⟩ := t4 K hk
    exact ⟨x, y, z, e⟩
  have tQ : Triangles octahedron := fun K hk => by
    obtain ⟨x, y, z, -, -, -, e⟩ := oct_triangles K hk
    exact ⟨x, y, z, e⟩
  obtain ⟨V, Ec, Fc, e, adj, facets⟩ := pattern h d t four
  obtain ⟨-, -, -, f, adjQ, facetsQ⟩ := pattern oct_poly oct_dim tQ oct_four
  refine ⟨V, Ec, Fc, ⟨e, adj, facets⟩, ?_⟩
  let φ : Vert P ≃ Vert octahedron := e.symm.trans f
  have φe : ∀ u, φ (e u) = f u := fun u => by simp [φ]
  have adjφ : ∀ x y, (edgeGraph P).Adj x y ↔ (edgeGraph octahedron).Adj (φ x) (φ y) := by
    intro x y
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [φe, φe, adj, adjQ]
  have verts : ∀ {R : Set E} (hR : IsPolytope R) (g : Fin 3 × Bool ≃ Vert R)
      (ag : ∀ a b, (edgeGraph R).Adj (g a) (g b) ↔ a.1 ≠ b.1) (tr : Triangles R)
      (dr : dim R = 3)
      (fr : ∀ K, Facet R K ↔ ∃ σ : Fin 3 → Bool,
        K = convexHull ℝ (range fun i => (g (i, σ i)).val))
      (S : Set (Vert R)), (∃ K, Facet R K ∧ S = {v | v.val ∈ K}) ↔
        ∃ σ : Fin 3 → Bool, S = range fun i => g (i, σ i) := by
    intro R hR g ag tr dr fr S
    have key : ∀ σ : Fin 3 → Bool,
        {v : Vert R | v.val ∈ convexHull ℝ (range fun i => (g (i, σ i)).val)}
          = range fun i => g (i, σ i) := by
      intro σ
      have hk : Facet R (convexHull ℝ (range fun i => (g (i, σ i)).val)) :=
        (fr _).mpr ⟨σ, rfl⟩
      ext v
      constructor
      · intro hv
        have m : v.val ∈ (convexHull ℝ (range fun i => (g (i, σ i)).val)).extremePoints ℝ := by
          rw [face_vertices hk.1]; exact ⟨v.property, hv⟩
        obtain ⟨i, hi⟩ := extremePoints_convexHull_subset m
        exact ⟨i, Subtype.ext hi⟩
      · rintro ⟨i, rfl⟩
        exact subset_convexHull ℝ _ ⟨i, rfl⟩
    constructor
    · rintro ⟨K, hk, rfl⟩
      obtain ⟨σ, rfl⟩ := (fr K).mp hk
      exact ⟨σ, key σ⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨_, (fr _).mpr ⟨σ, rfl⟩, (key σ).symm⟩
  have img : ∀ σ : Fin 3 → Bool, φ '' (range fun i => e (i, σ i)) = range fun i => f (i, σ i) := by
    intro σ
    rw [← range_comp]
    exact congrArg range (funext fun i => φe _)
  have inc : ∀ S : Set (Vert P), Rigidity.Cell S ↔ Rigidity.Cell (φ '' S) := by
    intro S
    unfold Rigidity.Cell
    rw [verts h e adj t d facets, verts oct_poly f adjQ tQ oct_dim facetsQ]
    apply or_congr
    · constructor
      · rintro ⟨x, y, a, rfl⟩
        exact ⟨_, _, (adjφ x y).mp a, image_pair _ _ _⟩
      · rintro ⟨x, y, a, eq⟩
        refine ⟨φ.symm x, φ.symm y, (adjφ _ _).mpr (by simpa using a), ?_⟩
        rw [← φ.symm_image_image S, eq, image_pair]
    · constructor
      · rintro ⟨σ, rfl⟩
        exact ⟨σ, img σ⟩
      · rintro ⟨σ, eq⟩
        exact ⟨σ, φ.injective.image_injective (by rw [eq, img])⟩
  have pres : Preserves (fun x => (φ x).val) := by
    refine preserves h d t _ (fun x y a => ?_)
    have b := (adjφ x y).mp a
    have one : ∀ (R : Set E) (dr : dim R = 3) (hR : IsPolytope R)
        (tr : ∀ K, Facet R K → ∃ x y z : E, dist x y = 1 ∧ dist y z = 1 ∧ dist x z = 1 ∧
          K = convexHull ℝ {x, y, z}) (x y : Vert R), (edgeGraph R).Adj x y →
        dist x.val y.val = 1 := by
      intro R dr hR tr x y a
      obtain ⟨D⟩ := fan hR dr x
      obtain ⟨i, hi, e⟩ := D.covers y a
      obtain ⟨hk, hx, hy, -⟩ := D.facets i hi
      rw [e] at hy
      obtain ⟨p, q, s, d1, d2, d3, eq⟩ := tr _ hk
      have m : ∀ w : Vert R, w.val ∈ D.H i → w.val = p ∨ w.val = q ∨ w.val = s := by
        intro w hw
        have : w.val ∈ (D.H i).extremePoints ℝ := by
          rw [face_vertices hk.1]; exact ⟨w.property, hw⟩
        rw [eq] at this
        exact extremePoints_convexHull_subset this
      have ne : x.val ≠ y.val := fun k => a.ne (Subtype.ext k)
      rcases m x hx with a1 | a1 | a1 <;> rcases m y hy with a2 | a2 | a2 <;> rw [a1, a2] at ne ⊢ <;>
        first
          | exact absurd rfl ne
          | assumption
          | (rw [dist_comm]; assumption)
    rw [one P d h t4 x y a, one octahedron oct_dim oct_poly oct_triangles _ _ b]
  obtain ⟨g, hg, -, im⟩ := Rigidity.certificate h d oct_poly oct_dim φ inc pres
  exact ⟨g, hg, im⟩

end Octahedron

/-! ### Two tubes -/

section Tubes
open Arche.Lessons.Simplicial.Chains Arche.Lessons.Simplicial.Boundary
open Arche.Lessons.Simplicial.MayerVietoris Arche.Lessons.Simplicial.Components

variable {V : Type} [Finite V] [LinearOrder V]

/-- A closed path through at least three vertices, each one once. -/
structure Ring (V : Type) where
  n : ℕ
  three : 3 ≤ n
  v : ZMod n → V
  inj : Function.Injective v

/-- The vertices and edges of the ring, and the empty face. -/
def Ring.faces (R : Ring V) : Set (Finset V) :=
  {s | s = ∅ ∨ (∃ i, s = {R.v i}) ∨ ∃ i, s = {R.v i, R.v (i+1)}}

/-- The sum of the edges of the ring, passed once around. -/
noncomputable def Ring.sum (R : Ring V) : E ℤ V :=
  haveI : NeZero R.n := ⟨by have := R.three; omega⟩
  ∑ i : ZMod R.n, word ℤ [R.v i, R.v (i+1)]

private lemma Ring.ne (R : Ring V) : NeZero R.n := ⟨by have := R.three; omega⟩

private lemma two_ne (R : Ring V) : (2 : ZMod R.n) ≠ 0 := by
  intro h
  have h' : ((2:ℕ) : ZMod R.n) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).mp h')
  have := R.three
  omega

private lemma one_ne (R : Ring V) (i : ZMod R.n) : R.v i ≠ R.v (i+1) := by
  intro h
  have := R.inj h
  have e : (1 : ZMod R.n) = 0 := by simpa using this.symm
  exact two_ne R (by rw [show (2:ZMod R.n) = 1 + 1 by norm_num, e, add_zero])

private lemma vtx_basis (a : V) : basis ℤ {a} = vtx ℤ a := by
  have e : (ordered {a}).length = 1 := by simp [ordered]
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp e
  have eq := ordered_set {a}
  rw [hb] at eq
  simp at eq
  simp [canonical, hb, eq, word]

private lemma sum_cycle (R : Ring V) : d ℤ R.sum = 0 := by
  have := R.ne
  have e : ∀ a b : V, d ℤ (word ℤ [a, b]) = vtx ℤ b - vtx ℤ a := fun a b => by
    have := edgeDiff (R := ℤ) a b
    simpa [diff] using this
  unfold Ring.sum
  rw [map_sum]
  simp only [e, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod R.n)) (fun i => vtx ℤ (R.v i))

private lemma sum_mem (R : Ring V) (K : Complex V) (h : R.faces ⊆ K.faces) : R.sum ∈ C ℤ K 2 := by
  have := R.ne
  unfold Ring.sum
  refine Submodule.sum_mem _ fun i _ => gen ℤ (K := K) (l := [R.v i, R.v (i+1)]) (h ?_)
  exact Or.inr (Or.inr ⟨i, by simp⟩)

/-- The class of the ring in the first homology of a complex that contains it. -/
noncomputable def Ring.cls1 (R : Ring V) (K : Complex V) (h : R.faces ⊆ K.faces) :
    H ℤ K false 2 :=
  cls ⟨R.sum, sum_mem R K h, LinearMap.mem_ker.mpr (by
    simp only [diff]
    rw [if_pos (Or.inr (by norm_num))]
    exact sum_cycle R)⟩

private lemma incl_ring (R : Ring V) (K L : Complex V) (h : R.faces ⊆ K.faces)
    (hk : K.faces ⊆ L.faces) :
    incl ℤ hk false 2 (R.cls1 K h) = R.cls1 L (h.trans hk) := rfl

private lemma coeff_edge (R : Ring V) (i : ZMod R.n) :
    ∃ t : ℤ, t * t = 1 ∧ word ℤ [R.v i, R.v (i+1)] = t • basis ℤ {R.v i, R.v (i+1)} := by
  have nd : [R.v i, R.v (i+1)].Nodup := by simpa using one_ne R i
  have e : [R.v i, R.v (i+1)].toFinset = {R.v i, R.v (i+1)} := by simp
  rcases oriented ℤ nd with h | h
  · exact ⟨1, by norm_num, by rw [h, e, one_zsmul]⟩
  · exact ⟨-1, by norm_num, by rw [h, e, neg_one_zsmul]⟩

private lemma coeff_sum (R : Ring V) (s : Finset V) (hs : ∀ i, s ≠ {R.v i, R.v (i+1)}) :
    (basis ℤ).repr R.sum s = 0 := by
  have := R.ne
  unfold Ring.sum
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨t, -, e⟩ := coeff_edge R i
  rw [e, map_zsmul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne (hs i), smul_zero]

private lemma coeff_self (R : Ring V) :
    ∃ t : ℤ, t * t = 1 ∧ (basis ℤ).repr R.sum {R.v 0, R.v 1} = t := by
  have := R.ne
  obtain ⟨t, ht, e⟩ := coeff_edge R 0
  rw [zero_add] at e
  refine ⟨t, ht, ?_⟩
  unfold Ring.sum
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single 0]
  · rw [zero_add, e, map_zsmul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  · intro i _ i0
    obtain ⟨u, -, f⟩ := coeff_edge R i
    rw [f, map_zsmul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne,
      smul_zero]
    intro h
    have a : R.v i ∈ ({R.v 0, R.v 1} : Finset V) := by rw [h]; simp
    have b : R.v (i+1) ∈ ({R.v 0, R.v 1} : Finset V) := by rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at a b
    rcases a with a | a
    · exact i0 (R.inj a)
    have a := R.inj a
    subst a
    rcases b with b | b
    · have := R.inj b
      exact two_ne R (by rw [show (2:ZMod R.n) = 1 + 1 by norm_num]; exact this)
    · exact one_ne R 1 b.symm
  · simp

private lemma cycles (R S : Ring V) (disj : ∀ i j, R.v i ≠ S.v j) (a : ZMod R.n → ℤ)
    (b : ZMod S.n → ℤ) (i0 : NeZero R.n) (j0 : NeZero S.n)
    (h : (∑ i, a i • (vtx ℤ (R.v (i+1)) - vtx ℤ (R.v i))) +
      ∑ j, b j • (vtx ℤ (S.v (j+1)) - vtx ℤ (S.v j)) = 0) :
    ∀ i, a i = a 0 := by
  classical
  have step : ∀ k, a (k - 1) = a k := by
    intro k
    have c := congrArg (fun x => (basis ℤ).repr x {R.v k}) h
    have co : ∀ w : V, (basis ℤ).repr (vtx ℤ w) {R.v k} = if w = R.v k then 1 else 0 := by
      intro w
      rw [← vtx_basis, Module.Basis.repr_self, Finsupp.single_apply]
      simp only [Finset.singleton_inj]
      exact if_congr eq_comm rfl rfl
    simp only [map_add, map_sum, map_zsmul, map_sub, map_zero, Finsupp.add_apply,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.zero_apply, co,
      smul_eq_mul] at c
    have z : ∑ j, b j * ((if S.v (j+1) = R.v k then (1:ℤ) else 0) -
        (if S.v j = R.v k then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (disj k (j+1)).symm, if_neg (disj k j).symm, sub_self, mul_zero]
    rw [z, add_zero] at c
    simp only [R.inj.eq_iff, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      ← eq_sub_iff_add_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at c
    exact sub_eq_zero.mp c
  intro i
  have nat : ∀ m : ℕ, a (m : ZMod R.n) = a 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← ih]
      have := step ((m+1 : ℕ) : ZMod R.n)
      rw [show ((m+1 : ℕ) : ZMod R.n) - 1 = m by push_cast; ring] at this
      exact this.symm
  have := nat i.val
  rwa [ZMod.natCast_rightInverse] at this

private lemma edge_span (R : Ring V) (i : ZMod R.n) (a b : V)
    (h : ({a, b} : Finset V) = {R.v i, R.v (i+1)}) (ab : a ≠ b) :
    word ℤ [a, b] ∈ Submodule.span ℤ (Set.range fun i => word ℤ [R.v i, R.v (i+1)]) := by
  have m : word ℤ [R.v i, R.v (i+1)] ∈
      Submodule.span ℤ (Set.range fun i => word ℤ [R.v i, R.v (i+1)]) :=
    Submodule.subset_span ⟨i, rfl⟩
  have p : [a, b].Perm [R.v i, R.v (i+1)] := by
    apply (List.perm_ext_iff_of_nodup (by simpa using ab) (by simpa using one_ne R i)).mpr
    intro x
    have := Finset.ext_iff.mp h x
    simpa using this
  rcases word_perm ℤ p with e | e
  · rw [e]; exact m
  · rw [e]; exact Submodule.neg_mem _ m

private lemma H1_rings (R S : Ring V) (I : Complex V) (hI : I.faces = R.faces ∪ S.faces)
    (disj : ∀ i j, R.v i ≠ S.v j) (hR : R.faces ⊆ I.faces) (hS : S.faces ⊆ I.faces) :
    Function.Bijective (fun p : ℤ × ℤ => p.1 • R.cls1 I hR + p.2 • S.cls1 I hS) := by
  have nR := R.ne
  have nS := S.ne
  have small : ∀ s ∈ I.faces, s.card ≤ 2 := by
    intro s hs
    rw [hI] at hs
    rcases hs with (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩) <;>
      first
        | exact Finset.card_le_two
        | simp
  have C3 : C ℤ I 3 = ⊥ := by
    rw [C, Submodule.span_eq_bot]
    rintro _ ⟨l, hl, hf, rfl⟩
    refine word_zero ℤ fun nd => ?_
    have := small _ hf
    rw [List.toFinset_card_of_nodup nd, hl] at this
    omega
  have bz : ∀ z : Z ℤ I false 2, cls z = 0 ↔ z.val = 0 := by
    intro z
    rw [zeroClass, B, C3, Submodule.map_bot, Submodule.mem_bot]
  set zR : Z ℤ I false 2 := ⟨R.sum, sum_mem R I hR, LinearMap.mem_ker.mpr (by
    simp only [diff]; rw [if_pos (Or.inr (by norm_num))]; exact sum_cycle R)⟩ with hzR
  set zS : Z ℤ I false 2 := ⟨S.sum, sum_mem S I hS, LinearMap.mem_ker.mpr (by
    simp only [diff]; rw [if_pos (Or.inr (by norm_num))]; exact sum_cycle S)⟩ with hzS
  have lin : ∀ m n : ℤ, m • R.cls1 I hR + n • S.cls1 I hS = cls (m • zR + n • zS) := fun _ _ => rfl
  constructor
  · rintro ⟨m, n⟩ ⟨m', n'⟩ e
    simp only [lin] at e
    have e0 : cls ((m - m') • zR + (n - n') • zS) = 0 := by
      have : cls ((m - m') • zR + (n - n') • zS)
          = cls (m • zR + n • zS) - cls (m' • zR + n' • zS) := by
        change cls _ = (Submodule.Quotient.mk _ : H ℤ I false 2) - Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_sub]
        refine congrArg _ ?_
        module
      rw [this, e, sub_self]
    rw [bz] at e0
    change (m - m') • R.sum + (n - n') • S.sum = 0 at e0
    have o1 : ∀ i, ({R.v 0, R.v 1} : Finset V) ≠ {S.v i, S.v (i+1)} := by
      intro i h
      have : R.v 0 ∈ ({S.v i, S.v (i+1)} : Finset V) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with k | k
      · exact disj _ _ k
      · exact disj _ _ k
    have o2 : ∀ i, ({S.v 0, S.v 1} : Finset V) ≠ {R.v i, R.v (i+1)} := by
      intro i h
      have : S.v 0 ∈ ({R.v i, R.v (i+1)} : Finset V) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with k | k
      · exact disj _ _ k.symm
      · exact disj _ _ k.symm
    obtain ⟨t, ht, ct⟩ := coeff_self R
    obtain ⟨u, hu, cu⟩ := coeff_self S
    have a := congrArg (fun x => (basis ℤ).repr x {R.v 0, R.v 1}) e0
    have b := congrArg (fun x => (basis ℤ).repr x {S.v 0, S.v 1}) e0
    simp only [map_add, map_zsmul, map_zero, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.zero_apply, ct, cu, coeff_sum S _ o1, coeff_sum R _ o2, smul_zero, add_zero,
      zero_add, smul_eq_mul, mul_zero] at a b
    have t0 : t ≠ 0 := fun h => by simp [h] at ht
    have u0 : u ≠ 0 := fun h => by simp [h] at hu
    have a := (mul_eq_zero.mp a).resolve_right t0
    have b := (mul_eq_zero.mp b).resolve_right u0
    exact Prod.ext (sub_eq_zero.mp a) (sub_eq_zero.mp b)
  · intro y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have le : C ℤ I 2 ≤ Submodule.span ℤ (Set.range fun i => word ℤ [R.v i, R.v (i+1)]) ⊔
        Submodule.span ℤ (Set.range fun j => word ℤ [S.v j, S.v (j+1)]) := by
      rw [C, Submodule.span_le]
      rintro _ ⟨l, hl, hf, rfl⟩
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
      by_cases ab : a = b
      · rw [word_zero ℤ (by simp [ab])]; exact Submodule.zero_mem _
      have c2 : [a, b].toFinset.card = 2 := by simp [ab]
      have e : [a, b].toFinset = {a, b} := by simp
      rw [hI] at hf
      rcases hf with (h | ⟨i, h⟩ | ⟨i, h⟩) | (h | ⟨i, h⟩ | ⟨i, h⟩)
      · rw [h] at c2; simp at c2
      · rw [h] at c2; simp at c2
      · exact Submodule.mem_sup_left (edge_span R i a b (e ▸ h) ab)
      · rw [h] at c2; simp at c2
      · rw [h] at c2; simp at c2
      · exact Submodule.mem_sup_right (edge_span S i a b (e ▸ h) ab)
    obtain ⟨p, hp, q, hq, pq⟩ := Submodule.mem_sup.mp (le z.property.1)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hp
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hq
    have e : ∀ x y : V, d ℤ (word ℤ [x, y]) = vtx ℤ y - vtx ℤ x := fun x y => by
      have := edgeDiff (R := ℤ) x y
      simpa [diff] using this
    have dz0 : d ℤ z.val = 0 := by
      have := LinearMap.mem_ker.mp z.property.2
      simpa [diff] using this
    rw [← pq, ← ha, ← hb, map_add, map_sum, map_sum] at dz0
    simp only [map_zsmul, e] at dz0
    have A := cycles R S disj a b nR nS dz0
    rw [add_comm] at dz0
    have B' := cycles S R (fun i j => (disj j i).symm) b a nS nR dz0
    refine ⟨(a 0, b 0), ?_⟩
    change (Submodule.Quotient.mk ((a 0) • zR + (b 0) • zS) : H ℤ I false 2) = Submodule.Quotient.mk z
    refine congrArg _ (Subtype.ext ?_)
    change a 0 • R.sum + b 0 • S.sum = z.val
    rw [← pq, ← ha, ← hb]
    unfold Ring.sum
    rw [Finset.smul_sum, Finset.smul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [A i]
    · exact Finset.sum_congr rfl fun i _ => by rw [B' i]

/-- The class of a vertex in degree zero. -/
private noncomputable def pcl (K : Complex V) (a : V) (h : ({a} : Finset V) ∈ K.faces) :
    H ℤ K false 1 :=
  cls ⟨vtx ℤ a, by
    have := gen ℤ (K := K) (l := [a]) (by simpa using h)
    simpa [word] using this, by simp [diff]⟩

/-- If `H₀ ≅ ℤ`, there is such an isomorphism that sends every vertex to `1`. -/
private lemma connected (K : Complex V) (h : Nonempty (H ℤ K false 1 ≃ₗ[ℤ] ℤ)) :
    ∃ s : H ℤ K false 1 ≃ₗ[ℤ] ℤ, ∀ a ha, s (pcl K a ha) = 1 := by
  classical
  obtain ⟨e⟩ := h
  have r := ((Arche.Lessons.Simplicial.Components.certificate ℤ K).2 inferInstance)
  rw [e.finrank_eq, Module.finrank_self] at r
  obtain ⟨one, all⟩ := Nat.card_eq_one_iff_unique.mp r.symm
  obtain ⟨p⟩ := all
  let : Unique (Parts (edge K)) := ⟨⟨p⟩, fun q => Subsingleton.elim q p⟩
  let s := (homologyBasis ℤ K).repr.trans (Finsupp.uniqueLinearEquiv ℤ ℤ (default : Parts (edge K)))
  refine ⟨s, fun a ha => ?_⟩
  have key : homologyBasis ℤ K (part (edge K) ⟨a, ha⟩) = pcl K a ha := by
    have cb : componentBasis ℤ K (part (edge K) ⟨a, ha⟩) =
        Submodule.Quotient.mk (Finsupp.single (⟨a, ha⟩ : Vertex K) 1) := by
      rw [componentBasis, Module.Basis.map_apply, LinearEquiv.symm_apply_eq]
      change Finsupp.single _ 1 = total ℤ (edge K) (Finsupp.single ⟨a, ha⟩ 1)
      simp [total]
    unfold homologyBasis
    simp only [Module.Basis.map_apply, cb]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    refine congrArg _ (Subtype.ext ?_)
    change coords ℤ K (Finsupp.single ⟨a, ha⟩ 1) = vtx ℤ a
    simp [coords]
  rw [← key]
  have : part (edge K) ⟨a, ha⟩ = p := Subsingleton.elim _ _
  simp only [s, LinearEquiv.trans_apply, Module.Basis.repr_self,
    Finsupp.uniqueLinearEquiv_apply]
  rw [this]
  exact Finsupp.single_eq_same

private lemma H0_rings (R S : Ring V) (I : Complex V) (hI : I.faces = R.faces ∪ S.faces)
    (disj : ∀ i j, R.v i ≠ S.v j) (hu : ({R.v 0} : Finset V) ∈ I.faces)
    (hw : ({S.v 0} : Finset V) ∈ I.faces) :
    Function.Bijective (fun p : ℤ × ℤ => p.1 • pcl I (R.v 0) hu + p.2 • pcl I (S.v 0) hw) := by
  classical
  have := R.ne
  have := S.ne
  set zu : Z ℤ I false 1 := ⟨vtx ℤ (R.v 0), by
    have := gen ℤ (K := I) (l := [R.v 0]) (by simpa using hu)
    simpa [word] using this, by simp [diff]⟩ with hzu
  set zw : Z ℤ I false 1 := ⟨vtx ℤ (S.v 0), by
    have := gen ℤ (K := I) (l := [S.v 0]) (by simpa using hw)
    simpa [word] using this, by simp [diff]⟩ with hzw
  set L : Submodule ℤ (E ℤ V) := B ℤ I false 1 with hL
  have path : ∀ T : Ring V, T.faces ⊆ I.faces → ∀ i, vtx ℤ (T.v i) - vtx ℤ (T.v 0) ∈ L := by
    intro T hT i
    have := T.ne
    have edge : ∀ j, vtx ℤ (T.v (j+1)) - vtx ℤ (T.v j) ∈ L := fun j =>
      ⟨word ℤ [T.v j, T.v (j+1)], gen ℤ (K := I) (l := [T.v j, T.v (j+1)])
        (hT (Or.inr (Or.inr ⟨j, by simp⟩))), edgeDiff ℤ _ _⟩
    have nat : ∀ m : ℕ, vtx ℤ (T.v m) - vtx ℤ (T.v 0) ∈ L := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have := L.add_mem (edge m) ih
        rw [sub_add_sub_cancel] at this
        simpa using this
    have := nat i.val
    rwa [ZMod.natCast_rightInverse] at this
  have hR : R.faces ⊆ I.faces := hI ▸ Set.subset_union_left
  have hS : S.faces ⊆ I.faces := hI ▸ Set.subset_union_right
  have coeff : ∀ T : Ring V, (∀ s ∈ I.faces, s.card = 2 → ∀ a b, s = {a, b} →
      (a ∈ Set.range T.v ↔ b ∈ Set.range T.v)) →
      ∃ φ : E ℤ V →ₗ[ℤ] ℤ, (∀ a, φ (vtx ℤ a) = if a ∈ Set.range T.v then 1 else 0) ∧
        ∀ x ∈ L, φ x = 0 := by
    intro T closed
    have := T.ne
    refine ⟨∑ i : ZMod T.n, (basis ℤ).coord {T.v i}, ?_, ?_⟩
    · intro a
      rw [LinearMap.sum_apply]
      have co : ∀ i, (basis ℤ).coord {T.v i} (vtx ℤ a) = if a = T.v i then 1 else 0 := by
        intro i
        rw [Module.Basis.coord_apply, ← vtx_basis, Module.Basis.repr_self, Finsupp.single_apply]
        simp only [Finset.singleton_inj]
        exact if_congr eq_comm rfl rfl
      simp only [co]
      split_ifs with h
      · obtain ⟨k, rfl⟩ := h
        simp [T.inj.eq_iff]
      · exact Finset.sum_eq_zero fun i _ => if_neg fun k => h ⟨i, k.symm⟩
    · intro x hx
      have val : ∀ a, (∑ i : ZMod T.n, (basis ℤ).coord {T.v i}) (vtx ℤ a) =
          if a ∈ Set.range T.v then 1 else 0 := by
        intro a
        rw [LinearMap.sum_apply]
        have co : ∀ i, (basis ℤ).coord {T.v i} (vtx ℤ a) = if a = T.v i then 1 else 0 := by
          intro i
          rw [Module.Basis.coord_apply, ← vtx_basis, Module.Basis.repr_self, Finsupp.single_apply]
          simp only [Finset.singleton_inj]
          exact if_congr eq_comm rfl rfl
        simp only [co]
        split_ifs with h
        · obtain ⟨k, rfl⟩ := h
          simp [T.inj.eq_iff]
        · exact Finset.sum_eq_zero fun i _ => if_neg fun k => h ⟨i, k.symm⟩
      have le : L ≤ LinearMap.ker (∑ i : ZMod T.n, (basis ℤ).coord {T.v i}) := by
        rw [hL, B, C, Submodule.map_span_le]
        rintro _ ⟨l, hl, hf, rfl⟩
        obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
        rw [LinearMap.mem_ker, edgeDiff, map_sub, val, val, sub_eq_zero]
        by_cases ab : a = b
        · rw [ab]
        have := closed _ hf (by simp [ab]) a b (by simp)
        simp only [this]
      exact le hx
  have closed : ∀ T U : Ring V, I.faces = T.faces ∪ U.faces → (∀ i j, T.v i ≠ U.v j) →
      ∀ s ∈ I.faces, s.card = 2 → ∀ a b, s = {a, b} → (a ∈ Set.range T.v ↔ b ∈ Set.range T.v) := by
    intro T U hTU dj s hs c a b e
    have ma : a ∈ s := by rw [e]; simp
    have mb : b ∈ s := by rw [e]; simp
    rw [hTU] at hs
    rcases hs with (h | ⟨i, h⟩ | ⟨i, h⟩) | (h | ⟨i, h⟩ | ⟨i, h⟩)
    · rw [h] at c; simp at c
    · rw [h] at c; simp at c
    · rw [h] at ma mb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ma mb
      have a' : a ∈ Set.range T.v := by rcases ma with rfl | rfl <;> exact ⟨_, rfl⟩
      have b' : b ∈ Set.range T.v := by rcases mb with rfl | rfl <;> exact ⟨_, rfl⟩
      exact ⟨fun _ => b', fun _ => a'⟩
    · rw [h] at c; simp at c
    · rw [h] at c; simp at c
    · rw [h] at ma mb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ma mb
      have a' : a ∉ Set.range T.v := by
        rintro ⟨k, hk⟩
        rcases ma with m | m <;> exact dj _ _ (hk.trans m)
      have b' : b ∉ Set.range T.v := by
        rintro ⟨k, hk⟩
        rcases mb with m | m <;> exact dj _ _ (hk.trans m)
      exact ⟨fun k => absurd k a', fun k => absurd k b'⟩
  obtain ⟨φ, φv, φL⟩ := coeff R (closed R S hI disj)
  obtain ⟨ψ, ψv, ψL⟩ := coeff S (closed S R (by rw [hI, Set.union_comm]) (fun i j => (disj j i).symm))
  have lin : ∀ m n : ℤ, m • pcl I (R.v 0) hu + n • pcl I (S.v 0) hw = cls (m • zu + n • zw) :=
    fun _ _ => rfl
  constructor
  · rintro ⟨m, n⟩ ⟨m', n'⟩ e
    simp only [lin] at e
    have e' : cls (m • zu + n • zw) = cls (m' • zu + n' • zw) := e
    rw [same] at e'
    change (m • vtx ℤ (R.v 0) + n • vtx ℤ (S.v 0)) -
      (m' • vtx ℤ (R.v 0) + n' • vtx ℤ (S.v 0)) ∈ L at e'
    have a := φL _ e'
    have b := ψL _ e'
    have n1 : R.v 0 ∉ Set.range S.v := fun ⟨k, hk⟩ => disj _ _ hk.symm
    have n2 : S.v 0 ∉ Set.range R.v := fun ⟨k, hk⟩ => disj _ _ hk
    simp only [map_sub, map_add, map_zsmul, φv, ψv, if_pos (Set.mem_range_self _), if_neg n1,
      if_neg n2, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at a b
    exact Prod.ext (sub_eq_zero.mp a) (sub_eq_zero.mp b)
  · intro y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have rep : ∀ x ∈ C ℤ I 1, ∃ m n : ℤ, x - (m • vtx ℤ (R.v 0) + n • vtx ℤ (S.v 0)) ∈ L := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨l, hl, hf, rfl⟩ := hx
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
        have ma : a ∈ ([a] : List V).toFinset := by simp
        have c1 : ([a] : List V).toFinset.card = 1 := by simp
        have : (∃ i, a = R.v i) ∨ ∃ j, a = S.v j := by
          rw [hI] at hf
          rcases hf with (h | ⟨i, h⟩ | ⟨i, h⟩) | (h | ⟨i, h⟩ | ⟨i, h⟩)
          · rw [h] at ma; simp at ma
          · rw [h, Finset.mem_singleton] at ma; exact Or.inl ⟨i, ma⟩
          · rw [h, Finset.card_pair (one_ne R i)] at c1; omega
          · rw [h] at ma; simp at ma
          · rw [h, Finset.mem_singleton] at ma; exact Or.inr ⟨i, ma⟩
          · rw [h, Finset.card_pair (one_ne S i)] at c1; omega
        rcases this with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨1, 0, by simpa [word] using path R hR i⟩
        · exact ⟨0, 1, by simpa [word] using path S hS j⟩
      | zero => exact ⟨0, 0, by simp⟩
      | add x y _ _ u v =>
        obtain ⟨m, n, h⟩ := u
        obtain ⟨m', n', h'⟩ := v
        refine ⟨m+m', n+n', ?_⟩
        convert L.add_mem h h' using 1
        module
      | smul t x _ u =>
        obtain ⟨m, n, h⟩ := u
        refine ⟨t*m, t*n, ?_⟩
        convert L.smul_mem t h using 1
        module
    obtain ⟨m, n, h⟩ := rep _ z.property.1
    refine ⟨(m, n), ?_⟩
    change cls (m • zu + n • zw) = cls z
    rw [eq_comm, same]
    exact h

private lemma split_int {M : Type*} [AddCommGroup M] (f : M →ₗ[ℤ] ℤ × ℤ) (g : M →ₗ[ℤ] ℤ)
    {N : Type*} [AddCommGroup N] (i : N →ₗ[ℤ] M) (inj : Function.Injective i)
    (ex : Function.Exact i g) (surj : Function.Surjective g) : Nonempty (M ≃ₗ[ℤ] N × ℤ) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id surj
  have gs : ∀ t, g (s t) = t := fun t => DFunLike.congr_fun hs t
  refine ⟨(LinearEquiv.ofBijective (i.coprod s) ⟨?_, ?_⟩).symm⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨n, t⟩ h
    rw [LinearMap.coprod_apply] at h
    have t0 := congrArg g h
    rw [map_add, map_zero, ex.apply_apply_eq_zero, zero_add, gs] at t0
    subst t0
    rw [map_zero, add_zero] at h
    exact Prod.ext (inj (by rw [h, Prod.fst_zero, map_zero])) rfl
  · intro m
    have : g (m - s (g m)) = 0 := by rw [map_sub, gs, sub_self]
    obtain ⟨n, hn⟩ := (ex _).mp this
    exact ⟨(n, g m), by rw [LinearMap.coprod_apply, hn, sub_add_cancel]⟩

private lemma quot {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : ℤ × ℤ →ₗ[ℤ] M)
    (g : ℤ × ℤ →ₗ[ℤ] N) (fs : Function.Surjective f) (gs : Function.Surjective g)
    (h : ∀ p, f p = 0 ↔ g p = 0) : Nonempty (M ≃ₗ[ℤ] N) := by
  have k : LinearMap.ker f = LinearMap.ker g := Submodule.ext fun p => h p
  exact ⟨(f.quotKerEquivOfSurjective fs).symm.trans
    ((Submodule.quotEquivOfEq _ _ k).trans (g.quotKerEquivOfSurjective gs))⟩

/-- `x.top.simplicial.two-tubes.solution`. `H ℤ K false 1, 2, 3` are `H₀, H₁, H₂` of `K`. -/
theorem two_tubes (A D : Complex V) (R S : Ring V) (disj : ∀ i j, R.v i ≠ S.v j)
    (hI : (meet A D).faces = R.faces ∪ S.faces)
    (hR : R.faces ⊆ (meet A D).faces) (hS : S.faces ⊆ (meet A D).faces)
    (A0 : Nonempty (H ℤ A false 1 ≃ₗ[ℤ] ℤ)) (D0 : Nonempty (H ℤ D false 1 ≃ₗ[ℤ] ℤ))
    (A2 : Subsingleton (H ℤ A false 3)) (D2 : Subsingleton (H ℤ D false 3))
    (eA : ℤ ≃ₗ[ℤ] H ℤ A false 2) (eD : ℤ ≃ₗ[ℤ] H ℤ D false 2)
    (gA : eA 1 = R.cls1 A (hR.trans (ma A D))) (gD : eD 1 = R.cls1 D (hR.trans (md A D)))
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (sA : S.cls1 A (hS.trans (ma A D)) = R.cls1 A (hR.trans (ma A D)))
    (sD : S.cls1 D (hS.trans (md A D)) = ε • R.cls1 D (hR.trans (md A D))) :
    Function.Bijective (fun p : ℤ × ℤ => p.1 • R.cls1 (meet A D) hR + p.2 • S.cls1 (meet A D) hS) ∧
    Nonempty (H ℤ (meet A D) false 1 ≃ₗ[ℤ] ℤ × ℤ) ∧
    (∀ m n : ℤ, leftMap ℤ A D false 2
        (m • R.cls1 (meet A D) hR + n • S.cls1 (meet A D) hS) = (eA (m+n), -eD (m + ε * n))) ∧
    Nonempty (H ℤ (union A D) false 1 ≃ₗ[ℤ] ℤ) ∧
    (ε = 1 → Nonempty (H ℤ (union A D) false 3 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (((H ℤ A false 2 × H ℤ D false 2) ⧸ LinearMap.range (leftMap ℤ A D false 2))
        ≃ₗ[ℤ] ℤ) ∧
      Nonempty (H ℤ (union A D) false 2 ≃ₗ[ℤ] ℤ × ℤ)) ∧
    (ε = -1 → Subsingleton (H ℤ (union A D) false 3) ∧
      Nonempty (((H ℤ A false 2 × H ℤ D false 2) ⧸ LinearMap.range (leftMap ℤ A D false 2))
        ≃ₗ[ℤ] ZMod 2) ∧
      Nonempty (H ℤ (union A D) false 2 ≃ₗ[ℤ] ZMod 2 × ℤ)) := by
  have := R.ne
  have := S.ne
  have h1 := H1_rings R S (meet A D) hI disj hR hS
  have α : ∀ m n : ℤ, leftMap ℤ A D false 2
      (m • R.cls1 (meet A D) hR + n • S.cls1 (meet A D) hS) = (eA (m+n), -eD (m + ε * n)) := by
    intro m n
    have ev : ∀ (e : ℤ ≃ₗ[ℤ] H ℤ A false 2) (t : ℤ), e t = t • e 1 := fun e t => by
      rw [← map_zsmul]; simp
    have ev' : ∀ (e : ℤ ≃ₗ[ℤ] H ℤ D false 2) (t : ℤ), e t = t • e 1 := fun e t => by
      rw [← map_zsmul]; simp
    rw [ev eA, ev' eD, gA, gD]
    refine Prod.ext ?_ ?_
    · change incl ℤ (ma A D) false 2 (m • _ + n • _) = _
      rw [map_add, map_zsmul, map_zsmul, incl_ring, incl_ring, sA, add_smul]
    · change (-(incl ℤ (md A D) false 2)) (m • _ + n • _) = -((m + ε * n) • R.cls1 D _)
      rw [LinearMap.neg_apply]
      refine congrArg Neg.neg ?_
      rw [map_add, map_zsmul, map_zsmul, incl_ring, incl_ring, sD]
      module
  have hu : ({R.v 0} : Finset V) ∈ (meet A D).faces := hR (Or.inr (Or.inl ⟨0, rfl⟩))
  have hw : ({S.v 0} : Finset V) ∈ (meet A D).faces := hS (Or.inr (Or.inl ⟨0, rfl⟩))
  have h0 := H0_rings R S (meet A D) hI disj hu hw
  obtain ⟨a, av⟩ := connected A A0
  obtain ⟨b, bv⟩ := connected D D0
  set u := pcl (meet A D) (R.v 0) hu with hu'
  set w := pcl (meet A D) (S.v 0) hw with hw'
  have incA : ∀ (x : V) (hx : ({x} : Finset V) ∈ (meet A D).faces),
      incl ℤ (ma A D) false 1 (pcl (meet A D) x hx) = pcl A x (ma A D hx) := fun _ _ => rfl
  have incD : ∀ (x : V) (hx : ({x} : Finset V) ∈ (meet A D).faces),
      incl ℤ (md A D) false 1 (pcl (meet A D) x hx) = pcl D x (md A D hx) := fun _ _ => rfl
  have β : ∀ m n : ℤ, leftMap ℤ A D false 1 (m • u + n • w) = (a.symm (m+n), -b.symm (m+n)) := by
    intro m n
    refine Prod.ext ?_ ?_
    · change incl ℤ (ma A D) false 1 (m • u + n • w) = _
      apply a.injective
      rw [a.apply_symm_apply, map_add, map_zsmul, map_zsmul, map_add, map_zsmul, map_zsmul,
        hu', hw', incA, incA, av, av]
      simp
    · change (-(incl ℤ (md A D) false 1)) (m • u + n • w) = -(b.symm (m+n))
      rw [LinearMap.neg_apply]
      refine congrArg Neg.neg ?_
      apply b.injective
      rw [b.apply_symm_apply, map_add, map_zsmul, map_zsmul, map_add, map_zsmul, map_zsmul,
        hu', hw', incD, incD, bv, bv]
      simp
  obtain ⟨δ1, x1, y1, z1⟩ := longExact ℤ A D false 1
  obtain ⟨δ2, x2, y2, z2⟩ := longExact ℤ A D false 2
  -- degree zero
  let sum0 : ℤ × ℤ →ₗ[ℤ] H ℤ (union A D) false 1 := (sumMap ℤ A D false 1).comp
    (LinearMap.prodMap a.symm.toLinearMap b.symm.toLinearMap)
  have sum0s : Function.Surjective sum0 := by
    refine (endpoint ℤ A D false 1 (Or.inr ⟨rfl, rfl⟩)).comp ?_
    rintro ⟨p, q⟩
    exact ⟨(a p, b q), by simp⟩
  have diag : Function.Surjective (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ) :=
    fun t => ⟨(t, 0), by simp⟩
  have H0K : Nonempty (H ℤ (union A D) false 1 ≃ₗ[ℤ] ℤ) := by
    refine quot sum0 _ sum0s diag (fun p => ?_)
    change sumMap ℤ A D false 1 (a.symm p.1, b.symm p.2) = 0 ↔ p.1 + p.2 = 0
    rw [x1]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨⟨m, n⟩, rfl⟩ := h0.2 t
      simp only [β, Prod.mk.injEq] at ht
      obtain ⟨e1, e2⟩ := ht
      have e1 := a.symm.injective e1
      rw [← map_neg] at e2
      have e2 := b.symm.injective e2
      omega
    · intro h
      refine ⟨(1:ℤ) • 0 + p.1 • u + (0:ℤ) • w, ?_⟩
      rw [smul_zero, zero_add, β, add_zero]
      refine Prod.ext rfl ?_
      change -b.symm p.1 = b.symm p.2
      rw [← map_neg, show -p.1 = p.2 by omega]
  -- degree one: kernel of β
  let j : ℤ →ₗ[ℤ] H ℤ (meet A D) false 1 := LinearMap.toSpanSingleton ℤ _ (u - w)
  have jv : ∀ t, j t = t • u + (-t) • w := fun t => by
    simp only [j, LinearMap.toSpanSingleton_apply]
    module
  have jinj : Function.Injective j := by
    intro s t e
    rw [jv, jv] at e
    exact congrArg Prod.fst (h0.1 (a₁ := (s, -s)) (a₂ := (t, -t)) e)
  have inker : ∀ t, leftMap ℤ A D false 1 (j t) = 0 := by
    intro t
    rw [jv, β, add_neg_cancel, map_zero, map_zero, neg_zero]
    rfl
  have rng : ∀ m, δ1 m ∈ LinearMap.range j := by
    intro m
    have k : leftMap ℤ A D false 1 (δ1 m) = 0 := z1.apply_apply_eq_zero m
    obtain ⟨⟨p, q⟩, e⟩ := h0.2 (δ1 m)
    simp only at e
    rw [← e, β] at k
    have k1 := congrArg Prod.fst k
    simp only [Prod.fst_zero, LinearEquiv.map_eq_zero_iff] at k1
    refine ⟨p, ?_⟩
    rw [jv, ← e, show -p = q by omega]
  let γ : H ℤ (union A D) false 2 →ₗ[ℤ] ℤ :=
    (LinearEquiv.ofInjective j jinj).symm.toLinearMap.comp (δ1.codRestrict _ rng)
  have jγ : ∀ m, j (γ m) = δ1 m := fun m => by
    have := (LinearEquiv.ofInjective j jinj).apply_symm_apply ⟨δ1 m, rng m⟩
    exact congrArg Subtype.val this
  have γs : Function.Surjective γ := by
    intro t
    obtain ⟨m, hm⟩ := (z1 _).mp (inker t)
    exact ⟨m, jinj (by rw [jγ, hm])⟩
  set N := LinearMap.range (sumMap ℤ A D false 2) with hN
  have exN : Function.Exact N.subtype γ := by
    intro m
    have : γ m = 0 ↔ δ1 m = 0 := by rw [← jγ, ← map_zero j, jinj.eq_iff]
    rw [this, y1]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨⟨_, t, rfl⟩, rfl⟩
    · rintro ⟨⟨_, t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
  have H1K : Nonempty (H ℤ (union A D) false 2 ≃ₗ[ℤ] N × ℤ) := by
    obtain ⟨s, hs⟩ := Module.projective_lifting_property γ LinearMap.id γs
    have gs : ∀ t, γ (s t) = t := fun t => DFunLike.congr_fun hs t
    refine ⟨(LinearEquiv.ofBijective (N.subtype.coprod s) ⟨?_, ?_⟩).symm⟩
    · rw [injective_iff_map_eq_zero]
      rintro ⟨n, t⟩ h
      rw [LinearMap.coprod_apply] at h
      have t0 := congrArg γ h
      rw [map_add, map_zero, exN.apply_apply_eq_zero, zero_add, gs] at t0
      subst t0
      rw [map_zero, add_zero] at h
      exact Prod.ext (Subtype.ext h) rfl
    · intro m
      have : γ (m - s (γ m)) = 0 := by rw [map_sub, gs, sub_self]
      obtain ⟨n, hn⟩ := (exN _).mp this
      exact ⟨(n, γ m), by rw [LinearMap.coprod_apply, hn, sub_add_cancel]⟩
  -- the cokernel of α
  let sum1 : ℤ × ℤ →ₗ[ℤ] H ℤ (union A D) false 2 := (sumMap ℤ A D false 2).comp
    (LinearMap.prodMap eA.toLinearMap eD.toLinearMap)
  have pm : Function.Surjective (LinearMap.prodMap eA.toLinearMap eD.toLinearMap) := by
    rintro ⟨p, q⟩
    exact ⟨(eA.symm p, eD.symm q), by simp⟩
  have rsum : LinearMap.range sum1 = N := LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr pm)
  have ker1 : ∀ p : ℤ × ℤ, sum1.rangeRestrict p = 0 ↔
      ∃ m n : ℤ, p.1 = m + n ∧ p.2 = -(m + ε * n) := by
    intro p
    rw [← Submodule.coe_eq_zero]
    change sumMap ℤ A D false 2 (eA p.1, eD p.2) = 0 ↔ _
    rw [x2]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨⟨m, n⟩, rfl⟩ := h1.2 t
      simp only [α, Prod.mk.injEq] at ht
      obtain ⟨e1, e2⟩ := ht
      rw [← map_neg] at e2
      exact ⟨m, n, (eA.injective e1).symm, (eD.injective e2).symm⟩
    · rintro ⟨m, n, e1, e2⟩
      exact ⟨_, by rw [α m n, e1, e2, map_neg]⟩
  have coker : ((H ℤ A false 2 × H ℤ D false 2) ⧸ LinearMap.range (leftMap ℤ A D false 2))
      ≃ₗ[ℤ] N :=
    (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp x2).symm).trans
      (sumMap ℤ A D false 2).quotKerEquivRange
  have eqN : ∀ {Q : Type} [AddCommGroup Q] (g : ℤ × ℤ →ₗ[ℤ] Q), Function.Surjective g →
      (∀ p : ℤ × ℤ, (∃ m n : ℤ, p.1 = m + n ∧ p.2 = -(m + ε * n)) ↔ g p = 0) →
      Nonempty (N ≃ₗ[ℤ] Q) := by
    intro Q _ g gs h
    obtain ⟨e⟩ := quot sum1.rangeRestrict g sum1.surjective_rangeRestrict gs
      (fun p => (ker1 p).trans (h p))
    exact ⟨(LinearEquiv.ofEq _ _ rsum.symm).trans e⟩
  -- degree two
  have δ2inj : Function.Injective δ2 := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    obtain ⟨⟨p, q⟩, rfl⟩ := (y2 m).mp hm
    rw [Subsingleton.elim p 0, Subsingleton.elim q 0]
    exact map_zero _
  have H2 : ∀ t : H ℤ (meet A D) false 2, t ∈ LinearMap.range δ2 ↔ leftMap ℤ A D false 2 t = 0 :=
    fun t => (z2 t).symm
  have zero2 : ∀ m n : ℤ, leftMap ℤ A D false 2
      (m • R.cls1 (meet A D) hR + n • S.cls1 (meet A D) hS) = 0 ↔ m + n = 0 ∧ m + ε * n = 0 := by
    intro m n
    rw [α, Prod.mk_eq_zero, neg_eq_zero, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff]
  have H0I : Nonempty (H ℤ (meet A D) false 1 ≃ₗ[ℤ] ℤ × ℤ) :=
    ⟨(LinearEquiv.ofBijective
      ((LinearMap.toSpanSingleton ℤ _ u).coprod (LinearMap.toSpanSingleton ℤ _ w)) h0).symm⟩
  refine ⟨h1, H0I, α, H0K, fun e => ?_, fun e => ?_⟩
  · obtain ⟨eN⟩ := eqN (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ) diag (fun p => by
      change _ ↔ p.1 + p.2 = 0
      rw [e]
      constructor
      · rintro ⟨m, n, a1, a2⟩; omega
      · intro h; exact ⟨p.1, 0, by omega, by omega⟩)
    refine ⟨?_, ⟨coker.trans eN⟩, ?_⟩
    · let k : ℤ →ₗ[ℤ] H ℤ (meet A D) false 2 := LinearMap.toSpanSingleton ℤ _
        (R.cls1 (meet A D) hR - S.cls1 (meet A D) hS)
      have kv : ∀ t, k t = t • R.cls1 (meet A D) hR + (-t) • S.cls1 (meet A D) hS := fun t => by
        simp only [k, LinearMap.toSpanSingleton_apply]
        module
      have kinj : Function.Injective k := by
        intro s t q
        rw [kv, kv] at q
        exact congrArg Prod.fst (h1.1 (a₁ := (s, -s)) (a₂ := (t, -t)) q)
      have eqr : LinearMap.range δ2 = LinearMap.range k := by
        ext t
        rw [H2]
        obtain ⟨⟨m, n⟩, rfl⟩ := h1.2 t
        simp only [zero2, e, one_mul, and_self]
        constructor
        · intro h
          exact ⟨m, by rw [kv, show -m = n by omega]⟩
        · rintro ⟨s, hs⟩
          rw [kv] at hs
          have := h1.1 (a₁ := (s, -s)) (a₂ := (m, n)) hs
          simp only [Prod.mk.injEq] at this
          omega
      exact ⟨(LinearEquiv.ofInjective δ2 δ2inj).trans ((LinearEquiv.ofEq _ _ eqr).trans
        (LinearEquiv.ofInjective k kinj).symm)⟩
    · obtain ⟨f⟩ := H1K
      exact ⟨f.trans (LinearEquiv.prodCongr eN (LinearEquiv.refl ℤ ℤ))⟩
  · let g : ℤ × ℤ →ₗ[ℤ] ZMod 2 :=
      (Int.castAddHom (ZMod 2)).toIntLinearMap.comp (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ)
    have gs : Function.Surjective g := by
      intro t
      obtain ⟨s, hs⟩ := ZMod.intCast_surjective t
      exact ⟨(s, 0), by simp [g, hs]⟩
    obtain ⟨eN⟩ := eqN g gs (fun p => by
      have : g p = 0 ↔ (2:ℤ) ∣ p.1 + p.2 := by
        change ((p.1 + p.2 : ℤ) : ZMod 2) = 0 ↔ _
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        rfl
      rw [this, e]
      constructor
      · rintro ⟨m, n, a1, a2⟩; omega
      · rintro ⟨c, hc⟩
        exact ⟨p.1 - c, c, by omega, by omega⟩)
    refine ⟨?_, ⟨coker.trans eN⟩, ?_⟩
    · refine ⟨fun p q => δ2inj ?_⟩
      have z : ∀ m, δ2 m = 0 := by
        intro m
        have k := (H2 (δ2 m)).mp ⟨m, rfl⟩
        obtain ⟨⟨s, t⟩, q⟩ := h1.2 (δ2 m)
        simp only at q
        rw [← q, zero2, e] at k
        have s0 : s = 0 := by omega
        have t0 : t = 0 := by omega
        rw [← q, s0, t0, zero_smul, zero_smul, add_zero]
      rw [z p, z q]
    · obtain ⟨f⟩ := H1K
      exact ⟨f.trans (LinearEquiv.prodCongr eN (LinearEquiv.refl ℤ ℤ))⟩

end Tubes

end Arche.Lessons.Sol.L8.B85
