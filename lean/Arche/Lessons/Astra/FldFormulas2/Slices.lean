import Arche.Lessons.Astra.FldFormulas2.Stages
import Arche.Lessons.Next.N3Radicals.Star

/-! A one-dimensional polynomial slice through an arbitrary coefficient vector.
It is a small perturbation of xⁿ − nx + z along finitely many loops, so it
still realizes every permutation. The prescribed vector is attained at 1/h,
possibly very far from those loops. This avoids restricting a quotient to
a line on which its denominator vanishes identically. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas2.Slices

open Set Metric Filter Topology
open scoped unitInterval
open Motion Shared FldFormulas2.Language Polynomial
open Arche.Lessons.MissingAlgebra.Parameters Arche.Lessons.Next.N3Radicals.Star

variable {n : ℕ} {a : Vec n} {h z : ℂ}

def starVec (n : ℕ) (z : ℂ) : Vec n := fun i => (fam n z).coeff (n - 1 - i)

lemma star_polynomial (hn : 2 ≤ n) (z : ℂ) : gen (starVec n z) = fam n z :=
  gen_of_monic (fam_monic hn z) (fam_natDegree hn z)

lemma star_regular (hn : 2 ≤ n) (hz : z ∈ B n) : starVec n z ∈ Regular n := by
  refine ⟨by simp, ?_⟩
  rw [star_polynomial hn, ncard_iff hn]
  exact hz

def line (a : Vec n) (h z : ℂ) : Vec n :=
  starVec n z + (h * z) • (a - starVec n z)

@[simp] lemma line_start (a : Vec n) (z : ℂ) : line a 0 z = starVec n z := by simp [line]
@[simp] lemma line_zero (a : Vec n) (h : ℂ) : line a h 0 = starVec n 0 := by simp [line]

lemma line_hit (hh : h ≠ 0) : line a h h⁻¹ = a := by
  simp [line, hh]

lemma joint (a : Vec n) : Continuous fun p : ℂ × ℂ => line a p.1 p.2 := by
  have c : Continuous (starVec n) := by
    refine continuous_pi fun i => ?_
    simp only [starVec, fam, coeff_add, coeff_C]
    split <;> fun_prop
  unfold line
  fun_prop

lemma coord (a : Vec n) (h : ℂ) (i : Fin n) : Differentiable ℂ (fun z => line a h z i) := by
  simp only [line, starVec, fam, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    coeff_add, coeff_C]
  split <;> fun_prop

def ordinary (a : Vec n) (h : ℂ) : Set ℂ := {z | line a h z ∈ Regular n}

lemma cont (a : Vec n) (h : ℂ) : Continuous (line a h) :=
  continuous_pi fun i => (coord a h i).continuous

def along (a : Vec n) (h : ℂ) : Family (ordinary a h) n :=
  ⟨fun z => ⟨line a h z, z.2⟩, ((cont a h).comp continuous_subtypeVal).subtype_mk _⟩

def base (a : Vec n) (h : ℂ) (hn : 2 ≤ n) : ordinary a h :=
  ⟨0, by change line a h 0 ∈ Regular n; rw [line_zero]; exact star_regular hn (origin hn).2⟩

lemma open_regular (a : Vec n) (h : ℂ) : IsOpen (ordinary a h) :=
  (Loops.base_open _).preimage (cont a h)

lemma small_compl (a : Vec n) (h : ℂ) (hn : 2 ≤ n) : (ordinary a h)ᶜ.Countable := by
  let d (t : ℂ) := MvPolynomial.eval (line a h t) (Loops.disc n)
  have diff (P : MvPolynomial (Fin n) ℂ) : Differentiable ℂ (fun z => MvPolynomial.eval (line a h z) P) := by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q l r => simp only [map_add]; exact l.add r
    | mul_X p i u => simp only [map_mul, MvPolynomial.eval_X]; exact u.mul (coord a h i)
  have hol : AnalyticOnNhd ℂ d univ := fun z _ => (diff _).analyticAt z
  have eq (z : ℂ) : z ∈ ordinary a h ↔ d z ≠ 0 := by
    rw [ordinary, Regular, Loops.base_eq]
    simp [d]
  have ne : d 0 ≠ 0 := (eq 0).mp (base a h hn).property
  refine (Patches.count_singles d).mono fun z hz => ?_
  refine ⟨Classical.byContradiction fun hd => hz ((eq _).mpr hd),
    (hol z trivial).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun he => ?_⟩
  exact ne (hol.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (mem_univ _) he (mem_univ _))

lemma compact_times {Y : Type} [TopologicalSpace Y] {V : Set Y} (op : IsOpen V)
    (m : ℂ × I × I → Y) (c : Continuous m) (zero : ∀ s t : I, m (0, s, t) ∈ V) :
    ∀ᶠ h : ℂ in 𝓝 0, ∀ s t : I, m (h, s, t) ∈ V := by
  have sub : ({0} : Set ℂ) ×ˢ (univ : Set (I × I)) ⊆ m ⁻¹' V := by
    rintro ⟨x,s,t⟩ ⟨hx, _⟩
    change x = 0 at hx
    subst x
    exact zero s t
  obtain ⟨G, W, o, _, z, all, e⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (op.preimage c) sub
  filter_upwards [o.eventually_mem (z (mem_singleton _))] with h hh
  intro s t
  exact e (show (h, s, t) ∈ G ×ˢ W from ⟨hh, all trivial⟩)

/-- The homotopy stays over regular coefficients uniformly in both times. -/
lemma tube (hn : 2 ≤ n) (a : Vec n) (γ : Path (origin hn) (origin hn)) :
    ∀ᶠ h : ℂ in 𝓝 0, ∀ s t : I, line a (s.val * h) (γ t) ∈ Regular n := by
  let ψ : ℂ × I × I → ℂ × ℂ := fun p => ((p.2.1.val : ℂ) * p.1, (γ p.2.2 : ℂ))
  have cp : Continuous ψ := by unfold ψ; fun_prop
  refine compact_times (V := Regular n) (Loops.base_open 1)
    (fun p => line a (ψ p).1 (ψ p).2) ((joint a).comp cp) ?_
  intro s t
  change line a (s.val * (0 : ℂ)) (γ t) ∈ Regular n
  rw [mul_zero, line_start]
  exact star_regular hn (γ t).property

lemma perturb (hn : 2 ≤ n) (a : Vec n) :
    ∃ h : ℂ, h ≠ 0 ∧ ∀ π : Equiv.Perm (Rts n),
      ∃ γ : Path (origin hn) (origin hn),
        (∀ x : Rts n, Moves n (fun t => (γ t : ℂ)) x (π x)) ∧
        ∀ s t : I, line a (s.val * h) (γ t) ∈ Regular n := by
  classical
  have card : Nat.card (Rts n) = n := (ncard_iff hn).mpr (origin hn).2
  have : Finite (Rts n) := Nat.finite_of_card_ne_zero (by omega)
  choose γ good using permutation hn
  have event : ∀ᶠ h : ℂ in 𝓝 0, ∀ π : Equiv.Perm (Rts n),
      ∀ s t : I, line a (s.val * h) (γ π t) ∈ Regular n :=
    eventually_all.mpr fun π => tube hn a (γ π)
  obtain ⟨h, e, nz⟩ := ((event.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ h : ℂ in 𝓝[≠] 0, h ≠ 0 from self_mem_nhdsWithin)).exists
  exact ⟨h, nz, fun π => ⟨γ π, good π, e π⟩⟩

lemma at_base (a : Vec n) (h : ℂ) (hn : 2 ≤ n) :
    gen (along a h (base a h hn)).1 = fam n 0 := by
  change gen (line a h 0) = _
  rw [line_zero, star_polynomial hn]

def label (a : Vec n) (h : ℂ) (hn : 2 ≤ n) : Root (along a h (base a h hn)) ≃ Rts n where
  toFun x := ⟨value x, by rw [← at_base a h hn]; exact is_root x⟩
  invFun x := Motion.root _ x (by rw [at_base]; exact x.2)
  left_inv _ := Motion.ext rfl
  right_inv _ := rfl

lemma full (hn : 2 ≤ n)
    (loops : ∀ π : Equiv.Perm (Rts n), ∃ γ : Path (origin hn) (origin hn),
      (∀ x : Rts n, Moves n (fun t => (γ t : ℂ)) x (π x)) ∧
      ∀ s t : I, line a (s.val * h) (γ t) ∈ Regular n) :
    groupAt (along a h) (base a h hn) = ⊤ := by
  refine eq_top_iff.mpr fun p _ => ?_
  let e := label a h hn
  obtain ⟨γ, moves, stay⟩ := loops (e.permCongr p)
  let b := base a h hn
  let u := along a h b
  have g0 : (γ 0 : ℂ) = 0 := congrArg Subtype.val γ.source
  have g1 : (γ 1 : ℂ) = 0 := congrArg Subtype.val γ.target
  let α : Path b b := {
    toFun t := ⟨γ t, by change line a h (γ t) ∈ Regular n; simpa using stay 1 t⟩
    continuous_toFun := by fun_prop
    source' := Subtype.ext g0
    target' := Subtype.ext g1 }
  let β : Path u u := {
    toFun t := ⟨starVec n (γ t), star_regular hn (γ t).2⟩
    continuous_toFun := by
      have c : Continuous (starVec n) := by
        have eq : starVec n = line (0 : Vec n) 0 := funext fun _ => (line_start _ _).symm
        rw [eq]; exact cont _ _
      exact (c.comp (continuous_subtypeVal.comp γ.continuous)).subtype_mk _
    source' := Subtype.ext (show starVec n (γ 0) = line a h 0 by rw [g0, line_zero])
    target' := Subtype.ext (show starVec n (γ 1) = line a h 0 by rw [g1, line_zero]) }
  have hom : β.Homotopic (α.map (along a h).continuous) := by
    refine ⟨{
      toFun := fun st => ⟨_, stay st.1 st.2⟩
      continuous_toFun := ?_
      map_zero_left := fun t => Subtype.ext ?_
      map_one_left := fun t => Subtype.ext ?_
      prop' := ?_ }⟩
    · exact ((joint a).comp (show Continuous (fun p : I × I =>
        ((p.1.val : ℂ) * h, (γ p.2 : ℂ))) by fun_prop)).subtype_mk _
    · change line a (((0 : I).val : ℂ) * h) (γ t) = starVec n (γ t)
      simp
    · change line a (((1 : I).val : ℂ) * h) (γ t) = line a h (γ t)
      simp
    · intro s t ht
      apply Subtype.ext
      change line a ((s.val : ℂ) * h) (γ t) = starVec n (γ t)
      rcases ht with ht | ht
      · rw [ht, g0, line_zero]
      · rw [mem_singleton_iff] at ht
        rw [ht, g1, line_zero]
  refine ⟨α, ?_⟩
  change move (α.map (along a h).continuous) = p
  rw [← move_same hom]
  apply Equiv.ext
  intro x
  apply Motion.ext
  obtain ⟨w, hw, hw', ht⟩ := moves (e x)
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hw'
  exact (endpoint (p := β) (x := x) w w.continuous hw (fun t => by
    change (gen (starVec n (γ t))).IsRoot (w t)
    rw [star_polynomial hn]; exact ht t)).trans hw'

/-- No prescribed neighbourhood of a coefficient vector can be evaded by
the test family. The coefficients are polynomial expressions in z. -/
theorem obstruction (hn : 5 ≤ n) (a : Vec n) :
    ∃ h : ℂ, h ≠ 0 ∧ ∀ (r : ℝ), 0 < r → ∀ f : Fn, ∀ ℓ,
      Formula (ball h⁻¹ r) f ℓ →
      ¬ ∀ z ∈ ball h⁻¹ r, (gen (line a h z)).IsRoot (f z) := by
  classical
  have two : 2 ≤ n := by omega
  obtain ⟨h, nz, loops⟩ := perturb two a
  refine ⟨h, nz, fun r hr f ℓ form sol => ?_⟩
  let b := base a h two
  let R := Root (along a h b)
  have all : groupAt (along a h) b = ⊤ := full two loops
  have trans : TransitiveAt (along a h) b := by
    intro x y
    exact ⟨⟨Equiv.swap x y, by rw [all]; trivial⟩, Equiv.swap_apply_left x y⟩
  have bot := Stages.bound (along a h) (v := line a h) (open_regular a h) (small_compl a h two)
    (fun i z _ => (coord a h i).analyticAt z) (fun _ => rfl) isOpen_ball
    (convex_ball _ _) ⟨_, mem_ball_self hr⟩ form sol b trans
  have s : Group.IsSolvable (groupAt (along a h) b) := ⟨ℓ, bot⟩
  rw [all] at s
  have card : Nat.card R = n :=
    (Nat.card_congr (label a h two)).trans ((ncard_iff two).mpr (origin two).2)
  have : Finite R := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype R := Fintype.ofFinite R
  apply Equiv.Perm.not_isSolvable R
  · rw [Cardinal.mk_fintype, ← Nat.card_eq_fintype_card, card]
    exact_mod_cast hn
  · let e : ↥(⊤ : Subgroup (Equiv.Perm R)) ≃* Equiv.Perm R := Subgroup.topEquiv
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

end Arche.Lessons.Astra.FldFormulas2.Slices
