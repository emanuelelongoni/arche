import Arche.Lessons.Astra.FldFormulas3.Shared
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.TaylorSeries

/-! # A formula with no inverse formula

The identity theorem replaces path choices by finite chains of analytic
elements. The inverse sheets form a transitive system. Above 4 there are
three simple sheets and a double point at 1, giving a transposition.
Since the degree is prime, the resulting group is the whole symmetric
group. The formula induction in Shared then rules out even a single
inverse branch given by the allowed instructions.
-/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas3.Inverse

open Arche.Lessons.Astra.FldFormulas3.Shared
open Chart Set Metric Filter Topology Equiv Polynomial

def p (z : ℂ) := 5*z - z^5

lemma p_formula (D : Set ℂ) : Formula D p :=
  ((Formula.const 5).mul .var).sub (Formula.var.pow 5)

lemma p_an (z : ℂ) : AnalyticAt ℂ p z :=
  (p_formula univ).analytic isOpen_univ z trivial

lemma p_deriv (z : ℂ) : HasDerivAt p (5 * (1 - z^4)) z := by
  convert ((hasDerivAt_id' z).const_mul (5 : ℂ)).sub (hasDerivAt_pow 5 z) using 1
  · rfl
  · norm_num
    ring

@[simp] lemma p_zero : p 0 = 0 := by norm_num [p]
@[simp] lemma p_one : p 1 = 4 := by norm_num [p]

def regular (t : ℂ) : Prop := t ^ 4 ≠ 256

lemma crit {z : ℂ} (h : z ^ 4 = 1) : p z = 4*z := by
  unfold p
  rw [show z ^ 5 = z ^ 4 * z from pow_succ _ _, h]
  ring

lemma p_reg {z : ℂ} (h : regular (p z)) : deriv p z ≠ 0 := by
  rw [(p_deriv z).deriv]
  refine mul_ne_zero (by norm_num) (sub_ne_zero.mpr ?_)
  intro e
  apply h
  rw [crit e.symm, mul_pow, ← e]
  norm_num

lemma regular_near (x : ℂ) : ∀ᶠ z in 𝓝[≠] x, regular (p z) := by
  have a : AnalyticOnNhd ℂ (fun z ↦ (p z)^4 - 256) univ :=
    fun z _ ↦ ((p_an z).fun_pow 4).fun_sub analyticAt_const
  rcases (a x trivial).eventually_eq_zero_or_eventually_ne_zero with h|h
  · have e := a.eqOn_of_preconnected_of_eventuallyEq (g := fun _ ↦ 0)
      (fun _ _ ↦ analyticAt_const) isPreconnected_univ (mem_univ x) h (mem_univ 0)
    norm_num at e
  · exact h.mono fun _ hz ↦ sub_ne_zero.mp hz

def fibre (t : ℂ) : ℂ[X] := X ^ 5 - 5 * X + C t

lemma deg_fibre (t : ℂ) : (fibre t).natDegree = 5 := by
  unfold fibre
  compute_degree!

lemma mem_fibre (t z : ℂ) : z ∈ (fibre t).rootSet ℂ ↔ p z = t := by
  have hn : fibre t ≠ 0 := fun h ↦ by have e := deg_fibre t; simp [h] at e
  rw [mem_rootSet_of_ne hn]
  simp [fibre, p]
  constructor <;> intro h <;> linear_combination -h

lemma card_fibre {t : ℂ} (ht : regular t) : Fintype.card ((fibre t).rootSet ℂ) = 5 := by
  have sep : (fibre t).Separable := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro z
    refine or_iff_not_imp_left.mpr fun h ↦ ?_
    have he := (mem_fibre t z).mp ((mem_rootSet_of_ne
      (show fibre t ≠ 0 from fun e ↦ by have h' := deg_fibre t; simp [e] at h')).mpr
        (not_not.mp h))
    have hr := p_reg (z := z) (by rwa [he])
    rw [(p_deriv z).deriv] at hr
    simp [fibre]
    intro e
    apply hr
    linear_combination -e
  rw [card_rootSet_eq_natDegree sep (IsAlgClosed.splits_domain _), deg_fibre]

def cubic : ℂ[X] := X ^ 3 + 2 * X ^ 2 + 3 * X + 4
def q (z : ℂ) := z ^ 3 + 2 * z ^ 2 + 3 * z + 4

lemma q_props {z : ℂ} (h : q z = 0) : z ≠ 1 ∧ p z = 4 ∧ z ^ 4 ≠ 1 := by
  have hn : z ≠ 1 := by intro e; norm_num [q, e] at h
  have hp : p z = 4 := by
    unfold q at h
    unfold p
    linear_combination -(z-1)^2 * h
  refine ⟨hn, hp, fun hz ↦ hn ?_⟩
  rw [crit hz] at hp
  linear_combination hp / 4

lemma three_simple :
    ∃ b : Fin 3 → ℂ, Function.Injective b ∧
      ∀ i, b i ≠ 1 ∧ p (b i) = 4 ∧ deriv p (b i) ≠ 0 := by
  have hd : cubic.natDegree = 3 := by unfold cubic; compute_degree!
  have hn : cubic ≠ 0 := fun e ↦ by simp [e] at hd
  have sep : cubic.Separable := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro z
    refine or_iff_not_imp_left.mpr fun h ↦ ?_
    have hz : q z = 0 := by simpa [cubic, q] using not_not.mp h
    have hr := (q_props hz).2.2
    simp [cubic]
    intro e
    apply hr
    unfold q at hz
    linear_combination (z-1)^2 / 5 * e + 2 * (z-1) / 5 * hz
  have hc : Fintype.card (cubic.rootSet ℂ) = 3 :=
    (card_rootSet_eq_natDegree sep (IsAlgClosed.splits_domain _)).trans hd
  let b := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i ↦ b i, Subtype.val_injective.comp b.injective, fun i ↦ ?_⟩
  have he : q (b i) = 0 := by
    simpa [q, cubic] using (mem_rootSet_of_ne hn).mp (b i).property
  obtain ⟨h1,h2,h3⟩ := q_props he
  refine ⟨h1, h2, ?_⟩
  rw [(p_deriv _).deriv]
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm h3))


/-- All five local inverse functions, in some order. -/
structure Sheet extends Chart where
  empty : ∀ i z, s i z = 0
  good : ∀ t ∈ U, regular t
  roots : ∀ t ∈ U, ∀ i, p (r i t) = t
  inj : ∀ t ∈ U, Function.Injective (fun i ↦ r i t)

namespace Sheet

variable {t x : ℂ}

def reorder (A : Sheet) (σ : Sym) : Sheet :=
  ⟨A.toChart.perm σ, A.empty, A.good, fun t ht i ↦ A.roots t ht (σ i),
    fun t ht ↦ (A.inj t ht).comp σ.injective⟩

lemma through (ht : regular t) (b : Labels → ℂ) (hb : Function.Injective b)
    (e : ∀ i, p (b i) = t) :
    ∃ A : Sheet, t ∈ A.U ∧ ∀ i, A.r i t = b i := by
  have inv (i : Labels) : ∃ f : Fn, AnalyticAt ℂ f t ∧ f t = b i ∧
      ∀ᶠ u in 𝓝 t, p (f u) = u := by
    obtain ⟨f, a, h0, h, -⟩ := inverse_germ (p_an (b i)) (p_reg (by rwa [e i]))
    rw [e i] at a h0 h
    exact ⟨f, a, h0, h⟩
  choose r ar er hr using inv
  have ha : ∀ᶠ u in 𝓝 t, ∀ i, AnalyticAt ℂ (r i) u :=
    eventually_all.mpr fun i ↦ (ar i).eventually_analyticAt
  have hi : ∀ᶠ u in 𝓝 t, Function.Injective (fun i ↦ r i u) := by
    simp only [Function.Injective, eventually_all]
    intro i j
    by_cases h : i = j
    · exact .of_forall fun _ _ ↦ h
    have ne : r i t - r j t ≠ 0 := sub_ne_zero.mpr (by rw [er i, er j]; exact hb.ne h)
    exact (((ar i).continuousAt.sub (ar j).continuousAt).eventually_ne ne).mono
      fun _ e he ↦ (e (sub_eq_zero.mpr he)).elim
  have hg : ∀ᶠ u in 𝓝 t, regular u :=
    (continuousAt_id.pow 4).eventually_ne ht
  obtain ⟨d, hd, H⟩ := Metric.eventually_nhds_iff.mp
    (hg.and (ha.and ((eventually_all.mpr hr).and hi)))
  let C : Chart := ⟨ball t d, isOpen_ball, isConnected_ball hd, r, fun _ _ ↦ 0,
    fun i _ hu ↦ (H hu).2.1 i, fun _ _ _ ↦ analyticAt_const⟩
  let A : Sheet := ⟨C, fun _ _ ↦ rfl, fun _ hu ↦ (H hu).1,
    fun _ hu ↦ (H hu).2.2.1, fun _ hu ↦ (H hu).2.2.2⟩
  exact ⟨A, mem_ball_self hd, er⟩

lemma around (ht : regular t) : ∃ A : Sheet, t ∈ A.U := by
  let b := (Fintype.equivFinOfCardEq (card_fibre ht)).symm
  obtain ⟨A, h, -⟩ := through ht (fun i ↦ b i) (Subtype.val_injective.comp b.injective)
    (fun i ↦ (mem_fibre _ _).mp (b i).property)
  exact ⟨A, h⟩

def order (A : Sheet) (ht : t ∈ A.U) : Labels ≃ (fibre t).rootSet ℂ :=
  let f : Labels → (fibre t).rootSet ℂ := fun i ↦ ⟨A.r i t, (mem_fibre _ _).mpr (A.roots t ht i)⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h ↦ A.inj t ht (congrArg Subtype.val h), by
      rw [card_fibre (A.good t ht)]; simp [Labels]⟩)

lemma contains (A : Sheet) (ht : t ∈ A.U) (hx : p x = t) : ∃ i, A.r i t = x := by
  obtain ⟨i, hi⟩ := (A.order ht).surjective ⟨x, (mem_fibre t x).mpr hx⟩
  exact ⟨i, congrArg Subtype.val hi⟩

/-- Two enumerations of a regular fibre are related by a permutation.
Agreement in the fibre gives agreement of germs by local injectivity. -/
lemma compare (A B : Sheet) (ha : t ∈ A.U) (hb : t ∈ B.U) :
    ∃ σ : Sym, Chain A.toChart (B.toChart.perm σ) ∧ ∀ i, A.r i t = B.r (σ i) t := by
  let σ : Sym := (A.order ha).trans (B.order hb).symm
  have hσ (i : Labels) : A.r i t = B.r (σ i) t :=
    congrArg Subtype.val ((B.order hb).apply_symm_apply ((A.order ha) i)).symm
  refine ⟨σ, .link ha hb ?_, hσ⟩
  have e : ∀ᶠ z in 𝓝 t, ∀ i, A.r i z = B.r (σ i) z := by
    refine eventually_all.mpr fun i ↦ branches_eq (A.ar i t ha).continuousAt
      (B.ar (σ i) t hb).continuousAt (hσ i) (p_an _) (p_reg ?_) ?_
    · rw [A.roots t ha i]; exact A.good t ha
    · filter_upwards [A.op.mem_nhds ha, B.op.mem_nhds hb] with u hu hv
      exact (A.roots u hu i).trans (B.roots u hv (σ i)).symm
  exact e.mono fun z ez ↦ ⟨ez, fun i ↦ (A.empty i z).trans (B.empty i z).symm⟩

end Sheet


/-- Track specified labels over the z-plane, with parameter t = p(z).
For transitivity we specify one label. Near a simple branch point we
specify that label and the three single-valued sheets. -/
def Reached (A : Sheet) (J : Set Labels) (w : Labels → Fn) (z : ℂ) : Prop :=
  ∃ B : Sheet, p z ∈ B.U ∧ Chain A.toChart B.toChart ∧ ∀ j ∈ J, B.r j (p z) = w j z

lemma reached_iff (A B : Sheet) (J : Set Labels) (w : Labels → Fn) {z : ℂ}
    (hb : p z ∈ B.U) :
    Reached A J w z ↔ ∃ σ : Sym, Chain A.toChart (B.toChart.perm σ) ∧
      ∀ j ∈ J, B.r (σ j) (p z) = w j z := by
  constructor
  · rintro ⟨C, hc, e, f⟩
    obtain ⟨σ, g, h⟩ := C.compare B hc hb
    exact ⟨σ, e.trans g, fun j hj ↦ (h j).symm.trans (f j hj)⟩
  · rintro ⟨σ, e, f⟩
    exact ⟨B.reorder σ, hb, e, f⟩

lemma track (A : Sheet) (J : Set Labels) (w : Labels → Fn) {D : Set ℂ}
    (ho : IsOpen D) (hc : IsPreconnected D)
    (hw : ∀ z ∈ D, ∀ j ∈ J, ContinuousAt (w j) z ∧ p (w j z) = p z)
    {x y : ℂ} (hx : x ∈ D) (hy : y ∈ D) (rx : regular (p x)) (ry : regular (p y)) :
    Reached A J w x ↔ Reached A J w y := by
  apply propagate_off ho hc (fun z ↦ regular (p z)) (Reached A J w)
    (fun z _ ↦ regular_near z) _ hx hy rx ry
  intro z hz rz
  obtain ⟨B, hb⟩ := Sheet.around rz
  have neigh : ∀ᶠ u in 𝓝 z, p u ∈ B.U := (p_an z).continuousAt.eventually (B.op.eventually_mem hb)
  have st : ∀ᶠ u in 𝓝 z, ∀ i, ∀ j ∈ J,
      B.r i (p z) = w j z ↔ B.r i (p u) = w j u := by
    refine eventually_all.mpr fun i ↦ (eventually_all_finite J.toFinite).mpr fun j hj ↦ ?_
    have hb' : ContinuousAt (B.r i ∘ p) z := (B.ar i _ hb).continuousAt.comp (p_an z).continuousAt
    have hw' := (hw z hz j hj).1
    by_cases h : B.r i (p z) = w j z
    · have h' : (B.r i ∘ p) =ᶠ[𝓝 z] w j := by
        refine branches_eq hb' hw' h (p_an _) (p_reg ?_) ?_
        · simp only [Function.comp_apply, B.roots _ hb i]; exact rz
        · filter_upwards [neigh, ho.mem_nhds hz] with u hu hu'
          exact (B.roots _ hu i).trans (hw u hu' j hj).2.symm
      exact h'.mono fun _ e ↦ ⟨fun _ ↦ e, fun _ ↦ h⟩
    · exact ((hb'.sub hw').eventually_ne (sub_ne_zero.mpr h)).mono fun _ ne ↦
        iff_of_false h (sub_ne_zero.mp ne)
  filter_upwards [neigh, st] with u hu e
  rw [reached_iff A B J w hb, reached_iff A B J w hu]
  exact ⟨fun ⟨σ, c, f⟩ ↦ ⟨σ, c, fun j hj ↦ (e _ j hj).mp (f j hj)⟩,
    fun ⟨σ, c, f⟩ ↦ ⟨σ, c, fun j hj ↦ (e _ j hj).mpr (f j hj)⟩⟩

lemma move (A : Sheet) {t : ℂ} (ht : t ∈ A.U) (i : Labels) {y : ℂ} (hy : regular (p y)) :
    ∃ B : Sheet, p y ∈ B.U ∧ Chain A.toChart B.toChart ∧ B.r i (p y) = y := by
  let x := A.r i t
  have ex : p x = t := A.roots t ht i
  have h : Reached A {i} (fun _ ↦ id) x := by
    refine ⟨A, by rwa [ex], .refl _, ?_⟩
    rintro j (rfl : j = i)
    rw [ex]; rfl
  obtain ⟨B, hb, e, f⟩ := (track A {i} (fun _ ↦ id) isOpen_univ isPreconnected_univ
    (fun _ _ _ _ ↦ ⟨continuousAt_id, rfl⟩) (mem_univ x) (mem_univ y)
    (by rw [ex]; exact A.good t ht) hy).mp h
  exact ⟨B, hb, e, f i rfl⟩

lemma transitive (A : Sheet) (i j : Labels) :
    ∃ σ ∈ A.toChart.group, σ i = j := by
  obtain ⟨t, ht⟩ := A.conn.nonempty
  have he := A.roots t ht j
  obtain ⟨B, hb, e, f⟩ := move A ht i (y := A.r j t) (by rw [he]; exact A.good t ht)
  rw [he] at hb f
  obtain ⟨σ, hσ, g⟩ := B.compare A hb ht
  exact ⟨σ, e.trans hσ, A.inj t ht ((g i).symm.trans f)⟩

lemma all_perms (A : Sheet) {τ : Sym} (he : τ ∈ A.toChart.group) (ht : τ.IsSwap) :
    A.toChart.group = ⊤ := by
  classical
  apply Equiv.Perm.subgroup_eq_top_of_swap_mem (by decide) _ he ht
  let H := A.toChart.group
  have ho : MulAction.orbit H (0 : Labels) = univ := by
    refine eq_univ_of_forall fun j ↦ ?_
    obtain ⟨σ, hσ, e⟩ := transitive A 0 j
    exact ⟨⟨σ,hσ⟩, e⟩
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H (0 : Labels)
  have heq : Fintype.card (MulAction.orbit H (0 : Labels)) = Fintype.card Labels :=
    (Fintype.card_congr (Set.equivOfEq ho)).trans (Fintype.card_congr (Equiv.Set.univ _))
  exact ⟨_, (heq ▸ h).symm⟩


/-- With y = u x and u close to 1, the other factor of p(y) - p(x)
vanishes when x⁴(1+u+u²+u³+u⁴) = 5. This produces the two nearby
points of the same regular fibre without assuming any monodromy result. -/
lemma near_pair {D : Set ℂ} (hD : D ∈ 𝓝 (1 : ℂ)) :
    ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ regular (p x) ∧ p y = p x := by
  let F : Fn := fun u ↦ 1 + u + u^2 + u^3 + u^4
  have hf : AnalyticAt ℂ F 1 := by unfold F; fun_prop
  have hn : F 1 ≠ 0 := by norm_num [F]
  have h : AnalyticAt ℂ (fun u ↦ 5 / F u) 1 := analyticAt_const.fun_div hf hn
  obtain ⟨g, ag, g1, hg⟩ :=
    inverse_over (pow_an 4 1) (pow_reg (by decide) (by norm_num)) h (by norm_num [F])
  let k : Fn := fun u ↦ u * g u
  have ak : ContinuousAt k 1 := continuousAt_id.mul ag.continuousAt
  have k1 : k 1 = 1 := by simp [k,g1]
  have around : ∀ᶠ z in 𝓝 (1 : ℂ), z ∈ D ∧ (z ≠ 1 → regular (p z)) :=
    (eventually_mem_set.mpr hD).and (eventually_nhdsWithin_iff.mp (regular_near 1))
  have gne := ag.continuousAt.eventually_ne (show g 1 ≠ 0 by rw [g1]; norm_num)
  have eg : ∀ᶠ u in 𝓝 (1 : ℂ), g u ∈ D ∧ (g u ≠ 1 → regular (p (g u))) :=
    ag.continuousAt.eventually (by rw [g1]; exact around)
  have ek : ∀ᶠ u in 𝓝 (1 : ℂ), k u ∈ D ∧ (k u ≠ 1 → regular (p (k u))) :=
    ak.eventually (by rw [k1]; exact around)
  have E := eg.and (ek.and (gne.and ((hf.continuousAt.eventually_ne hn).and hg)))
  obtain ⟨u, ⟨gx,kx,gu,fu,hu⟩, hnu⟩ :=
    ((E.filter_mono (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))).and self_mem_nhdsWithin).exists
  have ne : g u ≠ k u := by
    intro e
    exact hnu (mul_right_cancel₀ gu (show u * g u = 1 * g u by rw [one_mul]; exact e.symm))
  have eq : p (k u) = p (g u) := by
    have H := (eq_div_iff fu).mp hu
    unfold F at H
    unfold p k
    linear_combination -(u-1) * g u * H
  refine ⟨g u, gx.1, k u, kx.1, ne, ?_, eq⟩
  by_cases z : g u = 1
  · rw [← eq]; exact kx.2 (fun t ↦ ne (z.trans t.symm))
  · exact gx.2 z

def cons {n : ℕ} (a : ℂ) (b : Fin n → ℂ) : Fin (n+1) → ℂ :=
  Fin.cons (α := fun _ ↦ ℂ) a b

lemma inj_cons {n : ℕ} {a : ℂ} {b : Fin n → ℂ} (hb : Function.Injective b)
    (ha : ∀ i, a ≠ b i) : Function.Injective (cons a b) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact fun _ ↦ rfl
  · exact fun e ↦ (ha _ e).elim
  · exact fun e ↦ (ha _ e.symm).elim
  · exact fun e ↦ congrArg Fin.succ (hb e)

lemma persistent_three :
    ∃ (g : Fin 3 → Fn) (d : ℝ), 0 < d ∧ ∀ z ∈ ball (1 : ℂ) d,
      Function.Injective (fun i ↦ g i (p z)) ∧ ∀ i,
        AnalyticAt ℂ (g i) (p z) ∧ p (g i (p z)) = p z ∧ z ≠ g i (p z) := by
  obtain ⟨b, hb, e⟩ := three_simple
  have inv (i : Fin 3) : ∃ f : Fn, AnalyticAt ℂ f (p 1) ∧ f (p 1) = b i ∧
      ∀ᶠ u in 𝓝 (p 1), p (f u) = u := by
    obtain ⟨f, a, h0, h, -⟩ := inverse_germ (p_an (b i)) (e i).2.2
    rw [(e i).2.1, ← p_one] at a h0 h
    exact ⟨f,a,h0,h⟩
  choose g ag eg hg using inv
  have cg (i : Fin 3) := (ag i).continuousAt.comp (p_an 1).continuousAt
  have hi : ∀ᶠ z in 𝓝 (1 : ℂ), Function.Injective (fun i ↦ g i (p z)) := by
    simp only [Function.Injective, eventually_all]
    intro i j
    by_cases h : i = j
    · exact .of_forall fun _ _ ↦ h
    have ne : g i (p 1) - g j (p 1) ≠ 0 := sub_ne_zero.mpr (by rw [eg i, eg j]; exact hb.ne h)
    exact (((cg i).sub (cg j)).eventually_ne ne).mono fun _ e he ↦ (e (sub_eq_zero.mpr he)).elim
  have he : ∀ᶠ z in 𝓝 (1 : ℂ), ∀ i,
      AnalyticAt ℂ (g i) (p z) ∧ p (g i (p z)) = p z ∧ z ≠ g i (p z) := by
    refine eventually_all.mpr fun i ↦ ((p_an 1).continuousAt.eventually
      (ag i).eventually_analyticAt).and (((p_an 1).continuousAt.eventually (hg i)).and ?_)
    have ne : 1 - g i (p 1) ≠ 0 := sub_ne_zero.mpr (by rw [eg i]; exact (e i).1.symm)
    exact ((continuousAt_id.sub (cg i)).eventually_ne ne).mono fun _ h ↦ sub_ne_zero.mp h
  obtain ⟨d,hd,H⟩ := Metric.eventually_nhds_iff.mp (hi.and he)
  exact ⟨g,d,hd,fun _ hz ↦ H hz⟩

/-- Two points in the small disc can be joined off the exceptional fibres,
with labels 2,3,4 held to the three persistent sheets. -/
lemma transposition : ∃ A : Sheet, swap (0 : Labels) 1 ∈ A.toChart.group := by
  obtain ⟨g,d,hd,H⟩ := persistent_three
  obtain ⟨x,hx,y,hy,ne,rx,eq⟩ := near_pair (ball_mem_nhds _ hd)
  let b := cons x (cons y (fun i ↦ g i (p x)))
  have hb : Function.Injective b := by
    refine inj_cons (inj_cons (H x hx).1 ?_) ?_
    · intro i; rw [← eq]; exact ((H y hy).2 i).2.2
    · intro i
      cases i using Fin.cases with
      | zero => exact ne
      | succ i => exact ((H x hx).2 i).2.2
  have solve (j : Labels) : p (b j) = p x := by
    cases j using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => exact eq
      | succ j => exact ((H x hx).2 j).2.1
  obtain ⟨A, ha, ea⟩ := Sheet.through rx b hb solve
  let J := {j : Labels | j ≠ 1}
  let w : Labels → Fn := fun j z ↦ cons z (cons y (fun i ↦ g i (p z))) j
  have hw : ∀ z ∈ ball (1 : ℂ) d, ∀ j ∈ J, ContinuousAt (w j) z ∧ p (w j z) = p z := by
    intro z hz j hj
    cases j using Fin.cases with
    | zero => exact ⟨continuousAt_id, rfl⟩
    | succ i =>
      cases i using Fin.cases with
      | zero => exact (hj rfl).elim
      | succ j =>
        obtain ⟨a,h,-⟩ := (H z hz).2 j
        exact ⟨a.continuousAt.comp (p_an z).continuousAt, h⟩
  have h0 : Reached A J w x := ⟨A,ha,.refl _,fun i _ ↦ ea i⟩
  obtain ⟨B,hb',e,f⟩ := (track A J w isOpen_ball isPreconnected_ball hw hx hy rx
    (by rwa [eq])).mp h0
  rw [eq] at hb' f
  obtain ⟨σ,c,hσ⟩ := B.compare A hb' ha
  have nz (i : Fin 3) : i.succ.succ ≠ 1 :=
    fun e ↦ i.succ_ne_zero (Fin.succ_inj.mp e)
  have fix (i : Fin 3) : σ i.succ.succ = i.succ.succ := by
    apply A.inj (p x) ha
    dsimp only
    rw [← hσ, f _ (nz i), ea]
    change g i (p y) = g i (p x)
    rw [eq]
  have s0 : σ 0 = 1 := by
    apply A.inj (p x) ha
    dsimp only
    rw [← hσ, f _ (show (0 : Labels) ≠ 1 by decide), ea]
    rfl
  have s1 : σ 1 = 0 := by
    obtain ⟨i,hi⟩ := σ.surjective 0
    cases i using Fin.cases with
    | zero => exact (one_ne_zero (s0.symm.trans hi)).elim
    | succ i =>
      cases i using Fin.cases with
      | zero => exact hi
      | succ j => rw [fix] at hi; exact (Fin.succ_ne_zero _ hi).elim
  have hs : σ = swap 0 1 := by
    ext i
    cases i using Fin.cases with
    | zero => rw [s0, swap_apply_left]
    | succ i =>
      cases i using Fin.cases with
      | zero => rw [Fin.succ_zero_eq_one, s1, swap_apply_right]
      | succ j =>
        rw [fix, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (nz j)]
  rw [hs] at c
  exact ⟨A, e.trans c⟩


/-- In fact the obstruction applies on every nonempty open domain, to
every branch. The formula may contain arbitrary entire substitutions,
quotients, holomorphic roots and logarithms, and primitives. -/
theorem no_formula {U : Set ℂ} (o : IsOpen U) (n : U.Nonempty) {f : Fn} (h : Formula U f)
    (e : ∀ t ∈ U, p (f t) = t) : False := by
  obtain ⟨A, hA⟩ := transposition
  have full := all_perms A hA ⟨0, 1, by decide, rfl⟩
  have strong : A.toChart.Strong := by unfold Strong; rw [full]; exact le_top
  obtain ⟨a, ha⟩ := n
  have m : ∀ᶠ z in 𝓝 (f a), p z ∈ U :=
    (p_an _).continuousAt.eventually (o.eventually_mem (by rwa [e a ha]))
  obtain ⟨z, rz, hz⟩ := ((regular_near (f a)).and (m.filter_mono nhdsWithin_le_nhds)).exists
  let t := p z
  have et : p (f t) = t := e t hz
  obtain ⟨b,hb⟩ := A.conn.nonempty
  obtain ⟨B,hB,c,h0⟩ := move A hb 0 (y := f t) (by rw [et]; exact rz)
  rw [et] at hB h0
  have eq : B.r 0 =ᶠ[𝓝 t] f := by
    refine branches_eq (B.ar 0 t hB).continuousAt (h.analytic o t hz).continuousAt
      h0 (p_an _) (p_reg ?_) ?_
    · rw [B.roots t hB 0]; exact rz
    · filter_upwards [B.op.mem_nhds hB, o.mem_nhds hz] with u hu hu'
      exact (B.roots u hu 0).trans (e u hu').symm
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp
    ((B.op.eventually_mem hB).and ((o.eventually_mem hz).and eq))
  let C := B.toChart.cut (V := ball t r) isOpen_ball (isConnected_ball hr)
    (fun _ hu ↦ (hsub hu).1)
  have hc : C.Strong := (strong.transfer c).cut _ _ _
  obtain ⟨af, hs⟩ := h.preserves C (fun _ hu ↦ (hsub hu).2.1) hc
  let σ : Sym := swap 0 1 * swap 1 2
  have even : σ ∈ alternatingGroup Labels := by
    rw [Perm.mem_alternatingGroup]
    unfold σ
    rw [map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]
    simp
  have he : B.r (σ 0) t = f t :=
    (hs.run even).eq 0 0 (fun _ hu ↦ (hsub hu).2.2) (mem_ball_self hr)
  exact (by decide : σ 0 ≠ 0) (B.inj t hB (he.trans h0.symm))


/-- Four critical points, with four different critical values. -/
lemma critical_values : ∃ c : Fin 4 → ℂ,
    (∀ z, deriv p z = 0 ↔ ∃ i, c i = z) ∧ Function.Injective (p ∘ c) := by
  let Q : ℂ[X] := X ^ 4 - 1
  have hd : Q.natDegree = 4 := by unfold Q; compute_degree!
  have hn : Q ≠ 0 := fun h ↦ by simp [h] at hd
  have sep : Q.Separable := X_pow_sub_one_separable_iff.mpr (by norm_num)
  have hc : Fintype.card (Q.rootSet ℂ) = 4 :=
    (card_rootSet_eq_natDegree sep (IsAlgClosed.splits_domain _)).trans hd
  let b := (Fintype.equivFinOfCardEq hc).symm
  have iff (z : ℂ) : z ∈ Q.rootSet ℂ ↔ z^4 = 1 := by
    rw [mem_rootSet_of_ne hn]; simp [Q, sub_eq_zero]
  have e (i : Fin 4) := (iff _).mp (b i).property
  refine ⟨fun i ↦ b i, ?_, ?_⟩
  · intro z
    rw [(p_deriv z).deriv, mul_eq_zero, sub_eq_zero, or_iff_right (by norm_num : (5:ℂ) ≠ 0)]
    constructor
    · intro h
      obtain ⟨i,hi⟩ := b.surjective ⟨z, (iff z).mpr h.symm⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    · rintro ⟨i,rfl⟩; exact (e i).symm
  · intro i j h
    change p (b i) = p (b j) at h
    rw [crit (e i), crit (e j)] at h
    exact b.injective (Subtype.ext (mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0) h))

/-- Each approximation uses rational arithmetic and powers of the input. -/
def approx (t : ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => (t + approx t n ^ 5) / 5

lemma error_bound {t z : ℂ} (ht : ‖t‖ ≤ 1) (hz : ‖z‖ ≤ 1/2) (he : p z = t) (n : ℕ) :
    ‖approx t n - z‖ ≤ (1/16 : ℝ)^n := by
  have aux (m : ℕ) : ‖approx t m‖ ≤ 1/2 ∧ ‖approx t m - z‖ ≤ (1/16 : ℝ)^m := by
    induction m with
    | zero =>
      simp only [approx, norm_zero, zero_sub, norm_neg, pow_zero]
      constructor <;> linarith
    | succ m ih =>
      let a := approx t m
      have ha : ‖a‖ ≤ 1/2 := ih.1
      constructor
      · change ‖(t + a ^ 5) / 5‖ ≤ 1/2
        rw [norm_div, Complex.norm_ofNat]
        have h1 : ‖a ^ 5‖ ≤ (1/2 : ℝ)^5 := by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ha _
        linarith [norm_add_le t (a ^ 5)]
      · have hb : ∀ u ∈ closedBall (0 : ℂ) (1/2),
            ‖deriv (fun w : ℂ ↦ w ^ 5) u‖ ≤ 5/16 := by
          intro u hu
          rw [(hasDerivAt_pow 5 u).deriv, norm_mul, norm_pow]
          have hu' : ‖u‖ ≤ 1/2 := by simpa [mem_closedBall] using hu
          have H := pow_le_pow_left₀ (norm_nonneg u) hu' 4
          norm_num at H ⊢
          linarith
        have h2 : ‖a ^ 5 - z ^ 5‖ ≤ 5/16 * ‖a-z‖ :=
          (convex_closedBall (0 : ℂ) (1/2)).norm_image_sub_le_of_norm_deriv_le
            (fun u _ ↦ (hasDerivAt_pow 5 u).differentiableAt) hb
            (by simpa [mem_closedBall] using hz) (by simpa [mem_closedBall] using ha)
        have h3 : approx t (m+1) - z = (a ^ 5 - z ^ 5)/5 := by
          change (t + a ^ 5) / 5 - z = _
          unfold p at he
          linear_combination -he / 5
        rw [h3, norm_div, Complex.norm_ofNat, pow_succ (1/16 : ℝ) m]
        have h4 : ‖a-z‖ ≤ (1/16 : ℝ)^m := ih.2
        linarith
  exact (aux n).2

def InverseNearZero (r : Fn) (d : ℝ) : Prop :=
  0 < d ∧ AnalyticOnNhd ℂ r (ball 0 d) ∧ r 0 = 0 ∧
  (∀ᶠ z in 𝓝 0, r (p z) = z) ∧
  (∀ t ∈ ball (0 : ℂ) d, p (r t) = t ∧
    5 * (1 - (r t)^4) * deriv r t = 1 ∧
    HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • t ^ n • iteratedDeriv n r 0) (r t) ∧
    ∀ n : ℕ, ‖approx t n - r t‖ ≤ (1/16 : ℝ)^n) ∧
  (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ t ∈ ball (0 : ℂ) d, ‖approx t n - r t‖ < ε) ∧
  ∀ c : ℂ, ∀ a : ℝ, 0 < a → ball c a ⊆ ball (0 : ℂ) d → ¬ Formula (ball c a) r

lemma deriv_zero : deriv p 0 = 5 := by rw [(p_deriv 0).deriv]; norm_num

lemma inverse_exists : ∃ (r : Fn) (d : ℝ), InverseNearZero r d := by
  obtain ⟨r,ar,h0,hr,hl⟩ := inverse_germ (p_an 0) (by rw [deriv_zero]; norm_num)
  rw [p_zero] at ar h0 hr
  have small : ∀ᶠ t in 𝓝 (0 : ℂ), ‖r t‖ < 1/2 :=
    ar.continuousAt.norm.eventually (gt_mem_nhds (by norm_num [h0]))
  have small' : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t‖ < 1 :=
    continuousAt_id.norm.eventually (gt_mem_nhds (by simp))
  obtain ⟨d,hd,H⟩ := Metric.eventually_nhds_iff.mp
    (ar.eventually_analyticAt.and (hr.and (small.and small')))
  have an : AnalyticOnNhd ℂ r (ball 0 d) := fun _ ht ↦ (H ht).1
  have bd (t : ℂ) (ht : t ∈ ball (0 : ℂ) d) :=
    error_bound (H ht).2.2.2.le (H ht).2.2.1.le (H ht).2.1
  refine ⟨r,d,hd,an,h0,hl,?_,?_,?_⟩
  · intro t ht
    refine ⟨(H ht).2.1, ?_, ?_, bd t ht⟩
    · have h1 := (p_deriv (r t)).comp t (an t ht).differentiableAt.hasDerivAt
      have h2 : p ∘ r =ᶠ[𝓝 t] id :=
        (isOpen_ball.eventually_mem ht).mono fun _ hu ↦ (H hu).2.1
      exact h1.unique ((hasDerivAt_id t).congr_of_eventuallyEq h2)
    · simpa only [sub_zero] using Complex.hasSum_taylorSeries_on_ball an.differentiableOn ht
  · intro ε hε
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/16 : ℝ) < 1)
    exact ⟨n,fun t ht ↦ lt_of_le_of_lt (bd t ht n) hn⟩
  · intro c a ha sub f
    exact no_formula isOpen_ball ⟨c,mem_ball_self ha⟩ f (fun _ ht ↦ (H (sub ht)).2.1)


/-! ## The positive comparisons

When substituting into a primitive the chain rule needs a derivative
of the inner formula. Holomorphic roots can vanish at the centre, so we
prove differentiability by formulas on a punctured neighbourhood first.
Every sufficiently close point distinct from the centre then has an
ordinary open disc on which all the instructions work. -/

lemma formula_deriv {U : Set ℂ} (o : IsOpen U) {x : ℂ} (hx : x ∈ U) {f : Fn}
    (h : Formula U f) :
    ∃ S ∈ 𝓝[≠] x, S ⊆ U ∧ Formula S (deriv f) := by
  have m : U ∈ 𝓝[≠] x := mem_nhdsWithin_of_mem_nhds (o.mem_nhds hx)
  have D {g : Fn} (h : Formula U g) {z : ℂ} (hz : z ∈ U) :=
    (h.analytic o z hz).differentiableAt.hasDerivAt
  induction h with
  | const c =>
    exact ⟨U, m, Subset.rfl, (Formula.const 0).congr fun z _ ↦ (hasDerivAt_const z c).deriv.symm⟩
  | var =>
    exact ⟨U, m, Subset.rfl, (Formula.const 1).congr fun z _ ↦ (hasDerivAt_id z).deriv.symm⟩
  | add h g i j =>
    obtain ⟨S,hs,s,d⟩ := i
    obtain ⟨T,ht,_,b⟩ := j
    exact ⟨S ∩ T, inter_mem hs ht, inter_subset_left.trans s,
      ((d.mono inter_subset_left).add (b.mono inter_subset_right)).congr fun _ hz ↦
        ((D h (s hz.1)).fun_add (D g (s hz.1))).deriv.symm⟩
  | sub h g i j =>
    obtain ⟨S,hs,s,d⟩ := i
    obtain ⟨T,ht,_,b⟩ := j
    exact ⟨S ∩ T, inter_mem hs ht, inter_subset_left.trans s,
      ((d.mono inter_subset_left).sub (b.mono inter_subset_right)).congr fun _ hz ↦
        ((D h (s hz.1)).fun_sub (D g (s hz.1))).deriv.symm⟩
  | mul h g i j =>
    obtain ⟨S,hs,s,d⟩ := i
    obtain ⟨T,ht,_,b⟩ := j
    have sub : S ∩ T ⊆ U := inter_subset_left.trans s
    exact ⟨S ∩ T, inter_mem hs ht, sub,
      (((d.mono inter_subset_left).mul (g.mono sub)).add
        ((h.mono sub).mul (b.mono inter_subset_right))).congr fun _ hz ↦
          ((D h (sub hz)).fun_mul (D g (sub hz))).deriv.symm⟩
  | div h g e i j =>
    obtain ⟨S,hs,s,d⟩ := i
    obtain ⟨T,ht,_,b⟩ := j
    have sub : S ∩ T ⊆ U := inter_subset_left.trans s
    have num := ((d.mono inter_subset_left).mul (g.mono sub)).sub
        ((h.mono sub).mul (b.mono inter_subset_right))
    exact ⟨S ∩ T, inter_mem hs ht, sub,
      (num.div ((g.mono sub).pow 2) (fun z hz ↦ pow_ne_zero _ (e z (sub hz)))).congr
        fun z hz ↦ ((D h (sub hz)).fun_div (D g (sub hz)) (e z (sub hz))).deriv.symm⟩
  | entire q a h i =>
    obtain ⟨S,hs,s,d⟩ := i
    exact ⟨S, hs, s, ((Formula.entire (deriv q) (fun z ↦ (a z).deriv) (h.mono s)).mul d).congr
      fun z hz ↦ ((a _).differentiableAt.hasDerivAt.comp z (D h (s hz))).deriv.symm⟩
  | @root u v n hn h a e i =>
    rcases (a x hx).eventually_eq_zero_or_eventually_ne_zero with he|he
    · have eq : deriv v =ᶠ[𝓝 x] deriv (fun _ : ℂ ↦ (0:ℂ)) := EventuallyEq.deriv he
      refine ⟨{z | deriv v z = 0} ∩ U, inter_mem ?_ m, inter_subset_right, ?_⟩
      · exact mem_nhdsWithin_of_mem_nhds (eq.mono fun z ez ↦ ez.trans (hasDerivAt_const z _).deriv)
      · exact (Formula.const 0).congr fun _ hz ↦ Eq.symm hz.1
    obtain ⟨S,hs,s,d⟩ := i
    let T := S ∩ {z | v z ≠ 0}
    have sub : T ⊆ U := inter_subset_left.trans s
    have fv := (Formula.root n hn h a e).mono sub
    have nonzero (z) (hz : z ∈ T) : (n : ℂ) * v z ^ (n-1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hz.2)
    refine ⟨T, inter_mem hs he, sub,
      ((d.mono inter_subset_left).div ((Formula.const n).mul (fv.pow (n-1))) nonzero).congr ?_⟩
    intro z hz
    have hb : (fun t ↦ v t ^ n) =ᶠ[𝓝 z] u := (o.eventually_mem (sub hz)).mono e
    have hd := ((a z (sub hz)).differentiableAt.hasDerivAt.fun_pow n).congr_of_eventuallyEq hb.symm
    exact (div_eq_iff (nonzero z hz)).mpr (hd.deriv.trans (mul_comm _ _))
  | @log u v h a e i =>
    obtain ⟨S,hs,s,d⟩ := i
    have hn (z) (hz : z ∈ S) : u z ≠ 0 := by rw [← e z (s hz)]; exact Complex.exp_ne_zero _
    refine ⟨S,hs,s,(d.div (h.mono s) hn).congr ?_⟩
    intro z hz
    have hb : (fun t ↦ Complex.exp (v t)) =ᶠ[𝓝 z] u := (o.eventually_mem (s hz)).mono e
    have hd := ((a z (s hz)).differentiableAt.hasDerivAt.cexp).congr_of_eventuallyEq hb.symm
    apply (div_eq_iff (hn z hz)).mpr
    rw [hd.deriv, e z (s hz), mul_comm]
  | integral h _ e _ => exact ⟨U, m, Subset.rfl, h.congr fun z hz ↦ (e z hz).deriv.symm⟩
  | congr _ e i =>
    obtain ⟨S,hs,s,d⟩ := i
    exact ⟨S,hs,s,d.congr fun z hz ↦
      EventuallyEq.deriv_eq ((o.eventually_mem (s hz)).mono fun _ ht ↦ e ht)⟩

lemma substitute {U V : Set ℂ} (o : IsOpen V) {f g : Fn} (f0 : Formula U f)
    (g0 : Formula V g) (g1 : Formula V (deriv g)) (h : MapsTo g V U) :
    Formula V (f ∘ g) := by
  have a := g0.analytic o
  induction f0 with
  | const c => exact .const c
  | var => exact g0
  | add _ _ i j => exact .add i j
  | sub _ _ i j => exact .sub i j
  | mul _ _ i j => exact .mul i j
  | div _ _ e i j => exact .div i j fun _ hz ↦ e _ (h hz)
  | entire q aq _ i => exact .entire q aq i
  | root m hm _ b e i =>
    exact .root m hm i (fun z hz ↦ (b _ (h hz)).comp (a z hz)) fun _ hz ↦ e _ (h hz)
  | log _ b e i => exact .log i (fun z hz ↦ (b _ (h hz)).comp (a z hz)) fun _ hz ↦ e _ (h hz)
  | integral _ b e i =>
    exact .integral (i.mul g1) (fun z hz ↦ (b _ (h hz)).comp (a z hz)) fun z hz ↦ (e _ (h hz)).comp z (a z hz).differentiableAt.hasDerivAt
  | congr _ e i => exact .congr i fun _ hz ↦ e (h hz)

/-- For compatible inverse branches r of u and s of v, their composite
s ∘ r solves the inverse equation. Every neighbourhood of each point
contains discs of definition of a formula for it. -/
def CompositeInverses : Prop :=
  ∀ (u v r s : Fn) (U V : Set ℂ), IsOpen U → Formula U r → Formula V s →
    MapsTo r U V → (∀ t ∈ U, u (r t) = t) → (∀ z ∈ V, v (s z) = z) →
    (∀ t ∈ U, (u ∘ v) ((s ∘ r) t) = t) ∧
    ∀ x ∈ U, ∀ᶠ y in 𝓝[≠] x, ∃ d : ℝ, 0 < d ∧ ball y d ⊆ U ∧ Formula (ball y d) (s ∘ r)

lemma composite : CompositeInverses := by
  intro u v r s U V o hr hs hv er es
  constructor
  · intro t ht; simp only [Function.comp_apply, es _ (hv ht), er t ht]
  intro x hx
  obtain ⟨S,m,sub,dr⟩ := formula_deriv o hx hr
  obtain ⟨d,hd,h⟩ := Metric.mem_nhdsWithin_iff.mp m
  have op := (isOpen_ball (x := x) (ε := d)).inter (isOpen_compl_singleton (x := x))
  have b : ball x d ∩ {x}ᶜ ∈ 𝓝[≠] x := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hd)) self_mem_nhdsWithin
  filter_upwards [b] with y hy
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hy)
  have hU := ha'.trans (h.trans sub)
  exact ⟨a,ha,hU,substitute isOpen_ball hs (hr.mono hU) (dr.mono (ha'.trans h)) (hv.mono_left hU)⟩


/-- The elementary local inverse examples. -/
def InvertibleByFormula (u : Fn) (x : ℂ) : Prop :=
  ∃ (d : ℝ) (r : Fn), 0 < d ∧ Formula (ball (u x) d) r ∧ r (u x) = x ∧
    (∀ t ∈ ball (u x) d, u (r t) = t) ∧ ∀ᶠ z in 𝓝 x, r (u z) = z

lemma invert_by {u : Fn} {x : ℂ} (a : AnalyticAt ℂ u x) (h : deriv u x ≠ 0)
    (f : ∀ (D : Set ℂ) (r : Fn), AnalyticOnNhd ℂ r D → (∀ t ∈ D, u (r t) = t) → Formula D r) :
    InvertibleByFormula u x := by
  obtain ⟨r,ar,e,g,k⟩ := inverse_germ a h
  obtain ⟨d,hd,b⟩ := Metric.eventually_nhds_iff.mp (ar.eventually_analyticAt.and g)
  exact ⟨d,r,hd,f _ _ (fun _ hz ↦ (b hz).1) (fun _ hz ↦ (b hz).2),e,fun _ hz ↦ (b hz).2,k⟩

lemma power_inverse (n : ℕ) (hn : 0 < n) (x : ℂ) (h : deriv (fun z : ℂ ↦ z ^ n) x ≠ 0) :
    InvertibleByFormula (fun z ↦ z ^ n) x :=
  invert_by (pow_an n x) h (fun _ _ a e ↦ .root n hn .var a e)

lemma exp_inverse (x : ℂ) : InvertibleByFormula Complex.exp x :=
  invert_by (exp_an x) (exp_reg x) (fun _ _ a e ↦ .log .var a e)

lemma sin_inverse (x : ℂ) (h : Complex.cos x ≠ 0) : InvertibleByFormula Complex.sin x := by
  apply invert_by (Complex.differentiable_sin.analyticAt x) (by rwa [Complex.deriv_sin])
  intro D r a e
  have c : Formula D (Complex.cos ∘ r) := by
    refine .root 2 (by decide) ((Formula.const 1).sub (Formula.var.pow 2))
      (fun z hz ↦ (Complex.differentiable_cos.analyticAt _).comp (a z hz)) ?_
    intro z hz
    change Complex.cos (r z) ^ 2 = 1 - z^2
    have H := Complex.cos_sq_add_sin_sq (r z)
    rw [e z hz] at H
    linear_combination H
  have L : Formula D (fun z ↦ r z * Complex.I) := by
    refine .log (c.add (Formula.var.mul (Formula.const Complex.I)))
      (fun z hz ↦ (a z hz).fun_mul analyticAt_const) ?_
    intro z hz
    rw [Complex.exp_mul_I, e z hz]; rfl
  exact (L.div (Formula.const Complex.I) (fun _ _ ↦ Complex.I_ne_zero)).congr
    fun _ _ ↦ mul_div_cancel_right₀ _ Complex.I_ne_zero

lemma fifth_formula :
    ∃ (d : ℝ) (r : Fn), 0 < d ∧ Formula (ball 1 d) r ∧
      ∀ t ∈ ball (1 : ℂ) d, (r t)^5 - t = 0 := by
  obtain ⟨d,r,hd,h,_,e,_⟩ := power_inverse 5 (by decide) 1
    (pow_reg (by decide) (by norm_num))
  simp only [one_pow] at h e
  exact ⟨d,r,hd,h,fun t ht ↦ sub_eq_zero.mpr (e t ht)⟩

def cheb (z : ℂ) := 16*z^5 - 20*z^3 + 5*z

lemma cheb_eval {t b v : ℂ} (hb : b^2 = t^2-1) (hv : v^5 = t+b) (hn : v ≠ 0) :
    cheb ((v + 1/v)/2) = t := by
  have h : (t+b)*(t-b) = 1 := by linear_combination -hb
  have h' : 1/v^5 = t-b := by rw [div_eq_iff (pow_ne_zero _ hn), hv, mul_comm, h]
  calc
    cheb ((v + 1/v)/2) = (v^5 + 1/v^5)/2 := by
      unfold cheb
      field_simp
      ring
    _ = t := by rw [h', hv]; ring

/-- The other quintic has the explicit square-root, fifth-root formula
on a neighbourhood of every t for which t² ≠ 1. -/
lemma cheb_formula (t : ℂ) (hn : t^2 ≠ 1) :
    ∃ (d : ℝ) (r : Fn), 0 < d ∧ Formula (ball t d) r ∧ ∀ z ∈ ball t d, cheb (r z) = z := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (t^2-1) (by decide : 0 < 2)
  have ab : AnalyticAt ℂ (fun z : ℂ ↦ z^2-1) t := (pow_an _ _).fun_sub analyticAt_const
  obtain ⟨g,ag,g0,eg⟩ := inverse_over (pow_an 2 b)
    (pow_reg (by decide) (by rw [hb]; exact sub_ne_zero.mpr hn)) ab hb
  have hw : t + g t ≠ 0 := by
    have h : (t+b)*(t-b) = 1 := by linear_combination -hb
    rw [g0]
    intro e
    rw [e, zero_mul] at h
    exact zero_ne_one h
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (t+g t) (by decide : 0 < 5)
  have ac : AnalyticAt ℂ (fun z ↦ z + g z) t := analyticAt_id.fun_add ag
  obtain ⟨v,av,v0,ev⟩ := inverse_over (pow_an 5 c)
    (pow_reg (by decide) (by rw [hc]; exact hw)) ac hc
  have nv : v t ≠ 0 := fun h ↦ hw (by rw [← hc, ← v0, h]; norm_num)
  obtain ⟨d,hd,H⟩ := Metric.eventually_nhds_iff.mp (ag.eventually_analyticAt.and
    (av.eventually_analyticAt.and (eg.and (ev.and (av.continuousAt.eventually_ne nv)))))
  have G : Formula (ball t d) g := .root 2 (by decide) ((Formula.var.pow 2).sub (.const 1))
    (fun _ hz ↦ (H hz).1) (fun _ hz ↦ (H hz).2.2.1)
  have V : Formula (ball t d) v := .root 5 (by decide) (Formula.var.add G)
    (fun _ hz ↦ (H hz).2.1) (fun _ hz ↦ (H hz).2.2.2.1)
  refine ⟨d,fun z ↦ (v z + 1/v z)/2,hd,
    (V.add ((Formula.const 1).div V (fun _ hz ↦ (H hz).2.2.2.2))).div
      (.const 2) (fun _ _ ↦ by norm_num), ?_⟩
  intro z hz
  exact cheb_eval (H hz).2.2.1 (H hz).2.2.2.1 (H hz).2.2.2.2


/-- The witness and its comparisons. The negative assertion quantifies
over all nonempty open domains, including all smaller discs. -/
theorem false_inverse :
    (5 * X - X^5 : ℂ[X]).natDegree = 5 ∧
    (∀ D : Set ℂ, Formula D p) ∧ (∃ x y, p x ≠ p y) ∧
    deriv p 0 = 5 ∧ (∀ᶠ z in 𝓝 0, deriv p z ≠ 0) ∧
    (∃ c : Fin 4 → ℂ, (∀ z, deriv p z = 0 ↔ ∃ i, c i = z) ∧ Function.Injective (p ∘ c)) ∧
    (∃ r d, InverseNearZero r d) ∧
    (∀ U : Set ℂ, IsOpen U → U.Nonempty → ∀ r : Fn, Formula U r →
      ¬ ∀ t ∈ U, 5*r t - (r t)^5 = t) ∧
    (∀ n : ℕ, 0 < n → ∀ x : ℂ, deriv (fun z : ℂ ↦ z ^ n) x ≠ 0 →
      InvertibleByFormula (fun z ↦ z ^ n) x) ∧
    (∀ x, InvertibleByFormula Complex.exp x) ∧
    (∀ x, Complex.cos x ≠ 0 → InvertibleByFormula Complex.sin x) ∧
    CompositeInverses ∧
    (∀ t : ℂ, (X^5 - C t).natDegree = 5) ∧
    (∃ (d : ℝ) (r : Fn), 0 < d ∧ Formula (ball 1 d) r ∧
      ∀ t ∈ ball (1 : ℂ) d, (r t)^5 - t = 0) ∧
    (16*X^5 - 20*X^3 + 5*X : ℂ[X]).natDegree = 5 ∧
    ∀ t : ℂ, t^2 ≠ 1 → ∃ (d : ℝ) (r : Fn), 0 < d ∧ Formula (ball t d) r ∧
      ∀ z ∈ ball t d, cheb (r z) = z := by
  refine ⟨?_, p_formula, ⟨0, 1, by norm_num⟩, deriv_zero,
    (p_an 0).deriv.continuousAt.eventually_ne (by rw [deriv_zero]; norm_num),
    critical_values, inverse_exists, fun _ o n _ h e ↦ no_formula o n h e,
    power_inverse, exp_inverse, sin_inverse, composite, fun t ↦ natDegree_X_pow_sub_C t,
    fifth_formula, ?_, cheb_formula⟩
  · compute_degree!
  · compute_degree!

end Arche.Lessons.Astra.FldFormulas3.Inverse
