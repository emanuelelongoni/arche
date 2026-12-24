import Arche.Lessons.GeoBlowUps.Orders

/-! Curves that differ by a unit and a change of coordinates, and repeated blow-ups. -/

open Filter Topology
namespace Arche.Lessons.GeoBlowUps.Similar
open Shared Points Orders
noncomputable section
variable {F G H : ℂ × ℂ → ℂ} {m : ℕ}

/-- Near `0`, `F` is a unit times `G` in other coordinates. -/
def Sim (F G : ℂ × ℂ → ℂ) : Prop := ∃ (φ ψ : ℂ × ℂ → ℂ × ℂ) (u : ℂ × ℂ → ℂ), Change φ ψ ∧
  AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ z in 𝓝 0, F z = u z * G (φ z)

lemma change_id : Change id id := ⟨analyticAt_id, analyticAt_id, rfl, by simp, by simp⟩

lemma Change.tendsto {φ ψ : ℂ × ℂ → ℂ × ℂ} (h : Change φ ψ) : Tendsto φ (𝓝 0) (𝓝 0) := by
  have := h.an.continuousAt.tendsto; rwa [h.zero] at this

lemma Sim.unit {u : ℂ × ℂ → ℂ} (au : AnalyticAt ℂ u 0) (u0 : u 0 ≠ 0) (e : ∀ᶠ z in 𝓝 0, F z = u z * G z) :
    Sim F G := ⟨id, id, u, change_id, au, u0, e⟩

lemma Sim.of_eq (e : F =ᶠ[𝓝 0] G) : Sim F G :=
  .unit (u := fun _ => 1) analyticAt_const one_ne_zero (e.mono fun z h => by rw [h, one_mul])

lemma Sim.change {φ ψ : ℂ × ℂ → ℂ × ℂ} (h : Change φ ψ) (e : ∀ᶠ z in 𝓝 0, F z = G (φ z)) : Sim F G :=
  ⟨φ, ψ, fun _ => 1, h, analyticAt_const, one_ne_zero, by simpa using e⟩

lemma Sim.trans (h : Sim F G) (h' : Sim G H) : Sim F H := by
  obtain ⟨φ, ψ, u, c, au, u0, e⟩ := h
  obtain ⟨φ', ψ', u', c', au', u0', e'⟩ := h'
  refine ⟨φ' ∘ φ, ψ ∘ ψ', fun z => u z * u' (φ z), ⟨c'.an.comp_of_eq c.an c.zero,
    c.an'.comp_of_eq c'.an' c'.zero', by simp [c.zero, c'.zero], ?_, ?_⟩,
    au.fun_mul (au'.comp_of_eq c.an c.zero), mul_ne_zero u0 (by rwa [c.zero]), ?_⟩
  · filter_upwards [c.left, (Change.tendsto c).eventually c'.left] with z h1 h2
    simp only [Function.comp_apply]; rw [h2, h1]
  · filter_upwards [c'.right, (Change.tendsto c'.symm).eventually c.right] with z h1 h2
    simp only [Function.comp_apply]; rw [h2, h1]
  · filter_upwards [e, (Change.tendsto c).eventually e'] with z h1 h2
    rw [h1, h2, mul_assoc]; rfl

lemma Sim.analytic (h : Sim F G) (aG : AnalyticAt ℂ G 0) : AnalyticAt ℂ F 0 := by
  obtain ⟨φ, ψ, u, c, au, -, e⟩ := h
  exact (au.fun_mul (aG.comp_of_eq c.an c.zero)).congr (e.mono fun _ h => h.symm)

/-- The order is the same. -/
lemma Sim.order (h : Sim F G) (aG : AnalyticAt ℂ G 0) (k : ℕ) : HasOrder F 0 k ↔ HasOrder G 0 k := by
  have aF := h.analytic aG
  obtain ⟨φ, ψ, u, c, au, u0, e⟩ := h
  exact order_transfer aF aG c.an c.an' c.zero c.zero' c.right au u0 e k

/-- A square factor of `G` gives one of `F`. -/
lemma Sim.reduced (h : Sim F G) (r : Reduced F) : Reduced G := by
  obtain ⟨φ, ψ, u, c, au, u0, e⟩ := h
  rintro ⟨A, B, aA, aB, A0, eG⟩
  refine r ⟨A ∘ φ, fun z => u z * B (φ z), aA.comp_of_eq c.an c.zero,
    au.fun_mul (aB.comp_of_eq c.an c.zero), by simp [c.zero, A0], ?_⟩
  filter_upwards [e, (Change.tendsto c).eventually eG] with z h1 h2
  rw [h1, h2]; simp only [Function.comp_apply]; ring

lemma shift_an (b : ℂ × ℂ) : AnalyticAt ℂ (fun w : ℂ × ℂ => b + w) 0 := analyticAt_const.fun_add analyticAt_id

lemma shift_t (b : ℂ × ℂ) : Tendsto (fun w : ℂ × ℂ => b + w) (𝓝 0) (𝓝 b) := by
  have : Continuous fun w : ℂ × ℂ => b + w := by fun_prop
  simpa using this.tendsto 0

lemma next_analytic (o : HasOrder F 0 m) (e : Pt) : AnalyticAt ℂ (next F m e) 0 :=
  (chart_analytic o e).comp_of_eq (shift_an _) (by simp)

lemma next_form (e : Pt) (k : ℕ) (z : ℂ × ℂ) : form (next F m e) 0 k z = form (chart F m e) (base e) k z := by
  simp only [form, next, zero_add]

lemma next_order (o : HasOrder F 0 m) (e : Pt) (k : ℕ) :
    HasOrder (next F m e) 0 k ↔ HasOrder (chart F m e) (base e) k := by
  constructor
  · intro h
    exact ⟨chart_analytic o e, fun i hi z => by rw [← next_form]; exact h.low i hi z,
      by obtain ⟨z, hz⟩ := h.top; exact ⟨z, by rwa [← next_form]⟩⟩
  · intro h
    exact ⟨next_analytic o e, fun i hi z => by rw [next_form]; exact h.low i hi z,
      by obtain ⟨z, hz⟩ := h.top; exact ⟨z, by rwa [next_form]⟩⟩

lemma par_an (e : Pt) (w : ℂ × ℂ) : AnalyticAt ℂ (fun w => (par e w).1) w := by
  cases e with
  | some c => exact analyticAt_fst.prod (analyticAt_fst.fun_mul analyticAt_snd)
  | none => exact (analyticAt_fst.fun_mul analyticAt_snd).prod analyticAt_fst

/-- The curves over `0` correspond to each other after a blow-up. -/
lemma Sim.next (h : Sim F G) (oG : HasOrder G 0 m) (e : Pt) :
    ∃ e', Sim (Points.next F m e) (Points.next G m e') := by
  have oF := (h.order oG.an m).mpr oG
  obtain ⟨φ, ψ, u, c, au, u0, eF⟩ := h
  obtain ⟨e', -, ⟨g, v, ag, g0, av, v0, rel, k, ak, k0, kg, gk⟩, -⟩ := strict_corresponds c oG e
  have oC := order_comp c oG
  have p0 : (par e (base e)).1 = 0 := by rw [par_base]
  have aup : AnalyticAt ℂ (fun w => u (par e w).1) (base e) := au.comp_of_eq (par_an e _) p0
  have tp : Tendsto (fun w => (par e w).1) (𝓝 (base e)) (𝓝 0) := by
    have := (par_an e (base e)).continuousAt.tendsto; rwa [p0] at this
  have r1 : ∀ᶠ w in 𝓝 (base e), chart F m e w = u (par e w).1 * chart (G ∘ φ) m e w := by
    refine eq_off (chart_analytic oF e) (aup.fun_mul (chart_analytic oC e)) ?_
    filter_upwards [tp.eventually eF] with w hw w0
    apply mul_left_cancel₀ (pow_ne_zero m w0)
    rw [← chart_par oF e w, hw, show G (φ (par e w).1) = (G ∘ φ) (par e w).1 from rfl, chart_par oC e w]
    ring
  have sub_an (b : ℂ × ℂ) {f : ℂ × ℂ → ℂ × ℂ} {b' : ℂ × ℂ} (af : AnalyticAt ℂ f b') :
      AnalyticAt ℂ (fun w => f (b' + w) - b) 0 :=
    (af.comp_of_eq (shift_an b') (by simp)).fun_sub analyticAt_const
  refine ⟨e', fun w => g (base e + w) - base e', fun w => k (base e' + w) - base e,
    fun w => u (par e (base e + w)).1 * v (base e + w),
    ⟨sub_an _ ag, sub_an _ ak, by simp [g0], ?_, ?_⟩,
    (aup.fun_mul av).comp_of_eq (shift_an _) (by simp), ?_, ?_⟩
  · filter_upwards [(shift_t (base e)).eventually kg] with w hw
    simp only [add_sub_cancel]; rw [hw]; simp
  · filter_upwards [(shift_t (base e')).eventually gk] with w hw
    simp only [add_sub_cancel]; rw [hw]; simp
  · simp only [add_zero, p0]; exact mul_ne_zero u0 v0
  · filter_upwards [(shift_t (base e)).eventually (r1.and rel)] with w hw
    simp only [Points.next, add_sub_cancel]
    rw [hw.1, hw.2.2, mul_assoc]

/-! ### Repeated blow-ups -/

/-- After at most `n` steps, in each of which all points over `0` with an order `≥ 2` are blown up, the
strict transform has an order `≤ 1` at every point over `0`. The points of the exceptional curve of
one step are the `e`, and `next F m e` is the strict transform in coordinates at `e`. -/
def Ends : ℕ → (ℂ × ℂ → ℂ) → Prop
  | 0, F => ∀ m, HasOrder F 0 m → m ≤ 1
  | n + 1, F => ∀ m, HasOrder F 0 m → 2 ≤ m → ∀ e, Ends n (next F m e)

lemma Ends.succ {n : ℕ} : ∀ {F : ℂ × ℂ → ℂ}, Ends n F → Ends (n + 1) F := by
  induction n with
  | zero => intro F h m o hm; have := h m o; omega
  | succ n ih => intro F h m o hm e; exact ih (h m o hm e)

lemma Ends.mono {n k : ℕ} (h : Ends n F) (l : n ≤ k) : Ends k F := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- The number of steps does not depend on the coordinates. -/
lemma ends_sim {n : ℕ} : ∀ {F G : ℂ × ℂ → ℂ}, Sim F G → AnalyticAt ℂ G 0 → Ends n G → Ends n F := by
  induction n with
  | zero => intro F G s a h m o; exact h m ((s.order a m).mp o)
  | succ n ih =>
    intro F G s a h m o hm e
    have oG := (s.order a m).mp o
    obtain ⟨e', s'⟩ := s.next oG e
    exact ih s' (next_analytic oG e') (h m oG hm e')

/-- Only finitely many points of the exceptional curve are on the strict transform. -/
lemma points_finite (o : HasOrder F 0 m) (m1 : 1 ≤ m) : {e | chart F m e (base e) = 0}.Finite := by
  by_contra inf
  obtain ⟨S, hS, c⟩ := Set.Infinite.exists_subset_card_eq inf (m + 1)
  obtain ⟨-, a2, a3, -⟩ := partsAB o m1
  choose κ hκ using a2
  have := a3 S κ fun e _ => (hκ e).1
  have : S.card ≤ ∑ e ∈ S, κ e := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun e he => ?_
    by_contra n
    obtain ⟨z, hz⟩ := (hκ e).1.top
    rw [show κ e = 0 by omega] at hz
    have h0 : chart F m e (base e) = 0 := hS he
    simp [form, h0] at hz
  omega

/-- It is enough to look at each of the finitely many points over `0`. -/
lemma all_ends (o : HasOrder F 0 m) (m1 : 1 ≤ m)
    (h : ∀ e, chart F m e (base e) = 0 → ∃ n, Ends n (next F m e)) : ∃ n, Ends n F := by
  classical
  have h' (e : Pt) : ∃ n, Ends n (next F m e) ∧ (chart F m e (base e) ≠ 0 → n = 0) := by
    by_cases h0 : chart F m e (base e) = 0
    · obtain ⟨n, hn⟩ := h e h0; exact ⟨n, hn, fun h => absurd h0 h⟩
    · refine ⟨0, fun k ok => ?_, fun _ => rfl⟩
      by_contra hk
      have := ok.low 0 (by omega) 0
      simp [form, next] at this; exact h0 this
  choose N hN N0 using h'
  refine ⟨(points_finite o m1).toFinset.sup N + 1, fun k ok _ e => ?_⟩
  obtain rfl := ok.unique o
  refine (hN e).mono ?_
  by_cases h0 : chart F k e (base e) = 0
  · exact Finset.le_sup (f := N) (by simpa using h0)
  · rw [N0 e h0]; exact Nat.zero_le _

/-! ### Order `1` -/

lemma smooth' (o : HasOrder G 0 1) (h : fderiv ℂ G 0 (0, 1) ≠ 0) :
    ∃ φ ψ, Change φ ψ ∧ ∀ᶠ z in 𝓝 0, G (φ z) = z.2 := by
  have G0 : G 0 = 0 := by have := o.low 0 one_pos 0; simpa [form] using this
  let Ψ : ℂ × ℂ → ℂ × ℂ := fun z => (z.1, G z)
  have aΨ : AnalyticAt ℂ Ψ 0 := analyticAt_fst.prod o.an
  set L := fderiv ℂ G 0 with hL
  have Lz (z : ℂ × ℂ) : L z = z.1 * L (1, 0) + z.2 * L (0, 1) := by
    have : z = z.1 • ((1 : ℂ), (0 : ℂ)) + z.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  let D : ℂ × ℂ →L[ℂ] ℂ × ℂ := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod L
  have hD : HasStrictFDerivAt Ψ D 0 := hasStrictFDerivAt_fst.prodMk o.an.hasStrictFDerivAt
  let D' : ℂ × ℂ →L[ℂ] ℂ × ℂ := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    ((L (0, 1))⁻¹ • (ContinuousLinearMap.snd ℂ ℂ ℂ - L (1, 0) • ContinuousLinearMap.fst ℂ ℂ ℂ))
  let E : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := ContinuousLinearEquiv.ofContinuousLinearMap D D'
    (ContinuousLinearMap.ext fun z => Prod.ext rfl (by
      change L (z.1, (L (0, 1))⁻¹ * (z.2 - L (1, 0) * z.1)) = z.2
      rw [Lz]; field_simp; ring))
    (ContinuousLinearMap.ext fun z => Prod.ext rfl (by
      change (L (0, 1))⁻¹ * (L z - L (1, 0) * z.1) = z.2
      rw [Lz z]; field_simp; ring))
  have hE : HasStrictFDerivAt Ψ (E : ℂ × ℂ →L[ℂ] ℂ × ℂ) 0 := hD
  let R := hE.toOpenPartialHomeomorph Ψ
  have R0 : (0 : ℂ × ℂ) ∈ R.source := hE.mem_toOpenPartialHomeomorph_source
  have Ψ0 : Ψ 0 = 0 := by simp [Ψ, G0]
  have cR : ⇑R = Ψ := hE.toOpenPartialHomeomorph_coe
  have aS : AnalyticAt ℂ R.symm 0 := by
    have := R.analyticAt_symm' (i := E) R0 (by rw [cR]; exact aΨ) (by rw [cR]; exact hE.hasFDerivAt.fderiv)
    rwa [cR, Ψ0] at this
  have tR : (0 : ℂ × ℂ) ∈ R.target := by have := R.map_source R0; rwa [cR, Ψ0] at this
  have right : ∀ᶠ z in 𝓝 0, Ψ (R.symm z) = z := by
    filter_upwards [R.open_target.mem_nhds tR] with z hz
    have := R.right_inv hz; rwa [cR] at this
  have left : ∀ᶠ z in 𝓝 0, R.symm (Ψ z) = z := by
    filter_upwards [R.open_source.mem_nhds R0] with z hz
    have := R.left_inv hz; rwa [cR] at this
  refine ⟨R.symm, Ψ, ⟨aS, aΨ, ?_, right, left⟩, ?_⟩
  · have := left.self_of_nhds; rwa [Ψ0] at this
  · filter_upwards [right] with z hz
    exact congrArg Prod.snd hz

/-- If the order is `1`, the function can be used as a coordinate, so the curve is `w = 0`. -/
lemma smooth (o : HasOrder G 0 1) : ∃ φ ψ, Change φ ψ ∧ ∀ᶠ z in 𝓝 0, G (φ z) = z.2 := by
  by_cases h : fderiv ℂ G 0 (0, 1) = 0
  · have o' := swapped o
    have sw : Change Prod.swap Prod.swap :=
      ⟨analyticAt_snd.prod analyticAt_fst, analyticAt_snd.prod analyticAt_fst, rfl, by simp, by simp⟩
    have h' : fderiv ℂ (G ∘ Prod.swap) 0 (0, 1) ≠ 0 := by
      rw [← form_one o'.an, form_swap, form_one o.an]
      intro h1
      obtain ⟨⟨a, b⟩, hz⟩ := o.top
      rw [form_one o.an] at hz
      apply hz
      have : (a, b) = a • ((0 : ℂ), (1 : ℂ)).swap + b • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
      rw [this, map_add, map_smul, map_smul, h, h1]; simp
    obtain ⟨φ, ψ, c, e⟩ := smooth' o' h'
    refine ⟨Prod.swap ∘ φ, ψ ∘ Prod.swap, ⟨sw.an.comp_of_eq c.an c.zero, c.an'.comp_of_eq sw.an rfl,
      by simp [c.zero], ?_, ?_⟩, e⟩
    · filter_upwards [c.left] with z hz; simpa using hz
    · filter_upwards [(Change.tendsto sw).eventually c.right] with z hz
      simp only [Function.comp_apply]; rw [hz]; simp
  · exact smooth' o h
end
end Arche.Lessons.GeoBlowUps.Similar
