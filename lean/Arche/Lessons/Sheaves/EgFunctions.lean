import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Analytic.OfScalars
import Arche.Lessons.Sheaves.Tools

/-! # Functions with local properties -/

open TopologicalSpace Topology Filter Set
open scoped ContDiff
noncomputable section
namespace Arche.Lessons.Sheaves.EgFunctions

/-! ### Functions with a property of each point -/

/-- Smoothness of functions `ℝⁿ → ℝ`. -/
def smooth (n : ℕ) : PointProperty (EuclideanSpace ℝ (Fin n)) ℝ where
  holds f x := ContDiffAt ℝ ∞ f x
  congr h hf := hf.congr_of_eventuallyEq h.symm
  zero _ := contDiffAt_const
  add := ContDiffAt.add
  neg := ContDiffAt.neg

/-- The presheaf of smooth functions on `ℝⁿ`. -/
abbrev smoothSheaf (n : ℕ) : Presheaf (EuclideanSpace ℝ (Fin n)) :=
  functions (pointCondition (smooth n) .id)

/-- The presheaf of holomorphic functions on `ℂ`. -/
abbrev holSheaf : Presheaf ℂ := functions (pointCondition holo .id)

/-! ### Germs of holomorphic functions and power series -/

/-- The sequences of coefficients `c` for which `∑ c_n (z - a)^n` converges near `a`. -/
abbrev Convergent := {c : ℕ → ℂ // 0 < (FormalMultilinearSeries.ofScalars ℂ c).radius}

/-- The coefficients of the power series at `a`. -/
def taylor (f : ℂ → ℂ) (a : ℂ) (n : ℕ) : ℂ := iteratedDeriv n f a / n.factorial

lemma taylor_congr {f g : ℂ → ℂ} {a : ℂ} (h : f =ᶠ[𝓝 a] g) : taylor f a = taylor g a :=
  funext fun n => by rw [taylor, taylor, h.iteratedDeriv_eq]

lemma analytic {U : Opens ℂ} {a : ℂ} (ha : a ∈ U) (f : holSheaf.sec U) :
    AnalyticAt ℂ (ext id f.1) a := by
  have : DifferentiableOn ℂ (ext id f.1) U := fun z hz => (f.2 ⟨z, hz⟩).differentiableWithinAt
  exact this.analyticAt (U.2.mem_nhds ha)

lemma series {f : ℂ → ℂ} {a : ℂ} (h : AnalyticAt ℂ f a) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ (taylor f a)) a := by
  convert h.hasFPowerSeriesAt using 1
  rfl

/-- A germ has a power series. -/
def seriesOf (a : ℂ) : holSheaf.Stalk a → Convergent :=
  Quotient.lift (s := holSheaf.nearSetoid a)
    (fun s => ⟨taylor (ext id s.2.1) a, (series (analytic s.1.2 s.2)).radius_pos⟩) (by
      rintro s t ⟨W, hx, h, k, e⟩
      apply Subtype.ext
      have e' := congrArg Subtype.val e
      exact taylor_congr (((ext_res .id h s.2.1 hx).symm.trans
        (Eq.eventuallyEq (congrArg (ext id) e'))).trans (ext_res .id k t.2.1 hx)))

lemma seriesOf_germ {U : Opens ℂ} {a : ℂ} (ha : a ∈ U) (f : holSheaf.sec U) :
    (seriesOf a (holSheaf.germ ha f)).1 = taylor (ext id f.1) a := rfl

lemma seriesOf_bijective (a : ℂ) : Function.Bijective (seriesOf a) := by
  constructor
  · intro g g' h
    obtain ⟨U, hU, s, rfl⟩ := holSheaf.exists_germ g
    obtain ⟨V, hV, t, rfl⟩ := holSheaf.exists_germ g'
    have h : taylor (ext id s.1) a = taylor (ext id t.1) a := congrArg Subtype.val h
    -- two functions with one power series agree near `a`
    have hs := series (analytic hU s)
    have ht := series (analytic hV t)
    rw [h] at hs
    have e : ext id s.1 =ᶠ[𝓝 a] ext id t.1 := by
      filter_upwards [hs.eventually_hasSum_sub, ht.eventually_hasSum_sub] with z h₁ h₂
      exact h₁.unique h₂
    obtain ⟨W, hW, oW, aW⟩ := eventually_nhds_iff.1 e
    refine (holSheaf.germ_eq_iff hU hV s t).2 ⟨⟨W, oW⟩ ⊓ (U ⊓ V), ⟨aW, hU, hV⟩,
      inf_le_right.trans inf_le_left, inf_le_right.trans inf_le_right, ?_⟩
    apply Subtype.ext
    funext z
    have := hW z.1 z.2.1
    exact (ext_apply (e := id) .id s.1 ⟨z.1, z.2.2.1⟩).symm.trans
      (this.trans (ext_apply (e := id) .id t.1 ⟨z.1, z.2.2.2⟩))
  · rintro ⟨c, hc⟩
    let p := FormalMultilinearSeries.ofScalars ℂ c
    have hp : HasFPowerSeriesOnBall (fun z => p.sum (z - a)) p a p.radius := by
      simpa using (p.hasFPowerSeriesOnBall hc).comp_sub a
    let U : Opens ℂ := ⟨Metric.eball a p.radius, Metric.isOpen_eball⟩
    have ha : a ∈ U := Metric.mem_eball_self hc
    let s : holSheaf.sec U := ⟨fun z => p.sum (z.1 - a), fun z => by
      refine ((hp.differentiableOn z.1 z.2).differentiableAt (U.2.mem_nhds z.2)).congr_of_eventuallyEq
        (near (e := id) .id z.2 fun u => ext_apply .id _ u)⟩
    refine ⟨holSheaf.germ ha s, Subtype.ext ?_⟩
    rw [seriesOf_germ]
    have e : ext id s.1 =ᶠ[𝓝 a] fun z => p.sum (z - a) :=
      near (e := id) .id ha fun u => ext_apply .id _ u
    have := (series (analytic ha s)).eq_formalMultilinearSeries (hp.hasFPowerSeriesAt.congr e.symm)
    funext n
    have := congrFun (congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff) this) n
    simpa [p] using this

/-! ### Presheaves that are not sheaves -/

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A]

/-- A presheaf of functions; the condition need not be local. -/
def functionPresheaf (good : ∀ U : Opens X, AddSubgroup (U → A))
    (res : ∀ {U V : Opens X} (h : V ≤ U) {f : U → A}, f ∈ good U →
      (fun x : V => f ⟨x.1, h x.2⟩) ∈ good V) : Presheaf X where
  sec U := good U
  res h := AddMonoidHom.mk' (fun f => ⟨fun x => f.1 ⟨x.1, h x.2⟩, res h f.2⟩) fun _ _ => rfl
  res_self _ _ := rfl
  res_res _ _ _ := rfl

/-- The bounded continuous functions on open sets of `ℝ`. -/
def bounded : Presheaf ℝ := functionPresheaf (A := ℝ)
  (fun _ =>
    { carrier := {f | Continuous f ∧ ∃ C, ∀ x, |f x| ≤ C}
      zero_mem' := ⟨continuous_const, 0, fun x => by simp⟩
      add_mem' := fun ⟨hf, C, hC⟩ ⟨hg, D, hD⟩ => ⟨hf.add hg, C + D, fun x =>
        (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
      neg_mem' := fun ⟨hf, C, hC⟩ => ⟨hf.neg, C, fun x => by simpa using hC x⟩ })
  (fun h _ ⟨hf, C, hC⟩ => ⟨hf.comp (continuous_subtypeVal.subtype_mk _), C, fun _ => hC _⟩)

/-- The functions `x` on the intervals `(-n, n)` are glued to an unbounded function. -/
lemma bounded_not_sheaf : ¬ bounded.IsSheaf := by
  intro H
  let W : ℕ → Opens ℝ := fun n => ⟨Ioo (-n : ℝ) n, isOpen_Ioo⟩
  let s : ∀ n, bounded.sec (W n) := fun n => ⟨fun x => x.1, continuous_subtypeVal, n,
    fun x => abs_le.2 ⟨x.2.1.le, x.2.2.le⟩⟩
  obtain ⟨t, ht⟩ := H.glue (W := W) (U := ⊤) (fun _ => le_top) (fun x _ => by
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact Opens.mem_iSup.2 ⟨n, abs_lt.1 hn⟩) s fun _ _ => rfl
  obtain ⟨C, hC⟩ := t.2.2
  have val (x : ℝ) : t.1 ⟨x, trivial⟩ = x := by
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact congrFun (congrArg Subtype.val (ht n)) ⟨x, abs_lt.1 hn⟩
  have := hC ⟨|C| + 1, trivial⟩
  rw [val, abs_of_nonneg (by positivity)] at this
  linarith [le_abs_self C]

/-- The constant functions. -/
def constants (X : Type) [TopologicalSpace X] (A : Type) [AddCommGroup A] : Presheaf X :=
  functionPresheaf (A := A)
  (fun _ =>
    { carrier := {f | ∃ a, ∀ x, f x = a}
      zero_mem' := ⟨0, fun _ => rfl⟩
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun x => congrArg₂ _ (ha x) (hb x)⟩
      neg_mem' := fun ⟨a, ha⟩ => ⟨-a, fun x => congrArg _ (ha x)⟩ })
  (fun _ _ ⟨a, ha⟩ => ⟨a, fun _ => ha _⟩)

/-- Two different constants on two disjoint nonempty open sets cannot be glued. -/
lemma constants_not_sheaf [Nontrivial A] (U V : Opens X) (hU : (U : Set X).Nonempty)
    (hV : (V : Set X).Nonempty) (hd : Disjoint U V) : ¬ (constants X A).IsSheaf := by
  intro H
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  let W : Bool → Opens X := fun b => if b then U else V
  let s : ∀ b, (constants X A).sec (W b) := fun b =>
    ⟨fun _ => if b then a else 0, _, fun _ => rfl⟩
  obtain ⟨t, ht⟩ := H.glue (W := W) (U := ⨆ b, W b) (le_iSup W) le_rfl s (by
    intro b c
    apply Subtype.ext
    funext x
    have hx := x.2
    cases b <;> cases c
    · rfl
    · exact (hd.le_bot (show x.1 ∈ U ⊓ V from ⟨hx.2, hx.1⟩)).elim
    · exact (hd.le_bot (show x.1 ∈ U ⊓ V from ⟨hx.1, hx.2⟩)).elim
    · rfl)
  obtain ⟨c, hc⟩ := t.2
  obtain ⟨x, hx⟩ := hU
  obtain ⟨y, hy⟩ := hV
  have h₁ : t.1 ⟨x, le_iSup W true hx⟩ = a := congrFun (congrArg Subtype.val (ht true)) ⟨x, hx⟩
  have h₂ : t.1 ⟨y, le_iSup W false hy⟩ = 0 := congrFun (congrArg Subtype.val (ht false)) ⟨y, hy⟩
  exact ha ((h₁.symm.trans (hc _)).trans ((hc _).symm.trans h₂))

/-! ### The constant sheaf -/

/-- The constant section with the value `a`. -/
def const (U : Opens X) : A →+ (constantSheaf X A).sec U where
  toFun a := ⟨fun _ => a, IsLocallyConstant.const a⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- On a connected open set the sections are the constants. -/
lemma const_bijective {U : Opens X} (hU : IsConnected (U : Set X)) :
    Function.Bijective (const (A := A) U) := by
  have := isConnected_iff_connectedSpace.1 hU
  obtain ⟨x, hx⟩ := hU.nonempty
  refine ⟨fun a b h => congrFun (congrArg Subtype.val h) ⟨x, hx⟩, fun s => ?_⟩
  exact ⟨s.1 ⟨x, hx⟩, Subtype.ext (funext fun y =>
    IsLocallyConstant.apply_eq_of_isPreconnected s.2 isPreconnected_univ trivial trivial)⟩

/-- All stalks of the constant sheaf are `A`. -/
lemma stalk_bijective (x : X) : Function.Bijective
    (((constantSheaf X A).germ (Opens.mem_top x)).comp (const (A := A) ⊤)) := by
  constructor
  · intro a b h
    obtain ⟨W, hx, h₁, h₂, e⟩ := ((constantSheaf X A).germ_eq_iff _ _ _ _).1 h
    exact congrFun (congrArg Subtype.val e) ⟨x, hx⟩
  · intro g
    obtain ⟨U, hU, s, rfl⟩ := (constantSheaf X A).exists_germ g
    obtain ⟨V, oV, hV, h⟩ := IsLocallyConstant.exists_open s.2 ⟨x, hU⟩
    refine ⟨s.1 ⟨x, hU⟩, ((constantSheaf X A).germ_eq_iff _ _ _ _).2
      ⟨⟨_, U.2.isOpenMap_subtypeVal V oV⟩, ⟨_, hV, rfl⟩, le_top, ?_, ?_⟩⟩
    · rintro - ⟨u, -, rfl⟩; exact u.2
    · apply Subtype.ext
      funext ⟨y, u, hu, hy⟩
      subst hy
      exact (h u hu).symm

/-- top.sheaves.eg-functions. All claims of the example. -/
theorem functions_with_local_properties :
    -- continuous, smooth and holomorphic functions
    (∀ (X : Type) [TopologicalSpace X], (continuousSheaf X ℝ).IsSheaf) ∧
    (∀ n, (smoothSheaf n).IsSheaf) ∧ holSheaf.IsSheaf ∧
    -- germs of holomorphic functions are convergent power series
    (∀ a : ℂ, ∃ S : holSheaf.Stalk a → Convergent, Function.Bijective S ∧
      ∀ (U : Opens ℂ) (ha : a ∈ U) (f : holSheaf.sec U), ∀ᶠ z in 𝓝 a,
        HasSum (fun n => (S (holSheaf.germ ha f)).1 n * (z - a) ^ n) (ext id f.1 z)) ∧
    -- bounded functions, constant functions
    ¬ bounded.IsSheaf ∧
    (∀ (X : Type) [TopologicalSpace X] (A : Type) [AddCommGroup A] [Nontrivial A] (U V : Opens X),
      (U : Set X).Nonempty → (V : Set X).Nonempty → Disjoint U V → ¬ (constants X A).IsSheaf) ∧
    -- the constant sheaf
    ∀ (X : Type) [TopologicalSpace X] (A : Type) [AddCommGroup A],
      (constantSheaf X A).IsSheaf ∧
      (∀ U : Opens X, IsConnected (U : Set X) → Function.Bijective (const (A := A) U)) ∧
      ∀ x : X, Function.Bijective
        (((constantSheaf X A).germ (Opens.mem_top x)).comp (const (A := A) ⊤)) := by
  refine ⟨fun _ _ => functions_isSheaf _, fun _ => functions_isSheaf _, functions_isSheaf _,
    fun a => ⟨seriesOf a, seriesOf_bijective a, fun U ha f => ?_⟩, bounded_not_sheaf,
    fun _ _ _ _ _ U V hU hV hd => constants_not_sheaf U V hU hV hd,
    fun _ _ _ _ => ⟨functions_isSheaf _, fun _ hU => const_bijective hU, stalk_bijective⟩⟩
  filter_upwards [(series (analytic ha f)).eventually_hasSum_sub] with z hz
  rw [seriesOf_germ]
  simpa [FormalMultilinearSeries.ofScalars, mul_comm] using hz

end Arche.Lessons.Sheaves.EgFunctions
