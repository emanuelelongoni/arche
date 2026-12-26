import Arche.Lessons.Next.N9Lost.Compass
import Arche.Lessons.Next.N9Lost.TwoTrees
import Arche.Lessons.Conformal.Star

/-! # Two trees, and the logarithm on two slit planes

A holomorphic function on an open set `Y` is a function on `Y` that is the restriction of a
function `ℂ → ℂ` differentiable at each point of `Y`. -/

noncomputable section

namespace Arche.Lessons.Next.N9Lost.Pieces

open Function Topology
open Complex (I exp log)

/-- The group `𝒪(Y)` of the holomorphic functions on `Y`. -/
def Hol (Y : Set ℂ) : AddSubgroup (Y → ℂ) where
  carrier := {g | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F Y ∧ ∀ y : Y, g y = F y}
  zero_mem' := ⟨0, differentiableOn_const 0, fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    exact ⟨F + F', hF.add hF', fun y => congrArg₂ (· + ·) (h y) (h' y)⟩
  neg_mem' := by
    rintro _ ⟨F, hF, h⟩
    exact ⟨-F, hF.neg, fun y => congrArg Neg.neg (h y)⟩

/-- The group of the holomorphic functions without zeros on `Y`, with multiplication. -/
def HolUnits (Y : Set ℂ) : Subgroup (Y → ℂˣ) where
  carrier := {g | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F Y ∧ ∀ y : Y, (g y : ℂ) = F y}
  one_mem' := ⟨1, differentiableOn_const 1, fun _ => rfl⟩
  mul_mem' := by
    rintro _ _ ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    exact ⟨F * F', hF.mul hF', fun y => congrArg₂ (· * ·) (h y) (h' y)⟩
  inv_mem' := by
    rintro g ⟨F, hF, h⟩
    refine ⟨fun z => (F z)⁻¹, hF.inv fun z hz => ?_, fun y => ?_⟩
    · rw [← h ⟨z, hz⟩]; exact (g _).ne_zero
    · exact (Units.val_inv_eq_inv_val _).trans (congrArg Inv.inv (h y))

/-- `𝒪*(Y)`, written additively. -/
abbrev Star (Y : Set ℂ) := Additive (HolUnits Y)

/-- The value at `y` of an element of `𝒪*(Y)`. -/
def val {Y : Set ℂ} (h : Star Y) (y : Y) : ℂ := (h.toMul.1 y : ℂˣ)

theorem val_ext {Y : Set ℂ} {g h : Star Y} (e : ∀ y, val g y = val h y) : g = h :=
  Additive.toMul.injective (Subtype.ext (funext fun y => Units.ext (e y)))

theorem val_ne {Y : Set ℂ} (h : Star Y) (y : Y) : val h y ≠ 0 := Units.ne_zero _

theorem val_add {Y : Set ℂ} (g h : Star Y) (y : Y) : val (g + h) y = val g y * val h y := rfl

theorem val_zero {Y : Set ℂ} (y : Y) : val (0 : Star Y) y = 1 := rfl

theorem val_zsmul {Y : Set ℂ} (n : ℤ) (h : Star Y) (y : Y) : val (n • h) y = val h y ^ n := by
  change (((h.toMul ^ n : HolUnits Y).1 y : ℂˣ) : ℂ) = _
  simp [val]

/-- An element of `𝒪*(Y)` from a function on the plane. -/
def ofFun {Y : Set ℂ} (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F Y) (h0 : ∀ y ∈ Y, F y ≠ 0) : Star Y :=
  Additive.ofMul ⟨fun y => Units.mk0 (F y) (h0 y y.2), F, hF, fun _ => rfl⟩

theorem val_ofFun {Y : Set ℂ} (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F Y) (h0 : ∀ y ∈ Y, F y ≠ 0)
    (y : Y) : val (ofFun F hF h0) y = F y := rfl

/-- `g ↦ e^g`. -/
def E (Y : Set ℂ) : Hol Y →ₗ[ℤ] Star Y :=
  (AddMonoidHom.mk' (fun g : Hol Y => (Additive.ofMul
    ⟨fun y => Units.mk0 (exp (g.1 y)) (Complex.exp_ne_zero _), by
      obtain ⟨F, hF, h⟩ := g.2
      exact ⟨fun z => exp (F z), hF.cexp, fun y => congrArg exp (h y)⟩⟩ : Star Y))
    fun f g => val_ext fun y => Complex.exp_add (f.1 y) (g.1 y)).toIntLinearMap

theorem val_E {Y : Set ℂ} (g : Hol Y) (y : Y) : val (E Y g) y = exp (g.1 y) := rfl

/-- `n ↦ 2πin`, from the continuous functions to `ℤ`. -/
def J {Y : Set ℂ} (hY : IsOpen Y) : C(Y, ℤ) →ₗ[ℤ] Hol Y :=
  (AddMonoidHom.mk' (fun n : C(Y, ℤ) => (⟨fun y => 2 * Real.pi * I * (n y : ℂ), by
    classical
    refine ⟨fun z => if h : z ∈ Y then 2 * Real.pi * I * (n ⟨z, h⟩ : ℂ) else 0, ?_,
      fun y => by simp⟩
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    refine (differentiableAt_const (2 * Real.pi * I * (n ⟨z, hz⟩ : ℂ))).congr_of_eventuallyEq ?_
    have o : IsOpen (Subtype.val '' (n ⁻¹' {n ⟨z, hz⟩})) :=
      hY.isOpenMap_subtypeVal _ ((isOpen_discrete _).preimage n.continuous)
    filter_upwards [o.mem_nhds ⟨⟨z, hz⟩, rfl, rfl⟩]
    rintro _ ⟨w, hw, rfl⟩
    have hw : n w = n ⟨z, hz⟩ := hw
    simp [hw]⟩ : Hol Y))
    fun m n => Subtype.ext (funext fun y => by
      change 2 * Real.pi * I * ((m y + n y : ℤ) : ℂ) = 2 * Real.pi * I * (m y : ℂ) + 2 * Real.pi * I * (n y : ℂ)
      push_cast; ring)).toIntLinearMap

theorem J_apply {Y : Set ℂ} (hY : IsOpen Y) (n : C(Y, ℤ)) (y : Y) :
    (J hY n).1 y = 2 * Real.pi * I * (n y : ℂ) := rfl

theorem J_inj {Y : Set ℂ} (hY : IsOpen Y) : Injective (J hY) := by
  intro m n h
  ext y
  have := congrFun (congrArg Subtype.val h) y
  rw [J_apply, J_apply] at this
  exact Int.cast_injective (mul_left_cancel₀ Complex.two_pi_I_ne_zero this)

theorem hol_continuous {Y : Set ℂ} (g : Hol Y) : Continuous g.1 := by
  obtain ⟨F, hF, h⟩ := g.2
  exact (continuousOn_iff_continuous_domRestrict.1 hF.continuousOn).congr fun y => (h y).symm

/-- Step 2. `e^g = 1` exactly if `g = 2πin` with a continuous `n` to `ℤ`. -/
theorem J_E {Y : Set ℂ} (hY : IsOpen Y) : Exact (J hY) (E Y) := by
  intro g
  constructor
  · intro h
    have h' : ∀ y, ∃ n : ℤ, g.1 y = n * (2 * Real.pi * I) := fun y =>
      Complex.exp_eq_one_iff.1 (congrArg (val · y) h)
    choose n hn using h'
    refine ⟨⟨n, ?_⟩, Subtype.ext (funext fun y => (mul_comm _ _).trans (hn y).symm)⟩
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    have c : Continuous fun y => (g.1 y / (2 * Real.pi * I)).re :=
      Complex.continuous_re.comp ((hol_continuous g).div_const _)
    refine c.congr fun y => ?_
    rw [hn y, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero]
    exact Complex.intCast_re _
  · rintro ⟨n, rfl⟩
    refine val_ext fun y => Complex.exp_eq_one_iff.2 ⟨n y, ?_⟩
    rw [J_apply, mul_comm]

/-! ## The slit planes -/

/-- The plane without `0`. -/
def X : Set ℂ := {0}ᶜ
/-- The plane without the real numbers `x ≤ 0`. -/
def U : Set ℂ := {z | ¬(z.im = 0 ∧ z.re ≤ 0)}
/-- The plane without the real numbers `x ≥ 0`. -/
def V : Set ℂ := {z | ¬(z.im = 0 ∧ 0 ≤ z.re)}
/-- The two open half planes. -/
def W : Set ℂ := U ∩ V

theorem U_eq : U = Complex.slitPlane := by
  ext z
  rw [Complex.mem_slitPlane_iff]
  change ¬(z.im = 0 ∧ z.re ≤ 0) ↔ _
  rw [not_and_or, not_le, or_comm]

theorem V_iff (z : ℂ) : z ∈ V ↔ -z ∈ U := by
  change ¬(z.im = 0 ∧ 0 ≤ z.re) ↔ ¬((-z).im = 0 ∧ (-z).re ≤ 0)
  simp

theorem oU : IsOpen U := U_eq ▸ Complex.isOpen_slitPlane
theorem oV : IsOpen V := by
  have : V = Neg.neg ⁻¹' U := Set.ext V_iff
  rw [this]; exact oU.preimage continuous_neg
theorem oW : IsOpen W := oU.inter oV

theorem W_iff (z : ℂ) : z ∈ W ↔ z.im ≠ 0 := by
  change ¬(z.im = 0 ∧ z.re ≤ 0) ∧ ¬(z.im = 0 ∧ 0 ≤ z.re) ↔ _
  constructor
  · rintro ⟨h1, h2⟩ h
    rcases le_total z.re 0 with h' | h'
    · exact h1 ⟨h, h'⟩
    · exact h2 ⟨h, h'⟩
  · exact fun h => ⟨fun h' => h h'.1, fun h' => h h'.1⟩

theorem UX : U ⊆ X := by
  rintro z hz rfl
  exact hz ⟨rfl, le_rfl⟩
theorem VX : V ⊆ X := by
  rintro z hz rfl
  exact hz ⟨rfl, le_rfl⟩
theorem X_cover {z : ℂ} (hz : z ∈ X) : z ∈ U ∨ z ∈ V := by
  by_contra h
  rw [not_or] at h
  obtain ⟨h1, h2⟩ := not_not.1 h.1
  obtain ⟨-, h3⟩ := not_not.1 h.2
  exact hz (Complex.ext (le_antisymm h2 h3) h1)

/-- `U` contains with each point the segment to `1`. -/
theorem sU : StarConvex ℝ 1 U := U_eq ▸ Complex.starConvex_one_slitPlane
/-- `V` contains with each point the segment to `-1`. -/
theorem sV : StarConvex ℝ (-1) V := by
  intro z hz a b ha hb hab
  rw [V_iff] at hz ⊢
  have := sU hz ha hb hab
  convert this using 1
  simp only [smul_neg, neg_add_rev, neg_neg]
  exact add_comm _ _

theorem one_mem : (1 : ℂ) ∈ U := by simp [U]
theorem neg_one_mem : (-1 : ℂ) ∈ V := by simp [V]

/-- On a star-shaped open set each holomorphic function without zeros is `e^g`. -/
theorem has_log {Y : Set ℂ} {c : ℂ} (o : IsOpen Y) (hc : c ∈ Y) (s : StarConvex ℝ c Y) :
    Surjective (E Y) := by
  intro h
  obtain ⟨F, hF, e⟩ := h.toMul.2
  have ne : ∀ z ∈ Y, F z ≠ 0 := fun z hz => by rw [← e ⟨z, hz⟩]; exact Units.ne_zero _
  obtain ⟨g, _, hg, _, hh⟩ := (Conformal.Star.star o hc s hF).2 ne
  exact ⟨⟨fun y => g y, g, hg, fun _ => rfl⟩,
    val_ext fun y => ((e y).trans (hh y y.2).1).symm⟩

theorem const_of_star {Y : Set ℂ} {c : ℂ} (hc : c ∈ Y) (s : StarConvex ℝ c Y) (n : C(Y, ℤ))
    (y z : Y) : n y = n z := by
  have : PreconnectedSpace Y := Subtype.preconnectedSpace (s.isPathConnected hc).isConnected.2
  exact n.continuous.isConst_of_preconnectedSpace y z

theorem const_of_convex {Y Z : Set ℂ} (h : Convex ℝ Z) (hZ : Z ⊆ Y) (n : C(Y, ℤ)) {y z : Y}
    (hy : (y : ℂ) ∈ Z) (hz : (z : ℂ) ∈ Z) : n y = n z := by
  have : PreconnectedSpace Z := Subtype.preconnectedSpace h.isPreconnected
  exact (n.continuous.comp (continuous_inclusion hZ)).isConst_of_preconnectedSpace ⟨y, hy⟩ ⟨z, hz⟩

/-! ## Restrictions and differences -/

/-- Restriction of continuous functions to `ℤ`. -/
def rZ {Y Z : Set ℂ} (h : Z ⊆ Y) : C(Y, ℤ) →ₗ[ℤ] C(Z, ℤ) :=
  (AddMonoidHom.mk' (fun n : C(Y, ℤ) => n.comp ⟨Set.inclusion h, continuous_inclusion h⟩)
    fun _ _ => rfl).toIntLinearMap
/-- Restriction of holomorphic functions. -/
def rH {Y Z : Set ℂ} (h : Z ⊆ Y) : Hol Y →ₗ[ℤ] Hol Z :=
  (AddMonoidHom.mk' (fun g : Hol Y => (⟨fun z => g.1 ⟨z, h z.2⟩, by
    obtain ⟨F, hF, e⟩ := g.2
    exact ⟨F, hF.mono h, fun z => e _⟩⟩ : Hol Z)) fun _ _ => rfl).toIntLinearMap
/-- Restriction of holomorphic functions without zeros. -/
def rS {Y Z : Set ℂ} (h : Z ⊆ Y) : Star Y →ₗ[ℤ] Star Z :=
  (AddMonoidHom.mk' (fun g : Star Y => (Additive.ofMul ⟨fun z => g.toMul.1 ⟨z, h z.2⟩, by
    obtain ⟨F, hF, e⟩ := g.toMul.2
    exact ⟨F, hF.mono h, fun z => e _⟩⟩ : Star Z)) fun _ _ => rfl).toIntLinearMap

theorem rS_E {Y Z : Set ℂ} (h : Z ⊆ Y) (g : Hol Y) : rS h (E Y g) = E Z (rH h g) :=
  val_ext fun _ => rfl

theorem rH_J {Y Z : Set ℂ} (h : Z ⊆ Y) (oY : IsOpen Y) (oZ : IsOpen Z) (n : C(Y, ℤ)) :
    rH h (J oY n) = J oZ (rZ h n) := Subtype.ext (funext fun _ => rfl)

theorem WU : W ⊆ U := Set.inter_subset_left
theorem WV : W ⊆ V := Set.inter_subset_right

/-- `(u, v) ↦ u - v` on `W`. -/
def a : C(U, ℤ) × C(V, ℤ) →ₗ[ℤ] C(W, ℤ) :=
  (rZ WU).comp (LinearMap.fst ℤ _ _) - (rZ WV).comp (LinearMap.snd ℤ _ _)
/-- `(u, v) ↦ u - v` on `W`. -/
def b : Hol U × Hol V →ₗ[ℤ] Hol W :=
  (rH WU).comp (LinearMap.fst ℤ _ _) - (rH WV).comp (LinearMap.snd ℤ _ _)
/-- `(u, v) ↦ u / v` on `W`. -/
def c : Star U × Star V →ₗ[ℤ] Star W :=
  (rS WU).comp (LinearMap.fst ℤ _ _) - (rS WV).comp (LinearMap.snd ℤ _ _)

/-- Two holomorphic functions that agree on `W` are one holomorphic function on `X`. -/
theorem glue {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) (hG : DifferentiableOn ℂ G V)
    (h : ∀ z ∈ W, F z = G z) : ∃ K : ℂ → ℂ, DifferentiableOn ℂ K X ∧
      (∀ z ∈ U, K z = F z) ∧ ∀ z ∈ V, K z = G z := by
  classical
  let K : ℂ → ℂ := fun z => if z ∈ U then F z else G z
  have h1 : ∀ z ∈ U, K z = F z := fun z hz => ite_eq_left hz
  have h2 : ∀ z ∈ V, K z = G z := fun z hz => by
    by_cases hU : z ∈ U
    · exact (h1 z hU).trans (h z ⟨hU, hz⟩)
    · exact ite_eq_right hU
  refine ⟨K, fun z hz => DifferentiableAt.differentiableWithinAt ?_, h1, h2⟩
  rcases X_cover hz with hz | hz
  · exact (hF.congr h1).differentiableAt (oU.mem_nhds hz)
  · exact (hG.congr h2).differentiableAt (oV.mem_nhds hz)

/-- Step 2. The kernel in the middle is `𝒪(X)`. -/
theorem kernel_b : Exact ((rH UX).prod (rH VX)) b := by
  rintro ⟨u, v⟩
  constructor
  · intro h
    have h : rH WU u = rH WV v := sub_eq_zero.1 h
    obtain ⟨F, hF, eF⟩ := u.2
    obtain ⟨G, hG, eG⟩ := v.2
    obtain ⟨K, hK, h1, h2⟩ := glue hF hG fun z hz => by
      rw [← eF ⟨z, hz.1⟩, ← eG ⟨z, hz.2⟩]
      exact congrFun (congrArg Subtype.val h) ⟨z, hz⟩
    exact ⟨⟨fun y => K y, K, hK, fun _ => rfl⟩, Prod.ext
      (Subtype.ext (funext fun y => (h1 y y.2).trans (eF y).symm))
      (Subtype.ext (funext fun y => (h2 y y.2).trans (eG y).symm))⟩
  · rintro ⟨g, h⟩
    rw [← h]; exact sub_self _

/-- Step 2. The kernel at the right is `𝒪*(X)`. -/
theorem kernel_c : Exact ((rS UX).prod (rS VX)) c := by
  rintro ⟨u, v⟩
  constructor
  · intro h
    have h : rS WU u = rS WV v := sub_eq_zero.1 h
    obtain ⟨F, hF, eF⟩ := u.toMul.2
    obtain ⟨G, hG, eG⟩ := v.toMul.2
    obtain ⟨K, hK, h1, h2⟩ := glue hF hG fun z hz => by
      rw [← eF ⟨z, hz.1⟩, ← eG ⟨z, hz.2⟩]
      exact congrArg (val · ⟨z, hz⟩) h
    refine ⟨ofFun K hK fun z hz => ?_, Prod.ext
      (val_ext fun y => (h1 y y.2).trans (eF y).symm)
      (val_ext fun y => (h2 y y.2).trans (eG y).symm)⟩
    rcases X_cover hz with hz | hz
    · rw [h1 z hz, ← eF ⟨z, hz⟩]; exact Units.ne_zero _
    · rw [h2 z hz, ← eG ⟨z, hz⟩]; exact Units.ne_zero _
  · rintro ⟨g, h⟩
    rw [← h]; exact sub_self _

theorem rH_inj : Injective ((rH UX).prod (rH VX)) := by
  intro f g h
  refine Subtype.ext (funext fun ⟨z, hz⟩ => ?_)
  rcases X_cover hz with h' | h'
  · exact congrFun (congrArg (fun p => p.1.1) h) ⟨z, h'⟩
  · exact congrFun (congrArg (fun p => p.2.1) h) ⟨z, h'⟩

theorem rS_inj : Injective ((rS UX).prod (rS VX)) := by
  intro f g h
  refine val_ext fun ⟨z, hz⟩ => ?_
  rcases X_cover hz with h' | h'
  · exact congrArg (fun p => val p.1 ⟨z, h'⟩) h
  · exact congrArg (fun p => val p.2 ⟨z, h'⟩) h

/-- A point of the upper and a point of the lower half plane. -/
def i₁ : W := ⟨I, (W_iff _).2 (by simp)⟩
def i₂ : W := ⟨-I, (W_iff _).2 (by simp)⟩

/-- Whole numbers as pairs of constant functions. -/
def const : ℤ →ₗ[ℤ] C(U, ℤ) × C(V, ℤ) :=
  (AddMonoidHom.mk' (fun n : ℤ => (ContinuousMap.const U n, ContinuousMap.const V n))
    fun _ _ => rfl).toIntLinearMap

/-- Step 2. The kernel at the left is `ℤ`. -/
theorem kernel_a : Exact const a := by
  rintro ⟨u, v⟩
  constructor
  · intro h
    have h : rZ WU u = rZ WV v := sub_eq_zero.1 h
    have h1 : u ⟨I, WU i₁.2⟩ = v ⟨I, WV i₁.2⟩ := DFunLike.congr_fun h i₁
    exact ⟨u ⟨I, WU i₁.2⟩, Prod.ext (ContinuousMap.ext fun _ => const_of_star one_mem sU u _ _)
      (ContinuousMap.ext fun _ => h1.trans (const_of_star neg_one_mem sV v _ _))⟩
  · rintro ⟨n, h⟩
    rw [← h]; exact sub_self _

/-- `n ↦ k - l`, where `k` is the value of `n` in the upper and `l` that in the lower half plane. -/
def p : C(W, ℤ) →ₗ[ℤ] ℤ :=
  (AddMonoidHom.mk' (fun n : C(W, ℤ) => n i₁ - n i₂)
    fun _ _ => add_sub_add_comm _ _ _ _).toIntLinearMap

/-- Step 2. The image at the left consists of the pairs `(k, k)`. -/
theorem image_a : Exact a p := by
  intro n
  constructor
  · intro h
    have h : n i₁ = n i₂ := sub_eq_zero.1 h
    refine ⟨(ContinuousMap.const U (n i₁), 0), ContinuousMap.ext fun w => ?_⟩
    refine (sub_zero (n i₁)).trans ?_
    rcases lt_or_gt_of_ne ((W_iff _).1 w.2) with hw | hw
    · rw [h]
      exact const_of_convex (convex_halfSpace_im_lt 0) (fun z hz => (W_iff z).2 (ne_of_lt hz)) n
        (by simp [i₂]) hw
    · exact const_of_convex (convex_halfSpace_im_gt 0) (fun z hz => (W_iff z).2 (ne_of_gt hz)) n
        (by simp [i₁]) hw
  · rintro ⟨⟨u, v⟩, h⟩
    rw [← h]
    change (u ⟨I, _⟩ - v ⟨I, _⟩) - (u ⟨-I, _⟩ - v ⟨-I, _⟩) = 0
    rw [const_of_star one_mem sU u ⟨I, WU i₁.2⟩ ⟨-I, WU i₂.2⟩,
      const_of_star neg_one_mem sV v ⟨I, WV i₁.2⟩ ⟨-I, WV i₂.2⟩, sub_self]

theorem p_surj : Surjective p := by
  classical
  intro k
  have cl : IsClopen {w : W | 0 < (w : ℂ).im} := by
    constructor
    · have : {w : W | 0 < (w : ℂ).im} = {w : W | 0 ≤ (w : ℂ).im} := Set.ext fun w =>
        ⟨fun h => le_of_lt (α := ℝ) h, fun h => lt_of_le_of_ne h ((W_iff _).1 w.2).symm⟩
      rw [this]
      exact isClosed_le continuous_const (by fun_prop)
    · exact isOpen_lt continuous_const (by fun_prop)
  refine ⟨⟨fun w => if 0 < (w : ℂ).im then k else 0, Continuous.if (fun w hw => ?_)
    continuous_const continuous_const⟩, ?_⟩
  · rw [cl.frontier_eq] at hw; exact hw.elim
  · change (if 0 < (I : ℂ).im then k else 0) - (if 0 < (-I : ℂ).im then k else 0) = k
    simp

theorem descend {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A →ₗ[ℤ] B} {q : B →ₗ[ℤ] C} (hq : Surjective q) (e : Exact f q)
    {M : Type*} [AddCommGroup M] (g : B →ₗ[ℤ] M) (h : ∀ x, g (f x) = 0) :
    ∃ w : C →ₗ[ℤ] M, ∀ x, w (q x) = g x := by
  have le : LinearMap.ker q ≤ LinearMap.ker g := fun y hy => by
    obtain ⟨x, rfl⟩ := (e y).1 hy
    exact h x
  refine ⟨((LinearMap.ker q).liftQ g le).comp
    (q.quotKerEquivOfSurjective hq).symm.toLinearMap, fun x => ?_⟩
  · have : (q.quotKerEquivOfSurjective hq).symm (q x) = (LinearMap.ker q).mkQ x :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    change (LinearMap.ker q).liftQ g le ((q.quotKerEquivOfSurjective hq).symm (q x)) = _
    rw [this]; rfl

/-- Step 2. The snake lemma for the two rows. The connecting map compares a logarithm `u` on `U` and
a logarithm `v` on `V` in the upper and in the lower half plane. -/
theorem sequence : ∃ δ : Star X →ₗ[ℤ] ℤ,
    (∀ (h : Star X) (u : Hol U) (v : Hol V), E U u = rS UX h → E V v = rS VX h →
      ∀ k l : ℤ, u.1 ⟨I, WU i₁.2⟩ - v.1 ⟨I, WV i₁.2⟩ = 2 * Real.pi * I * k →
        u.1 ⟨-I, WU i₂.2⟩ - v.1 ⟨-I, WV i₂.2⟩ = 2 * Real.pi * I * l → δ h = k - l) ∧
    Exact (E X) δ := by
  have left : ∀ x, b ((J oU).prodMap (J oV) x) = J oW (a x) := fun x => by
    change rH WU (J oU x.1) - rH WV (J oV x.2) = J oW (rZ WU x.1 - rZ WV x.2)
    rw [map_sub, rH_J WU oU oW, rH_J WV oV oW]
  have right : ∀ y, c ((E U).prodMap (E V) y) = E W (b y) := fun y => by
    change rS WU (E U y.1) - rS WV (E V y.2) = E W (rH WU y.1 - rH WV y.2)
    rw [map_sub, rS_E, rS_E]
  have wa (x : C(U, ℤ) × C(V, ℤ)) : (LinearMap.range b).mkQ (J oW (a x)) = 0 := by
    rw [← left]
    exact (LinearMap.exact_map_mkQ_range b).apply_apply_eq_zero _
  have zb (y : Hol U × Hol V) : (LinearMap.range c).mkQ (E W (b y)) = 0 := by
    rw [← right]
    exact (LinearMap.exact_map_mkQ_range c).apply_apply_eq_zero _
  obtain ⟨w, hw⟩ := descend p_surj image_a ((LinearMap.range b).mkQ.comp (J oW)) wa
  obtain ⟨z, hz⟩ := descend (LinearMap.range b).mkQ_surjective (LinearMap.exact_map_mkQ_range b)
    ((LinearMap.range c).mkQ.comp (E W)) zb
  obtain ⟨δ, rule, -, s2, -, -, -, -⟩ := ExactSequences.Snake.snake (R := ℤ)
    ((J oU).prodMap (J oV)) ((E U).prodMap (E V)) (J oW) (E W) a b c
    (Compass.exact_prod (J_E oU) (J_E oV))
    (Surjective.prodMap (has_log oU one_mem sU) (has_log oV neg_one_mem sV))
    (J_inj oW) (J_E oW) left right
    const ((rH UX).prod (rH VX)) ((rS UX).prod (rS VX))
    (fun m n h => DFunLike.congr_fun (congrArg Prod.fst h) ⟨1, one_mem⟩) rH_inj rS_inj
    kernel_a kernel_b kernel_c
    p (LinearMap.range b).mkQ (LinearMap.range c).mkQ
    p_surj (Submodule.mkQ_surjective _) (Submodule.mkQ_surjective _)
    image_a (LinearMap.exact_map_mkQ_range _) (LinearMap.exact_map_mkQ_range _)
    ((AddMonoidHom.mk' (fun n : ℤ => J (Y := X) isOpen_compl_singleton (ContinuousMap.const X n))
      fun m n => (map_add (J (Y := X) isOpen_compl_singleton) (ContinuousMap.const X m)
        (ContinuousMap.const X n))).toIntLinearMap)
    (E X) w z
    (fun _ => rfl) (fun _ => rfl) hw hz
  refine ⟨δ, fun h u v hu hv k l hk hl => ?_, s2⟩
  -- The difference `u - v` on `W` is `2πin`.
  obtain ⟨n, hn⟩ := (J_E oW (b (u, v))).1 (by
    rw [← right]
    refine (congrArg c (Prod.ext hu hv : (E U u, E V v) = (rS UX h, rS VX h))).trans ?_
    exact kernel_c.apply_apply_eq_zero h)
  rw [rule h (u, v) n (Prod.ext hu hv) hn]
  have n1 : n i₁ = k := Int.cast_injective (mul_left_cancel₀ Complex.two_pi_I_ne_zero
    ((congrFun (congrArg Subtype.val hn) i₁).trans hk))
  have n2 : n i₂ = l := Int.cast_injective (mul_left_cancel₀ Complex.two_pi_I_ne_zero
    ((congrFun (congrArg Subtype.val hn) i₂).trans hl))
  change n i₁ - n i₂ = k - l
  rw [n1, n2]

/-- The function `z` in `𝒪*(X)`. -/
def zX : Star X := ofFun (fun z => z) differentiableOn_id fun _ h => h

/-- Step 3. `δ(z) = 1`. The logarithm on `U` has its argument between `-π` and `π`, and the one on
`V`, `log (-z) + πi`, between `0` and `2π`. -/
theorem delta_z {δ : Star X →ₗ[ℤ] ℤ}
    (rule : ∀ (h : Star X) (u : Hol U) (v : Hol V), E U u = rS UX h → E V v = rS VX h →
      ∀ k l : ℤ, u.1 ⟨I, WU i₁.2⟩ - v.1 ⟨I, WV i₁.2⟩ = 2 * Real.pi * I * k →
        u.1 ⟨-I, WU i₂.2⟩ - v.1 ⟨-I, WV i₂.2⟩ = 2 * Real.pi * I * l → δ h = k - l) :
    δ zX = 1 := by
  let u : Hol U := ⟨fun z => log z, log, fun z hz =>
    (Complex.differentiableAt_log (U_eq ▸ hz)).differentiableWithinAt, fun _ => rfl⟩
  let v : Hol V := ⟨fun z => log (-z) + Real.pi * I, fun z => log (-z) + Real.pi * I, fun z hz =>
    ((differentiableAt_id.neg.clog (U_eq ▸ (V_iff z).1 hz)).add_const _).differentiableWithinAt,
    fun _ => rfl⟩
  refine (rule zX u v (val_ext fun y => Complex.exp_log (UX y.2)) (val_ext fun y => ?_) 0 (-1)
    ?_ ?_).trans (by norm_num)
  · change exp (log (-(y : ℂ)) + Real.pi * I) = y
    rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.2 (VX y.2)), Complex.exp_pi_mul_I]
    ring
  · change log I - (log (-I) + Real.pi * I) = _
    rw [Complex.log_I, Complex.log_neg_I]; push_cast; ring
  · change log (-I) - (log (- -I) + Real.pi * I) = _
    rw [neg_neg, Complex.log_I, Complex.log_neg_I]; push_cast; ring

/-- Step 4. Each `h` in `𝒪*(X)` is `z^n e^g` for exactly one `n`. -/
theorem all_functions (h : ℂ → ℂ) (hd : DifferentiableOn ℂ h X) (h0 : ∀ z ∈ X, h z ≠ 0) :
    ∃! n : ℤ, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g X ∧ ∀ z ∈ X, h z = z ^ n * exp (g z) := by
  obtain ⟨δ, rule, ex⟩ := sequence
  have hz := delta_z rule
  let H : Star X := ofFun h hd h0
  refine ⟨δ H, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := (ex (H - δ H • zX)).1 (by rw [map_sub, map_smul, hz]; simp)
    obtain ⟨G, dG, eG⟩ := g.2
    refine ⟨G, dG, fun z zX' => ?_⟩
    have : H = δ H • zX + E X g := by rw [hg]; abel
    have := congrArg (val · ⟨z, zX'⟩) this
    rw [val_add, val_zsmul, val_E, eG] at this
    exact this
  · rintro n ⟨g, dg, hg⟩
    have : H = n • zX + E X ⟨fun z => g z, g, dg, fun _ => rfl⟩ := val_ext fun z => by
      rw [val_add, val_zsmul, val_E]
      exact hg z z.2
    rw [this, map_add, map_smul, hz, ex.apply_apply_eq_zero]
    simp

open TwoNetworks TwoTrees Arche.Lessons.First.W2Sequences

/-- `x.mod.lost.pieces.solution`. -/
theorem pieces (k : Type*) [Field k] :
    -- (a) Two trees with exactly `m ≥ 1` vertices and no edge in common.
    (∀ (V' E' : Type) [Finite V'] [Finite E'] (s t : E' → V') (P Q : Part s t),
      (∀ v, v ∈ P.verts ∨ v ∈ Q.verts) → (∀ e, e ∈ P.edges ∨ e ∈ Q.edges) →
      IsTree P.src P.tgt → IsTree Q.src Q.tgt → ∀ m : ℕ, 1 ≤ m →
      (P.verts ∩ Q.verts).ncard = m → P.edges ∩ Q.edges = ∅ →
      Module.finrank k (Graph.H1 s t k) = m - 1) ∧
    -- (a) The two stars, and the image of a loop.
    (IsTree (star false).src (star false).tgt ∧ IsTree (star true).src (star true).tgt ∧
      Module.finrank k (Graph.H1 centre tip k) = 2 ∧
      (∃ B : Module.Basis (Fin 3) k (((star false).inter (star true)).H0 k),
        ∀ i, B i = ((star false).inter (star true)).proj (Finsupp.single (common i) 1)) ∧
      ∀ a b : Fin 3, a ≠ b → Graph.IsLoop centre tip (round a b) ∧
        ∃ h : Graph.walkSum k (round a b) ∈ Graph.H1 centre tip k,
          ∀ δ, Rule (star false) (star true) δ → δ ⟨_, h⟩ =
            ((star false).inter (star true)).proj
              (Finsupp.single (common b) 1 - Finsupp.single (common a) 1)) ∧
    -- (b) The two rows, the sequence with `δ(z) = 1`, and the conclusion.
    (Exact ((J oU).prodMap (J oV)) ((E U).prodMap (E V)) ∧ Surjective ((E U).prodMap (E V)) ∧
      Injective (J oW) ∧ Exact (J oW) (E W) ∧
      (∃ δ : Star X →ₗ[ℤ] ℤ, Exact (E X) δ ∧ δ zX = 1) ∧
      ∀ h : ℂ → ℂ, DifferentiableOn ℂ h {0}ᶜ → (∀ z ≠ 0, h z ≠ 0) →
        ∃! n : ℤ, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {0}ᶜ ∧ ∀ z ≠ 0, h z = z ^ n * exp (g z)) := by
  refine ⟨fun V' E' _ _ s t P Q hV hE tP tQ m hm cV cE => trees k P Q hV hE tP tQ m hm cV cE,
    stars k, Compass.exact_prod (J_E oU) (J_E oV),
    Surjective.prodMap (has_log oU one_mem sU) (has_log oV neg_one_mem sV), J_inj oW, J_E oW, ?_,
    all_functions⟩
  obtain ⟨δ, rule, ex⟩ := sequence
  exact ⟨δ, ex, delta_z rule⟩

end Arche.Lessons.Next.N9Lost.Pieces
