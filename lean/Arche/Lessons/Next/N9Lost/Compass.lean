import Arche.Lessons.ExactSequences.Snake

/-! # The turns of a needle

`S` is Mathlib's `Circle`, and `T = ℝ/ℤ` is `AddCircle (1 : ℝ)`. -/

noncomputable section

namespace Arche.Lessons.Next.N9Lost.Compass

open Function unitInterval Real

/-- The directions of a needle, with a full turn as the unit. -/
abbrev T : Type := AddCircle (1 : ℝ)

/-- The path `s ↦ e^{2πis}`. -/
def e : C(I, Circle) :=
  ⟨fun s => Circle.exp (2 * π * s), by fun_prop⟩

/-- `h` is a real angle for `f` along the path `s ↦ e^{2πis}`. -/
def IsLift (f : C(Circle, T)) (h : C(I, ℝ)) : Prop := ∀ s, (h s : T) = f (e s)

section Rows
variable {X : Type*} [TopologicalSpace X]

/-- `ℤ → ℝ`. -/
def φ : ℤ →+ ℝ := Int.castAddHom ℝ
/-- `ℝ → T`. -/
def ψ : ℝ →+ T := QuotientAddGroup.mk' _

theorem φ_cont : Continuous φ := continuous_of_discreteTopology
theorem ψ_cont : Continuous ψ := AddCircle.continuous_mk' 1

theorem φ_inj : Injective φ := Int.cast_injective

theorem φψ : Exact φ ψ := by
  intro x
  refine (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).trans (exists_congr fun n => ?_)
  simp [φ]

theorem ψ_surj : Surjective ψ := QuotientAddGroup.mk'_surjective _

/-- `C(X, ℤ) → C(X, ℝ)`. -/
def Φ : C(X, ℤ) →ₗ[ℤ] C(X, ℝ) := (φ.compLeftContinuous X φ_cont).toIntLinearMap
/-- `C(X, ℝ) → C(X, T)`. -/
def Ψ : C(X, ℝ) →ₗ[ℤ] C(X, T) := (ψ.compLeftContinuous X ψ_cont).toIntLinearMap

theorem Φ_apply (n : C(X, ℤ)) (x : X) : Φ n x = (n x : ℝ) := rfl
theorem Ψ_apply (u : C(X, ℝ)) (x : X) : Ψ u x = (u x : T) := rfl

/-- A continuous real function whose classes are `0` is a continuous function to `ℤ`. -/
theorem ΦΨ : Exact (Φ (X := X)) Ψ := by
  intro u
  constructor
  · intro h
    have h' : ∀ x, ∃ n : ℤ, (n : ℝ) = u x := fun x => (φψ (u x)).1 (DFunLike.congr_fun h x)
    choose n hn using h'
    refine ⟨⟨n, ?_⟩, ContinuousMap.ext hn⟩
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    exact u.continuous.congr fun x => (hn x).symm
  · rintro ⟨n, rfl⟩
    exact ContinuousMap.ext fun x => φψ.apply_apply_eq_zero (n x)

theorem exact_prod {A B C A' B' C' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    {f : A →ₗ[ℤ] B} {g : B →ₗ[ℤ] C} {f' : A' →ₗ[ℤ] B'} {g' : B' →ₗ[ℤ] C'}
    (h : Exact f g) (h' : Exact f' g') : Exact (f.prodMap f') (g.prodMap g') := by
  intro y
  constructor
  · intro hy
    obtain ⟨a, ha⟩ := (h _).1 (congrArg Prod.fst hy)
    obtain ⟨b, hb⟩ := (h' _).1 (congrArg Prod.snd hy)
    exact ⟨(a, b), Prod.ext ha hb⟩
  · rintro ⟨x, rfl⟩
    exact Prod.ext (h.apply_apply_eq_zero _) (h'.apply_apply_eq_zero _)

end Rows

/-! ## Step 1 -/

/-- A path in `T` has a continuous lift. -/
theorem path_lift (γ : C(I, T)) : ∃ h : C(I, ℝ), ∀ s, (h s : T) = γ s := by
  obtain ⟨x, hx⟩ := ψ_surj (γ 0)
  obtain ⟨h, hh, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).exists_path_lifts γ x hx.symm
  exact ⟨h, congrFun hh⟩

/-- A continuous function on `[0,1]` with whole values is constant. -/
theorem const_path (n : C(I, ℤ)) (s t : I) : n s = n t :=
  n.continuous.isConst_of_preconnectedSpace s t

/-- `h(1) - h(0)` is a whole number, the same for all lifts `h` of `f`. -/
theorem step1 (f : C(Circle, T)) : ∃ n : ℤ, ∀ h, IsLift f h → h 1 - h 0 = n := by
  obtain ⟨h, hh⟩ := path_lift (f.comp e)
  have ends : e 1 = e 0 := by simp [e]
  obtain ⟨n, hn⟩ := (φψ (h 1 - h 0)).1 (by
    rw [map_sub, sub_eq_zero]
    exact (hh 1).trans ((congrArg f ends).trans (hh 0).symm))
  refine ⟨n, fun h' hh' => ?_⟩
  obtain ⟨m, hm⟩ := (ΦΨ (h' - h)).1 (by
    rw [map_sub, sub_eq_zero]
    exact ContinuousMap.ext fun s => (hh' s).trans (hh s).symm)
  have h0 := DFunLike.congr_fun hm 0
  have h1 := DFunLike.congr_fun hm 1
  rw [Φ_apply, sub_apply] at h0 h1
  rw [const_path m 1 0] at h1
  have hn : (n : ℝ) = h 1 - h 0 := hn
  linarith

/-- The number of turns. -/
def turns (f : C(Circle, T)) : ℤ := (step1 f).choose

/-! ## The half circles -/

/-- The upper closed half circle. -/
def U : Set Circle := {z | 0 ≤ (z : ℂ).im}
/-- The lower closed half circle. -/
def V : Set Circle := {z | (z : ℂ).im ≤ 0}

theorem re_mem (z : Circle) : -1 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 :=
  abs_le.1 ((Complex.abs_re_le_norm _).trans z.norm_coe.le)

theorem re_im (z : Circle) : 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 := by
  have := z.normSq_coe
  rw [Complex.normSq_apply] at this
  linarith

/-- The parameter `s ∈ [0, 1/2]` with `e^{2πis}` in `U` over the same real part as `z`. -/
def up : C(Circle, I) :=
  ⟨fun z => ⟨arccos (z : ℂ).re / (2 * π), by have := arccos_nonneg (z : ℂ).re; positivity, by
    have := arccos_le_pi (z : ℂ).re
    rw [div_le_one (by positivity)]
    linarith [pi_pos]⟩, by fun_prop⟩

/-- The parameter in `[1/2, 1]` of the point of `V`. -/
def down : C(Circle, I) := ⟨fun z => σ (up z), by fun_prop⟩

theorem e_up (z : Circle) : ((e (up z) : Circle) : ℂ) = ⟨(z : ℂ).re, |(z : ℂ).im|⟩ := by
  have h : 2 * π * (up z : ℝ) = arccos (z : ℂ).re := by
    change 2 * π * (arccos (z : ℂ).re / (2 * π)) = _
    field_simp
  change ((Circle.exp (2 * π * (up z : ℝ)) : Circle) : ℂ) = _
  rw [h, Circle.coe_exp]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, cos_arccos (re_mem z).1 (re_mem z).2]
  · rw [Complex.exp_ofReal_mul_I_im, sin_arccos, re_im, sqrt_sq_eq_abs]

theorem e_down (z : Circle) : ((e (down z) : Circle) : ℂ) = ⟨(z : ℂ).re, -|(z : ℂ).im|⟩ := by
  have h : e (down z) = (e (up z))⁻¹ := by
    change Circle.exp (2 * π * (1 - (up z : ℝ))) = (Circle.exp (2 * π * (up z : ℝ)))⁻¹
    rw [mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, one_div]
  rw [h, Circle.coe_inv_eq_conj, e_up]
  rfl

theorem e_up_mem (z : Circle) : e (up z) ∈ U := by
  change 0 ≤ ((e (up z) : Circle) : ℂ).im
  rw [e_up]; exact abs_nonneg _
theorem e_down_mem (z : Circle) : e (down z) ∈ V := by
  change ((e (down z) : Circle) : ℂ).im ≤ 0
  rw [e_down]; exact neg_nonpos.2 (abs_nonneg _)
theorem e_up_eq {z : Circle} (h : z ∈ U) : e (up z) = z :=
  Circle.ext (by rw [e_up, abs_of_nonneg h])
theorem e_down_eq {z : Circle} (h : z ∈ V) : e (down z) = z :=
  Circle.ext (by rw [e_down, abs_of_nonpos h, neg_neg])

section Half
variable {H : Set Circle} (c : C(Circle, I)) (mem : ∀ z, e (c z) ∈ H) (eq : ∀ z ∈ H, e (c z) = z)

/-- The half circle as the image of the interval. -/
def param : C(I, H) := ⟨fun s => ⟨e (c (e s)), mem _⟩, by fun_prop⟩

include eq in
theorem param_eq (z : H) : param c mem (c z) = z :=
  Subtype.ext ((congrArg (fun w => e (c w)) (eq z z.2)).trans (eq z z.2))

include mem eq

/-- A continuous map from a half circle to `T` has a lift. -/
theorem half_lift (f : C(H, T)) : ∃ u : C(H, ℝ), Ψ u = f := by
  obtain ⟨h, hh⟩ := path_lift (f.comp (param c mem))
  refine ⟨⟨fun z => h (c z), by fun_prop⟩, ContinuousMap.ext fun z => (hh _).trans ?_⟩
  exact congrArg f (param_eq c mem eq z)

/-- A continuous function from a half circle to `ℤ` is constant. -/
theorem half_const (n : C(H, ℤ)) (z w : H) : n z = n w := by
  rw [← param_eq c mem eq z, ← param_eq c mem eq w]
  exact const_path (n.comp (param c mem)) _ _

end Half

/-- The common point `1` in `U`, and so on. -/
def u₁ : U := ⟨1, by simp [U]⟩
def u₂ : U := ⟨-1, by simp [U]⟩
def v₁ : V := ⟨1, by simp [V]⟩
def v₂ : V := ⟨-1, by simp [V]⟩

theorem common {z : Circle} (hU : z ∈ U) (hV : z ∈ V) : z = 1 ∨ z = -1 := by
  have h0 : (z : ℂ).im = 0 := le_antisymm hV hU
  have h1 := re_im z
  rw [h0] at h1
  have : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact .inl (Circle.ext (Complex.ext (by simpa using sub_eq_zero.1 h) (by simpa using h0)))
  · exact .inr (Circle.ext (Complex.ext (by simpa using eq_neg_of_add_eq_zero_left h)
      (by simpa using h0)))

section Vertical
variable (G : Type) [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]

/-- `β_G (u, v) = (u(1) - v(1), u(-1) - v(-1))`. -/
def β : C(U, G) × C(V, G) →ₗ[ℤ] G × G :=
  (AddMonoidHom.mk' (fun p : C(U, G) × C(V, G) => (p.1 u₁ - p.2 v₁, p.1 u₂ - p.2 v₂))
    fun _ _ => Prod.ext (add_sub_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)).toIntLinearMap

/-- The restrictions of a function on the circle to the half circles. -/
def res : C(Circle, G) →ₗ[ℤ] C(U, G) × C(V, G) :=
  (AddMonoidHom.mk' (fun f : C(Circle, G) => (f.restrict U, f.restrict V))
    fun _ _ => rfl).toIntLinearMap

theorem res_inj : Injective (res G) := by
  intro f g h
  ext z
  rcases le_total 0 (z : ℂ).im with hz | hz
  · exact DFunLike.congr_fun (congrArg Prod.fst h) (⟨z, hz⟩ : U)
  · exact DFunLike.congr_fun (congrArg Prod.snd h) (⟨z, hz⟩ : V)

/-- Step 3. The kernel of `β_G` is `C(S, G)`: as `U` and `V` are closed, a pair that agrees at both
common points is one continuous function. -/
theorem res_β : Exact (res G) (β G) := by
  classical
  rintro ⟨u, v⟩
  constructor
  · intro h
    have h1 : u u₁ = v v₁ := sub_eq_zero.1 (congrArg Prod.fst h)
    have h2 : u u₂ = v v₂ := sub_eq_zero.1 (congrArg Prod.snd h)
    let f : Circle → G := fun z =>
      if hz : 0 ≤ (z : ℂ).im then u ⟨z, hz⟩ else v ⟨z, le_of_not_ge hz⟩
    have fU : ∀ z : U, f z = u z := fun z => dite_eq_left z.2
    have fV : ∀ z : V, f z = v z := by
      rintro ⟨z, hz⟩
      by_cases h : 0 ≤ (z : ℂ).im
      · refine (dite_eq_left h).trans ?_
        rcases common h hz with rfl | rfl
        · exact h1
        · exact h2
      · exact dite_eq_right h
    have cU : IsClosed U := isClosed_le continuous_const (by fun_prop)
    have cV : IsClosed V := isClosed_le (by fun_prop) continuous_const
    have hf : ContinuousOn f (U ∪ V) := ContinuousOn.union_of_isClosed
      (continuousOn_iff_continuous_domRestrict.2 (u.continuous.congr fun z => (fU z).symm))
      (continuousOn_iff_continuous_domRestrict.2 (v.continuous.congr fun z => (fV z).symm)) cU cV
    have : U ∪ V = Set.univ := Set.eq_univ_of_forall fun z => le_total 0 (z : ℂ).im
    rw [this, continuousOn_univ] at hf
    exact ⟨⟨f, hf⟩, Prod.ext (ContinuousMap.ext fU) (ContinuousMap.ext fV)⟩
  · rintro ⟨f, h⟩
    rw [← h]
    exact Prod.ext (sub_self (f 1)) (sub_self (f (-1)))

end Vertical

/-- Step 3. `β_ℝ` is surjective. -/
theorem β_surj : Surjective (β ℝ) := by
  rintro ⟨a, b⟩
  refine ⟨(⟨fun z => (a + b) / 2 + (a - b) / 2 * ((z : Circle) : ℂ).re, by fun_prop⟩, 0), ?_⟩
  refine Prod.ext ?_ ?_
  · change (a + b) / 2 + (a - b) / 2 * (((1 : Circle) : ℂ)).re - 0 = a
    simp; ring
  · change (a + b) / 2 + (a - b) / 2 * (((-1 : Circle) : ℂ)).re - 0 = b
    simp; ring

/-- Whole numbers as constant functions on the circle. -/
def const : ℤ →ₗ[ℤ] C(Circle, ℝ) :=
  (AddMonoidHom.mk' (fun n : ℤ => ContinuousMap.const Circle (n : ℝ))
    fun m n => ContinuousMap.ext fun _ => Int.cast_add m n).toIntLinearMap

/-- Whole numbers as pairs of constant functions. -/
def const₂ : ℤ →ₗ[ℤ] C(U, ℤ) × C(V, ℤ) :=
  (AddMonoidHom.mk' (fun n : ℤ => (ContinuousMap.const U n, ContinuousMap.const V n))
    fun _ _ => rfl).toIntLinearMap

/-- `(k, l) ↦ l - k`. -/
def diff : ℤ × ℤ →ₗ[ℤ] ℤ := LinearMap.snd ℤ ℤ ℤ - LinearMap.fst ℤ ℤ ℤ

/-- Step 3. The kernel of `β_ℤ` is `ℤ`. -/
theorem const₂_β : Exact const₂ (β ℤ) := by
  rintro ⟨u, v⟩
  constructor
  · intro h
    have h1 : u u₁ = v v₁ := sub_eq_zero.1 (congrArg Prod.fst h)
    exact ⟨u u₁, Prod.ext (ContinuousMap.ext fun _ => half_const up e_up_mem (fun _ => e_up_eq) u _ _)
      (ContinuousMap.ext fun _ => h1.trans
        (half_const down e_down_mem (fun _ => e_down_eq) v _ _))⟩
  · rintro ⟨n, h⟩
    rw [← h]
    exact Prod.ext (sub_self n) (sub_self n)

/-- Step 3. The image of `β_ℤ` consists of the pairs `(k, k)`, so `(k, l) ↦ l - k` is its
cokernel. -/
theorem β_diff : Exact (β ℤ) diff := by
  rintro ⟨k, l⟩
  constructor
  · intro h
    have h : l = k := sub_eq_zero.1 h
    exact ⟨(ContinuousMap.const U k, 0), Prod.ext (sub_zero k) ((sub_zero k).trans h.symm)⟩
  · rintro ⟨⟨u, v⟩, h⟩
    rw [← h]
    change (u u₂ - v v₂) - (u u₁ - v v₁) = 0
    rw [half_const up e_up_mem (fun _ => e_up_eq) u u₂ u₁,
      half_const down e_down_mem (fun _ => e_down_eq) v v₂ v₁, sub_self]

theorem up_one : up 1 = 0 := Subtype.ext (by simp [up])
theorem up_neg_one : (up (-1) : ℝ) = 1 / 2 := by
  change arccos (((-1 : Circle) : ℂ)).re / (2 * π) = _
  have : (((-1 : Circle) : ℂ)).re = -1 := by simp
  rw [this, arccos_neg_one]
  field_simp

/-- Steps 2 to 4. The snake lemma for the two rows, and the value of the connecting map. -/
theorem sequence : ∃ δ : C(Circle, T) →ₗ[ℤ] ℤ,
    (∀ f h, IsLift f h → (δ f : ℝ) = h 1 - h 0) ∧
    Injective const ∧ Exact const (Ψ (X := Circle)) ∧ Exact (Ψ (X := Circle)) δ ∧
    Surjective δ := by
  have liftU := half_lift (H := U) up e_up_mem fun _ => e_up_eq
  have liftV := half_lift (H := V) down e_down_mem fun _ => e_down_eq
  have last (y : ℝ × ℝ) : (0 : (T × T) ⧸ LinearMap.range (β T)) =
      (LinearMap.range (β T)).mkQ ((ψ.toIntLinearMap.prodMap ψ.toIntLinearMap) y) := by
    obtain ⟨x, rfl⟩ := β_surj y
    refine ((Submodule.Quotient.mk_eq_zero (LinearMap.range (β T))).2 ?_).symm
    exact ⟨(Ψ x.1, Ψ x.2), Prod.ext (map_sub ψ _ _).symm (map_sub ψ _ _).symm⟩
  obtain ⟨δ, rule, s1, s2, s3, -, -, -⟩ := ExactSequences.Snake.snake (R := ℤ)
    ((Φ (X := U)).prodMap (Φ (X := V))) ((Ψ (X := U)).prodMap (Ψ (X := V)))
    (φ.toIntLinearMap.prodMap φ.toIntLinearMap) (ψ.toIntLinearMap.prodMap ψ.toIntLinearMap)
    (β ℤ) (β ℝ) (β T)
    (exact_prod ΦΨ ΦΨ) (Surjective.prodMap liftU liftV)
    (φ_inj.prodMap φ_inj) (exact_prod φψ φψ)
    (fun _ => Prod.ext (map_sub φ _ _).symm (map_sub φ _ _).symm)
    (fun _ => Prod.ext (map_sub ψ _ _).symm (map_sub ψ _ _).symm)
    const₂ (res ℝ) (res T)
    (fun m n h => DFunLike.congr_fun (congrArg Prod.fst h) u₁) (res_inj ℝ) (res_inj T)
    const₂_β (res_β ℝ) (res_β T)
    diff (0 : ℝ × ℝ →ₗ[ℤ] PUnit) (LinearMap.range (β T)).mkQ
    (fun n => ⟨(0, n), sub_zero n⟩) (fun _ => ⟨0, rfl⟩) (Submodule.mkQ_surjective _)
    β_diff (fun y => ⟨fun _ => β_surj y, fun _ => rfl⟩) (LinearMap.exact_map_mkQ_range _)
    const Ψ (0 : ℤ →ₗ[ℤ] PUnit) 0
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) last
  refine ⟨δ, ?_, ?_, s1, s2, fun n => (s3 n).1 rfl⟩
  · -- Step 4.
    intro f h hh
    let u : C(U, ℝ) := ⟨fun z => h (up z), by fun_prop⟩
    let v : C(V, ℝ) := ⟨fun z => h (down z), by fun_prop⟩
    have hu : Ψ u = f.restrict U :=
      ContinuousMap.ext fun z => (hh _).trans (congrArg f (e_up_eq z.2))
    have hv : Ψ v = f.restrict V :=
      ContinuousMap.ext fun z => (hh _).trans (congrArg f (e_down_eq z.2))
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℝ) = h 1 - h 0 := by
      obtain ⟨n, hn⟩ := step1 f
      exact ⟨n, (hn h hh).symm⟩
    have b1 : u u₁ - v v₁ = h 0 - h 1 := by
      change h (up 1) - h (σ (up 1)) = _
      rw [up_one, symm_zero]
    have b2 : u u₂ - v v₂ = 0 := by
      change h (up (-1)) - h (σ (up (-1))) = _
      have : σ (up (-1)) = up (-1) := Subtype.ext (by
        change 1 - (up (-1) : ℝ) = up (-1)
        rw [up_neg_one]; norm_num)
      rw [this, sub_self]
    have := rule f (u, v) (-n, 0) (Prod.ext hu hv) (by
      refine Prod.ext ?_ ?_
      · change ((-n : ℤ) : ℝ) = u u₁ - v v₁
        rw [b1, Int.cast_neg, hn]; ring
      · change ((0 : ℤ) : ℝ) = u u₂ - v v₂
        rw [b2, Int.cast_zero])
    rw [this, ← hn]
    change ((0 - -n : ℤ) : ℝ) = n
    push_cast; ring
  · intro m n h
    exact Int.cast_injective (DFunLike.congr_fun h (1 : Circle))

/-- `mod.lost.compass.proof`. -/
theorem compass :
    (∀ f : C(Circle, T), ∃ h, IsLift f h) ∧
    (∀ (f : C(Circle, T)) (h : C(I, ℝ)), IsLift f h → h 1 - h 0 = turns f) ∧
    ∃ w : C(Circle, T) →+ ℤ, (∀ f, w f = turns f) ∧
      Injective const ∧ Exact const (Ψ (X := Circle)) ∧ Exact (Ψ (X := Circle)) w ∧
      Surjective w := by
  have ex (f : C(Circle, T)) : ∃ h, IsLift f h := path_lift (f.comp e)
  have wd (f : C(Circle, T)) (h : C(I, ℝ)) (hh : IsLift f h) : h 1 - h 0 = turns f :=
    (step1 f).choose_spec h hh
  obtain ⟨δ, hδ, h1, h2, h3, h4⟩ := sequence
  refine ⟨ex, wd, δ.toAddMonoidHom, fun f => ?_, h1, h2, h3, h4⟩
  obtain ⟨h, hh⟩ := ex f
  exact Int.cast_injective ((hδ f h hh).trans (wd f h hh))

end Arche.Lessons.Next.N9Lost.Compass
