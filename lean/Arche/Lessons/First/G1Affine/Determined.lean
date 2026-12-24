import Arche.Developments.PointsWithoutOrigin.Claim5
import Arche.Lessons.First.G1Affine.Frames
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

/-!
An affine map is determined by the images of a frame, which may be any points; and the example of
the plane. The definitions `IsAffine`, `HasLinearPart`, `Independent`, `HasDim` and `IsCoord` are
those of `Frames.lean`.
-/

namespace Arche.Lessons.First.G1Affine.Determined

open Arche.Developments.PointsWithoutOrigin
open Claim2 (average average_indep)
open Frames

section
variable {K V W X Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
  [AddCommGroup W] [Module K W] [AddTorsor W Y] {n : ℕ}

/-- It is enough to know the equation of an affine map at one point. -/
theorem hasLinearPart_of_point {f : X → Y} {L : V →ₗ[K] W} (O : X)
    (h : ∀ v : V, f (v +ᵥ O) = L v +ᵥ f O) : HasLinearPart f L := by
  intro P v
  rw [← vsub_vadd P O, vadd_vadd, h, h, map_add, vadd_vadd]

/-- `f` is injective if and only if its linear part is. -/
theorem injective_iff {f : X → Y} {L : V →ₗ[K] W} (h : HasLinearPart f L) (O : X) :
    Function.Injective f ↔ Function.Injective L := by
  constructor
  · intro hf v w hvw
    exact vadd_right_cancel O (hf (by rw [h, h, hvw]))
  · intro hL P Q hPQ
    rw [← vsub_vadd P O, ← vsub_vadd Q O, h, h] at hPQ
    rw [← vsub_vadd P O, hL (vadd_right_cancel _ hPQ), vsub_vadd]

/-- `f` is surjective if and only if its linear part is. -/
theorem surjective_iff {f : X → Y} {L : V →ₗ[K] W} (h : HasLinearPart f L) (O : X) :
    Function.Surjective f ↔ Function.Surjective L := by
  constructor
  · intro hf w
    obtain ⟨P, hP⟩ := hf (w +ᵥ f O)
    refine ⟨P -ᵥ O, vadd_right_cancel (f O) ?_⟩
    rw [← h, vsub_vadd, hP]
  · intro hL Q
    obtain ⟨v, hv⟩ := hL (Q -ᵥ f O)
    exact ⟨v +ᵥ O, by rw [h, hv, vsub_vadd]⟩

/-- An affine map sends an average to the average with the same weights: geo.affine.map-averages,
certified as the claim `m5` of the reading on points without origin. -/
theorem map_average {f : X → Y} (hf : IsAffine K f) {m : ℕ} {l : Fin m → K} (P : Fin m → X)
    (hl : ∑ i, l i = 1) (O : X) (O' : Y) :
    f (average l P O) = average l (fun i => f (P i)) O' :=
  (Claim5.certificate K V W X Y f).1.2 hf m l P hl O O'

/-- Step 1: there is at most one affine map with the given images. -/
theorem unique {P : Fin (n + 1) → X} (hd : HasDim K V n) (hP : Independent K P)
    {Q : Fin (n + 1) → Y} {f g : X → Y} (hf : IsAffine K f) (hfQ : ∀ i, f (P i) = Q i)
    (hg : IsAffine K g) (hgQ : ∀ i, g (P i) = Q i) : f = g := by
  funext R
  obtain ⟨l, hl, -⟩ := existsUnique_coord hd hP R
  rw [hl.2 R, map_average hf P hl.1 R (Q 0), map_average hg P hl.1 R (Q 0)]
  simp only [hfQ, hgQ]

/-- Step 2: the map `P_0 + v ↦ Q_0 + L(v)`, where `L` is the linear map with
`L(P_i - P_0) = Q_i - Q_0`, is affine and has the given images. -/
theorem exists_map {P : Fin (n + 1) → X} (hd : HasDim K V n) (hP : Independent K P)
    (Q : Fin (n + 1) → Y) : ∃ f : X → Y, IsAffine K f ∧ ∀ i, f (P i) = Q i := by
  let b := frameBasis hd hP
  let L : V →ₗ[K] W := b.constr K fun i => (Q i.succ -ᵥ Q 0 : W)
  have hL : ∀ i : Fin n, L (P i.succ -ᵥ P 0) = Q i.succ -ᵥ Q 0 := fun i => by
    rw [← frameBasis_apply hd hP i]
    exact b.constr_basis K _ i
  have h0 : L (P 0 -ᵥ P 0) +ᵥ Q 0 = Q 0 := by rw [vsub_self, map_zero, zero_vadd]
  refine ⟨fun R => L (R -ᵥ P 0) +ᵥ Q 0,
    ⟨L, hasLinearPart_of_point (P 0) fun v => ?_⟩, fun i => ?_⟩
  · rw [h0, vadd_vsub]
  · refine Fin.cases h0 (fun i => ?_) i
    change L (P i.succ -ᵥ P 0) +ᵥ Q 0 = Q i.succ
    rw [hL, vsub_vadd]

/-- A linear map is injective if and only if it sends a basis to independent vectors. -/
theorem linear_injective_iff (b : Module.Basis (Fin n) K V) (L : V →ₗ[K] W) :
    Function.Injective L ↔ LinearIndependent K fun i => L (b i) := by
  constructor
  · intro h
    exact b.linearIndependent.map' L (LinearMap.ker_eq_bot.2 h)
  · intro h
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    have h1 : ∑ i, b.repr v i • L (b i) = 0 := by
      rw [← hv]
      conv_rhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul]
    rw [← b.sum_repr v]
    exact Finset.sum_eq_zero fun i _ => by rw [Fintype.linearIndependent_iff.1 h _ h1 i, zero_smul]

/-- **geo.affine.determined.proof.** Let `X` have the dimension `n` and the frame `P_0, ..., P_n`,
and let `Q_0, ..., Q_n` be any points of `Y`. -/
theorem determined {P : Fin (n + 1) → X} (hd : HasDim K V n) (hP : Independent K P)
    (Q : Fin (n + 1) → Y) :
    -- (a) there is exactly one affine map with `f(P_i) = Q_i`
    (∃! f : X → Y, IsAffine K f ∧ ∀ i, f (P i) = Q i) ∧
    ∀ f : X → Y, IsAffine K f → (∀ i, f (P i) = Q i) →
      -- it sends the point with the coordinates `l` to the average of the `Q_i` with these weights
      (∀ (R : X) (l : Fin (n + 1) → K), IsCoord P R l → ∀ O' : Y, f R = average l Q O') ∧
      -- (b)
      (Function.Injective f ↔ Independent K Q) ∧
      (Function.Bijective f ↔ Independent K Q ∧ HasDim K W n) := by
  constructor
  · obtain ⟨f, hf, hfQ⟩ := exists_map hd hP Q
    exact ⟨f, ⟨hf, hfQ⟩, fun g hg => unique hd hP hg.1 hg.2 hf hfQ⟩
  intro f hf hfQ
  refine ⟨fun R l hl O' => ?_, ?_⟩
  · rw [hl.2 R, map_average hf P hl.1 R O']
    simp only [hfQ]
  obtain ⟨L, hL⟩ := hf
  let b := frameBasis hd hP
  have hLb : (fun i => L (b i)) = fun i : Fin n => (Q i.succ -ᵥ Q 0 : W) := by
    funext i
    rw [frameBasis_apply hd hP i, ← hfQ, ← hfQ, eq_comm, ← eq_vadd_iff_vsub_eq, ← hL, vsub_vadd]
  have inj : Function.Injective L ↔ Independent K Q := by
    rw [linear_injective_iff b L, hLb]; rfl
  refine ⟨(injective_iff hL (P 0)).trans inj, ?_⟩
  rw [Function.Bijective, injective_iff hL (P 0), surjective_iff hL (P 0)]
  have := hd.1
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨inj.1 h1, Module.Finite.of_surjective L h2, ?_⟩
    rw [← (LinearEquiv.ofBijective L ⟨h1, h2⟩).finrank_eq, hd.2]
  · rintro ⟨h1, h2⟩
    refine ⟨inj.2 h1, fun w => ?_⟩
    -- the vectors `Q_i - Q_0` are a basis of `W`, and `w` is a combination of them
    refine ⟨∑ i, (frameBasis h2 h1).repr w i • b i, ?_⟩
    conv_rhs => rw [← (frameBasis h2 h1).sum_repr w]
    simp only [map_sum, map_smul, frameBasis_apply h2 h1]
    exact Finset.sum_congr rfl fun i _ => by rw [← congrFun hLb i]

end

section Example

/-- The map of the example. -/
def f₀ (p : ℝ × ℝ) : ℝ × ℝ := (1 + 2 * p.1 + p.2, 1 + p.2)

/-- Its linear part. -/
def L₀ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun v := (2 * v.1 + v.2, v.2)
  map_add' v w := by ext <;> simp; ring
  map_smul' r v := by ext <;> simp; ring

/-- The standard frame `(0,0), (1,0), (0,1)` of the plane. -/
def P₀ : Fin (2 + 1) → ℝ × ℝ := ![(0, 0), (1, 0), (0, 1)]

/-- The prescribed images `(1,1), (3,1), (2,2)`. -/
def Q₀ : Fin (2 + 1) → ℝ × ℝ := ![(1, 1), (3, 1), (2, 2)]

theorem independent_P₀ : Independent ℝ P₀ := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  simp [P₀, Fin.sum_univ_two, Prod.ext_iff] at hg
  simpa [Fin.forall_fin_two] using hg

theorem independent_Q₀ : Independent ℝ Q₀ := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  simp only [Q₀, Fin.sum_univ_two, Prod.ext_iff, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, vsub_eq_sub, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at hg
  rw [Fin.forall_fin_two]
  constructor <;> linarith [hg.1, hg.2]

theorem sum3 {a b c : ℝ} (h : a + b + c = 1) : ∑ i : Fin (2 + 1), ![a, b, c] i = 1 :=
  (Fin.sum_univ_three _).trans h

theorem hasDim_plane : HasDim ℝ (ℝ × ℝ) 2 := ⟨inferInstance, by simp⟩

/-- **geo.affine.eg-three-images.** -/
theorem three_images :
    -- there is exactly one affine map with the three images, and it is `f₀`
    (∃! f : ℝ × ℝ → ℝ × ℝ, IsAffine ℝ f ∧ f (0, 0) = (1, 1) ∧ f (1, 0) = (3, 1) ∧
      f (0, 1) = (2, 2)) ∧
    (∀ f : ℝ × ℝ → ℝ × ℝ, IsAffine ℝ f → f (0, 0) = (1, 1) → f (1, 0) = (3, 1) →
      f (0, 1) = (2, 2) →
      (∀ x y, f (x, y) = (1 + 2 * x + y, 1 + y)) ∧
      -- its linear part sends `e₁` to `(3,1) - (1,1) = (2,0)` and `e₂` to `(2,2) - (1,1) = (1,1)`,
      -- and the vectors that it fixes are the vectors `(t, -t)`
      (∀ L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, HasLinearPart f L →
        L (1, 0) = (3, 1) - (1, 1) ∧ L (1, 0) = (2, 0) ∧
        L (0, 1) = (2, 2) - (1, 1) ∧ L (0, 1) = (1, 1) ∧
        ∀ v, L v = v ↔ ∃ t : ℝ, v = (t, -t)) ∧
      -- the point `(2,3)` has the weights `-4, 2, 3`, and its image is `(8,4)`
      IsCoord P₀ (2, 3) ![-4, 2, (3 : ℝ)] ∧
      f (2, 3) = (-4 : ℝ) • (1, 1) + (2 : ℝ) • (3, 1) + (3 : ℝ) • (2, 2) ∧
      f (2, 3) = (8, 4) ∧
      -- the centre of the first triangle goes to the centre of the second
      IsCoord P₀ (1 / 3, 1 / 3) ![1 / 3, 1 / 3, (1 / 3 : ℝ)] ∧
      f (1 / 3, 1 / 3) = (2, 4 / 3) ∧
      IsCoord Q₀ (2, 4 / 3) ![1 / 3, 1 / 3, (1 / 3 : ℝ)] ∧
      -- there is no fixed point, but the map is a bijection and not a translation
      (∀ p, f p ≠ p) ∧ Function.Bijective f ∧ ¬ ∃ c : ℝ × ℝ, ∀ p, f p = p + c) := by
  have aff : HasLinearPart f₀ L₀ := by
    intro P v
    ext <;> simp [f₀, L₀] <;> ring
  have im : ∀ {f : ℝ × ℝ → ℝ × ℝ}, (∀ i, f (P₀ i) = Q₀ i) ↔
      f (0, 0) = (1, 1) ∧ f (1, 0) = (3, 1) ∧ f (0, 1) = (2, 2) := by
    intro f
    simp [P₀, Q₀, Fin.forall_fin_succ]
  obtain ⟨hex, hall⟩ := determined hasDim_plane independent_P₀ Q₀
  simp only [im] at hex
  refine ⟨hex, fun f hf h1 h2 h3 => ?_⟩
  have hfQ := im.2 ⟨h1, h2, h3⟩
  obtain ⟨hw, -, hbij⟩ := hall f hf hfQ
  have hf0 : f = f₀ := hex.unique ⟨hf, h1, h2, h3⟩ ⟨⟨L₀, aff⟩, by norm_num [f₀]⟩
  have hform : ∀ x y, f (x, y) = (1 + 2 * x + y, 1 + y) := fun x y => by rw [hf0]; rfl
  have c1 : IsCoord P₀ (2, 3) ![-4, 2, (3 : ℝ)] :=
    isCoord_iff.2 ⟨sum3 (by norm_num), by simp [P₀, Fin.sum_univ_two]⟩
  refine ⟨hform, fun L hL => ?_, c1, ?_, by rw [hform]; norm_num, ?_, by rw [hform]; norm_num, ?_,
    ?_, hbij.2 ⟨independent_Q₀, hasDim_plane⟩, ?_⟩
  · -- the linear part is read off from the images
    have hLv : ∀ v, L v = f (v + (0, 0)) - f (0, 0) := fun v => by
      have := hL (0, 0) v
      simp only [vadd_eq_add] at this
      rw [this, add_sub_cancel_right]
    have e1 : L (1, 0) = (3, 1) - (1, 1) := by rw [hLv, h1, ← h2]; simp
    have e2 : L (0, 1) = (2, 2) - (1, 1) := by rw [hLv, h1, ← h3]; simp
    refine ⟨e1, by rw [e1]; norm_num, e2, by rw [e2]; norm_num, ?_⟩
    rintro ⟨x, y⟩
    have hxy : L (x, y) = (2 * x + y, y) := by
      rw [hLv, h1, Prod.mk_add_mk, hform]
      ext <;> simp; ring
    rw [hxy]
    simp only [Prod.mk.injEq, and_true]
    exact ⟨fun h => ⟨x, rfl, by linarith⟩, by rintro ⟨t, rfl, rfl⟩; ring⟩
  · -- the image is the average of the images with the same weights
    rw [hw _ _ c1 0]
    simp [average, Q₀, Fin.sum_univ_three]
  · exact isCoord_iff.2 ⟨sum3 (by norm_num), by simp [P₀, Fin.sum_univ_two]⟩
  · exact isCoord_iff.2 ⟨sum3 (by norm_num), by
      norm_num [Q₀, Fin.sum_univ_two]⟩
  · rintro ⟨x, y⟩ h
    rw [hform] at h
    have := congrArg Prod.snd h
    simp at this
  · rintro ⟨c, hc⟩
    have a := (h1.symm.trans (hc (0, 0)))
    have b := (h2.symm.trans (hc (1, 0)))
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at a b
    linarith [a.1, b.1]

end Example

end Arche.Lessons.First.G1Affine.Determined
