import Mathlib
import Arche.Lessons.Conics.NormalForm
import Arche.Lessons.ProjectivePlanes.OverField

/-!
# Pascal's theorem by a projection between two lines

The lines through `p₁` and those through `p₃` are matched by the points of the conic. On the lines `p₄p₅` and
`p₅p₆` this gives a linear map `g` with the fixed point `p₅`, and `O = w - g w` is the centre of a projection.
Only the definitions of points and lines are taken from the older certificate of the theorem.
-/

namespace Arche.Lessons.Conics.PascalProjection
open Matrix Module
open Arche.Lessons.ProjectivePlanes.Pascal (Pt join Apart)
open Arche.Lessons.Conics.NormalForm

variable {K : Type*} [Field K]

/-! ### Step 1: the lines through a point of the conic -/

/-- The linear map `L_r`. Its value at `w` is the line through the points with the parameters `r` and `w`. -/
def L (r : Fin 2 → K) : (Fin 2 → K) →ₗ[K] Pt K where
  toFun w := chord r w
  map_add' := by intros; ext i; fin_cases i <;> simp [chord] <;> ring
  map_smul' := by intros; ext i; fin_cases i <;> simp [chord] <;> ring

lemma L_apply (r w : Fin 2 → K) : L r w = chord r w := rfl

/-- Step 1. The map is injective, `L_r w` is the line through the two points, and the values are all the lines
through the point with the parameter `r`. -/
lemma step_one {r : Fin 2 → K} (hr : r ≠ 0) :
    Function.Injective (L r) ∧
    (∀ w, d r w ≠ 0 → ∀ x, join (par r) (par w) x ↔ L r w ⬝ᵥ x = 0) ∧
    ∀ l : Pt K, l ⬝ᵥ par r = 0 ↔ ∃ w, L r w = l := by
  refine ⟨?_, fun w h x => step_three h x, fun l => ⟨fun h => ?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    by_contra n
    exact chord_ne hr n hw
  · have e : l 0 * r 0 ^ 2 + l 1 * (r 0 * r 1) + l 2 * r 1 ^ 2 = 0 := by
      simpa [par, dotProduct, Fin.sum_univ_succ, add_assoc] using h
    by_cases h0 : r 0 = 0
    · have h1 : r 1 ≠ 0 := fun h1 => hr (by ext i; fin_cases i <;> simp [h0, h1])
      have h2 : l 2 = 0 := by simpa [h0, h1] using e
      refine ⟨![-l 1 / r 1, l 0 / r 1], ?_⟩
      ext i; fin_cases i <;> simp [L_apply, chord, h0, h2] <;> field_simp
    · refine ⟨![l 2 / r 0, -(l 1 + r 1 * (l 2 / r 0)) / r 0], ?_⟩
      ext i; fin_cases i <;> simp [L_apply, chord] <;> field_simp
      · linear_combination -e
      · ring
  · rintro ⟨w, rfl⟩
    rw [L_apply, chord_par]
    simp [d, mul_comm]

/-! ### Step 2: a linear map between two lines -/

/-- The plane of all vectors that belong to the line with the coefficients `e`. -/
def plane (e : Pt K) : Submodule K (Pt K) where
  carrier := {x | e ⬝ᵥ x = 0}
  zero_mem' := by simp
  add_mem' := by intro a b (ha : _ = _) (hb : _ = _); simp [dotProduct_add, ha, hb]
  smul_mem' := by intro k a (ha : _ = _); simp [ha]

lemma mem_plane {e x : Pt K} : x ∈ plane e ↔ e ⬝ᵥ x = 0 := Iff.rfl

lemma finrank_plane {e : Pt K} (ne : e ≠ 0) : finrank K (plane e) = 2 := by
  let f : Pt K →ₗ[K] K :=
    { toFun := fun x => e ⬝ᵥ x
      map_add' := by intros; simp [dotProduct_add]
      map_smul' := by intros; simp }
  have nf : f ≠ 0 := by
    intro z
    apply ne
    ext i
    simpa [f] using LinearMap.congr_fun z (Pi.single i 1)
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero nf
  have : LinearMap.ker f = plane e := by ext x; rfl
  rw [this] at h
  simp at h
  omega

/-- The common point of the line `L_r w` and the line `e`, as a linear map to the plane of `e`. -/
def cut (r : Fin 2 → K) (e : Pt K) : (Fin 2 → K) →ₗ[K] plane e where
  toFun w := ⟨crossProduct (L r w) e, by
    rw [mem_plane, dotProduct_comm, cross_apply]
    simp [dotProduct, Fin.sum_univ_succ]; ring⟩
  map_add' := by intros; ext1; simp
  map_smul' := by intros; ext1; simp

lemma cut_left (r w : Fin 2 → K) (e : Pt K) : L r w ⬝ᵥ (cut r e w : Pt K) = 0 := by
  change L r w ⬝ᵥ crossProduct (L r w) e = 0
  simp

/-- The values are not zero when the point of the conic is not on the line `e`. -/
lemma cut_injective {r : Fin 2 → K} {e : Pt K} (h : e ⬝ᵥ par r ≠ 0) :
    Function.Injective (cut r e) := by
  have hr : r ≠ 0 := by rintro rfl; apply h; simp [par, dotProduct, Fin.sum_univ_succ]
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have z : crossProduct (L r w) e = 0 := congrArg Subtype.val hw
  have on : L r w ⬝ᵥ par r = 0 := ((step_one hr).2.2 _).mpr ⟨w, rfl⟩
  have key : (e ⬝ᵥ par r) • L r w = 0 := by
    have : crossProduct (par r) (crossProduct (L r w) e) =
        (e ⬝ᵥ par r) • L r w - (L r w ⬝ᵥ par r) • e := by
      ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_succ] <;> ring
    rw [z, on] at this
    simpa using this.symm
  exact (step_one hr).1 (by rw [(smul_eq_zero.mp key).resolve_left h, map_zero])

/-- Step 2. -/
lemma step_two {r r' : Fin 2 → K} {e e' : Pt K} (h : e ⬝ᵥ par r ≠ 0) (h' : e' ⬝ᵥ par r' ≠ 0) :
    ∃ g : plane e ≃ₗ[K] plane e', ∀ w, g (cut r e w) = cut r' e' w := by
  have ne : e ≠ 0 := by rintro rfl; simp at h
  have ne' : e' ≠ 0 := by rintro rfl; simp at h'
  let A := LinearEquiv.ofInjectiveOfFinrankEq (cut r e) (cut_injective h)
    (by rw [finrank_plane ne]; simp)
  let B := LinearEquiv.ofInjectiveOfFinrankEq (cut r' e') (cut_injective h')
    (by rw [finrank_plane ne']; simp)
  refine ⟨A.symm.trans B, fun w => ?_⟩
  change B (A.symm (A w)) = B w
  rw [A.symm_apply_apply]

/-! ### Step 3: the four matched pairs -/

/-- Two lines through the point with the parameter `w` meet in it. -/
lemma cut_common (r q w : Fin 2 → K) : (cut r (chord q w) w : Pt K) = d r q • par w := by
  change crossProduct (chord r w) (chord q w) = _
  ext i; fin_cases i <;> simp [chord, par, d, cross_apply] <;> ring

lemma chord_comm (u v : Fin 2 → K) : chord u v = chord v u := by
  ext i; fin_cases i <;> simp [chord] <;> ring

/-- Step 3, for the lines `p₄p₅` and `p₅p₆`. The points are `X, Y, H, J`. -/
lemma step_three {u₁ u₂ u₃ u₄ u₅ u₆ : Fin 2 → K}
    (g : plane (chord u₄ u₅) ≃ₗ[K] plane (chord u₅ u₆))
    (hg : ∀ w, g (cut u₁ _ w) = cut u₃ _ w) :
    (∃ X : plane (chord u₄ u₅), chord u₁ u₂ ⬝ᵥ (X : Pt K) = 0 ∧ chord u₂ u₃ ⬝ᵥ (g X : Pt K) = 0 ∧ X = cut u₁ _ u₂) ∧
    (∃ P : plane (chord u₄ u₅), (P : Pt K) = d u₁ u₄ • par u₅ ∧
      (g P : Pt K) = d u₃ u₆ • par u₅) ∧
    (∃ P : plane (chord u₄ u₅), (P : Pt K) = d u₁ u₅ • par u₄ ∧ chord u₃ u₄ ⬝ᵥ (g P : Pt K) = 0) ∧
    (∃ J : plane (chord u₄ u₅), chord u₆ u₁ ⬝ᵥ (J : Pt K) = 0 ∧ (g J : Pt K) = d u₃ u₅ • par u₆ ∧ J = cut u₁ _ u₆) := by
  refine ⟨⟨_, cut_left u₁ u₂ _, ?_, rfl⟩, ⟨cut u₁ _ u₅, cut_common _ _ _, ?_⟩,
    ⟨cut u₁ _ u₄, ?_, ?_⟩, ⟨_, ?_, ?_, rfl⟩⟩
  · rw [hg, chord_comm]; exact cut_left u₃ u₂ _
  · rw [hg, ← cut_common, chord_comm u₅ u₆]
  · rw [← cut_common, chord_comm u₄ u₅]
  · rw [hg]; exact cut_left u₃ u₄ _
  · rw [chord_comm]; exact cut_left u₁ u₆ _
  · rw [hg, ← cut_common]

/-! ### Step 4: the map is a projection -/

/-- Step 4. The two lines have only the point `p` in common, and `g` fixes the vector `p`. -/
lemma step_four {e e' p : Pt K} (ne : e ≠ 0) (g : plane e ≃ₗ[K] plane e') (hp : e ⬝ᵥ p = 0) (np : p ≠ 0)
    (meet : ∀ x, e ⬝ᵥ x = 0 → e' ⬝ᵥ x = 0 → ∃ k : K, x = k • p)
    (fix : (g ⟨p, hp⟩ : Pt K) = p) {w : Pt K} (hw : e ⬝ᵥ w = 0) (nw : ∀ k : K, w ≠ k • p) :
    ∃ O : Pt K, O ≠ 0 ∧ ∀ v : plane e, (∀ k : K, (v : Pt K) ≠ k • p) →
      (∃ μ : K, μ ≠ 0 ∧ (v : Pt K) - g v = μ • O) ∧ Apart (g v : Pt K) v := by
  refine ⟨w - g ⟨w, hw⟩, fun z => ?_, fun v hv => ⟨?_, fun k hk => ?_⟩⟩
  · obtain ⟨k, hk⟩ := meet w hw (by rw [sub_eq_zero.mp z]; exact (g ⟨w, hw⟩).2)
    exact nw k hk
  · -- `v = μw + νp`
    have cr : crossProduct w p ≠ 0 := cross_ne np nw
    have : ∃ μ ν : K, (v : Pt K) = μ • w + ν • p := by
      obtain ⟨c, hc⟩ : ∃ c : K, c • crossProduct w p = e :=
        ((Arche.Lessons.ProjectivePlanes.OverField.solutions w p
          (crossProduct_ne_zero_iff_linearIndependent.mp cr)).2 e).mp
          ⟨by rw [dotProduct_comm]; exact hw, by rw [dotProduct_comm]; exact hp⟩
      have nc : c ≠ 0 := by rintro rfl; exact ne (by rw [← hc, zero_smul])
      have h : e ⬝ᵥ (v : Pt K) = 0 := v.2
      generalize (v : Pt K) = y at h ⊢
      rw [← hc, smul_dotProduct, smul_eq_mul] at h
      exact (join_iff cr y).mpr ((mul_eq_zero.mp h).resolve_left nc)
    obtain ⟨μ, ν, hμ⟩ := this
    have hv' : v = μ • ⟨w, hw⟩ + ν • ⟨p, hp⟩ := Subtype.ext hμ
    refine ⟨μ, ?_, ?_⟩
    · rintro rfl
      exact hv ν (by simpa using hμ)
    · have hg : (g v : Pt K) = μ • (g ⟨w, hw⟩ : Pt K) + ν • p := by
        rw [hv', map_add, map_smul, map_smul]
        simp [fix]
      rw [hg, hμ, smul_sub]; abel
  · -- a common point of the two lines would be `p`
    have nk : k ≠ 0 := by
      rintro rfl
      have : g v = 0 := Subtype.ext (by simpa using hk)
      exact hv 0 (by simp [(map_eq_zero_iff g g.injective).mp this])
    obtain ⟨m, hm⟩ := meet v v.2 (by
      have := (g v).2
      rw [mem_plane, hk, dotProduct_smul, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left nk)
    exact hv m hm

/-! ### Step 5: the centre is the third intersection -/

/-- Two different lines have one common point. -/
lemma common {l m v x : Pt K} (h : crossProduct l m ≠ 0) (nv : v ≠ 0) (lv : l ⬝ᵥ v = 0)
    (mv : m ⬝ᵥ v = 0) (lx : l ⬝ᵥ x = 0) (mx : m ⬝ᵥ x = 0) : ∃ k : K, x = k • v := by
  have S := (Arche.Lessons.ProjectivePlanes.OverField.solutions l m
    (crossProduct_ne_zero_iff_linearIndependent.mp h)).2
  obtain ⟨i, hi⟩ := (S v).mp ⟨lv, mv⟩
  obtain ⟨j, hj⟩ := (S x).mp ⟨lx, mx⟩
  have ni : i ≠ 0 := by rintro rfl; exact nv (by rw [← hi, zero_smul])
  exact ⟨j / i, by rw [← hi, smul_smul, div_mul_cancel₀ _ ni, hj]⟩

/-- Two sides of the hexagon are different lines if an end of the first is not on the second. -/
lemma sides {a b u v : Fin 2 → K} (ab : d a b ≠ 0) (ua : d u a ≠ 0) (va : d v a ≠ 0) :
    crossProduct (chord a b) (chord u v) ≠ 0 := by
  refine cross_ne (chord_ne (ne_zero_of_d ua).1 (ne_zero_of_d va).1) fun k hk => ?_
  have h := congrArg (· ⬝ᵥ par a) hk
  simp only [smul_dotProduct, chord_par, smul_eq_mul] at h
  have z : d a a = 0 := by simp [d, mul_comm]
  rw [z, zero_mul] at h
  have k0 := (mul_eq_zero.mp h.symm).resolve_right (mul_ne_zero ua va)
  exact chord_ne (ne_zero_of_d ab).1 (ne_zero_of_d ab).2 (by rw [hk, k0, zero_smul])

/-- Step 5, in the coordinates of the normal form. -/
lemma step_five (u : Fin 6 → Fin 2 → K) (h : ∀ i j, i ≠ j → d (u i) (u j) ≠ 0) :
    ∃ T : Pt K, T ≠ 0 ∧ ∀ x : Pt K,
      ((chord (u 0) (u 1) ⬝ᵥ x = 0 ∧ chord (u 3) (u 4) ⬝ᵥ x = 0) ∨
       (chord (u 1) (u 2) ⬝ᵥ x = 0 ∧ chord (u 4) (u 5) ⬝ᵥ x = 0) ∨
       (chord (u 2) (u 3) ⬝ᵥ x = 0 ∧ chord (u 5) (u 0) ⬝ᵥ x = 0)) → T ⬝ᵥ x = 0 := by
  have H (i j : Fin 6) (ij : i ≠ j := by decide) := h i j ij
  have nu (i : Fin 6) : u i ≠ 0 := by
    have : ∃ j, i ≠ j := by fin_cases i <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
    obtain ⟨j, hj⟩ := this
    exact (ne_zero_of_d (h i j hj)).1
  have h₁ : chord (u 3) (u 4) ⬝ᵥ par (u 0) ≠ 0 := by
    rw [chord_par]; exact mul_ne_zero (H 3 0) (H 4 0)
  have h₃ : chord (u 4) (u 5) ⬝ᵥ par (u 2) ≠ 0 := by
    rw [chord_par]; exact mul_ne_zero (H 4 2) (H 5 2)
  obtain ⟨g₀, hg₀⟩ := step_two h₁ h₃
  have self (a b : Fin 2 → K) : chord a b ⬝ᵥ par a = 0 ∧ chord a b ⬝ᵥ par b = 0 := by
    simp [chord_par, d, mul_comm]
  obtain ⟨⟨X, X₁, X₂, X₃⟩, ⟨P, P₁, P₂⟩, ⟨R, R₁, R₂⟩, ⟨J, J₁, J₂, J₃⟩⟩ :=
    step_three (u₂ := u 1) g₀ hg₀
  -- Multiply by a constant so that the vector `p₅` is fixed.
  have nc : d (u 0) (u 3) / d (u 2) (u 5) ≠ 0 := div_ne_zero (H 0 3) (H 2 5)
  let g := g₀.trans (LinearEquiv.smulOfNeZero K (plane (chord (u 4) (u 5))) _ nc)
  have gv (v) : (g v : Pt K) = (d (u 0) (u 3) / d (u 2) (u 5)) • (g₀ v : Pt K) := rfl
  have fix : (g ⟨par (u 4), (self (u 3) (u 4)).2⟩ : Pt K) = par (u 4) := by
    have e : P = d (u 0) (u 3) • ⟨par (u 4), (self (u 3) (u 4)).2⟩ := Subtype.ext P₁
    have := gv P
    rw [P₂, smul_smul, div_mul_cancel₀ _ (H 2 5), e, map_smul] at this
    exact smul_right_injective _ (H 0 3) this
  have meet (x : Pt K) (a : chord (u 3) (u 4) ⬝ᵥ x = 0) (b : chord (u 4) (u 5) ⬝ᵥ x = 0) :
      ∃ k : K, x = k • par (u 4) :=
    common (sides (H 3 4) (H 4 3) (H 5 3)) (par_ne (nu 4)) (self _ _).2 (self _ _).1 a b
  -- A nonzero point on a line that does not contain `p₅` is not `p₅`.
  have off {l x : Pt K} (nx : x ≠ 0) (lx : l ⬝ᵥ x = 0) (l5 : l ⬝ᵥ par (u 4) ≠ 0) (k : K) :
      x ≠ k • par (u 4) := by
    rintro rfl
    rw [dotProduct_smul, smul_eq_mul] at lx
    exact nx (by rw [(mul_eq_zero.mp lx).resolve_right l5, zero_smul])
  have c1 : chord (u 0) (u 1) ⬝ᵥ par (u 4) ≠ 0 := by
    rw [chord_par]; exact mul_ne_zero (H 0 4) (H 1 4)
  have c2 : chord (u 2) (u 3) ⬝ᵥ par (u 4) ≠ 0 := by
    rw [chord_par]; exact mul_ne_zero (H 2 4) (H 3 4)
  have c3 : chord (u 5) (u 0) ⬝ᵥ par (u 4) ≠ 0 := by
    rw [chord_par]; exact mul_ne_zero (H 5 4) (H 0 4)
  have nz {w : Fin 2 → K} (nw : w ≠ 0) : (cut (u 0) (chord (u 3) (u 4)) w : Pt K) ≠ 0 := by
    intro z
    exact nw (cut_injective h₁ (by rw [map_zero]; exact Subtype.ext z))
  have nX : (X : Pt K) ≠ 0 := by rw [X₃]; exact nz (nu 1)
  have nJ : (J : Pt K) ≠ 0 := by rw [J₃]; exact nz (nu 5)
  have nR : (R : Pt K) ≠ 0 := by rw [R₁]; exact smul_ne_zero (H 0 4) (par_ne (nu 3))
  have hR : chord (u 2) (u 3) ⬝ᵥ (R : Pt K) = 0 := by rw [R₁, dotProduct_smul, (self _ _).2, smul_zero]
  obtain ⟨O, nO, proj⟩ := step_four (chord_ne (nu 3) (nu 4)) g (self _ _).2 (par_ne (nu 4))
    meet fix R.2 (off nR hR c2)
  -- `O` is on every line that contains `v` and `g v`.
  have onO {l : Pt K} {v : plane (chord (u 3) (u 4))} (hv : ∀ k : K, (v : Pt K) ≠ k • par (u 4))
      (a : l ⬝ᵥ (v : Pt K) = 0) (b : l ⬝ᵥ (g v : Pt K) = 0) : l ⬝ᵥ O = 0 := by
    obtain ⟨⟨μ, nμ, e⟩, -⟩ := proj v hv
    have := congrArg (l ⬝ᵥ ·) e
    simp only [dotProduct_sub, a, b, dotProduct_smul, smul_eq_mul, sub_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left nμ
  have O₁ : chord (u 2) (u 3) ⬝ᵥ O = 0 :=
    onO (off nR hR c2) hR (by rw [gv, dotProduct_smul, R₂, smul_zero])
  have O₂ : chord (u 5) (u 0) ⬝ᵥ O = 0 :=
    onO (off nJ J₁ c3) J₁ (by rw [gv, J₂, dotProduct_smul, dotProduct_smul, (self _ _).1]; simp)
  -- The line through `X` and `Y = g X`.
  have ap := (proj X (off nX X₁ c1)).2
  have T₁ : crossProduct (g X : Pt K) X ⬝ᵥ (X : Pt K) = 0 := by rw [dotProduct_comm]; simp
  have T₂ : crossProduct (g X : Pt K) X ⬝ᵥ (g X : Pt K) = 0 := by rw [dotProduct_comm]; simp
  have nY : (g X : Pt K) ≠ 0 := by simpa using ap 0
  refine ⟨crossProduct (g X : Pt K) X, cross_ne nX ap, fun x hx => ?_⟩
  rcases hx with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · obtain ⟨k, rfl⟩ := common (sides (H 0 1) (H 3 0) (H 4 0)) nX X₁ X.2 a b
    rw [dotProduct_smul, T₁, smul_zero]
  · obtain ⟨k, rfl⟩ := common (sides (H 1 2) (H 4 1) (H 5 1)) nY
      (by rw [gv, dotProduct_smul, X₂, smul_zero]) (g X).2 a b
    rw [dotProduct_smul, T₂, smul_zero]
  · obtain ⟨k, rfl⟩ := common (sides (H 2 3) (H 5 2) (H 0 2)) nO O₁ O₂ a b
    rw [dotProduct_smul, onO (off nX X₁ c1) T₁ T₂, smul_zero]

/-- geo.projective.pascal.proof-by-projection. The statement is that of the older certificate
`ProjectivePlanes.Pascal.hexagon`, with the vertices `p, A, B, C, D, E`, but for every field `K`. -/
theorem pascal (F : QuadraticForm K (Pt K)) (p A B C D E : Pt K)
    (np : p ≠ 0) (smooth : F.polarBilin p ≠ 0)
    (irr : ¬ ∃ l m : Pt K →ₗ[K] K, ∀ x, F x = l x * m x)
    (onF : ∀ x ∈ [A, B, C, D, E, p], F x = 0)
    (distinct : [A, B, C, D, E, p].Pairwise Apart) :
    ∃ L : Pt K →ₗ[K] K, L ≠ 0 ∧ ∀ x ≠ 0,
      ((join p A x ∧ join C D x) ∨ (join A B x ∧ join D E x) ∨
      (join B C x ∧ join p E x)) → L x = 0 := by
  obtain ⟨T, c, nc, eq⟩ := NormalForm.step_one F p np (onF p (by simp)) smooth irr
  have symm {x y : Pt K} (ny : y ≠ 0) (h : Apart x y) : Apart y x := by
    rintro k rfl
    have nk : k ≠ 0 := by rintro rfl; simp at ny
    exact h k⁻¹ (by rw [inv_smul_smul₀ nk])
  simp at distinct
  have nA : A ≠ 0 := by simpa using distinct.1.1 0
  have nB : B ≠ 0 := by simpa using distinct.2.1.1 0
  have nC : C ≠ 0 := by simpa using distinct.2.2.1.1 0
  have nD : D ≠ 0 := by simpa using distinct.2.2.2.1.1 0
  have nE : E ≠ 0 := by simpa using distinct.2.2.2.2 0
  -- The six points and their parameters.
  let V : Fin 6 → Pt K := ![p, A, B, C, D, E]
  have nV (i) : V i ≠ 0 := by fin_cases i <;> assumption
  have FV (i) : F (V i) = 0 := by fin_cases i <;> exact onF _ (by simp [V])
  have lt (i j) (ij : i < j) : Apart (V i) (V j) ∨ Apart (V j) (V i) := by
    fin_cases i <;> fin_cases j <;> simp [V] at ij ⊢ <;> tauto
  have par_of (i) : ∃ u : Fin 2 → K, u ≠ 0 ∧ ∃ k : K, k ≠ 0 ∧ T (V i) = k • par u := by
    apply par_onto (by simpa using nV i)
    have := eq (V i)
    rw [FV] at this
    exact (mul_eq_zero.mp this.symm).resolve_left nc
  choose u hu k nk e using par_of
  have h (i j) (ij : i ≠ j) : d (u i) (u j) ≠ 0 := by
    have ap : Apart (V i) (V j) := by
      rcases lt_or_gt_of_ne ij with o | o
      · exact (lt i j o).elim id (symm (nV i))
      · exact (lt j i o).elim (symm (nV i)) id
    intro z
    obtain ⟨r, hr⟩ := (d_eq_zero (hu j)).mp z
    apply ap (k i * r ^ 2 / k j)
    apply T.injective
    rw [map_smul, e, e, ← hr, par_smul, smul_smul, smul_smul, div_mul_cancel₀ _ (nk j)]
  obtain ⟨t, nt, ht⟩ := step_five u h
  let L : Pt K →ₗ[K] K :=
    { toFun := fun x => t ⬝ᵥ T x
      map_add' := by intros; simp [dotProduct_add]
      map_smul' := by intros; simp }
  refine ⟨L, fun z => nt ?_, fun x _ hx => ht (T x) ?_⟩
  · ext i
    simpa [L] using LinearMap.congr_fun z (T.symm (Pi.single i 1))
  have side (i j) (ij : i ≠ j) (hj : join (V i) (V j) x) : chord (u i) (u j) ⬝ᵥ T x = 0 := by
    obtain ⟨a, b, rfl⟩ := hj
    rw [← NormalForm.step_three (h i j ij)]
    exact ⟨a * k i, b * k j, by rw [map_add, map_smul, map_smul, e, e, smul_smul, smul_smul]⟩
  rcases hx with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨side 0 1 (by decide) a, side 3 4 (by decide) b⟩
  · exact .inr (.inl ⟨side 1 2 (by decide) a, side 4 5 (by decide) b⟩)
  · exact .inr (.inr ⟨side 2 3 (by decide) a, by rw [chord_comm]; exact side 0 5 (by decide) b⟩)

end Arche.Lessons.Conics.PascalProjection
