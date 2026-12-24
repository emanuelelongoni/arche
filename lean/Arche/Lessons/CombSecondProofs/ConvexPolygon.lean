import Arche.Lessons.CombSecondProofs.CupsCaps
import Arche.Lessons.Ramsey.HappyEnding

open Finset
namespace Arche.Lessons.CombSecondProofs.ConvexPolygon
open Arche.Lessons.CombSecondProofs.CupsCaps

/-- The slopes of a cup increase from any place to any later one. -/
lemma slopes_le {r : ℕ} {p : ℕ → Plane} (hp : IsCup r p) {i j : ℕ} (ij : i ≤ j) (hj : j + 1 < r) :
    slopeOf (p i) (p (i+1)) ≤ slopeOf (p j) (p (j+1)) := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (hp.2 j hj).le

/-- A number between the slope before `p i` and the slope after it. -/
lemma between {r : ℕ} {p : ℕ → Plane} (hp : IsCup r p) (i : ℕ) :
    ∃ σ : ℝ, (∀ h, h + 1 = i → i < r → slopeOf (p h) (p (h+1)) < σ) ∧
      (i + 1 < r → σ < slopeOf (p i) (p (i+1))) := by
  cases i with
  | zero => exact ⟨slopeOf (p 0) (p 1) - 1, by intro h hh; omega, fun _ => by simp⟩
  | succ i =>
    by_cases h : i + 2 < r
    · obtain ⟨σ, a, b⟩ := exists_between (hp.2 i h)
      exact ⟨σ, fun j hj _ => by obtain rfl : j = i := by omega
                                 exact a, fun _ => b⟩
    · exact ⟨slopeOf (p i) (p (i+1)) + 1, fun j hj _ => by
        obtain rfl : j = i := by omega
        simp, fun h' => absurd h' h⟩

/-- The rise of a segment is its slope times its run. -/
lemma rise {a b : Plane} (h : a.1 < b.1) : b.2 - a.2 = slopeOf a b * (b.1 - a.1) := by
  rw [slopeOf, div_mul_cancel₀ _ (by linarith)]

/-- Step 1, the points on the right of `p i` lie above the line with the slope `σ`. -/
lemma above_right {r : ℕ} {p : ℕ → Plane} (hp : IsCup r p) {i : ℕ} {σ : ℝ}
    (hs : i + 1 < r → σ < slopeOf (p i) (p (i+1))) {j : ℕ} (ij : i < j) (hj : j < r) :
    σ * ((p j).1 - (p i).1) < (p j).2 - (p i).2 := by
  have step (h : ℕ) (ih : i ≤ h) (hr : h + 1 < r) :
      σ * ((p (h+1)).1 - (p h).1) < (p (h+1)).2 - (p h).2 := by
    rw [rise (hp.1 h hr)]
    exact mul_lt_mul_of_pos_right ((hs (by omega)).trans_le (slopes_le hp ih hr))
      (sub_pos.mpr (hp.1 h hr))
  induction j, ij using Nat.le_induction with
  | base => exact step i le_rfl hj
  | succ j ij ih => linarith [ih (by omega), step j (by omega) hj]

/-- Step 1, the points on the left of `p i` lie above the same line. -/
lemma above_left {r : ℕ} {p : ℕ → Plane} (hp : IsCup r p) {i : ℕ} {σ : ℝ} (hi : i < r)
    (hs : ∀ h, h + 1 = i → i < r → slopeOf (p h) (p (h+1)) < σ) (d : ℕ) :
    ∀ j, j + d + 1 = i → (p i).2 - (p j).2 < σ * ((p i).1 - (p j).1) := by
  have step (h : ℕ) (ih : h + 1 ≤ i) :
      (p (h+1)).2 - (p h).2 < σ * ((p (h+1)).1 - (p h).1) := by
    rw [rise (hp.1 h (by omega))]
    refine mul_lt_mul_of_pos_right ?_ (sub_pos.mpr (hp.1 h (by omega)))
    obtain ⟨g, rfl⟩ : ∃ g, i = g + 1 := ⟨i-1, by omega⟩
    exact (slopes_le hp (by omega) hi).trans_lt (hs g rfl hi)
  induction d with
  | zero => rintro j rfl; exact step j le_rfl
  | succ d ih =>
    intro j hj
    linarith [ih (j+1) (by omega), step j (by omega)]

/-- Step 1. The points of a cup are in convex position. -/
lemma cup_position [DecidableEq Plane] {r : ℕ} {p : ℕ → Plane} (hp : IsCup r p) :
    Position ((range r).image p) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  have hi := mem_range.mp hi
  obtain ⟨σ, lo, up⟩ := between hp i
  apply one_side (-σ) 1
  intro y hy ne
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  have hj := mem_range.mp hj
  rcases lt_trichotomy i j with l | rfl | l
  · linarith [above_right hp up l hj]
  · exact absurd rfl ne
  · linarith [above_left hp hi lo (i-j-1) j (by omega)]

/-- A linear change of coordinates preserves convex hulls. -/
lemma position_of_map {E : Type*} [AddCommGroup E] [Module ℝ E] (e : Plane ≃ₗ[ℝ] E)
    {Q : Finset Plane} (h : ∀ x ∈ Q, e x ∉ convexHull ℝ ((e '' (Q : Set Plane)) \ {e x})) :
    Position Q := by
  intro x hx m
  apply h x hx
  have m' := Set.mem_image_of_mem e m
  have img : e '' convexHull ℝ ((Q : Set Plane) \ {x}) =
      convexHull ℝ (e '' ((Q : Set Plane) \ {x})) := e.toLinearMap.image_convexHull _
  rw [img, Set.image_sdiff e.injective, Set.image_singleton] at m'
  exact m'

/-- The reflection that turns caps into cups. -/
def reflect : Plane ≃ₗ[ℝ] Plane := (LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.neg ℝ)

/-- Step 1. The points of a cap are in convex position. -/
lemma cap_position [DecidableEq Plane] {r : ℕ} {p : ℕ → Plane} (hp : IsCap r p) :
    Position ((range r).image p) := by
  have s (a b : Plane) : slopeOf (reflect a) (reflect b) = - slopeOf a b := by
    simp only [slopeOf, reflect, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
      LinearEquiv.neg_apply]
    ring
  have cup : IsCup r (reflect ∘ p) :=
    ⟨fun i hi => hp.1 i hi, fun i hi => by
      simpa only [Function.comp, s, neg_lt_neg_iff] using hp.2 i hi⟩
  have pos := cup_position cup
  apply position_of_map reflect
  intro x hx
  have := pos (reflect x) (by rw [← image_image]; exact mem_image_of_mem _ hx)
  rwa [← image_image, coe_image] at this

/-- The change of coordinates `(x, y) ↦ (x + t y, y)`. -/
def shear (t : ℝ) : Plane ≃ₗ[ℝ] Plane where
  toFun z := (z.1 + t * z.2, z.2)
  invFun z := (z.1 - t * z.2, z.2)
  map_add' a b := by ext <;> simp; ring
  map_smul' c a := by ext <;> simp; ring
  left_inv a := by ext <;> simp
  right_inv a := by ext <;> simp

/-- Step 2. Only finitely many shears give two of the points the same first coordinate. -/
lemma exists_shear (P : Finset Plane) :
    ∃ t : ℝ, ∀ a ∈ P, ∀ b ∈ P, (shear t a).1 = (shear t b).1 → a = b := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((P ×ˢ P).image fun z => -(z.1.1 - z.2.1) / (z.1.2 - z.2.2))
  refine ⟨t, fun a ha b hb e => ?_⟩
  have e : a.1 + t * a.2 = b.1 + t * b.2 := e
  by_cases h : a.2 = b.2
  · rw [h] at e
    exact Prod.ext (by linarith) h
  · refine absurd (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, ?_⟩) ht
    change -(a.1 - b.1) / (a.2 - b.2) = t
    rw [div_eq_iff (sub_ne_zero.mpr h)]
    linarith

/-- A linear change of coordinates preserves lines. -/
lemma collinear_of_map (e : Plane ≃ₗ[ℝ] Plane) {a b c : Plane}
    (h : Collinear ℝ ({e a, e b, e c} : Set Plane)) : Collinear ℝ ({a, b, c} : Set Plane) := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := e a) (by simp)).mp h
  refine (collinear_iff_of_mem (p₀ := a) (by simp)).mpr ⟨e.symm v, fun q hq => ?_⟩
  obtain ⟨s, hs⟩ := hv (e q) (by rcases hq with rfl | rfl | rfl <;> simp)
  refine ⟨s, e.injective ?_⟩
  simpa using hs

/-- Step 2. After a change of coordinates there is a cup or a cap with `n` points. -/
lemma polygon (n : ℕ) (hn : 3 ≤ n) (P : Finset Plane) (hg : General P)
    (hc : (2*n-4).choose (n-2) + 1 ≤ P.card) : ∃ Q ⊆ P, Q.card = n ∧ Position Q := by
  classical
  obtain ⟨t, ht⟩ := exists_shear P
  let e := shear t
  let P' := P.image e
  have s' : Spread P' := by
    intro a ha b hb h
    obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
    rw [ht a ha' b hb' h]
  have g' : General P' := by
    intro a ha b hb c hc ab ac bc h
    obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
    obtain ⟨c, hc', rfl⟩ := mem_image.mp hc
    exact hg a ha' b hb' c hc' (fun h => ab (by rw [h])) (fun h => ac (by rw [h]))
      (fun h => bc (by rw [h])) (collinear_of_map e h)
  have c' : (n+n-4).choose (n-2) + 1 ≤ P'.card := by
    rwa [card_image_of_injective _ e.injective, ← two_mul]
  -- the chain in the new coordinates, brought back to the old ones
  have back (p : ℕ → Plane) (inc : ∀ i, i + 1 < n → (p i).1 < (p (i+1)).1)
      (m : ∀ i < n, p i ∈ P') (pos : Position ((range n).image p)) :
      ∃ Q ⊆ P, Q.card = n ∧ Position Q := by
    refine ⟨((range n).image p).image e.symm, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      obtain ⟨a, ha, h⟩ := mem_image.mp (m i (mem_range.mp hi))
      rw [← h, e.symm_apply_apply]
      exact ha
    · rw [card_image_of_injective _ e.symm.injective, card_image_of_injOn (chain_injOn inc),
        card_range]
    · apply position_of_map e
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      rw [e.apply_symm_apply, coe_image, Set.image_image]
      simpa using pos y hy
  rcases cups_caps n n (by omega) (by omega) P' s' g' c' with ⟨p, hp, m⟩ | ⟨p, hp, m⟩
  · exact back p hp.1 m (cup_position hp)
  · exact back p hp.1 m (cap_position hp)

/-- The remark on `n = 4`: the cited theorem on five points, carried over to pairs of numbers. -/
lemma five_points (P : Finset Plane) (hg : General P) (hc : P.card = 5) :
    ∃ Q ⊆ P, Q.card = 4 ∧ Position Q := by
  classical
  let e : Plane ≃ₗ[ℝ] (Fin 2 → ℝ) := (LinearEquiv.finTwoArrow ℝ ℝ).symm
  have g : Ramsey.HappyEnding.General (P.image e) := by
    intro x hx y hy ne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
      (b.2 - a.2) • LinearMap.proj 0 - (b.1 - a.1) • LinearMap.proj 1
    have fe (z : Plane) : f (e z) = (b.2 - a.2) * z.1 - (b.1 - a.1) * z.2 := by
      simp [f, e]
    refine ⟨f, by rw [fe, fe]; ring, fun z hz za zb h => ?_⟩
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
    have ab : a ≠ b := fun h => ne (by rw [h])
    refine hg a ha b hb c hc ab (fun h => za (by rw [h])) (fun h => zb (by rw [h])) ?_
    rw [fe, fe] at h
    refine (collinear_iff_of_mem (p₀ := a) (by simp)).mpr ⟨b - a, ?_⟩
    rintro q (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · by_cases h1 : b.1 - a.1 = 0
      · have h2 : b.2 - a.2 ≠ 0 := fun h2 => ab (Prod.ext (by linarith) (by linarith))
        refine ⟨(q.2 - a.2) / (b.2 - a.2), Prod.ext ?_ ?_⟩ <;>
          simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        · rw [h1] at h ⊢
          have := mul_left_cancel₀ h2 (by linarith : (b.2 - a.2) * q.1 = (b.2 - a.2) * a.1)
          linarith
        · field_simp; ring
      · refine ⟨(q.1 - a.1) / (b.1 - a.1), Prod.ext ?_ ?_⟩ <;>
          simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        · field_simp; ring
        · field_simp; linarith
  obtain ⟨T, sub, cT, pos⟩ := Ramsey.HappyEnding.five g
    (by rw [card_image_of_injective _ e.injective, hc])
  obtain ⟨Q, hQ, rfl⟩ := subset_image_iff.mp sub
  rw [card_image_of_injective _ e.injective] at cT
  refine ⟨Q, hQ, cT, position_of_map e fun x hx => ?_⟩
  have := pos (e x) (mem_image_of_mem _ hx)
  rwa [coe_image] at this

/-- comb.second-proofs.convex-polygon.proof. The theorem, its numbers for `n = 3` and `n = 4`, and
the comparison with five points. -/
theorem convex_polygon :
    (∀ n : ℕ, 3 ≤ n → ∀ P : Finset Plane, General P → (2*n-4).choose (n-2) + 1 ≤ P.card →
      ∃ Q ⊆ P, Q.card = n ∧ Position Q) ∧
    (2*3-4).choose (3-2) + 1 = 3 ∧ (2*4-4).choose (4-2) + 1 = 7 ∧
    ∀ P : Finset Plane, General P → P.card = 5 → ∃ Q ⊆ P, Q.card = 4 ∧ Position Q :=
  ⟨polygon, by decide, by decide, five_points⟩

end Arche.Lessons.CombSecondProofs.ConvexPolygon
