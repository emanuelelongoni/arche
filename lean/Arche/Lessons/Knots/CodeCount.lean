import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! Helpers for `CodeFaces`: the part of the argument that is linear algebra over the field with two
elements. `H` is the set of ends of a connected part, `V` its crossings, `e` and `r` the two maps
of the code, `r'` the inverse of `r`, and `fc h` the face walk of the corner of `h`. The only input
from the plane is `Colours`: each even set of edges comes from a colouring of the walks. -/
namespace Arche.Lessons.Knots.CodeCount

noncomputable section

local notation "𝔽" => ZMod 2

/-- A connected code: ends `φ (v, k)`, a pairing `e`, and the turn `r`. -/
structure Part (V H : Type*) where
  φ : V × Fin 4 ≃ H
  e : H → H
  r : H → H
  r' : H → H
  e_e : ∀ h, e (e h) = h
  e_ne : ∀ h, e h ≠ h
  r_φ : ∀ v k, r (φ (v, k)) = φ (v, k + 1)
  r_r' : ∀ h, r (r' h) = h
  conn : ∀ g : H → 𝔽, (∀ h, g (e h) = g h) → (∀ h, g (r h) = g h) → ∀ h h', g h = g h'

theorem two_eq {a b : 𝔽} : a + b = 0 ↔ a = b := by revert a b; decide
theorem self_add (a : 𝔽) : a + a = 0 := two_eq.2 rfl

namespace Part

variable {V H W : Type*} [Fintype V] [Fintype H] [LinearOrder H] [Fintype W] [DecidableEq V]
  [DecidableEq W] (P : Part V H) (fc : H → W)

omit [Fintype V] [Fintype H] [LinearOrder H] [DecidableEq V] in
theorem r'_φ (v : V) (k : Fin 4) : P.r' (P.φ (v, k)) = P.φ (v, k - 1) := by
  obtain ⟨⟨v', k'⟩, h⟩ := P.φ.surjective (P.r' (P.φ (v, k)))
  have := P.r_r' (P.φ (v, k))
  rw [← h, r_φ, P.φ.apply_eq_iff_eq, Prod.mk.injEq] at this
  rw [← h, this.1, ← this.2, add_sub_cancel_right]

/-- The crossing of an end. -/
def at' (h : H) : V := (P.φ.symm h).1

/-- A set of edges, given by its characteristic function on ends, is even if each crossing has an
even number of ends in it. -/
def Even (z : H → 𝔽) : Prop := (∀ h, z (P.e h) = z h) ∧ ∀ v, ∑ k, z (P.φ (v, k)) = 0

/-- The edges: each one is named by the smaller one of its two ends. -/
abbrev Edge := {h : H // h < P.e h}

/-- The set of edges as a function on ends. -/
def ext (x : P.Edge → 𝔽) (h : H) : 𝔽 :=
  if l : h < P.e h then x ⟨h, l⟩ else x ⟨P.e h, by
    rw [P.e_e]; exact lt_of_le_of_ne (not_lt.1 l) (P.e_ne h)⟩

omit [Fintype V] [Fintype H] [DecidableEq V] in
theorem ext_e (x : P.Edge → 𝔽) (h : H) : P.ext x (P.e h) = P.ext x h := by
  unfold ext
  rcases lt_or_gt_of_ne (P.e_ne h) with l | l
  · simp [P.e_e, l, l.not_gt]
  · simp [P.e_e, l, l.not_gt]

omit [Fintype V] [Fintype H] [DecidableEq V] in
theorem ext_restrict {z : H → 𝔽} (hz : ∀ h, z (P.e h) = z h) :
    P.ext (fun x : P.Edge => z x.1) = z := by
  funext h; unfold ext; split_ifs <;> simp [hz]

omit [Fintype V] [DecidableEq V] in
/-- A sum over all ends, taken edge by edge. -/
theorem sum_edges {M : Type*} [AddCommMonoid M] (g : H → M) :
    ∑ x : P.Edge, (g x.1 + g (P.e x.1)) = ∑ h, g h := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h => h < P.e h) g,
    Finset.sum_add_distrib]
  congr 1
  · exact (Finset.sum_subtype _ (by simp) g).symm
  · refine Finset.sum_bij (fun x _ => P.e x.1) ?_ ?_ ?_ ?_
    · intro x _; simp [P.e_e, x.2.le]
    · intro x _ y _ h; exact Subtype.ext (by simpa [P.e_e] using congrArg P.e h)
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hh
      exact ⟨⟨P.e h, by rw [P.e_e]; exact lt_of_le_of_ne hh (P.e_ne h)⟩, by simp, P.e_e h⟩
    · intro _ _; rfl

omit [DecidableEq V] in
/-- There are `4n` ends and so `2n` edges. -/
theorem card_edge : Fintype.card P.Edge = 2 * Fintype.card V := by
  have h1 := P.sum_edges fun _ => 1
  have h2 := Fintype.card_congr P.φ
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
    Fintype.card_fin] at h1 h2
  omega

/-- The matrix of the `n` equations: the number of ends of an edge at a crossing. -/
def eqs : Matrix V P.Edge 𝔽 := Matrix.of fun v x =>
  (if P.at' x.1 = v then 1 else 0) + if P.at' (P.e x.1) = v then 1 else 0

theorem eqs_mulVec (x : P.Edge → 𝔽) (v : V) :
    P.eqs.mulVec x v = ∑ k, P.ext x (P.φ (v, k)) := by
  have h1 := P.sum_edges fun h => if P.at' h = v then P.ext x h else 0
  have h2 : ∑ h, (if P.at' h = v then P.ext x h else 0) = ∑ k, P.ext x (P.φ (v, k)) := by
    rw [← P.φ.sum_comp, Fintype.sum_prod_type]
    simp [at', Finset.sum_ite_irrel]
  rw [← h2, ← h1]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : P.ext x y.1 = x y := by simp [ext, y.2]
  rw [P.ext_e, this]
  simp only [eqs, Matrix.of_apply]
  split_ifs <;> simp [← two_mul]

omit [Fintype H] in
theorem eqs_transpose (c : V → 𝔽) (x : P.Edge) :
    P.eqs.transpose.mulVec c x = c (P.at' x.1) + c (P.at' (P.e x.1)) := by
  simp [Matrix.mulVec, dotProduct, eqs, add_mul, Finset.sum_add_distrib]

/-- The even sets as a vector space. -/
abbrev evenSpace : Submodule 𝔽 (P.Edge → 𝔽) := LinearMap.ker P.eqs.mulVecLin

theorem mem_evenSpace (x : P.Edge → 𝔽) : x ∈ P.evenSpace ↔ P.Even (P.ext x) := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  simp only [eqs_mulVec, Pi.zero_apply]
  exact ⟨fun h => ⟨P.ext_e x, h⟩, fun h => h.2⟩

/-- A subspace of functions that consists of the two constant ones has dimension one. -/
theorem finrank_constants {X : Type*} [Nonempty X] (U : Submodule 𝔽 (X → 𝔽))
    (h : ∀ c, c ∈ U ↔ ∀ x y, c x = c y) : Module.finrank 𝔽 U = 1 := by
  have : U = Submodule.span 𝔽 {fun _ => 1} := by
    ext c
    rw [h, Submodule.mem_span_singleton]
    constructor
    · intro hc
      obtain ⟨x⟩ := ‹Nonempty X›
      exact ⟨c x, funext fun y => by simp [hc x y]⟩
    · rintro ⟨a, rfl⟩ x y; rfl
  rw [this, finrank_span_singleton]
  intro h0
  obtain ⟨x⟩ := ‹Nonempty X›
  exact one_ne_zero (congrFun h0 x)

/-- Step 1. The only relations between the equations are the empty one and the sum of all, so their
rank is `n - 1` and the even sets have dimension `n + 1`. -/
theorem finrank_evenSpace [Nonempty V] :
    Module.finrank 𝔽 P.evenSpace = Fintype.card V + 1 := by
  have h1 : Module.finrank 𝔽 (LinearMap.ker P.eqs.transpose.mulVecLin) = 1 := by
    refine finrank_constants _ fun c => ?_
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
    simp only [eqs_transpose, Pi.zero_apply, two_eq]
    constructor
    · intro hc
      have he : ∀ h, c (P.at' (P.e h)) = c (P.at' h) := fun h => by
        rcases lt_or_gt_of_ne (P.e_ne h) with l | l
        · simpa [P.e_e] using hc ⟨P.e h, by rwa [P.e_e]⟩
        · exact (hc ⟨h, l⟩).symm
      have := P.conn (fun h => c (P.at' h)) he fun h => by
        obtain ⟨⟨v, k⟩, rfl⟩ := P.φ.surjective h
        simp [P.r_φ, at']
      intro v v'
      simpa [at'] using this (P.φ (v, 0)) (P.φ (v', 0))
    · intro hc x; exact hc _ _
  have h2 := P.eqs.transpose.mulVecLin.finrank_range_add_finrank_ker
  have h3 := P.eqs.mulVecLin.finrank_range_add_finrank_ker
  have h4 : Module.finrank 𝔽 (LinearMap.range P.eqs.transpose.mulVecLin) =
      Module.finrank 𝔽 (LinearMap.range P.eqs.mulVecLin) := by
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin,
      Matrix.rank_transpose]
  rw [Module.finrank_fintype_fun_eq_card] at h2 h3
  rw [P.card_edge] at h3
  unfold evenSpace
  omega

/-- The claim of Step 2, which comes from the plane: for each even set there is a function on the
walks whose values on the two sides of an edge differ exactly if the edge belongs to the set. -/
def Colours : Prop :=
  ∀ z, P.Even z → ∃ f : W → 𝔽, ∀ h, f (fc h) + f (fc (P.r' h)) = z h

variable {fc}

/-- The set of the edges for which `g` has different values on the two sides. -/
def delta (fc : H → W) (g : W → 𝔽) (h : H) : 𝔽 := g (fc h) + g (fc (P.r' h))

omit [Fintype V] [Fintype H] [LinearOrder H] [Fintype W] [DecidableEq V] [DecidableEq W] in
/-- One goes once around a crossing and meets each of its four corners twice. -/
theorem even_delta (hw : ∀ h, fc (P.e (P.r h)) = fc h) (g : W → 𝔽) : P.Even (P.delta fc g) := by
  constructor
  · intro h
    have h1 : fc (P.e h) = fc (P.r' h) := by rw [← hw (P.r' h), P.r_r']
    have h2 : fc (P.r' (P.e h)) = fc h := by rw [← hw (P.r' (P.e h)), P.r_r', P.e_e]
    rw [delta, delta, h1, h2, add_comm]
  · intro v
    simp only [delta, r'_φ, Finset.sum_add_distrib]
    rw [two_eq]
    exact (Equiv.sum_comp (Equiv.subRight (1 : Fin 4)) fun k => g (fc (P.φ (v, k)))).symm

omit [Fintype V] [Fintype H] [LinearOrder H] [Fintype W] [DecidableEq V] [DecidableEq W] in
/-- If `δ g` is empty, then `g` is constant, because the part is connected. -/
theorem delta_eq_zero (hw : ∀ h, fc (P.e (P.r h)) = fc h) (hs : Function.Surjective fc)
    (g : W → 𝔽) (h0 : ∀ h, P.delta fc g h = 0) (u v : W) : g u = g v := by
  obtain ⟨h, rfl⟩ := hs u
  obtain ⟨h', rfl⟩ := hs v
  have h1 : ∀ h, g (fc (P.r' h)) = g (fc h) := fun h => (two_eq.1 (h0 h)).symm
  refine P.conn (fun h => g (fc h)) (fun h => ?_) (fun h => ?_) h h'
  · have h2 := hw (P.r' h)
    rw [P.r_r'] at h2
    simp only [h2]; exact h1 h
  · obtain ⟨⟨v, k⟩, rfl⟩ := P.φ.surjective h
    have := h1 (P.r (P.φ (v, k)))
    rw [P.r_φ, r'_φ, add_sub_cancel_right] at this
    rw [P.r_φ]; exact this.symm

omit [DecidableEq W] in
/-- Step 3, the number of the walks. -/
theorem card_walks [Nonempty V] (hw : ∀ h, fc (P.e (P.r h)) = fc h)
    (hs : Function.Surjective fc) (hc : P.Colours fc) :
    Fintype.card W = Fintype.card V + 2 := by
  let δ : (W → 𝔽) →ₗ[𝔽] (P.Edge → 𝔽) :=
    { toFun g x := P.delta fc g x.1
      map_add' g g' := by funext x; simp [delta]; ring
      map_smul' a g := by funext x; simp [delta]; ring }
  have hext : ∀ g, P.ext (δ g) = P.delta fc g := fun g =>
    P.ext_restrict (P.even_delta hw g).1
  have : Nonempty W := ⟨fc (P.φ (Classical.arbitrary V, 0))⟩
  have hker : Module.finrank 𝔽 (LinearMap.ker δ) = 1 := by
    refine finrank_constants _ fun g => ?_
    rw [LinearMap.mem_ker]
    constructor
    · intro h0 u v
      refine P.delta_eq_zero hw hs g (fun h => ?_) u v
      rw [← hext, h0]; simp [ext]
    · intro hg; funext x; exact two_eq.2 (hg _ _)
  have hrange : LinearMap.range δ = P.evenSpace := by
    ext x
    rw [mem_evenSpace, LinearMap.mem_range]
    constructor
    · rintro ⟨g, rfl⟩; rw [hext]; exact P.even_delta hw g
    · intro hx
      obtain ⟨f, hf⟩ := hc _ hx
      refine ⟨f, funext fun y => ?_⟩
      have := hf y.1
      rw [show P.ext x y.1 = x y by simp [ext, y.2]] at this
      exact this
  have := δ.finrank_range_add_finrank_ker
  rw [hrange, hker, P.finrank_evenSpace, Module.finrank_fintype_fun_eq_card] at this
  omega

omit [Fintype V] [Fintype H] [LinearOrder H] [Fintype W] [DecidableEq V] in
/-- Step 3, two different walks are separated by an even set. -/
theorem separate (hw : ∀ h, fc (P.e (P.r h)) = fc h) (hs : Function.Surjective fc) {u v : W}
    (huv : u ≠ v) : ∃ z, P.Even z ∧ ∀ f : W → 𝔽,
      (∀ h, f (fc h) + f (fc (P.r' h)) = z h) → f u ≠ f v := by
  let g : W → 𝔽 := fun x => if x = u then 1 else 0
  refine ⟨P.delta fc g, P.even_delta hw g, fun f hf huv' => ?_⟩
  have := P.delta_eq_zero hw hs (fun x => g x + f x) (fun h => by
    have h1 := hf h
    simp only [delta] at h1 ⊢
    calc _ = (g (fc h) + g (fc (P.r' h))) + (f (fc h) + f (fc (P.r' h))) := by ring
      _ = 0 := by rw [h1, self_add]) u v
  simp only [huv', add_left_inj] at this
  simp [g, huv.symm] at this

omit [Fintype V] [Fintype H] [LinearOrder H] [Fintype W] [DecidableEq V] [DecidableEq W] in
/-- Step 5. The set of all edges is even, so the walks on the two sides of an edge differ. -/
theorem two_sides (hc : P.Colours fc) (h : H) : fc h ≠ fc (P.r' h) := by
  obtain ⟨f, hf⟩ := hc (fun _ => 1) ⟨fun _ => rfl, fun v => by simp; decide⟩
  intro e
  have := hf h
  rw [← e, self_add] at this
  exact zero_ne_one this

end Part

end

end Arche.Lessons.Knots.CodeCount
