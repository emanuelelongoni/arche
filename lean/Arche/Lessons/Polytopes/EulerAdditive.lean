import Arche.Lessons.Polytopes.Hadwiger
import Arche.Lessons.Polytopes.Sections

/-! The second proof of the formula of Euler and Poincaré: the additive measure of the inner parts
of the faces. -/

open Set Module
namespace Arche.Lessons.Polytopes.EulerAdditive
open Shared TwoDescriptions Walls Faces Sections Hadwiger

section Transport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- A point is in the inner part of the whole polytope if and only if each segment that ends there
can be continued a little. -/
private lemma inner_iff {P : Set E} (h : IsPolytope P) (x : E) :
    x ∈ innerPart P P ↔ x ∈ P ∧ ∀ y ∈ P, ∃ ε > (0:ℝ), AffineMap.lineMap x y (-ε) ∈ P := by
  have val (y : E) (ε : ℝ) : AffineMap.lineMap x y (-ε) = x + ε • (x - y) := by
    rw [AffineMap.lineMap_apply_module]
    module
  obtain ⟨m, a, b, rfl⟩ := walls h
  constructor
  · intro hx
    have xP := hx.1
    refine ⟨xP, fun y hy => ?_⟩
    have eq := (mem_innerPart_iff (isFace_self ⟨x, xP⟩) xP).mp hx
    obtain ⟨ε, pos, st⟩ := step_dirs xP (sub_mem_dirs (mem_wall_tight xP) (eq ▸ hy) : x - y ∈ _)
    exact ⟨ε, pos, val y ε ▸ (st ε (abs_of_pos pos).le).1⟩
  · rintro ⟨xP, ext⟩
    refine (mem_innerPart_iff (isFace_self ⟨x, xP⟩) xP).mpr
      (Subset.antisymm (fun y hy => ⟨hy, fun i hi => ?_⟩) fun _ k => k.1)
    obtain ⟨ε, pos, k⟩ := ext y hy
    rw [val] at k
    have := k i
    rw [map_add, map_smul, map_sub, show a i x = b i from hi, smul_eq_mul] at this
    have h1 : ε * (b i - a i y) ≤ 0 := by linarith
    exact le_antisymm (hy i) (sub_nonpos.mp (nonpos_of_mul_nonpos_right h1 pos))

omit [FiniteDimensional ℝ E] in
private lemma dim_image (f : E' →ᵃ[ℝ] E) (Q : Set E') : dim (f '' Q) ≤ dim Q := by
  rw [dim, dim, ← AffineMap.map_vectorSpan]
  exact Submodule.finrank_map_le _ _

/-- An affine map that is injective on a polytope, with an affine inverse, keeps the polytope, its
dimension and its inner part. -/
private lemma transport {Q : Set E} (h : IsPolytope Q) (f : E →ᵃ[ℝ] E') (g : E' →ᵃ[ℝ] E)
    (inv : ∀ x ∈ Q, g (f x) = x) : IsPolytope (f '' Q) ∧ dim (f '' Q) = dim Q ∧
      innerPart (f '' Q) (f '' Q) = f '' innerPart Q Q := by
  have pol : IsPolytope (f '' Q) := by
    obtain ⟨S, fin, rfl⟩ := h
    exact ⟨f '' S, fin.image f, f.image_convexHull S⟩
  have back : g '' (f '' Q) = Q := by
    rw [image_image]
    exact (image_congr inv).trans (image_id' Q)
  refine ⟨pol, le_antisymm (dim_image f Q) ?_, ?_⟩
  · conv_lhs => rw [← back]
    exact dim_image g _
  · ext z
    rw [inner_iff pol]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ext⟩
      refine ⟨x, (inner_iff h x).mpr ⟨hx, fun y hy => ?_⟩, rfl⟩
      obtain ⟨ε, pos, w, hw, e⟩ := ext _ (mem_image_of_mem f hy)
      refine ⟨ε, pos, ?_⟩
      have := congrArg g e
      rw [inv w hw, AffineMap.apply_lineMap, inv x hx, inv y hy] at this
      exact this ▸ hw
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨xQ, ext⟩ := (inner_iff h x).mp hx
      refine ⟨mem_image_of_mem f xQ, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨ε, pos, k⟩ := ext y hy
      exact ⟨ε, pos, _, k, AffineMap.apply_lineMap _ _ _ _⟩

end Transport

section Inner
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The polytope is the disjoint union of the inner parts of its faces, by part (c) of
geo.polytopes.faces. The inner part of a face is that of the face as a polytope. -/
private lemma decompose {P : Set E} (h : IsPolytope P) :
    ind P = ∑ F ∈ faceSet P, ind (innerPart F F) := by
  classical
  obtain ⟨m, a, b, eq⟩ := walls h
  funext x
  rw [Finset.sum_apply]
  by_cases hx : x ∈ P
  · obtain ⟨F, ⟨hF, mem⟩, uniq⟩ := (faces h a b eq).2.2.1 x hx
    rw [ind_mem hx, Finset.sum_eq_single F]
    · rw [← innerPart_self h hF, ind_mem mem]
    · intro G hG ne
      have hG := (mem_faceSet h).mp hG
      rw [← innerPart_self h hG, ind_notMem fun k => ne (uniq G ⟨hG, k⟩)]
    · exact fun no => (no ((mem_faceSet h).mpr hF)).elim
  · rw [ind_notMem hx, Finset.sum_eq_zero]
    intro F hF
    exact ind_notMem fun k => hx (((mem_faceSet h).mp hF).subset k.1)

/-- A face of the dimension of `P` is `P`. -/
private lemma smaller {P F : Set E} (h : IsPolytope P) (hF : IsFace P F) (ne : F ≠ P) :
    dim F < dim P := by
  refine lt_of_le_of_ne (dim_mono hF.subset) fun e => ne ?_
  obtain ⟨Q, hQ⟩ := ncard_eq_one.mp (faceNumber_top h (hF.1.mono hF.subset))
  have h1 : F ∈ ({Q} : Set (Set E)) := hQ ▸ ⟨hF, e⟩
  have h2 : P ∈ ({Q} : Set (Set E)) := hQ ▸ ⟨isFace_self (hF.1.mono hF.subset), rfl⟩
  exact (show F = Q from h1).trans (show P = Q from h2).symm

end Inner

/-- Step 2, first part. The function `1_{F°}` is a permitted function: it is `1_F` minus the sum
over the smaller faces. -/
private lemma permitted {n : ℕ} {F : Set (Fin n → ℝ)} (h : IsPolytope F) :
    ind (innerPart F F) ∈ Body n := by
  classical
  induction hd : dim F using Nat.strong_induction_on generalizing F with
  | ind d ih =>
  subst hd
  rcases F.eq_empty_or_nonempty with rfl | ne
  · convert zero_mem (Body n) using 1
    exact funext fun x => ind_notMem fun k => k.1
  have top : F ∈ faceSet F := (mem_faceSet h).mpr (isFace_self ne)
  have eq := decompose h
  rw [← Finset.add_sum_erase _ _ top] at eq
  rw [eq_sub_of_add_eq eq.symm]
  refine sub_mem (Submodule.subset_span ⟨F, ?_, ?_, rfl⟩) (sum_mem fun G hG => ?_)
  · obtain ⟨S, fin, rfl⟩ := h
    exact fin.isCompact_convexHull ℝ
  · obtain ⟨S, -, rfl⟩ := h
    exact convex_convexHull ℝ S
  · obtain ⟨ne, hG⟩ := Finset.mem_erase.mp hG
    have hG := (mem_faceSet h).mp hG
    exact ih _ (smaller h hG ne) (face_polytope h hG) rfl

/-- The map `y ↦ (t, y)`. -/
private noncomputable def put {n : ℕ} (t : ℝ) : (Fin n → ℝ) →ᵃ[ℝ] (Fin (n + 1) → ℝ) :=
  AffineMap.pi (Fin.cons (AffineMap.const ℝ _ t) fun i => (LinearMap.proj i).toAffineMap)

private lemma put_apply {n : ℕ} (t : ℝ) (y : Fin n → ℝ) : put t y = Fin.cons t y := by
  refine funext fun i => Fin.cases ?_ (fun j => ?_) i <;> simp [put]

/-- The map `(t, y) ↦ y`. -/
private noncomputable def drop {n : ℕ} : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
  (LinearMap.pi fun i => LinearMap.proj i.succ).toAffineMap

/-- A polytope in the plane `x₁ = t` may be read in one dimension less. -/
private lemma lower {n : ℕ} {t : ℝ} {Q : Set (Fin (n + 1) → ℝ)} (h : IsPolytope Q)
    (sub : ∀ x ∈ Q, x 0 = t) : ∃ Q' : Set (Fin n → ℝ), IsPolytope Q' ∧ dim Q' = dim Q ∧
      (Q.Nonempty → Q'.Nonempty) ∧
      innerPart Q' Q' = {y | (Fin.cons t y : Fin (n + 1) → ℝ) ∈ innerPart Q Q} := by
  have inv : ∀ x ∈ Q, put t (drop x) = x := by
    intro x hx
    rw [put_apply, ← sub x hx]
    exact Fin.cons_self_tail x
  obtain ⟨h1, h2, h3⟩ := transport h drop (put t) inv
  refine ⟨_, h1, h2, fun ne => ne.image _, ?_⟩
  rw [h3]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change Fin.cons t (drop x) ∈ innerPart Q Q
    rw [← put_apply, inv x hx.1]
    exact hx
  · exact fun hy => ⟨Fin.cons t y, hy, by funext i; simp [drop]⟩

/-- Step 2. The measure of the inner part of a polytope of dimension `k` is `(-1)^k`. The induction
is on the dimension of the space. If the first coordinate is constant on the polytope, only one
plane counts; this replaces the choice of the space spanned by the polytope. -/
private lemma inner_value (n : ℕ) {F : Set (Fin n → ℝ)} (h : IsPolytope F) (ne : F.Nonempty) :
    chi n (ind (innerPart F F)) = (-1) ^ dim F := by
  classical
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := inner_nonempty h (isFace_self ne)
    have d : dim F = 0 := Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans (by simp))
    rw [d, pow_zero]
    exact ind_mem (Subsingleton.elim x 0 ▸ hx)
  | succ n ih =>
  have self := isFace_self ne
  let u : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  obtain ⟨w, hw, high⟩ := highest h ne u
  obtain ⟨v, hv, low⟩ := highest h ne (-u)
  have low (y) (hy : y ∈ F) : u v ≤ u y := neg_le_neg_iff.mp (low y hy)
  rcases (low w hw.1).eq_or_lt with e | lt
  · -- the first coordinate is constant
    have const (x) (hx : x ∈ F) : x 0 = u v := le_antisymm ((high x hx).trans e.ge) (low x hx)
    obtain ⟨F', h1, h2, h3, h4⟩ := lower h const
    have g : (fun t => chi n fun y => ind (innerPart F F) (Fin.cons t y)) =
        fun t => if t = u v then (-1) ^ dim F else 0 := by
      funext t
      split_ifs with ht
      · rw [ht, ← h2, ← ih h1 (h3 ne), h4]
        rfl
      · rw [← chi_zero n]
        congr 1
        funext y
        exact ind_notMem fun k => ht (const _ k.1)
    rw [chi, g, jump_point]
  · -- the section by `x₁ = t` is empty or the inner part of a polytope of dimension `k - 1`
    have key := hit_iff h self hv.1 hw.1 low high lt
    have var : ∃ y ∈ F, ∃ z ∈ F, u y ≠ u z := ⟨v, hv.1, w, hw.1, lt.ne⟩
    obtain ⟨k, hk⟩ : ∃ k, dim F = k + 1 := by
      have hit := (key ((u v + u w) / 2)).mpr ⟨by linarith, by linarith⟩
      exact ⟨_, (section_dim h self hit var).symm⟩
    have g : (fun t => chi n fun y => ind (innerPart F F) (Fin.cons t y)) =
        fun t => if u v < t ∧ t < u w then (-1) ^ k else 0 := by
      funext t
      split_ifs with ht
      · have hit := (key t).mpr ht
        obtain ⟨face, inner⟩ := section_face h self hit
        have d := section_dim h self hit var
        obtain ⟨F', h1, h2, h3, h4⟩ := lower (t := t) (section_polytope h u t) fun x hx => hx.2
        rw [show k = dim F' by omega, ← ih h1 (h3 face.1), h4, inner]
        congr 1
        funext y
        let K : Set (Fin n → ℝ) := {y | (Fin.cons t y : Fin (n + 1) → ℝ) ∈
          innerPart F F ∩ {x | u x = t}}
        change ind (innerPart F F) (Fin.cons t y) = ind K y
        by_cases m : (Fin.cons t y : Fin (n + 1) → ℝ) ∈ innerPart F F
        · have l : y ∈ K := ⟨m, rfl⟩
          rw [ind_mem m, ind_mem l]
        · have l : y ∉ K := fun l => m l.1
          rw [ind_notMem m, ind_notMem l]
      · rw [← chi_zero n]
        congr 1
        funext y
        exact ind_notMem fun l => ht ((key t).mp ⟨_, l, rfl⟩)
    rw [chi, g, jump_Ioo lt, hk, pow_succ]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E}

/-- Step 3. Apply `χ` to `1_P = ∑ 1_{F°}`, in coordinates. -/
theorem measure (h : IsPolytope P) (ne : P.Nonempty) :
    ∑ F ∈ faceSet P, (-1 : ℤ) ^ dim F = 1 := by
  let n := finrank ℝ E
  let e : E ≃ₗ[ℝ] (Fin n → ℝ) := (finBasis ℝ E).equivFun
  let f : E →ᵃ[ℝ] (Fin n → ℝ) := e.toLinearMap.toAffineMap
  let g : (Fin n → ℝ) →ᵃ[ℝ] E := e.symm.toLinearMap.toAffineMap
  have gf (x) : g (f x) = x := e.symm_apply_apply x
  have fg (y) : f (g y) = y := e.apply_symm_apply y
  have pull (K : Set E) : ind K ∘ g = ind (f '' K) := by
    funext y
    by_cases m : g y ∈ K
    · rw [Function.comp_apply, ind_mem m, ind_mem (show y ∈ f '' K from ⟨_, m, fg y⟩)]
    · rw [Function.comp_apply, ind_notMem m, ind_notMem]
      rintro ⟨x, hx, rfl⟩
      exact m (by rwa [gf])
  have pol (F) (hF : F ∈ faceSet P) := transport
    (face_polytope h ((mem_faceSet h).mp hF)) f g fun x _ => gf x
  have eq : ind (f '' P) = ∑ F ∈ faceSet P, ind (innerPart (f '' F) (f '' F)) := by
    rw [← pull, decompose h]
    funext y
    rw [Function.comp_apply, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun F hF => ?_
    rw [(pol F hF).2.2, ← pull]
    rfl
  have pP := (transport h f g fun x _ => gf x).1
  have one : chi n (ind (f '' P)) = 1 := by
    obtain ⟨S, fin, e⟩ := pP
    refine (hadwiger n).2.2 _ ?_ ?_ (ne.image f)
    · rw [e]
      exact fin.isCompact_convexHull ℝ
    · rw [e]
      exact convex_convexHull ℝ S
  rw [eq, chi_sum _ _ fun F hF => permitted (pol F hF).1, Finset.sum_congr rfl fun F hF => by
    rw [inner_value n (pol F hF).1 (((mem_faceSet h).mp hF).1.image f), (pol F hF).2.1]] at one
  exact_mod_cast one

/-- geo.polytopes.euler.proof-by-additivity. The empty set is not counted as a face, and `P` is not
empty. For `d = 0` the inner part of the point is the point, with the value `1`. For `d = 1` it is
an open segment, with the value `-1`. The last clause speaks about `d = 3` only. -/
theorem euler (h : IsPolytope P) (ne : P.Nonempty) :
    ∑ k ∈ Finset.range (dim P + 1), (-1 : ℤ) ^ k * faceNumber P k = 1 ∧
    faceNumber P (dim P) = 1 ∧
    (dim P = 3 → (faceNumber P 0 : ℤ) - faceNumber P 1 + faceNumber P 2 = 2) :=
  face_numbers h ne (measure h ne)

end Arche.Lessons.Polytopes.EulerAdditive
