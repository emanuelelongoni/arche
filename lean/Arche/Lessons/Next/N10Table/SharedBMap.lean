import Arche.Lessons.Next.N10Table.FocalProduct
import Arche.Lessons.Conics.Poncelet

/-!
# Poncelet's map for ellipses with the centre `0` and horizontal and vertical axes

`Conics/Poncelet.lean` works with pairs of real numbers. Here its tangents are compared with the ones of
the elliptic table, and the map `T` is shown to be injective.
-/

namespace Arche.Lessons.Next.N10Table.SharedBMap
open Arche.Lessons.Conics
open Arche.Lessons.Conics.Focal (Plane)
open TangentMap Poncelet
open SharedB

/-- The point of the Euclidean plane with the given coordinates. -/
noncomputable def toP (X : ℝ × ℝ) : Plane := !₂[X.1, X.2]

lemma toP_inj {X Y : ℝ × ℝ} (h : toP X = toP Y) : X = Y :=
  Prod.ext (congrArg (fun Z : Plane => Z 0) h) (congrArg (fun Z : Plane => Z 1) h)

lemma toP_surj (Z : Plane) : ∃ X, toP X = Z := ⟨(Z 0, Z 1), ext2 rfl rfl⟩

/-- The ellipse `x²/A + y²/B = 1`. -/
noncomputable def std (A B : ℝ) (hA : 0 < A) (hB : 0 < B) : Ellipse where
  a := 1 / A
  b := 0
  c := 1 / B
  m := 0
  n := 0
  pos x y h := by
    have : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! H; exact h (by rw [H.1, H.2])
    rcases this with n | n <;> · simp only [mul_zero, zero_mul, add_zero]; positivity

lemma q_std {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (X : ℝ × ℝ) :
    (std A B hA hB).q X = X.1 ^ 2 / A + X.2 ^ 2 / B - 1 := by
  simp only [std, Ellipse.q]; ring

lemma mem_curve_std {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (X : ℝ × ℝ) :
    X ∈ (std A B hA hB).curve ↔ X.1 ^ 2 / A + X.2 ^ 2 / B = 1 := by
  rw [Ellipse.curve, Set.mem_ofPred_eq, q_std, sub_eq_zero]

lemma mem_D_std {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (X : ℝ × ℝ) :
    X ∈ (std A B hA hB).D ↔ X.1 ^ 2 / A + X.2 ^ 2 / B ≤ 1 := by
  rw [Ellipse.D, Set.mem_ofPred_eq, q_std, sub_nonpos]

lemma mem_inside_std {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (X : ℝ × ℝ) :
    X ∈ (std A B hA hB).inside ↔ X.1 ^ 2 / A + X.2 ^ 2 / B < 1 := by
  rw [Ellipse.inside, Set.mem_ofPred_eq, q_std, sub_neg]

/-- To touch means to be a tangent. -/
lemma touches_std {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {P Q : ℝ × ℝ} (ne : Q ≠ P) :
    Touches (std A B hA hB).D P Q ↔ IsTangent A B (thru (toP P) (toP Q)) := by
  obtain ⟨u, v, w, n, e⟩ := exists_unit (P := toP P) (Q := toP Q) (fun h => ne (toP_inj h))
  have key (X : ℝ × ℝ) : X ∈ (line[ℝ, P, Q] : Set (ℝ × ℝ)) ∩ (std A B hA hB).D ↔
      toP X ∈ Line u v w ∩ {X : Plane | X 0 ^ 2 / A + X 1 ^ 2 / B ≤ 1} := by
    rw [Set.mem_inter_iff, Set.mem_inter_iff, mem_D_std, ← e, mem_line, mem_thru]
    refine and_congr (exists_congr fun r => ?_) Iff.rfl
    rw [Prod.ext_iff]; rfl
  rw [e, FocalProduct.tangent_iff_touches hA hB (by linarith)]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨toP M, Set.ext fun X => ?_⟩
    obtain ⟨X, rfl⟩ := toP_surj X
    rw [← key, hM, Set.mem_singleton_iff, Set.mem_singleton_iff]
    exact ⟨fun h => by rw [h], toP_inj⟩
  · rintro ⟨M, hM⟩
    obtain ⟨M, rfl⟩ := toP_surj M
    refine ⟨M, Set.ext fun X => ?_⟩
    rw [key, hM, Set.mem_singleton_iff, Set.mem_singleton_iff]
    exact ⟨toP_inj, fun h => by rw [h]⟩

/-! ### The map `T` -/

section
variable {S E : Ellipse} (h : E.D ⊆ S.inside) {T : S.curve → S.curve} (hT : IsTangentMap S E T)

lemma touches_comm {D : Set (ℝ × ℝ)} {X Y : ℝ × ℝ} : Touches D X Y ↔ Touches D Y X := by
  unfold Touches; rw [Set.pair_comm]

include hT

lemma T_ne (P : S.curve) : (T P : ℝ × ℝ) ≠ P := fun e => (hT P).1 (Subtype.ext e)

/-- The next but one point is different from the first. -/
lemma TT_ne (P : S.curve) : T (T P) ≠ P := by
  intro e
  have h1 := (hT P).2.2
  have h2 := (hT (T P)).2.2
  rw [e] at h2
  exact T_ne hT P (not_both E h1 h2)

include h

lemma T_eq {P X : S.curve} (ne : X ≠ P) (t : Touches E.D P X) (l : OnLeft E.D P X) : T P = X :=
  Subtype.ext ((existsUnique_next h P.2).unique ⟨(T P).2, T_ne hT P, (hT P).2⟩
    ⟨X.2, fun e => ne (Subtype.ext e), t, l⟩)

/-- If the line through two points of `S` is a tangent of `D`, then `T` sends one of them to the other. -/
lemma T_or {P X : S.curve} (ne : X ≠ P) (t : Touches E.D P X) : T P = X ∨ T X = P := by
  rcases side E (fun e => ne (Subtype.ext e)) t with l | l
  · exact Or.inl (T_eq h hT ne t l)
  · exact Or.inr (T_eq h hT ne.symm (touches_comm.1 t) l)

/-- Every point has exactly one point before it. -/
lemma T_bij : Function.Bijective T := by
  have two (P : S.curve) : ∃ A', ∀ X : S.curve, T X = P ↔ (X : ℝ × ℝ) = A' ∧ A' ∈ S.curve := by
    obtain ⟨A, A', ne, l, l', hA⟩ := two_tangents h P.2
    obtain ⟨m, n, t⟩ := (hA A').2 (Or.inr rfl)
    refine ⟨A', fun X => ⟨fun e => ⟨?_, m⟩, ?_⟩⟩
    · have t' := (hT X).2
      have nX := T_ne hT X
      rw [e] at t' nX
      refine ((hA X).1 ⟨X.2, nX.symm, touches_comm.1 t'.1⟩).resolve_left fun e' => ?_
      rw [e'] at t'
      exact nX ((not_both E (e' ▸ l) t'.2) ▸ e' ▸ rfl)
    · rintro ⟨e, -⟩
      refine T_eq h hT (fun e' => n ?_) (e ▸ touches_comm.1 t) (e ▸ l')
      rw [← e, ← e']
  constructor
  · intro X Y e
    obtain ⟨A', hA⟩ := two (T Y)
    exact Subtype.ext (((hA X).1 e).1.trans ((hA Y).1 rfl).1.symm)
  · intro P
    obtain ⟨A, A', ne, l, l', hA⟩ := two_tangents h P.2
    obtain ⟨m, n, t⟩ := (hA A').2 (Or.inr rfl)
    exact ⟨⟨A', m⟩, T_eq h hT (fun e' => n (congrArg Subtype.val e').symm) (touches_comm.1 t) l'⟩

end

end Arche.Lessons.Next.N10Table.SharedBMap
