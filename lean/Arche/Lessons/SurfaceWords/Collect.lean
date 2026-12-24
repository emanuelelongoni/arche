import Arche.Lessons.SurfaceWords.Corners

/-! top.surfaces.normal-form.proof, Step 1: `W ∼ aa⁻¹`, or `W ∼ W'` where all corners of `W'` are one point.
-/

open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.Corners
open Arche.Lessons.SurfaceWords.Rotations Arche.Lessons.SurfaceWords.Calculus
open Arche.Lessons.SurfaceWords.Words Arche.Lessons.SurfaceWords.Words.Gluing
open Arche.Lessons.SurfaceWords.MovesTheorem
namespace Arche.Lessons.SurfaceWords.Collect

variable {α : Type*}

/-- The corner number `i`, where `i` can be larger than the length. -/
noncomputable def corner (W : Word α) (i : ℕ) : Surface W := (poly W).pt (circ W.length i)

lemma corner_add {W : Word α} (hW : W ≠ []) (i : ℕ) : corner W (i + W.length) = corner W i := by
  unfold corner
  rw [Nat.cast_add, circ_add _ (List.length_pos_iff.mpr hW)]

/-- A point with an end of a side is a corner. -/
lemma exists_corner {W : Word α} {p : Surface W} (h : 0 < (poly W).cnt p) : ∃ i, corner W i = p := by
  classical
  by_contra hn
  push Not at hn
  refine h.ne' (Finset.sum_eq_zero fun s _ => ?_)
  have h1 : (poly W).pt (circ W.length ((s : ℕ) + 1)) ≠ p := by
    have := hn (s + 1)
    unfold corner at this
    rwa [Nat.cast_add, Nat.cast_one] at this
  have h0 : (poly W).pt (circ W.length (s : ℕ)) ≠ p := hn s
  rcases poly_ends W s with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b, ite_eq_right h0, ite_eq_right h1, add_zero]
  · rw [a, b, ite_eq_right h0, ite_eq_right h1, add_zero]

/-- Sides with the same letter and exponent start at the same point. -/
lemma same_start {W : Word α} {i j : ℕ} (hi : i < W.length) (hj : j < W.length) (h : W[i] = W[j]) :
    corner W i = corner W j := by
  have key (k : ℕ) (hk : k < W.length) :
      (poly W).path ⟨k, hk⟩ (if W[k].2 then 0 else 1) = circ W.length k := by
    change circ _ ((k : ℕ) + dir W[k].2 _) = _
    cases W[k].2 <;> simp [dir]
  unfold corner
  rw [← key i hi, ← key j hj, h]
  exact (poly W).pt_eq_of (congrArg Prod.fst h) _

/-- Going around the polygon there is a corner in the class `p` after a corner that is not. After a
rotation it is the corner between the first two sides. -/
lemma exists_rotation {W : Word α} (hW : W ≠ []) {p : Surface W} (hp : ∃ i, corner W i = p)
    (hq : ∃ i, corner W i ≠ p) : ∃ V : Word α, V.IsRotated W ∧ ∃ E : Surface W ≃ₜ Surface V,
      corner V 0 ≠ E p ∧ corner V 1 = E p ∧ (poly V).cnt (E p) = (poly W).cnt p := by
  have pos := List.length_pos_iff.mpr hW
  obtain ⟨j, hj⟩ := hp
  obtain ⟨i, hi⟩ := hq
  have more (k : ℕ) : corner W (j + k * W.length) = p := by
    induction k with
    | zero => simpa using hj
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, corner_add hW, ih]
  obtain ⟨n, hn, hn'⟩ : ∃ n, corner W n ≠ p ∧ corner W (n + 1) = p := by
    by_contra hc
    push Not at hc
    have all (k : ℕ) : corner W (i + k) ≠ p := by
      induction k with
      | zero => exact hi
      | succ k ih => exact hc _ ih
    have le : i ≤ j + i * W.length := by nlinarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le le
    exact all k (hk ▸ more i)
  have red (n : ℕ) : corner W (n % W.length) = corner W n := by
    conv_rhs => rw [← Nat.mod_add_div n W.length]
    generalize n / W.length = k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← add_assoc, corner_add hW, ih]
  have red' : corner W (n % W.length + 1) = p := by
    rw [← hn', ← red, ← red (n + 1), Nat.mod_add_mod]
  rw [← red] at hn
  have lt := Nat.mod_lt n pos
  generalize n % W.length = m at *
  obtain ⟨X, Y, rfl, rfl⟩ : ∃ X Y, W = X ++ Y ∧ X.length = m :=
    ⟨W.take m, W.drop m, (List.take_append_drop m W).symm, by simp [lt.le]⟩
  have l : ((X ++ Y).length : ℝ) = X.length + Y.length := by simp
  have l' : (Y ++ X).length = (X ++ Y).length := by simp [add_comm]
  have tr (k : ℕ) : (rotate X Y).homeo (corner (X ++ Y) (X.length + k)) = corner (Y ++ X) k := by
    unfold corner
    rw [Iso.homeo_mk]
    congr 1
    change turn _ (norm_circ _ _) _ = _
    rw [turn_circ, l', Nat.cast_add,
      show (Y.length : ℝ) + (X.length + k) = k + (X ++ Y).length by rw [l]; ring, circ_add _ pos]
  refine ⟨Y ++ X, List.isRotated_append, (rotate X Y).homeo, ?_, ?_, ((rotate X Y).match.cnt p).symm⟩
  · rw [← tr 0]
    exact fun e => hn ((rotate X Y).homeo.injective e)
  · rw [← tr 1, red']

variable [DecidableEq α]

/-- The claim of Step 1. -/
def Claim (W : Word α) : Prop :=
  (∃ a : α × Bool, W ∼ [a, bar a]) ∨ ∃ W' : Word α, IsWord W' ∧ (poly W').OneCorner ∧ W ∼ W'

lemma Claim.of {V W : Word α} (h : V ∼ W) : Claim W → Claim V := by
  rintro (⟨a, ha⟩ | ⟨W', a, b, c⟩)
  exacts [Or.inl ⟨a, h.trans ha⟩, Or.inr ⟨W', a, b, h.trans c⟩]

/-- Take corners out of the class `p`, until a pair `xx⁻¹` can be removed or there is one class. -/
lemma empty_class (n : ℕ) (shorter : ∀ V : Word α, IsWord V → V.length < n → Claim V) (m : ℕ) :
    ∀ W : Word α, IsWord W → W.length = n → ∀ p, (poly W).cnt p ≤ m → 0 < (poly W).cnt p → Claim W := by
  induction m with
  | zero => intro W _ _ p h h'; omega
  | succ m ih =>
    intro W hW hn p hm hp
    by_cases one : (poly W).OneCorner
    · exact Or.inr ⟨W, hW, one, ⟨Homeomorph.refl _⟩⟩
    have hq : ∃ i, corner W i ≠ p := by
      by_contra hc
      push Not at hc
      exact one ((oneCorner_poly W).mpr ⟨p, fun i _ => hc i⟩)
    obtain ⟨V, rot, E, h0, h1, hc⟩ := exists_rotation hW.1 (exists_corner hp) hq
    have hV : IsWord V := isWord_perm hW (rot.perm.map _)
    have lV : V.length = n := rot.perm.length_eq.trans hn
    refine Claim.of ⟨E⟩ ?_
    generalize E p = q at *
    rw [← hc] at hm hp
    clear hc one hq E rot hW hn
    -- the first two sides
    match V, hV, lV, q, h0, h1, hm, hp with
    | [], hV, _, _, _, _, _, _ => exact absurd rfl hV.1
    | [x], hV, _, _, _, _, _, _ => have := hV.2 x.1 (by simp [names]); simp [names] at this
    | x :: y :: R, hV, lV, q, h0, h1, hm, hp =>
      by_cases xy : x.1 = y.1
      · -- `y = x` is impossible, and `xx⁻¹` can be removed
        have ne : x ≠ y := fun e => h0 ((same_start (W := x :: y :: R) (i := 0) (j := 1)
          (by simp) (by simp) e).trans h1)
        obtain rfl : y = bar x := eq_bar xy.symm ne.symm
        by_cases hR : R = []
        · subst hR; exact Or.inl ⟨x, ⟨Homeomorph.refl _⟩⟩
        have c := hV.2 x.1 (by simp [names])
        have xR : x.1 ∉ names R := by
          simp only [names_cons, List.count_cons, bar, BEq.rfl, ite_true] at c
          exact List.count_eq_zero.mp (by omega)
        refine Claim.of (cancel x hR xR) (shorter R ⟨hR, fun a ha => ?_⟩ (by simp at lV; omega))
        have := hV.2 a (by simp only [names_cons, List.mem_cons]; exact Or.inr (Or.inr ha))
        have xa : x.1 ≠ a := fun e => xR (e ▸ ha)
        simpa [names_cons, bar, List.count_cons, xa] using this
      · -- cut and glue
        have c := hV.2 y.1 (by simp [names])
        have yR : (names R).count y.1 = 1 := by
          simpa [names_cons, List.count_cons, xy] using c
        obtain ⟨z, zR, hz⟩ := List.mem_map.mp (List.count_pos_iff.mp (by omega : 0 < (names R).count y.1))
        obtain ⟨R₁, R₂, rfl⟩ := List.append_of_mem zR
        have y₁ : y.1 ∉ names R₁ := by
          simp only [names_append, names_cons, List.count_append, List.count_cons, hz, BEq.rfl, ite_true] at yR
          exact List.count_eq_zero.mp (by omega)
        have y₂ : y.1 ∉ names R₂ := by
          simp only [names_append, names_cons, List.count_append, List.count_cons, hz, BEq.rfl, ite_true] at yR
          exact List.count_eq_zero.mp (by omega)
        have g0 : (poly ([x, y] ++ (R₁ ++ z :: R₂))).pt (circ ([x, y] ++ (R₁ ++ z :: R₂)).length 0) ≠ q := by
          have := h0; unfold corner at this; rwa [Nat.cast_zero] at this
        have g1 : (poly ([x, y] ++ (R₁ ++ z :: R₂))).pt (circ ([x, y] ++ (R₁ ++ z :: R₂)).length 1) = q := by
          have := h1; unfold corner at this; rwa [Nat.cast_one] at this
        obtain ⟨U, hU, F, c1, c2⟩ := flip_corner x y z R₁ R₂ hz xy y₁ y₂ q g0 g1
        refine Claim.of (W := U) ⟨F⟩ (ih U (isWord_perm hV hU) ?_ (F q) ?_ c2)
        · have := hU.length_eq
          simp only [names, List.length_map] at this
          exact this.trans lV
        · have : (poly U).cnt (F q) + 2 ≤ m + 1 := c1.trans_le hm
          omega

/-- Step 1. `W ∼ aa⁻¹`, or `W ∼ W'` for a word `W'` in which all corners are glued to one point. -/
theorem collect (W : Word α) (hW : IsWord W) : Claim W := by
  induction h : W.length using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    have pos := List.length_pos_iff.mpr hW.1
    exact empty_class n (fun V hV lt => ih _ lt V hV rfl) _ W hW h
      ((poly W).pt ((poly W).path ⟨0, pos⟩ 0)) le_rfl (cnt_pos _ (Or.inl rfl))

end Arche.Lessons.SurfaceWords.Collect
