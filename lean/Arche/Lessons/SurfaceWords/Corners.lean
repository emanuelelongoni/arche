import Arche.Lessons.SurfaceWords.MovesTheorem

/-! top.surfaces.normal-form.proof, Step 1: all corners of the polygon can be collected in one point.

`(poly W).cnt p` is the number of the ends of sides that are glued to the point `p`, twice the number of
the corners in the class `p`. The triangle with the sides `x, y` is cut off and glued at the other side
with the letter of `y`; `flip_corner` says that this takes one corner out of the class of the corner
between `x` and `y`, if the start of `x` is not in this class. -/

open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.CutGlue
open Arche.Lessons.SurfaceWords.Rotations Arche.Lessons.SurfaceWords.Calculus
open Arche.Lessons.SurfaceWords.Words Arche.Lessons.SurfaceWords.Words.Gluing
open Arche.Lessons.SurfaceWords.MovesTheorem
open FreeGroup (invRev)
namespace Arche.Lessons.SurfaceWords.Corners
noncomputable section

variable {α : Type*}

lemma cnt_pos {A S : Type*} [Fintype S] {G : Gluing A S α} {p : G.Space} (s : S)
    (h : G.pt (G.path s 0) = p ∨ G.pt (G.path s 1) = p) : 0 < G.cnt p := by
  classical
  unfold Gluing.cnt
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
  rcases h with h | h
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_left h]; omega

open Classical in
/-- The homeomorphism of `exists_cut_map` respects the letters, and it takes the two ends of the
diagonal, which are counted twice, out of the number of ends. -/
lemma cut_count {P Q : Word α} (hP : P ≠ []) (hQ : Q ≠ []) (c : α) (b : Bool)
    (fP : c ∉ names P) (fQ : c ∉ names Q) :
    ∃ E : (two (P ++ [(c, b)]) (Q ++ [(c, !b)])).Space ≃ₜ Surface (P ++ Q),
      (∀ s i t, (two (P ++ [(c, b)]) (Q ++ [(c, !b)])).letter s = (poly (P ++ Q)).letter i →
        E ((two (P ++ [(c, b)]) (Q ++ [(c, !b)])).pt
          ((two (P ++ [(c, b)]) (Q ++ [(c, !b)])).path s t)) = (poly (P ++ Q)).pt ((poly (P ++ Q)).path i t)) ∧
      (∀ s, (two (P ++ [(c, b)]) (Q ++ [(c, !b)])).letter s = c → ∀ p,
        (two (P ++ [(c, b)]) (Q ++ [(c, !b)])).cnt p = (poly (P ++ Q)).cnt (E p) + 2 *
          ((if (two (P ++ [(c, b)]) (Q ++ [(c, !b)])).pt
              ((two (P ++ [(c, b)]) (Q ++ [(c, !b)])).path s 0) = p then 1 else 0) +
            if (two (P ++ [(c, b)]) (Q ++ [(c, !b)])).pt
              ((two (P ++ [(c, b)]) (Q ++ [(c, !b)])).path s 1) = p then 1 else 0)) ∧
      (b = true → ∀ s, (two (P ++ [(c, b)]) (Q ++ [(c, !b)])).letter s = c →
        E ((two (P ++ [(c, b)]) (Q ++ [(c, !b)])).pt
          ((two (P ++ [(c, b)]) (Q ++ [(c, !b)])).path s 0))
            = (poly (P ++ Q)).pt (circ (P ++ Q).length P.length) ∧
        E ((two (P ++ [(c, b)]) (Q ++ [(c, !b)])).pt
          ((two (P ++ [(c, b)]) (Q ++ [(c, !b)])).path s 1))
            = (poly (P ++ Q)).pt (circ (P ++ Q).length 0)) := by
  obtain ⟨f, E, hE, side, e1, e2⟩ := exists_cut_map hP hQ (c, b) fP fQ
  refine ⟨E, fun s i t h => ?_, fun s hs p => ?_, fun hb s hs => ?_⟩
  · rw [Gluing.pt_eq_of _ (h.trans (cutSides_letter P Q (c, b) (c, !b) i).symm) t, hE]
    exact congrArg _ (side i t)
  · exact cnt_collapse (cutSides P Q (c, b) (c, !b)) (cutSides_diagonal P Q (c, b)) side E hE s hs p
  · subst hb
    have same := Gluing.pt_eq_of (two (P ++ [(c, true)]) (Q ++ [(c, !true)]))
      (hs.trans (cutSides_diagonal P Q (c, true) false).symm)
    rw [same, same, hE, hE]
    have d := path_diagonal P Q (c, true)
    constructor
    · refine congrArg _ ((congrArg f (d 0)).trans ?_)
      simpa [dir] using e1
    · refine congrArg _ ((congrArg f (d 1)).trans ?_)
      simpa [dir] using e2

open Classical in
/-- The count in `flip_new`, for the four glued spaces `V`, `T₀` (after the cut), `T₁` (the same parts,
turned) and `W` (after gluing). The points `a₀, a₁, a₂` are the corners at the ends of `x` and `y`. -/
lemma count_steps {A₀ A₁ B C S₀ S₁ S T : Type*} [Fintype S₀] [Fintype S₁] [Fintype S] [Fintype T]
    [TopologicalSpace A₀] [TopologicalSpace A₁] [TopologicalSpace B] [TopologicalSpace C]
    {V : Gluing B S α} {T₀ : Gluing A₀ S₀ α} {T₁ : Gluing A₁ S₁ α} {W : Gluing C T α}
    (E₁ : T₀.Space ≃ₜ V.Space) (I : T₀.Space ≃ₜ T₁.Space) (E₂ : T₁.Space ≃ₜ W.Space)
    {a₀ a₁ a₂ : V.Space} (h0 : a₀ ≠ a₁)
    (vx vy : S) (sx sy sc : S₀) (tx ty : S₁) (wx : T)
    (ax : (V.pt (V.path vx 0) = a₀ ∧ V.pt (V.path vx 1) = a₁) ∨
      (V.pt (V.path vx 1) = a₀ ∧ V.pt (V.path vx 0) = a₁))
    (ay : (V.pt (V.path vy 0) = a₁ ∧ V.pt (V.path vy 1) = a₂) ∨
      (V.pt (V.path vy 1) = a₁ ∧ V.pt (V.path vy 0) = a₂))
    (ex : ∀ t, E₁ (T₀.pt (T₀.path sx t)) = V.pt (V.path vx t))
    (ey : ∀ t, E₁ (T₀.pt (T₀.path sy t)) = V.pt (V.path vy t))
    (d0 : E₁ (T₀.pt (T₀.path sc 0)) = a₂) (d1 : E₁ (T₀.pt (T₀.path sc 1)) = a₀)
    (ix : ∀ t, I (T₀.pt (T₀.path sx t)) = T₁.pt (T₁.path tx t))
    (iy : ∀ t, I (T₀.pt (T₀.path sy t)) = T₁.pt (T₁.path ty t))
    (fx : ∀ t, E₂ (T₁.pt (T₁.path tx t)) = W.pt (W.path wx t))
    (n₁ : ∀ p, T₀.cnt p = V.cnt (E₁ p) + 2 * ((if T₀.pt (T₀.path sc 0) = p then 1 else 0) +
      if T₀.pt (T₀.path sc 1) = p then 1 else 0))
    (n : ∀ p, T₀.cnt p = T₁.cnt (I p))
    (n₂ : ∀ p, T₁.cnt p = W.cnt (E₂ p) + 2 * ((if T₁.pt (T₁.path ty 0) = p then 1 else 0) +
      if T₁.pt (T₁.path ty 1) = p then 1 else 0)) :
    W.cnt (E₂ (I (E₁.symm a₁))) + 2 = V.cnt a₁ ∧ 0 < W.cnt (E₂ (I (E₁.symm a₁))) := by
  obtain ⟨q, rfl⟩ := E₁.surjective a₁
  rw [E₁.symm_apply_apply]
  constructor
  · have c₀ := n₁ q
    have c₁ := n₂ (I q)
    rw [← n q] at c₁
    have k0 : T₀.pt (T₀.path sc 0) = q ↔ a₂ = E₁ q := by rw [← E₁.injective.eq_iff, d0]
    have k1 : ¬ T₀.pt (T₀.path sc 1) = q := by rw [← E₁.injective.eq_iff, d1]; exact h0
    have k (t) : T₁.pt (T₁.path ty t) = I q ↔ V.pt (V.path vy t) = E₁ q := by
      rw [← ey, E₁.injective.eq_iff, ← I.injective.eq_iff, iy]
    simp only [k0, k1, ite_false] at c₀
    simp only [k] at c₁
    rcases ay with ⟨a, b⟩ | ⟨a, b⟩
    · simp only [a, b, ite_true] at c₁
      omega
    · simp only [a, b, ite_true] at c₁
      omega
  · -- the side `x` still ends there
    refine cnt_pos wx ?_
    have g (t) (h : V.pt (V.path vx t) = E₁ q) : W.pt (W.path wx t) = E₂ (I q) := by
      rw [← fx, ← ix, E₁.injective ((ex t).trans h)]
    rcases ax with ⟨-, b⟩ | ⟨-, b⟩
    · exact Or.inr (g 1 b)
    · exact Or.inl (g 0 b)

/-- `flip_corner` with a new letter `c`: from `xyR₁zR₂`, where `z` is `y` or `y⁻¹`, cut off the triangle
`xyc` and glue it at `z`. -/
lemma flip_new (c : α) (x y z : α × Bool) (R₁ R₂ : Word α) (hz : z.1 = y.1) (xy : x.1 ≠ y.1)
    (cx : c ≠ x.1) (cy : c ≠ y.1) (y₁ : y.1 ∉ names R₁) (y₂ : y.1 ∉ names R₂)
    (c₁ : c ∉ names R₁) (c₂ : c ∉ names R₂) (p : Surface ([x, y] ++ (R₁ ++ z :: R₂)))
    (h0 : (poly ([x, y] ++ (R₁ ++ z :: R₂))).pt (circ ([x, y] ++ (R₁ ++ z :: R₂)).length 0) ≠ p)
    (h1 : (poly ([x, y] ++ (R₁ ++ z :: R₂))).pt (circ ([x, y] ++ (R₁ ++ z :: R₂)).length 1) = p) :
    ∃ W : Word α, (names W).Perm ([c, x.1, c] ++ names R₁ ++ names R₂) ∧
      ∃ E : Surface ([x, y] ++ (R₁ ++ z :: R₂)) ≃ₜ Surface W,
        (poly W).cnt (E p) + 2 = (poly ([x, y] ++ (R₁ ++ z :: R₂))).cnt p ∧ 0 < (poly W).cnt (E p) := by
  classical
  -- the second part, with the side `y⁻¹` at the end
  obtain ⟨M, hM, ⟨j⟩⟩ : ∃ M : Word α, (names M).Perm (c :: (names R₁ ++ names R₂)) ∧
      Nonempty (Iso (poly ((R₁ ++ z :: R₂) ++ [(c, !true)])) (poly (M ++ [(y.1, !y.2)]))) := by
    by_cases hs : z.2 = y.2
    · obtain rfl : z = y := Prod.ext hz hs
      refine ⟨invRev R₁ ++ (c, true) :: invRev R₂, ?_, ⟨?_⟩⟩
      · simp only [names_append, names_cons, names_invRev]
        exact List.perm_middle.trans (((List.reverse_perm _).append (List.reverse_perm _)).cons _)
      · exact (invert _).trans ((isoOfEq (by words; rfl)).trans
          ((rotate ((c, true) :: invRev R₂ ++ [bar z]) (invRev R₁)).trans (isoOfEq (by words))))
    · obtain rfl : z = bar y := eq_bar hz fun e => hs (congrArg Prod.snd e)
      refine ⟨R₂ ++ [(c, false)] ++ R₁, ?_, ⟨?_⟩⟩
      · simp only [names_append, names_cons, names_nil, List.append_assoc]
        exact List.perm_middle.trans ((List.perm_append_comm).cons _)
      · exact (isoOfEq (by words; rfl)).trans
          ((rotate (R₁ ++ [bar y]) (R₂ ++ [(c, false)])).trans (isoOfEq (by words)))
  have yM : y.1 ∉ names M := fun h => by
    have := hM.mem_iff.mp h
    simp only [List.mem_cons, List.mem_append] at this; tauto
  obtain ⟨E₁, s₁, n₁, d₁⟩ := cut_count (P := [x, y]) (Q := R₁ ++ z :: R₂) (by simp) (by simp) c true
    (by letters) (by letters)
  obtain ⟨E₂, s₂, n₂, -⟩ := cut_count (P := [(c, true), x]) (Q := M) (by simp) (by
    rintro rfl; simpa using hM.length_eq) y.1 y.2 (by letters) yM
  let i := (rotate [x, y] [(c, true)]).sum j
  have m := i.match
  refine ⟨[(c, true), x] ++ M, ?_, E₁.symm.trans (i.homeo.trans E₂), ?_⟩
  · simp only [names_append, names_cons, names_nil]
    refine ((hM.append_left [c, x.1])).trans ?_
    simp
  have l3 : 2 < ([x, y] ++ (R₁ ++ z :: R₂)).length := by simp
  have ax := poly_ends ([x, y] ++ (R₁ ++ z :: R₂)) ⟨0, by omega⟩
  have ay := poly_ends ([x, y] ++ (R₁ ++ z :: R₂)) ⟨1, by omega⟩
  have e1 : (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
  have e2 : (((1 : ℕ) : ℝ) + 1) = ((2 : ℕ) : ℝ) := by norm_num
  dsimp only at ax ay
  rw [e1, Nat.cast_zero] at ax
  rw [e2, Nat.cast_one] at ay
  subst h1
  exact count_steps (T₀ := two ([x, y] ++ [(c, true)]) ((R₁ ++ z :: R₂) ++ [(c, !true)]))
    (T₁ := two ([(c, true), x] ++ [(y.1, y.2)]) (M ++ [(y.1, !y.2)])) E₁ i.homeo E₂ h0
    ⟨0, by omega⟩ ⟨1, by omega⟩ (Sum.inl ⟨0, by simp⟩) (Sum.inl ⟨1, by simp⟩) (Sum.inl ⟨2, by simp⟩)
    (Sum.inl ⟨1, by simp⟩) (Sum.inl ⟨2, by simp⟩) ⟨1, by simp⟩
    (ax.imp (fun h => ⟨congrArg _ h.1, congrArg _ h.2⟩) fun h => ⟨congrArg _ h.1, congrArg _ h.2⟩)
    (ay.imp (fun h => ⟨congrArg _ h.1, congrArg _ h.2⟩) fun h => ⟨congrArg _ h.1, congrArg _ h.2⟩)
    (fun t => s₁ _ _ t rfl) (fun t => s₁ _ _ t rfl) (d₁ rfl _ rfl).1 (d₁ rfl _ rfl).2
    (fun t => m.side _ _ t rfl) (fun t => m.side _ _ t rfl) (fun t => s₂ _ _ t rfl)
    (n₁ _ rfl) m.cnt (n₂ _ rfl)

/-- New names for the letters do not change the number of ends at a point. -/
lemma rename_cnt {β : Type*} (φ : α → β) (W : Word α)
    (inj : ∀ a ∈ names W, ∀ b ∈ names W, φ a = φ b → a = b) :
    ∃ E : Surface W ≃ₜ Surface (W.map (ren φ fun _ => false)),
      (∀ z, E ((poly W).pt z) = (poly (W.map (ren φ fun _ => false))).pt z) ∧
      ∀ p, (poly W).cnt p = (poly (W.map (ren φ fun _ => false))).cnt (E p) := by
  classical
  let W' := W.map (ren φ fun _ => false)
  let σ : Fin W.length ≃ Fin W'.length := finCongr (List.length_map _).symm
  have get (i : Fin W.length) : W'[((σ i : Fin W'.length) : ℕ)] = (φ W[(i : ℕ)].1, W[(i : ℕ)].2) := by
    change (W.map (ren φ fun _ => false))[(i : ℕ)]'(by simp) = _
    rw [List.getElem_map]; simp [ren]
  have pth (i t) : (poly W').path (σ i) t = (poly W).path i t :=
    path_val (List.length_map _) (get i) rfl
  have let' (i j) : (poly W).letter i = (poly W).letter j ↔
      (poly W').letter (σ i) = (poly W').letter (σ j) := by
    change W[(i : ℕ)].1 = W[(j : ℕ)].1 ↔ W'[((σ i : Fin W'.length) : ℕ)].1 = W'[((σ j : Fin W'.length) : ℕ)].1
    rw [get, get]
    exact ⟨congrArg φ, inj _ (List.mem_map_of_mem (List.getElem_mem i.2)) _
      (List.mem_map_of_mem (List.getElem_mem j.2))⟩
  let E : Surface W ≃ₜ Surface W' := Gluing.homeo (Homeomorph.refl Disc)
    (by
      rintro p q ⟨s, s', t, h, rfl, rfl⟩
      exact ⟨σ s, σ s', t, (let' s s').mp h, (pth s t).symm, (pth s' t).symm⟩)
    (by
      rintro p q ⟨s, s', t, h, rfl, rfl⟩
      obtain ⟨s, rfl⟩ := σ.surjective s
      obtain ⟨s', rfl⟩ := σ.surjective s'
      exact ⟨s, s', t, (let' s s').mpr h, pth s t, pth s' t⟩)
  refine ⟨E, fun _ => rfl, fun p => ?_⟩
  unfold Gluing.cnt
  refine Fintype.sum_equiv σ _ _ fun s => ?_
  have key (t : unitInterval) : (poly W').pt ((poly W').path (σ s) t) = E p ↔
      (poly W).pt ((poly W).path s t) = p := by
    rw [pth, ← E.injective.eq_iff]; rfl
  exact congrArg₂ _ (if_congr (key 0).symm rfl rfl) (if_congr (key 1).symm rfl rfl)

/-- Cut off the triangle with the sides `x, y` and glue it at the other side `z` with the letter of `y`.
If the corner `p` between `x` and `y` is not glued to the start of `x`, then the new word has one corner
less in the class of `p` (two ends of sides less), but still one. -/
theorem flip_corner (x y z : α × Bool) (R₁ R₂ : Word α) (hz : z.1 = y.1) (xy : x.1 ≠ y.1)
    (y₁ : y.1 ∉ names R₁) (y₂ : y.1 ∉ names R₂) (p : Surface ([x, y] ++ (R₁ ++ z :: R₂)))
    (h0 : (poly ([x, y] ++ (R₁ ++ z :: R₂))).pt (circ ([x, y] ++ (R₁ ++ z :: R₂)).length 0) ≠ p)
    (h1 : (poly ([x, y] ++ (R₁ ++ z :: R₂))).pt (circ ([x, y] ++ (R₁ ++ z :: R₂)).length 1) = p) :
    ∃ W : Word α, (names W).Perm (names ([x, y] ++ (R₁ ++ z :: R₂))) ∧
      ∃ E : Surface ([x, y] ++ (R₁ ++ z :: R₂)) ≃ₜ Surface W,
        (poly W).cnt (E p) + 2 = (poly ([x, y] ++ (R₁ ++ z :: R₂))).cnt p ∧ 0 < (poly W).cnt (E p) := by
  obtain ⟨E₁, e₁, c₁⟩ := rename_cnt some ([x, y] ++ (R₁ ++ z :: R₂)) fun _ _ _ _ h => Option.some_injective _ h
  have l : ([x, y] ++ (R₁ ++ z :: R₂)).map (ren some fun _ => false) =
      [(some x.1, x.2), (some y.1, y.2)] ++ (lift R₁ ++ (some z.1, z.2) :: lift R₂) := by
    change lift _ = _
    simp only [lift_append, lift_cons, lift_nil]
  have len : ([x, y] ++ (R₁ ++ z :: R₂)).length
      = (([x, y] ++ (R₁ ++ z :: R₂)).map (ren some fun _ => false)).length := (List.length_map _).symm
  have h0' := fun h => h0 (E₁.injective ((e₁ _).trans
    ((congrArg (poly _).pt (congrArg (fun n => circ n 0) len)).trans h)))
  have h1' := (congrArg (poly _).pt (congrArg (fun n => circ n 1) len)).symm.trans
    ((e₁ _).symm.trans (congrArg E₁ h1))
  generalize ([x, y] ++ (R₁ ++ z :: R₂)).map (ren some fun _ => false) = L at *
  subst l
  obtain ⟨U, hU, E₂, c₂, pos⟩ := flip_new none (some x.1, x.2) (some y.1, y.2) (some z.1, z.2) (lift R₁)
    (lift R₂) (by simp [hz]) (by simpa using xy) (by simp) (by simp) (by letters) (by letters)
    (by letters) (by letters) (E₁ p) h0' h1'
  have yU : some y.1 ∉ names U := fun h => by
    have := hU.mem_iff.mp h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_names_lift,
      reduceCtorEq, false_or, Option.some.injEq] at this
    grind
  obtain ⟨E₃, -, c₃⟩ := rename_cnt (fun o => o.getD y.1) U (by
    rintro (_ | a) ha (_ | b) hb e
    · rfl
    · exact absurd (by rw [show y.1 = b from e]; exact hb) yU
    · exact absurd (by rw [show y.1 = a from Eq.symm e]; exact ha) yU
    · exact congrArg some e)
  refine ⟨_, ?_, E₁.trans (E₂.trans E₃), ?_⟩
  · have e : names (U.map (ren (fun o => o.getD y.1) fun _ => false)) = (names U).map fun o => o.getD y.1 := by
      simp [names, ren, Function.comp_def]
    rw [e]
    refine (hU.map _).trans ?_
    have nl (X : Word α) : (names (lift X)).map (fun o => o.getD y.1) = names X := by
      simp [names, lift, ren, Function.comp_def]
    simp only [List.map_append, nl, List.map_cons, List.map_nil, Option.getD_none, Option.getD_some]
    simp only [names, hz]
    classical
    rw [List.perm_iff_count]
    intro a
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  · change (poly _).cnt (E₃ (E₂ (E₁ p))) + 2 = _ ∧ 0 < (poly _).cnt (E₃ (E₂ (E₁ p)))
    rw [← c₃, c₁]
    exact ⟨c₂, pos⟩

end
end Arche.Lessons.SurfaceWords.Corners
