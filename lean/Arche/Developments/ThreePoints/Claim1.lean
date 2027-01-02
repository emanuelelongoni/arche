import Arche.Developments.ThreePoints.Shared

set_option autoImplicit false

namespace Arche.Developments.ThreePoints.Claim1

/-!
Certificate for the claim `m1` of `dev.geo.affine.determined.three-points`, stated in the opening:
parallel rays respect averages, rays from one point need not even respect midpoints.

`line ℝ A A'` is the line through `A` and `A'`, for `A ≠ A'`. The projection along the shift `d`
sends a point `Q` of the first line to the point of the second line that has the form `Q + s d`.
-/

open PointsWithoutOrigin.Claim2 (average average_indep)
open PointsWithoutOrigin.Claim4 (line)
open Lessons.First.G1Affine.Frames Lessons.First.G1Affine.Determined Shared

section
variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]

/-- Two shifts `w ≠ 0` and `d` that is not a multiple of `w` give coordinates `φ`, `ψ`. -/
theorem exists_coords (hV : Module.finrank ℝ V = 2) {w d : V} (hw : w ≠ 0)
    (hd : ∀ t : ℝ, d ≠ t • w) : ∃ φ ψ : V →ₗ[ℝ] ℝ, (∀ v, v = φ v • w + ψ v • d) ∧
      ∀ s t : ℝ, φ (s • w + t • d) = s := by
  have hi : LinearIndependent ℝ ![w, d] :=
    (LinearIndependent.pair_iff' hw).2 fun t h => hd t h.symm
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let b := basisOfLinearIndependentOfCardEqFinrank hi (by simp [hV])
  have h0 : b 0 = w := by simp [b]
  have h1 : b 1 = d := by simp [b]
  refine ⟨b.coord 0, b.coord 1, fun v => ?_, fun s t => ?_⟩
  · have h := b.sum_repr v
    rw [Fin.sum_univ_two, h0, h1] at h
    exact h.symm
  · rw [← h0, ← h1]
    simp

/-- The projection of the whole plane along `d` to the line through `B` and `B'` is an affine map.
Its value at `Q` is the only point of this line that has the form `Q + s d`. -/
theorem exists_projection (hV : Module.finrank ℝ V = 2) {B B' : X} (hB : B ≠ B') {d : V}
    (hd : ∀ t : ℝ, d ≠ t • (B' -ᵥ B)) : ∃ f : X → X, IsAffine ℝ f ∧
      ∀ Q R : X, (R ∈ line ℝ B B' ∧ ∃ s : ℝ, R = (s • d) +ᵥ Q) ↔ R = f Q := by
  obtain ⟨φ, ψ, h1, h2⟩ := exists_coords hV (vsub_ne_zero.2 hB.symm) hd
  refine ⟨fun Q => (φ (Q -ᵥ B) • (B' -ᵥ B)) +ᵥ B,
    ⟨φ.smulRight (B' -ᵥ B), fun P v => ?_⟩, fun Q R => ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [LinearMap.smulRight_apply, vadd_vadd, vadd_vsub_assoc, map_add, add_smul]
  · obtain ⟨u, rfl⟩ : ∃ u : V, Q = u +ᵥ B := ⟨Q -ᵥ B, (vsub_vadd Q B).symm⟩
    rintro ⟨⟨t, rfl⟩, s, hs⟩
    rw [vadd_vadd] at hs
    have h : u = t • (B' -ᵥ B) + (-s) • d := by
      rw [vadd_right_cancel B hs]
      module
    have h3 : φ u = t := by rw [h, h2]
    simp only [vadd_vsub, h3]
  · obtain ⟨u, rfl⟩ : ∃ u : V, Q = u +ᵥ B := ⟨Q -ᵥ B, (vsub_vadd Q B).symm⟩
    rintro rfl
    refine ⟨⟨_, rfl⟩, -ψ u, ?_⟩
    simp only [vadd_vsub, vadd_vadd]
    congr 1
    calc φ u • (B' -ᵥ B) = -ψ u • d + (φ u • (B' -ᵥ B) + ψ u • d) := by module
      _ = -ψ u • d + u := by rw [← h1 u]

end

/-- The ray from the camera `(0, 0, 1)` to the point `(x, y, 0)` of the floor meets the picture
plane, where the first coordinate is 1, only in `(1, y/x, 1 - 1/x)`. -/
theorem picture {x : ℝ} (hx : x ≠ 0) (y : ℝ) (R : ℝ × ℝ × ℝ) :
    R ∈ line ℝ ((0, 0, 1) : ℝ × ℝ × ℝ) (x, y, 0) ∧ R.1 = 1 ↔ R = (1, y / x, 1 - 1 / x) := by
  constructor
  · rintro ⟨⟨t, rfl⟩, h⟩
    simp only [vsub_eq_sub, vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul,
      sub_zero, add_zero] at h
    have ht : t = 1 / x := by rw [eq_div_iff hx, h]
    subst ht
    ext <;> simp [hx]
    · ring
    · ring
  · rintro rfl
    refine ⟨⟨1 / x, ?_⟩, rfl⟩
    ext <;> simp [hx]
    · ring
    · ring

/-- The claim `m1`. -/
theorem certificate :
    -- let two lines `AA'` and `BB'` of a real plane be given, and a direction `d` parallel to
    -- neither
    (∀ (V X : Type*) [AddCommGroup V] [Module ℝ V] [AddTorsor V X], Module.finrank ℝ V = 2 →
      ∀ (A A' B B' : X) (d : V), A ≠ A' → B ≠ B' →
        (∀ t : ℝ, d ≠ t • (A' -ᵥ A)) → (∀ t : ℝ, d ≠ t • (B' -ᵥ B)) →
        -- each point `Q` has exactly one projection to the second line along `d`
        (∀ Q : X, ∃! R : X, R ∈ line ℝ B B' ∧ ∃ s : ℝ, R = (s • d) +ᵥ Q) ∧
        -- let `p` be the projection from the first line to the second
        ∀ p : X → X,
          (∀ Q ∈ line ℝ A A', p Q ∈ line ℝ B B' ∧ ∃ s : ℝ, p Q = (s • d) +ᵥ Q) →
          -- it is a bijection of the lines
          Set.BijOn p (line ℝ A A') (line ℝ B B') ∧
          -- it is affine: it is the restriction of an affine map of the plane,
          (∃ f : X → X, IsAffine ℝ f ∧ ∀ Q ∈ line ℝ A A', p Q = f Q) ∧
          -- and it respects all averages of points of the first line
          (∀ (n : ℕ) (l : Fin n → ℝ) (P : Fin n → X), ∑ i, l i = 1 →
            (∀ i, P i ∈ line ℝ A A') → ∀ O O' : X, average l P O ∈ line ℝ A A' ∧
              p (average l P O) = average l (fun i => p (P i)) O') ∧
          -- so midpoints go to midpoints, and a third of the way to a third of the way
          (∀ P ∈ line ℝ A A', ∀ Q ∈ line ℝ A A', ∀ O O' : X,
            p (average ![1 / 2, (1 / 2 : ℝ)] ![P, Q] O) =
              average ![1 / 2, (1 / 2 : ℝ)] ![p P, p Q] O' ∧
            p (average ![2 / 3, (1 / 3 : ℝ)] ![P, Q] O) =
              average ![2 / 3, (1 / 3 : ℝ)] ![p P, p Q] O')) ∧
    -- the example: the centre `(0,0)`, the line through `(1,0)` and `(1,1)`, and the line through
    -- `(2,0)` and `(0,2)`; the centre is on neither
    ((0, 0) ∉ line ℝ ((1, 0) : ℝ × ℝ) (1, 1) ∧ (0, 0) ∉ line ℝ ((2, 0) : ℝ × ℝ) (0, 2) ∧
      -- `(1, 1/2)` is the midpoint of `(1,0)` and `(1,1)`
      ((1, 1 / 2) : ℝ × ℝ) = average ![1 / 2, (1 / 2 : ℝ)] ![(1, 0), (1, 1)] 0 ∧
      -- the rays from the centre through these points meet the second line only in the points
      -- `(2,0)`, `(1,1)` and `(4/3, 2/3)`
      (∀ R : ℝ × ℝ, R ∈ line ℝ (0, 0) ((1, 0) : ℝ × ℝ) ∧ R ∈ line ℝ (2, 0) ((0, 2) : ℝ × ℝ) ↔
        R = (2, 0)) ∧
      (∀ R : ℝ × ℝ, R ∈ line ℝ (0, 0) ((1, 1) : ℝ × ℝ) ∧ R ∈ line ℝ (2, 0) ((0, 2) : ℝ × ℝ) ↔
        R = (1, 1)) ∧
      (∀ R : ℝ × ℝ, R ∈ line ℝ (0, 0) ((1, 1 / 2) : ℝ × ℝ) ∧
        R ∈ line ℝ (2, 0) ((0, 2) : ℝ × ℝ) ↔ R = (4 / 3, 2 / 3)) ∧
      -- and `(4/3, 2/3)` is not the midpoint of `(2,0)` and `(1,1)`
      ((4 / 3, 2 / 3) : ℝ × ℝ) ≠ average ![1 / 2, (1 / 2 : ℝ)] ![(2, 0), (1, 1)] 0) ∧
    -- a camera nearby: it is at `(0, 0, 1)`, the floor is the plane `z = 0`, and the picture plane
    -- is the plane `x = 1`. The picture of the point `(x, y, 0)` is `(1, y/x, 1 - 1/x)`
    ((∀ x y : ℝ, x ≠ 0 → ∀ R : ℝ × ℝ × ℝ,
        R ∈ line ℝ ((0, 0, 1) : ℝ × ℝ × ℝ) (x, y, 0) ∧ R.1 = 1 ↔ R = (1, y / x, 1 - 1 / x)) ∧
      -- the rectangle on the floor with the corners `(1,0)`, `(2,0)`, `(1,1)`, `(2,1)` has a picture
      -- with four corners `A'`, `B'`, `C'`, `D'`
      ∃ A' B' C' D' : ℝ × ℝ × ℝ,
        (∀ R, R ∈ line ℝ ((0, 0, 1) : ℝ × ℝ × ℝ) (1, 0, 0) ∧ R.1 = 1 ↔ R = A') ∧
        (∀ R, R ∈ line ℝ ((0, 0, 1) : ℝ × ℝ × ℝ) (2, 0, 0) ∧ R.1 = 1 ↔ R = B') ∧
        (∀ R, R ∈ line ℝ ((0, 0, 1) : ℝ × ℝ × ℝ) (1, 1, 0) ∧ R.1 = 1 ↔ R = C') ∧
        (∀ R, R ∈ line ℝ ((0, 0, 1) : ℝ × ℝ × ℝ) (2, 1, 0) ∧ R.1 = 1 ↔ R = D') ∧
        -- which is not a parallelogram, in whatever order one takes the corners
        A' + D' ≠ B' + C' ∧ A' + B' ≠ C' + D' ∧ A' + C' ≠ B' + D') := by
  refine ⟨?_, ?_, fun x y hx R => picture hx y R, _, _, _, _, picture one_ne_zero 0,
    picture two_ne_zero 0, picture one_ne_zero 1, picture two_ne_zero 1, ?_, ?_, ?_⟩
  · intro V X _ _ _ hV A A' B B' d hA hB hdA hdB
    obtain ⟨f, hf, hfR⟩ := exists_projection hV hB hdB
    obtain ⟨g, -, hgR⟩ := exists_projection hV hA hdA
    refine ⟨fun Q => ⟨f Q, (hfR Q _).2 rfl, fun R hR => (hfR Q R).1 hR⟩, fun p hp => ?_⟩
    have hpf : ∀ Q ∈ line ℝ A A', p Q = f Q := fun Q hQ => (hfR Q _).1 (hp Q hQ)
    have back : ∀ (Q R : X) (s : ℝ), R = (s • d) +ᵥ Q → Q = (-s • d) +ᵥ R := by
      rintro Q R s rfl
      rw [neg_smul, neg_vadd_vadd]
    have avg : ∀ (n : ℕ) (l : Fin n → ℝ) (P : Fin n → X), ∑ i, l i = 1 →
        (∀ i, P i ∈ line ℝ A A') → ∀ O O' : X, average l P O ∈ line ℝ A A' ∧
          p (average l P O) = average l (fun i => p (P i)) O' := by
      intro n l P hl hP O O'
      have hm := average_mem_line hl hP O
      refine ⟨hm, ?_⟩
      rw [hpf _ hm, map_average hf P hl O O']
      congr 1
      exact funext fun i => (hpf _ (hP i)).symm
    refine ⟨⟨fun Q hQ => (hp Q hQ).1, fun Q hQ Q' hQ' h => ?_, fun R hR => ?_⟩, ⟨f, hf, hpf⟩, avg,
      fun P hP Q hQ O O' => ?_⟩
    · -- `Q` is the projection of `p(Q)` to the first line
      obtain ⟨s, hs⟩ := (hp Q hQ).2
      obtain ⟨s', hs'⟩ := (hp Q' hQ').2
      rw [(hgR (p Q) Q).1 ⟨hQ, _, back _ _ _ hs⟩, h,
        ← (hgR (p Q') Q').1 ⟨hQ', _, back _ _ _ hs'⟩]
    · obtain ⟨hQ, s, hs⟩ := (hgR R (g R)).2 rfl
      exact ⟨g R, hQ, (hpf _ hQ).trans ((hfR _ _).1 ⟨hR, _, back _ _ _ hs⟩).symm⟩
    · have two : ∀ s t : ℝ, s + t = 1 → p (average ![s, t] ![P, Q] O) =
          average ![s, t] ![p P, p Q] O' := by
        intro s t hst
        have hmem : ∀ i, (![P, Q] : Fin 2 → X) i ∈ line ℝ A A' := by
          simp [Fin.forall_fin_two, hP, hQ]
        rw [(avg 2 ![s, t] ![P, Q] (by simpa [Fin.sum_univ_two] using hst) hmem O O').2]
        congr 1
        funext i
        fin_cases i <;> rfl
      exact ⟨two _ _ (by norm_num), two _ _ (by norm_num)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨t, ht⟩
      simp at ht
    · rintro ⟨t, ht⟩
      simp only [vsub_eq_sub, vadd_eq_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at ht
      linarith [ht.1, ht.2]
    · simp only [average, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ext <;> norm_num
    · rintro ⟨x, y⟩
      constructor
      · rintro ⟨⟨s, hs⟩, t, ht⟩
        simp only [vsub_eq_sub, vadd_eq_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hs ht
        ext <;> dsimp only <;> linarith [hs.1, hs.2, ht.1, ht.2]
      · rintro h
        rw [h]
        exact ⟨⟨2, by ext <;> norm_num⟩, 0, by ext <;> norm_num⟩
    · rintro ⟨x, y⟩
      constructor
      · rintro ⟨⟨s, hs⟩, t, ht⟩
        simp only [vsub_eq_sub, vadd_eq_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hs ht
        ext <;> dsimp only <;> linarith [hs.1, hs.2, ht.1, ht.2]
      · rintro h
        rw [h]
        exact ⟨⟨1, by ext <;> norm_num⟩, 1 / 2, by ext <;> norm_num⟩
    · rintro ⟨x, y⟩
      constructor
      · rintro ⟨⟨s, hs⟩, t, ht⟩
        simp only [vsub_eq_sub, vadd_eq_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hs ht
        ext <;> dsimp only <;> linarith [hs.1, hs.2, ht.1, ht.2]
      · rintro h
        rw [h]
        exact ⟨⟨4 / 3, by ext <;> norm_num⟩, 1 / 3, by ext <;> norm_num⟩
    · intro h
      simp only [average, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      have := congrArg Prod.fst h
      norm_num at this
  all_goals
    intro h
    norm_num [Prod.ext_iff] at h

end Arche.Developments.ThreePoints.Claim1
