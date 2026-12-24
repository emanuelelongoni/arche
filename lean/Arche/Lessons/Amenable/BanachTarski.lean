import Arche.Lessons.Amenable.Sphere
import Mathlib.Analysis.Real.Pi.Irrational

/-! The second half of the proof of the paradox of Banach and Tarski: from the sphere to balls, and
from balls to all bounded sets that contain a ball. Steps 1 and 2 are in `Sphere.lean`. -/

namespace Arche.Lessons.Amenable.BanachTarski

open Set Metric
open scoped Pointwise
open Arche.Lessons.Amenable.Equidecomposable
open Arche.Lessons.Amenable.Rotations (SO3)
open Arche.Lessons.Amenable.Sphere

noncomputable section

/-- The group of the motions `x ↦ gx + b` with `g ∈ SO(3)` and `b ∈ ℝ³`. -/
def Motions : Subgroup (Equiv.Perm E) where
  carrier := {f | ∃ (g : SO3) (b : E), ∀ x, f x = g • x + b}
  mul_mem' := by
    rintro f f' ⟨g, b, h⟩ ⟨g', b', h'⟩
    refine ⟨g * g', g • b' + b, fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, h, h', smul_add', mul_smul, add_assoc]
  one_mem' := ⟨1, 0, fun x => by simp⟩
  inv_mem' := by
    rintro f ⟨g, b, h⟩
    refine ⟨g⁻¹, -(g⁻¹ • b), fun x => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, h, ← sub_eq_add_neg, ← smul_sub, smul_inv_smul, sub_add_cancel]

/-- The motion `x ↦ gx + b`. -/
def motion (g : SO3) (b : E) : Motions :=
  ⟨⟨fun x => g • x + b, fun y => g⁻¹ • (y - b), fun x => by simp, fun y => by simp⟩, g, b,
    fun _ => rfl⟩

lemma motion_smul (g : SO3) (b x : E) : motion g b • x = g • x + b := rfl

/-- The translation by `b`. -/
abbrev shift (b : E) : Motions := motion 1 b

lemma shift_smul (b x : E) : shift b • x = x + b := by rw [motion_smul, one_smul]

lemma rotations_are_motions {P Q : Set E} (h : Equi SO3 P Q) : Equi Motions P Q :=
  Equi.map (fun g => motion g 0) (fun g x => by rw [motion_smul, add_zero]) h

/-! ### Step 3: the ball -/

/-- The part of `K` without `0` over a subset `M` of the sphere: all `tx ∈ K` with `x ∈ M`, `t > 0`. -/
def hat (K M : Set E) : Set E := {y | y ∈ K ∧ y ≠ 0 ∧ ‖y‖⁻¹ • y ∈ M}

/-- The description of the prose. -/
lemma mem_hat {K M : Set E} (hM : M ⊆ S2) (y : E) :
    y ∈ hat K M ↔ y ∈ K ∧ ∃ x ∈ M, ∃ t : ℝ, 0 < t ∧ y = t • x := by
  constructor
  · rintro ⟨hK, h0, h⟩
    have := norm_pos_iff.mpr h0
    exact ⟨hK, _, h, ‖y‖, this, by rw [smul_smul, mul_inv_cancel₀ this.ne', one_smul]⟩
  · rintro ⟨hK, x, hx, t, ht, rfl⟩
    have unit : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (hM hx)
    have size : ‖t • x‖ = t := by rw [norm_smul, unit, mul_one, Real.norm_of_nonneg ht.le]
    refine ⟨hK, fun h => ?_, ?_⟩
    · rw [h, norm_zero] at size
      exact ht.ne size
    · rwa [size, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

lemma hat_smul {K : Set E} (inv : ∀ (g : SO3) x, g • x ∈ K ↔ x ∈ K) (g : SO3) (M : Set E) :
    g • hat K M = hat K (g • M) := by
  ext y
  rw [mem_smul_set_iff_inv_smul_mem]
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [inv, norm_smul', ← smul_real, mem_smul_set_iff_inv_smul_mem, ne_eq, ne_eq, inv_smul_eq_iff,
    smul_zero']

/-- If `M ∼ N` by rotations, the parts over `M` and `N` are equidecomposable by the same ones. -/
lemma hat_equi {K : Set E} (inv : ∀ (g : SO3) x, g • x ∈ K ↔ x ∈ K) {M N : Set E}
    (h : Equi SO3 M N) : Equi SO3 (hat K M) (hat K N) := by
  obtain ⟨n, P, g, h₁, rfl, h₃, rfl⟩ := h
  have dis {M N : Set E} (h : Disjoint M N) : Disjoint (hat K M) (hat K N) :=
    disjoint_left.mpr fun _ a b => disjoint_left.mp h a.2.2 b.2.2
  have uni (P : Fin n → Set E) : ⋃ i, hat K (P i) = hat K (⋃ i, P i) := by
    ext y
    simp only [hat, mem_iUnion, mem_ofPred_eq, exists_and_left]
  refine ⟨n, fun i => hat K (P i), g, fun i j hij => dis (h₁ hij), uni P, ?_, ?_⟩
  · intro i j hij
    change Disjoint (g i • hat K (P i)) (g j • hat K (P j))
    rw [hat_smul inv, hat_smul inv]
    exact dis (h₃ hij)
  · simp_rw [hat_smul inv]
    exact uni _

lemma hat_sphere (K : Set E) : hat K S2 = K \ {0} := by
  ext y
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hK, h0⟩
    refine ⟨hK, h0, mem_sphere_zero_iff_norm.mpr ?_⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]

lemma punctured {K : Set E} (inv : ∀ (g : SO3) x, g • x ∈ K ↔ x ∈ K) {r : ℝ} (hr : 0 < r)
    (hK : ball 0 r ⊆ K) : Paradoxical SO3 (K \ {0}) := by
  obtain ⟨-, M, N, hd, hu, hM, hN⟩ := sphere_paradoxical
  rw [← hat_sphere]
  refine ⟨?_, hat K M, hat K N, ?_, ?_, hat_equi inv hM, hat_equi inv hN⟩
  · rw [hat_sphere]
    have size : ‖pole (r / 2)‖ = r / 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sq]
      simp [pole, dotProduct, Fin.sum_univ_three, sq]
    refine ⟨pole (r / 2), hK ?_, ?_⟩
    · rw [mem_ball_zero_iff, size]
      linarith
    · intro h
      rw [mem_singleton_iff.mp h, norm_zero] at size
      linarith
  · exact disjoint_left.mpr fun _ a b => disjoint_left.mp hd a.2.2 b.2.2
  · rw [← hu]
    ext y
    simp only [hat, mem_union, mem_ofPred_eq]
    tauto

/-- A rotation about an axis that does not contain `0` moves `0` to infinitely many points of the
ball, so that `0` is absorbed. -/
lemma puncture {K : Set E} {r : ℝ} (hr : 0 < r) (hK : ball 0 r ⊆ K) :
    Equi Motions K (K \ {0}) := by
  let a : E := !₂[r / 4, 0, 0]
  have size : ‖a‖ = r / 4 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sq]
    simp [a, dotProduct, Fin.sum_univ_three, sq]
  let θ : ℝ := √2 * Real.pi
  let σ : Motions := motion (turn θ) (a - turn θ • a)
  have power (n : ℕ) : σ ^ n • (0 : E) = turn (n * θ) • (-a) + a := by
    induction n with
    | zero => simp [turn_zero]
    | succ n ih =>
      rw [pow_succ', mul_smul, ih, motion_smul, smul_add', ← mul_smul, ← turn_add]
      have : θ + n * θ = ((n + 1 : ℕ) : ℝ) * θ := by push_cast; ring
      rw [this]
      abel
  refine absorb σ ?_ ?_
  · intro n
    rw [smul_set_singleton, singleton_subset_iff, power]
    apply hK
    rw [mem_ball_zero_iff]
    calc _ ≤ ‖turn (n * θ) • (-a)‖ + ‖a‖ := norm_add_le _ _
      _ = r / 2 := by rw [norm_smul', norm_neg, size]; ring
      _ < r := by linarith
  · intro n hn
    rw [smul_set_singleton, disjoint_singleton, power]
    intro h
    have fixed : turn (n * θ) • (-a) = -a := eq_neg_of_add_eq_zero_left h
    obtain ⟨k, hk⟩ := turn_fixes fixed (.inl (by simp [a, hr.ne']))
    have ne : (n : ℝ) ≠ 0 := by positivity
    apply (irrational_sqrt_two.natCast_mul (show n ≠ 0 by omega)).ne_int (2 * k)
    apply mul_right_cancel₀ Real.pi_ne_zero
    push_cast
    linear_combination -hk

/-- A ball with the centre `0`, with or without its border, is paradoxical. -/
lemma ball_paradoxical {K : Set E} (inv : ∀ (g : SO3) x, g • x ∈ K ↔ x ∈ K) {r : ℝ} (hr : 0 < r)
    (hK : ball 0 r ⊆ K) : Paradoxical Motions K := by
  obtain ⟨ne, M, N, hd, hu, hM, hN⟩ := punctured inv hr hK
  exact Paradoxical.transfer (puncture hr hK).symm
    ⟨ne, M, N, hd, hu, rotations_are_motions hM, rotations_are_motions hN⟩

lemma two_copies {K : Set E} (inv : ∀ (g : SO3) x, g • x ∈ K ↔ x ∈ K) {r : ℝ} (hr : 0 < r)
    (hK : ball 0 r ⊆ K) (c c' c'' : E) (disj : Disjoint (shift c' • K) (shift c'' • K)) :
    Equi Motions (shift c • K) (shift c' • K ∪ shift c'' • K) := by
  obtain ⟨-, M, N, hd, hu, hM, hN⟩ := ball_paradoxical inv hr hK
  have := (hM.trans (Equi.smul (shift c') K)).union (hN.trans (Equi.smul (shift c'') K)) hd disj
  rw [hu] at this
  exact (Equi.smul (shift c) K).symm.trans this

lemma shift_ball (c : E) (r : ℝ) : shift c • ball (0 : E) r = ball c r := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem, mem_ball_zero_iff, mem_ball_iff_norm]
  have : (shift c)⁻¹ • x = x - c := by rw [inv_smul_eq_iff, shift_smul, sub_add_cancel]
  rw [this]

lemma shift_closedBall (c : E) (r : ℝ) : shift c • closedBall (0 : E) r = closedBall c r := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem, mem_closedBall_zero_iff, mem_closedBall_iff_norm]
  have : (shift c)⁻¹ • x = x - c := by rw [inv_smul_eq_iff, shift_smul, sub_add_cancel]
  rw [this]

/-- Part (b) for balls without their border. -/
theorem double_ball {r : ℝ} (hr : 0 < r) (c c' c'' : E) (h : Disjoint (ball c' r) (ball c'' r)) :
    Equi Motions (ball c r) (ball c' r ∪ ball c'' r) := by
  have := two_copies (K := ball 0 r) (fun g x => by simp only [mem_ball_zero_iff, norm_smul']) hr
    Subset.rfl c c' c''
  simp only [shift_ball] at this
  exact this h

/-- Part (b) for balls with their border. -/
theorem double_closedBall {r : ℝ} (hr : 0 < r) (c c' c'' : E)
    (h : Disjoint (closedBall c' r) (closedBall c'' r)) :
    Equi Motions (closedBall c r) (closedBall c' r ∪ closedBall c'' r) := by
  have := two_copies (K := closedBall 0 r)
    (fun g x => by simp only [mem_closedBall_zero_iff, norm_smul']) hr ball_subset_closedBall c c' c''
  simp only [shift_closedBall] at this
  exact this h

/-! ### Step 4: arbitrary sets -/

/-- Centres of disjoint balls of the radius `r`. -/
def centre (r : ℝ) (i : ℕ) : E := !₂[3 * r * i, 0, 0]

lemma centre_disjoint {r : ℝ} (hr : 0 < r) {i j : ℕ} (h : i ≠ j) :
    Disjoint (ball (centre r i) r) (ball (centre r j) r) := by
  apply ball_disjoint_ball
  have := PiLp.norm_apply_le (centre r i - centre r j) 0
  rw [dist_eq_norm]
  refine le_trans ?_ this
  have e : (centre r i - centre r j) 0 = 3 * r * ((i - j : ℤ) : ℝ) := by
    simp [centre]
    ring
  have one : (1 : ℝ) ≤ |((i - j : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (show (i - j : ℤ) ≠ 0 by omega)
  rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  nlinarith

/-- By (b), applied `n` times, `n + 1` disjoint balls are equidecomposable with one. -/
lemma many_balls {r : ℝ} (hr : 0 < r) (n : ℕ) : ∀ c : E,
    Equi Motions (⋃ i < n + 1, ball (centre r i) r) (ball c r) := by
  induction n with
  | zero =>
    intro c
    have : ⋃ i < 0 + 1, ball (centre r i) r = ball (centre r 0) r := by simp
    rw [this, ← shift_ball, ← shift_ball c]
    exact (Equi.smul _ _).symm.trans (Equi.smul _ _)
  | succ n ih =>
    intro c
    rw [biUnion_lt_succ]
    have apart : Disjoint (⋃ i < n + 1, ball (centre r i) r) (ball (centre r (n + 1)) r) :=
      disjoint_iUnion₂_left.mpr fun i hi => centre_disjoint hr hi.ne
    have next := (ih (centre r 0)).union (Equi.refl (G := Motions) (ball (centre r (n + 1)) r))
      apart (centre_disjoint hr (by omega))
    exact next.trans (double_ball hr c _ _ (centre_disjoint hr (by omega))).symm

/-- A set equidecomposable with a subset of one set is so with a subset of every set
equidecomposable with that. -/
lemma sub_trans {P P' Q R : Set E} (h : Equi Motions P P') (sub : P' ⊆ Q) (k : Equi Motions Q R) :
    ∃ R' ⊆ R, Equi Motions P R' := by
  obtain ⟨φ, S, hφ⟩ := motion_of_equi k
  exact ⟨φ '' P', (image_mono sub).trans hφ.1.image_eq.subset,
    h.trans (equi_of_motion (hφ.restrict sub))⟩

/-- A nonempty bounded set is equidecomposable with a subset of any ball. -/
lemma into_ball {P : Set E} (hP : Bornology.IsBounded P) (ne : P.Nonempty) {r : ℝ} (hr : 0 < r)
    (c : E) : ∃ P' ⊆ ball c r, Equi Motions P P' := by
  classical
  obtain ⟨t, ht, cover⟩ := Metric.totallyBounded_iff.mp ((isCompact_of_isClosed_isBounded
    isClosed_closure hP.closure).totallyBounded.subset subset_closure) r hr
  obtain ⟨n, f, -, hf⟩ := ht.fin_param
  let e : ℕ → E := fun i => if h : i < n then f ⟨i, h⟩ else 0
  have near (x : E) (hx : x ∈ P) : ∃ i, i < n ∧ x ∈ ball (e i) r := by
    obtain ⟨y, hy, h⟩ := mem_iUnion₂.mp (cover hx)
    obtain ⟨i, rfl⟩ := hf.symm ▸ hy
    exact ⟨i, i.2, by simpa [e] using h⟩
  -- assign each point to one of the balls
  let index : E → ℕ := fun x => if h : ∃ i, i < n ∧ x ∈ ball (e i) r then h.choose else 0
  have hindex {x : E} (hx : x ∈ P) : index x < n ∧ x ∈ ball (e (index x)) r := by
    have h := near x hx
    simp only [index, dite_eq_left h]
    exact h.choose_spec
  let φ : E → E := fun x => x + (centre r (index x) - e (index x))
  have hφ {x : E} (hx : x ∈ P) : φ x ∈ ball (centre r (index x)) r := by
    have := (hindex hx).2
    rw [mem_ball_iff_norm] at this ⊢
    convert this using 2
    simp only [φ]
    abel
  have inj : InjOn φ P := by
    intro x hx y hy h
    have same : index x = index y := by
      by_contra hne
      exact disjoint_left.mp (centre_disjoint hr hne) (hφ hx) (h ▸ hφ hy)
    simp only [φ, same] at h
    exact add_right_cancel h
  have first : Equi Motions P (φ '' P) := by
    refine equi_of_motion (S := (fun i => shift (centre r i - e i)) '' Iio n)
      ⟨inj.bijOn_image, (finite_Iio n).image _, fun x hx => ?_⟩
    exact ⟨_, ⟨index x, (hindex hx).1, rfl⟩, (shift_smul _ _).symm⟩
  have sub : φ '' P ⊆ ⋃ i < n, ball (centre r i) r := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion₂.mpr ⟨index x, (hindex hx).1, hφ hx⟩
  obtain ⟨x, hx⟩ := ne
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := (hindex hx).1; omega⟩
  exact sub_trans first sub (many_balls hr m c)

/-- Part (c). -/
theorem bounded_sets {P Q : Set E} (hP : Bornology.IsBounded P) (hQ : Bornology.IsBounded Q)
    (bP : ∃ c, ∃ r > 0, ball c r ⊆ P) (bQ : ∃ c, ∃ r > 0, ball c r ⊆ Q) : Equi Motions P Q := by
  obtain ⟨c, r, hr, hc⟩ := bP
  obtain ⟨d, s, hs, hd⟩ := bQ
  obtain ⟨Q', hQ', e⟩ := into_ball hP ⟨c, hc (mem_ball_self hr)⟩ hs d
  obtain ⟨P', hP', k⟩ := into_ball hQ ⟨d, hd (mem_ball_self hs)⟩ hr c
  exact banach e (hQ'.trans hd) k (hP'.trans hc)

/-- grp.amenable.banach-tarski.proof: (a) the unit sphere is paradoxical for `SO(3)`, and so for the
motions; (b) a ball, without or with its border, is equidecomposable with the union of any two
disjoint balls of its radius, and there are such balls; (c) two bounded sets that contain balls are
equidecomposable. -/
theorem banachTarski :
    (Paradoxical SO3 (sphere (0 : E) 1) ∧ Paradoxical Motions (sphere (0 : E) 1)) ∧
    (∀ r > 0, (∀ c c' c'' : E, Disjoint (ball c' r) (ball c'' r) →
        Equi Motions (ball c r) (ball c' r ∪ ball c'' r)) ∧
      (∀ c c' c'' : E, Disjoint (closedBall c' r) (closedBall c'' r) →
        Equi Motions (closedBall c r) (closedBall c' r ∪ closedBall c'' r)) ∧
      ∃ c' c'' : E, Disjoint (closedBall c' r) (closedBall c'' r)) ∧
    ∀ P Q : Set E, Bornology.IsBounded P → Bornology.IsBounded Q →
      (∃ c, ∃ r > 0, ball c r ⊆ P) → (∃ c, ∃ r > 0, ball c r ⊆ Q) → Equi Motions P Q := by
  refine ⟨⟨sphere_paradoxical, ?_⟩, fun r hr => ⟨fun c c' c'' => double_ball hr c c' c'',
    fun c c' c'' => double_closedBall hr c c' c'', centre (2 * r) 0, centre (2 * r) 1, ?_⟩,
    fun P Q => bounded_sets⟩
  · obtain ⟨ne, M, N, hd, hu, hM, hN⟩ := sphere_paradoxical
    exact ⟨ne, M, N, hd, hu, rotations_are_motions hM, rotations_are_motions hN⟩
  · exact (centre_disjoint (by positivity) (by omega)).mono (closedBall_subset_ball (by linarith))
      (closedBall_subset_ball (by linarith))

end

end Arche.Lessons.Amenable.BanachTarski
