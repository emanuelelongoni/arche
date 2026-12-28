import Mathlib
import Arche.Lessons.CertFour.LinEuclidean.Decomposition
import Arche.Lessons.CertFour.LinEuclidean.DihedralMap
import Arche.Lessons.CertFour.LinIwasawa.Line

/-! Certificates for worked solutions: isometries of the plane (15, 16) and the projective line (01-06). -/

set_option linter.unusedSectionVars false

namespace Arche.Lessons.Sol.L4.B31

section Plane

open Arche.Lessons.CertFour.LinEuclidean Shared FollowBasis Matrix Real

/-- The rotation about `c` through `θ`. -/
noncomputable def rotAbout (c : Plane) (θ : ℝ) : Plane → Plane := t c ∘ act (Rot θ) ∘ t (-c)

/-- The reflection in the line through `q` at angle `φ`. -/
noncomputable def refl (q : Plane) (φ : ℝ) : Plane → Plane := t q ∘ act (Ref φ) ∘ t (-q)

/-- The unit vector at angle `φ`. -/
noncomputable def uv (φ : ℝ) : Plane := !₂[Real.cos φ, Real.sin φ]

def IsRefl (f : Plane → Plane) : Prop := ∃ q φ, f = refl q φ

/-- A reflection in a line followed by a non-zero translation parallel to the line. -/
def IsGlide (f : Plane → Plane) : Prop := ∃ q φ, ∃ l : ℝ, l ≠ 0 ∧ f = t (l • uv φ) ∘ refl q φ

lemma add_act (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : Plane) : act A (x + y) = act A x + act A y :=
  (act_linear A).map_add x y

lemma sub_act (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : Plane) : act A (x - y) = act A x - act A y :=
  (IsLinearMap.mk' _ (act_linear A)).map_sub x y

lemma smul_act (A : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (x : Plane) : act A (c • x) = c • act A x :=
  (act_linear A).map_smul c x

lemma act_zero (A : Matrix (Fin 2) (Fin 2) ℝ) : act A 0 = 0 := (IsLinearMap.mk' _ (act_linear A)).map_zero

lemma refl_apply (q : Plane) (φ : ℝ) (x : Plane) :
    refl q φ x = act (Ref φ) x + (q - act (Ref φ) q) := by
  simp only [refl, Function.comp, t, ← sub_eq_add_neg, sub_act]; abel

lemma rotAbout_apply (c : Plane) (θ : ℝ) (x : Plane) :
    rotAbout c θ x = act (Rot θ) x + (c - act (Rot θ) c) := by
  simp only [rotAbout, Function.comp, t, ← sub_eq_add_neg, sub_act]; abel

lemma ref_ref (φ : ℝ) (x : Plane) : act (Ref φ) (act (Ref φ) x) = x := by
  have : Ref φ * Ref φ = 1 := by
    rw [RulesMatrices.r2, sub_self, mul_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rot]
  change (act (Ref φ) ∘ act (Ref φ)) x = x
  rw [← act_mul, this, act_one]; rfl

lemma refl_refl (q : Plane) (φ : ℝ) (x : Plane) : refl q φ (refl q φ x) = x := by
  rw [refl_apply, refl_apply, add_act, sub_act, ref_ref, ref_ref]; abel

lemma refl_mem (q : Plane) (φ : ℝ) : refl q φ ∈ E2 :=
  comp_mem_E2 (t_mem_E2 _) (comp_mem_E2 (act_mem (ref_cols φ)).1 (t_mem_E2 _))

lemma refl_fix (q : Plane) (φ : ℝ) : refl q φ q = q := by rw [refl_apply]; abel

lemma refl_zero (φ : ℝ) : refl 0 φ = act (Ref φ) := by
  funext x; rw [refl_apply, act_zero]; simp

lemma ref_u (φ : ℝ) : act (Ref φ) (uv φ) = uv φ := by
  apply plane_ext
  · simp only [act_zero_coord, uv, Ref]
    simp
    have := Real.cos_sub (2 * φ) φ
    rw [show 2 * φ - φ = φ by ring] at this
    linarith
  · simp only [act_one_coord, uv, Ref]
    simp
    have := Real.sin_sub (2 * φ) φ
    rw [show 2 * φ - φ = φ by ring] at this
    linarith

/-- The component along `uv φ` grows by `l` under a glide. -/
lemma glide_along (q : Plane) (φ l : ℝ) (x : Plane) :
    inner ℝ ((t (l • uv φ) ∘ refl q φ) x) (uv φ) = inner ℝ x (uv φ) + l := by
  have key : ∀ y, inner ℝ (act (Ref φ) y) (uv φ) = inner ℝ y (uv φ) := by
    intro y
    have h := (act_mem (ref_cols φ)).1
    have h0 := (act_mem (ref_cols φ)).2
    have iso : Isometry (act (Ref φ)) := Isometry.of_dist_eq h
    have n : ∀ z, ‖act (Ref φ) z‖ = ‖z‖ := fun z => by
      have := h z 0
      rwa [h0, dist_zero_right, dist_zero_right] at this
    have := (LinearIsometry.mk (IsLinearMap.mk' _ (act_linear (Ref φ))) n).inner_map_map y (uv φ)
    change inner ℝ (act (Ref φ) y) (act (Ref φ) (uv φ)) = _ at this
    rwa [ref_u] at this
  have uu : inner ℝ (uv φ) (uv φ) = (1 : ℝ) := by
    rw [inner_coord]; simp [uv, ← sq]
  change inner ℝ (refl q φ x + l • uv φ) (uv φ) = _
  rw [refl_apply, inner_add_left, inner_add_left, inner_sub_left, key, key, inner_smul_left, uu]
  simp

lemma glide_iterate (q : Plane) (φ l : ℝ) (n : ℕ) (x : Plane) :
    inner ℝ ((t (l • uv φ) ∘ refl q φ)^[n] x) (uv φ) = inner ℝ x (uv φ) + n * l := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', glide_along, ih]; push_cast; ring

lemma glide_no_fix {f : Plane → Plane} (h : IsGlide f) (x : Plane) : f x ≠ x := by
  obtain ⟨q, φ, l, hl, rfl⟩ := h
  intro e
  have := glide_along q φ l x
  rw [e] at this
  exact hl (by linarith)

lemma exists_ref_neg (a : Plane) : ∃ φ, act (Ref φ) a = -a := by
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, act_zero, neg_zero]⟩
  have n : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  obtain ⟨α, h0, h1⟩ := unit_param (u := ‖a‖⁻¹ • a) (norm_smul_inv_norm (𝕜 := ℝ) ha)
  refine ⟨α + π / 2, ?_⟩
  have e : a = ‖a‖ • uv α := by
    apply plane_ext
    · simp only [PiLp.smul_apply, smul_eq_mul] at h0 ⊢
      simp [uv, ← h0, mul_inv_cancel_left₀ n]
    · simp only [PiLp.smul_apply, smul_eq_mul] at h1 ⊢
      simp [uv, ← h1, mul_inv_cancel_left₀ n]
  have k : act (Ref (α + π / 2)) (uv α) = -uv α := by
    have h2 : 2 * (α + π / 2) = 2 * α + π := by ring
    apply plane_ext
    · simp only [act_zero_coord, uv, Ref, h2, Real.cos_add_pi, Real.sin_add_pi]
      simp
      have := Real.cos_sub (2 * α) α
      rw [show 2 * α - α = α by ring] at this
      linarith
    · simp only [act_one_coord, uv, Ref, h2, Real.cos_add_pi, Real.sin_add_pi]
      simp
      have := Real.sin_sub (2 * α) α
      rw [show 2 * α - α = α by ring] at this
      linarith
  generalize ‖a‖ = r at e
  rw [e, smul_act, k, smul_neg]

lemma three_refl {f : Plane → Plane} (hf : f ∈ E2) :
    ∃ L : List (Plane → Plane), L.length ≤ 3 ∧ (∀ r ∈ L, IsRefl r) ∧ L.foldr (· ∘ ·) id = f := by
  have low : ∀ s ∈ O2, ∃ L : List (Plane → Plane), L.length ≤ 2 ∧ (∀ r ∈ L, IsRefl r) ∧
      L.foldr (· ∘ ·) id = s := by
    intro s hs
    rcases part1 hs with ⟨θ, rfl⟩ | ⟨φ, rfl⟩
    · refine ⟨[refl 0 (θ / 2), refl 0 0], le_rfl, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl) <;> exact ⟨_, _, rfl⟩
      · simp only [List.foldr, Function.comp_id, refl_zero]
        rw [← act_mul, RulesMatrices.r2, show 2 * (θ / 2 - 0) = θ by ring]
    · refine ⟨[refl 0 φ], by simp, ?_, by simp [refl_zero]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r rfl; exact ⟨_, _, rfl⟩
  obtain ⟨φ, hφ⟩ := exists_ref_neg (f 0)
  set ρ := refl ((2 : ℝ)⁻¹ • f 0) φ with hρ
  have hp : ρ (f 0) = 0 := by
    rw [hρ, refl_apply, smul_act, hφ]; module
  obtain ⟨L, hL, hr, e⟩ := low (ρ ∘ f) ⟨comp_mem_E2 (refl_mem _ _) hf, hp⟩
  refine ⟨ρ :: L, by simp; omega, ?_, ?_⟩
  · rintro r hr'
    rcases List.mem_cons.1 hr' with rfl | h
    · exact ⟨_, _, rfl⟩
    · exact hr r h
  · simp only [List.foldr, e]
    funext x; exact refl_refl _ _ (f x)

lemma glide_needs_three {f : Plane → Plane} (hf : IsGlide f) (L : List (Plane → Plane))
    (hr : ∀ r ∈ L, IsRefl r) (e : L.foldr (· ∘ ·) id = f) : 3 ≤ L.length := by
  by_contra h
  match L, hr, e, h with
  | [], _, e, _ => exact glide_no_fix hf 0 (by rw [← e]; rfl)
  | [r], hr, e, _ =>
    obtain ⟨q, φ, rfl⟩ := hr r (by simp)
    exact glide_no_fix hf q (by rw [← e]; exact refl_fix q φ)
  | [r, s], hr, e, _ =>
    obtain ⟨q, φ, rfl⟩ := hr r (by simp)
    obtain ⟨q', φ', rfl⟩ := hr s (by simp)
    obtain ⟨c, ψ, l, -, rfl⟩ := hf
    have A : refl q φ ∘ refl q' φ' = t (refl q φ (refl q' φ' 0)) ∘ act (Rot (2 * (φ - φ'))) := by
      funext x
      have h2 : act (Ref φ) (act (Ref φ') x) = act (Rot (2 * (φ - φ'))) x := by
        rw [← RulesMatrices.r2, act_mul]; rfl
      simp only [Function.comp, t, refl_apply, add_act, sub_act, act_zero, h2]; abel
    have B : t (l • uv ψ) ∘ refl c ψ = t (l • uv ψ + (c - act (Ref ψ) c)) ∘ act (Ref ψ) := by
      funext x; simp only [Function.comp, t, refl_apply]; abel
    simp only [List.foldr, Function.comp_id] at e
    rw [A, B] at e
    have := (Decomposition.unique (act_zero _) (act_zero _) e).2
    exact rot_ne_ref _ _ (act_injective this)
  | _ :: _ :: _ :: _, _, _, h => exact h (by simp)

/-- x.grp.linear.plane-isometries.15.solution -/
theorem plane15 :
    (∀ f ∈ E2, ∃ L : List (Plane → Plane), L.length ≤ 3 ∧ (∀ r ∈ L, IsRefl r) ∧
      L.foldr (· ∘ ·) id = f) ∧
    (∀ r, IsRefl r → r ∈ E2) ∧
    Subgroup.closure {g : Equiv.Perm Plane | IsRefl g} = euclid ∧
    (∀ f, IsGlide f → ∀ L : List (Plane → Plane), (∀ r ∈ L, IsRefl r) → L.foldr (· ∘ ·) id = f →
      3 ≤ L.length) ∧
    (∃ f ∈ E2, IsGlide f) := by
  refine ⟨fun f hf => three_refl hf, ?_, ?_, fun f hf L hr e => glide_needs_three hf L hr e, ?_⟩
  · rintro r ⟨q, φ, rfl⟩; exact refl_mem q φ
  · apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro g ⟨q, φ, h⟩
      change ⇑g ∈ E2
      rw [h]; exact refl_mem q φ
    · intro g hg
      obtain ⟨L, -, hr, e⟩ := three_refl (f := g) hg
      have : ∀ M : List (Plane → Plane), (∀ r ∈ M, IsRefl r) →
          ∃ h ∈ Subgroup.closure {g : Equiv.Perm Plane | IsRefl g}, ⇑h = M.foldr (· ∘ ·) id := by
        intro M
        induction M with
        | nil => exact fun _ => ⟨1, one_mem _, rfl⟩
        | cons r M ih =>
          intro h
          obtain ⟨k, hk, ek⟩ := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
          obtain ⟨q, φ, rfl⟩ := h r (by simp)
          have inv : Function.Involutive (refl q φ) := refl_refl q φ
          refine ⟨inv.toPerm _ * k, mul_mem (Subgroup.subset_closure ⟨q, φ, rfl⟩) hk, ?_⟩
          rw [Equiv.Perm.coe_mul, ek]; rfl
      obtain ⟨h, hh, eh⟩ := this L hr
      have : h = g := DFunLike.coe_injective (eh.trans e)
      exact this ▸ hh
  · refine ⟨t ((1 : ℝ) • uv 0) ∘ refl 0 0, comp_mem_E2 (t_mem_E2 _) (refl_mem _ _), 0, 0, 1,
      one_ne_zero, rfl⟩

lemma rot_zero_matrix : Rot 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rot]

lemma act_rot_eq_id (θ : ℝ) : act (Rot θ) = id ↔ ∃ k : ℤ, θ = k * (2 * π) := by
  rw [← act_one, ← rot_zero_matrix, act_injective.eq_iff, rot_eq_iff, sub_zero]

lemma rotAbout_eq_id (c : Plane) (θ : ℝ) : rotAbout c θ = id ↔ ∃ k : ℤ, θ = k * (2 * π) := by
  rw [← act_rot_eq_id]
  constructor
  · intro h
    funext x
    have := congrFun h (x + c)
    simp only [rotAbout, Function.comp, t, add_neg_cancel_right, id] at this
    exact add_right_cancel this
  · intro h
    funext x
    simp [rotAbout, h, t]

lemma rotAbout_add (c : Plane) (a b : ℝ) : rotAbout c a ∘ rotAbout c b = rotAbout c (a + b) := by
  funext x
  have h : ∀ y, act (Rot a) (act (Rot b) y) = act (Rot (a + b)) y := fun y => by
    rw [← RulesMatrices.r1, act_mul]; rfl
  simp only [rotAbout, Function.comp, t, add_neg_cancel_right, h]

lemma rotAbout_iterate (c : Plane) (θ : ℝ) (n : ℕ) : (rotAbout c θ)^[n] = rotAbout c (n * θ) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, (rotAbout_eq_id c 0).2 ⟨0, by simp⟩]; rfl
  | succ n ih =>
    rw [Function.iterate_succ', ih, rotAbout_add]
    congr 1; push_cast; ring

/-- Every isometry is the identity, a translation, a rotation, a reflection or a glide reflection. -/
lemma kinds {f : Plane → Plane} (hf : f ∈ E2) :
    f = id ∨ (∃ b ≠ 0, f = t b) ∨ (∃ c θ, act (Rot θ) ≠ id ∧ f = rotAbout c θ) ∨
      IsRefl f ∨ IsGlide f := by
  have split : f = t (f 0) ∘ (t (-f 0) ∘ f) := (Decomposition.forth f).symm
  have hs := Decomposition.back hf
  generalize f 0 = a at split hs
  rcases part1 hs with ⟨θ, h⟩ | ⟨φ, h⟩
  · rw [h] at split
    by_cases hθ : act (Rot θ) = id
    · rw [hθ, Function.comp_id] at split
      by_cases ha : a = 0
      · exact .inl (by rw [split, ha, t_zero])
      · exact .inr (.inl ⟨a, ha, split⟩)
    · have hc : Real.cos θ ≠ 1 := by
        intro hc
        apply hθ
        obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff θ).1 hc
        exact (act_rot_eq_id θ).2 ⟨k, hk.symm⟩
      have det : (1 - Rot θ).det ≠ 0 := by
        have : (1 - Rot θ).det = 2 - 2 * Real.cos θ := by
          rw [det_fin_two]
          simp [Rot]
          linear_combination Real.sin_sq_add_cos_sq θ
        rw [this]
        exact fun e => hc (by linarith)
      obtain ⟨c, hc'⟩ : ∃ c : Plane, c - act (Rot θ) c = a := by
        refine ⟨act (1 - Rot θ)⁻¹ a, ?_⟩
        have e : ∀ y, act (1 - Rot θ) y = y - act (Rot θ) y := by
          intro y
          apply plane_ext <;>
            simp [act_zero_coord, act_one_coord, Matrix.sub_apply, Matrix.one_apply] <;> ring
        rw [← e]
        change (act (1 - Rot θ) ∘ act (1 - Rot θ)⁻¹) a = a
        rw [← act_mul, Matrix.mul_nonsing_inv _ (Ne.isUnit det), act_one]; rfl
      refine .inr (.inr (.inl ⟨c, θ, hθ, ?_⟩))
      rw [split]; funext x
      rw [rotAbout_apply, hc']; rfl
  · rw [h] at split
    set l : ℝ := a 0 * Real.cos φ + a 1 * Real.sin φ with hl
    set m : ℝ := a 1 * Real.cos φ - a 0 * Real.sin φ with hm
    set v : Plane := !₂[-Real.sin φ, Real.cos φ] with hv
    have ea : a = l • uv φ + m • v := by
      apply plane_ext
      · simp [uv, hv, hl, hm]
        linear_combination (-(a 0)) * Real.sin_sq_add_cos_sq φ
      · simp [uv, hv, hl, hm]
        linear_combination (-(a 1)) * Real.sin_sq_add_cos_sq φ
    have rv : act (Ref φ) v = -v := by
      apply plane_ext
      · simp only [act_zero_coord, hv, Ref]
        simp
        have := Real.sin_sub (2 * φ) φ
        rw [show 2 * φ - φ = φ by ring] at this
        linarith
      · simp only [act_one_coord, hv, Ref]
        simp
        have := Real.cos_sub (2 * φ) φ
        rw [show 2 * φ - φ = φ by ring] at this
        linarith
    set q : Plane := (m / 2) • v with hq
    have key : f = t (l • uv φ) ∘ refl q φ := by
      have e : q - act (Ref φ) q = m • v := by rw [hq, smul_act, rv]; module
      rw [split]; funext x
      simp only [Function.comp, t, refl_apply, e]
      conv_lhs => rw [ea]
      abel
    by_cases hl0 : l = 0
    · refine .inr (.inr (.inr (.inl ⟨q, φ, ?_⟩)))
      rw [key, hl0, zero_smul, t_zero, Function.id_comp]
    · exact .inr (.inr (.inr (.inr ⟨q, φ, l, hl0, key⟩)))

lemma t_iterate (b : Plane) (n : ℕ) : (t b)^[n] = t ((n : ℝ) • b) := by
  induction n with
  | zero => simp [t_zero]
  | succ n ih =>
    rw [Function.iterate_succ', ih, t_comp]
    congr 1; push_cast; module

lemma trans_no_fix {b : Plane} (hb : b ≠ 0) (x : Plane) : t b x ≠ x := by
  intro e
  exact hb (add_left_cancel (a := x) (by rw [add_zero]; exact e))

lemma trans_infinite {b : Plane} (hb : b ≠ 0) (n : ℕ) (hn : 0 < n) : (t b)^[n] ≠ id := by
  intro e
  rw [t_iterate] at e
  exact trans_no_fix (smul_ne_zero (Nat.cast_ne_zero.2 hn.ne') hb) 0 (congrFun e 0)

lemma glide_infinite {f : Plane → Plane} (h : IsGlide f) (n : ℕ) (hn : 0 < n) : f^[n] ≠ id := by
  obtain ⟨q, φ, l, hl, rfl⟩ := h
  intro e
  have := glide_iterate q φ l n 0
  rw [e] at this
  have : (n : ℝ) * l = 0 := by
    change inner ℝ (0 : Plane) (uv φ) = inner ℝ (0 : Plane) (uv φ) + (n : ℝ) * l at this
    linarith
  exact mul_ne_zero (Nat.cast_ne_zero.2 hn.ne') hl this

lemma average {f : Plane → Plane} (hf : f ∈ E2) {ι : Type*} [Fintype ι] [Nonempty ι]
    (y : ι → Plane) :
    f ((Fintype.card ι : ℝ)⁻¹ • ∑ k, y k) = (Fintype.card ι : ℝ)⁻¹ • ∑ k, f (y k) := by
  obtain ⟨a, A, e⟩ : ∃ a : Plane, ∃ A, ∀ x, f x = act A x + a := by
    have hs := Decomposition.back hf
    have split := Decomposition.forth f
    obtain ⟨A, h, -, -⟩ := matrix_of hs
    refine ⟨f 0, A, fun x => ?_⟩
    conv_lhs => rw [← split]
    rw [h]; rfl
  have c : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have s : act A (∑ k, y k) = ∑ k, act A (y k) :=
    map_sum (IsLinearMap.mk' _ (act_linear A)) y Finset.univ
  simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_act, s, smul_add,
    ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card ι) a, inv_smul_smul₀ c]

/-- x.grp.linear.plane-isometries.16.solution -/
theorem plane16 :
    -- an affine map respects averages
    (∀ f ∈ E2, ∀ m : ℕ, 0 < m → ∀ y : Fin m → Plane,
      f ((m : ℝ)⁻¹ • ∑ k, y k) = (m : ℝ)⁻¹ • ∑ k, f (y k)) ∧
    -- (b)
    (∀ G : Subgroup (Equiv.Perm Plane), G ≤ euclid → Finite G →
      ∃ c : Plane, (∀ g ∈ G, g c = c) ∧ (∀ g ∈ G, t (-c) ∘ ⇑g ∘ t c ∈ O2) ∧
        ∃ K : Subgroup (Equiv.Perm Plane), K ≤ orth ∧ ∃ e : G ≃* K,
          ∀ g : G, ⇑(e g).1 = t (-c) ∘ ⇑g.1 ∘ t c) ∧
    -- (a)
    (∀ f ∈ E2, ∀ n, 0 < n → f^[n] = id → ∃ c, f c = c) ∧
    (∀ f ∈ E2, (∃ n, 0 < n ∧ f^[n] = id) ↔
      f = id ∨ (∃ c, ∃ r : ℚ, f = rotAbout c (r * (2 * π))) ∨ IsRefl f) ∧
    (∀ q φ, refl q φ ∘ refl q φ = id ∧ refl q φ ≠ id) ∧
    (∀ f ∈ E2, (∀ x, f x ≠ x) ↔ (∃ b ≠ 0, f = t b) ∨ IsGlide f) ∧
    (∀ b : Plane, b ≠ 0 → ∀ n, 0 < n → (t b)^[n] ≠ id) ∧
    (∀ f, IsGlide f → (∀ n, 0 < n → f^[n] ≠ id) ∧
      (∃ w : Plane, w ≠ 0 ∧ f ∘ f = t ((2 : ℝ) • w) ∧
        ∀ k : ℕ, f^[2 * k] = t ((k : ℝ) • (2 : ℝ) • w) ∧
          ∃ b φ, f^[2 * k + 1] = t b ∘ act (Ref φ))) ∧
    -- (c)
    (∃ h₀ h₁ : Equiv.Perm Plane, h₀ ∈ euclid ∧ h₁ ∈ euclid ∧ ⇑h₀ = rotAbout 0 π ∧
      ⇑h₁ = rotAbout e₁ π ∧ h₀ * h₀ = 1 ∧ h₀ ≠ 1 ∧ h₁ * h₁ = 1 ∧ h₁ ≠ 1 ∧
      ⇑(h₁ * h₀) = t ((2 : ℝ) • e₁) ∧
      (Subgroup.closure {h₀, h₁} : Set (Equiv.Perm Plane)).Infinite ∧
      ¬ ∃ x, ∀ g ∈ Subgroup.closure {h₀, h₁}, g x = x) ∧
    (SO2.Infinite ∧ ∀ s ∈ SO2, s 0 = 0) := by
  have av : ∀ f ∈ E2, ∀ m : ℕ, 0 < m → ∀ y : Fin m → Plane,
      f ((m : ℝ)⁻¹ • ∑ k, y k) = (m : ℝ)⁻¹ • ∑ k, f (y k) := by
    intro f hf m hm y
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    simpa using average hf y
  have rfix : ∀ c θ, rotAbout c θ c = c := fun c θ => by rw [rotAbout_apply]; abel
  have rne : ∀ q φ, refl q φ ≠ id := by
    intro q φ h
    have : refl q φ = t (q - act (Ref φ) q) ∘ act (Ref φ) := by
      funext x; rw [refl_apply]; rfl
    rw [this] at h
    have h' : t (q - act (Ref φ) q) ∘ act (Ref φ) = t 0 ∘ act (Rot 0) := by
      rw [h, t_zero, rot_zero_matrix, act_one]; rfl
    exact rot_ne_ref 0 φ (act_injective (Decomposition.unique (act_zero _) (act_zero _) h').2).symm
  have rr : ∀ q φ, refl q φ ∘ refl q φ = id := fun q φ => funext fun x => refl_refl q φ x
  have fo : ∀ f ∈ E2, (∃ n, 0 < n ∧ f^[n] = id) ↔
      f = id ∨ (∃ c, ∃ r : ℚ, f = rotAbout c (r * (2 * π))) ∨ IsRefl f := by
    intro f hf
    constructor
    · rintro ⟨n, hn, e⟩
      rcases kinds hf with h | ⟨b, hb, rfl⟩ | ⟨c, θ, -, rfl⟩ | h | h
      · exact .inl h
      · exact absurd e (trans_infinite hb n hn)
      · rw [rotAbout_iterate, rotAbout_eq_id] at e
        obtain ⟨k, hk⟩ := e
        refine .inr (.inl ⟨c, k / n, ?_⟩)
        have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
        congr 1
        push_cast
        field_simp
        linear_combination hk
      · exact .inr (.inr h)
      · exact absurd e (glide_infinite h n hn)
    · rintro (rfl | ⟨c, r, rfl⟩ | ⟨q, φ, rfl⟩)
      · exact ⟨1, one_pos, rfl⟩
      · refine ⟨r.den, r.den_pos, ?_⟩
        rw [rotAbout_iterate, rotAbout_eq_id]
        refine ⟨r.num, ?_⟩
        have : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
          exact_mod_cast (mul_comm _ _).trans (Rat.mul_den_eq_num r)
        rw [← mul_assoc, this]
      · exact ⟨2, two_pos, rr q φ⟩
  refine ⟨av, ?_, ?_, fo, fun q φ => ⟨rr q φ, rne q φ⟩, ?_, fun b hb n hn => trans_infinite hb n hn,
    ?_, ?_, ?_⟩
  · intro G hG _
    have := Fintype.ofFinite G
    set c : Plane := (Fintype.card G : ℝ)⁻¹ • ∑ g : G, g.1 0 with hc
    have fix : ∀ h ∈ G, h c = c := by
      intro h hh
      rw [hc, average (hG hh)]
      congr 1
      exact Equiv.sum_comp (Equiv.mulLeft (⟨h, hh⟩ : G)) (fun g : G => g.1 0)
    have conj : ∀ g ∈ G, t (-c) ∘ ⇑g ∘ t c ∈ O2 := by
      intro g hg
      refine ⟨comp_mem_E2 (t_mem_E2 _) (comp_mem_E2 (f := g) (hG hg) (t_mem_E2 _)), ?_⟩
      simp [t, fix g hg]
    have ce : ∀ g : Equiv.Perm Plane, ⇑(MulAut.conj (tp (-c)) g) = t (-c) ∘ ⇑g ∘ t c := by
      intro g
      funext x
      rw [MulAut.conj_apply, tp_inv, neg_neg]
      rfl
    refine ⟨c, fix, conj, G.map (MulAut.conj (tp (-c))).toMonoidHom, ?_,
      (MulAut.conj (tp (-c))).subgroupMap G, fun g => ce g.1⟩
    rintro _ ⟨g, hg, rfl⟩
    change ⇑(MulAut.conj (tp (-c)) g) ∈ O2
    rw [ce]; exact conj g hg
  · intro f hf n hn e
    rcases (fo f hf).1 ⟨n, hn, e⟩ with rfl | ⟨c, r, rfl⟩ | ⟨q, φ, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨c, rfix _ _⟩
    · exact ⟨q, refl_fix _ _⟩
  · intro f hf
    constructor
    · intro nf
      rcases kinds hf with h | h | ⟨c, θ, -, rfl⟩ | ⟨q, φ, rfl⟩ | h
      · exact absurd (congrFun h 0) (nf 0)
      · exact .inl h
      · exact absurd (rfix c θ) (nf c)
      · exact absurd (refl_fix q φ) (nf q)
      · exact .inr h
    · rintro (⟨b, hb, rfl⟩ | h)
      · exact trans_no_fix hb
      · exact glide_no_fix h
  · intro f hf
    refine ⟨glide_infinite hf, ?_⟩
    obtain ⟨q, φ, l, hl, rfl⟩ := hf
    have u0 : uv φ ≠ 0 := by
      intro h
      have h0 := congrArg (fun v : Plane => v 0) h
      have h1 := congrArg (fun v : Plane => v 1) h
      simp [uv] at h0 h1
      have := Real.sin_sq_add_cos_sq φ
      rw [h0, h1] at this
      norm_num at this
    have sq : (t (l • uv φ) ∘ refl q φ) ∘ (t (l • uv φ) ∘ refl q φ) = t ((2 : ℝ) • l • uv φ) := by
      funext x
      simp only [Function.comp, t, refl_apply, add_act, sub_act, smul_act, ref_u, ref_ref]
      module
    refine ⟨l • uv φ, smul_ne_zero hl u0, sq, fun k => ?_⟩
    have ev : (t (l • uv φ) ∘ refl q φ)^[2 * k] = t ((k : ℝ) • (2 : ℝ) • l • uv φ) := by
      rw [Function.iterate_mul]
      change ((t (l • uv φ) ∘ refl q φ) ∘ (t (l • uv φ) ∘ refl q φ))^[k] = _
      rw [sq, t_iterate]
    refine ⟨ev, (k : ℝ) • (2 : ℝ) • l • uv φ + (l • uv φ + (q - act (Ref φ) q)), φ, ?_⟩
    rw [Function.iterate_succ', (Function.Commute.self_iterate _ _).comp_eq, ev]
    funext x
    simp only [Function.comp, t, refl_apply]
    abel
  · have half : ∀ c : Plane, Function.Involutive (rotAbout c π) := by
      intro c x
      change (rotAbout c π ∘ rotAbout c π) x = x
      rw [rotAbout_add, (rotAbout_eq_id c (π + π)).2 ⟨1, by push_cast; ring⟩]; rfl
    have nid : ∀ c : Plane, rotAbout c π ≠ id := by
      intro c h
      obtain ⟨k, hk⟩ := (rotAbout_eq_id c π).1 h
      have : (1 : ℝ) = ((2 * k : ℤ) : ℝ) := by
        push_cast
        exact mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hk)
      have : (1 : ℤ) = 2 * k := by exact_mod_cast this
      omega
    have mem : ∀ c : Plane, rotAbout c π ∈ E2 := fun c =>
      comp_mem_E2 (t_mem_E2 _) (comp_mem_E2 (act_mem (rot_cols π)).1 (t_mem_E2 _))
    have neg : ∀ y, act (Rot π) y = -y := by
      intro y
      apply plane_ext <;> simp [act_zero_coord, act_one_coord, Rot]
    set h₀ := (half 0).toPerm _ with e0
    set h₁ := (half e₁).toPerm _ with e1
    have prod : ⇑(h₁ * h₀) = t ((2 : ℝ) • e₁) := by
      funext x
      change rotAbout e₁ π (rotAbout 0 π x) = _
      simp only [rotAbout_apply, neg, t]
      module
    have n0 : h₀ ≠ 1 := fun h => nid 0 (congrArg DFunLike.coe h)
    have n1 : h₁ ≠ 1 := fun h => nid e₁ (congrArg DFunLike.coe h)
    have b0 : (2 : ℝ) • e₁ ≠ 0 := by
      refine smul_ne_zero two_ne_zero fun h => ?_
      have := congrArg (fun v : Plane => v 0) h
      simp [e₁] at this
    have m10 : h₁ * h₀ ∈ Subgroup.closure {h₀, h₁} :=
      mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
    refine ⟨h₀, h₁, mem 0, mem e₁, rfl, rfl, Equiv.ext (half 0), n0, Equiv.ext (half e₁), n1, prod,
      ?_, ?_⟩
    · intro fin
      have : Finite (Subgroup.closure {h₀, h₁}) := fin.to_subtype
      have o : IsOfFinOrder (⟨_, m10⟩ : Subgroup.closure {h₀, h₁}) := isOfFinOrder_of_finite _
      obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 o
      have := congrArg (fun g : Subgroup.closure {h₀, h₁} => ⇑g.1) e
      change ⇑((h₁ * h₀) ^ n) = id at this
      rw [Equiv.Perm.coe_pow, prod] at this
      exact trans_infinite b0 n hn this
    · rintro ⟨x, hx⟩
      have := hx _ m10
      rw [prod] at this
      exact trans_no_fix b0 x this
  · refine ⟨?_, ?_⟩
    · have inj : Set.InjOn (fun θ => act (Rot θ)) (Set.Icc 0 π) := by
        intro a ha b hb h
        have h' := act_injective h
        have : Real.cos a = Real.cos b := by simpa [Rot] using congrFun (congrFun h' 0) 0
        exact Real.injOn_cos ha hb this
      exact ((Set.Icc_infinite Real.pi_pos).image inj).mono (Set.image_subset_range _ _)
    · rintro s ⟨θ, rfl⟩; exact act_zero _

end Plane

section Line

open Arche.Lessons.CertFour.LinIwasawa.Line Matrix OnePoint MulAction
open Matrix.ProjGenLinGroup (mk)
open scoped MatrixGroups Pointwise

variable {F : Type*} [Field F] [DecidableEq F]

lemma val {a b c d : F} {h} (z w : F) (hz : c * z + d ≠ 0) (e : a * z + b = w * (c * z + d)) :
    mk (mat a b c d h) • (z : OnePoint F) = w := by
  rw [mk_smul, smul_some_eq_ite]
  change (if c * z + d = 0 then ∞ else (((a * z + b) / (c * z + d) : F) : OnePoint F)) = _
  rw [if_neg hz, e, mul_div_cancel_right₀ _ hz]

lemma pole {a b c d : F} {h} (z : F) (hz : c * z + d = 0) :
    mk (mat a b c d h) • (z : OnePoint F) = ∞ := by
  rw [mk_smul, smul_some_eq_ite]
  change (if c * z + d = 0 then ∞ else (((a * z + b) / (c * z + d) : F) : OnePoint F)) = _
  rw [if_pos hz]

lemma atinf {a b c d : F} {h} (w : F) (hc : c ≠ 0) (e : a = w * c) :
    mk (mat a b c d h) • (∞ : OnePoint F) = w := by
  rw [mk_smul, smul_infty_eq_ite]
  change (if c = 0 then ∞ else ((a / c : F) : OnePoint F)) = _
  rw [if_neg hc, e, mul_div_cancel_right₀ _ hc]

lemma unique3 (x : Fin 3 → OnePoint F) (hx : Function.Injective x) {g h : PGL(2, F)}
    (e : ∀ i, g • x i = h • x i) : g = h :=
  smul_left_cancel (T := ⟨x, hx⟩) (DFunLike.ext _ _ e)

lemma one_of3 {g : PGL(2, F)} (h1 : g • (∞ : OnePoint F) = ∞)
    (h2 : g • ((0 : F) : OnePoint F) = (0 : F)) (h3 : g • ((1 : F) : OnePoint F) = (1 : F)) :
    g = 1 := eq_one_of_fix h1 h2 h3

local instance fin1 {X : Type*} [Fintype X] : Fintype (OnePoint X) :=
  inferInstanceAs (Fintype (Option X))
local instance dec1 {X : Type*} [DecidableEq X] : DecidableEq (OnePoint X) :=
  inferInstanceAs (DecidableEq (Option X))

local instance p5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance p7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- `z ↦ (z + 2)/z` over `F₅`. -/
def g5 : PGL(2, ZMod 5) := mk (mat 1 2 1 0 (by decide))
/-- `z ↦ 1/(1 - z)` over `F₇`. -/
def g7 : PGL(2, ZMod 7) := mk (mat 0 1 6 1 (by decide))

/-- x.grp.linear.projective-line.01.solution -/
theorem line01 :
    -- (a)
    (g5 • ((0 : ZMod 5) : OnePoint (ZMod 5)) = ∞ ∧ g5 • ((1 : ZMod 5) : OnePoint (ZMod 5)) = (3 : ZMod 5) ∧
      g5 • ((2 : ZMod 5) : OnePoint (ZMod 5)) = (2 : ZMod 5) ∧
      g5 • ((3 : ZMod 5) : OnePoint (ZMod 5)) = (0 : ZMod 5) ∧
      g5 • ((4 : ZMod 5) : OnePoint (ZMod 5)) = (4 : ZMod 5) ∧
      g5 • (∞ : OnePoint (ZMod 5)) = (1 : ZMod 5) ∧
      (∀ x : OnePoint (ZMod 5), g5 • x = x ↔ x = (2 : ZMod 5) ∨ x = (4 : ZMod 5)) ∧
      (∀ [DecidableEq (OnePoint (ZMod 5))] [Fintype (OnePoint (ZMod 5))],
        (MulAction.toPerm g5 : Equiv.Perm (OnePoint (ZMod 5))).cycleType = {4}) ∧
      orderOf g5 = 4) ∧
    -- (b)
    (g7 • ((0 : ZMod 7) : OnePoint (ZMod 7)) = (1 : ZMod 7) ∧ g7 • ((1 : ZMod 7) : OnePoint (ZMod 7)) = ∞ ∧
      g7 • ((2 : ZMod 7) : OnePoint (ZMod 7)) = (6 : ZMod 7) ∧
      g7 • ((3 : ZMod 7) : OnePoint (ZMod 7)) = (3 : ZMod 7) ∧
      g7 • ((4 : ZMod 7) : OnePoint (ZMod 7)) = (2 : ZMod 7) ∧
      g7 • ((5 : ZMod 7) : OnePoint (ZMod 7)) = (5 : ZMod 7) ∧
      g7 • ((6 : ZMod 7) : OnePoint (ZMod 7)) = (4 : ZMod 7) ∧
      g7 • (∞ : OnePoint (ZMod 7)) = (0 : ZMod 7) ∧
      (∀ x : OnePoint (ZMod 7), g7 • x = x ↔ x = (3 : ZMod 7) ∨ x = (5 : ZMod 7)) ∧
      (∀ [DecidableEq (OnePoint (ZMod 7))] [Fintype (OnePoint (ZMod 7))],
        (MulAction.toPerm g7 : Equiv.Perm (OnePoint (ZMod 7))).cycleType = {3, 3}) ∧
      orderOf g7 = 3) := by
  have a0 : g5 • ((0 : ZMod 5) : OnePoint (ZMod 5)) = ∞ := pole _ (by decide)
  have a1 : g5 • ((1 : ZMod 5) : OnePoint (ZMod 5)) = (3 : ZMod 5) := val _ _ (by decide) (by decide)
  have a2 : g5 • ((2 : ZMod 5) : OnePoint (ZMod 5)) = (2 : ZMod 5) := val _ _ (by decide) (by decide)
  have a3 : g5 • ((3 : ZMod 5) : OnePoint (ZMod 5)) = (0 : ZMod 5) := val _ _ (by decide) (by decide)
  have a4 : g5 • ((4 : ZMod 5) : OnePoint (ZMod 5)) = (4 : ZMod 5) := val _ _ (by decide) (by decide)
  have ai : g5 • (∞ : OnePoint (ZMod 5)) = (1 : ZMod 5) := atinf _ (by decide) (by decide)
  have b0 : g7 • ((0 : ZMod 7) : OnePoint (ZMod 7)) = (1 : ZMod 7) := val _ _ (by decide) (by decide)
  have b1 : g7 • ((1 : ZMod 7) : OnePoint (ZMod 7)) = ∞ := pole _ (by decide)
  have b2 : g7 • ((2 : ZMod 7) : OnePoint (ZMod 7)) = (6 : ZMod 7) := val _ _ (by decide) (by decide)
  have b3 : g7 • ((3 : ZMod 7) : OnePoint (ZMod 7)) = (3 : ZMod 7) := val _ _ (by decide) (by decide)
  have b4 : g7 • ((4 : ZMod 7) : OnePoint (ZMod 7)) = (2 : ZMod 7) := val _ _ (by decide) (by decide)
  have b5 : g7 • ((5 : ZMod 7) : OnePoint (ZMod 7)) = (5 : ZMod 7) := val _ _ (by decide) (by decide)
  have b6 : g7 • ((6 : ZMod 7) : OnePoint (ZMod 7)) = (4 : ZMod 7) := val _ _ (by decide) (by decide)
  have bi : g7 • (∞ : OnePoint (ZMod 7)) = (0 : ZMod 7) := atinf _ (by decide) (by decide)
  have o5 : orderOf g5 = 4 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨one_of3 ?_ ?_ ?_, fun m hm hm0 e => ?_⟩
    · simp only [pow_succ, pow_zero, one_mul, mul_smul, ai, a1, a3, a0]
    · simp only [pow_succ, pow_zero, one_mul, mul_smul, a0, ai, a1, a3]
    · simp only [pow_succ, pow_zero, one_mul, mul_smul, a1, a3, a0, ai]
    · have h := congrArg (fun g : PGL(2, ZMod 5) => g • (∞ : OnePoint (ZMod 5))) e
      interval_cases m <;>
        simp only [pow_succ, pow_zero, one_mul, mul_smul, ai, a1, a3, one_smul] at h <;>
        first
          | exact coe_ne_infty _ h
          | exact absurd (coe_eq_coe.1 h) (by decide)
  have o7 : orderOf g7 = 3 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨one_of3 ?_ ?_ ?_, fun m hm hm0 e => ?_⟩
    · simp only [pow_succ, pow_zero, one_mul, mul_smul, bi, b0, b1]
    · simp only [pow_succ, pow_zero, one_mul, mul_smul, b0, b1, bi]
    · simp only [pow_succ, pow_zero, one_mul, mul_smul, b1, bi, b0]
    · have h := congrArg (fun g : PGL(2, ZMod 7) => g • (∞ : OnePoint (ZMod 7))) e
      interval_cases m <;>
        simp only [pow_succ, pow_zero, one_mul, mul_smul, bi, b0, one_smul] at h <;>
        exact coe_ne_infty _ h
  refine ⟨⟨a0, a1, a2, a3, a4, ai, ?_, ?_, o5⟩, ⟨b0, b1, b2, b3, b4, b5, b6, bi, ?_, ?_, o7⟩⟩
  · intro x
    induction x using OnePoint.rec with
    | infty =>
      rw [ai]
      exact ⟨fun h => absurd h (coe_ne_infty _), fun h => h.elim (fun h => absurd h.symm (coe_ne_infty _))
        (fun h => absurd h.symm (coe_ne_infty _))⟩
    | coe z =>
      rw [coe_eq_coe, coe_eq_coe]
      have w : ∀ y w : ZMod 5, g5 • (y : OnePoint (ZMod 5)) = (w : OnePoint (ZMod 5)) →
          (w = y ↔ y = 2 ∨ y = 4) → (g5 • (y : OnePoint (ZMod 5)) = y ↔ y = 2 ∨ y = 4) :=
        fun y w h k => by rw [h, coe_eq_coe]; exact k
      fin_cases z
      · change g5 • ((0 : ZMod 5) : OnePoint (ZMod 5)) = (0 : ZMod 5) ↔ (0 : ZMod 5) = 2 ∨ (0 : ZMod 5) = 4
        rw [a0]; exact iff_of_false (infty_ne_coe _) (by decide)
      · exact w 1 3 a1 (by decide)
      · exact w 2 2 a2 (by decide)
      · exact w 3 0 a3 (by decide)
      · exact w 4 4 a4 (by decide)
  · intro i1 i2
    obtain rfl : i1 = dec1 := Subsingleton.elim _ _
    obtain rfl : i2 = fin1 := Subsingleton.elim _ _
    have e : (MulAction.toPerm g5 : Equiv.Perm (OnePoint (ZMod 5))) =
        List.formPerm [∞, ((1 : ZMod 5) : OnePoint (ZMod 5)), ((3 : ZMod 5) : OnePoint (ZMod 5)),
          ((0 : ZMod 5) : OnePoint (ZMod 5))] := by
      refine Equiv.ext fun x => ?_
      change g5 • x = _
      induction x using OnePoint.rec with
      | infty => rw [ai]; simp [List.formPerm_cons_cons, Equiv.swap_apply_def, coe_eq_coe] <;> decide
      | coe z =>
        fin_cases z
        · exact a0.trans (by simp [List.formPerm_cons_cons, Equiv.swap_apply_def, coe_eq_coe] <;> decide)
        · exact a1.trans (by simp [List.formPerm_cons_cons, Equiv.swap_apply_def, coe_eq_coe] <;> decide)
        · exact a2.trans (by
            rw [List.formPerm_apply_of_notMem (by simp [coe_eq_coe] <;> decide)]; rfl)
        · exact a3.trans (by simp [List.formPerm_cons_cons, Equiv.swap_apply_def, coe_eq_coe] <;> decide)
        · exact a4.trans (by
            rw [List.formPerm_apply_of_notMem (by simp [coe_eq_coe] <;> decide)]; rfl)
    have nd : [∞, ((1 : ZMod 5) : OnePoint (ZMod 5)), ((3 : ZMod 5) : OnePoint (ZMod 5)),
        ((0 : ZMod 5) : OnePoint (ZMod 5))].Nodup := by
      simp [coe_eq_coe, infty_ne_coe] <;> decide
    rw [e, (List.isCycle_formPerm nd (by simp)).cycleType,
      List.support_formPerm_of_nodup _ nd (by simp), List.toFinset_card_of_nodup nd]
    rfl
  · intro x
    induction x using OnePoint.rec with
    | infty =>
      rw [bi]
      exact ⟨fun h => absurd h (coe_ne_infty _), fun h => h.elim (fun h => absurd h.symm (coe_ne_infty _))
        (fun h => absurd h.symm (coe_ne_infty _))⟩
    | coe z =>
      rw [coe_eq_coe, coe_eq_coe]
      have w : ∀ y w : ZMod 7, g7 • (y : OnePoint (ZMod 7)) = (w : OnePoint (ZMod 7)) →
          (w = y ↔ y = 3 ∨ y = 5) → (g7 • (y : OnePoint (ZMod 7)) = y ↔ y = 3 ∨ y = 5) :=
        fun y w h k => by rw [h, coe_eq_coe]; exact k
      fin_cases z
      · exact w 0 1 b0 (by decide)
      · change g7 • ((1 : ZMod 7) : OnePoint (ZMod 7)) = (1 : ZMod 7) ↔ (1 : ZMod 7) = 3 ∨ (1 : ZMod 7) = 5
        rw [b1]; exact iff_of_false (infty_ne_coe _) (by decide)
      · exact w 2 6 b2 (by decide)
      · exact w 3 3 b3 (by decide)
      · exact w 4 2 b4 (by decide)
      · exact w 5 5 b5 (by decide)
      · exact w 6 4 b6 (by decide)
  · intro i1 i2
    obtain rfl : i1 = dec1 := Subsingleton.elim _ _
    obtain rfl : i2 = fin1 := Subsingleton.elim _ _
    set l1 := [((0 : ZMod 7) : OnePoint (ZMod 7)), ((1 : ZMod 7) : OnePoint (ZMod 7)), ∞] with h1
    set l2 := [((2 : ZMod 7) : OnePoint (ZMod 7)), ((6 : ZMod 7) : OnePoint (ZMod 7)),
      ((4 : ZMod 7) : OnePoint (ZMod 7))] with h2
    have n1 : l1.Nodup := by rw [h1]; simp [coe_eq_coe] <;> decide
    have n2 : l2.Nodup := by rw [h2]; simp [coe_eq_coe] <;> decide
    have dj : (List.formPerm l1).Disjoint (List.formPerm l2) := by
      rw [List.formPerm_disjoint_iff n1 n2 (by simp [h1]) (by simp [h2]), h1, h2]
      simp [List.disjoint_cons_left, coe_eq_coe] <;> decide
    have e : (MulAction.toPerm g7 : Equiv.Perm (OnePoint (ZMod 7))) =
        List.formPerm l1 * List.formPerm l2 := by
      refine Equiv.ext fun x => ?_
      change g7 • x = _
      rw [h1, h2]
      induction x using OnePoint.rec with
      | infty => rw [bi]; simp [List.formPerm_cons_cons, Equiv.swap_apply_def, coe_eq_coe] <;> decide
      | coe z =>
        fin_cases z
        · exact b0.trans (by simp [List.formPerm_cons_cons, Equiv.swap_apply_def, coe_eq_coe] <;> decide)
        · exact b1.trans (by simp [List.formPerm_cons_cons, Equiv.swap_apply_def, coe_eq_coe] <;> decide)
        · exact b2.trans (by simp [List.formPerm_cons_cons, Equiv.swap_apply_def, coe_eq_coe] <;> decide)
        · exact b3.trans (by simp [List.formPerm_cons_cons, Equiv.swap_apply_def, coe_eq_coe] <;> decide)
        · exact b4.trans (by simp [List.formPerm_cons_cons, Equiv.swap_apply_def, coe_eq_coe] <;> decide)
        · exact b5.trans (by simp [List.formPerm_cons_cons, Equiv.swap_apply_def, coe_eq_coe] <;> decide)
        · exact b6.trans (by simp [List.formPerm_cons_cons, Equiv.swap_apply_def, coe_eq_coe] <;> decide)
    have c : ∀ l : List (OnePoint (ZMod 7)), l.Nodup → l.length = 3 →
        (List.formPerm l).cycleType = {3} := by
      intro l nd hl
      rw [(List.isCycle_formPerm nd (by omega)).cycleType,
        List.support_formPerm_of_nodup _ nd (fun x h => by rw [h] at hl; simp at hl),
        List.toFinset_card_of_nodup nd, hl]
    rw [e, dj.cycleType_mul, c l1 n1 rfl, c l2 n2 rfl]
    rfl

/-- The class of the matrix with rows `(0, 5)`, `(1, 5)` over `F₇`. -/
def m02 : PGL(2, ZMod 7) := mk (mat 0 5 1 5 (by decide))

/-- x.grp.linear.projective-line.02.solution -/
theorem line02 :
    -- (a)
    (∀ g : PGL(2, ZMod 7),
      (g • ((0 : ZMod 7) : OnePoint (ZMod 7)) = (1 : ZMod 7) ∧
        g • ((1 : ZMod 7) : OnePoint (ZMod 7)) = (2 : ZMod 7) ∧
        g • ((2 : ZMod 7) : OnePoint (ZMod 7)) = ∞) ↔ g = m02) ∧
    (∀ z : ZMod 7, z ≠ 2 → m02 • (z : OnePoint (ZMod 7)) = ((5 / (z - 2) : ZMod 7) : OnePoint (ZMod 7))) ∧
    (∀ (a b c d : ZMod 7) (h : a * d - b * c ≠ 0), mk (mat a b c d h) = m02 ↔
      ∃ u : (ZMod 7)ˣ, a = 0 * u ∧ b = 5 * u ∧ c = 1 * u ∧ d = 5 * u) ∧
    (∃ h : (0 : ZMod 7) * 1 - 1 * 3 ≠ 0, mk (mat 0 1 3 1 h) = m02) ∧
    -- (b)
    (∃ h : (1 : ℝ) * 1 - 1 * (-1) ≠ 0, (∀ g : PGL(2, ℝ),
      (g • ((-1 : ℝ) : OnePoint ℝ) = (0 : ℝ) ∧ g • ((0 : ℝ) : OnePoint ℝ) = (1 : ℝ) ∧
        g • ((1 : ℝ) : OnePoint ℝ) = ∞) ↔ g = mk (mat 1 1 (-1) 1 h)) ∧
      mk (mat 1 1 (-1) 1 h) • ((3 : ℝ) : OnePoint ℝ) = ((-2 : ℝ) : OnePoint ℝ)) := by
  have a0 : m02 • ((0 : ZMod 7) : OnePoint (ZMod 7)) = (1 : ZMod 7) := val _ _ (by decide) (by decide)
  have a1 : m02 • ((1 : ZMod 7) : OnePoint (ZMod 7)) = (2 : ZMod 7) := val _ _ (by decide) (by decide)
  have a2 : m02 • ((2 : ZMod 7) : OnePoint (ZMod 7)) = ∞ := pole _ (by decide)
  have sc : ∀ (a b c d : ZMod 7) (h : a * d - b * c ≠ 0), mk (mat a b c d h) = m02 ↔
      ∃ u : (ZMod 7)ˣ, a = 0 * u ∧ b = 5 * u ∧ c = 1 * u ∧ d = 5 * u := by
    intro a b c d h
    rw [eq_comm, m02, mk_eq]
    refine exists_congr fun u => ⟨fun e => ?_, fun e i j => ?_⟩
    · exact ⟨(e 0 0).symm, (e 0 1).symm, (e 1 0).symm, (e 1 1).symm⟩
    · fin_cases i <;> fin_cases j
      exacts [e.1.symm, e.2.1.symm, e.2.2.1.symm, e.2.2.2.symm]
  refine ⟨fun g => ⟨fun ⟨e0, e1, e2⟩ => ?_, fun e => e ▸ ⟨a0, a1, a2⟩⟩, fun z hz => ?_, sc,
    ⟨by decide, (sc _ _ _ _ _).2 ⟨Units.mkOfMulEqOne (3 : ZMod 7) 5 (by decide), by
      change (0 : ZMod 7) = 0 * 3 ∧ (1 : ZMod 7) = 5 * 3 ∧ (3 : ZMod 7) = 1 * 3 ∧ (1 : ZMod 7) = 5 * 3
      decide⟩⟩, ?_⟩
  · refine unique3 ![((0 : ZMod 7) : OnePoint (ZMod 7)), ((1 : ZMod 7) : OnePoint (ZMod 7)),
      ((2 : ZMod 7) : OnePoint (ZMod 7))] ?_ ?_
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (coe_eq_coe.1 h) (by decide)
    · intro i
      fin_cases i
      exacts [e0.trans a0.symm, e1.trans a1.symm, e2.trans a2.symm]
  · have h0 : (1 : ZMod 7) * z + 5 ≠ 0 := by
      intro h
      apply hz
      have h7 : (7 : ZMod 7) = 0 := by decide
      linear_combination h - h7
    have h2 : z - 2 ≠ 0 := sub_ne_zero.2 hz
    refine val _ _ h0 ?_
    have : (1 : ZMod 7) * z + 5 = z - 2 := by
      have h7 : (7 : ZMod 7) = 0 := by decide
      linear_combination h7
    rw [this, div_mul_cancel₀ _ h2, zero_mul, zero_add]
  · have hd : (1 : ℝ) * 1 - 1 * (-1) ≠ 0 := by norm_num
    have b0 : mk (mat 1 1 (-1) 1 hd) • ((-1 : ℝ) : OnePoint ℝ) = (0 : ℝ) :=
      val _ _ (by norm_num) (by norm_num)
    have b1 : mk (mat 1 1 (-1) 1 hd) • ((0 : ℝ) : OnePoint ℝ) = (1 : ℝ) :=
      val _ _ (by norm_num) (by norm_num)
    have b2 : mk (mat 1 1 (-1) 1 hd) • ((1 : ℝ) : OnePoint ℝ) = ∞ := pole _ (by norm_num)
    refine ⟨hd, fun g => ⟨fun ⟨e0, e1, e2⟩ => ?_, fun e => e ▸ ⟨b0, b1, b2⟩⟩,
      val _ _ (by norm_num) (by norm_num)⟩
    refine unique3 ![((-1 : ℝ) : OnePoint ℝ), ((0 : ℝ) : OnePoint ℝ), ((1 : ℝ) : OnePoint ℝ)] ?_ ?_
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (coe_eq_coe.1 h) (by norm_num)
    · intro i
      fin_cases i
      exacts [e0.trans b0.symm, e1.trans b1.symm, e2.trans b2.symm]

/-- x.grp.linear.projective-line.03.solution -/
theorem line03 (A : GL (Fin 2) F) (hc : A 1 0 = 0) :
    A.val.det = A 0 0 * A 1 1 ∧ A 0 0 * A 1 1 ≠ 0 ∧ A 1 1 ≠ 0 ∧
    mk A • ((0 : F) : OnePoint F) = ((A 0 1 / A 1 1 : F) : OnePoint F) ∧
    (mk A • ((0 : F) : OnePoint F) = (0 : F) → A 0 1 = 0 ∧
      mk A • ((1 : F) : OnePoint F) = ((A 0 0 / A 1 1 : F) : OnePoint F) ∧
      (mk A • ((1 : F) : OnePoint F) = (1 : F) → A 0 0 = A 1 1 ∧ mk A = 1)) := by
  have hd := det_ne A
  rw [hc, mul_zero, sub_zero] at hd
  have h1 : A 1 1 ≠ 0 := right_ne_zero_of_mul hd
  have v : ∀ z : F, mk A • (z : OnePoint F) = (((A 0 0 * z + A 0 1) / A 1 1 : F) : OnePoint F) := by
    intro z
    rw [mk_smul, smul_some_eq_ite]
    change (if A 1 0 * z + A 1 1 = 0 then ∞ else
      (((A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1) : F) : OnePoint F)) = _
    rw [hc, zero_mul, zero_add, if_neg h1]
  have v0 : mk A • ((0 : F) : OnePoint F) = ((A 0 1 / A 1 1 : F) : OnePoint F) := by
    rw [v, mul_zero, zero_add]
  refine ⟨by rw [det_fin_two, hc, mul_zero, sub_zero], hd, h1, v0, fun h0 => ?_⟩
  have hb : A 0 1 = 0 := by
    rw [v0, coe_eq_coe, div_eq_zero_iff] at h0
    exact h0.resolve_right h1
  have v1 : mk A • ((1 : F) : OnePoint F) = ((A 0 0 / A 1 1 : F) : OnePoint F) := by
    rw [v, hb, add_zero, mul_one]
  refine ⟨hb, v1, fun e => ?_⟩
  have had : A 0 0 = A 1 1 := by
    rw [v1, coe_eq_coe, div_eq_one_iff_eq h1] at e
    exact e
  refine ⟨had, one_of3 ?_ ?_ ?_⟩
  · exact (fix_infty A).2 hc
  · rw [v0, hb, zero_div]
  · exact e

theorem sharp_card {G X : Type*} [Group G] [MulAction G X] [Finite X] (k : ℕ)
    (hk : k ≤ Nat.card X) (h : ∀ T T' : Fin k ↪ X, ∃! g : G, g • T = T') :
    Nat.card G = (Nat.card X).descFactorial k := by
  have := Fintype.ofFinite X
  obtain ⟨T⟩ : Nonempty (Fin k ↪ X) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using hk)
  have e : G ≃ (Fin k ↪ X) := Equiv.ofBijective (fun g => g • T)
    ⟨fun a b hab => (h T (b • T)).unique hab rfl, fun T' => (h T T').exists⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
    ← Nat.card_eq_fintype_card, Fintype.card_fin]

/-- x.grp.linear.projective-line.04.solution -/
theorem line04 :
    -- (a)
    (∀ (G X : Type*) [Group G] [MulAction G X] [Finite X], 3 ≤ Nat.card X →
      (∀ T T' : Fin 3 ↪ X, ∃! g : G, g • T = T') →
      Nat.card G = Nat.card X * (Nat.card X - 1) * (Nat.card X - 2)) ∧
    (∀ (G X : Type*) [Group G] [MulAction G X] [Finite X], 2 ≤ Nat.card X →
      (∀ T T' : Fin 2 ↪ X, ∃! g : G, g • T = T') →
      Nat.card G = Nat.card X * (Nat.card X - 1)) ∧
    (∀ (F : Type*) [Field F] [DecidableEq F],
      -- (b)
      (∀ g ∈ stabilizer PGL(2, F) (∞ : OnePoint F), ∀ z : F, ∃ w : F, g • (z : OnePoint F) = w) ∧
      (∀ x₁ x₂ y₁ y₂ : F, x₁ ≠ x₂ → y₁ ≠ y₂ →
        ∃! g : stabilizer PGL(2, F) (∞ : OnePoint F),
          g.1 • (x₁ : OnePoint F) = y₁ ∧ g.1 • (x₂ : OnePoint F) = y₂) ∧
      -- (c)
      (∀ g : PGL(2, F), g ∈ stabilizer PGL(2, F) (∞ : OnePoint F) ↔
        ∃ (a : Fˣ) (b : F), g = aff a b) ∧
      (∀ (a : Fˣ) (b z : F), aff a b • (z : OnePoint F) = ((a * z + b : F) : OnePoint F)) ∧
      (Finite F →
        Nat.card (stabilizer PGL(2, F) (∞ : OnePoint F)) = Nat.card F * (Nat.card F - 1) ∧
        Nat.card PGL(2, F) = (Nat.card F + 1) * Nat.card F * (Nat.card F - 1) ∧
        Nat.card (GL (Fin 2) F) = (Nat.card F ^ 2 - 1) * (Nat.card F ^ 2 - Nat.card F) ∧
        Nat.card (GL (Fin 2) F) = (Nat.card F - 1) * ((Nat.card F + 1) * Nat.card F * (Nat.card F - 1)) ∧
        Nat.card (GL (Fin 2) F) / (Nat.card F - 1) = Nat.card PGL(2, F))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G X _ _ _ hn h
    rw [sharp_card 3 hn h]
    simp [Nat.descFactorial]; ring
  · intro G X _ _ _ hn h
    rw [sharp_card 2 hn h]
    simp [Nat.descFactorial]; ring
  intro F _ _
  have mem : ∀ g : PGL(2, F), g ∈ stabilizer PGL(2, F) (∞ : OnePoint F) ↔
      ∃ (a : Fˣ) (b : F), g = aff a b := by
    intro g
    constructor
    · intro hg
      obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective g
      obtain ⟨a, b, -, -, e⟩ := eq_aff ((fix_infty A).1 hg)
      exact ⟨a, b, e⟩
    · rintro ⟨a, b, rfl⟩
      exact aff_infty a b
  refine ⟨?_, ?_, mem, aff_coe, ?_⟩
  · intro g hg z
    obtain ⟨a, b, rfl⟩ := (mem g).1 hg
    exact ⟨_, aff_coe a b z⟩
  · intro x1 x2 y1 y2 hx hy
    have inj : ∀ a b : F, a ≠ b → Function.Injective ![(a : OnePoint F), (b : OnePoint F), ∞] := by
      intro a b hab i j h
      fin_cases i <;> fin_cases j <;>
        first
          | rfl
          | exact absurd h (coe_ne_infty _)
          | exact absurd h.symm (coe_ne_infty _)
          | exact absurd (coe_eq_coe.1 h) hab
          | exact absurd (coe_eq_coe.1 h).symm hab
    obtain ⟨g, hg, huniq⟩ := sharp (F := F) ⟨_, inj x1 x2 hx⟩ ⟨_, inj y1 y2 hy⟩
    have h0 : g • (x1 : OnePoint F) = y1 := DFunLike.congr_fun hg 0
    have h1 : g • (x2 : OnePoint F) = y2 := DFunLike.congr_fun hg 1
    have h2 : g • (∞ : OnePoint F) = ∞ := DFunLike.congr_fun hg 2
    refine ⟨⟨g, h2⟩, ⟨h0, h1⟩, fun k hk => Subtype.ext (huniq _ (DFunLike.ext _ _ fun i => ?_))⟩
    fin_cases i
    exacts [hk.1, hk.2, k.2]
  · intro _
    have := Fintype.ofFinite F
    have q1 : 1 < Nat.card F := Finite.one_lt_card
    have gl : Nat.card (GL (Fin 2) F) = (Nat.card F ^ 2 - 1) * (Nat.card F ^ 2 - Nat.card F) := by
      rw [Matrix.card_GL_field, Fin.prod_univ_two]
      simp [Nat.card_eq_fintype_card]
    have gl2 : Nat.card (GL (Fin 2) F) =
        (Nat.card F - 1) * ((Nat.card F + 1) * Nat.card F * (Nat.card F - 1)) := by
      rw [gl]
      obtain ⟨m, hm⟩ : ∃ m, Nat.card F = m + 1 := ⟨Nat.card F - 1, by omega⟩
      rw [hm]
      have e1 : (m + 1) ^ 2 - 1 = m * (m + 2) := by
        rw [show (m + 1) ^ 2 = m * (m + 2) + 1 by ring, Nat.add_sub_cancel]
      have e2 : (m + 1) ^ 2 - (m + 1) = (m + 1) * m := by
        rw [show (m + 1) ^ 2 = (m + 1) * m + (m + 1) by ring, Nat.add_sub_cancel]
      rw [e1, e2, Nat.add_sub_cancel]; ring
    refine ⟨?_, card_pgl, gl, gl2, ?_⟩
    · have e : (Fˣ × F) ≃ stabilizer PGL(2, F) (∞ : OnePoint F) :=
        Equiv.ofBijective (fun p => ⟨aff p.1 p.2, aff_infty _ _⟩)
          ⟨fun p r h => by
            obtain ⟨h1, h2⟩ := aff_injective (congrArg Subtype.val h)
            exact Prod.ext h1 h2,
          fun g => by
            obtain ⟨a, b, e⟩ := (mem g.1).1 g.2
            exact ⟨(a, b), Subtype.ext e.symm⟩⟩
      rw [← Nat.card_congr e, Nat.card_prod, Nat.card_units, mul_comm]
    · rw [gl2, card_pgl, Nat.mul_div_cancel_left _ (by omega)]

lemma orbits [Finite F] (n : ℕ)
    (h : Nat.card (Triple F) = n * Nat.card (H F)) :
    Nat.card (orbitRel.Quotient (H F) (Triple F)) = n ∧
      ∀ T : Triple F, Nat.card (orbit (H F) T) = Nat.card (H F) := by
  refine ⟨?_, card_orbit (H F)⟩
  have e : Triple F ≃ orbitRel.Quotient (H F) (Triple F) × H F :=
    (selfEquivSigmaOrbits (H F) (Triple F)).trans
      ((Equiv.sigmaCongrRight fun ω : orbitRel.Quotient (H F) (Triple F) =>
        (Equiv.ofBijective (fun s : H F => (⟨s • ω.out, mem_orbit _ _⟩ : orbit (H F) ω.out))
          ⟨fun a b hab => Subtype.ext (smul_left_cancel (congrArg Subtype.val hab)),
            fun ⟨_, s, hs⟩ => ⟨s, Subtype.ext hs⟩⟩).symm).trans (Equiv.sigmaEquivProd _ _))
  rw [Nat.card_congr e, Nat.card_prod] at h
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h

lemma orbit_data [Finite F] (q i n m : ℕ) (hq : Nat.card F = q) (hi : (squares F).index = i)
    (hm : m * i = (q + 1) * q * (q - 1)) (ht : (q + 1) * q * (q - 1) = n) (i0 : 0 < i) :
    Nat.card (Triple F) = n ∧ Nat.card (orbitRel.Quotient (H F) (Triple F)) = i ∧
      ∀ T : Triple F, Nat.card (orbit (H F) T) = m := by
  have t : Nat.card (Triple F) = n := by rw [card_triple, hq, ht]
  have hH : Nat.card (H F) = m := by
    have := (H F).card_mul_index
    rw [index_H, hi, card_pgl, hq, ← hm] at this
    exact Nat.eq_of_mul_eq_mul_right i0 this
  obtain ⟨a, b⟩ := orbits (F := F) i (by rw [t, hH, ← ht, ← hm, mul_comm])
  exact ⟨t, a, fun T => (b T).trans hH⟩

/-- `z ↦ 2z` as determinant-one matrices over `F₇`. -/
def M7 : SpecialLinearGroup (Fin 2) (ZMod 7) := ⟨!![3, 0; 0, 5], by rw [det_fin_two_of]; decide⟩
def N7 : SpecialLinearGroup (Fin 2) (ZMod 7) := ⟨!![4, 0; 0, 2], by rw [det_fin_two_of]; decide⟩

/-- x.grp.linear.projective-line.05.solution -/
theorem line05 :
    -- (a) over `F₅`
    (¬ ∃ h ∈ H (ZMod 5), h • ((0 : ZMod 5) : OnePoint (ZMod 5)) = (0 : ZMod 5) ∧
      h • ((1 : ZMod 5) : OnePoint (ZMod 5)) = (2 : ZMod 5) ∧ h • (∞ : OnePoint (ZMod 5)) = ∞) ∧
    -- over `F₇`
    (∀ S : SpecialLinearGroup (Fin 2) (ZMod 7),
      (mk (SpecialLinearGroup.toGL S) • ((0 : ZMod 7) : OnePoint (ZMod 7)) = (0 : ZMod 7) ∧
        mk (SpecialLinearGroup.toGL S) • ((1 : ZMod 7) : OnePoint (ZMod 7)) = (2 : ZMod 7) ∧
        mk (SpecialLinearGroup.toGL S) • (∞ : OnePoint (ZMod 7)) = ∞) ↔ S = M7 ∨ S = N7) ∧
    (∀ S : SpecialLinearGroup (Fin 2) (ZMod 7),
      (∀ x : OnePoint (ZMod 7), mk (SpecialLinearGroup.toGL S) • x = aff (Units.mkOfMulEqOne (2 : ZMod 7) 4 (by decide)) 0 • x) ↔
        S = M7 ∨ S = N7) ∧
    (∀ z : ZMod 7, aff (Units.mkOfMulEqOne (2 : ZMod 7) 4 (by decide)) 0 • (z : OnePoint (ZMod 7)) =
      ((2 * z : ZMod 7) : OnePoint (ZMod 7))) ∧
    M7 ≠ N7 ∧ N7.val = -M7.val ∧
    -- (b)
    (∀ (F : Type*) [Field F] [DecidableEq F] [Finite F],
      (Nat.card F = 4 → Nat.card (Triple F) = 60 ∧
        Nat.card (orbitRel.Quotient (H F) (Triple F)) = 1 ∧
        ∀ T : Triple F, Nat.card (orbit (H F) T) = 60) ∧
      (Nat.card F = 5 → Nat.card (Triple F) = 120 ∧
        Nat.card (orbitRel.Quotient (H F) (Triple F)) = 2 ∧
        ∀ T : Triple F, Nat.card (orbit (H F) T) = 60) ∧
      (Nat.card F = 7 → Nat.card (Triple F) = 336 ∧
        Nat.card (orbitRel.Quotient (H F) (Triple F)) = 2 ∧
        ∀ T : Triple F, Nat.card (orbit (H F) T) = 168)) ∧
    Nat.card (GaloisField 2 2) = 4 := by
  set two5 : (ZMod 5)ˣ := Units.mkOfMulEqOne (2 : ZMod 5) 3 (by decide) with h5
  set two7 : (ZMod 7)ˣ := Units.mkOfMulEqOne (2 : ZMod 7) 4 (by decide) with h7
  have z7 : ∀ z : ZMod 7, aff two7 0 • (z : OnePoint (ZMod 7)) = ((2 * z : ZMod 7) : OnePoint (ZMod 7)) := by
    intro z; rw [aff_coe, add_zero]; rfl
  have std3 : ∀ (p : ℕ) [Fact p.Prime], (1 : ZMod p) ≠ 0 →
      Function.Injective ![((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), ∞] := by
    intro p _ h10 i j h
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact absurd h (coe_ne_infty _)
        | exact absurd h.symm (coe_ne_infty _)
        | exact absurd (coe_eq_coe.1 h) h10
        | exact absurd (coe_eq_coe.1 h).symm h10
  have iff7 : ∀ S : SpecialLinearGroup (Fin 2) (ZMod 7),
      mk (SpecialLinearGroup.toGL S) = aff two7 0 ↔ S = M7 ∨ S = N7 := by
    intro S
    rw [eq_comm, aff, mk_eq]
    constructor
    · rintro ⟨u, hu⟩
      have e00 : (2 : ZMod 7) * u = S.val 0 0 := hu 0 0
      have e01 : (0 : ZMod 7) * u = S.val 0 1 := hu 0 1
      have e10 : (0 : ZMod 7) * u = S.val 1 0 := hu 1 0
      have e11 : (1 : ZMod 7) * u = S.val 1 1 := hu 1 1
      rw [zero_mul] at e01 e10
      rw [one_mul] at e11
      have det := S.2
      rw [det_fin_two, ← e00, ← e01, ← e10, ← e11] at det
      have : ∀ v : ZMod 7, 2 * v * v - 0 * 0 = 1 → v = 5 ∨ v = 2 := by decide
      have m : ∀ v : ZMod 7, (u : ZMod 7) = v → S.val = !![2 * v, 0; 0, v] := by
        intro v hv
        ext i j
        fin_cases i <;> fin_cases j
        · exact e00.symm.trans (by rw [hv]; rfl)
        · exact e01.symm
        · exact e10.symm
        · exact e11.symm.trans hv
      rcases this _ det with h | h
      · left
        apply Subtype.ext
        rw [m _ h]
        change _ = !![3, 0; 0, 5]
        decide
      · right
        apply Subtype.ext
        rw [m _ h]
        change _ = !![4, 0; 0, 2]
        decide
    · rintro (rfl | rfl)
      · refine ⟨Units.mkOfMulEqOne (5 : ZMod 7) 3 (by decide), fun i j => ?_⟩
        fin_cases i <;> fin_cases j
        · change (2 : ZMod 7) * 5 = 3; decide
        · change (0 : ZMod 7) * 5 = 0; decide
        · change (0 : ZMod 7) * 5 = 0; decide
        · change (1 : ZMod 7) * 5 = 5; decide
      · refine ⟨two7, fun i j => ?_⟩
        fin_cases i <;> fin_cases j
        · change (2 : ZMod 7) * 2 = 4; decide
        · change (0 : ZMod 7) * 2 = 0; decide
        · change (0 : ZMod 7) * 2 = 0; decide
        · change (1 : ZMod 7) * 2 = 2; decide
  refine ⟨?_, ?_, ?_, z7, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h, hh, e0, e1, ei⟩
    have : h = aff two5 0 := by
      refine unique3 _ (std3 5 (by decide)) fun i => ?_
      fin_cases i
      · refine e0.trans ?_
        change _ = aff two5 0 • ((0 : ZMod 5) : OnePoint (ZMod 5))
        rw [aff_coe, mul_zero, zero_add]
      · refine e1.trans ?_
        change _ = aff two5 0 • ((1 : ZMod 5) : OnePoint (ZMod 5))
        rw [aff_coe, mul_one, add_zero]; rfl
      · exact ei.trans (aff_infty _ _).symm
    rw [← δ_ker, MonoidHom.mem_ker, this, δ_aff] at hh
    obtain ⟨x, hx⟩ := (QuotientGroup.eq_one_iff _).1 hh
    have hx' : (x : ZMod 5) ^ 2 = 2 := congrArg Units.val hx
    exact (by decide : ∀ y : ZMod 5, y ^ 2 ≠ 2) _ hx'
  · intro S
    rw [← iff7]
    constructor
    · rintro ⟨e0, e1, ei⟩
      refine unique3 _ (std3 7 (by decide)) fun i => ?_
      fin_cases i
      · refine e0.trans ?_
        change _ = aff two7 0 • ((0 : ZMod 7) : OnePoint (ZMod 7))
        rw [z7, mul_zero]
      · refine e1.trans ?_
        change _ = aff two7 0 • ((1 : ZMod 7) : OnePoint (ZMod 7))
        rw [z7, mul_one]
      · exact ei.trans (aff_infty _ _).symm
    · intro e
      rw [e, z7, z7, mul_zero, mul_one]
      exact ⟨rfl, rfl, aff_infty _ _⟩
  · intro S
    rw [← iff7]
    refine ⟨fun h => unique3 _ (std3 7 (by decide)) fun i => h _, fun e x => by rw [e]⟩
  · intro h
    have := congrArg (fun S : SpecialLinearGroup (Fin 2) (ZMod 7) => S.val 0 0) h
    exact absurd (show (3 : ZMod 7) = 4 from this) (by decide)
  · change !![(4 : ZMod 7), 0; 0, 2] = -!![3, 0; 0, 5]
    decide
  · intro F _ _ _
    refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
    · have hi : (squares F).index = 1 := by
        rw [squares_even (by rw [hq]; decide), Subgroup.index_top]
      exact orbit_data 4 1 60 60 hq hi rfl rfl one_pos
    · exact orbit_data 5 2 120 60 hq (squares_odd (by rw [hq]; decide)) rfl rfl two_pos
    · exact orbit_data 7 2 336 168 hq (squares_odd (by rw [hq]; decide)) rfl rfl two_pos
  · rw [GaloisField.card 2 2 two_ne_zero]; norm_num

/-- `a ↦ (z ↦ az)`. -/
def scal : (ZMod 7)ˣ →* PGL(2, ZMod 7) where
  toFun a := aff a 0
  map_one' := by
    have h := aff_mul (1 : (ZMod 7)ˣ) 1 0 0
    rw [one_mul, mul_zero, add_zero] at h
    exact mul_eq_left.1 h
  map_mul' a b := by rw [aff_mul, mul_zero, add_zero]

lemma scal_inj : Function.Injective scal := fun _ _ h => (aff_injective h).1

/-- `z ↦ 1/z`. -/
def inv7 : PGL(2, ZMod 7) := mk (mat 0 1 1 0 (by decide))

def three : (ZMod 7)ˣ := Units.mkOfMulEqOne 3 5 (by decide)
def five : (ZMod 7)ˣ := Units.mkOfMulEqOne 5 3 (by decide)

/-- x.grp.linear.projective-line.06.solution -/
theorem line06 :
    Nat.card PGL(2, ZMod 7) = 336 ∧
    -- (a)
    (Nat.card (stabilizer PGL(2, ZMod 7) (∞ : OnePoint (ZMod 7))) = 42 ∧
      ∀ g : PGL(2, ZMod 7), g ∈ stabilizer PGL(2, ZMod 7) (∞ : OnePoint (ZMod 7)) ↔
        ∃ (a : (ZMod 7)ˣ) (b : ZMod 7), g = aff a b) ∧
    -- (b)
    (let K := stabilizer PGL(2, ZMod 7) ((0 : ZMod 7) : OnePoint (ZMod 7)) ⊓
        stabilizer PGL(2, ZMod 7) (∞ : OnePoint (ZMod 7));
      (∀ g, g ∈ K ↔ ∃ a : (ZMod 7)ˣ, g = aff a 0) ∧ Nat.card K = 6 ∧ IsCyclic K ∧
        Nonempty ((ZMod 7)ˣ ≃* K) ∧ K = Subgroup.zpowers (aff three 0) ∧
        (∀ a : (ZMod 7)ˣ, Subgroup.zpowers (aff a 0) = K ↔ a = three ∨ a = five)) ∧
    -- (c)
    (let S := stabilizer PGL(2, ZMod 7)
        ({((0 : ZMod 7) : OnePoint (ZMod 7)), ∞} : Set (OnePoint (ZMod 7)));
      (∀ g : PGL(2, ZMod 7), g ∈ S ↔
        (g • ((0 : ZMod 7) : OnePoint (ZMod 7)) = (0 : ZMod 7) ∧ g • (∞ : OnePoint (ZMod 7)) = ∞) ∨
        (g • ((0 : ZMod 7) : OnePoint (ZMod 7)) = ∞ ∧
          g • (∞ : OnePoint (ZMod 7)) = (0 : ZMod 7))) ∧
      Nat.card S = 12 ∧ Nonempty (DihedralGroup 6 ≃* S) ∧
      (∀ g, g ∈ S ↔ ∃ a : (ZMod 7)ˣ, g = aff a 0 ∨ g = inv7 * aff a 0) ∧
      S = Subgroup.closure {aff three 0, inv7} ∧
      orderOf (aff three (0 : ZMod 7)) = 6 ∧ orderOf inv7 = 2 ∧
      inv7 * aff three 0 * inv7⁻¹ = (aff three 0)⁻¹) := by
  have cardG : Nat.card PGL(2, ZMod 7) = 336 := by
    rw [card_pgl, Nat.card_zmod]
  have mem : ∀ g : PGL(2, ZMod 7), g ∈ stabilizer PGL(2, ZMod 7) (∞ : OnePoint (ZMod 7)) ↔
      ∃ (a : (ZMod 7)ˣ) (b : ZMod 7), g = aff a b := by
    intro g
    constructor
    · intro hg
      obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective g
      obtain ⟨a, b, -, -, e⟩ := eq_aff ((fix_infty A).1 hg)
      exact ⟨a, b, e⟩
    · rintro ⟨a, b, rfl⟩
      exact aff_infty a b
  have ab0 : ∀ (a : (ZMod 7)ˣ) (b : ZMod 7),
      aff a b • ((0 : ZMod 7) : OnePoint (ZMod 7)) = (b : OnePoint (ZMod 7)) := by
    intro a b; rw [aff_coe, mul_zero, zero_add]
  have card42 : Nat.card (stabilizer PGL(2, ZMod 7) (∞ : OnePoint (ZMod 7))) = 42 := by
    have := ((line04.{0,0,0,0,0}.2.2 (ZMod 7)).2.2.2.2 inferInstance).1
    rw [this, Nat.card_zmod]
  set K := stabilizer PGL(2, ZMod 7) ((0 : ZMod 7) : OnePoint (ZMod 7)) ⊓
      stabilizer PGL(2, ZMod 7) (∞ : OnePoint (ZMod 7)) with hK
  have memK : ∀ g, g ∈ K ↔ ∃ a : (ZMod 7)ˣ, g = aff a 0 := by
    intro g
    constructor
    · rintro ⟨h0, hi⟩
      obtain ⟨a, b, rfl⟩ := (mem g).1 hi
      have : aff a b • ((0 : ZMod 7) : OnePoint (ZMod 7)) = (0 : ZMod 7) := h0
      rw [ab0, coe_eq_coe] at this
      exact ⟨a, by rw [this]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨ab0 a 0, aff_infty a 0⟩
  have Kr : K = scal.range := by
    ext g
    rw [memK]
    exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
  have e6 : (ZMod 7)ˣ ≃* K := (MonoidHom.ofInjective scal_inj).trans (MulEquiv.subgroupCongr Kr.symm)
  have cu : Nat.card (ZMod 7)ˣ = 6 := by rw [Nat.card_units, Nat.card_zmod]
  have gen : ∀ a : (ZMod 7)ˣ, Subgroup.zpowers (aff a 0) = K ↔ a = three ∨ a = five := by
    intro a
    have h1 : Subgroup.zpowers (aff a 0) = (Subgroup.zpowers a).map scal := by
      rw [MonoidHom.map_zpowers]; rfl
    rw [h1, Kr, MonoidHom.range_eq_map, (Subgroup.map_injective scal_inj).eq_iff]
    have dec : ∀ a : (ZMod 7)ˣ, (∀ b : (ZMod 7)ˣ, ∃ k : Fin 6, a ^ (k : ℕ) = b) ↔
        a = three ∨ a = five := by decide
    have ord : ∀ a : (ZMod 7)ˣ, a ^ 6 = 1 := by decide
    rw [← dec]
    constructor
    · intro h b
      have hb : b ∈ Subgroup.zpowers a := h ▸ Subgroup.mem_top b
      obtain ⟨n, hn⟩ := (isOfFinOrder_of_finite a).mem_powers_iff_mem_zpowers.2 hb
      refine ⟨⟨n % 6, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
      exact (pow_eq_pow_mod n (ord a)).symm.trans hn
    · intro h
      rw [eq_top_iff]
      intro b _
      obtain ⟨k, hk⟩ := h b
      exact hk ▸ Subgroup.npow_mem_zpowers a k
  have part_b : (∀ g, g ∈ K ↔ ∃ a : (ZMod 7)ˣ, g = aff a 0) ∧ Nat.card K = 6 ∧ IsCyclic K ∧
      Nonempty ((ZMod 7)ˣ ≃* K) ∧ K = Subgroup.zpowers (aff three 0) ∧
      (∀ a : (ZMod 7)ˣ, Subgroup.zpowers (aff a 0) = K ↔ a = three ∨ a = five) := by
    have k3 := (gen three).2 (.inl rfl)
    refine ⟨memK, by rw [← Nat.card_congr e6.toEquiv, cu], ?_, ⟨e6⟩, k3.symm, gen⟩
    rw [← k3]; infer_instance
  refine ⟨cardG, ⟨card42, mem⟩, part_b, ?_⟩
  intro S
  have i0 : inv7 • ((0 : ZMod 7) : OnePoint (ZMod 7)) = ∞ := pole _ (by decide)
  have ii : inv7 • (∞ : OnePoint (ZMod 7)) = (0 : ZMod 7) := atinf _ (by decide) (by decide)
  have i1 : inv7 • ((1 : ZMod 7) : OnePoint (ZMod 7)) = (1 : ZMod 7) := val _ _ (by decide) (by decide)
  have ss : inv7 * inv7 = 1 := by
    apply one_of3
    · rw [mul_smul, ii, i0]
    · rw [mul_smul, i0, ii]
    · rw [mul_smul, i1, i1]
  have sinv : inv7⁻¹ = inv7 := inv_eq_of_mul_eq_one_left ss
  have memS : ∀ g : PGL(2, ZMod 7), g ∈ S ↔
      (g • ((0 : ZMod 7) : OnePoint (ZMod 7)) = (0 : ZMod 7) ∧ g • (∞ : OnePoint (ZMod 7)) = ∞) ∨
      (g • ((0 : ZMod 7) : OnePoint (ZMod 7)) = ∞ ∧ g • (∞ : OnePoint (ZMod 7)) = (0 : ZMod 7)) := by
    intro g
    change g ∈ stabilizer _ _ ↔ _
    rw [mem_stabilizer_iff, Set.smul_set_insert, Set.smul_set_singleton, Set.pair_eq_pair_iff]
  have forms : ∀ g, g ∈ S ↔ ∃ a : (ZMod 7)ˣ, g = aff a 0 ∨ g = inv7 * aff a 0 := by
    intro g
    constructor
    · intro hg
      rcases (memS g).1 hg with h | ⟨h0, hi⟩
      · obtain ⟨a, ha⟩ := (memK g).1 h
        exact ⟨a, .inl ha⟩
      · have : inv7 * g ∈ K := by
          refine ⟨?_, ?_⟩
          · change (inv7 * g) • _ = _
            rw [mul_smul, h0, ii]
          · change (inv7 * g) • _ = _
            rw [mul_smul, hi, i0]
        obtain ⟨a, ha⟩ := (memK _).1 this
        exact ⟨a, .inr (by rw [← ha, ← mul_assoc, ss, one_mul])⟩
    · rintro ⟨a, rfl | rfl⟩
      · exact (memS _).2 (.inl ⟨ab0 a 0, aff_infty a 0⟩)
      · refine (memS _).2 (.inr ⟨?_, ?_⟩)
        · rw [mul_smul, ab0, i0]
        · rw [mul_smul, aff_infty, ii]
  have r6 : orderOf (aff three (0 : ZMod 7)) = 6 := by
    rw [← Nat.card_zpowers, ← part_b.2.2.2.2.1, part_b.2.1]
  have rp : (aff three (0 : ZMod 7)) ^ 6 = 1 := r6 ▸ pow_orderOf_eq_one _
  have rel : inv7 * aff three 0 * inv7 = (aff three (0 : ZMod 7))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have c0 : aff three (0 : ZMod 7) • ((0 : ZMod 7) : OnePoint (ZMod 7)) = (0 : ZMod 7) := ab0 _ _
    have c1 : aff three (0 : ZMod 7) • ((1 : ZMod 7) : OnePoint (ZMod 7)) = (3 : ZMod 7) := by
      rw [aff_coe, mul_one, add_zero]; rfl
    have c5 : aff three (0 : ZMod 7) • ((5 : ZMod 7) : OnePoint (ZMod 7)) = (1 : ZMod 7) := by
      rw [aff_coe, add_zero]; change (((3 : ZMod 7) * 5 : ZMod 7) : OnePoint (ZMod 7)) = _
      rw [coe_eq_coe]; decide
    have c3 : inv7 • ((3 : ZMod 7) : OnePoint (ZMod 7)) = (5 : ZMod 7) := val _ _ (by decide) (by decide)
    apply one_of3
    · simp only [mul_smul, aff_infty, ii, c0, i0]
    · simp only [mul_smul, c0, i0, aff_infty, ii]
    · simp only [mul_smul, c1, c3, c5, i1]
  have sn : inv7 ∉ Subgroup.zpowers (aff three (0 : ZMod 7)) := by
    intro h
    rw [← part_b.2.2.2.2.1] at h
    have := h.2
    change inv7 • (∞ : OnePoint (ZMod 7)) = ∞ at this
    rw [ii] at this
    exact coe_ne_infty _ this
  have range := Arche.Lessons.CertFour.LinEuclidean.DihedralMap.range_eq (n := 6) rp ss rel
  have Sc : S = Subgroup.closure {aff three 0, inv7} := by
    apply le_antisymm
    · intro g hg
      obtain ⟨a, ha⟩ := (forms g).1 hg
      have m : aff a 0 ∈ Subgroup.closure {aff three (0 : ZMod 7), inv7} := by
        have : aff a 0 ∈ K := (memK _).2 ⟨a, rfl⟩
        rw [part_b.2.2.2.2.1] at this
        exact Subgroup.zpowers_le.2 (Subgroup.subset_closure (by simp)) this
      rcases ha with rfl | rfl
      · exact m
      · exact mul_mem (Subgroup.subset_closure (by simp)) m
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact (forms _).2 ⟨three, .inl rfl⟩
      · refine (memS _).2 (.inr ⟨i0, ii⟩)
  have iso : DihedralGroup 6 ≃* S :=
    (MonoidHom.ofInjective (Arche.Lessons.CertFour.LinEuclidean.DihedralMap.hom_injective
      rp ss rel r6 sn)).trans (MulEquiv.subgroupCongr (range.trans Sc.symm))
  refine ⟨memS, by rw [← Nat.card_congr iso.toEquiv, DihedralGroup.nat_card], ⟨iso⟩, forms, Sc, r6, ?_,
    by rw [sinv]; exact rel⟩
  refine orderOf_eq_prime (by rw [pow_two, ss]) fun h => ?_
  rw [h, one_smul] at ii
  exact infty_ne_coe _ ii

end Line

end Arche.Lessons.Sol.L4.B31
