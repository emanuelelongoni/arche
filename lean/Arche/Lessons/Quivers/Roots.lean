import Arche.Lessons.Quivers.Dynkin
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Pi.Interval

/-! The vectors in `ring.quivers.gabriel.proof`: the maps `s_i` and the finite set `Φ` (step 1). -/

namespace Arche.Lessons.Quivers.Roots

open Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] (Q : Quiv I A)

/-- The bilinear form `B(x, y) = q(x + y) - q(x) - q(y)`. -/
def B (x y : I → ℤ) : ℤ := form Q (x + y) - form Q x - form Q y

omit [DecidableEq I] in
lemma B_eq (x y : I → ℤ) : B Q x y = 2 * ∑ i, x i * y i -
    ∑ a, (x (Q.src a) * y (Q.tgt a) + x (Q.tgt a) * y (Q.src a)) := by
  unfold B form
  simp only [Pi.add_apply]
  rw [mul_sum]
  have h1 : ∑ i, (x i + y i) ^ 2 = ∑ i, x i ^ 2 + ∑ i, y i ^ 2 + ∑ i, 2 * (x i * y i) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h2 : ∑ a, (x (Q.src a) + y (Q.src a)) * (x (Q.tgt a) + y (Q.tgt a)) =
      ∑ a, x (Q.src a) * x (Q.tgt a) + ∑ a, y (Q.src a) * y (Q.tgt a) +
        ∑ a, (x (Q.src a) * y (Q.tgt a) + x (Q.tgt a) * y (Q.src a)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [h1, h2]; ring

omit [DecidableEq I] in
/-- `B` is linear in the second argument. -/
lemma B_sum (x : I → ℤ) {ι : Type} (s : Finset ι) (c : ι → ℤ) (y : ι → I → ℤ) :
    B Q x (∑ k ∈ s, c k • y k) = ∑ k ∈ s, c k * B Q x (y k) := by
  have h0 : B Q x 0 = 0 := by rw [B_eq]; simp
  have h1 (y z : I → ℤ) : B Q x (y + z) = B Q x y + B Q x z := by
    simp only [B_eq, Pi.add_apply]
    have e1 : ∑ i, x i * (y i + z i) = ∑ i, x i * y i + ∑ i, x i * z i := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    have e2 : ∑ a, (x (Q.src a) * (y (Q.tgt a) + z (Q.tgt a)) +
        x (Q.tgt a) * (y (Q.src a) + z (Q.src a))) =
        ∑ a, (x (Q.src a) * y (Q.tgt a) + x (Q.tgt a) * y (Q.src a)) +
          ∑ a, (x (Q.src a) * z (Q.tgt a) + x (Q.tgt a) * z (Q.src a)) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun a _ => by ring
    rw [e1, e2]; ring
  have h2 (c : ℤ) (y : I → ℤ) : B Q x (c • y) = c * B Q x y := by
    simp only [B_eq, Pi.smul_apply, smul_eq_mul]
    rw [mul_sub, mul_sum, mul_sum, mul_sum, mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · exact sum_congr rfl fun a _ => by ring
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert k s hk ih => rw [sum_insert hk, sum_insert hk, h1, h2, ih]

omit [DecidableEq I] in
lemma B_self (x : I → ℤ) : B Q x x = 2 * form Q x := by
  rw [B_eq, form, mul_sub, mul_sum, mul_sum, mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · exact sum_congr rfl fun a _ => by ring

/-- The sum of the coordinates at the neighbours of `i`. -/
def nb (i : I) (d : I → ℤ) : ℤ :=
  ∑ a, ((if Q.tgt a = i then d (Q.src a) else 0) + if Q.src a = i then d (Q.tgt a) else 0)

/-- `s_i` changes only the coordinate `d i`, to `-d i + ∑ d j` over the neighbours of `i`. -/
def s (i : I) : (I → ℤ) →ₗ[ℤ] (I → ℤ) where
  toFun d := Function.update d i (-d i + nb Q i d)
  map_add' d d' := by
    have : nb Q i (d + d') = nb Q i d + nb Q i d' := by
      unfold nb
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      simp only [Pi.add_apply]
      split_ifs <;> ring
    funext j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self, Pi.add_apply, this]; ring
    · simp [Function.update_of_ne hj]
  map_smul' c d := by
    have : nb Q i (c • d) = c * nb Q i d := by
      unfold nb
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    funext j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self, Pi.smul_apply, this, smul_eq_mul, RingHom.id_apply]
      ring
    · simp [Function.update_of_ne hj]

omit [Fintype I] in
lemma s_self (i : I) (d : I → ℤ) : s Q i d i = -d i + nb Q i d := Function.update_self ..
omit [Fintype I] in
lemma s_ne {i j : I} (h : j ≠ i) (d : I → ℤ) : s Q i d j = d j := Function.update_of_ne h ..

variable {Q}

omit [Fintype I] in
/-- `s_i` does not depend on the directions of the arrows. -/
lemma s_turn {Q' : Quiv I A} (h : ∀ a, (Q'.src a = Q.src a ∧ Q'.tgt a = Q.tgt a) ∨
    (Q'.src a = Q.tgt a ∧ Q'.tgt a = Q.src a)) (i : I) (d : I → ℤ) : s Q' i d = s Q i d := by
  have : nb Q' i d = nb Q i d := by
    refine sum_congr rfl fun a _ => ?_
    rcases h a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact add_comm _ _
  funext j
  by_cases hj : j = i
  · subst hj; rw [s_self, s_self, this]
  · rw [s_ne _ hj, s_ne _ hj]

section Positive
variable (hp : ∀ x : I → ℤ, x ≠ 0 → 0 < form Q x)
include hp

/-- There is no arrow from `i` to `i`. -/
lemma no_loop (a : A) : Q.src a ≠ Q.tgt a := by
  intro h
  have h1 := hp (Pi.single (Q.src a) 1) (by simp)
  have h2 : 1 ≤ ∑ b, (Pi.single (Q.src a) 1 : I → ℤ) (Q.src b) *
      (Pi.single (Q.src a) 1 : I → ℤ) (Q.tgt b) := by
    refine le_trans ?_ (single_le_sum (fun b _ => ?_) (mem_univ a))
    · rw [← h]; simp
    · refine mul_nonneg ?_ ?_ <;> (simp only [Pi.single_apply]; split_ifs <;> norm_num)
  have h3 : ∑ i, (Pi.single (Q.src a) 1 : I → ℤ) i ^ 2 = 1 := by
    rw [sum_eq_single (Q.src a)] <;> simp +contextual
  unfold form at h1
  omega

lemma form_single (i : I) : form Q (Pi.single i 1 : I → ℤ) = 1 := by
  have h3 : ∑ j, (Pi.single i 1 : I → ℤ) j ^ 2 = 1 := by
    rw [sum_eq_single i] <;> simp +contextual
  rw [form, h3, sum_eq_zero, sub_zero]
  intro a _
  by_cases h : Q.src a = i
  · have : Q.tgt a ≠ i := fun h' => no_loop hp a (h.trans h'.symm)
    rw [Pi.single_eq_of_ne this, mul_zero]
  · rw [Pi.single_eq_of_ne h, zero_mul]

omit hp in
/-- `s_i(x) = x - B(x, e_i) e_i`. -/
lemma s_eq (i : I) (d : I → ℤ) : s Q i d = d - B Q d (Pi.single i 1) • Pi.single i 1 := by
  have h : B Q d (Pi.single i 1) = 2 * d i - nb Q i d := by
    rw [B_eq, nb]
    congr 1
    · rw [sum_eq_single i] <;> simp +contextual
    · refine sum_congr rfl fun a _ => ?_
      simp [Pi.single_apply]
  funext j
  by_cases hj : j = i
  · subst hj; rw [s_self, h]; simp; ring
  · rw [s_ne _ hj]; simp [hj]

/-- Step 1: the `s_i` preserve `q`. -/
lemma form_s (i : I) (d : I → ℤ) : form Q (s Q i d) = form Q d := by
  set b := B Q d (Pi.single i 1)
  have h1 : s Q i d = d + (-b) • Pi.single i 1 := by rw [s_eq]; simp [sub_eq_add_neg, b]
  have h2 := B_sum Q d (univ : Finset Unit) (fun _ => -b) fun _ => Pi.single i 1
  simp only [univ_unique, sum_const, card_singleton, one_smul] at h2
  have h3 : form Q ((-b) • Pi.single i 1 : I → ℤ) = b ^ 2 * form Q (Pi.single i 1 : I → ℤ) := by
    unfold form
    rw [mul_sub, mul_sum, mul_sum]
    congr 1 <;> refine sum_congr rfl fun _ _ => ?_ <;>
      simp only [Pi.smul_apply, smul_eq_mul] <;> ring
  rw [form_single hp] at h3
  have h4 : B Q d ((-b) • Pi.single i 1) = form Q (d + (-b) • Pi.single i 1) - form Q d -
    form Q ((-b) • Pi.single i 1 : I → ℤ) := rfl
  rw [h1]
  linarith [show B Q d (Pi.single i 1) = b from rfl, show -b * b = -(b ^ 2) by ring]

lemma s_s (i : I) (d : I → ℤ) : s Q i (s Q i d) = d := by
  have hnb : nb Q i (s Q i d) = nb Q i d := by
    refine sum_congr rfl fun a _ => ?_
    have := no_loop hp a
    congr 1
    · split_ifs with h
      · exact s_ne _ (h ▸ this) _
      · rfl
    · split_ifs with h
      · exact s_ne _ (h ▸ this.symm) _
      · rfl
  funext j
  by_cases hj : j = i
  · subst hj; rw [s_self, s_self, hnb]; ring
  · rw [s_ne _ hj, s_ne _ hj]

omit [DecidableEq I] in
/-- Step 1: a vector with `q(d) = 1` is nonnegative or nonpositive. -/
lemma sign {d : I → ℤ} (hd : form Q d = 1) : (∀ i, 0 ≤ d i) ∨ ∀ i, d i ≤ 0 := by
  let x : I → ℤ := fun i => max (d i) 0
  let y : I → ℤ := fun i => max (-d i) 0
  have hx i : 0 ≤ x i := le_max_right _ _
  have hy i : 0 ≤ y i := le_max_right _ _
  have hxy i : x i * y i = 0 := by
    rcases le_total 0 (d i) with h | h
    · simp [y, h]
    · simp [x, h]
  have hdxy i : d i = x i - y i := by
    rcases le_total 0 (d i) with h | h
    · simp [x, y, h]
    · simp [x, y, h]
  have h1 : form Q d = form Q x + form Q y - B Q x y := by
    have h2 := B_sum Q x (univ : Finset Unit) (fun _ => -1) fun _ => y
    simp only [univ_unique, sum_const, card_singleton, one_smul, neg_smul] at h2
    have h3 : B Q x (-y) = form Q (x + -y) - form Q x - form Q (-y) := rfl
    have h4 : form Q (-y) = form Q y := by unfold form; simp
    have h5 : x + -y = d := funext fun i => by rw [hdxy]; rfl
    rw [h5, h4] at h3
    linarith
  have h2 : B Q x y ≤ 0 := by
    rw [B_eq, sum_eq_zero fun i _ => hxy i]
    have : 0 ≤ ∑ a, (x (Q.src a) * y (Q.tgt a) + x (Q.tgt a) * y (Q.src a)) :=
      sum_nonneg fun a _ => add_nonneg (mul_nonneg (hx _) (hy _)) (mul_nonneg (hx _) (hy _))
    linarith
  by_cases h0 : x = 0
  · right
    intro i
    have := congrFun h0 i
    exact max_eq_right_iff.1 this
  · left
    have h3 := hp x h0
    have h4 : y = 0 := by
      by_contra h
      have := hp y h
      linarith
    intro i
    have := congrFun h4 i
    have := max_eq_right_iff.1 this
    omega

end Positive

/-- Step 1: the set `Φ` is finite. By the completed squares in `ring.quivers.dynkin` the form is
positive on the real vectors, and so it is large outside of a bounded set. -/
theorem finite_roots (hc : Q.Connected) (hp : ∀ x : I → ℤ, x ≠ 0 → 0 < form Q x) :
    {d : I → ℤ | form Q d = 1}.Finite := by
  have hR := Dynkin.pos_of_onList (Dynkin.onList_of_pos hc hp)
  have hcont : Continuous fun x : I → ℝ => form Q x := by unfold form; fun_prop
  have hsm (c : ℝ) (x : I → ℝ) : form Q (c • x) = c ^ 2 * form Q x := by
    unfold form
    rw [mul_sub, mul_sum, mul_sum]
    congr 1 <;> refine sum_congr rfl fun _ _ => ?_ <;>
      simp only [Pi.smul_apply, smul_eq_mul] <;> ring
  have : Nonempty I := hc.1
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : I → ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hcont.continuousOn
  have hu0 : 0 < form Q u := hR u fun h => by
    rw [h] at hu; simp at hu
  -- `q(x) ≥ q(u) |x|²`
  have hle (x : I → ℝ) : form Q u * ‖x‖ ^ 2 ≤ form Q x := by
    by_cases hx : x = 0
    · subst hx; simp [form]
    have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have h1 : form Q u ≤ form Q (‖x‖⁻¹ • x) := hmin (by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'])
    rw [hsm] at h1
    have h2 : 0 < ‖x‖ ^ 2 := by positivity
    calc form Q u * ‖x‖ ^ 2 ≤ (‖x‖⁻¹ ^ 2 * form Q x) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 h2.le
      _ = form Q x := by field_simp
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / form Q u)
  refine (Set.finite_Icc (fun _ : I => -(N : ℤ)) fun _ => N).subset fun d hd => ?_
  have hd1 : form Q (fun i => (d i : ℝ)) = 1 := by
    have : ((form Q d : ℤ) : ℝ) = form Q fun i => (d i : ℝ) := by unfold form; push_cast; rfl
    rw [← this, show form Q d = 1 from hd, Int.cast_one]
  have h1 := hle fun i => (d i : ℝ)
  rw [hd1] at h1
  have h2 (i : I) : |d i| ≤ N := by
    have h3 : (|d i| : ℝ) ≤ ‖fun i => (d i : ℝ)‖ := norm_le_pi_norm (fun i => (d i : ℝ)) i
    have h4 : ((|d i| : ℤ) : ℝ) ^ 2 < N := by
      rw [Int.cast_abs]
      refine lt_of_le_of_lt ?_ hN
      rw [le_div_iff₀ hu0]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) h3 2]
    have h5 : |d i| ^ 2 < N := by exact_mod_cast h4
    nlinarith [abs_nonneg (d i)]
  exact ⟨fun i => (abs_le.1 (h2 i)).1, fun i => (abs_le.1 (h2 i)).2⟩

end Arche.Lessons.Quivers.Roots
