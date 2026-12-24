import Arche.Lessons.Fibrations.LinearPieces
import Arche.Lessons.Fibrations.Cutting

/-! Step 2 of top.fibrations.pi-n.proof, first part: the class of a family of linear pieces is a
product of classes of single linear pieces. Two pieces have centres with a different coordinate, and
after making the pieces smaller a plane separates them. -/

namespace Arche.Lessons.Fibrations.SplitPieces
open Set Topology Shared Boundary Normalise AffineApproximation Pieces LinearPieces Cutting
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {n : ℕ} {ι : Type*}

/-- The linear piece with the centre `p`. -/
def piece (B : (Fin n → ℝ) →L[ℝ] V n) (p : Fin n → ℝ) (x : Fin n → I) : V n := B (real x - p)

lemma piece_continuous (B : (Fin n → ℝ) →L[ℝ] V n) (p) : Continuous (piece B p) := by
  unfold piece
  fun_prop

/-- The linear pieces with invertible maps and centres in the interior of the cube. -/
structure Data (s : Finset ι) (B : ι → (Fin n → ℝ) →L[ℝ] V n) (p : ι → Fin n → ℝ) : Prop where
  inj : ∀ i ∈ s, Function.Injective (B i)
  inside : ∀ i ∈ s, ∀ k, p i k ∈ Ioo (0 : ℝ) 1

/-- Multiply one coordinate by `β`. -/
def stretch (m : Fin n) (β : ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun k => (if k = m then β else 1) • ContinuousLinearMap.proj k

lemma stretch_apply (m : Fin n) (β : ℝ) (v : Fin n → ℝ) (k) :
    stretch m β v k = (if k = m then β else 1) * v k := rfl

lemma stretch_injective (m : Fin n) {β : ℝ} (h : 0 < β) : Function.Injective (stretch m β) := by
  intro v w hvw
  funext k
  have := congrFun hvw k
  rw [stretch_apply, stretch_apply] at this
  refine mul_left_cancel₀ ?_ this
  split_ifs
  · exact h.ne'
  · exact one_ne_zero

lemma vec_filter {s : Finset ι} {v : ι → V n} (P : ι → Prop) [DecidablePred P]
    (h : ∀ i ∈ s, ¬ P i → 1 ≤ ‖v i‖) : vec s v = vec (s.filter P) v := by
  have z (i) (hi : i ∈ s) (hP : ¬ P i) := wt_zero (h i hi hP)
  refine Prod.ext (Finset.sum_filter_of_ne fun i hi hne => ?_).symm
    (congrArg (1 - ·) (Finset.sum_filter_of_ne fun i hi hne => ?_).symm) <;> by_contra hP
  · exact hne (by rw [z i hi hP, mul_zero, zero_smul])
  · exact hne (by rw [z i hi hP, mul_zero])

variable {e : Std n} (J : Frame e)

/-- The part of a family of pieces between two planes `t_m = α` and `t_m = α + β` is a family of
pieces. -/
lemma half {s : Finset ι} {B : ι → (Fin n → ℝ) →L[ℝ] V n} {p : ι → Fin n → ℝ} (d : Data s B p)
    (h : Ok s fun i => piece (B i) (p i)) (m : Fin n) (φ : I → I) {α β : ℝ} (hβ : 0 < β)
    (hφ : ∀ t, (φ t : ℝ) = α + β * t) (P : ι → Prop) [DecidablePred P]
    (hP : ∀ i ∈ s, P i → p i m ∈ Ioo α (α + β))
    (out : ∀ i ∈ s, ¬ P i → ∀ x, 1 ≤ ‖piece (B i) (p i) (Function.update x m (φ (x m)))‖)
    (f : Ω^ (Fin n) (Std n) e) (hf : ∀ x, f x = loop J h (Function.update x m (φ (x m))))
    (bd : ∀ x ∈ Cube.boundary (Fin n), ∀ i ∈ s,
      1 ≤ ‖piece (B i) (p i) (Function.update x m (φ (x m)))‖) :
    ∃ (B' : ι → (Fin n → ℝ) →L[ℝ] V n) (p' : ι → Fin n → ℝ) (_ : Data (s.filter P) B' p')
      (h' : Ok (s.filter P) fun i => piece (B' i) (p' i)), cl f = cl (loop J h') := by
  let B' := fun i => (B i).comp (stretch m β)
  let p' := fun i => Function.update (p i) m ((p i m - α) / β)
  have e' (i x) : piece (B' i) (p' i) x = piece (B i) (p i) (Function.update x m (φ (x m))) := by
    refine congrArg (B i) (funext fun k => ?_)
    change stretch m β (real x - p' i) k = (real (Function.update x m (φ (x m))) - p i) k
    rw [stretch_apply]
    by_cases hk : k = m
    · subst hk
      simp only [p', real, ite_true, Pi.sub_apply, Function.update_self, hφ]
      field_simp
      ring
    · simp [p', real, hk, Function.update_of_ne]
  have ok : Ok (s.filter P) fun i => piece (B' i) (p' i) := by
    refine ⟨fun i => piece_continuous _ _, fun x i hi j hj h1 h2 => ?_, fun x hx i hi => ?_⟩
    · exact h.alone (Function.update x m (φ (x m))) i (Finset.mem_filter.1 hi).1 j
        (Finset.mem_filter.1 hj).1 ((congrArg norm (e' i x)).symm.trans_lt h1)
        ((congrArg norm (e' j x)).symm.trans_lt h2)
    · rw [e']
      exact bd x hx i (Finset.mem_filter.1 hi).1
  refine ⟨B', p', ⟨fun i hi => (d.inj i (Finset.mem_filter.1 hi).1).comp (stretch_injective m hβ),
    fun i hi k => ?_⟩, ok, congrArg cl (GenLoop.ext _ _ fun x => ?_)⟩
  · obtain ⟨hi, hPi⟩ := Finset.mem_filter.1 hi
    by_cases hk : k = m
    · subst hk
      have := hP i hi hPi
      simp only [p', Function.update_self]
      exact ⟨div_pos (by linarith [this.1]) hβ, (div_lt_one hβ).2 (by linarith [this.2])⟩
    · simp only [p', Function.update_of_ne hk]
      exact d.inside i hi k
  · rw [hf]
    refine congrArg (dir J) ((vec_filter P fun i hi h => out i hi h x).trans ?_)
    exact congrArg _ (funext fun i => (e' i x).symm)

/-- A small piece that does not meet a plane is on one side of it. -/
lemma side {B : (Fin n → ℝ) →L[ℝ] V n} {p : Fin n → ℝ} (hp : ∀ k, p k ∈ Ioo (0 : ℝ) 1) {m : Fin n}
    {a : ℝ} (h : ∀ x : Fin n → I, (x m : ℝ) = a → 1 ≤ ‖piece B p x‖) (y : Fin n → I)
    (hy : (y m : ℝ) ≤ a ∧ a < p m ∨ p m < a ∧ a ≤ y m) : 1 ≤ ‖piece B p y‖ := by
  have hd : p m - y m ≠ 0 := by rcases hy with hy | hy <;> intro h0 <;> linarith
  let θ : ℝ := (a - y m) / (p m - y m)
  have hθ : θ ∈ I := by
    rcases hy with hy | hy
    · exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    · exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
        (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
  -- the point of the segment from `y` to `p` that is on the plane
  let z : Fin n → I := fun k => ⟨(1 - θ) * y k + θ * p k, convex_Icc (0 : ℝ) 1 (y k).2
    ⟨(hp k).1.le, (hp k).2.le⟩ (by linarith [hθ.2]) hθ.1 (by ring)⟩
  have hz : (z m : ℝ) = a := by
    change (1 - θ) * y m + θ * p m = a
    have : θ * (p m - y m) = a - y m := div_mul_cancel₀ _ hd
    linarith
  have e : piece B p z = (1 - θ) • piece B p y := by
    rw [piece, piece, ← map_smul]
    refine congrArg B (funext fun k => ?_)
    change (1 - θ) * y k + θ * p k - p k = (1 - θ) * (y k - p k)
    ring
  have h1 := h z hz
  rw [e, norm_smul, Real.norm_of_nonneg (by linarith [hθ.2])] at h1
  exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hθ.1]))

/-- The class of a family of linear pieces is a product of classes of single linear pieces. -/
theorem generate {n : ℕ} {e : Std (n + 1)} (J : Frame e) (K : Subgroup (π_ (n + 1) (Std (n + 1)) e))
    (hK : ∀ (i : ι) (B) (p) (_ : Data {i} B p) (h : Ok {i} fun i => piece (B i) (p i)),
      cl (loop J h) ∈ K) (c : ℕ) :
    ∀ (s : Finset ι) (B) (p) (_ : Data s B p) (h : Ok s fun i => piece (B i) (p i)),
      s.card = c → cl (loop J h) ∈ K := by
  classical
  induction c using Nat.strong_induction_on with
  | ind c ih => ?_
  intro s B p d h hc
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · have : loop J h = GenLoop.const := GenLoop.ext _ _ fun x => by
      change dir J (vec ∅ _) = e
      rw [vec_none (by simp), dir_up J one_pos]
    rw [this]
    exact K.one_mem
  by_cases one : ∀ j ∈ s, j = i
  · obtain rfl := Finset.eq_singleton_iff_unique_mem.2 ⟨hi, one⟩
    exact hK i B p d h
  -- two different centres have a different coordinate
  push Not at one
  obtain ⟨j, hj, hij⟩ := one
  have ne : p i ≠ p j := fun hp => hij (by
    let x : Fin (n + 1) → I := fun k => ⟨p i k, Ioo_subset_Icc_self (d.inside i hi k)⟩
    have hx : real x = p i := rfl
    refine h.alone x j hj i hi ?_ ?_
    · change ‖B j (real x - p j)‖ < 1
      rw [hx, hp, sub_self, map_zero, norm_zero]
      exact one_pos
    · change ‖B i (real x - p i)‖ < 1
      rw [hx, sub_self, map_zero, norm_zero]
      exact one_pos)
  obtain ⟨m, hm⟩ := Function.ne_iff.1 ne
  obtain ⟨u, hu, w, hw, huw⟩ : ∃ u ∈ s, ∃ w ∈ s, p u m < p w m := by
    rcases lt_or_gt_of_ne hm with hm | hm
    · exact ⟨i, hi, j, hj, hm⟩
    · exact ⟨j, hj, i, hi, hm⟩
  -- a plane between them that contains no centre
  obtain ⟨a, ⟨h1, h2⟩, h3⟩ := (Ioo_infinite huw).exists_notMem_finset (s.image fun i => p i m)
  have ha0 : 0 < a := (d.inside u hu m).1.trans h1
  have ha1 : a < 1 := h2.trans (d.inside w hw m).2
  have off (i) (hi : i ∈ s) : p i m ≠ a := fun h => h3 (Finset.mem_image.2 ⟨i, hi, h⟩)
  -- smaller pieces do not meet the plane
  obtain ⟨c', hc', far⟩ := large s (b := fun i => piece (B i) (p i)) h.cont
    (fun _ => {x | (x m : ℝ) = a}) (fun _ => isClosed_eq (by fun_prop) continuous_const)
    (fun x i hi j hj h1 h2 => h.alone x i hi j hj
      (by change ‖piece (B i) (p i) x‖ < 1; rw [h1, norm_zero]; exact one_pos)
      (by change ‖piece (B j) (p j) x‖ < 1; rw [h2, norm_zero]; exact one_pos))
    fun i hi x hx h0 => off i hi (by
      have := congrFun (d.inj i hi (h0.trans (map_zero _).symm)) m
      change (x m : ℝ) - p i m = 0 at this
      rw [mem_ofPred_eq] at hx
      linarith)
  have plane := (far c' le_rfl).2
  have c0 : 0 < c' := by linarith
  let B' := fun i => c' • B i
  have d' : Data s B' p := ⟨fun i hi v w h => d.inj i hi (smul_right_injective _ c0.ne' h), d.inside⟩
  have h' : Ok s fun i => piece (B' i) (p i) := h.scale hc'
  have clear (i) (hi : i ∈ s) (x : Fin (n + 1) → I) (hx : (x m : ℝ) = a) :
      1 ≤ ‖piece (B' i) (p i) x‖ := plane i hi x hx
  rw [scale_cl J h hc']
  let a' : I := ⟨a, ha0.le, ha1.le⟩
  have const (x : Fin (n + 1) → I) (hx : x m = a') : loop J h' x = e := by
    change dir J (vec s _) = e
    rw [vec_none fun i hi => clear i hi x (congrArg Subtype.val hx), dir_up J one_pos]
  rw [show cl (loop J (h.scale hc')) = _ from cut (loop J h') m a' const]
  have lift (x : Fin (n + 1) → I) (hx : x ∈ Cube.boundary (Fin (n + 1))) (t : I)
      (ht : x m = 0 ∨ x m = 1 → t = 0 ∨ t = 1 ∨ t = a') (i) (hi : i ∈ s) :
      1 ≤ ‖piece (B' i) (p i) (Function.update x m t)‖ := by
    obtain ⟨k, hk⟩ := hx
    by_cases hkm : k = m
    · subst hkm
      rcases ht hk with ht | ht | ht
      · exact h'.off _ ⟨k, .inl (by simp [ht])⟩ i hi
      · exact h'.off _ ⟨k, .inr (by simp [ht])⟩ i hi
      · exact clear i hi _ (by simp [ht, a'])
    · exact h'.off _ ⟨k, by simpa [Function.update_of_ne hkm] using hk⟩ i hi
  refine K.mul_mem ?_ ?_
  · obtain ⟨B₁, p₁, d₁, h₁, e₁⟩ := half J d' h' m (fun t => σ (σ a' * σ t)) (α := a) (β := 1 - a)
      (by linarith) (fun t => by
        simp only [unitInterval.coe_symm_eq, Icc.coe_mul, a']
        ring) (fun i => a < p i m) (fun i hi h => ⟨h, by linarith [(d.inside i hi m).2]⟩)
      (fun i hi hn x => side (d.inside i hi) (clear i hi) _
        (.inr ⟨(not_lt.1 hn).lt_of_ne (off i hi), by
          have := mul_nonneg (sub_nonneg.2 ha1.le) (x m).2.1
          simp only [Function.update_self, unitInterval.coe_symm_eq, Icc.coe_mul, a']
          linarith⟩)) (upper (loop J h') m a' const) (fun _ => rfl) fun x hx i hi =>
        lift x hx _ (fun h => by rcases h with h | h <;> simp [h]) i hi
    rw [e₁]
    exact ih _ (hc ▸ Finset.card_lt_card (Finset.filter_ssubset.2 ⟨u, hu, h1.not_gt⟩)) _ B₁ p₁ d₁
      h₁ rfl
  · obtain ⟨B₁, p₁, d₁, h₁, e₁⟩ := half J d' h' m (fun t => a' * t) (α := 0) (β := a) ha0
      (fun t => by simp [a']) (fun i => p i m < a)
      (fun i hi h => ⟨(d.inside i hi m).1, by linarith⟩)
      (fun i hi hn x => side (d.inside i hi) (clear i hi) _
        (.inl ⟨by
          have := mul_le_mul_of_nonneg_left (x m).2.2 ha0.le
          simpa [a'] using this, (not_lt.1 hn).lt_of_ne' (off i hi)⟩))
      (lower (loop J h') m a' const) (fun _ => rfl) fun x hx i hi =>
        lift x hx _ (fun h => by rcases h with h | h <;> simp [h]) i hi
    rw [e₁]
    exact ih _ (hc ▸ Finset.card_lt_card (Finset.filter_ssubset.2 ⟨w, hw, h2.not_gt⟩)) _ B₁ p₁ d₁
      h₁ rfl

end
end Arche.Lessons.Fibrations.SplitPieces
