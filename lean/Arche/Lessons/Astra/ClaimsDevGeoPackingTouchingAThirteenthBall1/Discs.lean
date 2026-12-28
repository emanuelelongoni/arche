import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Discs

open InnerProductGeometry Metric
open scoped Real

/-- The Euclidean plane is ℂ. Centres are measured relative to the centre
of the given disc, so touching it means distance twice the radius. -/
def Packing (r : ℝ) (S : Set ℂ) : Prop :=
  (∀ x ∈ S, ‖x‖ = 2*r) ∧
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (ball x r) (ball y r)

variable {r : ℝ} {S : Set ℂ}

private lemma sep (hr : 0 < r) (h : Packing r S)
    (x y : S) (ne : x ≠ y) : π/3 ≤ angle (x : ℂ) (y : ℂ) := by
  have far := (disjoint_ball_ball_iff hr hr).mp
    (h.2 _ x.property _ y.property (fun e => ne (Subtype.ext e)))
  rw [dist_eq_norm] at far
  have law := norm_sub_sq_real (x : ℂ) (y : ℂ)
  rw [← cos_angle_mul_norm_mul_norm,h.1 _ x.property,h.1 _ y.property] at law
  by_contra! lt
  have c := Real.cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg _ _)
    (by linarith [Real.pi_pos] : π/3 ≤ π) lt
  rw [Real.cos_pi_div_three] at c
  nlinarith only [law, pow_le_pow_left₀ (by positivity) far 2,
    mul_pos (sub_pos.mpr c) (sq_pos_of_pos hr)]

/-- Clockwise coordinates measured from the negative real ray. -/
noncomputable def pos (x : ℂ) := π - x.arg

private lemma bounds (x : ℂ) : 0 ≤ pos x ∧ pos x < 2*π := by
  unfold pos
  constructor <;> linarith [x.arg_le_pi,x.neg_pi_lt_arg]

private lemma shortArc (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (δ : ℝ)
    (eq : (δ : Real.Angle) = ↑(pos y - pos x)) (lo : 0 ≤ δ) (hi : δ ≤ π) :
    angle x y = δ := by
  rw [Complex.angle_eq_abs_arg hx hy, ← Complex.arg_coe_angle_toReal_eq_arg,
    Complex.arg_div_coe_angle hx hy, ← Real.Angle.coe_sub]
  have e : pos y - pos x = x.arg - y.arg := by unfold pos; ring
  rw [← e, ← eq]
  exact Real.Angle.abs_toReal_coe_eq_self_iff.mpr ⟨lo,hi⟩

private lemma gap (hr : 0 < r) (h : Packing r S) (x y : S) (ne : x ≠ y)
    (δ : ℝ) (eq : (δ : Real.Angle) = ↑(pos y - pos x)) (lo : 0 ≤ δ) : π/3 ≤ δ := by
  rcases le_total δ π with hi|hi
  · have nz (z : S) : (z : ℂ) ≠ 0 := norm_pos_iff.mp (by rw [h.1 _ z.property]; positivity)
    rw [← shortArc x y (nz x) (nz y) δ eq lo hi]
    exact sep hr h x y ne
  · linarith [Real.pi_pos]

/-- At most one centre can have its direction in each half-open sixth of a turn. -/
private lemma sectors (hr : 0 < r) (h : Packing r S) :
    ∃ f : S → Fin 6, Function.Injective f ∧ ∀ x : S,
      (f x).val * (π/3) ≤ pos x ∧ pos x < ((f x).val + 1 : ℝ) * (π/3) := by
  have p : 0 < π/3 := by positivity
  let n (x : S) := ⌊pos x / (π/3)⌋₊
  have low (x : S) : (n x : ℝ) * (π/3) ≤ pos x :=
    (le_div_iff₀ p).mp (Nat.floor_le (div_nonneg (bounds x).1 p.le))
  have high (x : S) : pos x < (n x + 1 : ℝ) * (π/3) :=
    (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  have lt (x : S) : n x < 6 := by
    have e : (n x : ℝ) < 6 := (mul_lt_mul_iff_left₀ p).mp
      (by linarith [low x,(bounds x).2])
    exact_mod_cast e
  have diff (x y : S) (le : pos x ≤ pos y) (ne : x ≠ y) : n x ≠ n y := by
    intro e
    have l := low x
    rw [e] at l
    have g := gap hr h x y ne _ rfl (sub_nonneg.mpr le)
    linarith [high y]
  refine ⟨fun x => ⟨n x,lt x⟩, ?_, fun x => ⟨low x,high x⟩⟩
  intro x y he
  have e : n x = n y := congrArg Fin.val he
  by_contra ne
  rcases le_total (pos x) (pos y) with l | l
  · exact diff x y l ne e
  · exact diff y x l (Ne.symm ne) e.symm

/-- Numbering by increasing clockwise coordinate, starting at sector zero. -/
def Regular (S : Set ℂ) (e : Fin 6 ≃ S) : Prop :=
  ∀ i, pos (e i) = pos (e 0) + (i.val : ℝ) * (π/3)

private lemma full (hr : 0 < r) (h : Packing r S) (six : S.ncard = 6) :
    ∃ e : Fin 6 ≃ S, Regular S e := by
  obtain ⟨f,inj,b⟩ := sectors hr h
  have : Finite S := Finite.of_injective f inj
  have card : Nat.card S = Nat.card (Fin 6) := by
    rw [Nat.card_fin, Nat.card_coe_set_eq]
    exact six
  let e := (Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩)).symm
  have bounds' (i : Fin 6) :
      (i.val : ℝ) * (π/3) ≤ pos (e i) ∧ pos (e i) < (i.val + 1 : ℝ) * (π/3) := by
    have := b (e i)
    rwa [show f (e i) = i from e.symm_apply_apply i] at this
  have step (i j : Fin 6) (ij : i.val + 1 = j.val) :
      π/3 ≤ pos (e j) - pos (e i) := by
    have ne : i ≠ j := by intro eq; subst j; omega
    apply gap hr h (e i) (e j) (e.injective.ne ne) _ rfl
    have near : (i.val : ℝ) + 1 = j.val := by exact_mod_cast ij
    have upper := (bounds' i).2
    rw [near] at upper
    exact sub_nonneg.mpr (upper.le.trans (bounds' j).1)
  have last : π/3 ≤ 2*π + (pos (e 0) - pos (e 5)) := by
    refine gap hr h (e 5) (e 0) (e.injective.ne (by decide)) _ ?_ ?_
    · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, zero_add]
    · linarith [(bounds (e 0)).1,(bounds (e 5)).2]
  have s0 := step 0 1 rfl
  have s1 := step 1 2 rfl
  have s2 := step 2 3 rfl
  have s3 := step 3 4 rfl
  have s4 := step 4 5 rfl
  refine ⟨e,fun i => ?_⟩
  fin_cases i <;> norm_num <;> linarith only [s0,s1,s2,s3,s4,last]

private lemma neighbours (hr : 0 < r) (h : Packing r S) {e : Fin 6 ≃ S}
    (reg : Regular S e) (i : Fin 6) :
    angle (e i : ℂ) (e (i+1) : ℂ) = π/3 := by
  have nz (z : S) : (z : ℂ) ≠ 0 := norm_pos_iff.mp (by rw [h.1 _ z.property]; positivity)
  refine shortArc _ _ (nz _) (nz _) _ ?_ (by positivity) (by linarith [Real.pi_pos])
  rw [reg (i+1), reg i]
  have val : (↑(i+1 : Fin 6).val : ℝ) = i.val + 1 ∨
      (↑(i+1 : Fin 6).val : ℝ) = i.val + 1 - 6 := by fin_cases i <;> norm_num
  rcases val with hv|hv
  · rw [hv]
    congr 1
    ring
  · rw [hv, show pos (e 0) + (i.val + 1 - 6 : ℝ)*(π/3) -
        (pos (e 0) + (i.val : ℝ)*(π/3)) = π/3 - 2*π by ring,
      Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]

/-- Multiplication by exp(iθ) rotates about the given centre. -/
noncomputable def turn (θ : ℝ) (x : ℂ) := Complex.exp (θ * Complex.I) * x

private lemma rotate {T : Set ℂ} (h : Packing r S) (g : Packing r T)
    {e : Fin 6 ≃ S} {f : Fin 6 ≃ T} (he : Regular S e) (hf : Regular T f) :
    ∃ θ : ℝ, turn θ '' S = T := by
  let θ := pos (e 0) - pos (f 0)
  have matched (i : Fin 6) : turn θ (e i) = (f i : ℂ) := by
    have d : θ + (e i : ℂ).arg = (f i : ℂ).arg := by
      have u := he i
      have v := hf i
      unfold θ
      unfold pos at *
      linarith
    have size : ‖(e i : ℂ)‖ = ‖(f i : ℂ)‖ := (h.1 _ (e i).2).trans (g.1 _ (f i).2).symm
    calc
      _ = Complex.exp (θ * Complex.I) *
          (‖(e i : ℂ)‖ * Complex.exp ((e i : ℂ).arg * Complex.I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I]; rfl
      _ = _ := by
        rw [size, mul_left_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, d,
          Complex.norm_mul_exp_arg_mul_I]
  refine ⟨θ,Set.ext fun z => ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    have m := matched i
    rw [hi] at m
    exact m.symm ▸ (f i).2
  · intro hz
    obtain ⟨i,hi⟩ := f.surjective ⟨z,hz⟩
    exact ⟨_,(e i).2,(matched i).trans (congrArg Subtype.val hi)⟩

/-- Claim m1. Even for a possibly infinite initial set of centres the
separation forces finiteness. With six centres the sixth sector wraps to
the first one and the same angle holds across that boundary. -/
theorem certificate (r : ℝ) (hr : 0 < r) (S : Set ℂ) (h : Packing r S) :
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → π/3 ≤ angle x y) ∧
    S.Finite ∧ S.ncard ≤ 6 ∧
    (S.ncard = 6 →
      (∃ e : Fin 6 ≃ S, Regular S e ∧
        ∀ i, angle (e i : ℂ) (e (i+1) : ℂ) = π/3) ∧
      ∀ T : Set ℂ, Packing r T → T.ncard = 6 → ∃ θ : ℝ, turn θ '' S = T) := by
  obtain ⟨f,inj,_⟩ := sectors hr h
  have fin : Finite S := Finite.of_injective f inj
  refine ⟨fun x hx y hy ne => sep hr h ⟨x,hx⟩ ⟨y,hy⟩ (fun e => ne (congrArg Subtype.val e)),
    Set.finite_coe_iff.mp fin, ?_, ?_⟩
  · simpa only [Nat.card_fin, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f inj
  · intro six
    obtain ⟨e,he⟩ := full hr h six
    refine ⟨⟨e,he,neighbours hr h he⟩,fun T g six' => ?_⟩
    obtain ⟨e',he'⟩ := full hr g six'
    exact rotate h g he he'

end Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Discs
