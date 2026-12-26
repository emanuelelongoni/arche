import Arche.Lessons.CircleInversion.Circles

/-! geo.circles.mirror-pairs.proof: an inversion carries mirror images to mirror images. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.MirrorPairs

open Complex OnePoint
open Arche.Lessons.CircleInversion.Shared Arche.Lessons.CircleInversion.Touching
open Arche.Lessons.CircleInversion.Circles
open Arche.Lessons.ProjectivePlanes.MobiusCircles (Mat det act)
open scoped ComplexConjugate

/-! ### The inversion in a generalised circle -/

open Classical in
/-- `s_K`, the inversion in the generalised circle `K`. (For other sets it is the identity.) -/
def mirror (K : Set Plane) : Plane → Plane :=
  if h : GenCircle K then invVec (exists_oriented h).choose else id

lemma mirror_K {v : E} (hv : Oriented v) : mirror (K v) = invVec v := by
  have h : GenCircle (K v) := K_genCircle hv
  rw [mirror, dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨h1, h2⟩ := (exists_oriented h).choose_spec
  have := invVec_in h1
  rw [h2] at this
  exact eq_invVec hv this

/-- `s_K` is the inversion in `K` in the sense of geo.inversion.map, and it is the only one. -/
lemma mirror_unique {C : Set Plane} (hC : GenCircle C) (I : Plane → Plane) :
    InversionIn C I ↔ I = mirror C := by
  obtain ⟨v, hv, rfl⟩ := exists_oriented hC
  rw [mirror_K hv]
  exact ⟨eq_invVec hv, fun h => h ▸ invVec_in hv⟩

lemma mirror_circle (a : ℂ) {s : ℝ} (hs : 0 < s) : mirror (circle a s) = inv a s :=
  ((mirror_unique (Or.inl ⟨a, s, hs, rfl⟩) _).mp (Or.inl ⟨a, s, hs, rfl, rfl⟩)).symm

lemma mirror_line {w : ℂ} (hw : w ≠ 0) (t : ℝ) : mirror (line w t) = refl w t :=
  ((mirror_unique (Or.inr ⟨w, t, hw, rfl⟩) _).mp (Or.inr ⟨w, t, hw, rfl, rfl⟩)).symm

lemma mirror_invol {C : Set Plane} (hC : GenCircle C) : Function.Involutive (mirror C) := by
  obtain ⟨v, hv, rfl⟩ := exists_oriented hC
  rw [mirror_K hv]; exact invVec_invol hv

lemma mirror_gen {C D : Set Plane} (hC : GenCircle C) (hD : GenCircle D) :
    GenCircle (mirror C '' D) := by
  obtain ⟨v, hv, rfl⟩ := exists_oriented hC
  obtain ⟨u, hu, rfl⟩ := exists_oriented hD
  rw [mirror_K hv, image_K hv]; exact K_genCircle (sigma_oriented hv hu)

/-- The points of `K` stay where they are. -/
lemma mirror_fix {C : Set Plane} (hC : GenCircle C) {z : Plane} (hz : z ∈ C) :
    mirror C z = z := by
  rcases hC with ⟨a, s, hs, rfl⟩ | ⟨w, t, hw, rfl⟩
  · rw [mirror_circle a hs]; exact (fixed a hs z).mpr hz
  · rw [mirror_line hw]
    induction z using OnePoint.rec with
    | infty => rfl
    | coe x => rw [mem_line_coe] at hz; rw [refl_coe, hz]; simp

/-! ### Step 1: products of an even number of inversions are fractional linear -/

/-- The product of two matrices. -/
def mul (M N : Mat) : Mat :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d, M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

lemma det_mul (M N : Mat) : det (mul M N) = det M * det N := by simp only [det, mul]; ring

lemma act_mul (M N : Mat) (v : ℂ × ℂ) : act (mul M N) v = act M (act N v) := by
  ext <;> simp only [act, mul] <;> ring

lemma pt_scale {k : ℂ} (hk : k ≠ 0) (v : ℂ × ℂ) : pt (k • v) = pt v := by
  by_cases h : v.2 = 0
  · simp [pt, h]
  · simp [pt, h, hk, mul_div_mul_left]

lemma mob_mul (M : Mat) {N : Mat} (hN : det N ≠ 0) (z : Plane) :
    mob M (mob N z) = mob (mul M N) z := by
  obtain ⟨k, hk, e⟩ := mob_rep hN z
  rw [mob.eq_def (mul M N), act_mul, e, act_smul, pt_scale hk]; rfl

def cj (M : Mat) : Mat := ⟨conj M.a, conj M.b, conj M.c, conj M.d⟩

lemma det_cj (M : Mat) : det (cj M) = conj (det M) := by simp [det, cj]

lemma bar_mob (M : Mat) (z : Plane) : bar (mob M z) = mob (cj M) (bar z) := by
  induction z using OnePoint.rec with
  | infty =>
    rw [bar_infty, mob_infty, mob_infty]
    by_cases h : M.c = 0 <;> simp [h, cj]
  | coe x =>
    rw [bar_coe, mob_coe, mob_coe]
    have e : (cj M).c * conj x + (cj M).d = conj (M.c * x + M.d) := by simp [cj]
    by_cases h : M.c * x + M.d = 0
    · rw [ite_eq_left h, ite_eq_left (by rw [e, h, map_zero])]; rfl
    · rw [ite_eq_right h, ite_eq_right (by rw [e]; exact (map_ne_zero _).mpr h), bar_coe, e]
      simp [cj]

/-- Every inversion has the form `z ↦ g (conj z)` with a fractional linear map `g`. -/
lemma mirror_form {C : Set Plane} (hC : GenCircle C) :
    ∃ M, det M ≠ 0 ∧ ∀ z, mirror C z = mob M (bar z) := by
  rcases hC with ⟨a, s, hs, rfl⟩ | ⟨w, t, hw, rfl⟩
  · exact ⟨g a s, g_det_ne a hs, fun z => by rw [mirror_circle a hs]; exact inv_eq a s z⟩
  · have hw' : conj w ≠ 0 := (map_ne_zero _).mpr hw
    refine ⟨⟨-w, 2 * t, 0, conj w⟩, by simp [det, hw], fun z => ?_⟩
    rw [mirror_line hw]
    induction z using OnePoint.rec with
    | infty => rw [bar_infty, mob_infty]; simp
    | coe x =>
      rw [bar_coe, mob_coe, refl_coe]
      simp only [zero_mul, zero_add, ite_eq_right hw', OnePoint.coe_eq_coe]
      have h : (((conj w * x).re : ℝ) : ℂ) = (conj w * x + w * conj x) / 2 := by
        rw [re_eq_add_conj]; simp
      push_cast
      rw [h, normSq_eq_conj_mul_self]
      field_simp; ring

lemma two_mirrors {C D : Set Plane} (hC : GenCircle C) (hD : GenCircle D) :
    ∃ M, det M ≠ 0 ∧ ∀ z, mirror C (mirror D z) = mob M z := by
  obtain ⟨M, hM, e⟩ := mirror_form hC
  obtain ⟨N, hN, e'⟩ := mirror_form hD
  have hN' : det (cj N) ≠ 0 := by rw [det_cj]; exact (map_ne_zero _).mpr hN
  exact ⟨mul M (cj N), by rw [det_mul]; exact mul_ne_zero hM hN',
    fun z => by rw [e, e', bar_mob, bar_bar z, mob_mul M hN']⟩

/-- A generalised circle has more than two finite points. -/
lemma three_points {C : Set Plane} (hC : GenCircle C) : ∃ x y z : ℂ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    (x : Plane) ∈ C ∧ (y : Plane) ∈ C ∧ (z : Plane) ∈ C := by
  rcases hC with ⟨a, s, hs, rfl⟩ | ⟨w, t, hw, rfl⟩
  · have h : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
    refine ⟨a + s, a - s, a + s * I, fun e => ?_, fun e => ?_, fun e => ?_, ?_, ?_, ?_⟩
    · have := congrArg re e; simp at this; linarith
    · have := congrArg re e; simp at this; linarith
    · have := congrArg re e; simp at this; linarith
    all_goals simp [abs_of_pos hs]
  · have hN : normSq w ≠ 0 := (normSq_pos.mpr hw).ne'
    have hN' : (normSq w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hN
    have on (q : ℝ) : (((t / normSq w : ℝ) + q * I) * w : ℂ) ∈
        {x : ℂ | (x : Plane) ∈ line w t} := by
      rw [Set.mem_ofPred_eq, mem_line_coe]
      have : conj w * (((t / normSq w : ℝ) + q * I) * w) = (t : ℂ) + (q * normSq w : ℝ) * I := by
        push_cast; rw [normSq_eq_conj_mul_self] at hN' ⊢; field_simp [(map_ne_zero (starRingEnd ℂ)).mpr hw]
      rw [this]; simp
    have ne {q q' : ℝ} (h : q ≠ q') : (((t / normSq w : ℝ) + q * I) * w : ℂ) ≠
        ((t / normSq w : ℝ) + q' * I) * w := fun e => h (by
      have := mul_right_cancel₀ hw e
      simpa using congrArg im this)
    exact ⟨_, _, _, ne (zero_ne_one), ne (two_ne_zero (α := ℝ)).symm,
      ne (one_lt_two (α := ℝ)).ne, on 0, on 1, on 2⟩

/-- A fractional linear map with more than two fixed points is the identity. -/
lemma three_fixed {M : Mat} (hM : det M ≠ 0) {x y z : ℂ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : mob M x = x) (hy : mob M y = y) (hz : mob M z = z) (u : Plane) : mob M u = u := by
  have eq {x : ℂ} (h : mob M x = x) : M.c * x ^ 2 + (M.d - M.a) * x - M.b = 0 := by
    rw [mob_coe] at h
    split_ifs at h with h0
    · exact absurd h.symm (OnePoint.coe_ne_infty x)
    · rw [OnePoint.coe_eq_coe, div_eq_iff h0] at h; linear_combination -h
  have e1 : M.c * (x + y) + (M.d - M.a) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxy); linear_combination eq hx - eq hy
  have e2 : M.c * (x + z) + (M.d - M.a) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxz); linear_combination eq hx - eq hz
  have hc : M.c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hyz); linear_combination e1 - e2
  have hd : M.d = M.a := by rw [hc] at e1; linear_combination e1
  have hb : M.b = 0 := by have := eq hx; rw [hc, hd] at this; linear_combination -this
  have ha : M.a ≠ 0 := by rintro h; simp [det, h, hb] at hM
  induction u using OnePoint.rec with
  | infty => rw [mob_infty, ite_eq_left hc]
  | coe u => rw [mob_coe, hc, hd, hb]; simp [ha]

/-- Step 1 for one inversion `f = s_C`: the map `h = s_{f(K)} ∘ f ∘ s_K ∘ f⁻¹` is fractional
linear and fixes every point of `f(K)`, so it is the identity. -/
lemma conj_one {C D : Set Plane} (hC : GenCircle C) (hD : GenCircle D) (z : Plane) :
    mirror C (mirror D (mirror C z)) = mirror (mirror C '' D) z := by
  have hCD := mirror_gen hC hD
  obtain ⟨M, hM, e⟩ := two_mirrors hCD hC
  obtain ⟨N, hN, e'⟩ := two_mirrors hD hC
  have h (z : Plane) : mirror (mirror C '' D) (mirror C (mirror D (mirror C z))) =
      mob (mul M N) z := by rw [e, e', mob_mul M hN]
  have fix {y : Plane} (hy : y ∈ mirror C '' D) : mob (mul M N) y = y := by
    rw [← h]
    obtain ⟨x, hx, rfl⟩ := hy
    rw [mirror_invol hC x, mirror_fix hD hx]
    exact mirror_fix hCD ⟨x, hx, rfl⟩
  obtain ⟨x, y, w, h1, h2, h3, hx, hy, hw⟩ := three_points hCD
  have := three_fixed (by rw [det_mul]; exact mul_ne_zero hM hN) h1 h2 h3 (fix hx) (fix hy)
    (fix hw) z
  rw [← h] at this
  rw [← mirror_invol hCD (mirror C _), this]

/-- The products of inversions, as permutations of the extended plane. -/
def products : Submonoid (Equiv.Perm Plane) :=
  Submonoid.closure {f | ∃ C, GenCircle C ∧ (f : Plane → Plane) = mirror C}

/-- Part (a): repeat the step for each factor. -/
lemma conj_product {f : Equiv.Perm Plane} (hf : f ∈ products) :
    ∀ C, GenCircle C → GenCircle (f '' C) ∧ ∀ z, f (mirror C (f⁻¹ z)) = mirror (f '' C) z := by
  induction hf using Submonoid.closure_induction with
  | mem f h =>
    obtain ⟨D, hD, e⟩ := h
    intro C hC
    have e' (z : Plane) : f⁻¹ z = mirror D z := by
      rw [Equiv.Perm.inv_eq_iff_eq, e, mirror_invol hD z]
    rw [e]
    exact ⟨mirror_gen hD hC, fun z => by rw [e', conj_one hD hC]⟩
  | one => intro C hC; simpa using hC
  | mul f g _ _ hf hg =>
    intro C hC
    obtain ⟨g1, g2⟩ := hg C hC
    obtain ⟨f1, f2⟩ := hf _ g1
    have : (f * g : Equiv.Perm Plane) '' C = f '' (g '' C) := by
      rw [Set.image_image]; rfl
    rw [this]
    refine ⟨f1, fun z => ?_⟩
    rw [← f2, ← g2, mul_inv_rev]; rfl

lemma images {f : Equiv.Perm Plane} (hf : f ∈ products) {C : Set Plane} (hC : GenCircle C)
    {z z' : Plane} (h : mirror C z = z') : mirror (f '' C) (f z) = f z' := by
  rw [← (conj_product hf C hC).2, show f⁻¹ (f z) = z from f.symm_apply_apply z, h]

/-! ### Step 2 -/

lemma centre {C : Set Plane} (hC : GenCircle C) (a : ℂ) :
    mirror C ∞ = a ↔ ∃ s, 0 < s ∧ C = circle a s := by
  constructor
  · intro h
    rcases hC with ⟨b, s, hs, rfl⟩ | ⟨w, t, hw, rfl⟩
    · rw [mirror_circle b hs, inv_infty, OnePoint.coe_eq_coe] at h
      exact ⟨s, hs, by rw [h]⟩
    · rw [mirror_line hw, refl_infty] at h
      exact absurd h.symm (OnePoint.coe_ne_infty a)
  · rintro ⟨s, hs, rfl⟩
    rw [mirror_circle a hs, inv_infty]

/-! ### Step 3 -/

/-- The set of part (c), with `∞` added for `t = 1`. -/
def quotient (z z' : ℂ) (t : ℝ) : Set Plane :=
  {q | (∃ x : ℂ, q = x ∧ ‖x - z‖ = t * ‖x - z'‖) ∨ (q = ∞ ∧ t = 1)}

/-- An inversion in a circle as a permutation. -/
def invPerm (c : ℂ) {r : ℝ} (hr : 0 < r) : Equiv.Perm Plane := (inv_involutive c hr).toPerm

lemma invPerm_mem (c : ℂ) {r : ℝ} (hr : 0 < r) : invPerm c hr ∈ products :=
  Submonoid.subset_closure ⟨circle c r, Or.inl ⟨c, r, hr, rfl⟩, (mirror_circle c hr).symm⟩

/-- The points `x` for which `I x` lies on the circle with the radius `t / |z - z'|` around
`I z`. -/
lemma pull {z z' : ℂ} (h : z ≠ z') (t : ℝ) (q : Plane) :
    inv z' 1 q ∈ circle (fin z' 1 z) (t / ‖z - z'‖) ↔ q ∈ quotient z z' t := by
  have hn : 0 < ‖z - z'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  induction q using OnePoint.rec with
  | infty =>
    have : ‖z' - fin z' 1 z‖ = 1 / ‖z - z'‖ := by simp only [fin, sub_add_cancel_left, norm_neg, norm_div, norm_conj]; simp
    rw [inv_infty, mem_circle_coe, this, div_left_inj₀ hn.ne']
    simp [quotient, eq_comm]
  | coe x =>
    have r : (x : Plane) ∈ quotient z z' t ↔ ‖x - z‖ = t * ‖x - z'‖ := by
      simp [quotient, OnePoint.coe_ne_infty]
    rw [r]
    by_cases hx : x = z'
    · subst hx
      rw [inv_centre]
      simp [sub_eq_zero, h.symm]
    · have hxn : 0 < ‖x - z'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
      rw [inv_fin 1 hx, mem_circle_coe, distances 1 hx h, one_pow, one_mul,
        div_eq_div_iff (by positivity) hn.ne']
      constructor
      · intro e; apply mul_right_cancel₀ hn.ne'; linarith
      · intro e; rw [e]; ring

lemma mirror_pair_iff {z z' : ℂ} (h : z ≠ z') (C : Set Plane) :
    (GenCircle C ∧ mirror C z = z') ↔ ∃ t, 0 < t ∧ C = quotient z z' t := by
  have hn : 0 < ‖z - z'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have inj := inv_involutive z' one_pos
  have mem := invPerm_mem z' one_pos
  have ez : inv z' 1 z = (fin z' 1 z : Plane) := inv_fin 1 h
  constructor
  · rintro ⟨hC, e⟩
    -- `I z` and `∞` are mirror images in `I(K)`
    have h1 := images mem hC e
    have hG := (conj_product mem C hC).1
    change mirror (inv z' 1 '' C) (inv z' 1 z) = inv z' 1 z' at h1
    change GenCircle (inv z' 1 '' C) at hG
    rw [inv_centre, ez] at h1
    have h2 : mirror (inv z' 1 '' C) ∞ = (fin z' 1 z : Plane) := by
      rw [← h1, mirror_invol hG]
    obtain ⟨s, hs, e2⟩ := (centre hG _).mp h2
    refine ⟨s * ‖z - z'‖, by positivity, ?_⟩
    ext q
    rw [← pull h, mul_div_cancel_right₀ _ hn.ne', ← e2, inj.injective.mem_set_image]
  · rintro ⟨t, ht, rfl⟩
    set D := circle (fin z' 1 z) (t / ‖z - z'‖) with hD
    have gD : GenCircle D := Or.inl ⟨_, _, div_pos ht hn, rfl⟩
    have e : inv z' 1 '' D = quotient z z' t :=
      image_eq_of_iff inj fun q => by rw [← pull h, inj q]
    have h1 := images mem gD ((centre gD _).mpr ⟨_, div_pos ht hn, rfl⟩)
    have hG := (conj_product mem D gD).1
    change mirror (inv z' 1 '' D) (inv z' 1 ∞) = inv z' 1 (fin z' 1 z : ℂ) at h1
    change GenCircle (inv z' 1 '' D) at hG
    rw [e] at h1 hG
    rw [inv_infty, ← ez, inj z] at h1
    exact ⟨hG, by rw [← h1, mirror_invol hG]⟩

/-- geo.circles.mirror-pairs.proof. `mirror K` is the inversion `s_K`, and `products` is the set of
all products of inversions. -/
theorem mirror_pairs :
    -- `mirror K` is the inversion in `K`
    (∀ K, GenCircle K → ∀ I, InversionIn K I ↔ I = mirror K) ∧
    -- (a)
    (∀ f ∈ products, ∀ K, GenCircle K → GenCircle (f '' K) ∧
      (f : Plane → Plane) ∘ mirror K ∘ (f⁻¹ : Equiv.Perm Plane) = mirror (f '' K) ∧
      ∀ z z', mirror K z = z' → mirror (f '' K) (f z) = f z') ∧
    -- (b)
    (∀ K, GenCircle K → ∀ a : ℂ, mirror K ∞ = a ↔ ∃ s, 0 < s ∧ K = circle a s) ∧
    -- (c)
    ∀ z z' : ℂ, z ≠ z' →
      {K | GenCircle K ∧ mirror K z = z'} = {K | ∃ t, 0 < t ∧ K = quotient z z' t} ∧
      IsLine (quotient z z' 1) ∧ ∀ t, 0 < t → t ≠ 1 → IsCircle (quotient z z' t) := by
  refine ⟨fun K hK I => mirror_unique hK I, fun f hf K hK => ?_, fun K hK a => centre hK a,
    fun z z' h => ⟨Set.ext fun K => mirror_pair_iff h K, ?_, fun t ht h1 => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := conj_product hf K hK
    exact ⟨h1, funext h2, fun z z' => images hf hK⟩
  · have := ((mirror_pair_iff h _).mpr ⟨1, one_pos, rfl⟩).1
    exact (kind this).1.mpr (Or.inr ⟨rfl, rfl⟩)
  · have := ((mirror_pair_iff h _).mpr ⟨t, ht, rfl⟩).1
    refine (kind this).2.mpr ?_
    rintro (⟨x, hx, -⟩ | ⟨-, h2⟩)
    · exact OnePoint.coe_ne_infty x hx.symm
    · exact h1 h2

end Arche.Lessons.Next.N10Circles.MirrorPairs
end
