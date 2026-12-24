import Arche.Lessons.TropicalGeometry.PlaneCurve

open Topology Filter
namespace Arche.Lessons.TropicalGeometry.Balancing
open PlaneCurve

/-- `A_w(d)` for `S = A_w`: the elements of `S` for which `u · d` is as small as possible. -/
noncomputable def dirSet (S : Finset (ℤ × ℤ)) (d : ℝ × ℝ) : Finset (ℤ × ℤ) :=
  S.filter fun u => ∀ v ∈ S, dot (pt u) d ≤ dot (pt v) d

lemma mem_dirSet {S : Finset (ℤ × ℤ)} {d : ℝ × ℝ} {u : ℤ × ℤ} :
    u ∈ dirSet S d ↔ u ∈ S ∧ ∀ v ∈ S, dot (pt u) d ≤ dot (pt v) d := Finset.mem_filter

/-- Step 1: for small `t > 0` the minimum at `w + t d` is attained exactly on `A_w(d)`. -/
lemma near (f : Poly) (w d : ℝ × ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f.minSet (w + t • d) = dirSet (f.minSet w) d := by
  have c : Tendsto (fun t : ℝ => w + t • d) (𝓝[>] 0) (𝓝 w) := by
    have : Continuous fun t : ℝ => w + t • d := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [c.eventually (f.minSet_near w), self_mem_nhdsWithin] with t sub (ht : 0 < t)
  have v1 : ∀ u ∈ f.minSet w, f.val u (w + t • d) = f.eval w + t * dot (pt u) d := by
    intro u hu
    rw [f.val_move u w, f.val_eq hu, add_sub_cancel_left, dot_smul]
  ext u
  rw [mem_dirSet]
  constructor
  · refine fun hu => ⟨sub hu, fun v hv => ?_⟩
    have := (f.mem_minSet.1 hu).2 v (f.minSet_subset w hv)
    rw [v1 u (sub hu), v1 v hv] at this
    exact le_of_mul_le_mul_left (by linarith) ht
  · rintro ⟨hu, m⟩
    obtain ⟨x, hx⟩ := f.minSet_nonempty (w + t • d)
    refine f.mem_minSet.2 ⟨f.minSet_subset w hu, fun v hv => ?_⟩
    refine le_trans ?_ ((f.mem_minSet.1 hx).2 v hv)
    rw [v1 u hu, v1 x (sub hx)]
    have := mul_le_mul_of_nonneg_left (m x (sub hx)) ht.le
    linarith

/-- The quarter turn counterclockwise. -/
def J (d : ℤ × ℤ) : ℤ × ℤ := (-d.2, d.1)

/-- The product of integer vectors. -/
def idot (u v : ℤ × ℤ) : ℤ := u.1 * v.1 + u.2 * v.2

lemma dot_pt (u v : ℤ × ℤ) : dot (pt u) (pt v) = idot u v := by simp [dot, pt, idot]

lemma pt_J (d : ℤ × ℤ) : pt (J d) = (-(pt d).2, (pt d).1) := by simp [pt, J]

lemma mem_dirSet_pt {S : Finset (ℤ × ℤ)} {d u : ℤ × ℤ} :
    u ∈ dirSet S (pt d) ↔ u ∈ S ∧ ∀ v ∈ S, idot u d ≤ idot v d := by
  simp only [mem_dirSet, dot_pt, Int.cast_le]

lemma primitive_J {d : ℤ × ℤ} (h : Primitive d) : Primitive (J d) := by
  simpa [Primitive, len, J, Int.gcd_comm] using h

lemma sq_pos {d : ℤ × ℤ} (h : d ≠ 0) : 0 < idot d d := by
  unfold idot
  by_contra k
  exact h (Prod.ext (by simp only [Prod.fst_zero]; nlinarith [sq_nonneg d.1, sq_nonneg d.2])
    (by simp only [Prod.snd_zero]; nlinarith [sq_nonneg d.1, sq_nonneg d.2]))

lemma idot_eq_on {S : Finset (ℤ × ℤ)} {d u v : ℤ × ℤ} (hu : u ∈ dirSet S (pt d))
    (hv : v ∈ dirSet S (pt d)) : idot u d = idot v d := by
  rw [mem_dirSet_pt] at hu hv
  exact le_antisymm (hu.2 v hv.1) (hv.2 u hu.1)

lemma parallel {d s : ℤ × ℤ} (h : Primitive d) (e : idot s d = 0) : ∃ l : ℤ, s = l • J d :=
  (primitive_J h).multiple (by simp only [J, idot] at *; linear_combination -e)

/-- What Step 2 says about a direction `d`: `x` and `y` are the points `u⁻` and `u⁺`. -/
structure Jump (S : Finset (ℤ × ℤ)) (d x y : ℤ × ℤ) : Prop where
  ends : Ends (dirSet S (pt d)) x y
  low : ∀ v ∈ dirSet S (pt d), v ≠ x → idot x (J d) < idot v (J d)
  high : ∀ v ∈ dirSet S (pt d), v ≠ y → idot v (J d) < idot y (J d)
  diff : y - x = (len (diff (dirSet S (pt d))) : ℤ) • J d

/-- Step 2, the ends of `A_w(d)` and the jump `u⁺ - u⁻ = ω J d`. -/
lemma jump {S : Finset (ℤ × ℤ)} {d : ℤ × ℤ} (hd : Primitive d)
    (h2 : 2 ≤ (dirSet S (pt d)).card) : ∃ x y, Jump S d x y := by
  obtain ⟨u₀, h₀⟩ := Finset.card_pos.1 (by omega : 0 < (dirSet S (pt d)).card)
  have d0 : pt d ≠ 0 := fun e => hd.ne_zero (pt_inj (by rw [e]; ext <;> simp [pt]))
  obtain ⟨x, y, e, m⟩ := ends_of_perp h2 d0 (c := idot u₀ d) fun u hu => by
    rw [dot_pt, idot_eq_on hu h₀]
  simp only [← pt_J, dot_pt, Int.cast_le] at m
  have sep : ∀ u ∈ dirSet S (pt d), ∀ v ∈ dirSet S (pt d), idot u (J d) = idot v (J d) → u = v := by
    intro u hu v hv k
    obtain ⟨l, hl⟩ := parallel (s := u - v) hd (by
      have := idot_eq_on hu hv; simp only [idot, Prod.fst_sub, Prod.snd_sub] at *; linarith)
    have q : l * idot (J d) (J d) = 0 := by
      have a := congrArg (idot · (J d)) hl
      simp only [idot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
      linarith
    rcases mul_eq_zero.1 q with q | q
    · rw [q, zero_smul] at hl; exact sub_eq_zero.1 hl
    · exact absurd q (sq_pos (primitive_J hd).ne_zero).ne'
  refine ⟨x, y, e, fun v hv n => lt_of_le_of_ne (m v hv).1 fun k => n (sep v hv x e.1 k.symm),
    fun v hv n => lt_of_le_of_ne (m v hv).2 fun k => n (sep v hv y e.2.1 k), ?_⟩
  obtain ⟨l, hl⟩ := parallel (s := y - x) hd (by
    have := idot_eq_on e.1 e.2.1; simp only [idot, Prod.fst_sub, Prod.snd_sub] at *; linarith)
  have pos : 0 ≤ l := by
    have a := congrArg (idot · (J d)) hl
    have b := (m x e.1).2
    have c := sq_pos (primitive_J hd).ne_zero
    by_contra n
    have := mul_neg_of_neg_of_pos (not_le.1 n) c
    simp only [idot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    linarith
  rw [e.len, ← len_neg, neg_sub, hl, len_smul (primitive_J hd), Int.natAbs_of_nonneg pos]

/-- Step 2, the sign of `ε` decides which end is taken. -/
lemma jump_near {S : Finset (ℤ × ℤ)} {d x y : ℤ × ℤ} (h : Jump S d x y) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), dirSet S (pt d + ε • pt (J d)) = {x}) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), dirSet S (pt d - ε • pt (J d)) = {y} := by
  let g : Poly := ⟨S, ⟨x, (mem_dirSet.1 h.ends.1).1⟩, fun u => dot (pt u) (pt d)⟩
  have g0 : g.minSet 0 = dirSet S (pt d) := by
    ext u; rw [g.mem_minSet, mem_dirSet]; simp [g, Poly.val, dot]
  have g1 : ∀ e : ℝ × ℝ, g.minSet (0 + e) = dirSet S (pt d + e) := by
    intro e; ext u; rw [g.mem_minSet, mem_dirSet]; simp only [g, Poly.val, zero_add, dot_add]
  constructor
  · filter_upwards [near g 0 (pt (J d))] with ε e
    rw [← g1, e, g0]
    ext u
    rw [mem_dirSet_pt, Finset.mem_singleton]
    constructor
    · rintro ⟨hu, m⟩
      by_contra n
      exact absurd (m x h.ends.1) (not_le.2 (h.low u hu n))
    · rintro rfl
      refine ⟨h.ends.1, fun v hv => ?_⟩
      by_cases n : v = u
      · rw [n]
      · exact (h.low v hv n).le
  · filter_upwards [near g 0 (-pt (J d))] with ε e
    rw [sub_eq_add_neg, ← smul_neg, ← g1, e, g0]
    have neg : ∀ u, dot (pt u) (-pt (J d)) = -(idot u (J d) : ℝ) := by
      intro u; rw [← dot_pt]; simp [dot]; ring
    ext u
    rw [mem_dirSet, Finset.mem_singleton]
    simp only [neg, neg_le_neg_iff, Int.cast_le]
    constructor
    · rintro ⟨hu, m⟩
      by_contra n
      exact absurd (m y h.ends.2.1) (not_le.2 (h.high u hu n))
    · rintro rfl
      refine ⟨h.ends.2.1, fun v hv => ?_⟩
      by_cases n : v = u
      · rw [n]
      · exact (h.high v hv n).le

/-- The determinant that compares two directions. -/
def cross (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - x.2 * y.1

/-- Vectors in a half-plane, open on one side: with respect to `d` the angle is in `(-90°, 90°]`. -/
def Half (d x : ℤ × ℤ) : Prop := 0 ≤ idot x d ∧ (idot x d = 0 → 0 < idot x (J d))

lemma cross_eq (d x y : ℤ × ℤ) :
    idot d d * cross x y = idot x d * idot y (J d) - idot x (J d) * idot y d := by
  simp only [idot, cross, J]; ring

/-- In a half-plane the comparison by the determinant is transitive. -/
lemma cross_trans {d x y z : ℤ × ℤ} (hd : d ≠ 0) (hx : Half d x) (hy : Half d y) (hz : Half d z)
    (h1 : 0 ≤ cross x y) (h2 : 0 ≤ cross y z) : 0 ≤ cross x z := by
  have p := sq_pos hd
  have i : idot y d * cross x z = idot x d * cross y z + idot z d * cross x y := by
    simp only [idot, cross]; ring
  rcases hy.1.lt_or_eq with k | k
  · have : 0 ≤ idot y d * cross x z := by
      rw [i]; exact add_nonneg (mul_nonneg hx.1 h2) (mul_nonneg hz.1 h1)
    exact nonneg_of_mul_nonneg_right this k
  · have b := hy.2 k.symm
    have e := cross_eq d y z
    rw [← k, zero_mul, zero_sub] at e
    have z0 : idot z d = 0 := by
      have a : 0 ≤ -(idot y (J d) * idot z d) := e ▸ mul_nonneg p.le h2
      have := mul_nonneg b.le hz.1
      have : idot y (J d) * idot z d = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left b.ne'
    have e := cross_eq d x z
    rw [z0, mul_zero, sub_zero] at e
    exact nonneg_of_mul_nonneg_right (e ▸ mul_nonneg hx.1 (hz.2 z0).le) p

/-- The first vector that is met if one turns counterclockwise. -/
lemma first {d : ℤ × ℤ} (hd : d ≠ 0) (T : Finset (ℤ × ℤ)) (ne : T.Nonempty)
    (h : ∀ x ∈ T, Half d x) : ∃ x ∈ T, ∀ y ∈ T, 0 ≤ cross x y := by
  classical
  induction ne using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, by simp [cross, mul_comm]⟩
  | cons a s ha ne ih =>
    obtain ⟨x, hx, m⟩ := ih fun x hx => h x (Finset.mem_cons_of_mem hx)
    have xx : ∀ x, cross x x = 0 := fun x => by simp [cross, mul_comm]
    have ax : cross a x = -cross x a := by simp only [cross]; ring
    by_cases k : 0 ≤ cross x a
    · refine ⟨x, Finset.mem_cons_of_mem hx, fun y hy => ?_⟩
      rcases Finset.mem_cons.1 hy with rfl | hy
      · exact k
      · exact m y hy
    · refine ⟨a, Finset.mem_cons_self _ _, fun y hy => ?_⟩
      rcases Finset.mem_cons.1 hy with rfl | hy
      · exact (xx _).ge
      · exact cross_trans hd (h a (Finset.mem_cons_self _ _)) (h x (Finset.mem_cons_of_mem hx))
          (h y (Finset.mem_cons_of_mem hy)) (by omega) (m y hy)

/-- Two parallel vectors of the half-plane do not point in opposite directions. -/
lemma half_pos {a b a' b' : ℤ} (hy : 0 ≤ a ∧ (a = 0 → 0 < b)) (h0 : 0 ≤ a' ∧ (a' = 0 → 0 < b'))
    (c : 0 = a' * b - b' * a) (neg : a * a' + b * b' < 0) : False := by
  obtain ⟨p, p'⟩ := hy
  obtain ⟨r, r'⟩ := h0
  rcases r.lt_or_eq with k | k
  · have : 0 ≤ (a * a' + b * b') * a' := by
      have : (a * a' + b * b') * a' = a * (a' ^ 2 + b' ^ 2) := by linear_combination -b' * c
      rw [this]; positivity
    exact absurd (nonneg_of_mul_nonneg_left this k) (not_le.2 neg)
  · have b0 := r' k.symm
    rw [← k, zero_mul, zero_sub] at c
    have a0 : a = 0 := (mul_eq_zero.1 (neg_eq_zero.1 c.symm)).resolve_left b0.ne'
    have := mul_pos (p' a0) b0
    rw [a0] at neg; linarith

/-- Step 3, the next edge: if one turns counterclockwise from `d`, then `u⁻` stays the only
minimising exponent up to the next direction `d'` of the list, and there it is `u⁺`. -/
lemma next {S : Finset (ℤ × ℤ)} {d x y : ℤ × ℤ} (hd : Primitive d) (h : Jump S d x y) :
    ∃ d', Primitive d' ∧ 2 ≤ (dirSet S (pt d')).card ∧ ∀ x' y', Jump S d' x' y' → y' = x := by
  classical
  obtain ⟨hxS, hxm⟩ := mem_dirSet_pt.1 h.ends.1
  have lin : ∀ a b c : ℤ × ℤ, idot (a - b) c = idot a c - idot b c := by
    intro a b c; simp only [idot, Prod.fst_sub, Prod.snd_sub]; ring
  have half : ∀ v ∈ S, v ≠ x → Half d (v - x) := by
    intro v hv n
    refine ⟨by rw [lin]; linarith [hxm v hv], fun e => ?_⟩
    rw [lin] at e ⊢
    have : v ∈ dirSet S (pt d) := mem_dirSet_pt.2 ⟨hv, fun z hz => by linarith [hxm z hz]⟩
    linarith [h.low v this n]
  obtain ⟨q, hq, m⟩ := first hd.ne_zero ((S.erase x).image (· - x))
    (((Finset.nonempty_of_ne_empty fun e => by
      have : y ∈ S.erase x := Finset.mem_erase.2 ⟨h.ends.2.2.1.symm, (mem_dirSet.1 h.ends.2.1).1⟩
      simp [e] at this) : (S.erase x).Nonempty).image _) (by
      intro z hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
      exact half v (Finset.mem_erase.1 hv).2 (Finset.mem_erase.1 hv).1)
  obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨n₀, hv₀⟩ := Finset.mem_erase.1 hv₀
  have m : ∀ v ∈ S, 0 ≤ cross (v₀ - x) (v - x) := by
    intro v hv
    by_cases n : v = x
    · simp [n, cross]
    · exact m _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨n, hv⟩))
  have J0 : J (v₀ - x) ≠ 0 := by
    intro e
    simp only [J, Prod.mk_eq_zero, neg_eq_zero] at e
    exact n₀ (sub_eq_zero.1 (Prod.ext e.2 e.1))
  obtain ⟨d', pd, ed⟩ := exists_primitive J0
  have l0 : (0 : ℤ) < len (J (v₀ - x)) := by exact_mod_cast len_pos J0
  set l : ℤ := (len (J (v₀ - x)) : ℤ)
  have e1 : -(v₀ - x).2 = l * d'.1 := congrArg Prod.fst ed
  have e2 : (v₀ - x).1 = l * d'.2 := congrArg Prod.snd ed
  have turn : ∀ v, l * idot (v - x) d' = cross (v₀ - x) (v - x) := by
    intro v; simp only [idot, cross]; linear_combination -(v - x).1 * e1 - (v - x).2 * e2
  have turn' : ∀ v, l * idot (v - x) (J d') = -idot (v - x) (v₀ - x) := by
    intro v; simp only [idot, J]; linear_combination (v - x).1 * e2 - (v - x).2 * e1
  have xin : x ∈ dirSet S (pt d') := mem_dirSet_pt.2 ⟨hxS, fun v hv => by
    have := nonneg_of_mul_nonneg_right ((turn v).symm ▸ m v hv) l0
    rw [lin] at this; linarith⟩
  have vin : v₀ ∈ dirSet S (pt d') := mem_dirSet_pt.2 ⟨hv₀, fun v hv => by
    have a := turn v₀
    have : cross (v₀ - x) (v₀ - x) = 0 := by simp [cross, mul_comm]
    rw [this] at a
    have a := (mul_eq_zero.1 a).resolve_left l0.ne'
    have := (mem_dirSet_pt.1 xin).2 v hv
    rw [lin] at a; linarith⟩
  refine ⟨d', pd, Finset.one_lt_card.2 ⟨x, xin, v₀, vin, n₀.symm⟩, fun x' y' h' => ?_⟩
  by_contra n
  have up := h'.high x xin (Ne.symm n)
  have yS := (mem_dirSet_pt.1 h'.ends.2.1).1
  have c0 : cross (v₀ - x) (y' - x) = 0 := by
    rw [← turn, lin, idot_eq_on h'.ends.2.1 xin, sub_self, mul_zero]
  have hy := half y' yS n
  have h0 := half v₀ hv₀ n₀
  have c1 := cross_eq d (v₀ - x) (y' - x)
  rw [c0, mul_zero] at c1
  have nn : idot d d * idot (y' - x) (v₀ - x) = idot (y' - x) d * idot (v₀ - x) d +
      idot (y' - x) (J d) * idot (v₀ - x) (J d) := by simp only [idot, J]; ring
  have t1 := turn' y'
  rw [lin] at t1
  have neg : idot (y' - x) (v₀ - x) < 0 := by
    have := mul_pos l0 (sub_pos.2 up); linarith
  have neg := mul_neg_of_pos_of_neg (sq_pos hd.ne_zero) neg
  rw [nn] at neg
  exact half_pos hy h0 c1 neg

/-- Different directions of the list have different ends `u⁻`. -/
lemma low_inj {S : Finset (ℤ × ℤ)} {d d' x y y' : ℤ × ℤ} (hd : Primitive d) (hd' : Primitive d')
    (h : Jump S d x y) (h' : Jump S d' x y') : d = d' := by
  obtain ⟨hx, m⟩ := mem_dirSet_pt.1 h.ends.1
  obtain ⟨-, m'⟩ := mem_dirSet_pt.1 h'.ends.1
  have a := m' y (mem_dirSet_pt.1 h.ends.2.1).1
  have b := m y' (mem_dirSet_pt.1 h'.ends.2.1).1
  have p := h.diff
  have p' := h'.diff
  have l0 : (0 : ℤ) < len (PlaneCurve.diff (dirSet S (pt d))) := by
    rw [h.ends.len]; exact_mod_cast len_pos (sub_ne_zero.2 h.ends.2.2.1)
  have l0' : (0 : ℤ) < len (PlaneCurve.diff (dirSet S (pt d'))) := by
    rw [h'.ends.len]; exact_mod_cast len_pos (sub_ne_zero.2 h'.ends.2.2.1)
  generalize (len (PlaneCurve.diff (dirSet S (pt d))) : ℤ) = l at p l0
  generalize (len (PlaneCurve.diff (dirSet S (pt d'))) : ℤ) = l' at p' l0'
  have p1 : y.1 - x.1 = l * -d.2 := congrArg Prod.fst p
  have p2 : y.2 - x.2 = l * d.1 := congrArg Prod.snd p
  have p1' : y'.1 - x.1 = l' * -d'.2 := congrArg Prod.fst p'
  have p2' : y'.2 - x.2 = l' * d'.1 := congrArg Prod.snd p'
  have c1 : 0 ≤ l * (d.1 * d'.2 - d.2 * d'.1) := by
    have : l * (d.1 * d'.2 - d.2 * d'.1) = idot y d' - idot x d' := by
      simp only [idot]; linear_combination -d'.1 * p1 - d'.2 * p2
    linarith
  have c2 : 0 ≤ l' * (d'.1 * d.2 - d'.2 * d.1) := by
    have : l' * (d'.1 * d.2 - d'.2 * d.1) = idot y' d - idot x d := by
      simp only [idot]; linear_combination -d.1 * p1' - d.2 * p2'
    linarith
  have c1 := nonneg_of_mul_nonneg_right c1 l0
  have c2 := nonneg_of_mul_nonneg_right c2 l0'
  obtain ⟨k, rfl⟩ := hd.multiple (s := d') (by linarith)
  have hk : k.natAbs = 1 := by rw [← len_smul hd]; exact hd'
  rcases Int.natAbs_eq_iff.1 hk with rfl | rfl
  · simp
  · exfalso
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    have q : idot y' d = idot x d := by
      simp only [idot]; push_cast at p1' p2'; linear_combination d.1 * p1' + d.2 * p2'
    have yin : y' ∈ dirSet S (pt d) := mem_dirSet_pt.2
      ⟨(mem_dirSet_pt.1 h'.ends.2.1).1, fun v hv => by rw [q]; exact m v hv⟩
    have lt := h.low y' yin h'.ends.2.2.1.symm
    have : idot y' (J d) - idot x (J d) = -(l' * idot d d) := by
      simp only [idot, J]; push_cast at p1' p2'; linear_combination -d.2 * p1' + d.1 * p2'
    have := mul_pos l0' (sq_pos hd.ne_zero)
    linarith

lemma dirSet_smul (S : Finset (ℤ × ℤ)) (d : ℝ × ℝ) {t : ℝ} (ht : 0 < t) :
    dirSet S (t • d) = dirSet S d := by
  ext u
  simp only [mem_dirSet, dot_smul, mul_le_mul_iff_right₀ ht]

/-- Step 1: the finite list of the primitive directions. -/
lemma directions (S : Finset (ℤ × ℤ)) : ∃ D : Finset (ℤ × ℤ),
    (∀ d, d ∈ D ↔ Primitive d ∧ 2 ≤ (dirSet S (pt d)).card) ∧
    ∀ d : ℝ × ℝ, d ≠ 0 →
      (2 ≤ (dirSet S d).card ↔ ∃ d₀ ∈ D, ∃ t : ℝ, 0 < t ∧ d = t • pt d₀) := by
  classical
  choose! prim hp using fun s (h : s ≠ (0 : ℤ × ℤ)) => exists_primitive h
  let D := (S.offDiag.image fun p => prim (J (p.1 - p.2))).filter
    fun d => Primitive d ∧ 2 ≤ (dirSet S (pt d)).card
  have J0 : ∀ u v : ℤ × ℤ, u ≠ v → J (u - v) ≠ 0 := by
    intro u v n e
    simp only [J, Prod.mk_eq_zero, neg_eq_zero] at e
    exact n (sub_eq_zero.1 (Prod.ext e.2 e.1))
  -- the direction is a positive multiple of a vector of the list
  have gen : ∀ d : ℝ × ℝ, d ≠ 0 → 2 ≤ (dirSet S d).card →
      ∃ d₀ ∈ D, ∃ t : ℝ, 0 < t ∧ d = t • pt d₀ := by
    intro d hd h2
    have pos : ∀ u ∈ dirSet S d, ∀ v ∈ dirSet S d, u ≠ v → ∀ r : ℝ, 0 < r →
        d = r • pt (J (u - v)) → ∃ d₀ ∈ D, ∃ t : ℝ, 0 < t ∧ d = t • pt d₀ := by
      intro u hu v hv n r hr e
      obtain ⟨a, b⟩ := hp _ (J0 u v n)
      have l0 := len_pos (J0 u v n)
      have e' : d = (r * len (J (u - v))) • pt (prim (J (u - v))) := by
        rw [e]; conv_lhs => rw [b]
        ext <;> simp [pt, mul_assoc]
      have t0 : 0 < r * (len (J (u - v)) : ℝ) := mul_pos hr (by exact_mod_cast l0)
      refine ⟨_, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(u, v), Finset.mem_offDiag.2
        ⟨(mem_dirSet.1 hu).1, (mem_dirSet.1 hv).1, n⟩, rfl⟩, a, ?_⟩, _, t0, e'⟩
      rw [e', dirSet_smul _ _ t0] at h2; exact h2
    obtain ⟨u, hu, v, hv, n⟩ := Finset.one_lt_card.1 h2
    have hu' := mem_dirSet.1 hu
    have hv' := mem_dirSet.1 hv
    have o : dot d (pt (u - v)) = 0 := by
      have := le_antisymm (hu'.2 v hv'.1) (hv'.2 u hu'.1)
      rw [pt_sub, dot_sub]; simp only [dot] at *; linarith
    obtain ⟨r, hr⟩ := exists_perp (fun e => n (sub_eq_zero.1 (pt_inj (by
      rw [e]; ext <;> simp [pt])))) o
    rw [← pt_J] at hr
    rcases lt_trichotomy r 0 with k | k | k
    · refine pos v hv u hu n.symm (-r) (neg_pos.2 k) ?_
      rw [hr]; ext <;> simp [pt, J] <;> ring
    · exact absurd (by rw [hr, k, zero_smul]) hd
    · exact pos u hu v hv n r k hr
  refine ⟨D, fun d => ⟨fun h => (Finset.mem_filter.1 h).2, fun ⟨h, h2⟩ => ?_⟩, fun d hd =>
    ⟨gen d hd, ?_⟩⟩
  · obtain ⟨d₀, h₀, t, ht, e⟩ := gen (pt d) (fun e => h.ne_zero (pt_inj (by
      rw [e]; ext <;> simp [pt]))) h2
    have p₀ := (Finset.mem_filter.1 h₀).2.1
    have e1 : (d.1 : ℝ) = t * d₀.1 := congrArg Prod.fst e
    have e2 : (d.2 : ℝ) = t * d₀.2 := congrArg Prod.snd e
    obtain ⟨l, hl⟩ := p₀.multiple (s := d) (by
      have : (d₀.1 : ℝ) * d.2 = d₀.2 * d.1 := by rw [e1, e2]; ring
      exact_mod_cast this)
    have hk : l.natAbs = 1 := by rw [← len_smul p₀, ← hl]; exact h
    rcases Int.natAbs_eq_iff.1 hk with rfl | rfl
    · simp only [Nat.cast_one, one_smul] at hl; rw [hl]; exact h₀
    · exfalso
      have a : d.1 = -d₀.1 := by rw [hl]; simp
      have b : d.2 = -d₀.2 := by rw [hl]; simp
      rw [a, Int.cast_neg] at e1; rw [b, Int.cast_neg] at e2
      apply p₀.ne_zero
      have t1 : (t + 1) ≠ 0 := by linarith
      refine Prod.ext ?_ ?_
      · have : (d₀.1 : ℝ) = 0 := (mul_eq_zero.1 (by linarith : (t + 1) * (d₀.1 : ℝ) = 0)).resolve_left t1
        exact_mod_cast this
      · have : (d₀.2 : ℝ) = 0 := (mul_eq_zero.1 (by linarith : (t + 1) * (d₀.2 : ℝ) = 0)).resolve_left t1
        exact_mod_cast this
  · rintro ⟨d₀, h₀, t, ht, rfl⟩
    rw [dirSet_smul _ _ ht]; exact (Finset.mem_filter.1 h₀).2.2

/-- Step 3: the sum of all jumps is zero, because the passage to the next direction permutes the
list. -/
lemma sum_zero (S D : Finset (ℤ × ℤ))
    (hD : ∀ d, d ∈ D ↔ Primitive d ∧ 2 ≤ (dirSet S (pt d)).card) :
    ∑ d ∈ D, (len (diff (dirSet S (pt d))) : ℤ) • d = 0 := by
  have ex : ∀ d, d ∈ D → ∃ x y, Jump S d x y := fun d h => jump ((hD d).1 h).1 ((hD d).1 h).2
  choose! low high J' using ex
  have nx : ∀ d, d ∈ D → ∃ d', d' ∈ D ∧ high d' = low d := by
    intro d h
    obtain ⟨d', a, b, c⟩ := next ((hD d).1 h).1 (J' d h)
    have m := (hD d').2 ⟨a, b⟩
    exact ⟨d', m, c _ _ (J' d' m)⟩
  choose! nxt nm ne using nx
  have inj : Set.InjOn nxt D := by
    intro d h d' h' e
    have l : low d = low d' := by rw [← ne d h, ← ne d' h', e]
    exact low_inj ((hD d).1 h).1 ((hD d').1 h').1 (J' d h) (l ▸ J' d' h')
  have surj : Set.SurjOn nxt D D := Finset.surjOn_of_injOn_of_card_le nxt nm inj le_rfl
  have tele : ∑ d ∈ D, low d = ∑ d ∈ D, high d :=
    Finset.sum_nbij nxt nm inj surj fun d h => (ne d h).symm
  have s0 : ∑ d ∈ D, (len (diff (dirSet S (pt d))) : ℤ) • J d = 0 := by
    rw [← sub_eq_zero.2 tele.symm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d h => (J' d h).diff.symm
  -- apply the inverse of the quarter turn
  have a := congrArg Prod.fst s0
  have b := congrArg Prod.snd s0
  simp only [Prod.fst_sum, Prod.snd_sum, J, Prod.smul_fst, Prod.smul_snd, smul_neg,
    Finset.sum_neg_distrib, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at a b
  exact Prod.ext (by simpa [Prod.fst_sum] using b) (by simpa [Prod.snd_sum] using a)

/-- geo.tropical.balancing.proof. The list `D` holds the primitive vectors `d₁, …, d_m`. -/
theorem balancing (f : Poly) {w : ℝ × ℝ} (_hw : w ∈ f.curve) :
    (∀ d : ℝ × ℝ, d ≠ 0 →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), f.minSet (w + t • d) = dirSet (f.minSet w) d) ∧
      ((∀ᶠ t in 𝓝[>] (0 : ℝ), w + t • d ∈ f.curve) ↔ 2 ≤ (dirSet (f.minSet w) d).card)) ∧
    ∃ D : Finset (ℤ × ℤ), (∀ d ∈ D, Primitive d) ∧
      (∀ d : ℝ × ℝ, d ≠ 0 → (2 ≤ (dirSet (f.minSet w) d).card ↔
        ∃ d₀ ∈ D, ∃ t : ℝ, 0 < t ∧ d = t • pt d₀)) ∧
      (∀ d ∈ D, (∃ u u', Ends (dirSet (f.minSet w) (pt d)) u u' ∧
          len (diff (dirSet (f.minSet w) (pt d))) = len (u - u')) ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), w + t • pt d ∈ f.curve ∧ ¬ f.IsVertex (w + t • pt d) ∧
          f.weight (w + t • pt d) = len (diff (dirSet (f.minSet w) (pt d)))) ∧
      ∑ d ∈ D, (len (diff (dirSet (f.minSet w) (pt d))) : ℤ) • d = 0 := by
  constructor
  · intro d _
    refine ⟨near f w d, fun h => ?_, fun h => ?_⟩
    · obtain ⟨t, a, b⟩ := (h.and (near f w d)).exists
      rw [← b]; exact a
    · filter_upwards [near f w d] with t e
      change 2 ≤ _
      rw [e]; exact h
  · obtain ⟨D, hD, k⟩ := directions (f.minSet w)
    refine ⟨D, fun d h => ((hD d).1 h).1, k, fun d h => ?_, sum_zero _ D hD⟩
    obtain ⟨p, h2⟩ := (hD d).1 h
    obtain ⟨x, y, j⟩ := jump p h2
    refine ⟨⟨x, y, j.ends, j.ends.len⟩, ?_⟩
    filter_upwards [near f w (pt d)] with t e
    refine ⟨by change 2 ≤ _; rw [e]; exact h2, fun v => v.2 ?_, by rw [Poly.weight, e]⟩
    rw [Poly.cell, e]; exact j.ends.collinear

end Arche.Lessons.TropicalGeometry.Balancing
