import Arche.Lessons.GeoPlane.Icosahedron
import Mathlib.Analysis.Convex.Combination

/-! The regular icosahedron in the tiling of the sphere by the triangles with the angles `π/2`,
`π/3`, `π/5` (x.geo.tilings.corners.solution). -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Corners
open Set Metric Real Reflect SphereTriangle PoincareSphere Icosahedron
open scoped RealInnerProductSpace

variable {A : Fin 3 → E3} (T : PoincareSphere.Corners A) (ang : ∀ k, angle (A k) (A (k+1)) (A (k+2)) = π / N k)

/-- The points of the first kind on the plane that belongs to `q`. -/
def face (q : S) : Set S := {x ∈ V T ang 2 | ⟪(x : E3), (q : E3)⟫ = top A}

lemma stab1 (u : S ≃ᵢ S) : u ∈ (D T ang).at 0 2 ↔ u ∈ (D T ang).group ∧ u (pt T 1) = pt T 1 :=
  (D T ang).at_stab (i := 0) (j := 2) (l := 1) (by decide) (P := pt T 1) (zeros T).1.1 (zeros T).2.2.2 (pos T 1) u

lemma stab2 (u : S ≃ᵢ S) : u ∈ (D T ang).at 0 1 ↔ u ∈ (D T ang).group ∧ u (pt T 2) = pt T 2 :=
  (D T ang).at_stab (i := 0) (j := 1) (l := 2) (by decide) (P := pt T 2) (zeros T).1.2 (zeros T).2.1.1 (pos T 2) u

/-- The product of an image of `A 2` with an image of `A 1`. -/
lemma shift {g h : S ≃ᵢ S} (hh : h ∈ (D T ang).group) :
    ⟪(g (pt T 2) : E3), (h (pt T 1) : E3)⟫ = ⟪((h⁻¹ * g) (pt T 2) : E3), A 1⟫ := by
  have k := inner_map T ang hh ((h⁻¹ * g) (pt T 2)) (pt T 1)
  rw [show h ((h⁻¹ * g) (pt T 2)) = g (pt T 2) from h.apply_symm_apply _] at k
  exact k

/-- All points of the first kind lie on one side of the plane of a face. -/
lemma below {x q : S} (hx : x ∈ V T ang 2) (hq : q ∈ V T ang 1) : ⟪(x : E3), (q : E3)⟫ ≤ top A := by
  obtain ⟨g, hg, rfl⟩ := hx
  obtain ⟨h, hh, rfl⟩ := hq
  rw [shift T ang hh]
  exact (nearest T ang (mul_mem (inv_mem hh) hg)).1

lemma face_eq {h : S ≃ᵢ S} (hh : h ∈ (D T ang).group) : face T ang (h (pt T 1)) =
    h '' ((fun u : S ≃ᵢ S => u (pt T 2)) '' ((D T ang).at 0 2 : Set (S ≃ᵢ S))) := by
  ext x
  constructor
  · rintro ⟨⟨g, hg, rfl⟩, e⟩
    rw [shift T ang hh] at e
    obtain ⟨u, hu, k⟩ := (nearest T ang (mul_mem (inv_mem hh) hg)).2.mp e
    exact ⟨_, ⟨u, hu, rfl⟩, by change h (u (pt T 2)) = _; rw [← k]; exact h.apply_symm_apply _⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have ug := ((stab1 T ang u).mp hu).1
    refine ⟨⟨h * u, mul_mem hh ug, rfl⟩, ?_⟩
    change ⟪((h * u) (pt T 2) : E3), _⟫ = _
    rw [shift T ang hh, inv_mul_cancel_left]
    exact (nearest T ang ug).2.mpr ⟨u, hu, rfl⟩

lemma face_card {q : S} (hq : q ∈ V T ang 1) : (face T ang q).ncard = 3 := by
  obtain ⟨h, hh, rfl⟩ := hq
  rw [face_eq T ang hh, ncard_image_of_injective _ h.injective]
  exact ((D T ang).ring (by decide : (0 : Fin 3) ≠ 2) (Q := pt T 2) (zeros T).1.2 (pos T 2)).2.2

/-- The three points around `A 1`. -/
def p (k : Fin 3) : S := (((D T ang).s 2 * (D T ang).s 0)^(k:ℕ) : S ≃ᵢ S) (pt T 2)

lemma around : (fun u : S ≃ᵢ S => u (pt T 2)) '' ((D T ang).at 0 2 : Set (S ≃ᵢ S)) = range (p T ang) :=
  ((D T ang).ring (by decide : (0 : Fin 3) ≠ 2) (Q := pt T 2) (zeros T).1.2 (pos T 2)).1

lemma rot_mem : (D T ang).s 2 * (D T ang).s 0 ∈ (D T ang).at 0 2 :=
  mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

lemma rot3 : ((D T ang).s 2 * (D T ang).s 0)^3 = 1 := (D T ang).rel 2 0

lemma fix0 : (D T ang).s 0 (pt T 2) = pt T 2 := (D T ang).fix _ _ (zeros T).1.2

/-- Any two corners of a face are joined. -/
lemma face_joined {q x y : S} (hq : q ∈ V T ang 1) (hx : x ∈ face T ang q) (hy : y ∈ face T ang q) (ne : x ≠ y) :
    Joined T ang x y := by
  obtain ⟨h, hh, rfl⟩ := hq
  rw [face_eq T ang hh, around] at hx hy
  obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hx
  obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := hy
  set r := (D T ang).s 2 * (D T ang).s 0 with hr
  have rg : ∀ n : ℕ, h * r^n ∈ (D T ang).group := fun n =>
    mul_mem hh (pow_mem (((stab1 T ang _).mp (rot_mem T ang)).1) n)
  have s0 : (D T ang).s 0 ∈ (D T ang).group := Subgroup.subset_closure ⟨0, rfl⟩
  have r1 : r (pt T 2) = next T ang := by
    change (D T ang).s 2 ((D T ang).s 0 (pt T 2)) = _
    rw [fix0]; rfl
  have r2 : (r^2) (pt T 2) = (D T ang).s 0 (next T ang) := by
    have s00 : (D T ang).s 0 * (D T ang).s 0 = 1 := IsometryEquiv.ext fun x => (D T ang).invol 0 x
    have s22 : (D T ang).s 2 * (D T ang).s 2 = 1 := IsometryEquiv.ext fun x => (D T ang).invol 2 x
    have e : r^2 = (D T ang).s 0 * (D T ang).s 2 := by
      have k : (D T ang).s 0 * (D T ang).s 2 * r = 1 := by
        rw [hr, mul_assoc, ← mul_assoc ((D T ang).s 2), s22, one_mul, s00]
      calc r^2 = ((D T ang).s 0 * (D T ang).s 2 * r) * r^2 := by rw [k, one_mul]
        _ = (D T ang).s 0 * (D T ang).s 2 * r^3 := by rw [mul_assoc, ← pow_succ']
        _ = _ := by rw [rot3 T ang, mul_one]
    rw [e]; rfl
  -- one step forward and one step back
  have fwd : ∀ n : ℕ, Joined T ang (h ((r^n) (pt T 2))) (h ((r^(n+1)) (pt T 2))) := fun n =>
    (joined_iff T ang _ _).mpr ⟨h * r^n, rg n, rfl, by
      change _ = h ((r^n) (next T ang)); rw [← r1, pow_succ]; rfl⟩
  have bwd : ∀ n : ℕ, Joined T ang (h ((r^n) (pt T 2))) (h ((r^(n+2)) (pt T 2))) := fun n =>
    (joined_iff T ang _ _).mpr ⟨h * r^n * (D T ang).s 0, mul_mem (rg n) s0, by
      change _ = h ((r^n) ((D T ang).s 0 (pt T 2))); rw [fix0], by
      change _ = h ((r^n) ((D T ang).s 0 (next T ang))); rw [← r2, pow_add]; rfl⟩
  have cyc : ∀ n : ℕ, (r^(n+3)) (pt T 2) = (r^n) (pt T 2) := fun n => by rw [pow_add, rot3 T ang, mul_one]
  have cs : ∀ a b : Fin 3, a ≠ b → (a:ℕ)+1 = b ∨ (a:ℕ)+1 = b+3 ∨ (a:ℕ)+2 = b ∨ (a:ℕ)+2 = b+3 := by decide
  have nab : a ≠ b := fun e => ne (by rw [e])
  change Joined T ang (h ((r^(a:ℕ)) (pt T 2))) (h ((r^(b:ℕ)) (pt T 2)))
  rcases cs a b nab with e | e | e | e
  · rw [← e]; exact fwd a
  · rw [← cyc b, ← e]; exact fwd a
  · rw [← e]; exact bwd a
  · rw [← cyc b, ← e]; exact bwd a

/-- Five faces lie at each point of the first kind. -/
lemma face_around {x : S} (hx : x ∈ V T ang 2) : {q ∈ V T ang 1 | x ∈ face T ang q}.ncard = 5 := by
  have hx' := hx
  obtain ⟨h, hh, rfl⟩ := hx
  have e : {q ∈ V T ang 1 | h (pt T 2) ∈ face T ang q} =
      h '' ((fun u : S ≃ᵢ S => u (pt T 1)) '' ((D T ang).at 0 1 : Set (S ≃ᵢ S))) := by
    ext q
    constructor
    · rintro ⟨⟨g, hg, rfl⟩, m⟩
      rw [face_eq T ang hg] at m
      obtain ⟨_, ⟨u, hu, rfl⟩, k⟩ := m
      change g (u (pt T 2)) = _ at k
      obtain ⟨a, b⟩ := (stab1 T ang u).mp hu
      refine ⟨_, ⟨h⁻¹ * (g * u), (stab2 T ang _).mpr ⟨mul_mem (inv_mem hh) (mul_mem hg a), ?_⟩, rfl⟩, ?_⟩
      · change h.symm (g (u (pt T 2))) = _
        rw [k]; exact h.symm_apply_apply _
      · change h (h.symm (g (u (pt T 1)))) = _
        rw [b]; exact h.apply_symm_apply _
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨a, b⟩ := (stab2 T ang u).mp hu
      refine ⟨⟨h * u, mul_mem hh a, rfl⟩, hx', ?_⟩
      change ⟪(h (pt T 2) : E3), (h (u (pt T 1)) : E3)⟫ = _
      nth_rw 1 [← b]
      rw [inner_map T ang hh, inner_map T ang a]; rfl
  rw [e, ncard_image_of_injective _ h.injective]
  exact ((D T ang).ring (by decide : (0 : Fin 3) ≠ 1) (Q := pt T 1) (zeros T).1.1 (pos T 1)).2.2

/-- `A 1` is the centre of its face. -/
lemma centre : (p T ang 0 : E3) + p T ang 1 + p T ang 2 = (3 * top A) • A 1 := by
  have rm := (stab1 T ang _).mp (rot_mem T ang)
  set r := (D T ang).s 2 * (D T ang).s 0 with hr
  have s0m : (D T ang).s 0 ∈ (D T ang).group := Subgroup.subset_closure ⟨0, rfl⟩
  have p0 : p T ang 0 = pt T 2 := rfl
  have p1 : p T ang 1 = r (p T ang 0) := by change (r^1) _ = _; rw [pow_one]; rfl
  have p2 : p T ang 2 = r (p T ang 1) := by
    change (r^2) _ = _; rw [p1, p0, pow_two]; rfl
  have p3 : p T ang 0 = r (p T ang 2) := by
    rw [p2, p1, p0]
    have := congrArg (fun g : S ≃ᵢ S => g (pt T 2)) (rot3 T ang)
    exact this.symm
  obtain ⟨l, hl⟩ := lin T ang rm.1
  set t : E3 := (p T ang 0 : E3) + p T ang 1 + p T ang 2 with ht'
  have lt : l t = t := by
    rw [ht', map_add, map_add, ← hl, ← hl, ← hl, ← p1, ← p2, ← p3]; abel
  -- `s 0` fixes the first point and exchanges the two others
  have s00 : ∀ x, (D T ang).s 0 ((D T ang).s 0 x) = x := (D T ang).invol 0
  have s22 : ∀ x, (D T ang).s 2 ((D T ang).s 2 x) = x := (D T ang).invol 2
  have q0 : (D T ang).s 0 (p T ang 0) = p T ang 0 := fix0 T ang
  have q2 : (D T ang).s 0 (p T ang 2) = p T ang 1 := by
    have : p T ang 0 = (D T ang).s 2 ((D T ang).s 0 (p T ang 2)) := p3
    have := congrArg ((D T ang).s 2) this
    rw [s22] at this
    rw [← this, p1]
    change _ = (D T ang).s 2 ((D T ang).s 0 (p T ang 0))
    rw [q0]
  have q1 : (D T ang).s 0 (p T ang 1) = p T ang 2 := by rw [← q2, s00]
  have m0 : mir A 0 t = t := by
    have c : ∀ x : S, mir A 0 x = ((D T ang).s 0 x : E3) := fun x => rfl
    rw [ht', map_add, map_add, c, c, c, q0, q1, q2]; abel
  have m2 : mir A 2 t = t := by
    have lm : l t = mir A 2 (mir A 0 t) := by
      have : ∀ x : S, l x = mir A 2 (mir A 0 x) := fun x => (hl x).symm
      rw [ht']; simp only [map_add, this]
    rw [m0, lt] at lm; exact lm.symm
  have z : ∀ i, mir A i t = t → wt A i t = 0 := fun i h => by
    have n := nor_one T i
    rw [mir_ht T, sub_eq_self, smul_eq_zero] at h
    rcases h with h | h
    · exact (ht_zero T).mp (by linarith)
    · rw [h, inner_zero_left] at n; norm_num at n
  have e := wt_point A t
  rw [z 0 m0, z 2 m2, zero_smul, zero_smul, zero_add, add_zero] at e
  have k : t = (wt A 1 t / vol A) • A 1 := by
    refine smul_right_injective E3 (vol_ne T) ?_
    change vol A • t = vol A • _
    rw [smul_smul, mul_div_cancel₀ _ (vol_ne T), e]
  have c := congrArg (fun v => ⟪v, A 1⟫) k
  have each : ∀ k, ⟪(p T ang k : E3), A 1⟫ = top A := fun k => by
    have : p T ang k ∈ face T ang ((1 : S ≃ᵢ S) (pt T 1)) := by
      rw [face_eq T ang (one_mem _), around]; exact ⟨_, ⟨k, rfl⟩, rfl⟩
    exact this.2
  simp only [real_inner_smul_left] at c
  rw [sq_one (T.one 1), mul_one, ht', inner_add_left, inner_add_left, each, each, each] at c
  rw [k, ← c]; congr 1; ring

/-- Different points of the second kind belong to different faces. -/
lemma face_inj : InjOn (face T ang) (V T ang 1) := by
  rintro _ ⟨h, hh, rfl⟩ q hq e
  have c := congrArg (fun v : E3 => ⟪v, ((h⁻¹ : S ≃ᵢ S) q : E3)⟫) (centre T ang)
  have each : ∀ k, ⟪(p T ang k : E3), ((h⁻¹ : S ≃ᵢ S) q : E3)⟫ = top A := fun k => by
    have : h (p T ang k) ∈ face T ang q := by
      rw [← e, face_eq T ang hh, around]; exact ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [← this.2, ← inner_map T ang hh]
    congr 2; exact h.apply_symm_apply q
  simp only [inner_add_left, each, real_inner_smul_left] at c
  have t0 : 0 < top A := (products T ang).1
  have one : ⟪A 1, ((h⁻¹ : S ≃ᵢ S) q : E3)⟫ = 1 := by
    apply mul_left_cancel₀ (by positivity : 3 * top A ≠ 0); linarith
  have := (inner_eq_one_iff_of_norm_eq_one (T.one 1) (S_norm _)).mp one
  have : pt T 1 = (h⁻¹ : S ≃ᵢ S) q := Subtype.ext this
  rw [this]; exact h.apply_symm_apply q

/-- The convex hull of the points of the first kind is cut out by the planes of the faces. -/
lemma hull : convexHull ℝ (Subtype.val '' V T ang 2) =
    {v : E3 | ∀ q ∈ V T ang 1, ⟪v, (q : E3)⟫ ≤ top A} := by
  obtain ⟨t0, b0⟩ := products T ang
  change 0 < top A at t0
  apply Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩ q hq; exact below T ang hx hq
    · intro x hx y hy a b ha hb hab q hq
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have := mul_le_mul_of_nonneg_left (hx q hq) ha
      have := mul_le_mul_of_nonneg_left (hy q hq) hb
      have : a * top A + b * top A = top A := by rw [← add_mul, hab, one_mul]
      linarith
  · intro v hv
    set H := convexHull ℝ (Subtype.val '' V T ang 2) with hH
    have cH : Convex ℝ H := convex_convexHull ℝ _
    have inH : ∀ g ∈ (D T ang).group, (g (pt T 2) : E3) ∈ H := fun g hg =>
      subset_convexHull ℝ _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    -- move the point into the cone of the triangle
    obtain ⟨g, hg, c, hc, e⟩ : ∃ g ∈ (D T ang).group, ∃ c : Fin 3 → ℝ, (∀ i, 0 ≤ c i) ∧
        ∀ l : E3 ≃ₗᵢ[ℝ] E3, (∀ x : S, (g x : E3) = l x) → v = l (∑ i, c i • A i) := by
      by_cases v0 : v = 0
      · exact ⟨1, one_mem _, 0, fun _ => le_rfl, fun l _ => by simp [v0]⟩
      · have n0 := norm_pos_iff.mpr v0
        let x : S := ⟨‖v‖⁻¹ • v, by simp [norm_smul, n0.ne']⟩
        obtain ⟨g, hg, z, hz, e⟩ := mem_iUnion₂.mp ((Reflect.poincare (D T ang)).1 ▸ mem_univ x)
        obtain ⟨c, hc, k⟩ := (mem_tri T).mp hz
        refine ⟨g, hg, fun i => ‖v‖ * c i, fun i => mul_nonneg n0.le (hc i), fun l hl => ?_⟩
        have : ∑ i, (‖v‖ * c i) • A i = ‖v‖ • (z : E3) := by
          rw [k, Finset.smul_sum]; simp only [smul_smul]
        rw [this, map_smul, ← hl, e]
        change v = ‖v‖ • ‖v‖⁻¹ • v
        rw [smul_smul, mul_inv_cancel₀ n0.ne', one_smul]
    obtain ⟨l, hl⟩ := lin T ang hg
    have e := e l hl
    set w := ∑ i, c i • A i with hw
    have bound : c 0 * ⟪A 0, A 1⟫ + c 1 + c 2 * top A ≤ top A := by
      have := hv (g (pt T 1)) ⟨g, hg, rfl⟩
      rw [e, hl, l.inner_map_map] at this
      change ⟪w, A 1⟫ ≤ _ at this
      rw [hw, Fin.sum_univ_three, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, sq_one (T.one 1), mul_one] at this
      exact this
    -- the corners of the cone in the convex hull
    have h2 : A 2 ∈ H := inH 1 (one_mem _)
    have h1 : top A • A 1 ∈ H := by
      have pk : ∀ k, (p T ang k : E3) ∈ H := fun k => inH _ (pow_mem (((stab1 T ang _).mp (rot_mem T ang)).1) _)
      have := cH.sum_mem (t := Finset.univ) (w := fun _ : Fin 3 => (1/3 : ℝ)) (z := fun k => (p T ang k : E3))
        (fun _ _ => by norm_num) (by norm_num) (fun k _ => pk k)
      convert this using 1
      rw [← Finset.smul_sum, Fin.sum_univ_three, centre, smul_smul]; congr 1; ring
    obtain ⟨κ, k0, km, kt⟩ := midpoint T ang
    have h0 : (κ/2) • A 0 ∈ H := by
      have nx : (next T ang : E3) ∈ H := inH _ (Subgroup.subset_closure ⟨2, rfl⟩)
      have := cH h2 nx (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      convert this using 1
      rw [← smul_add, km, smul_smul]; congr 1; ring
    -- the centre of the orbit is fixed by the reflections, so it is `0`
    have h00 : (0 : E3) ∈ H := by
      obtain ⟨fin, -⟩ := group_finite T ang
      have := Fintype.ofFinite (D T ang).group
      let t : E3 := ∑ g : (D T ang).group, (g.1 (pt T 2) : E3)
      have ts : ∀ i, mir A i t = t := fun i => by
        simp only [t, map_sum]
        exact Fintype.sum_equiv (Equiv.mulLeft (⟨(D T ang).s i, Subgroup.subset_closure ⟨i, rfl⟩⟩ : (D T ang).group)) _ _
          fun g => rfl
      have tz : t = 0 := zero_of T t fun i => by
        have h := ts i
        have n := nor_one T i
        rw [mir_ht T, sub_eq_self, smul_eq_zero] at h
        rcases h with h | h
        · linarith
        · rw [h, inner_zero_left] at n; norm_num at n
      have cpos : (0:ℝ) < Fintype.card (D T ang).group := by exact_mod_cast Fintype.card_pos
      have := cH.sum_mem (t := Finset.univ) (w := fun _ : (D T ang).group => (1/(Fintype.card (D T ang).group) : ℝ))
        (z := fun g => (g.1 (pt T 2) : E3)) (fun _ _ => by positivity)
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp) (fun g _ => inH g.1 g.2)
      convert this using 1
      rw [← Finset.smul_sum]; change _ = _ • t; rw [tz, smul_zero]
    have wH : w ∈ H := by
      have c0 := hc 0
      have c1 := hc 1
      have c2 := hc 2
      have e0 : c 0 / (κ/2) = c 0 * ⟪A 0, A 1⟫ / top A := by
        rw [div_eq_div_iff (by positivity) t0.ne']; linear_combination -(c 0 / 2) * kt
      have sum : c 0 / (κ/2) + c 1 / top A + c 2 ≤ 1 := by
        rw [e0, ← add_div, ← le_sub_iff_add_le, div_le_iff₀ t0]; linarith
      have := cH.sum_mem (t := Finset.univ)
        (w := ![c 0 / (κ/2), c 1 / top A, c 2, 1 - (c 0 / (κ/2) + c 1 / top A + c 2)])
        (z := ![(κ/2) • A 0, top A • A 1, A 2, 0])
        (fun k _ => by
          fin_cases k
          · exact div_nonneg c0 (by positivity)
          · exact div_nonneg c1 t0.le
          · exact c2
          · exact sub_nonneg.mpr sum)
        (by simp [Fin.sum_univ_four])
        (fun k _ => by
          fin_cases k
          · exact h0
          · exact h1
          · exact h2
          · exact h00)
      convert this using 1
      rw [Fin.sum_univ_four, hw, Fin.sum_univ_three]
      change _ = (c 0 / (κ/2)) • (κ/2) • A 0 + (c 1 / top A) • top A • A 1 + c 2 • A 2 + _ • (0 : E3)
      rw [smul_smul, smul_smul, div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ t0.ne', smul_zero, add_zero]
    -- the convex hull is invariant
    have inv : l '' H ⊆ H := by
      rw [hH]
      have := (l.toLinearEquiv.toLinearMap).image_convexHull (Subtype.val '' V T ang 2)
      change l '' _ = convexHull ℝ (l '' _) at this
      rw [this]
      refine convexHull_mono ?_
      rintro _ ⟨_, ⟨_, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
      exact ⟨(g * h) (pt T 2), ⟨g * h, mul_mem hg hh, rfl⟩, hl _⟩
    rw [e]; exact inv ⟨w, wH, rfl⟩

/-- x.geo.tilings.corners.solution. The triangle on the unit sphere has the corners `A 0`, `A 1`, `A 2`
with the angles `π/2`, `π/3`, `π/5`, and `V k` is the set of the images of `A k`. -/
theorem solution :
    -- (a) all corners at one point have the same angle, and the numbers
    ((∀ k l, ∀ x, x ∈ V T ang k → x ∈ V T ang l → k = l) ∧
      (V T ang 2).ncard = 12 ∧ (V T ang 1).ncard = 20 ∧ (V T ang 0).ncard = 30) ∧
    -- (b) the graph: five neighbours, thirty arcs, all of the same length
    ((∀ x ∈ V T ang 2, {y | Joined T ang x y}.ncard = 5) ∧
      {e : Set S | ∃ x y, Joined T ang x y ∧ e = {x, y}}.ncard = 30 ∧
      (∃ d, ∀ x y, Joined T ang x y → dist x y = d)) ∧
    -- the convex hull of the twelve points is cut out by twenty planes; each of them contains
    -- exactly three of the points, any two of these are joined, and five planes meet at each point
    (convexHull ℝ (Subtype.val '' V T ang 2) = {v : E3 | ∀ q ∈ V T ang 1, ⟪v, (q : E3)⟫ ≤ top A} ∧
      (∀ q ∈ V T ang 1, (face T ang q).ncard = 3 ∧ ∀ x ∈ face T ang q, ∀ y ∈ face T ang q, x ≠ y → Joined T ang x y) ∧
      (face T ang '' V T ang 1).ncard = 20 ∧
      ∀ x ∈ V T ang 2, {q ∈ V T ang 1 | x ∈ face T ang q}.ncard = 5) := by
  obtain ⟨a, b, c⟩ := cards T ang
  refine ⟨⟨?_, a, b, c⟩, ⟨fun x hx => neighbours T ang hx, arcs T ang, _, fun x y h => arc_length T ang h⟩,
    hull T ang, fun q hq => ⟨face_card T ang hq, fun x hx y hy ne => face_joined T ang hq hx hy ne⟩,
    by rw [(face_inj T ang).ncard_image, b], fun x hx => face_around T ang hx⟩
  rintro k l x ⟨g, hg, rfl⟩ ⟨g', hg', e⟩
  have h := (D T ang).orbit_eq (pt_tri T ang k) (pt_tri T ang l) hg hg' e
  exact T.ind.injective (congrArg Subtype.val h)

end Arche.Lessons.GeoPlane.Corners
