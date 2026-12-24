import Arche.Lessons.GeoPlane.Spherical
import Arche.Lessons.GeoPlane.Orbits

/-! The corners of the tiling of the sphere by the triangles with the angles `π/2`, `π/3`, `π/5`
(x.geo.tilings.corners.solution). -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Icosahedron
open Set Metric Real Reflect SphereTriangle PoincareSphere
open scoped RealInnerProductSpace

instance : LocallyPathConnectedSpace S := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S

instance : SimplyConnectedSpace S := TauCeti.simplyConnectedSpace_sphere_euclideanSpace_add_three 0

/-- The angles `π/2`, `π/3`, `π/5` at the corners `A 0`, `A 1`, `A 2`. -/
def N : Fin 3 → ℕ := ![2, 3, 5]
lemma hN : ∀ k, 2 ≤ N k := by decide

variable {A : Fin 3 → E3}

/-- The corners as points of the sphere. -/
def pt (T : Corners A) (k : Fin 3) : S := ⟨A k, by simp [T.one]⟩

variable (T : Corners A) (ang : ∀ k, angle (A k) (A (k+1)) (A (k+2)) = π / N k)

/-- The triangle with its three reflections. -/
def D : Data S (cox N hN) := data T N hN ang

include T in
lemma zero (i : Fin 3) : ht A i (A (i+1)) = 0 ∧ ht A i (A (i+2)) = 0 :=
  ⟨(ht_zero T).mpr (wt_corner A i).2.1, (ht_zero T).mpr (wt_corner A i).2.2⟩

include T in
lemma zeros : (ht A 0 (A 1) = 0 ∧ ht A 0 (A 2) = 0) ∧ (ht A 1 (A 2) = 0 ∧ ht A 1 (A 0) = 0) ∧
    (ht A 2 (A 0) = 0 ∧ ht A 2 (A 1) = 0) := ⟨zero T 0, zero T 1, zero T 2⟩

include T in
lemma pos (i : Fin 3) : 0 < ht A i (A i) := by
  have := ht_wt T i (A i)
  rw [(wt_corner A i).1, div_self (vol_ne T), div_eq_one_iff_eq (abs_pos.mpr (vol_ne T)).ne'] at this
  exact pos_of_mul_pos_right (this ▸ abs_pos.mpr (vol_ne T)) (norm_nonneg _)

lemma pt_tri (k : Fin 3) : pt T k ∈ (D T ang).tri := by
  intro i
  change 0 ≤ ht A i (A k)
  have cs : ∀ i k : Fin 3, k = i ∨ k = i+1 ∨ k = i+2 := by decide
  rcases cs i k with rfl | rfl | rfl
  · exact (pos T _).le
  · exact (zero T i).1.ge
  · exact (zero T i).2.ge

/-- The elements of the group are restrictions of orthogonal maps. -/
lemma lin {g : S ≃ᵢ S} (hg : g ∈ (D T ang).group) : ∃ l : E3 ≃ₗᵢ[ℝ] E3, ∀ x : S, (g x : E3) = l x := by
  induction hg using Subgroup.closure_induction with
  | mem g hg => obtain ⟨i, rfl⟩ := hg; exact ⟨mir A i, fun x => rfl⟩
  | one => exact ⟨LinearIsometryEquiv.refl ℝ E3, fun x => rfl⟩
  | mul g h _ _ hg hh =>
    obtain ⟨l, hl⟩ := hg
    obtain ⟨k, hk⟩ := hh
    exact ⟨k.trans l, fun x => by change (g (h x) : E3) = l (k x); rw [hl, hk]⟩
  | inv g _ hg =>
    obtain ⟨l, hl⟩ := hg
    refine ⟨l.symm, fun x => l.injective ?_⟩
    rw [l.apply_symm_apply, ← hl]
    exact congrArg Subtype.val (g.apply_symm_apply x)

lemma inner_map {g : S ≃ᵢ S} (hg : g ∈ (D T ang).group) (x y : S) : ⟪(g x : E3), (g y : E3)⟫ = ⟪(x : E3), (y : E3)⟫ := by
  obtain ⟨l, hl⟩ := lin T ang hg
  rw [hl, hl, l.inner_map_map]

lemma group_finite : Finite (D T ang).group ∧ Nat.card (D T ang).group = 120 := by
  obtain ⟨f, c⟩ := Spherical.size T hN ang
  refine ⟨f, ?_⟩
  have : (Nat.card (Spherical.sphereGroup A) : ℝ) = 120 := by rw [c]; simp [N]; norm_num
  exact_mod_cast this

include T ang in
/-- The products of the corners with `A 1` are positive. -/
lemma products : 0 < ⟪A 2, A 1⟫ ∧ 0 < ⟪A 0, A 1⟫ := by
  have a0 := ang 0
  have a1 := ang 1
  have a2 := ang 2
  change angle (A 0) (A 1) (A 2) = π/(2:ℕ) at a0
  change angle (A 1) (A 2) (A 0) = π/(3:ℕ) at a1
  change angle (A 2) (A 0) (A 1) = π/(5:ℕ) at a2
  push_cast at a0 a1 a2
  have p := pi_pos
  have c3 : 0 < cos (π/3) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c5 : 0 < cos (π/5) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s3 : 0 < sin (π/3) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s5 : 0 < sin (π/5) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have k1 := second (T.triangle 0)
  have k2 := second (T.triangle 2)
  change cos (angle (A 0) (A 1) (A 2)) + cos (angle (A 1) (A 2) (A 0)) * cos (angle (A 2) (A 0) (A 1)) =
    sin (angle (A 1) (A 2) (A 0)) * sin (angle (A 2) (A 0) (A 1)) * ⟪A 1, A 2⟫ at k1
  change cos (angle (A 2) (A 0) (A 1)) + cos (angle (A 0) (A 1) (A 2)) * cos (angle (A 1) (A 2) (A 0)) =
    sin (angle (A 0) (A 1) (A 2)) * sin (angle (A 1) (A 2) (A 0)) * ⟪A 0, A 1⟫ at k2
  rw [a0, a1, a2, cos_pi_div_two, zero_add] at k1
  rw [a0, a1, a2, cos_pi_div_two, sin_pi_div_two, zero_mul, add_zero, one_mul] at k2
  constructor
  · rw [real_inner_comm]
    exact pos_of_mul_pos_right (k1 ▸ mul_pos c3 c5) (by positivity)
  · exact pos_of_mul_pos_right (k2 ▸ c5) s3.le

/-- The points of the three kinds: `V 0`, `V 1`, `V 2` for the angles `π/2`, `π/3`, `π/5`. -/
def V (k : Fin 3) : Set S := (D T ang).orbit (pt T k)

lemma cards : (V T ang 2).ncard = 12 ∧ (V T ang 1).ncard = 20 ∧ (V T ang 0).ncard = 30 := by
  have c := (group_finite T ang).2
  have h2 := (D T ang).orbit_card (i := 0) (j := 1) (l := 2) (by decide) (by decide) (P := pt T 2) (zero T 0).2 (zero T 1).1 (pos T 2)
  have h1 := (D T ang).orbit_card (i := 0) (j := 2) (l := 1) (by decide) (by decide) (P := pt T 1) (zero T 0).1 (zero T 2).2 (pos T 1)
  have h0 := (D T ang).orbit_card (i := 1) (j := 2) (l := 0) (by decide) (by decide) (P := pt T 0) (zero T 1).2 (zero T 2).1 (pos T 0)
  rw [c] at h0 h1 h2
  change _ * (2*5) = 120 at h2
  change _ * (2*3) = 120 at h1
  change _ * (2*2) = 120 at h0
  exact ⟨by unfold V; omega, by unfold V; omega, by unfold V; omega⟩

/-- The highest product of a point of the first kind with a point `q` of the second kind. -/
def top (A : Fin 3 → E3) : ℝ := ⟪A 2, A 1⟫

/-- Among the images of `A 2` those around `A 1` are nearest to `A 1`. -/
lemma nearest {g : S ≃ᵢ S} (hg : g ∈ (D T ang).group) :
    ⟪(g (pt T 2) : E3), A 1⟫ ≤ top A ∧
    (⟪(g (pt T 2) : E3), A 1⟫ = top A ↔ ∃ u ∈ (D T ang).at 0 2, g (pt T 2) = u (pt T 2)) := by
  let E := D T ang
  have cs : ∀ k : Fin 3, k = 0 ∨ k = 2 ∨ k = 1 := by decide
  have st := fun u => E.at_stab (i := 0) (j := 2) (l := 1) cs (P := pt T 1) (zero T 0).1 (zero T 2).2 (pos T 1) u
  -- the product does not change under the group of the corner `A 1`
  have keep : ∀ u ∈ E.at 0 2, ∀ x : S, ⟪(u x : E3), A 1⟫ = ⟪(x : E3), A 1⟫ := fun u hu x => by
    have := inner_map T ang ((st u).mp hu).1 x (pt T 1)
    rwa [((st u).mp hu).2] at this
  have s1 : E.s 1 ∈ E.group := Subgroup.subset_closure ⟨1, rfl⟩
  have refl : ∀ x : S, ⟪(E.s 1 x : E3), A 1⟫ = ⟪(x : E3), A 1⟫ - 2 * ht A 1 x * ht A 1 (A 1) := fun x => by
    change ⟪mir A 1 x, A 1⟫ = _
    rw [mir_ht T, inner_sub_left, real_inner_smul_left]; rfl
  -- a highest image
  have high : ∀ h ∈ E.group, (∀ k ∈ E.group, ⟪(k (pt T 2) : E3), A 1⟫ ≤ ⟪(h (pt T 2) : E3), A 1⟫) →
      ∃ u ∈ E.at 0 2, h (pt T 2) = u (pt T 2) := by
    intro h hh hm
    obtain ⟨u, hu, a, b⟩ := (E.pair (by decide : (0 : Fin 3) ≠ 2)).reach (h (pt T 2))
    have ug := ((st u).mp hu).1
    have c : 0 ≤ ht A 1 (u (h (pt T 2))) := by
      have := hm (E.s 1 * (u * h)) (mul_mem s1 (mul_mem ug hh))
      change ⟪(E.s 1 (u (h (pt T 2))) : E3), A 1⟫ ≤ _ at this
      rw [refl, keep u hu] at this
      have p := pos T 1
      by_contra! n
      nlinarith
    have mem : u (h (pt T 2)) ∈ E.tri := fun k => by
      rcases cs k with rfl | rfl | rfl
      · exact a
      · exact b
      · exact c
    have := ((Reflect.poincare E).2.1 (u*h) (mul_mem ug hh) 1 (one_mem _) _ (pt_tri T ang 2) _ mem rfl).1
    exact ⟨u⁻¹, inv_mem hu, by nth_rw 2 [this]; exact (u.symm_apply_apply _).symm⟩
  have fin : Finite E.group := (group_finite T ang).1
  obtain ⟨⟨m, hm⟩, hmax⟩ := Finite.exists_max fun k : E.group => ⟪(k.1 (pt T 2) : E3), A 1⟫
  obtain ⟨u, hu, e⟩ := high m hm fun k hk => hmax ⟨k, hk⟩
  have t : ⟪(m (pt T 2) : E3), A 1⟫ = top A := by rw [e, keep u hu]; rfl
  have le : ∀ k ∈ E.group, ⟪(k (pt T 2) : E3), A 1⟫ ≤ top A := fun k hk => t ▸ hmax ⟨k, hk⟩
  refine ⟨le g hg, fun h => high g hg fun k hk => h ▸ le k hk, ?_⟩
  rintro ⟨u, hu, e⟩
  rw [e, keep u hu]; rfl

/-- Two points of the first kind are joined if they are the ends of two sides that meet in a point of
the third kind and lie on one great circle. -/
def Joined (x y : S) : Prop := x ≠ y ∧ ∃ g ∈ (D T ang).group, ∃ g' ∈ (D T ang).group,
  x = g (pt T 2) ∧ y = g' (pt T 2) ∧ g (pt T 0) = g' (pt T 0) ∧
  ∃ n : E3, n ≠ 0 ∧ ⟪n, (x : E3)⟫ = 0 ∧ ⟪n, (g (pt T 0) : E3)⟫ = 0 ∧ ⟪n, (y : E3)⟫ = 0

/-- The other end of the arc that starts at `A 2` and has the midpoint `A 0`. -/
def next : S := (D T ang).s 2 (pt T 2)

lemma next_ht1 : ht A 1 (next T ang) = 0 := by
  have := (D T ang).mix 2 1 (by decide) (pt T 2)
  change ht A 1 (next T ang) = ht A 1 (A 2) + 2 * cos (π / ((cox N hN 2 1 : ℕ) : ℝ)) * _ at this
  have c : ((cox N hN 2 1 : ℕ) : ℝ) = 2 := by norm_num [cox_apply, third, N]
  rw [this, (zeros T).2.1.1]; change 0 + 2 * cos (π / ((cox N hN 2 1 : ℕ) : ℝ)) * _ = 0; rw [c, cos_pi_div_two]; ring

/-- `A 0` is the midpoint of the arc. -/
lemma midpoint : ∃ κ : ℝ, 0 < κ ∧ A 2 + (next T ang : E3) = κ • A 0 ∧ κ * ⟪A 0, A 1⟫ = 2 * top A := by
  let t : E3 := A 2 + (next T ang : E3)
  have h2 : ht A 2 (next T ang) = -ht A 2 (A 2) := (D T ang).neg 2 (pt T 2)
  have t2 : wt A 2 t = 0 := (ht_zero T).mp (by
    change ⟪nor A 2, A 2 + (next T ang : E3)⟫ = 0
    rw [inner_add_right]; change ht A 2 (A 2) + ht A 2 (next T ang) = 0; rw [h2]; ring)
  have t1 : wt A 1 t = 0 := (ht_zero T).mp (by
    change ⟪nor A 1, A 2 + (next T ang : E3)⟫ = 0
    rw [inner_add_right]; change ht A 1 (A 2) + ht A 1 (next T ang) = 0; rw [next_ht1, (zeros T).2.1.1]; ring)
  have e := wt_point A t
  rw [t1, t2, zero_smul, zero_smul, add_zero, add_zero] at e
  have k : t = (wt A 0 t / vol A) • A 0 := by
    refine smul_right_injective E3 (vol_ne T) ?_
    change vol A • t = vol A • _
    rw [smul_smul, mul_div_cancel₀ _ (vol_ne T), e]
  have nx : ⟪(next T ang : E3), A 1⟫ = top A := by
    change ⟪mir A 2 (A 2), A 1⟫ = _
    rw [mir_ht T, inner_sub_left, real_inner_smul_left]
    change _ - _ * ht A 2 (A 1) = _
    rw [(zeros T).2.2.2, mul_zero, sub_zero]; rfl
  have m : wt A 0 t / vol A * ⟪A 0, A 1⟫ = 2 * top A := by
    rw [← real_inner_smul_left, ← k]
    simp only [t]; rw [inner_add_left, nx, top]; ring
  obtain ⟨p, q⟩ := products T ang
  exact ⟨_, pos_of_mul_pos_left (m ▸ mul_pos two_pos p) q.le, k, m⟩

/-- A map of the group that fixes one end of the arc fixes the other end if and only if it fixes the
midpoint; more generally two maps agree on the arc if they agree at one end and the midpoint. -/
lemma arc {g g' : S ≃ᵢ S} (hg : g ∈ (D T ang).group) (hg' : g' ∈ (D T ang).group) :
    (g (pt T 2) = g' (pt T 2) → (g (next T ang) = g' (next T ang) ↔ g (pt T 0) = g' (pt T 0))) ∧
    (g (pt T 0) = g' (pt T 0) ↔
      ({g (pt T 2), g (next T ang)} : Set S) = {g' (pt T 2), g' (next T ang)}) := by
  obtain ⟨κ, k0, k, -⟩ := midpoint T ang
  have sum : ∀ {g : S ≃ᵢ S}, g ∈ (D T ang).group →
      (g (pt T 2) : E3) + (g (next T ang) : E3) = κ • (g (pt T 0) : E3) := fun {g} hg => by
    obtain ⟨l, hl⟩ := lin T ang hg
    rw [hl, hl, hl, ← map_add, ← map_smul]; exact congrArg l k
  have mid : (g (pt T 2) : E3) + (g (next T ang) : E3) = (g' (pt T 2) : E3) + (g' (next T ang) : E3) →
      g (pt T 0) = g' (pt T 0) := fun h => by
    rw [sum hg, sum hg'] at h
    exact Subtype.ext (smul_right_injective E3 k0.ne' h)
  constructor
  · intro e
    refine ⟨fun h => mid (by rw [e, h]), fun h => Subtype.ext ?_⟩
    have a := sum hg
    rw [e, h, ← sum hg'] at a
    exact add_left_cancel a
  · constructor
    · intro h
      -- the group of the corner `A 0` moves `A 2` only to the two ends of the arc
      have cs : ∀ k : Fin 3, k = 1 ∨ k = 2 ∨ k = 0 := by decide
      have w : g'⁻¹ * g ∈ (D T ang).at 1 2 := ((D T ang).at_stab cs (P := pt T 0) (zero T 1).2 (zero T 2).1 (pos T 0) _).mpr
        ⟨mul_mem (inv_mem hg') hg, by
          change g'.symm (g (pt T 0)) = _; rw [h]; exact g'.symm_apply_apply _⟩
      have f1 : (D T ang).s 1 (pt T 2) = pt T 2 := (D T ang).fix _ _ (zero T 1).1
      have ends : (g'⁻¹ * g) (pt T 2) = pt T 2 ∨ (g'⁻¹ * g) (pt T 2) = next T ang := by
        obtain ⟨x, hx⟩ : (g'⁻¹ * g) (pt T 2) ∈ range (fun k : Fin (cox N hN 1 2) => (D T ang).word 1 2 (k, false) (pt T 2)) :=
          ((D T ang).ring (by decide : (1 : Fin 3) ≠ 2) (Q := pt T 2) (zero T 1).1 (pos T 2)).1 ▸ ⟨_, w, rfl⟩
        rw [← hx]
        change Fin 2 at x
        have two : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
        rcases two x with rfl | rfl
        · exact .inl rfl
        · right
          change (((D T ang).s 2 * (D T ang).s 1)^1) (pt T 2) = _
          rw [pow_one]
          change (D T ang).s 2 ((D T ang).s 1 (pt T 2)) = _
          rw [f1]; rfl
      have back : ∀ x y : S, (g'⁻¹ * g) x = y → g x = g' y := fun x y h => by
        rw [← h]; exact (g'.apply_symm_apply _).symm
      have s1 := sum hg
      have s2 := sum hg'
      rw [h, ← s2] at s1
      rcases ends with e | e
      · have e := back _ _ e
        rw [e] at s1
        rw [e, Subtype.ext (add_left_cancel s1)]
      · have e := back _ _ e
        rw [e, add_comm] at s1
        rw [e, Subtype.ext (add_right_cancel s1), pair_comm]
    · intro h
      refine mid ?_
      rcases pair_eq_pair_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a, b]
      · rw [a, b, add_comm]

lemma joined_iff (x y : S) : Joined T ang x y ↔ ∃ g ∈ (D T ang).group, x = g (pt T 2) ∧ y = g (next T ang) := by
  constructor
  · rintro ⟨ne, g, hg, g', hg', rfl, rfl, h, -⟩
    have e := ((arc T ang hg hg').2.mp h)
    have m : g' (pt T 2) ∈ ({g (pt T 2), g (next T ang)} : Set S) := by rw [e]; simp
    rcases m with m | m
    · exact absurd m.symm ne
    · exact ⟨g, hg, rfl, m⟩
  · rintro ⟨g, hg, rfl, rfl⟩
    have s2 : (D T ang).s 2 ∈ (D T ang).group := Subgroup.subset_closure ⟨2, rfl⟩
    refine ⟨fun h => ?_, g, hg, g * (D T ang).s 2, mul_mem hg s2, rfl, rfl, ?_, ?_⟩
    · have h := g.injective h
      have a : ht A 2 (next T ang) = -ht A 2 (A 2) := (D T ang).neg 2 (pt T 2)
      rw [← h] at a
      change ht A 2 (A 2) = _ at a
      linarith [pos T 2]
    · exact congrArg g ((D T ang).fix 2 (pt T 0) (zeros T).2.2.1).symm
    · obtain ⟨l, hl⟩ := lin T ang hg
      have n1 := nor_one T 1
      refine ⟨l (nor A 1), fun h => ?_, ?_, ?_, ?_⟩
      · rw [← l.inner_map_map, h, inner_zero_left] at n1; norm_num at n1
      · rw [hl, l.inner_map_map]; exact (zeros T).2.1.1
      · rw [hl, l.inner_map_map]; exact (zeros T).2.1.2
      · rw [hl, l.inner_map_map]; exact next_ht1 T ang

/-- All arcs have the same length. -/
lemma arc_length {x y : S} (h : Joined T ang x y) : dist x y = dist (pt T 2) (next T ang) := by
  obtain ⟨g, -, rfl, rfl⟩ := (joined_iff T ang x y).mp h
  exact g.dist_eq _ _

/-- Each point of the first kind has five neighbours. -/
lemma neighbours {x : S} (hx : x ∈ V T ang 2) : {y | Joined T ang x y}.ncard = 5 := by
  obtain ⟨h, hh, rfl⟩ := hx
  have cs : ∀ k : Fin 3, k = 1 ∨ k = 0 ∨ k = 2 := by decide
  have st := (D T ang).at_stab cs (P := pt T 2) (zeros T).2.1.1 (zeros T).1.2 (pos T 2)
  have e : {y | Joined T ang (h (pt T 2)) y} =
      h '' ((fun u : S ≃ᵢ S => u (next T ang)) '' ((D T ang).at 1 0 : Set (S ≃ᵢ S))) := by
    ext y
    rw [mem_ofPred_eq, joined_iff]
    constructor
    · rintro ⟨g, hg, a, rfl⟩
      refine ⟨_, ⟨h⁻¹ * g, (st _).mpr ⟨mul_mem (inv_mem hh) hg, ?_⟩, rfl⟩, h.apply_symm_apply _⟩
      change h.symm (g (pt T 2)) = _
      rw [← a]; exact h.symm_apply_apply _
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨a, b⟩ := (st u).mp hu
      exact ⟨h * u, mul_mem hh a, by change _ = h (u (pt T 2)); rw [b], rfl⟩
  rw [e, ncard_image_of_injective _ h.injective, ncard_same (h := fun u : S ≃ᵢ S => u (pt T 0)) fun u hu u' hu' => ?_]
  · exact ((D T ang).ring (by decide : (1 : Fin 3) ≠ 0) (Q := pt T 0) (zeros T).2.1.2 (pos T 0)).2.2
  · obtain ⟨a, b⟩ := (st u).mp hu
    obtain ⟨a', b'⟩ := (st u').mp hu'
    exact (arc T ang a a').1 (b.trans b'.symm)

/-- There are thirty arcs. -/
lemma arcs : {e : Set S | ∃ x y, Joined T ang x y ∧ e = {x, y}}.ncard = 30 := by
  have e : {e : Set S | ∃ x y, Joined T ang x y ∧ e = {x, y}} =
      (fun g : S ≃ᵢ S => ({g (pt T 2), g (next T ang)} : Set S)) '' ((D T ang).group : Set (S ≃ᵢ S)) := by
    ext e
    constructor
    · rintro ⟨x, y, h, rfl⟩
      obtain ⟨g, hg, rfl, rfl⟩ := (joined_iff T ang x y).mp h
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨_, _, (joined_iff T ang _ _).mpr ⟨g, hg, rfl, rfl⟩, rfl⟩
  rw [e, ncard_same (h := fun g : S ≃ᵢ S => g (pt T 0)) fun g hg g' hg' => (arc T ang hg hg').2.symm,
    ← (cards T ang).2.2]
  congr 1
  ext x
  exact ⟨fun ⟨g, hg, e⟩ => ⟨g, hg, e.symm⟩, fun ⟨g, hg, e⟩ => ⟨g, hg, e.symm⟩⟩

end Arche.Lessons.GeoPlane.Icosahedron
