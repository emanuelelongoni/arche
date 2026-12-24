import Arche.Lessons.LatticePolytopes.SharedPlane
import Arche.Lessons.PlaneGeometry.Pick
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Join

/-! Every convex lattice polygon is cut into lattice triangles of area 1/2. -/

noncomputable section
namespace Arche.Lessons.LatticePolytopes.Unimodular
open Set MeasureTheory Function SharedPlane

/-- The triangle with three lattice points as vertices. -/
def T (t : Fin 3 → Z) : Set V := tri fun i => real (t i)

def Dz (t : Fin 3 → Z) : ℤ :=
  (t 1 0 - t 0 0) * (t 2 1 - t 0 1) - (t 2 0 - t 0 0) * (t 1 1 - t 0 1)

lemma D_real (t : Fin 3 → Z) : D (fun i => real (t i)) = Dz t := by
  simp [D, Dz, real]

/-- `P` is cut into `n` lattice triangles of area 1/2 with disjoint interiors. The vertices of
each triangle do not lie on a line (`Dz ≠ 0`). -/
def Cut (P : Set V) (n : ℕ) (t : Fin n → Fin 3 → Z) : Prop :=
  (∀ k, Dz (t k) ≠ 0 ∧ volume (T (t k)) = ENNReal.ofReal (1 / 2)) ∧ P = ⋃ k, T (t k) ∧
  Pairwise fun k l => Disjoint (interior (T (t k))) (interior (T (t l)))

def CanCut (P : Set V) : Prop := ∃ n t, Cut P n t

/-- Pieces with disjoint interiors are cut one by one. -/
lemma glue {ι : Type} [Finite ι] (P : ι → Set V) (h : ∀ i, CanCut (P i))
    (dis : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))) :
    CanCut (⋃ i, P i) := by
  choose n t area cover sep using h
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin (Σ i, Fin (n i))
  refine ⟨_, fun k => t (e.symm k).1 (e.symm k).2, fun k => area _ _, ?_, ?_⟩
  · rw [e.symm.surjective.iUnion_comp fun x : Σ i, Fin (n i) => T (t x.1 x.2), iUnion_sigma]
    exact iUnion_congr cover
  · intro k l kl
    change Disjoint (interior (T (t (e.symm k).1 (e.symm k).2)))
      (interior (T (t (e.symm l).1 (e.symm l).2)))
    have ne : e.symm k ≠ e.symm l := fun h => kl (e.symm.injective h)
    revert ne
    generalize e.symm k = x; generalize e.symm l = y
    obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    intro ne
    by_cases ij : i = j
    · subst ij
      have xy : x ≠ y := fun h => ne (by rw [h])
      exact @sep i x y xy
    · have sub (i) (x : Fin (n i)) : interior (T (t i x)) ⊆ interior (P i) :=
        interior_mono (by rw [cover i]; exact subset_iUnion (fun k => T (t i k)) x)
      exact (dis ij).mono (sub i x) (sub j y)

/-! ### Step 1 -/

/-- `geo.lattice-polytopes.unimodular` (a): Pick's theorem with `I = 0` and `B = 3`. -/
theorem smallest (t : Fin 3 → Z) (ht : Dz t ≠ 0)
    (only : ∀ z : Z, real z ∈ T t → ∃ i, z = t i) :
    volume (T t) = ENNReal.ofReal (1 / 2) := by
  let u := t 1 - t 0
  let v := t 2 - t 0
  have det : (PlaneGeometry.Pick.A u v).det = Dz t := by
    simp [PlaneGeometry.Pick.A, Matrix.det_fin_two, u, v, Dz]
  have h : (PlaneGeometry.Pick.A u v).det ≠ 0 := det ▸ ht
  have co := PlaneGeometry.Pick.coords u v h
  -- a lattice point of the triangle has the coordinates of a vertex
  have three (z : Z) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1)
      (e : ∀ i, (z i : ℝ) = x * u i + y * v i) :
      (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by
    have m : real (t 0 + z) ∈ T t := by
      rw [T, mem_tri]
      refine ⟨![1 - x - y, x, y], ?_, by simp [Fin.sum_univ_three]; ring, ?_⟩
      · intro i; fin_cases i <;> simp <;> linarith
      · funext k
        have := e k
        simp only [u, v, Pi.sub_apply, Int.cast_sub] at this
        simp [Fin.sum_univ_three, real, this]; ring
    have val := (co z x y).mpr e
    obtain ⟨i, hi⟩ := only _ m
    fin_cases i
    · have : z = 0 := by simpa using hi
      have := (co z 0 0).mpr (by simp [this])
      left; exact ⟨val.1.symm.trans this.1, val.2.symm.trans this.2⟩
    · have : z = u := by simp only [u]; rw [eq_sub_iff_add_eq, add_comm]; exact hi
      have := (co z 1 0).mpr (by simp [this])
      right; left; exact ⟨val.1.symm.trans this.1, val.2.symm.trans this.2⟩
    · have : z = v := by simp only [v]; rw [eq_sub_iff_add_eq, add_comm]; exact hi
      have := (co z 0 1).mpr (by simp [this])
      right; right; exact ⟨val.1.symm.trans this.1, val.2.symm.trans this.2⟩
  have I : PlaneGeometry.Pick.inside u v = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨h1, h2, h3⟩ := hz
    rcases three z _ _ h1.le h2.le h3.le ((co z _ _).mp ⟨rfl, rfl⟩) with h | h | h <;> linarith
  have e1 : PlaneGeometry.Pick.edge 0 u = ∅ := by
    refine eq_empty_of_forall_notMem fun z ⟨s, h0, h1, e⟩ => ?_
    rcases three z s 0 h0.le le_rfl (by linarith) (by simpa using e) with h | h | h <;> linarith
  have e2 : PlaneGeometry.Pick.edge 0 v = ∅ := by
    refine eq_empty_of_forall_notMem fun z ⟨s, h0, h1, e⟩ => ?_
    rcases three z 0 s le_rfl h0.le (by linarith) (by simpa using e) with h | h | h <;> linarith
  have e3 : PlaneGeometry.Pick.edge v (u - v) = ∅ := by
    refine eq_empty_of_forall_notMem fun z ⟨s, h0, h1, e⟩ => ?_
    rcases three z s (1 - s) h0.le (by linarith) (by linarith)
      (fun i => by rw [e i]; simp; ring) with h | h | h <;> linarith
  have pick := PlaneGeometry.Pick.pick u v h
  have B : PlaneGeometry.Pick.boundary u v = 3 := by
    simp [PlaneGeometry.Pick.boundary, e1, e2, e3]
  rw [I, B, det, ncard_empty] at pick
  rw [T, area, D_real, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, pick]
  norm_num

/-! ### Step 2 -/

/-- The three triangles over a point `q = ∑ w i v i` of a triangle cover it; those with `w i = 0`
are segments and are left out. -/
lemma cover (v : Fin 3 → V) (hv : D v ≠ 0) (w : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) :
    tri v = ⋃ i : {i // 0 < w i}, tri (update v i (∑ j, w j • v j)) := by
  apply subset_antisymm
  · intro p hp
    have pos := (mem_tri_iff hv p).mp hp
    have sum := b_sum hv p
    have pt := b_point hv p
    set β := fun i => b v i p
    have : Nonempty {i // 0 < w i} := by
      by_contra! h
      have z (i) : w i = 0 := le_antisymm (not_lt.mp fun hi => h.elim ⟨i, hi⟩) (h0 i)
      simp [z] at h1
    -- the smallest quotient of the coordinates
    obtain ⟨⟨i, hi⟩, min⟩ := Finite.exists_min fun i : {i // 0 < w i} => β i / w i
    rw [mem_iUnion]
    refine ⟨⟨i, hi⟩, (mem_tri _ _).mpr ?_⟩
    set s := β i / w i with hs
    have si : s * w i = β i := div_mul_cancel₀ _ hi.ne'
    have s0 : 0 ≤ s := div_nonneg (pos i) hi.le
    refine ⟨update (fun j => β j - s * w j) i s, fun j => ?_, ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa using s0
      · rw [update_of_ne hj, sub_nonneg]
        rcases (h0 j).eq_or_lt with z | z
        · rw [← z, mul_zero]; exact pos j
        · exact (le_div_iff₀ z).mp (min ⟨j, z⟩)
    · change ∑ j, β j = 1 at sum
      rw [Fin.sum_univ_three] at sum h1 ⊢
      fin_cases i <;> simp at si ⊢ <;> linear_combination sum - s * h1 + si
    · change ∑ j, β j • v j = p at pt
      rw [← pt]
      funext k
      rw [Fin.sum_univ_three] at h1
      fin_cases i <;> simp [Fin.sum_univ_three] at si ⊢ <;>
        [linear_combination (v 0 k) * si; linear_combination (v 1 k) * si;
         linear_combination (v 2 k) * si]
  · refine iUnion_subset fun i => convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj
      rw [update_self]
      exact (mem_tri v _).mpr ⟨w, h0, h1, rfl⟩
    · rw [update_of_ne hj]; exact vertex_mem v j

/-- Two of these triangles lie on different sides of the line through `q` and a vertex. -/
lemma apart (v : Fin 3 → V) (hv : D v ≠ 0) (w : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (i j : Fin 3) (hij : i ≠ j) (hi : 0 < w i) :
    Disjoint (interior (tri (update v i (∑ j, w j • v j))))
      (interior (tri (update v j (∑ j, w j • v j)))) := by
  set q := ∑ j, w j • v j with hq
  have bq (i) : b v i q = w i := b_weights hv w h1 i
  have aff (k : Fin 3) (x y : V) (s t : ℝ) (h : s + t = 1) :
      b v k (s • x + t • y) = s * b v k x + t * b v k y := by
    obtain rfl : t = 1 - s := by linarith
    have : s • x + (1 - s) • y = y + s • (x - y) := by module
    rw [this, b_move]; ring
  refine sides (fun p => w j * b v i p - w i * b v j p) (v i - v j) (w j + w i) ?_ ?_ ?_ ?_
  · linarith [h0 j]
  · intro x t
    simp only [b_move, b_vertex hv]
    simp [hij, hij.symm]; ring
  · refine hull_side _ (fun x y s t h => by rw [aff i _ _ _ _ h, aff j _ _ _ _ h]; ring) ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = i
    · subst hk; rw [update_self, bq, bq]; linarith
    · rw [update_of_ne hk, b_vertex hv, b_vertex hv]
      simp only [Ne.symm hk, ite_false]
      split_ifs <;> simp [h0 i]
  · intro x hx
    have := hull_side (fun p => -(w j * b v i p - w i * b v j p))
      (fun x y s t h => by rw [aff i _ _ _ _ h, aff j _ _ _ _ h]; ring) (S := range
        (update v j q)) ?_ x hx
    · linarith
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = j
    · subst hk; rw [update_self, bq, bq]; linarith
    · rw [update_of_ne hk, b_vertex hv, b_vertex hv]
      simp only [Ne.symm hk, ite_false]
      split_ifs <;> simp [h0 j]

/-- Every lattice triangle can be cut, by induction on twice its area. -/
theorem triangle (k : ℕ) : ∀ t : Fin 3 → Z, (Dz t).natAbs = k → Dz t ≠ 0 → CanCut (T t) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t hk ht
    by_cases only : ∀ z : Z, real z ∈ T t → ∃ i, z = t i
    · refine ⟨1, fun _ => t, fun _ => ⟨ht, smallest t ht only⟩, (iUnion_const _).symm, ?_⟩
      intro i j h; exact absurd (Subsingleton.elim i j) h
    push Not at only
    obtain ⟨q, hq, new⟩ := only
    set v : Fin 3 → V := fun i => real (t i) with hvdef
    have hv : D v ≠ 0 := by rw [D_real]; exact_mod_cast ht
    obtain ⟨w, h0, h1, e⟩ := (mem_tri v _).mp hq
    have sub (i : Fin 3) : tri (update v i (∑ j, w j • v j)) = T (update t i q) := by
      rw [T, e]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, v]
    rw [T, cover v hv w h0 h1]
    refine glue _ (fun i => ?_) fun i j h => apart v hv w h0 h1 i j (fun e => h (Subtype.ext e)) i.2
    obtain ⟨i, hi⟩ := i
    -- the coordinate `w i` is less than 1, because `q` is not a vertex
    have less : w i < 1 := by
      by_contra! big
      have rest : ∀ j, j ≠ i → w j = 0 := by
        intro j hj
        have : w i + w j ≤ ∑ k, w k := by
          rw [← Finset.sum_pair hj.symm]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => h0 k
        linarith [h0 j]
      have wi : w i = 1 := by
        rw [← h1]; exact (Finset.sum_eq_single i (fun j _ hj => rest j hj) (by simp)).symm
      apply new i
      apply real_inj
      rw [← e, Finset.sum_eq_single i (fun j _ hj => by rw [rest j hj, zero_smul]) (by simp), wi,
        one_smul]
    have d : (Dz (update t i q) : ℝ) = w i * Dz t := by
      have := D_weights v w h1 i
      rw [e, D_real t] at this
      rw [← this, ← D_real]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, v]
    have tR : (Dz t : ℝ) ≠ 0 := by exact_mod_cast ht
    change CanCut (tri (update v i (∑ j, w j • v j)))
    rw [sub]
    refine ih _ ?_ _ rfl ?_
    · have : ((Dz (update t i q)).natAbs : ℝ) < (Dz t).natAbs := by
        rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, d, abs_mul,
          abs_of_pos hi]
        exact mul_lt_of_lt_one_left (abs_pos.mpr tR) less
      rw [← hk]; exact_mod_cast this
    · have : (Dz (update t i q) : ℝ) ≠ 0 := by rw [d]; exact mul_ne_zero hi.ne' tR
      exact_mod_cast this

/-! ### Step 3 -/

/-- The convex hull of a finite set of lattice points. -/
def hull (W : Finset Z) : Set V := convexHull ℝ (real '' W)

/-- Every point of `W` is a vertex of the convex hull. -/
def Vertices (W : Finset Z) : Prop := ∀ p ∈ W, real p ∈ (hull W).extremePoints ℝ

lemma mem_hull {W : Finset Z} {p : Z} (h : p ∈ W) : real p ∈ hull W :=
  subset_convexHull ℝ _ ⟨p, h, rfl⟩

lemma hull_mono {W W' : Finset Z} (h : W ⊆ W') : hull W ⊆ hull W' :=
  convexHull_mono (image_mono h)

lemma vertices_mono {W W' : Finset Z} (h : W ⊆ W') (hv : Vertices W') : Vertices W :=
  fun p hp => inter_extremePoints_subset_extremePoints_of_subset (hull_mono h)
    ⟨mem_hull hp, hv p (h hp)⟩

/-- On which side of the line through `p` and `a` the point `x` lies. -/
def cross (p a x : V) : ℝ := (a 0 - p 0) * (x 1 - p 1) - (a 1 - p 1) * (x 0 - p 0)

lemma cross_aff (p a x y : V) (s t : ℝ) (h : s + t = 1) :
    cross p a (s • x + t • y) = s * cross p a x + t * cross p a y := by
  obtain rfl : t = 1 - s := by linarith
  simp [cross]; ring

/-- A linear function that is positive at `x - p` for all other vertices `x`. -/
def high (M : ℝ) (p x : V) : ℝ := M * (x 0 - p 0) + (x 1 - p 1)

lemma high_aff (M : ℝ) (p x y : V) (s t : ℝ) (h : s + t = 1) :
    high M p (s • x + t • y) = s * high M p x + t * high M p y := by
  obtain rfl : t = 1 - s := by linarith
  simp [high]; ring

/-- A point `z` on the line through `p` and `a`. -/
lemma on_line (M : ℝ) (p a z : V) (ha : 0 < high M p a) (hz : cross p a z = 0) :
    z = (1 - high M p z / high M p a) • p + (high M p z / high M p a) • a := by
  have c : high M p z / high M p a * high M p a = high M p z := div_mul_cancel₀ _ ha.ne'
  have ne := ha.ne'
  set s := high M p z / high M p a
  funext k
  have : high M p a * (z k - p k) = high M p z * (a k - p k) := by
    unfold cross at hz
    unfold high
    fin_cases k
    · simp; linear_combination -hz
    · simp; linear_combination M * hz
  rw [← c] at this
  have := mul_left_cancel₀ ne (this.trans (by ring : _ = high M p a * (s * (a k - p k))))
  simp; linear_combination this

/-- No vertex lies between `p` and a point of the hull. -/
lemma short (M : ℝ) {A : Set V} {p a z : V} (hp : p ∈ A) (ha : a ∈ A.extremePoints ℝ)
    (hz : z ∈ A) (pos : 0 < high M p a) (c : cross p a z = 0) : high M p z ≤ high M p a := by
  by_contra! lt
  have line := on_line M p a z pos c
  set s := high M p z / high M p a with hs
  have s1 : 1 < s := (one_lt_div pos).mpr lt
  have s0 : s ≠ 0 := by linarith
  have mem : a ∈ openSegment ℝ p z := by
    refine ⟨1 - s⁻¹, s⁻¹, ?_, by positivity, by ring, ?_⟩
    · have := inv_lt_one_of_one_lt₀ s1; linarith
    · rw [line, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ s0, one_smul, ← add_assoc,
        ← add_smul]
      have : 1 - s⁻¹ + s⁻¹ * (1 - s) = 0 := by field_simp; ring
      rw [this, zero_smul, zero_add]
  have := ha.2 hp hz mem
  subst this
  simp [high] at pos

/-- The fan from the vertex `p`. The vertices are sorted by the direction in which they are seen
from `p`; the last triangle `p q r` is cut off, and the rest has one vertex less. -/
theorem fan (p : Z) (M : ℝ) (n : ℕ) : ∀ W : Finset Z, W.card = n + 3 → p ∈ W →
    (∀ x ∈ W, x ≠ p → 0 < high M (real p) (real x)) → Vertices W → CanCut (hull W) := by
  induction n with
  | zero | succ n ih => ?_
  all_goals
    intro W card hp pos ver
    -- the direction, as a real number
    let σ : Z → ℝ := fun x => -(real x 0 - real p 0) / high M (real p) (real x)
    have order (x y : Z) (hx : x ∈ W) (hxp : x ≠ p) (hy : y ∈ W) (hyp : y ≠ p) (h : σ x ≤ σ y) :
        0 ≤ cross (real p) (real x) (real y) := by
      have := (div_le_div_iff₀ (pos x hx hxp) (pos y hy hyp)).mp h
      unfold high at this
      unfold cross
      linarith
    have cE : (W.erase p).card = _ := Finset.card_erase_of_mem hp
    obtain ⟨r, hr, rmax⟩ := (W.erase p).exists_max_image σ (Finset.card_pos.mp (by omega))
    have cE' : ((W.erase p).erase r).card = _ := Finset.card_erase_of_mem hr
    obtain ⟨q, hq, qmax⟩ :=
      ((W.erase p).erase r).exists_max_image σ (Finset.card_pos.mp (by omega))
    simp only [Finset.mem_erase] at hr hq rmax qmax
    obtain ⟨rp, rW⟩ := hr
    obtain ⟨qr, qp, qW⟩ := hq
    have posq := pos q qW qp
    have posr := pos r rW rp
    -- the three points are not on a line
    have turn : 0 < cross (real p) (real q) (real r) := by
      refine lt_of_le_of_ne (order q r qW qp rW rp (rmax q ⟨qp, qW⟩)) fun z => ?_
      have z' : cross (real p) (real r) (real q) = 0 := by unfold cross at z ⊢; linarith
      have e : high M (real p) (real r) = high M (real p) (real q) :=
        le_antisymm (short M (mem_hull hp) (ver q qW) (mem_hull rW) posq z.symm)
          (short M (mem_hull hp) (ver r rW) (mem_hull qW) posr z')
      have := on_line M _ _ _ posq z.symm
      rw [e, div_self posq.ne', sub_self, zero_smul, zero_add, one_smul] at this
      exact qr (real_inj this).symm
    have dz : Dz ![p, q, r] ≠ 0 := by
      have : (Dz ![p, q, r] : ℝ) = cross (real p) (real q) (real r) := by
        simp [Dz, cross, real]; ring
      have h : (Dz ![p, q, r] : ℝ) ≠ 0 := by rw [this]; exact turn.ne'
      exact_mod_cast h
    have last : CanCut (T ![p, q, r]) := triangle _ _ rfl dz
    have pR : p ∈ W.erase r := Finset.mem_erase.mpr ⟨rp.symm, hp⟩
    have qR : q ∈ W.erase r := Finset.mem_erase.mpr ⟨qr, qW⟩
    have inT (i : Fin 3) : real (![p, q, r] i) ∈ T ![p, q, r] :=
      vertex_mem (fun i => real (![p, q, r] i)) i
    have Tsub : T ![p, q, r] ⊆ hull W := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨i, rfl⟩
      fin_cases i
      exacts [mem_hull hp, mem_hull qW, mem_hull rW]
    -- the rest lies on the other side of the line through `p` and `q`
    have rest : ∀ x ∈ hull (W.erase r), cross (real p) (real q) x ≤ 0 := by
      refine hull_side _ (cross_aff _ _) ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨xr, xW⟩ := Finset.mem_erase.mp hx
      by_cases xp : x = p
      · subst xp; simp [cross]
      · have := order x q xW xp qW qp (qmax x ⟨xr, xp, xW⟩)
        unfold cross at this ⊢; linarith
    have upper : ∀ x ∈ T ![p, q, r], 0 ≤ cross (real p) (real q) x := by
      intro x hx
      have := hull_side (fun x => -cross (real p) (real q) x)
        (fun x y s t h => by rw [cross_aff _ _ _ _ _ _ h]; ring) (S := range
          fun i => real (![p, q, r] i)) ?_ x hx
      · linarith
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · simp [cross]
      · simp [cross]; linarith
      · simpa using turn.le
    have union : hull W = hull (W.erase r) ∪ T ![p, q, r] := by
      refine subset_antisymm ?_ (union_subset (hull_mono (Finset.erase_subset _ _)) Tsub)
      intro x hx
      have ins : (real '' W : Set V) = insert (real r) (real '' (W.erase r : Finset Z)) := by
        rw [← image_insert_eq, ← Finset.coe_insert, Finset.insert_erase rW]
      rw [hull, ins, convexHull_insert (s := real '' ((W.erase r : Finset Z) : Set Z))
        ⟨real p, mem_image_of_mem real pR⟩, mem_convexJoin] at hx
      obtain ⟨_, rfl, y, hy, xseg⟩ := hx
      have fy := rest y hy
      -- the point `z` where the way from `y` to `r` crosses the line
      set F := cross (real p) (real q) with hF
      let l := F (real r) / (F (real r) - F y)
      have den : 0 < F (real r) - F y := by linarith
      have l0 : 0 < l := div_pos turn den
      have l1 : l ≤ 1 := (div_le_one den).mpr (by linarith)
      have hl : l * (F (real r) - F y) = F (real r) := div_mul_cancel₀ _ den.ne'
      let z := l • y + (1 - l) • real r
      have Fz : F z = 0 := by
        rw [hF, cross_aff _ _ _ _ _ _ (by ring), ← hF]; linarith
      have zW : z ∈ hull W := convex_convexHull ℝ _ (hull_mono (Finset.erase_subset _ _) hy)
        (mem_hull rW) l0.le (by linarith) (by ring)
      have low : 0 ≤ high M (real p) z := by
        have := hull_side (fun x => -high M (real p) x)
          (fun x y s t h => by rw [high_aff _ _ _ _ _ _ h]; ring) (S := real '' W) ?_ z zW
        · linarith
        rintro _ ⟨x, hx, rfl⟩
        by_cases xp : x = p
        · subst xp; simp [high]
        · linarith [pos x hx xp]
      have top := short M (mem_hull hp) (ver q qW) zW posq Fz
      have zpq := on_line M _ _ _ posq Fz
      -- it lies between `p` and `q`
      have inner {A : Set V} (hA : Convex ℝ A) (h1 : real p ∈ A) (h2 : real q ∈ A) : z ∈ A := by
        rw [zpq]
        exact hA h1 h2 (by have := (div_le_one posq).mpr top; linarith)
          (div_nonneg low posq.le) (by ring)
      have zR : z ∈ hull (W.erase r) :=
        inner (convex_convexHull ℝ _) (mem_hull pR) (mem_hull qR)
      have zT : z ∈ T ![p, q, r] := inner (convex_convexHull ℝ _) (inT 0) (inT 1)
      obtain ⟨a, c, a0, c0, ac, rfl⟩ := xseg
      obtain rfl : a = 1 - c := by linarith
      by_cases cl : c ≤ l
      · right
        have : (1 - c) • real r + c • y = (1 - c / l) • real r + (c / l) • z := by
          have : c / l * l = c := div_mul_cancel₀ _ l0.ne'
          have e : (c / l) • z = c • y + (c / l - c) • real r := by
            simp only [z, smul_add, smul_smul, this]
            congr 2; linear_combination -this
          rw [e]; module
        rw [this]
        exact convex_convexHull ℝ _ (inT 2) zT (by have := (div_le_one l0).mpr cl; linarith)
          (by positivity) (by ring)
      · left
        push Not at cl
        have d : 0 < 1 - l := by linarith
        have : (1 - c) • real r + c • y
            = ((1 - c) / (1 - l)) • z + (1 - (1 - c) / (1 - l)) • y := by
          have k : (1 - c) / (1 - l) * (1 - l) = 1 - c := div_mul_cancel₀ _ d.ne'
          have e : ((1 - c) / (1 - l)) • z
              = ((1 - c) / (1 - l) - (1 - c)) • y + (1 - c) • real r := by
            simp only [z, smul_add, smul_smul, k]
            congr 2; linear_combination -k
          rw [e]; module
        rw [this]
        exact convex_convexHull ℝ _ zR hy (by positivity)
          (by have := (div_le_one d).mpr (by linarith : 1 - c ≤ 1 - l); linarith) (by ring)
    have cR : (W.erase r).card = _ := Finset.card_erase_of_mem rW
  · -- only one triangle
    have two : ({p, q} : Finset Z) = W.erase r := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | h
        · exact pR
        · rw [Finset.mem_singleton.mp h]; exact qR
      · rw [cR, Finset.card_pair qp.symm]; omega
    have : hull (W.erase r) ⊆ T ![p, q, r] := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rw [← two]
      rintro _ ⟨x, hx, rfl⟩
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact inT 0
      · rw [Finset.mem_singleton.mp h]; exact inT 1
    rw [union, union_eq_self_of_subset_left this]
    exact last
  · have first := ih (W.erase r) (by omega) pR
      (fun x hx => pos x (Finset.mem_of_mem_erase hx)) (vertices_mono (Finset.erase_subset _ _) ver)
    have dis : Disjoint (interior (hull (W.erase r))) (interior (T ![p, q, r])) := by
      refine sides (cross (real p) (real q)) ![-(real q 1 - real p 1), real q 0 - real p 0]
        ((real q 0 - real p 0) ^ 2 + (real q 1 - real p 1) ^ 2) ?_ ?_ rest upper
      · intro z
        have h0 : real q 0 - real p 0 = 0 := by nlinarith [sq_nonneg (real q 1 - real p 1)]
        have h1 : real q 1 - real p 1 = 0 := by nlinarith [sq_nonneg (real q 0 - real p 0)]
        unfold cross at turn
        rw [h0, h1] at turn; simp at turn
      · intro x t; simp [cross]; ring
    rw [union, union_eq_iUnion]
    refine glue _ (fun b => by cases b; exacts [last, first]) ?_
    intro i j ij
    cases i <;> cases j
    exacts [absurd rfl ij, dis.symm, dis, absurd rfl ij]

/-- A polygon with interior points can be cut. -/
theorem polygon (S : Finset Z) (hS : (interior (hull S)).Nonempty) : CanCut (hull S) := by
  classical
  let E : Finset Z := S.filter fun p => real p ∈ (hull S).extremePoints ℝ
  have imE : real '' E = (hull S).extremePoints ℝ := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩; exact (Finset.mem_filter.mp hp).2
    · intro hx
      obtain ⟨p, hp, rfl⟩ := extremePoints_convexHull_subset hx
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, hx⟩, rfl⟩
  -- a polytope is the convex hull of its vertices
  have eq : hull E = hull S := by
    have := closure_convexHull_extremePoints (E := V) (s := hull S)
      ((S.finite_toSet.image real).isCompact_convexHull ℝ) (convex_convexHull ℝ _)
    rw [← imE] at this
    rw [← this]
    exact (((E.finite_toSet.image real).isCompact_convexHull ℝ).isClosed.closure_eq).symm
  rw [← eq] at hS ⊢
  have ver : Vertices E := fun p hp => by rw [eq]; exact (Finset.mem_filter.mp hp).2
  -- there are at least three vertices, because the area is not 0
  have three : 3 ≤ E.card := by
    by_contra! small
    have flat (a c : Z) (h : ∀ x ∈ E, x = a ∨ x = c) : False := by
      have sub : hull E ⊆ T ![a, c, c] := by
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro _ ⟨x, hx, rfl⟩
        rcases h x hx with rfl | rfl
        · exact vertex_mem (fun i => real (![x, c, c] i)) 0
        · exact vertex_mem (fun i => real (![a, x, x] i)) 1
      have zero : volume (T ![a, c, c]) = 0 := by
        have : D (fun i => real (![a, c, c] i)) = 0 := by simp [D]
        rw [T, area, this]; simp
      exact (isOpen_interior.measure_pos volume hS).ne'
        (measure_mono_null (interior_subset.trans sub) zero)
    interval_cases h : E.card
    · exact flat 0 0 (by simp [Finset.card_eq_zero.mp h])
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
      exact flat a a (by rw [ha]; simp)
    · obtain ⟨a, c, -, ha⟩ := Finset.card_eq_two.mp h
      exact flat a c (by rw [ha]; simp)
  -- a linear function that takes its least value on `E` only once
  let N : ℤ := 1 + 2 * ∑ x ∈ E, |x 1|
  have bound (x) (hx : x ∈ E) : |x 1| ≤ ∑ x ∈ E, |x 1| :=
    Finset.single_le_sum (f := fun x : Z => |x 1|) (fun _ _ => abs_nonneg _) hx
  obtain ⟨p, hp, min⟩ := E.exists_min_image (fun x => N * x 0 + x 1)
    (Finset.card_pos.mp (by omega))
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' three
  refine fan p N n E hn hp (fun x hx xp => ?_) ver
  have le := min x hx
  have ne : N * x 0 + x 1 ≠ N * p 0 + p 1 := by
    intro e
    have b1 := abs_le.mp (bound x hx)
    have b2 := abs_le.mp (bound p hp)
    have small : |x 1 - p 1| < N := by rw [abs_lt]; constructor <;> omega
    have h1 : x 1 - p 1 = 0 :=
      Int.eq_zero_of_abs_lt_dvd ⟨p 0 - x 0, by linear_combination e⟩ small
    have N0 : N ≠ 0 := by have := abs_nonneg (x 1 - p 1); omega
    have h0 : x 0 = p 0 := mul_left_cancel₀ N0 (by linarith)
    apply xp; funext i; fin_cases i
    · exact h0
    · simpa [sub_eq_zero] using h1
  have : 0 < N * (x 0 - p 0) + (x 1 - p 1) := by
    have := lt_of_le_of_ne le ne.symm; linarith
  unfold high real; exact_mod_cast this

/-- The number of the triangles is twice the area. -/
theorem number {P : Set V} {n : ℕ} {t : Fin n → Fin 3 → Z} (h : Cut P n t) :
    (n : ℝ) = 2 * (volume P).toReal := by
  obtain ⟨ar, cov, dis⟩ := h
  have conv (k) : Convex ℝ (T (t k)) := convex_convexHull ℝ _
  have ae : Pairwise (AEDisjoint volume on fun k => T (t k)) := by
    intro k l kl
    refine measure_mono_null (t := frontier (T (t k)) ∪ frontier (T (t l))) ?_
      (measure_union_null ((conv k).addHaar_frontier _) ((conv l).addHaar_frontier _))
    rintro x ⟨xk, xl⟩
    by_contra h
    simp only [mem_union, not_or, frontier, mem_sdiff, not_and, not_not] at h
    exact Set.disjoint_left.mp (dis kl) (h.1 (subset_closure xk)) (h.2 (subset_closure xl))
  rw [cov, measure_iUnion₀ ae fun k => (conv k).nullMeasurableSet _, tsum_fintype]
  simp only [(ar _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_natCast]
  ring

/-- `geo.lattice-polytopes.unimodular.proof`: (a) a lattice triangle without further lattice points
has the area 1/2; (b) every lattice polygon can be cut into lattice triangles of area 1/2 with
disjoint interiors, and their number is always twice the area. -/
theorem unimodular :
    (∀ t : Fin 3 → Z, Dz t ≠ 0 → (∀ z : Z, real z ∈ T t → ∃ i, z = t i) →
      volume (T t) = ENNReal.ofReal (1 / 2)) ∧
    ∀ S : Finset Z, (interior (convexHull ℝ (real '' S))).Nonempty →
      (∃ n t, Cut (convexHull ℝ (real '' S)) n t) ∧
      ∀ n t, Cut (convexHull ℝ (real '' S)) n t →
        (n : ℝ) = 2 * (volume (convexHull ℝ (real '' S))).toReal :=
  ⟨smallest, fun S hS => ⟨polygon S hS, fun _ _ h => number h⟩⟩

end Arche.Lessons.LatticePolytopes.Unimodular
