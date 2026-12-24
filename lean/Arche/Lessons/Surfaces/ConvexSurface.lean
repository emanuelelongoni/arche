import Arche.Lessons.Surfaces.Legendre

/-! Euler's formula for the triangulated surface of a convex polyhedron. The cones from an inner
point over the triangles fill the space, so Legendre's count applies. -/

namespace Arche.Lessons.Surfaces.ConvexSurface
open Real Set Filter Topology MeasureTheory Shared Girard Legendre
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- `K` divides the surface of the convex polyhedron `P` into triangles. -/
structure Surface (P : Set Space) (K : Geometry.SimplicialComplex ℝ Space) : Prop where
  /-- `P` is the convex hull of finitely many points, not all in one plane. -/
  polytope : ∃ s : Finset Space, P = convexHull ℝ s
  solid : (interior P).Nonempty
  finite : K.faces.Finite
  space : K.space = frontier P
  /-- Every corner and every side belongs to a triangle, and there are no larger simplices. -/
  triangles : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3

variable {P : Set Space} {K : Geometry.SimplicialComplex ℝ Space}

variable (K) in
abbrev Corner := {v : Space // {v} ∈ K.faces}
variable (K) in
abbrev Side := {s : Finset Space // s ∈ K.faces ∧ s.card = 2}
variable (K) in
abbrev Tri := {t : Finset Space // t ∈ K.faces ∧ t.card = 3}

/-! ### The corners of a triangle in some order -/

def pt (t : Tri K) (i : Fin 3) : Space := (t.1.equivFinOfCardEq t.2.2).symm i
lemma pt_mem (t : Tri K) (i : Fin 3) : pt t i ∈ t.1 := ((t.1.equivFinOfCardEq t.2.2).symm i).2
lemma pt_inj (t : Tri K) : Function.Injective (pt t) :=
  Subtype.val_injective.comp (t.1.equivFinOfCardEq t.2.2).symm.injective
lemma pt_surj (t : Tri K) {y : Space} (hy : y ∈ t.1) : ∃ i, pt t i = y :=
  ⟨t.1.equivFinOfCardEq t.2.2 ⟨y,hy⟩,by simp [pt]⟩
lemma pt_aff (t : Tri K) : AffineIndependent ℝ (pt t) :=
  (K.indep t.2.1).comp_embedding (t.1.equivFinOfCardEq t.2.2).symm.toEmbedding
lemma pt_range (t : Tri K) : range (pt t) = (t.1 : Set Space) := by
  ext y; exact ⟨fun ⟨i,h⟩ => h ▸ pt_mem t i,fun h => pt_surj t h⟩
lemma pt_sum {M : Type} [AddCommMonoid M] (t : Tri K) (f : Space → M) :
    ∑ y ∈ t.1, f y = ∑ i, f (pt t i) := by
  rw [← Finset.sum_coe_sort]
  exact (Equiv.sum_comp (t.1.equivFinOfCardEq t.2.2).symm fun y : t.1 => f y).symm

def corner (t : Tri K) (i : Fin 3) : Corner K :=
  ⟨pt t i,K.down_closed t.2.1 (Finset.singleton_subset_iff.mpr (pt_mem t i)) (by simp)⟩

lemma weights (t : Tri K) {x : Space} (hx : x ∈ convexHull ℝ (t.1 : Set Space)) :
    ∃ r : Fin 3 → ℝ, (∀ i, 0 ≤ r i) ∧ ∑ i, r i = 1 ∧ ∑ i, r i • pt t i = x := by
  obtain ⟨w,h0,h1,h2⟩ := Finset.mem_convexHull'.mp hx
  rw [pt_sum] at h1 h2
  exact ⟨fun i => w (pt t i),fun i => h0 _ (pt_mem t i),h1,h2⟩

/-! ### The gauge of the polyhedron from an inner point -/

/-- A function that measures along each ray from `o` how far the surface is. -/
structure Gauge (P : Set Space) (o : Space) (γ : Space → ℝ) : Prop where
  one : ∀ z, γ z = 1 ↔ o+z ∈ frontier P
  scale : ∀ (r : ℝ) (z : Space), 0 ≤ r → γ (r•z) = r*γ z
  pos : ∀ z, z ≠ 0 → 0 < γ z

lemma exists_gauge (h : Surface P K) {o : Space} (ho : o ∈ interior P) : ∃ γ, Gauge P o γ := by
  obtain ⟨s,rfl⟩ := h.polytope
  have cv : Convex ℝ (convexHull ℝ (s : Set Space)) := convex_convexHull ℝ _
  have cp : IsCompact (convexHull ℝ (s : Set Space)) := s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  let Q : Set Space := (Homeomorph.addLeft o) ⁻¹' convexHull ℝ (s : Set Space)
  have cQ : Convex ℝ Q := cv.translate_preimage_right o
  have nQ : Q ∈ 𝓝 0 := (Homeomorph.addLeft o).continuous.continuousAt.preimage_mem_nhds (by
    simpa using mem_interior_iff_mem_nhds.mp ho)
  have bQ : Bornology.IsVonNBounded ℝ Q := (NormedSpace.isVonNBounded_iff ℝ).mpr
    ((Homeomorph.addLeft o).isCompact_preimage.mpr cp).isBounded
  refine ⟨gauge Q,fun z => ?_,fun r z hr => gauge_smul_of_nonneg hr z,fun z hz =>
    (gauge_pos (absorbent_nhds_zero nQ) bQ).mpr hz⟩
  rw [gauge_eq_one_iff_mem_frontier cQ nQ,← (Homeomorph.addLeft o).preimage_frontier]
  rfl

section Rays
variable (h : Surface P K) {o : Space} {γ : Space → ℝ} (g : Gauge P o γ)
include h g

/-- A point of the cone over a triangle, divided by the sum of its coordinates, lies in the
triangle. -/
lemma onTriangle (t : Tri K) {r : Fin 3 → ℝ} (hr : ∀ i, 0 ≤ r i) {z : Space}
    (hz : z = ∑ i, r i • (pt t i-o)) (z0 : z ≠ 0) :
    γ z = ∑ i, r i ∧ o+(γ z)⁻¹•z ∈ convexHull ℝ (t.1 : Set Space) := by
  let s := ∑ i, r i
  have s0 : 0 < s := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hr i) fun e => z0 ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hr i).mp e.symm
    rw [hz]; exact Finset.sum_eq_zero fun i hi => by rw [this i hi,zero_smul]
  have mem : o+s⁻¹•z ∈ convexHull ℝ (t.1 : Set Space) := by
    have e : o+s⁻¹•z = ∑ i, (s⁻¹*r i)•pt t i := by
      have : ∑ i, r i • (pt t i-o) = ∑ i, r i•pt t i-s•o := by
        simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]; rfl
      rw [hz,this,smul_sub,smul_smul,inv_mul_cancel₀ s0.ne',one_smul,Finset.smul_sum]
      simp only [smul_smul]; abel
    rw [e]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => by have := hr i; positivity) ?_
      fun i _ => subset_convexHull ℝ _ (pt_mem t i)
    rw [← Finset.mul_sum]; exact inv_mul_cancel₀ s0.ne'
  have on : γ (s⁻¹•z) = 1 := (g.one _).mpr (h.space ▸ K.convexHull_subset_space t.2.1 mem)
  rw [g.scale _ _ (by positivity)] at on
  have e : γ z = s := by field_simp at on; exact on
  exact ⟨e,by rw [e]; exact mem⟩

/-- The vectors from an inner point to the corners of a triangle are independent. -/
lemma independent (t : Tri K) : LinearIndependent ℝ fun i => pt t i-o := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  by_cases hs : ∑ i, w i = 0
  · have e : ∑ i, w i•pt t i = 0 := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hs,zero_smul,sub_zero] at hw
      exact hw
    exact fun i => affineIndependent_iff.mp (pt_aff t) Finset.univ w hs e i (Finset.mem_univ i)
  exfalso
  -- Otherwise the point `(1+τ)m` would lie in the triangle together with its centre `m`.
  let v := (∑ i, w i)⁻¹
  let m : Space := ∑ i, (1/3:ℝ)•(pt t i-o)
  have small : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ i, 0 ≤ (1+τ)/3-τ*v*w i := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous fun τ : ℝ => (1+τ)/3-τ*v*w i := by fun_prop
    have : ∀ᶠ τ in 𝓝 (0:ℝ), 0 < (1+τ)/3-τ*v*w i :=
      c.continuousAt.eventually_const_lt (by norm_num)
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ => le_of_lt
  obtain ⟨τ,hτ,pos⟩ := (small.and self_mem_nhdsWithin).exists
  have pos : 0 < τ := pos
  have conv1 : ∀ r : Fin 3 → ℝ, (∀ i, 0 ≤ r i) → ∑ i, r i = 1 → γ (∑ i, r i•(pt t i-o)) = 1 := by
    intro r hr h1
    refine (g.one _).mpr (h.space ▸ K.convexHull_subset_space t.2.1 ?_)
    have e : o+∑ i, r i•(pt t i-o) = ∑ i, r i•pt t i := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,h1,one_smul]; abel
    rw [e]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hr i) h1
      fun i _ => subset_convexHull ℝ _ (pt_mem t i)
  have g1 : γ m = 1 := conv1 _ (fun _ => by norm_num) (by norm_num)
  have g2 := conv1 (fun i => (1+τ)/3-τ*v*w i) hτ (by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,mul_assoc,inv_mul_cancel₀ hs]
    simp; ring)
  have e : ∑ i, ((1+τ)/3-τ*v*w i)•(pt t i-o) = (1+τ)•m := by
    have : ∀ i, ((1+τ)/3-τ*v*w i)•(pt t i-o) =
        (1+τ)•((1/3:ℝ)•(pt t i-o))-(τ*v)•(w i•(pt t i-o)) := by
      intro i; rw [smul_smul,smul_smul,← sub_smul]; congr 1; ring
    simp only [this]
    have z : ∑ i, (τ*v)•(w i•(pt t i-o)) = 0 := by rw [← Finset.smul_sum,hw,smul_zero]
    rw [Finset.sum_sub_distrib,z,sub_zero]
    exact (Finset.smul_sum ..).symm
  rw [e,g.scale _ _ (by positivity),g1] at g2
  linarith

/-! ### The fan -/

omit h g in
/-- Coordinates as triples. -/
def co : Space ≃ₗ[ℝ] Vec where
  toFun x := (x 0,x 1,x 2)
  invFun y := !₂[y.1,y.2.1,y.2.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

omit h g in
lemma third : ∀ i j : Fin 3, j ≠ i → j = i+1 ∨ j = i+2 := by decide

omit h g in
/-- The cone over a triangle in the coordinates `pt`. -/
lemma mem_cone (t : Tri K) (z : Space) :
    co z ∈ cone (co (pt t 0-o)) (co (pt t 1-o)) (co (pt t 2-o)) ↔
      ∃ r : Fin 3 → ℝ, (∀ i, 0 ≤ r i) ∧ z = ∑ i, r i•(pt t i-o) := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,e⟩
    refine ⟨![a,b,c],fun i => by fin_cases i <;> assumption,co.injective ?_⟩
    rw [e,Fin.sum_univ_three,map_add,map_add,map_smul,map_smul,map_smul]; rfl
  · rintro ⟨r,hr,e⟩
    exact ⟨r 0,r 1,r 2,hr 0,hr 1,hr 2,by
      rw [e,Fin.sum_univ_three,map_add,map_add,map_smul,map_smul,map_smul]⟩

lemma det_tri (t : Tri K) : det (co (pt t 0-o)) (co (pt t 1-o)) (co (pt t 2-o)) ≠ 0 := by
  apply det_ne
  have := (independent h g t).map' co.toLinearMap co.ker
  convert this using 1
  ext i <;> fin_cases i <;> rfl

lemma thin (t u : Tri K) (tu : t ≠ u) :
    volume (cone (co (pt t 0-o)) (co (pt t 1-o)) (co (pt t 2-o)) ∩
      cone (co (pt u 0-o)) (co (pt u 1-o)) (co (pt u 2-o))) = 0 := by
  -- The triangle `t` has a corner outside `u`.
  obtain ⟨y,hy,hyu⟩ : ∃ y ∈ t.1, y ∉ u.1 := by
    by_contra! k
    exact tu (Subtype.ext (Finset.eq_of_subset_of_card_le k (by rw [t.2.2,u.2.2])))
  obtain ⟨i,rfl⟩ := pt_surj t hy
  let f (j : Fin 3) : Vec := co (pt t j-o)
  have d : det (f i) (f (i+1)) (f (i+2)) ≠ 0 := by
    have k : det (f 0) (f 1) (f 2) ≠ 0 := det_tri h g t
    fin_cases i
    · exact k
    · change det (f 1) (f 2) (f 0) ≠ 0; rwa [det_cycle]
    · change det (f 2) (f 0) (f 1) ≠ 0; rwa [det_cycle,det_cycle]
  refine measure_mono_null ?_ (plane_null d)
  rintro x ⟨hx,hx'⟩
  obtain ⟨z,rfl⟩ := co.surjective x
  change det (co z) (f (i+1)) (f (i+2)) = 0
  by_cases z0 : z = 0
  · rw [z0,map_zero]; simp [det,dot]
  obtain ⟨r,hr,e⟩ := (mem_cone t z).mp hx
  obtain ⟨r',hr',e'⟩ := (mem_cone u z).mp hx'
  have m := K.inter_subset_convexHull t.2.1 u.2.1
    ⟨(onTriangle h g t hr e z0).2,(onTriangle h g u hr' e' z0).2⟩
  let L : Space →ₗ[ℝ] ℝ :=
    { toFun := fun z => det (co z) (f (i+1)) (f (i+2))
      map_add' := fun x y => by rw [map_add]; exact add_dot _ _ _
      map_smul' := fun r x => by rw [map_smul]; exact smul_dot _ _ _ }
  have sub : convexHull ℝ ((t.1 : Set Space) ∩ u.1) ⊆ {x | L x = L o} := by
    refine convexHull_min ?_ (convex_hyperplane L.isLinear _)
    rintro y ⟨hy1,hy2⟩
    obtain ⟨j,rfl⟩ := pt_surj t hy1
    have ji : j ≠ i := by rintro rfl; exact hyu hy2
    have z1 (a b : Vec) : det a a b = 0 := by simp [det,dot,cross]; ring
    have z2 (a b : Vec) : det a b a = 0 := by simp [det,dot,cross]; ring
    have : L (pt t j-o) = 0 := by
      change det (f j) (f (i+1)) (f (i+2)) = 0
      have : j = i+1 ∨ j = i+2 := third i j ji
      rcases this with rfl | rfl
      · exact z1 _ _
      · exact z2 _ _
    rw [map_sub] at this
    exact sub_eq_zero.mp this
  have e := sub m
  change L (o+(γ z)⁻¹•z) = L o at e
  rw [map_add,map_smul,add_eq_left,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (inv_pos.mpr (g.pos z z0)).ne'

lemma ne_o (v : Corner K) : v.1-o ≠ 0 ∧ γ (v.1-o) = 1 := by
  have m : γ (v.1-o) = 1 := by
    rw [g.one,add_sub_cancel,← h.space]
    exact K.subset_space v.2 (by simp)
  refine ⟨fun e => ?_,m⟩
  have := g.scale 0 (v.1-o) le_rfl
  rw [e,smul_zero,zero_mul] at this
  rw [e,this] at m
  exact zero_ne_one m

/-- The cones over the triangles fill the space. -/
def fan : Fan (Corner K) (Tri K) where
  pos v := co (v.1-o)
  tri := corner
  regular := det_tri h g
  cover x hx := by
    obtain ⟨z,rfl⟩ := co.surjective x
    have z0 : z ≠ 0 := by rintro rfl; exact hx (map_zero _)
    have p := g.pos z z0
    have on : o+(γ z)⁻¹•z ∈ K.space := by
      rw [h.space,← g.one,g.scale _ _ (by positivity),inv_mul_cancel₀ p.ne']
    obtain ⟨s,hs,ms⟩ := Geometry.SimplicialComplex.mem_space_iff.mp on
    obtain ⟨t,ht,st,ct⟩ := h.triangles s hs
    obtain ⟨r,hr,h1,h2⟩ := weights ⟨t,ht,ct⟩ (convexHull_mono (by exact_mod_cast st) ms)
    refine ⟨⟨t,ht,ct⟩,(mem_cone _ z).mpr ⟨fun i => γ z*r i,fun i =>
      mul_nonneg p.le (hr i),?_⟩⟩
    have e : ∑ i, (γ z*r i)•(pt ⟨t,ht,ct⟩ i-o) = γ z•(∑ i, r i•pt ⟨t,ht,ct⟩ i-o) := by
      rw [Finset.sum_congr rfl fun i _ => mul_smul (γ z) (r i) _,← Finset.smul_sum]
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,h1,one_smul]
    rw [e,h2,add_sub_cancel_left,smul_smul,mul_inv_cancel₀ p.ne',one_smul]
  thin := thin h g
  corner v t m := by
    obtain ⟨r,hr,e⟩ := (mem_cone t _).mp m
    obtain ⟨n0,n1⟩ := ne_o h g v
    have k := (onTriangle h g t hr e n0).2
    rw [n1,inv_one,one_smul,add_sub_cancel] at k
    have k2 := K.inter_subset_convexHull v.2 t.2.1 ⟨subset_convexHull ℝ _ (by simp),k⟩
    have ne : ((({v.1} : Finset Space) : Set Space) ∩ t.1).Nonempty :=
      convexHull_nonempty_iff.mp ⟨_,k2⟩
    obtain ⟨y,hy1,hy2⟩ := ne
    have : y = v.1 := by simpa using hy1
    subst this
    obtain ⟨i,hi⟩ := pt_surj t hy2
    exact ⟨i,Subtype.ext hi⟩

/-- Each side belongs to exactly two triangles. -/
lemma side_two [Fintype (Tri K)] (s : Side K) [DecidablePred fun t : Tri K => s.1 ⊆ t.1] :
    (Finset.univ.filter fun t : Tri K => s.1 ⊆ t.1).card = 2 := by
  obtain ⟨p,q,pq,hs⟩ := Finset.card_eq_two.mp s.2.2
  have hp : p ∈ s.1 := by rw [hs]; simp
  have hq : q ∈ s.1 := by rw [hs]; simp
  refine (fan h g).two (co (p-o)+co (q-o)) (fun t => s.1 ⊆ t.1) (fun t st => ?_) fun t st k => ?_
  · obtain ⟨a,ha⟩ := pt_surj t (st hp)
    obtain ⟨b,hb⟩ := pt_surj t (st hq)
    have ab : a ≠ b := by rintro rfl; exact pq (ha.symm.trans hb)
    have : ∃ i : Fin 3, (a = i+1 ∧ b = i+2) ∨ (a = i+2 ∧ b = i+1) := by
      revert ab; clear ha hb; revert a b; decide
    obtain ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := this
    · exact ⟨i,by rw [← ha,← hb]; rfl⟩
    · exact ⟨i,by rw [← ha,← hb,add_comm]; rfl⟩
  · rw [← map_add] at k
    obtain ⟨r,hr,e⟩ := (mem_cone t _).mp k
    let m : Space := (1/2:ℝ)•p+(1/2:ℝ)•q
    have mz : (1/2:ℝ)•((p-o)+(q-o)) = m-o := by simp only [m]; module
    have ms : m ∈ convexHull ℝ (s.1 : Set Space) :=
      (convex_convexHull ℝ _) (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq)
        (by norm_num) (by norm_num) (by norm_num)
    have g1 : γ (m-o) = 1 := by
      rw [g.one,add_sub_cancel,← h.space]; exact K.convexHull_subset_space s.2.1 ms
    have g2 : γ ((p-o)+(q-o)) = 2 := by
      rw [← mz,g.scale _ _ (by norm_num)] at g1; linarith
    have z0 : (p-o)+(q-o) ≠ 0 := by
      intro e0
      have := g.scale 0 ((p-o)+(q-o)) le_rfl
      rw [e0,smul_zero,zero_mul] at this
      rw [e0,this] at g2; norm_num at g2
    have mt := (onTriangle h g t hr e z0).2
    rw [g2,show (2:ℝ)⁻¹ = 1/2 by norm_num,mz,add_sub_cancel] at mt
    have mi := K.inter_subset_convexHull s.2.1 t.2.1 ⟨ms,mt⟩
    -- The common corners are at most one end of the side.
    have half : (2:ℝ)•m = p+q := by simp only [m]; module
    rcases not_and_or.mp (fun k : p ∈ t.1 ∧ q ∈ t.1 => st (by
      rw [hs]; intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy
      · exact k.1
      · rw [Finset.mem_singleton.mp hy]; exact k.2)) with np | nq
    · have sub : ((s.1 : Set Space) ∩ t.1) ⊆ {q} := by
        rintro y ⟨h1,h2⟩
        rw [hs] at h1
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp h1) with rfl | h1
        · exact (np h2).elim
        · exact h1 |> Finset.mem_singleton.mp
      have : m = q := by simpa using convexHull_mono sub mi
      rw [this,two_smul] at half
      exact pq (add_right_cancel half).symm
    · have sub : ((s.1 : Set Space) ∩ t.1) ⊆ {p} := by
        rintro y ⟨h1,h2⟩
        rw [hs] at h1
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp h1) with rfl | h1
        · rfl
        · rw [Finset.mem_singleton.mp h1] at h2; exact (nq h2).elim
      have : m = p := by simpa using convexHull_mono sub mi
      rw [this,two_smul] at half
      exact pq (add_left_cancel half)
end Rays

end
end Arche.Lessons.Surfaces.ConvexSurface
