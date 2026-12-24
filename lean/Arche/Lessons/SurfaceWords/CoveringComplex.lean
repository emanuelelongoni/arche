import Arche.Lessons.SurfaceWords.Plans

/-! top.surfaces.coverings.proof, Step 1, the combinatorial part: coverings of complexes.

A covering with finitely many sheets is given by the points `Fib v` over each vertex `v` and by the way `t v w` in
which they are joined over the edge from `v` to `w` (`Transport`); over a triangle the ways agree. The copies
of the simplices of `K` form a simplicial complex `total` on the points over the vertices. No subdivision is
needed: two copies with the same vertices have the same image in `K`, and they are equal, because each point
over a vertex lies in exactly one copy of each simplex. `isSurface`, `chi_eq` and `orientable` are the claims. -/

open Finset
open Arche.Lessons.SurfaceWords.Complexes Arche.Lessons.SurfaceWords.Plans
namespace Arche.Lessons.SurfaceWords.CoveringComplex
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [DecidableEq V] {K : Finset (Finset V)} {Fib : V → Type*}

/-- The points over the vertices, and how the edges join them. -/
structure Transport (K : Finset (Finset V)) (Fib : V → Type*) where
  t : ∀ v w, Fib v → Fib w
  refl : ∀ v x, t v v x = x
  symm : ∀ v w, (graph K).Adj v w → ∀ x, t w v (t v w x) = x
  tri : ∀ v w u, Tri K v w u → ∀ x, t w u (t v w x) = t v u x

variable [Fintype V] [∀ v, Fintype (Fib v)] (τ : Transport K Fib)

/-- The complex of the copies of the simplices of `K`. -/
def total : Finset (Finset (Σ v, Fib v)) := univ.filter fun s =>
  s ≠ ∅ ∧ s.image Sigma.fst ∈ K ∧ ∀ a ∈ s, ∀ b ∈ s, τ.t a.1 b.1 a.2 = b.2

/-- The copy of `s` with the point `x` over the vertex `v`. -/
def lift (s : Finset V) (v : V) (x : Fib v) : Finset (Σ v, Fib v) := s.image fun w => ⟨w, τ.t v w x⟩

variable {τ}

lemma mem_total {s : Finset (Σ v, Fib v)} : s ∈ total τ ↔
    s ≠ ∅ ∧ s.image Sigma.fst ∈ K ∧ ∀ a ∈ s, ∀ b ∈ s, τ.t a.1 b.1 a.2 = b.2 := by simp [total]

omit [Fintype V] [∀ v, Fintype (Fib v)] in
/-- The ways inside one simplex agree. -/
lemma comp (s : IsSurface K) {r : Finset V} (hr : r ∈ K) {v w u : V} (hv : v ∈ r) (hw : w ∈ r) (hu : u ∈ r)
    (x : Fib v) : τ.t w u (τ.t v w x) = τ.t v u x := by
  by_cases vw : v = w
  · subst vw; rw [τ.refl]
  by_cases wu : w = u
  · subst wu; rw [τ.refl]
  have sub {q : Finset V} (h : q ⊆ r) (h' : q ≠ ∅) := s.down r hr q h h'
  by_cases vu : v = u
  · subst vu
    rw [τ.refl]
    exact τ.symm v w ⟨vw, sub (by simp [insert_subset_iff, hv, hw]) (by simp)⟩ x
  · exact τ.tri v w u ⟨vw, vu, wu, sub (by simp [insert_subset_iff, hv, hw, hu]) (by simp)⟩ x

omit [Fintype V] [∀ v, Fintype (Fib v)] in
lemma image_lift (r : Finset V) (v : V) (x : Fib v) : (lift τ r v x).image Sigma.fst = r := by
  ext w; simp [lift]

lemma lift_mem (s : IsSurface K) {r : Finset V} (hr : r ∈ K) {v : V} (hv : v ∈ r) (x : Fib v) :
    lift τ r v x ∈ total τ ∧ ⟨v, x⟩ ∈ lift τ r v x := by
  refine ⟨mem_total.mpr ⟨?_, by rwa [image_lift], ?_⟩, mem_image.mpr ⟨v, hv, by rw [τ.refl]⟩⟩
  · exact (Finset.Nonempty.image ⟨v, hv⟩ _).ne_empty
  · intro a ha b hb
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ha
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
    exact comp s hr hv hw hu x

/-- Each point over a vertex lies in exactly one copy of each simplex at the vertex. -/
lemma eq_lift {s : Finset (Σ v, Fib v)} (h : s ∈ total τ) {a : Σ v, Fib v} (ha : a ∈ s) :
    s = lift τ (s.image Sigma.fst) a.1 a.2 := by
  obtain ⟨-, -, h⟩ := mem_total.mp h
  ext b
  constructor
  · intro hb
    exact mem_image.mpr ⟨b.1, mem_image_of_mem _ hb, by rw [h a ha b hb]⟩
  · intro hb
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hw
    rw [h a ha c hc]; exact hc

lemma inj_on {s : Finset (Σ v, Fib v)} (h : s ∈ total τ) {a b : Σ v, Fib v} (ha : a ∈ s) (hb : b ∈ s)
    (e : a.1 = b.1) : a = b := by
  have := (mem_total.mp h).2.2 a ha b hb
  obtain ⟨v, x⟩ := a
  obtain ⟨w, y⟩ := b
  obtain rfl : v = w := e
  rw [τ.refl] at this
  exact congrArg _ this

lemma card_image {s : Finset (Σ v, Fib v)} (h : s ∈ total τ) : (s.image Sigma.fst).card = s.card :=
  card_image_of_injOn fun _ ha _ hb e => inj_on h ha hb e

lemma adj_iff (s : IsSurface K) {a b : Σ v, Fib v} :
    (graph (total τ)).Adj a b ↔ (graph K).Adj a.1 b.1 ∧ τ.t a.1 b.1 a.2 = b.2 := by
  constructor
  · rintro ⟨ne, h⟩
    refine ⟨⟨fun e => ne (inj_on h (by simp) (by simp) e), ?_⟩, (mem_total.mp h).2.2 a (by simp) b (by simp)⟩
    have := (mem_total.mp h).2.1
    rwa [image_insert, image_singleton] at this
  · rintro ⟨ab, e⟩
    refine ⟨fun h => ab.1 (congrArg _ h), ?_⟩
    have := (lift_mem (τ := τ) s ab.2 (mem_insert_self _ _) a.2).1
    convert this using 1
    simp only [lift, image_insert, image_singleton, τ.refl, e]

lemma tri_iff (s : IsSurface K) {a b c : Σ v, Fib v} : Tri (total τ) a b c ↔
    Tri K a.1 b.1 c.1 ∧ τ.t a.1 b.1 a.2 = b.2 ∧ τ.t a.1 c.1 a.2 = c.2 := by
  constructor
  · rintro ⟨ab, ac, bc, h⟩
    have hh := (mem_total.mp h).2.2
    refine ⟨⟨fun e => ab (inj_on h (by simp) (by simp) e), fun e => ac (inj_on h (by simp) (by simp) e),
      fun e => bc (inj_on h (by simp) (by simp) e), ?_⟩, hh a (by simp) b (by simp), hh a (by simp) c (by simp)⟩
    have := (mem_total.mp h).2.1
    rwa [image_insert, image_insert, image_singleton] at this
  · rintro ⟨t, e, e'⟩
    refine ⟨fun h => t.1 (congrArg _ h), fun h => t.2.1 (congrArg _ h), fun h => t.2.2.1 (congrArg _ h), ?_⟩
    have := (lift_mem (τ := τ) s t.2.2.2 (mem_insert_self _ _) a.2).1
    convert this using 1
    simp only [lift, image_insert, image_singleton, τ.refl, e, e']

/-- The copies form a complex of the same kind. Near each vertex it looks like `K`. -/
theorem isSurface (s : IsSurface K) (conn : (graph (total τ)).Connected) : IsSurface (total τ) where
  nonempty h := (mem_total.mp h).1 rfl
  vertex a := by
    have := (lift_mem (τ := τ) s (s.vertex a.1) (mem_singleton_self _) a.2).1
    convert this using 1
    simp only [lift, image_singleton, τ.refl]
  down q hq r sub ne := by
    obtain ⟨-, h1, h2⟩ := mem_total.mp hq
    refine mem_total.mpr ⟨ne, s.down _ h1 _ (image_subset_image sub) ?_, fun a ha b hb => h2 a (sub ha) b (sub hb)⟩
    exact fun e => ne (image_eq_empty.mp e)
  dim q hq := by rw [← card_image hq]; exact s.dim _ (mem_total.mp hq).2.1
  conn := conn
  link a := by
    obtain ⟨k, c, inj, nb, tri⟩ := s.link a.1
    refine ⟨k, fun i => ⟨c i, τ.t a.1 (c i) a.2⟩, fun i j e => inj (congrArg Sigma.fst e), fun b => ?_, fun i j ij => ?_⟩
    · rw [adj_iff s, ← nb]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨⟨i, rfl⟩, rfl⟩
      · obtain ⟨w, y⟩ := b
        rintro ⟨⟨i, rfl⟩, e⟩
        exact ⟨i, congrArg _ e⟩
    · rw [← tri i j ij]
      have ai (i) : a.1 ≠ c i := ((nb _).mp ⟨i, rfl⟩).1
      have t1 : Tri K a.1 (c i) (c j) ↔ {a.1, c i, c j} ∈ K := ⟨fun h => h.2.2.2, fun h => ⟨ai i, ai j, inj.ne ij, h⟩⟩
      rw [← t1]
      constructor
      · intro h
        exact ((tri_iff s).mp ⟨fun e => ai i (congrArg Sigma.fst e), fun e => ai j (congrArg Sigma.fst e),
          fun e => ij (inj (congrArg Sigma.fst e)), h⟩).1
      · intro h
        exact ((tri_iff s (a := a) (b := ⟨c i, τ.t a.1 (c i) a.2⟩) (c := ⟨c j, τ.t a.1 (c j) a.2⟩)).mpr
          ⟨h, rfl, rfl⟩).2.2.2

/-- With `d` sheets each simplex has `d` copies. -/
lemma card_level (s : IsSurface K) {d : ℕ} (hd : ∀ v, Fintype.card (Fib v) = d) (m : ℕ) :
    ((total τ).filter fun q => q.card = m).card = d * (K.filter fun q => q.card = m).card := by
  rw [card_eq_sum_card_fiberwise (f := fun q => q.image Sigma.fst) (t := K.filter fun q => q.card = m),
    sum_const_nat (m := d), mul_comm]
  · intro r hr
    obtain ⟨hr, hm⟩ := mem_filter.mp hr
    obtain ⟨v, hv⟩ : r.Nonempty := ne_empty_iff_nonempty.mp fun e => s.nonempty (e ▸ hr)
    rw [← hd v, ← card_univ, eq_comm]
    refine card_bij (fun x _ => lift τ r v x) (fun x _ => ?_) (fun x _ y _ e => ?_) (fun q hq => ?_)
    · have h := (lift_mem (τ := τ) s hr hv x).1
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨h, ?_⟩, image_lift _ _ _⟩
      rw [← card_image h, image_lift, hm]
    · have h1 := lift_mem (τ := τ) s hr hv x
      have h2 := (lift_mem (τ := τ) s hr hv y).2
      rw [← e] at h2
      exact eq_of_heq (Sigma.mk.inj (inj_on h1.1 h1.2 h2 rfl)).2
    · obtain ⟨hq, e⟩ := mem_filter.mp hq
      obtain ⟨hq, -⟩ := mem_filter.mp hq
      obtain ⟨a, ha, rfl⟩ := mem_image.mp (e.symm ▸ hv)
      exact ⟨a.2, mem_univ _, by rw [← e]; exact (eq_lift hq ha).symm⟩
  · intro q hq
    obtain ⟨hq, hm⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_total.mp hq).2.1, by rw [card_image hq, hm]⟩

theorem chi_eq (s : IsSurface K) {d : ℕ} (hd : ∀ v, Fintype.card (Fib v) = d) : chi (total τ) = d * chi K := by
  unfold chi edges triangles
  rw [card_level s hd, card_level s hd, Fintype.card_sigma, Finset.sum_congr rfl fun v _ => hd v, sum_const,
    card_univ, smul_eq_mul]
  push_cast; ring

/-- An orientation of the triangles can be lifted. -/
theorem orientable (s : IsSurface K) (h : Orientable K) : Orientable (total τ) := by
  obtain ⟨ω, o, co⟩ := h
  refine ⟨fun a b c => ω a.1 b.1 c.1, fun a b c t => o _ _ _ ((tri_iff s).mp t).1, fun a b x y xy tx ty => ?_⟩
  obtain ⟨tx, -, ex⟩ := (tri_iff s).mp tx
  obtain ⟨ty, -, ey⟩ := (tri_iff s).mp ty
  refine co _ _ _ _ (fun e => xy ?_) tx ty
  obtain ⟨x, u⟩ := x
  obtain ⟨y, w⟩ := y
  obtain rfl : x = y := e
  exact congrArg _ (ex.symm.trans ey)

end
end Arche.Lessons.SurfaceWords.CoveringComplex
