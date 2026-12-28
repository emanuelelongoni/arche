import Mathlib

namespace Arche.Lessons.Astra.ClaimsGluingSpaces1.Sides

open Filter Topology Set
open scoped Classical
noncomputable section

abbrev P := ℝ × ℝ
abbrev Space := P × ℝ
abbrev Bit := ZMod 2
lemma twice (x : Bit) : x + x = 0 := by revert x; decide

/-- Projected edges, written from left to right. -/
structure Edge where
  a : P
  b : P
  lt : a.1 < b.1

namespace Edge

def line (e : Edge) (p : P) :=
  e.a.2 + (p.1-e.a.1) / (e.b.1-e.a.1) * (e.b.2-e.a.2)

def onLine (e : Edge) (p : P) : Prop :=
  e.a.1 ≤ p.1 ∧ p.1 ≤ e.b.1 ∧ p.2 = e.line p

def ray (e : Edge) (p : P) : Bit :=
  if e.a.1 ≤ p.1 ∧ p.1 < e.b.1 ∧ p.2 ≤ e.line p then 1 else 0

/-- Local corrections at the endpoints cancel in the sum around each triangle. -/
def correction (v p q : P) : Bit := if v.1 ≤ q.1 ∧ p.2 ≤ v.2 then 1 else 0

def corrected (e : Edge) (p q : P) :=
  e.ray q + correction e.a p q + correction e.b p q

lemma cont (e : Edge) : Continuous e.line := by unfold line; fun_prop

lemma stable (e : Edge) (p : P) (h : ¬e.onLine p) :
    ∀ᶠ q in 𝓝 p, e.corrected p q = e.corrected p p := by
  have lt := e.lt
  have lo {c : ℝ} (hc : c < p.1) : ∀ᶠ q in 𝓝 p, c < q.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hc)
  have hi {c : ℝ} (hc : p.1 < c) : ∀ᶠ q in 𝓝 p, q.1 < c :=
    continuous_fst.continuousAt.eventually (gt_mem_nhds hc)
  have same (ne : p.2 ≠ e.line p) : ∀ᶠ q in 𝓝 p, (q.2 ≤ e.line q ↔ p.2 ≤ e.line p) := by
    rcases lt_or_gt_of_ne ne with l|l
    · filter_upwards [Filter.Tendsto.eventually_lt
        (continuous_snd.tendsto p) (e.cont.tendsto p) l] with q hq
      exact iff_of_true hq.le l.le
    · filter_upwards [Filter.Tendsto.eventually_lt
        (e.cont.tendsto p) (continuous_snd.tendsto p) l] with q hq
      exact iff_of_false (not_le.mpr hq) (not_le.mpr l)
  rcases lt_trichotomy p.1 e.a.1 with a|a|a
  · filter_upwards [hi a] with q hq
    simp [corrected, correction, ray, not_le.mpr a, not_le.mpr hq,
      not_le.mpr (a.trans lt), not_le.mpr (hq.trans lt)]
  · have eq : e.line p = e.a.2 := by simp [line,a]
    have ne : p.2 ≠ e.line p := fun r => h ⟨a.ge, a.le.trans lt.le,r⟩
    filter_upwards [hi (a.le.trans_lt lt), same ne] with q hq he
    simp [corrected, correction, ray, he, eq, a, hq, lt, not_le.mpr lt, not_le.mpr hq]
    exact (twice _).trans (twice _).symm
  rcases lt_trichotomy p.1 e.b.1 with b|b|b
  · filter_upwards [lo a, hi b, same (fun r => h ⟨a.le,b.le,r⟩)] with q hq hq' he
    simp [corrected, correction, ray, he, hq.le, hq', a.le, b, not_le.mpr b, not_le.mpr hq']
  · have eq : e.line p = e.b.2 := by
      simp [line,b,sub_ne_zero.mpr lt.ne']
    have ne : p.2 ≠ e.line p := fun r => h ⟨a.le,b.le,r⟩
    filter_upwards [lo a, same ne] with q hq he
    simp only [corrected, correction, ray, he, eq, hq.le, b, lt.le, true_and,
      lt_self_iff_false, false_and, le_refl, ite_false]
    rcases lt_or_ge q.1 e.b.1 with c|c
    · simp [c, not_le.mpr c, add_comm]
    · simp [c, not_lt.mpr c]
  · filter_upwards [lo b] with q hq
    simp [corrected, correction, ray, not_lt.mpr b.le, not_lt.mpr hq.le, a.le, b.le,
      hq.le, (lt.trans hq).le]

end Edge

/-- In a generic choice of coordinates each triangular face is a graph over
a nondegenerate projected triangle with distinct vertex abscissas. -/
structure Face where
  a : P
  b : P
  c : P
  ab : a.1 < b.1
  bc : b.1 < c.1
  nonflat : b.2 ≠ (Edge.mk a c (ab.trans bc)).line b
  u : ℝ
  v : ℝ
  w : ℝ

namespace Face

def height (t : Face) (p : P) := t.u * p.1 + t.v * p.2 + t.w
def edge (t : Face) : Fin 3 → Edge :=
  ![⟨t.a,t.b,t.ab⟩, ⟨t.b,t.c,t.bc⟩, ⟨t.a,t.c,t.ab.trans t.bc⟩]
def hit (t : Face) (p : P) : Bit := ∑ k, (t.edge k).ray p
lemma sum_corrected (t : Face) (p q : P) :
    ∑ k, (t.edge k).corrected p q = t.hit q := by
  simp [Fin.sum_univ_succ, edge, Edge.corrected, hit]
  generalize Edge.correction t.a p q = a
  generalize Edge.correction t.b p q = b
  generalize Edge.correction t.c p q = c
  refine Eq.trans (b := t.hit q + ((a+a) + (b+b) + (c+c))) ?_ (by simp [twice,hit,Fin.sum_univ_succ,edge])
  simp [hit, Fin.sum_univ_succ,edge]
  abel

lemma stable (t : Face) (p : P) (h : ∀ k, ¬(t.edge k).onLine p) :
    ∀ᶠ q in 𝓝 p, t.hit q = t.hit p := by
  filter_upwards [eventually_all.mpr (fun k => (t.edge k).stable p (h k))] with q hq
  rw [← t.sum_corrected p q, ← t.sum_corrected p p]
  exact Finset.sum_congr rfl fun k _ => hq k

/-- The strict vertical slice between the long side and one short side. -/
def strip (e f : Edge) (p : P) :=
  e.a.1 ≤ p.1 ∧ p.1 < e.b.1 ∧
  ((e.line p < p.2 ∧ p.2 < f.line p) ∨ (f.line p < p.2 ∧ p.2 < e.line p))

private lemma two (a b y : ℝ) (ha : y ≠ a) (hb : y ≠ b) :
    (if y ≤ a then (1:Bit) else 0) + (if y ≤ b then 1 else 0) = 1 ↔
    ((a < y ∧ y < b) ∨ (b < y ∧ y < a)) := by
  rcases lt_or_gt_of_ne ha with ha|ha <;> rcases lt_or_gt_of_ne hb with hb|hb <;>
    simp [ha,hb,ha.le,hb.le,not_lt.mpr ha.le,not_lt.mpr hb.le,
      not_le.mpr ha,not_le.mpr hb,twice]

lemma hit_iff (t : Face) (p : P) (h : ∀ k, ¬(t.edge k).onLine p) :
    t.hit p = 1 ↔ strip (t.edge 0) (t.edge 2) p ∨ strip (t.edge 1) (t.edge 2) p := by
  let a := t.edge 0
  let b := t.edge 1
  let c := t.edge 2
  have ne (k) (ha : (t.edge k).a.1 ≤ p.1) (hb : p.1 < (t.edge k).b.1) :
      p.2 ≠ (t.edge k).line p := fun he => h k ⟨ha,hb.le,he⟩
  rw [hit,Fin.sum_univ_three]
  change a.ray p + b.ray p + c.ray p = 1 ↔ strip a c p ∨ strip b c p
  have e1 : a.a = c.a := rfl
  have e2 : b.a = a.b := rfl
  have e3 : b.b = c.b := rfl
  rcases lt_or_ge p.1 a.a.1 with l|l
  · have r := l.trans a.lt
    simp [Edge.ray,strip,← e1,e2,not_le.mpr l,not_le.mpr r]
  rcases lt_or_ge p.1 b.b.1 with r|r
  · rcases lt_or_ge p.1 a.b.1 with m|m
    · simpa [Edge.ray,strip,← e1,e2,← e3,l,m,r,not_le.mpr m] using
        two (a.line p) (c.line p) p.2 (ne 0 l m) (ne 2 l r)
    · simpa [Edge.ray,strip,← e1,e2,← e3,l,m,r,not_lt.mpr m] using
        two (b.line p) (c.line p) p.2 (ne 1 m r) (ne 2 l r)
  · have u : a.b.1 ≤ p.1 := b.lt.le.trans r
    simp [Edge.ray,strip,← e3,not_lt.mpr r,not_lt.mpr u]

def interior (t : Face) (p : P) : Prop :=
  (strip (t.edge 0) (t.edge 2) p ∨ strip (t.edge 1) (t.edge 2) p) ∧
  ∀ k, ¬(t.edge k).onLine p

def contains (t : Face) (x : Space) : Prop :=
  x.2 = t.height x.1 ∧ (t.interior x.1 ∨ ∃ k, (t.edge k).onLine x.1)

end Face
/-- Each incidence has a distinct mate, with the very same projected
edge and the same height on it. -/
structure Mesh (ι : Type*) where
  face : ι → Face
  mate : ι × Fin 3 → ι × Fin 3
  invol : Function.Involutive mate
  ne : ∀ s, mate s ≠ s
  edge : ∀ s, (face (mate s).1).edge (mate s).2 = (face s.1).edge s.2
  heights : ∀ s p, ((face s.1).edge s.2).onLine p →
    (face (mate s).1).height p = (face s.1).height p

namespace Mesh
variable {ι : Type*} [Fintype ι] (M : Mesh ι)

def above (i : ι) (x : Space) : Bit := if x.2 < (M.face i).height x.1 then 1 else 0
def frozen (x : Space) (q : P) : Bit := ∑ i, M.above i x * (M.face i).hit q
def color (x : Space) := M.frozen x x.1

lemma stable (x : Space) : ∀ᶠ q in 𝓝 x.1, M.frozen x q = M.color x := by
  let e (s : ι × Fin 3) := (M.face s.1).edge s.2
  let d (q : P) (s : ι × Fin 3) :=
    M.above s.1 x * ((e s).corrected x.1 q - (e s).corrected x.1 x.1)
  have good (s : ι × Fin 3) : ∀ᶠ q in 𝓝 x.1, d q s + d q (M.mate s) = 0 := by
    have he : e (M.mate s) = e s := M.edge s
    by_cases h : (e s).onLine x.1
    · have ha : M.above (M.mate s).1 x = M.above s.1 x := by
        unfold above
        rw [M.heights s _ h]
      exact Eventually.of_forall fun q => by simp only [d, he, ha, twice]
    · filter_upwards [(e s).stable x.1 h] with q hq
      simp [d,he,hq]
  filter_upwards [eventually_all.mpr good] with q hq
  have hz : ∑ s, d q s = 0 :=
    Finset.sum_involution (fun s _ => M.mate s) (fun s _ => hq s)
      (fun s _ _ => M.ne s) (fun _ _ => Finset.mem_univ _) (fun s _ => M.invol s)
  rw [Fintype.sum_prod_type] at hz
  simp only [d,e, ← Finset.mul_sum, Finset.sum_sub_distrib, Face.sum_corrected, mul_sub] at hz
  exact sub_eq_zero.mp hz

omit [Fintype ι] in
lemma contribution (i : ι) (x : Space) (h : ¬(M.face i).contains x) :
    ∀ᶠ y in 𝓝 x, M.above i y * (M.face i).hit y.1 =
      M.above i x * (M.face i).hit y.1 := by
  have hc : Continuous (fun y : Space => (M.face i).height y.1) := by
    unfold Face.height; fun_prop
  rcases lt_trichotomy x.2 ((M.face i).height x.1) with a|a|a
  · filter_upwards [(continuous_snd.tendsto x).eventually_lt (hc.tendsto x) a] with y hy
    simp [above,a,hy]
  · have he : ∀ k, ¬((M.face i).edge k).onLine x.1 := fun k hk => h ⟨a,.inr ⟨k,hk⟩⟩
    have z : (M.face i).hit x.1 = 0 := by
      have dz : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
      exact (dz _).resolve_right fun hz => h ⟨a,.inl ⟨((M.face i).hit_iff _ he).mp hz,he⟩⟩
    filter_upwards [(continuous_fst.tendsto x).eventually ((M.face i).stable _ he)] with y hy
    simp [hy,z]
  · filter_upwards [(hc.tendsto x).eventually_lt (continuous_snd.tendsto x) a] with y hy
    simp [above,not_lt.mpr a.le,not_lt.mpr hy.le]

def off (x : Space) := ∀ i, ¬(M.face i).contains x

lemma off_constant (x : Space) (h : M.off x) :
    ∀ᶠ y in 𝓝 x, M.color y = M.color x := by
  filter_upwards [(continuous_fst.tendsto x).eventually (M.stable x),
    eventually_all.mpr (fun i => M.contribution i x (h i))] with y hy hh
  exact (Finset.sum_congr rfl (fun i _ => hh i)).trans hy

lemma jump (i : ι) (x : Space) (he : x.2 = (M.face i).height x.1)
    (hi : (M.face i).interior x.1) (only : ∀ j, j ≠ i → ¬(M.face j).contains x) :
    ∀ᶠ y in 𝓝 x, M.color y + M.above i y = M.color x := by
  have other (j : ι) : ∀ᶠ y in 𝓝 x, j ≠ i →
      M.above j y * (M.face j).hit y.1 = M.above j x * (M.face j).hit y.1 := by
    by_cases e : j = i
    · exact Eventually.of_forall (fun _ h => (h e).elim)
    · exact (M.contribution j x (only j e)).mono fun _ h _ => h
  filter_upwards [(continuous_fst.tendsto x).eventually (M.stable x),
    (continuous_fst.tendsto x).eventually ((M.face i).stable _ hi.2),
    eventually_all.mpr other] with y hy hhit ho
  classical
  rw [← hy]
  unfold color frozen
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => M.above j x * (M.face j).hit y.1) (Finset.mem_univ i)]
  rw [Finset.sum_congr (rfl : Finset.univ.erase i = _) (fun j hj => ho j (Finset.mem_erase.mp hj).1)]
  have z : M.above i x = 0 := by simp [above,he]
  rw [hhit,((M.face i).hit_iff _ hi.2).mpr hi.1,z,zero_mul,zero_add,mul_one,add_right_comm,twice,zero_add]

/-- A crossing in the relative interior of one triangle, at parameter zero.
The sign of the height gap must change, and either direction is allowed. -/
def Crosses (γ : ℝ → Space) : Prop :=
  ContinuousOn γ (Icc (-1) 1) ∧ (∀ t ∈ Icc (-1:ℝ) 1, t ≠ 0 → M.off (γ t)) ∧
  ∃ i, (γ 0).2 = (M.face i).height (γ 0).1 ∧ (M.face i).interior (γ 0).1 ∧
    (∀ j, j ≠ i → ¬(M.face j).contains (γ 0)) ∧
    ∃ ε : ℝ, ε ≠ 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      ((γ t).2 < (M.face i).height (γ t).1 ↔ ε*t < 0)

lemma changes (γ : ℝ → Space) (h : M.Crosses γ) :
    M.color (γ (-1)) ≠ M.color (γ 1) := by
  obtain ⟨cg,offg,i,he,hi,only,ε,ne,sgn⟩ := h
  let toggle (t : ℝ) : Bit := if ε*t < 0 then 1 else 0
  let g (t : ℝ) := M.color (γ t) + toggle t
  have hc : ContinuousOn g (Icc (-1) 1) := by
    intro t ht
    apply (continuousWithinAt_const (b := g t)).congr_of_eventuallyEq _ rfl
    by_cases e : t = 0
    · subst t
      filter_upwards [(cg 0 ht).eventually (M.jump i _ he hi only),sgn.filter_mono nhdsWithin_le_nhds] with u hu hs
      simp only [above,hs] at hu
      simpa [g,toggle] using hu
    · have cc : Continuous (fun u : ℝ => ε*u) := by fun_prop
      have st : ∀ᶠ u in 𝓝 t, toggle u = toggle t := by
        rcases lt_or_gt_of_ne (mul_ne_zero ne e) with ht|ht
        · filter_upwards [(cc.tendsto t).eventually (gt_mem_nhds ht)] with u hu
          simp [toggle,ht,show ε*u < 0 from hu]
        · filter_upwards [(cc.tendsto t).eventually (lt_mem_nhds ht)] with u hu
          simp [toggle,not_lt.mpr ht.le,not_lt.mpr (show 0 < ε*u from hu).le]
      filter_upwards [(cg t ht).eventually (M.off_constant _ (offg t ht e)),st.filter_mono nhdsWithin_le_nhds] with u hu hs
      simp [g,hu,hs]
  have hf := isPreconnected_Icc.constant hc (show (-1:ℝ) ∈ Icc (-1) 1 by norm_num) (show (1:ℝ) ∈ Icc (-1) 1 by norm_num)
  intro heq
  rcases lt_or_gt_of_ne ne with a|a <;> simp [g,heq,toggle,a,not_lt.mpr a.le] at hf

end Mesh
/-- The two subsets of the complement are the fibers of the two colors.
The path is parametrized with its crossing at zero and endpoints at -1, 1. -/
theorem certificate {ι : Type*} [Fintype ι] (M : Mesh ι) :
    ∃ color : Space → ZMod 2,
      (∀ x, M.off x → ∀ᶠ y in 𝓝 x, color y = color x) ∧
      ∀ γ, M.Crosses γ → color (γ (-1)) ≠ color (γ 1) :=
  ⟨M.color, M.off_constant, M.changes⟩

end
end Arche.Lessons.Astra.ClaimsGluingSpaces1.Sides
