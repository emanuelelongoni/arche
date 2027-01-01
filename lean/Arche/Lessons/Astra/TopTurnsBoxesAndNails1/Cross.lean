import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Cross

open Set unitInterval Arche.Lessons.SurfaceWords.PathValues
open Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Shared
open scoped _root_.Topology

variable {E : Set ℂ} {N : Finset ℝ} {r : ℝ} {G : Type*} [Group G]

def crossing (_D : Setup E N r) (p : N) (L R : ℂ → Prop) {x y : space E N}
    (γ : Path x y) (u t v : I) : Prop :=
  u < t ∧ t < v ∧ (γ t).val.re = p.val ∧ 0 < (γ t).val.im ∧
  (∀ s ∈ Icc u v, s ≠ t → γ s ∈ clear E N) ∧
  (∃ a : I, a < t ∧ ∀ s ∈ Ioo a t, L (γ s).val) ∧
  (∃ a : I, t < a ∧ ∀ s ∈ Ioo t a, R (γ s).val)

def Up (D : Setup E N r) (p : N) {x y : space E N} (γ : Path x y) (u t v : I) : Prop :=
  crossing D p (fun z => z.re < p.val) (fun z => p.val < z.re) γ u t v

def Down (D : Setup E N r) (p : N) {x y : space E N} (γ : Path x y) (u t v : I) : Prop :=
  crossing D p (fun z => p.val < z.re) (fun z => z.re < p.val) γ u t v

/-- One convex neighbourhood works over the entire ray, so the short crossing
can change height and deform into the corresponding part of the lap at once. -/
def region (r p : ℝ) : Set ℂ :=
  {z | p-r < z.re ∧ z.re < p+r ∧ 0 < z.im}

lemma region_open (r p : ℝ) : IsOpen (region r p) :=
  (isOpen_lt (continuous_const (y := p-r)) Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re (continuous_const (y := p+r))).inter
      (isOpen_lt (continuous_const (y := 0)) Complex.continuous_im))

lemma region_convex (r p : ℝ) : Convex ℝ (region r p) :=
  (convex_halfSpace_gt Complex.reLm.isLinear (p-r)).inter
    ((convex_halfSpace_lt Complex.reLm.isLinear (p+r)).inter
      (convex_halfSpace_gt Complex.imLm.isLinear 0))

variable (D : Setup E N r) (Φ : Val (space E N) G)
    (safe : ∀ {x y : space E N} (p : Path x y), (∀ t, p t ∈ clear E N) → Φ.val p = 1)
    (p : N)

include D in
lemma region_sub : region r p.val ⊆ space E N := by
  intro z hz
  obtain ⟨hl,hr,hi⟩ := hz
  refine mem_space.mpr ⟨D.vertical (z.re : ℂ) (D.disc _ p.property ?_) z (by simp),?_⟩
  · rw [Metric.mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro q _ eq
    simp [eq] at hi

def liftRegion (D : Setup E N r) (p : N) : C(region r p.val,space E N) :=
  ⟨Set.inclusion (region_sub D p),continuous_inclusion _⟩

lemma off (z : region r p.val) (hz : z.val.re ≠ p.val) : liftRegion D p z ∈ clear E N := by
  intro q hq eq
  change z.val.re = q at eq
  obtain ⟨hl,hr,_⟩ := z.property
  rcases lt_or_gt_of_ne (show q ≠ p.val from eq ▸ hz) with h|h
  · linarith [D.gap q hq p p.property h,D.pos]
  · linarith [D.gap p p.property q hq h,D.pos]

include safe in
lemma trim {x y : space E N} {γ : Path x y} {u t v : I} {L R : ℂ → Prop}
    (h : crossing D p L R γ u t v) :
    ∃ (a b : region r p.val) (β : Path a b), L a.val ∧ R b.val ∧
      Φ.val (γ.subpath u v) = (Φ.comap (liftRegion D p)).val β := by
  obtain ⟨hu,hv,he,hp,clear',⟨l,hl,left⟩,⟨w,hw,right⟩⟩ := h
  have nh : {s : I | (γ s).val ∈ region r p.val} ∈ 𝓝 t :=
    (show Continuous (fun s => (γ s).val) by fun_prop).continuousAt
      ((region_open r p.val).mem_nhds ⟨by linarith [D.pos],by linarith [D.pos],hp⟩)
  obtain ⟨c,d,⟨hc,hd⟩,sub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨u,hu⟩ ⟨v,hv⟩).mp nh
  obtain ⟨i,hi,it⟩ := exists_between (max_lt (max_lt hc hl) hu)
  obtain ⟨j,tj,hj⟩ := exists_between (lt_min (lt_min hd hw) hv)
  obtain ⟨hci,hli,hui⟩ : c < i ∧ l < i ∧ u < i := by simpa [max_lt_iff,and_assoc] using hi
  obtain ⟨hjd,hjw,hjv⟩ : j < d ∧ j < w ∧ j < v := by simpa [lt_min_iff,and_assoc] using hj
  have mem : ∀ s, (γ.subpath i j s).val ∈ region r p.val := by
    intro s
    have H := (γ.range_subpath_of_le i j (it.trans tj).le).subset (mem_range_self s)
    obtain ⟨k,hk,e⟩ := H
    rw [← e]
    exact sub ⟨hci.trans_le hk.1,hk.2.trans_lt hjd⟩
  let a : region r p.val := ⟨(γ i).val,sub ⟨hci,it.trans hd⟩⟩
  let b : region r p.val := ⟨(γ j).val,sub ⟨hc.trans tj,hjd⟩⟩
  let β : Path a b := ⟨⟨fun s => ⟨_,mem s⟩,by fun_prop⟩,
    Subtype.ext (congrArg (Subtype.val : space E N → ℂ) (γ.subpath i j).source),
    Subtype.ext (congrArg (Subtype.val : space E N → ℂ) (γ.subpath i j).target)⟩
  refine ⟨a,b,β,left i ⟨hli,it⟩,right j ⟨tj,hjw⟩,?_⟩
  have h1 : Φ.val (γ.subpath u i) = 1 := by
    apply safe
    intro s
    obtain ⟨k,hk,e⟩ := (γ.range_subpath_of_le u i hui.le).subset (mem_range_self s)
    rw [← e]
    exact clear' k ⟨hk.1,hk.2.trans (it.trans hv).le⟩ (hk.2.trans_lt it).ne
  have h2 : Φ.val (γ.subpath j v) = 1 := by
    apply safe
    intro s
    obtain ⟨k,hk,e⟩ := (γ.range_subpath_of_le j v hjv.le).subset (mem_range_self s)
    rw [← e]
    exact clear' k ⟨(hu.trans tj).le.trans hk.1,hk.2⟩ (tj.trans_le hk.1).ne'
  rw [← Φ.homotopic (Path.Homotopic.subpath_trans_subpath γ u i v),Φ.trans,h1,one_mul,
      ← Φ.homotopic (Path.Homotopic.subpath_trans_subpath γ i j v),Φ.trans,h2,mul_one]
  rfl


include safe in
lemma side {S : Set ℂ} (cv : Convex ℝ S) (no : ∀ z ∈ S, z.re ≠ p.val)
    {a b : region r p.val} (ha : a.val ∈ S) (hb : b.val ∈ S) :
    ∃ β : Path a b, (Φ.comap (liftRegion D p)).val β = 1 := by
  have seg := ((region_convex r p.val).inter cv).segment_subset
    (show a.val ∈ region r p.val ∩ S from ⟨a.property,ha⟩)
    (show b.val ∈ region r p.val ∩ S from ⟨b.property,hb⟩)
  rw [← Path.range_segment] at seg
  let β : Path a b := ⟨⟨fun s => ⟨_,(seg ⟨s,rfl⟩).1⟩,by fun_prop⟩,
    Subtype.ext (Path.segment _ _).source,Subtype.ext (Path.segment _ _).target⟩
  exact ⟨β,safe (β.map (liftRegion D p).continuous)
    (fun s => off D p (β s) (no _ (seg ⟨s,rfl⟩).2))⟩

include safe in
lemma across {a b c d : region r p.val} (β : Path a b) (δ : Path c d)
    (ha : a.val.re < p.val) (hb : p.val < b.val.re)
    (hc : c.val.re < p.val) (hd : p.val < d.val.re) :
    (Φ.comap (liftRegion D p)).val β = (Φ.comap (liftRegion D p)).val δ := by
  have := (region_convex r p.val).contractibleSpace ⟨_,a.property⟩
  obtain ⟨l,hl⟩ := side D Φ safe p (convex_halfSpace_lt Complex.reLm.isLinear p.val)
    (fun _ hz => ne_of_lt hz) ha hc
  obtain ⟨w,hw⟩ := side D Φ safe p (convex_halfSpace_gt Complex.reLm.isLinear p.val)
    (fun _ hz => ne_of_gt hz) hd hb
  let ψ := Φ.comap (liftRegion D p)
  have e := ψ.homotopic (SimplyConnectedSpace.paths_homotopic β (l.trans (δ.trans w)))
  rw [ψ.trans,ψ.trans,hl,hw,mul_one,one_mul] at e
  exact e

variable {x y x' y' : space E N} {γ : Path x y} {γ' : Path x' y'} {u t v u' t' v' : I}

include safe in
theorem compareUp (h : Up D p γ u t v) (h' : Up D p γ' u' t' v') :
    Φ.val (γ.subpath u v) = Φ.val (γ'.subpath u' v') := by
  obtain ⟨a,b,β,ha,hb,e⟩ := trim D Φ safe p h
  obtain ⟨c,d,δ,hc,hd,f⟩ := trim D Φ safe p h'
  rw [e,f]
  exact across D Φ safe p β δ ha hb hc hd

include safe in
theorem compareDown (h : Down D p γ u t v) (h' : Up D p γ' u' t' v') :
    Φ.val (γ.subpath u v) = (Φ.val (γ'.subpath u' v'))⁻¹ := by
  obtain ⟨a,b,β,ha,hb,e⟩ := trim D Φ safe p h
  obtain ⟨c,d,δ,hc,hd,f⟩ := trim D Φ safe p h'
  rw [e,f,← across D Φ safe p β.symm δ hb ha hc hd,Val.symm,inv_inv]

end Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Cross

