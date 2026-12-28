import Arche.Lessons.Astra.ClaimsRotations1.Plane
import Arche.Lessons.Astra.ClaimsRotations1.Index

namespace Arche.Lessons.Astra.ClaimsRotations1.Paper
noncomputable section

open Plane Set
variable {G : Subgroup Motion}

abbrev torus (G : Subgroup Motion) := ℂ ⧸ shifts G
def pt (G : Subgroup Motion) (x : ℂ) : torus G := x
def colors (G : Subgroup Motion) := Motion.rot '' (G : Set Motion)
def orbit (G : Subgroup Motion) (x : ℂ) : Set (torus G) :=
  {q | ∃ g ∈ G, pt G (g • x) = q}
def fixes (G : Subgroup Motion) (x : ℂ) : Set ℂ :=
  {r | ∃ g ∈ G, g • x = x ∧ g.rot = r}

lemma pt_eq {x y : ℂ} : pt G x = pt G y ↔ x-y ∈ shifts G :=
  QuotientAddGroup.eq_iff_sub_mem

lemma of_pt {x y : ℂ} (h : pt G x = pt G y) : Same G x y :=
  ⟨shift (y-x),pt_eq.mp h.symm,by rw [shift_act]; abel⟩

lemma related {x y : ℂ} (h : Same G x y) : fixes G x = fixes G y := by
  obtain ⟨g,hg,rfl⟩ := h
  ext r
  constructor
  · rintro ⟨a,ha,e,rfl⟩
    refine ⟨g*a*g⁻¹,G.mul_mem (G.mul_mem hg ha) (G.inv_mem hg),?_,?_⟩
    · rw [mul_smul,inv_smul_smul,mul_smul,e]
    · simp only [rot_mul,rot_inv]; field_simp [g.nz]
  · rintro ⟨a,ha,e,rfl⟩
    refine ⟨g⁻¹*(a*g),G.mul_mem (G.inv_mem hg) (G.mul_mem ha hg),?_,?_⟩
    · rw [mul_smul,mul_smul,e,inv_smul_smul]
    · simp only [rot_mul,rot_inv]; field_simp [g.nz]

lemma determined {g h : Motion} {x : ℂ} (he : g.rot = h.rot) (hs : g • x = h • x) : g = h := by
  rw [act,act,he] at hs
  exact Motion.ext he (add_left_cancel hs)

lemma equalColor {g h : Motion} (hg : g ∈ G) (hh : h ∈ G)
    (e : g.rot = h.rot) (x : ℂ) : pt G (g • x) = pt G (h • x) := by
  rw [pt_eq]
  change shift _ ∈ G
  rw [show shift (g • x - h • x) = g*h⁻¹ by
    ext1 <;> simp [act,e,h.nz,mul_neg]; ring]
  exact G.mul_mem hg (G.inv_mem hh)

lemma size (G : Subgroup Motion) (x : ℂ) : (fixes G x).ncard = Plane.order G x := by
  rw [← Nat.card_coe_set_eq]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun g : MulAction.stabilizer G x =>
    (⟨g.val.val.rot,g.val.val,g.val.property,g.property,rfl⟩ : fixes G x)) ⟨?_,?_⟩
  · intro g h e
    exact Subtype.ext (Subtype.ext (determined (congrArg Subtype.val e)
      ((show g.val.val • x = x from g.property).trans
      (show h.val.val • x = x from h.property).symm)))
  · rintro ⟨_,g,hg,e,rfl⟩
    exact ⟨⟨⟨g,hg⟩,e⟩,rfl⟩

lemma one_fix (G : Subgroup Motion) (x : ℂ) : 1 ∈ fixes G x :=
  ⟨1,G.one_mem,one_smul _ _,rfl⟩

lemma subset_colors (G : Subgroup Motion) (x : ℂ) : fixes G x ⊆ colors G :=
  fun _ ⟨g,hg,_,he⟩ => ⟨g,hg,he⟩

lemma orbit_size (G : Subgroup Motion) (x : ℂ) :
    (orbit G x).ncard * (fixes G x).ncard = (colors G).ncard := by
  have lift (q : torus G) (h : q ∈ orbit G x) : ∃ g ∈ G, pt G (g • x) = q := h
  choose! g hg eg using lift
  rw [← Set.ncard_prod]
  refine Set.ncard_congr (fun a _ => (g a.1).rot * a.2) ?_ ?_ ?_
  · rintro ⟨q,r⟩ ⟨hq,a,ha,_,rfl⟩
    exact ⟨g q*a,G.mul_mem (hg q hq) ha,rfl⟩
  · rintro ⟨q,r⟩ ⟨s,t⟩ ⟨hq,a,ha,ea,rfl⟩ ⟨hs,b,hb,eb,rfl⟩ h
    have eq := equalColor (G.mul_mem (hg q hq) ha) (G.mul_mem (hg s hs) hb) h x
    rw [mul_smul,mul_smul,ea,eb,eg q hq,eg s hs] at eq
    subst s
    exact Prod.ext rfl (mul_left_cancel₀ (g q).nz h)

  · rintro _ ⟨a,ha,rfl⟩
    let q := pt G (a • x)
    have hq : q ∈ orbit G x := ⟨a,ha,rfl⟩
    let t := shift (a • x - g q • x) * g q
    have ht : t ∈ G := G.mul_mem (pt_eq.mp (eg q hq).symm) (hg q hq)
    have et : t • x = a • x := by unfold t; rw [mul_smul,shift_act]; abel
    refine ⟨(q,(t⁻¹*a).rot),⟨hq,t⁻¹*a,G.mul_mem (G.inv_mem ht) ha,
      by rw [mul_smul,← et,inv_smul_smul],rfl⟩,?_⟩
    change (g q).rot * (t⁻¹*a).rot = a.rot
    simp [t,(g q).nz]

def points (G : Subgroup Motion) (r : ℂ) : Set (torus G) :=
  {q | ∃ x, pt G x = q ∧ r ∈ fixes G x}

lemma at_color {g : Motion} (hg : g ∈ G) (x : ℂ) :
    g.rot ∈ fixes G x ↔ (1-g.rot)*x-g.trans ∈ shifts G := by
  constructor
  · rintro ⟨h,hh,eh,er⟩
    have hp := pt_eq.mp (equalColor hh hg er x)
    rwa [eh,act,show x - (g.rot*x+g.trans) = (1-g.rot)*x-g.trans by ring] at hp
  · intro h
    exact ⟨_,G.mul_mem (show shift ((1-g.rot)*x-g.trans) ∈ G from h) hg,
      by rw [mul_smul,shift_act,act]; ring,by simp⟩

lemma point_count (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hl : L.toAddSubgroup = shifts G) {g : Motion} (hg : g ∈ G) (hn : g.rot ≠ 1) :
    ((points G g.rot).ncard : ℝ) = Complex.normSq (1-g.rot) := by
  have hh : ∀ x ∈ L, (1-g.rot)*x ∈ L := by
    intro x hx
    rw [sub_mul,one_mul]
    exact L.sub_mem hx (show g.rot*x ∈ L.toAddSubgroup by
      rw [hl]; apply rotates hg; rwa [← hl])
  have aux := Index.quotient L (1-g.rot) (sub_ne_zero.mpr (Ne.symm hn)) hh
  rw [hl] at aux
  rw [← aux]
  congr 1
  let t := g.trans/(1-g.rot)
  have ht : (1-g.rot)*t = g.trans := mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hn))
  apply Set.ncard_congr (fun q _ => q - pt G t)
  · rintro _ ⟨x,rfl,hx⟩
    exact ⟨x-t,rfl,by rw [mul_sub,ht]; exact show _ ∈ L.toAddSubgroup by rw [hl]; exact (at_color hg x).mp hx⟩
  · exact fun _ _ _ _ e => sub_left_inj.mp e
  · rintro _ ⟨x,rfl,hx⟩
    refine ⟨pt G (x+t),⟨x+t,rfl,(at_color hg _).mpr ?_⟩,?_⟩
    · rw [mul_add,ht,add_sub_cancel_right,← hl]; exact hx
    · change pt G x + pt G t - pt G t = _
      exact add_sub_cancel_right _ _

def row (G : Subgroup Motion) (x : ℂ) := (orbit G x) ×ˢ (fixes G x \ {1})
def column (G : Subgroup Motion) (r : ℂ) := (points G r) ×ˢ ({r} : Set ℂ)

def Reps (G : Subgroup Motion) (s : Finset ℂ) :=
  (∀ x ∈ s, Centre G x) ∧ (∀ x, Centre G x → ∃ y ∈ s, Same G y x) ∧
  ∀ x ∈ s, ∀ y ∈ s, Same G x y → x = y

lemma entries {s c : Finset ℂ} (hs : Reps G s) (hc : (c : Set ℂ) = colors G \ {1}) :
    (⋃ x ∈ s, row G x) = ⋃ r ∈ c, column G r := by
  ext ⟨q,r⟩
  constructor
  · intro h
    obtain ⟨x,_,⟨g,hg,eq⟩,hr,ne⟩ := mem_iUnion₂.mp h
    have rc : r ∈ (c : Set ℂ) := by rw [hc]; exact ⟨subset_colors G x hr,ne⟩
    refine mem_iUnion₂.mpr ⟨r,rc,⟨g • x,eq,?_⟩,rfl⟩
    rwa [← related (show Same G x (g • x) from ⟨g,hg,rfl⟩)]
  · intro h
    obtain ⟨t,ht,⟨x,hx,hr⟩,e⟩ := mem_iUnion₂.mp h
    change r = t at e
    subst t
    have hn : r ≠ 1 := (show r ∈ colors G \ {1} by rw [← hc]; exact ht).2
    obtain ⟨g,hg,eg,er⟩ := hr
    obtain ⟨y,hy,k,hk,rfl⟩ := hs.2.1 x ⟨g,hg,by rintro rfl; exact hn er.symm,eg⟩
    refine mem_iUnion₂.mpr ⟨y,hy,⟨k,hk,hx⟩,?_,hn⟩
    rw [related (show Same G y (k • y) from ⟨k,hk,rfl⟩)]
    exact ⟨g,hg,eg,er⟩

lemma distinct {s : Finset ℂ} (hs : Reps G s) (x : ℂ) (hx : x ∈ s)
    (y : ℂ) (hy : y ∈ s) (hne : x ≠ y) : Disjoint (row G x) (row G y) := by
  refine Set.disjoint_left.mpr fun _ h k => hne (hs.2.2 x hx y hy ?_)
  obtain ⟨a,ha,ea⟩ := h.1
  obtain ⟨b,hb,eb⟩ := k.1
  obtain ⟨c,hc,ec⟩ := of_pt (ea.trans eb.symm)
  exact ⟨_,G.mul_mem (G.inv_mem hb) (G.mul_mem hc ha),by
    rw [mul_smul,mul_smul,ec,inv_smul_smul]⟩

lemma sumColors (h : ∃ x, Centre G x) (s : Finset ℂ) (hs : (s : Set ℂ) = colors G) :
    ∑ r ∈ s, Complex.normSq (1-r) = 2 * (colors G).ncard := by
  classical
  obtain ⟨x,g,hg,hne,e⟩ := h
  have gn : g.rot ≠ 1 := fun he => hne (determined (h := 1) he (e.trans (one_smul _ _).symm))
  have perm : s.image (fun r => g.rot*r) = s := by
    ext r
    rw [Finset.mem_image]
    have mem (a : ℂ) : a ∈ s ↔ a ∈ colors G := by rw [← hs]; rfl
    simp only [mem]
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨_,G.mul_mem hg ha,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨_,⟨_,G.mul_mem (G.inv_mem hg) ha,rfl⟩,by simp [g.nz]⟩

  have zero : ∑ r ∈ s, r = 0 := by
    apply (mul_eq_zero.mp (show (g.rot-1)*(∑ r ∈ s, r) = 0 by
      rw [sub_mul,one_mul,Finset.mul_sum,sub_eq_zero]
      simpa [perm] using (Finset.sum_image (s := s) (g := fun r => g.rot*r)
        (f := id) (fun _ _ _ _ e => mul_left_cancel₀ g.nz e)).symm)).resolve_left
    exact sub_ne_zero.mpr gn
  have form (r : ℂ) (hr : r ∈ s) : Complex.normSq (1-r) = 2 - 2*r.re := by
    obtain ⟨a,_,rfl⟩ := (show r ∈ colors G by rw [← hs]; exact hr)
    have h := Complex.normSq_eq_norm_sq a.rot
    rw [a.unit,Complex.normSq_apply] at h
    simp [Complex.normSq_apply]
    nlinarith
  rw [Finset.sum_congr rfl form,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Complex.re_sum,zero,← hs,Set.ncard_coe_finset]
  simp [mul_comm]


lemma nonzero (fin : (colors G).Finite) : 0 < (colors G).ncard :=
  (Set.ncard_pos fin).mpr ⟨1,1,G.one_mem,rfl⟩

lemma total_row (fin : (colors G).Finite) (x : ℂ) :
    (row G x).Finite ∧ ((row G x).ncard : ℝ) =
      (colors G).ncard * (1 - 1 / (Plane.order G x : ℝ)) := by
  have fs := fin.subset (subset_colors G x)
  have fo : (orbit G x).Finite := finite_of_ncard_ne_zero fun h => by
    have e := orbit_size G x
    rw [h,zero_mul] at e
    exact (nonzero fin).ne e
  refine ⟨fo.prod fs.sdiff,?_⟩
  have pos := ncard_ne_zero_of_mem (one_fix G x) fs
  have p : ((fixes G x).ncard : ℝ) ≠ 0 := by exact_mod_cast pos
  rw [row,ncard_prod,ncard_sdiff_singleton_of_mem (one_fix G x),← size,← orbit_size,
    Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_mul]
  field_simp

lemma lattice (h : Tidy G) (ht : ∃ v ∈ shifts G, v ≠ 0) :
    DiscreteTopology (shifts G).toIntSubmodule := by
  obtain ⟨v,hv,nv,least⟩ := shortest h ht
  rw [discreteTopology_iff_isOpen_singleton_zero]
  refine ⟨Metric.ball 0 ‖v‖,Metric.isOpen_ball,?_⟩
  ext x
  change dist (x.val : ℂ) 0 < ‖v‖ ↔ x = 0
  rw [dist_zero_right]
  constructor
  · intro lt
    exact Subtype.ext (by by_contra ne; exact lt.not_ge (least x x.property ne))
  · rintro rfl
    simpa using norm_pos_iff.mpr nv

def Spans (G : Subgroup Motion) := Submodule.span ℝ (shifts G : Set ℂ) = ⊤

lemma nontrivialShift (span : Spans G) : ∃ v ∈ shifts G, v ≠ 0 := by
  by_contra! h
  have t : Submodule.span ℝ (shifts G : Set ℂ) ≤ ⊥ :=
    Submodule.span_le.mpr fun x hx => h x hx
  rw [show Submodule.span ℝ (shifts G : Set ℂ) = ⊤ from span] at t
  exact top_ne_bot (le_antisymm t bot_le)

lemma total_col (h : Tidy G) (span : Spans G) {r : ℂ} (hr : r ∈ colors G \ {1}) :
    (column G r).Finite ∧ ((column G r).ncard : ℝ) = Complex.normSq (1-r) := by
  obtain ⟨⟨g,hg,rfl⟩,ne⟩ := hr
  change g.rot ≠ 1 at ne
  let L := (shifts G).toIntSubmodule
  let : DiscreteTopology L := lattice h (nontrivialShift span)
  let : IsZLattice ℝ L := ⟨span⟩
  have card := point_count L rfl hg ne
  have hf : (points G g.rot).Finite := by
    apply finite_of_ncard_ne_zero
    intro eq
    rw [eq,Nat.cast_zero,eq_comm,Complex.normSq_eq_zero] at card
    exact ne (sub_eq_zero.mp card).symm
  exact ⟨hf.prod (finite_singleton _),by rw [column,ncard_prod,ncard_singleton,mul_one,card]⟩

theorem budget (h : Tidy G) (span : Spans G) (center : ∃ x, Centre G x)
    (s : Finset ℂ) (hs : Reps G s) :
    ∑ x ∈ s, (1 - 1 / (Plane.order G x : ℝ)) = 2 := by
  classical
  have fin : (colors G).Finite := finite_rot h (nontrivialShift span)
  let t := fin.toFinset
  let c := t.erase 1
  have ht : (t : Set ℂ) = colors G := fin.coe_toFinset
  have hc : (c : Set ℂ) = colors G \ {1} := by rw [← ht]; exact Finset.coe_erase _ _
  have col (r : ℂ) (hr : r ∈ c) := total_col h span (r := r) (by rw [← hc]; exact hr)
  have dis (r : ℂ) (_ : r ∈ c) (t : ℂ) (_ : t ∈ c) (ne : r ≠ t) :
      Disjoint (column G r) (column G t) := by
    exact Set.disjoint_left.mpr fun _ a b => ne ((show _ = r from a.2).symm.trans b.2)
  have e := congrArg (fun X => (Set.ncard X : ℝ)) (entries hs hc)
  rw [Index.partition s _ (fun x _ => (total_row fin x).1) (distinct hs),
    Index.partition c _ (fun r hr => (col r hr).1) dis, Nat.cast_sum, Nat.cast_sum,
    Finset.sum_congr rfl (fun x _ => (total_row fin x).2),
    Finset.sum_congr rfl (fun r hr => (col r hr).2),← Finset.mul_sum] at e
  have eq : ∑ r ∈ c, Complex.normSq (1-r) = 2*(colors G).ncard := by
    rw [← sumColors center t ht]
    have ht1 : 1 ∈ t := by change (1:ℂ) ∈ (t : Set ℂ); rw [ht]; exact ⟨1,G.one_mem,rfl⟩
    simpa [c] using Finset.sum_erase_add _ (fun r : ℂ => Complex.normSq (1-r)) ht1
  rw [eq,mul_comm (2:ℝ)] at e
  exact mul_left_cancel₀ (by exact_mod_cast (nonzero fin).ne') e

theorem certificate (h : Tidy G) (span : Spans G) (center : ∃ x, Centre G x) :
    (∃ s, Reps G s) ∧ ∀ s, Reps G s → ∑ x ∈ s, (1 - 1 / (Plane.order G x : ℝ)) = 2 := by
  classical
  refine ⟨?_,budget h span center⟩
  let f := Quotient.mk (MulAction.orbitRel G ℂ)
  have iff (x y : ℂ) : f x = f y ↔ Same G y x := by
    constructor
    · intro eq
      obtain ⟨g,eg⟩ := Quotient.exact eq
      exact ⟨g.val,g.property,eg⟩
    · rintro ⟨g,hg,e⟩
      exact Quotient.sound ⟨⟨g,hg⟩,e⟩
  have fin := (finite_rot h (nontrivialShift span) : (colors G).Finite)
  have pts : (pt G '' {x | Centre G x}).Finite := by
    refine (((show (colors G \ {1}).Finite from fin.sdiff).biUnion (t := column G) (fun r hr => (total_col h span hr).1)).image Prod.fst).subset ?_
    rintro _ ⟨x,⟨g,hg,ne,e⟩,rfl⟩
    have gn : g.rot ≠ 1 := fun he => ne (determined (h := 1) he (e.trans (one_smul _ _).symm))
    exact ⟨(pt G x,g.rot),mem_iUnion₂.mpr ⟨g.rot,⟨⟨g,hg,rfl⟩,gn⟩,⟨x,rfl,g,hg,e,rfl⟩,rfl⟩,rfl⟩
  have kinds : (f '' {x | Centre G x}).Finite := by
    refine (pts.image (fun q => f q.out)).subset ?_
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨pt G x,⟨x,hx,rfl⟩,(iff _ _).mpr (of_pt (Quotient.out_eq (pt G x)).symm)⟩
  have ex : ∀ q ∈ f '' {x | Centre G x}, ∃ x, Centre G x ∧ f x = q := fun _ hq => hq
  choose! p hp ep using ex
  refine ⟨(kinds.image p).toFinset,?_,?_,?_⟩
  · simp only [Finite.mem_toFinset]
    rintro _ ⟨q,hq,rfl⟩
    exact hp q hq
  · intro x hx
    have hx' : f x ∈ f '' {x | Centre G x} := ⟨x,hx,rfl⟩
    exact ⟨p (f x),by rw [Finite.mem_toFinset]; exact ⟨_,hx',rfl⟩,(iff _ _).mp (ep _ hx').symm⟩
  · simp only [Finite.mem_toFinset]
    rintro _ ⟨q,hq,rfl⟩ _ ⟨r,hr,rfl⟩ eq
    exact congrArg p ((ep _ hq).symm.trans (((iff _ _).mpr eq).symm.trans (ep _ hr)))

end
end Arche.Lessons.Astra.ClaimsRotations1.Paper
