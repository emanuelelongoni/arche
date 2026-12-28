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
    ext1 <;> simp [act,e,h.nz,mul_neg,← mul_assoc] <;> ring]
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
    simp [t,← mul_assoc,(g q).nz]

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
    exact ⟨x-t,rfl,by rw [mul_sub,ht]; exact (at_color hg x).mp hx⟩
  · exact fun _ _ _ _ e => sub_right_injective _ e
  · rintro _ ⟨x,rfl,hx⟩
    refine ⟨pt G (x+t),⟨x+t,rfl,(at_color hg _).mpr ?_⟩,?_⟩
    · rwa [mul_add,ht,add_sub_cancel_right]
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

end
end Arche.Lessons.Astra.ClaimsRotations1.Paper
