import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic

noncomputable section

namespace Arche.Lessons.Astra.ClaimsGluingSpaces1.Notes

open Set Topology

abbrev C := AddCircle (1 : ℝ)
def e (x : ℝ) : C := x

@[fun_prop] lemma cont_e : Continuous e := AddCircle.continuous_mk' _
@[simp] lemma period (x : ℝ) : e (x + 1) = e x := by
  simp only [e, AddCircle.coe_add, AddCircle.coe_period, add_zero]

theorem lift (x : C) (a : ℝ) : ∃ u : ℝ, a ≤ u ∧ u ≤ a + 1 ∧ e u = x :=
  let y := AddCircle.equivIco (1 : ℝ) a x
  ⟨y, y.property.1, y.property.2.le, AddCircle.coe_equivIco⟩

theorem drift {x y : ℝ} (h : e x = e y) (l : -2 < x-y) (r : x-y < 2) :
    x - y = -1 ∨ x - y = 0 ∨ x - y = 1 := by
  have hz : (↑(x-y) : C) = 0 := by rw [AddCircle.coe_sub]; exact sub_eq_zero.mpr h
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp hz
  rw [zsmul_eq_mul, mul_one] at hk
  rw [← hk] at l r ⊢
  have : -2 < k := by exact_mod_cast l
  have : k < 2 := by exact_mod_cast r
  interval_cases k <;> norm_num

/-- A compact parameter space presents an unordered configuration space if it
covers every configuration and its seams are exactly the fibres. -/
theorem present {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space Y]
    (r : Setoid X) (s : Setoid Y) (f : X → Y) (hf : Continuous f)
    (hc : IsClosed {z : Y × Y | Quotient.mk s z.1 = Quotient.mk s z.2})
    (hs : ∀ y, ∃ x, Quotient.mk s (f x) = Quotient.mk s y)
    (hr : ∀ x y, r x y ↔ Quotient.mk s (f x) = Quotient.mk s (f y)) :
    ∃ h : Quotient r ≃ₜ Quotient s, ∀ x, h (Quotient.mk r x) = Quotient.mk s (f x) := by
  have cm : IsClosedMap (Quotient.mk s) := by
    intro V hV
    apply (isQuotientMap_quotient_mk' (s := s)).isCoinducing.isClosed_preimage.mp
    have eq : Quotient.mk s ⁻¹' (Quotient.mk s '' V) =
        Prod.snd '' ((Prod.fst ⁻¹' V) ∩ {z : Y × Y | Quotient.mk s z.1 = Quotient.mk s z.2}) := by
      ext y
      constructor
      · rintro ⟨x, hx, he⟩
        exact ⟨(x,y), ⟨hx,he⟩,rfl⟩
      · rintro ⟨⟨x,y⟩, ⟨hx,he⟩,rfl⟩
        exact ⟨x,hx,he⟩
    change IsClosed (Quotient.mk s ⁻¹' _)
    rw [eq]
    exact ((hV.preimage continuous_fst).inter hc).isCompact.image continuous_snd |>.isClosed
  let g : Quotient r → Quotient s := Quotient.lift (fun x => Quotient.mk s (f x))
    (fun x y h => (hr x y).mp h)
  have bij : Function.Bijective g := by
    constructor
    · rintro ⟨x⟩ ⟨y⟩ h
      exact Quotient.sound ((hr x y).mpr h)
    · rintro ⟨y⟩
      obtain ⟨x,hx⟩ := hs y
      exact ⟨Quotient.mk r x,hx⟩
  have cg : Continuous g := (continuous_quotient_mk'.comp hf).quotient_lift _
  have cl : IsClosedMap g := by
    intro V hV
    have eq : g '' V = Quotient.mk s '' (f '' (Quotient.mk r ⁻¹' V)) := by
      rw [image_image]
      change g '' V = (fun x => g (Quotient.mk r x)) '' (Quotient.mk r ⁻¹' V)
      rw [← image_image g (Quotient.mk r), image_preimage_eq V (show Function.Surjective (Quotient.mk r) from Quotient.mk_surjective)]
    rw [eq]
    exact cm _ (hf.isClosedMap _ (hV.preimage continuous_quotient_mk'))
  exact ⟨(Equiv.ofBijective g bij).toHomeomorphOfContinuousClosed cg cl, fun _ => rfl⟩

abbrev Strip := Icc (0:ℝ) (1/2) × Icc (0:ℝ) 1

def seam (p q : Strip) : Prop :=
  (p.1:ℝ) = 0 ∧ (q.1:ℝ) = 1/2 ∧ (p.2:ℝ) + q.2 = 1

abbrev band := Relation.EqvGen.setoid seam

def chord (m d : ℝ) : C × C := (e (m - d/2), e (m + d/2))
def notes (p : Strip) := chord p.1 p.2

lemma same {m d m' d' : ℝ} (a : m' = m + 1/2) (b : d + d' = 1) :
    s((chord m d).1,(chord m d).2) = s((chord m' d').1,(chord m' d').2) := by
  apply Sym2.eq_iff.mpr
  right
  dsimp [chord]
  rw [show m' + d'/2 = m - d/2 + 1 by linarith,period,
    show m' - d'/2 = m + d/2 by linarith]
  exact ⟨rfl,rfl⟩

lemma fibres (p q : Strip) : band p q ↔
    s((notes p).1,(notes p).2) = s((notes q).1,(notes q).2) := by
  constructor
  · intro h
    induction h with
    | rel p q h =>
      obtain ⟨h1,h2,h3⟩ := h
      exact same (m := p.1) (m' := q.1) (by linarith) h3
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · rcases p with ⟨⟨m,hm,hm'⟩,⟨d,hd,hd'⟩⟩
    rcases q with ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩
    rw [Sym2.eq_iff]
    dsimp [notes,chord]
    have aux : (m = u ∧ d = v) ∨ (m = 0 ∧ u = 1/2 ∧ d+v = 1) ∨
        (u = 0 ∧ m = 1/2 ∧ v+d = 1) →
        band (⟨m,hm,hm'⟩,⟨d,hd,hd'⟩) (⟨u,hu,hu'⟩,⟨v,hv,hv'⟩) := by
      rintro (⟨rfl,rfl⟩|h|h)
      · exact band.refl _
      · exact .rel _ _ h
      · exact band.symm (.rel _ _ h)
    rintro (⟨h,k⟩ | ⟨h,k⟩) <;> apply aux <;>
      have a := drift h (by linarith) (by linarith) <;>
      have b := drift k (by linarith) (by linarith) <;> grind

lemma cover (p : C × C) : ∃ q, s((notes q).1,(notes q).2) = s(p.1,p.2) := by
  obtain ⟨x,hx,hx',ex⟩ := lift p.1 0
  obtain ⟨y,hy,hy',ey⟩ := lift p.2 0
  let m := (x+y)/2
  let d := |x-y|
  have hm : 0 ≤ m ∧ m ≤ 1 := by unfold m; constructor <;> linarith
  have hd : 0 ≤ d ∧ d ≤ 1 := ⟨abs_nonneg _, abs_le.mpr (by constructor <;> linarith)⟩
  have he : s((chord m d).1,(chord m d).2) = s(p.1,p.2) := by
    rw [Sym2.eq_iff]
    dsimp [chord,d,m]
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (by linarith : x-y ≤ 0),
        show (x+y)/2-( -(x-y))/2=x by ring,show (x+y)/2+(-(x-y))/2=y by ring]
      exact .inl ⟨ex,ey⟩
    · rw [abs_of_nonneg (by linarith : 0 ≤ x-y),
        show (x+y)/2-(x-y)/2=y by ring,show (x+y)/2+(x-y)/2=x by ring]
      exact .inr ⟨ey,ex⟩
  by_cases h : m ≤ 1/2
  · exact ⟨(⟨m,hm.1,h⟩,⟨d,hd⟩),he⟩
  · refine ⟨(⟨m-1/2,by constructor <;> linarith⟩, ⟨1-d,by constructor <;> linarith⟩),?_⟩
    exact (same (m := m-1/2) (d := 1-d) (by linarith) (by linarith)).trans he

theorem certificate :
    ∃ h : Quotient band ≃ₜ Sym2 C, ∀ p : Strip,
      h (Quotient.mk band p) = s((notes p).1,(notes p).2) ∧
      ((∃ x : C, h (Quotient.mk band p) = s(x,x)) ↔ (p.2:ℝ) = 0 ∨ (p.2:ℝ) = 1) := by
  have hc : IsClosed {z : (C × C) × (C × C) | s(z.1.1,z.1.2) = s(z.2.1,z.2.2)} := by
    simp_rw [Sym2.eq_iff]
    exact ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (by fun_prop) (by fun_prop))).union
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  obtain ⟨h, hh⟩ := present band (Sym2.Rel.setoid C) notes
    (by unfold notes chord; fun_prop) hc cover fibres
  change Quotient band ≃ₜ Sym2 C at h
  refine ⟨h,fun p => ⟨hh p,?_⟩⟩
  rw [show h (Quotient.mk band p) = s((notes p).1,(notes p).2) from hh p]
  rcases p with ⟨⟨m,hm⟩,⟨d,hd,hd'⟩⟩
  simp only [Sym2.eq_iff,or_self,notes,chord]
  constructor
  · rintro ⟨x,hx,hy⟩
    have a := drift (hx.trans hy.symm) (by linarith) (by linarith)
    grind
  · rintro (rfl|rfl)
    · exact ⟨e m,by simp,by simp⟩
    · exact ⟨e (m-1/2),rfl,by rw [show m+1/2 = m-1/2+1 by ring,period]⟩

end Arche.Lessons.Astra.ClaimsGluingSpaces1.Notes
