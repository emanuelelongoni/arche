import Arche.Lessons.Astra.ClaimsGluingSpaces1.Sheets
import Arche.Lessons.Astra.ClaimsGluingSpaces1.Tube
namespace Arche.Lessons.Astra.ClaimsGluingSpaces1.Joints
noncomputable section
open Set Topology Rods Sheets

abbrev Ann := Circle × Tube.Ival
def arrow (q : Ann) := Fork.total (Tube.tube q)
lemma short (q : Ann) : ‖arrow q‖ ≤ 1/2 := by
  rw [arrow,Tube.length,abs_le]
  exact q.2.property
def cylinder (a : Bool) (q : Ann) : Shape :=
  ⟨(inner a (arrow q),Tube.tube q),recover a (short q)⟩
lemma cyl_emb (a : Bool) : IsClosedEmbedding (cylinder a) := by
  have c : Continuous arrow := (show Continuous Fork.total by unfold Fork.total; fun_prop).comp Tube.cont
  have t : Continuous (cylinder a) := by
    apply Continuous.subtype_mk
    exact ((Fork.cont a).comp_continuous (c.sub continuous_const)
      (fun q => ⟨(bounds (short q)).1,(bounds (short q)).2.le⟩)).prodMk Tube.cont
  exact t.isClosedEmbedding (fun _ _ e => Tube.inj (congrArg (fun s : Shape => s.val.2) e))

lemma separate (a b : Bool) (q r : Ann) (e : cylinder a q = cylinder b r) : a = b := by
  have h : q = r := Tube.inj (congrArg (fun s : Shape => s.val.2) e)
  subst r
  exact unique (short q) (congrArg (fun s : Shape => s.val.1) e)

lemma cover (s : Shape) : (∃ b p, sheet b p = s) ∨ ∃ a q, cylinder a q = s := by
  obtain ⟨⟨p,r⟩,h⟩ := s
  change gap p = Fork.total r at h
  rcases le_total (1/2) ‖gap p‖ with l|l
  · have u : ‖gap p‖ ≤ 2 := by
      rw [h,Fork.total]
      exact (norm_add_le _ _).trans (by simp; norm_num)
    have n : 0 < ‖Fork.total r‖ := h ▸ lt_of_lt_of_le (by norm_num) l
    obtain ⟨b,e⟩ := Fork.cover _ (norm_pos_iff.mp n)
    left
    refine ⟨b,⟨p,l,u⟩,Subtype.ext (Prod.ext rfl ?_)⟩
    change Fork.pt (gap p) b = r
    rwa [h]
  · obtain ⟨a,e⟩ := inside _ l
    obtain ⟨q,rfl⟩ := Tube.covers r (by rwa [← h])
    right
    refine ⟨a,q,Subtype.ext (Prod.ext ?_ rfl)⟩
    rw [h] at e; exact e

def endAt (b : Bool) (q : Ann) := q.2.val = if b then 1/2 else -(1/2)
lemma attach (a b : Bool) (p : Base) (q : Ann) :
    sheet b p = cylinder a q ↔ p.val = inner a (arrow q) ∧ endAt b q := by
  have endPt (d : Bool) (hd : endAt d q) : Tube.tube q = Fork.pt (arrow q) d := by
    rw [arrow,Tube.total_tube]
    apply Tube.sheet
    unfold endAt at hd
    cases d <;> simp_all only [Bool.false_eq_true,↓reduceIte] <;> linarith
  constructor
  · intro e
    have h : p.val = inner a (arrow q) := congrArg (fun s : Shape => s.val.1) e
    have g : gap p.val = arrow q := h.symm ▸ recover a (short q)
    have t : Fork.pt (gap p.val) b = Tube.tube q := congrArg (fun s : Shape => s.val.2) e
    have k := p.property.1
    rw [g] at t k
    have m := le_antisymm (short q) k
    obtain ⟨d,hd⟩ : ∃ d, endAt d q := by
      rw [arrow,Tube.length] at m
      rcases le_total 0 q.2.val with j|j
      · exact ⟨true,by simpa [endAt,abs_of_nonneg j] using m⟩
      · exact ⟨false,by rw [abs_of_nonpos j] at m; change q.2.val = -(1/2); linarith⟩
    have eq := (Fork.same _ (by linarith : 0 < ‖arrow q‖) (by linarith) b d).mp
      (t.trans (endPt d hd))
    obtain rfl := eq.resolve_right (by linarith)
    exact ⟨h,hd⟩
  · rintro ⟨h,hd⟩
    refine Subtype.ext (Prod.ext h ?_)
    change Fork.pt (gap p.val) b = Tube.tube q
    rw [h,recover a (short q),endPt b hd]

lemma meets (a b : Bool) : ∃ p q, sheet b p = cylinder a q := by
  let q : Ann := (1,⟨if b then 1/2 else -(1/2),by cases b <;> norm_num⟩)
  have h : ‖gap (inner a (arrow q))‖ = 1/2 := by
    rw [recover a (short q),arrow,Tube.length]
    cases b <;> norm_num [q]
  exact ⟨⟨_,h.ge,h.le.trans (by norm_num)⟩,q,(attach a b _ q).mpr ⟨rfl,rfl⟩⟩
end
end Arche.Lessons.Astra.ClaimsGluingSpaces1.Joints
