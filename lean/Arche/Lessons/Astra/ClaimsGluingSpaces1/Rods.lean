import Arche.Lessons.Astra.ClaimsGluingSpaces1.Handles
import Arche.Lessons.Astra.ClaimsGluingSpaces1.Fork

namespace Arche.Lessons.Astra.ClaimsGluingSpaces1.Rods
noncomputable section
open Set Topology Metric

abbrev T := Circle × Circle
def gap (p : T) : ℂ := 1 + Fork.total p
lemma gap_cont : Continuous gap := by unfold gap Fork.total; fun_prop
lemma outer (p : T) : Handles.gap p = ‖gap p‖ := by
  simp [Handles.gap, gap, Fork.total, add_assoc]
abbrev Base := {p : T // 1/2 ≤ ‖gap p‖ ∧ ‖gap p‖ ≤ 2}

instance compactBase : CompactSpace Base :=
  isCompact_iff_compactSpace.mp (isClosed_Icc.preimage gap_cont.norm).isCompact

abbrev Small := closedBall (0 : ℂ) (1/2)
def inner (a : Bool) (z : ℂ) := Fork.pt (z-1) a
lemma bounds {z : ℂ} (h : ‖z‖ ≤ 1/2) : 0 < ‖z-1‖ ∧ ‖z-1‖ < 2 := by
  have u := norm_sub_le z 1
  have l := norm_sub_norm_le (1 : ℂ) z
  rw [norm_sub_rev] at l
  rw [norm_one] at u l
  constructor <;> linarith
lemma recover (a : Bool) {z : ℂ} (h : ‖z‖ ≤ 1/2) : gap (inner a z) = z := by
  rw [gap, inner, Fork.total_pt _ _ (bounds h).1 (bounds h).2.le]
  ring
lemma unique {a b : Bool} {z : ℂ} (h : ‖z‖ ≤ 1/2)
    (e : inner a z = inner b z) : a = b :=
  ((Fork.same _ (bounds h).1 (bounds h).2.le a b).mp e).resolve_right (bounds h).2.ne
lemma inside (p : T) (h : ‖gap p‖ ≤ 1/2) : ∃ a, inner a (gap p) = p := by
  have e : gap p - 1 = Fork.total p := by simp [gap]
  have n := (bounds h).1
  rw [e] at n
  simp only [inner, e]
  exact Fork.cover _ (norm_pos_iff.mp n)

def disk (a : Bool) (z : Small) := inner a z.val
lemma disk_emb (a : Bool) : IsClosedEmbedding (disk a) := by
  have c : Continuous (disk a) :=
    (Fork.cont a).comp_continuous (continuous_subtypeVal.sub continuous_const)
      (fun z => let h := bounds (mem_closedBall_zero_iff.mp z.property)
                ⟨h.1,h.2.le⟩)
  apply c.isClosedEmbedding
  intro z w e
  apply Subtype.ext
  have t := congrArg gap e
  unfold disk at t
  rwa [recover a (mem_closedBall_zero_iff.mp z.property),
    recover a (mem_closedBall_zero_iff.mp w.property)] at t

lemma cuts : (⋃ a, inner a '' ball 0 (1/2)) = {p | ‖gap p‖ < 1/2} := by
  ext p
  rw [mem_iUnion]
  constructor
  · rintro ⟨a,z,h,rfl⟩
    have l := mem_ball_zero_iff.mp h
    simpa only [mem_ofPred_eq, recover a l.le] using l
  · intro h
    obtain ⟨a,e⟩ := inside p (le_of_lt h)
    exact ⟨a,gap p,mem_ball_zero_iff.mpr h,e⟩
end
end Arche.Lessons.Astra.ClaimsGluingSpaces1.Rods
