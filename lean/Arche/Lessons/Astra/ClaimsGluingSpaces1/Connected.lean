import Arche.Lessons.Astra.ClaimsGluingSpaces1.Rods

namespace Arche.Lessons.Astra.ClaimsGluingSpaces1.Connected

open Set Metric Rods
noncomputable section

/-- Delete a closed piece except for its connected rim. -/
lemma cut {X : Type*} [TopologicalSpace X] {s t : Set X}
    (cs : IsClosed s) (ct : IsClosed t)
    (whole : IsPreconnected (s ∪ t)) (rim : IsPreconnected (s ∩ t)) :
    IsPreconnected s := by
  rw [isPreconnected_closed_iff] at whole rim ⊢
  intro a b ca cb h ha hb
  have aux (u v : Set X) (cu : IsClosed u) (cv : IsClosed v)
      (cov : s ⊆ u ∪ v) (hu : (s ∩ u).Nonempty) (hv : (s ∩ v).Nonempty)
      (dis : ¬ ((s ∩ t) ∩ u).Nonempty) : (s ∩ (u ∩ v)).Nonempty := by
    obtain ⟨y, ys, yu⟩ := hu
    obtain ⟨z, zs, zv⟩ := hv
    obtain ⟨x, -, ⟨xs,xu⟩,xv⟩ := whole (s ∩ u) (v ∪ t) (cs.inter cu) (cv.union ct)
      (by rintro w (hw|hw); · rcases cov hw with a | a; exact Or.inl ⟨hw,a⟩; exact Or.inr (Or.inl a)
          exact Or.inr (Or.inr hw)) ⟨y, Or.inl ys, ys, yu⟩ ⟨z, Or.inl zs, Or.inl zv⟩
    exact ⟨x, xs, xu, Or.resolve_right xv (fun xt => dis ⟨x, ⟨xs,xt⟩,xu⟩)⟩
  by_cases u : ((s ∩ t) ∩ a).Nonempty
  · by_cases v : ((s ∩ t) ∩ b).Nonempty
    · obtain ⟨x,⟨xs,-⟩,e⟩ := rim a b ca cb (fun _ hst => h hst.1) u v
      exact ⟨x,xs,e⟩
    · rw [inter_comm a b]
      exact aux b a cb ca (by rwa [union_comm]) hb ha v
  · exact aux a b ca cb h ha hb u

lemma large : IsPreconnected {p | ‖gap p‖ ≤ 2} := by
  apply cut (t := {p | 2 ≤ ‖gap p‖}) (isClosed_le gap_cont.norm continuous_const)
    (isClosed_le continuous_const gap_cont.norm)
  · rw [show {p | ‖gap p‖ ≤ 2} ∪ {p | 2 ≤ ‖gap p‖} = univ by
      ext p; simp [le_total]]
    exact isPreconnected_univ
  · rw [show {p | ‖gap p‖ ≤ 2} ∩ {p | 2 ≤ ‖gap p‖} =
        {p | Handles.gap p = 2} by ext p; simp [le_antisymm_iff, outer],
      ← Handles.certificate.2.2]
    exact (isPreconnected_sphere (by simp) _ _).image _ Handles.chart_cont.continuousOn

def core := {p : T | 1/2 ≤ ‖gap p‖ ∧ ‖gap p‖ ≤ 2}

lemma closed_core : IsClosed core := isClosed_Icc.preimage gap_cont.norm

lemma rims (a : Bool) : core ∩ range (disk a) = inner a '' sphere 0 (1/2) := by
  ext p
  constructor
  · rintro ⟨hp, z, rfl⟩
    have l := mem_closedBall_zero_iff.mp z.property
    change 1/2 ≤ ‖gap (inner a z.val)‖ ∧ _ at hp
    rw [recover a l] at hp
    exact ⟨z.val, mem_sphere_zero_iff_norm.mpr (le_antisymm l hp.1),rfl⟩
  · rintro ⟨z,h,rfl⟩
    have e := mem_sphere_zero_iff_norm.mp h
    refine ⟨?_, ⟨z, mem_closedBall_zero_iff.mpr e.le⟩, rfl⟩
    simp [core,recover a e.le,e]
    norm_num

lemma rim_conn (a : Bool) : IsConnected (core ∩ range (disk a)) := by
  rw [rims]
  apply (isConnected_sphere (by simp) _ (by norm_num)).image
  apply (Fork.cont a).comp (continuousOn_id.sub continuousOn_const)
  intro z hz
  have b := bounds (mem_sphere_zero_iff_norm.mp hz).le
  exact ⟨b.1,b.2.le⟩

lemma apart : Disjoint (range (disk true)) (range (disk false)) := by
  rw [disjoint_left]
  rintro _ ⟨z,rfl⟩ ⟨w,e⟩
  have hz := mem_closedBall_zero_iff.mp z.property
  have hw := mem_closedBall_zero_iff.mp w.property
  unfold disk at e
  have eq := congrArg gap e
  rw [recover _ hw, recover _ hz] at eq
  rw [eq] at e
  exact Bool.false_ne_true (Rods.unique hz e)

lemma whole : core ∪ range (disk true) ∪ range (disk false) = {p | ‖gap p‖ ≤ 2} := by
  have small (a : Bool) (p : T) (h : p ∈ range (disk a)) : ‖gap p‖ ≤ 2 := by
    obtain ⟨z,rfl⟩ := h
    have l := mem_closedBall_zero_iff.mp z.property
    rw [disk,recover a l]
    linarith
  ext p
  constructor
  · rintro ((h|h)|h)
    · exact h.2
    · exact small _ _ h
    · exact small _ _ h
  · intro h
    rcases le_total (1/2) ‖gap p‖ with l | l
    · exact Or.inl (Or.inl ⟨l,h⟩)
    obtain ⟨a,e⟩ := inside p l
    have hr : p ∈ range (disk a) := ⟨⟨gap p, mem_closedBall_zero_iff.mpr l⟩, e⟩
    cases a
    · exact Or.inr hr
    · exact Or.inl (Or.inr hr)

lemma connected : ConnectedSpace Rods.Base := by
  apply Subtype.connectedSpace (s := core)
  refine ⟨(rim_conn true).nonempty.mono inter_subset_left, ?_⟩
  have ct := (disk_emb true).isClosed_range
  have cf := (disk_emb false).isClosed_range
  apply cut closed_core ct _ (rim_conn true).isPreconnected
  apply cut (closed_core.union ct) cf
  · rw [whole]
    exact large
  · rw [union_inter_distrib_right, apart.inter_eq, union_empty]
    exact (rim_conn false).isPreconnected

end
end Arche.Lessons.Astra.ClaimsGluingSpaces1.Connected
