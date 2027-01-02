import Arche.Lessons.Astra.ClaimsHomology1.Shared
import Arche.Lessons.Astra.ClaimsHomology1.Curve
import Arche.Lessons.Astra.ClaimsHomology1.Strip
import Arche.Lessons.Astra.ClaimsHomology1.Zero
import Arche.Lessons.Astra.ClaimsHomology1.Disc

namespace Arche.Lessons.Astra.ClaimsHomology1.Band

open Arche.Lessons.Singular
open Pairs Chains Subdivision Arche.Lessons.Singular.Small Shared
noncomputable section


open Set Degree Separation Curve
variable (S : Strip)

lemma loop : Loop S.A S.B S.p S.q := ⟨S.arcA,S.arcB,S.interAB,S.ne⟩

abbrev link (z : Chain ℤ Space3 2) (k : ℤ) := Links S.A S.B S.p S.q z k

lemma same {D E : Set Space3} {u v : Chain ℤ Space3 3}
    (hu : u ∈ region ℤ Dᶜ 3) (hv : v ∈ region ℤ Eᶜ 3)
    (h : bd ℤ Space3 2 u = bd ℤ Space3 2 v)
    (f : C(unitInterval,Space3)) (hf : ∀ t, f t ∈ D ∩ E) :
    deg (f 0) (u-v) = deg (f 1) (u-v) := by
  apply along f _ (by rw [map_sub,h,sub_self])
  exact Submodule.sub_mem _ (narrow (range_subset_iff.mpr fun t => (hf t).1) hu)
    (narrow (range_subset_iff.mpr fun t => (hf t).2) hv)

/-- Compare the two rectangles with the two arcs of the boundary.
    The twist makes the two differences have the same sign. -/
theorem twice {z : Chain ℤ Space3 2} {k : ℤ} (h : link S z k)
    {u v : Chain ℤ Space3 3} (hu : u ∈ region ℤ S.Uᶜ 3) (hv : v ∈ region ℤ S.Vᶜ 3)
    (du : bd ℤ Space3 2 u = z) (dv : bd ℤ Space3 2 v = z) :
    k = 2 * (deg S.p (u-v) - deg S.r (u-v)) := by
  obtain ⟨a,ha,b,hb,da,db,rfl⟩ := h
  have f₀ : deg S.p (a-u) = deg S.r (a-u) :=
    same ha hu (da.trans du.symm) ⟨fun t => S.f (t,0),by fun_prop⟩
      (fun t => ⟨.inl ⟨t,rfl⟩,⟨_,rfl⟩⟩)
  have f₁ : deg S.q (b-u) = deg S.s (b-u) :=
    same hb hu (db.trans du.symm) ⟨fun t => S.f (t,1),by fun_prop⟩
      (fun t => ⟨.inl ⟨t,rfl⟩,⟨_,rfl⟩⟩)
  have g₀ : deg S.q (a-v) = deg S.r (a-v) := by
    rw [S.q_eq,S.r_eq]
    exact same ha hv (da.trans dv.symm) ⟨fun t => S.g (t,0),by fun_prop⟩
      (fun t => ⟨.inr ⟨t,rfl⟩,⟨_,rfl⟩⟩)
  have g₁ : deg S.p (b-v) = deg S.s (b-v) := by
    rw [S.p_eq,S.s_eq]
    exact same hb hv (db.trans dv.symm) ⟨fun t => S.g (t,1),by fun_prop⟩
      (fun t => ⟨.inr ⟨t,rfl⟩,⟨_,rfl⟩⟩)

  have a₀ : deg S.p (u-v) = deg S.q (u-v) :=
    same hu hv (du.trans dv.symm) ⟨fun t => S.f (0,t),by fun_prop⟩
      (fun t => by rw [S.interUV]; exact .inl ⟨t,rfl⟩)
  have a₁ : deg S.r (u-v) = deg S.s (u-v) :=
    same hu hv (du.trans dv.symm) ⟨fun t => S.f (1,t),by fun_prop⟩
      (fun t => by rw [S.interUV]; exact .inr ⟨t,rfl⟩)
  simp only [map_sub] at *
  omega

theorem doubleLink : ∃ w ∈ region ℤ S.Mᶜ 2, bd ℤ Space3 1 w = 0 ∧ link S w 2 := by
  obtain ⟨x,hx,dx,hp,hr⟩ := separator (R := ℤ) S.compactK S.compactL S.disjointKL
    (p := S.p) (q := S.r) ⟨0,rfl⟩ ⟨0,rfl⟩
  rw [← S.interUV] at hx
  obtain ⟨u,hu,v,hv,e,h⟩ := cut S.compactU.isClosed S.compactV.isClosed hx dx
  rw [S.interUV] at h
  have gp := degBd (show S.p ∈ S.K ∪ S.L from .inl ⟨0,rfl⟩) h
  have gr := degBd (show S.r ∈ S.K ∪ S.L from .inr ⟨0,rfl⟩) h
  rw [map_sub,hp,sub_eq_zero] at gp
  rw [map_sub,hr,sub_eq_zero] at gr
  have hw : bd ℤ Space3 2 u ∈ region ℤ S.Mᶜ 2 := by
    rw [Strip.M,compl_union,reg_inter]
    exact ⟨(within ℤ S.Uᶜ).cl _ _ hu,by rw [e]; exact (within ℤ S.Vᶜ).cl _ _ hv⟩
  obtain ⟨n,hn⟩ := existsLink (loop S) (narrow S.boundary hw) (bdd 1 u)
  have eq := twice S hn hu hv rfl e.symm
  rw [← gp,← gr,sub_zero,mul_one] at eq
  exact ⟨_,hw,bdd 1 u,eq ▸ hn⟩

lemma scale {z : Chain ℤ Space3 2} {n : ℤ} (h : link S z n) (k : ℤ) :
    link S (k • z) (k*n) := by
  obtain ⟨a,ha,b,hb,da,db,rfl⟩ := h
  refine ⟨k • a,Submodule.smul_mem _ k ha,k • b,Submodule.smul_mem _ k hb,
    by rw [map_smul,da],by rw [map_smul,db],?_⟩
  rw [← smul_sub,map_smul,map_smul,← smul_sub,smul_eq_mul]

/-- Double the boundary, subtract the linking-two thread and glue.
Cancelling two in H₀ extracts an integral chain. -/
theorem bridge (T : Strip) (e : S.M ∩ T.M = S.C) :
    ∃ u ∈ region ℤ S.Mᶜ 2, ∃ v ∈ region ℤ T.Mᶜ 2,
      bd ℤ Space3 1 u = 0 ∧ bd ℤ Space3 1 v = 0 ∧ link S (u-v) 1 := by
  obtain ⟨z,hz,dz,h⟩ := generator (R := ℤ) (loop S)
  change z ∈ region ℤ S.Cᶜ 2 at hz
  rw [← e] at hz
  obtain ⟨a,ha,b,hb,d,hf⟩ := cut S.compactM.isClosed T.compactM.isClosed hz dz
  rw [e,Strip.C] at hf
  have one : link S (a-b) 1 := by
    simpa using h.sub (zeroLink (p := S.p) (q := S.q) hf)
  obtain ⟨w,hw,dw,two⟩ := doubleLink S
  have done : Fills S.Cᶜ ((a+a-w)-(b+b)) := by
    apply Curve.fill (loop S)
    have hl := (scale S one 2).sub two
    rw [show (2:ℤ) * 1 - 2 = 0 by decide, two_smul,
      show (a-b)+(a-b)-w = (a+a-w)-(b+b) by abel] at hl
    exact hl
  have joined : Fills (S.M ∪ T.M)ᶜ (bd ℤ Space3 1 a + bd ℤ Space3 1 a) := by
    rw [compl_union]
    apply glue S.compactM.isClosed.isOpen_compl T.compactM.isClosed.isOpen_compl
      (Submodule.sub_mem (region ℤ S.Mᶜ 2) (Submodule.add_mem _ ha ha) hw)
      (Submodule.add_mem (region ℤ T.Mᶜ 2) hb hb)
    · rw [map_sub,map_add,dw,sub_zero]
    · rwa [← compl_inter,e]

  have inBoth : bd ℤ Space3 1 a ∈ region ℤ (S.M ∪ T.M)ᶜ 1 := by
    rw [compl_union,reg_inter]
    exact ⟨(within ℤ S.Mᶜ).cl _ _ ha,by rw [d]; exact (within ℤ T.Mᶜ).cl _ _ hb⟩
  obtain ⟨c,hc,dc⟩ := Zero.halve inBoth joined
  refine ⟨a-c,Submodule.sub_mem _ ha (narrow subset_union_left hc),
    b-c,Submodule.sub_mem _ hb (narrow subset_union_right hc),
    by rw [map_sub,dc,sub_self], by rw [map_sub,dc,d,sub_self],?_⟩
  rwa [sub_sub_sub_cancel_right]

theorem evenLink {z : Chain ℤ Space3 2} (hz : z ∈ region ℤ S.Mᶜ 2) (dz : bd ℤ Space3 1 z = 0) :
    ∃ n : ℤ, link S z (2*n) := by
  obtain ⟨a,ha,da⟩ := Disc.outside S.f S.fi (narrow subset_union_left hz) dz
  obtain ⟨b,hb,db⟩ := Disc.outside S.g S.gi (narrow subset_union_right hz) dz
  obtain ⟨k,h⟩ := existsLink (loop S) (narrow S.boundary hz) dz
  exact ⟨_,(twice S h ha hb da db) ▸ h⟩

theorem certificate (h0 : ∀ x ∈ S.C, x 2 = 0)
    (hpos : ∀ x ∈ S.M \ S.C, 0 < x 2) : False := by
  obtain ⟨T,e,hA,hB,hp,hq⟩ := S.mirror h0 hpos
  obtain ⟨u,hu,v,hv,du,dv,h⟩ := bridge S T e
  obtain ⟨n,hn⟩ := evenLink S hu du
  obtain ⟨m,hm⟩ := evenLink T hv dv
  unfold link at hm
  rw [hA,hB,hp,hq] at hm
  have eq := Curve.unique (loop S) h (Links.sub hn hm)
  omega

end
end Arche.Lessons.Astra.ClaimsHomology1.Band
