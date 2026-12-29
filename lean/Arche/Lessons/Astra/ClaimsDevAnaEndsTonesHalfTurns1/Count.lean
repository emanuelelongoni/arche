import Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Mode
import Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Barrier
import Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Separation
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Count

open Mode Set

set_option maxHeartbeats 2000000 in
theorem noFive {a b c d e : ℝ} (ha : eigen a) (hb : eigen b) (hc : eigen c)
    (hd : eigen d) (he : eigen e) (ab : a < b) (bc : b < c) (cd : c < d)
    (de : d < e) (top : e < 83) : False := by
  obtain ⟨au,aU,a0,a1,an,au',aU'⟩ := ha
  obtain ⟨bu,bU,b0,b1,bn,bu',bU'⟩ := hb
  obtain ⟨cu,cU,c0,c1,cn,cu',cU'⟩ := hc
  obtain ⟨du,dU,d0,d1,dn,du',dU'⟩ := hd
  obtain ⟨eu,eU,e0,e1,en,eu',eU'⟩ := he
  have step1 := @Separation.between bu bU au aU (fun _ => b) a
    continuousOn_const (fun _ _ => ab) bu' bU' au' aU' bn an
  have step2 := @Separation.between cu cU bu bU (fun _ => c) b
    continuousOn_const (fun _ _ => bc) cu' cU' bu' bU' cn bn
  have step3 := @Separation.between du dU cu cU (fun _ => d) c
    continuousOn_const (fun _ _ => cd) du' dU' cu' cU' dn cn
  have step4 := @Separation.between eu eU du dU (fun _ => e) d
    continuousOn_const (fun _ _ => de) eu' eU' du' dU' en dn
  have step5 := @Separation.between Barrier.u Barrier.U eu eU Barrier.Q e
    Barrier.cont (fun x hx => top.trans (Barrier.bound x hx)) Barrier.du Barrier.dU eu' eU' Barrier.nz en
  obtain ⟨x00,⟨l00,r00⟩,z00⟩ := step1 (by linarith) (by linarith) (by linarith) a0 a1
  obtain ⟨x10,⟨l10,r10⟩,z10⟩ := step2 (by linarith) (by linarith) (by linarith) b0 z00
  obtain ⟨x11,⟨l11,r11⟩,z11⟩ := step2 (by linarith) (by linarith) (by linarith) z00 b1
  obtain ⟨x20,⟨l20,r20⟩,z20⟩ := step3 (by linarith) (by linarith) (by linarith) c0 z10
  obtain ⟨x21,⟨l21,r21⟩,z21⟩ := step3 (by linarith) (by linarith) (by linarith) z10 z11
  obtain ⟨x22,⟨l22,r22⟩,z22⟩ := step3 (by linarith) (by linarith) (by linarith) z11 c1
  obtain ⟨x30,⟨l30,r30⟩,z30⟩ := step4 (by linarith) (by linarith) (by linarith) d0 z20
  obtain ⟨x31,⟨l31,r31⟩,z31⟩ := step4 (by linarith) (by linarith) (by linarith) z20 z21
  obtain ⟨x32,⟨l32,r32⟩,z32⟩ := step4 (by linarith) (by linarith) (by linarith) z21 z22
  obtain ⟨x33,⟨l33,r33⟩,z33⟩ := step4 (by linarith) (by linarith) (by linarith) z22 d1
  obtain ⟨x40,⟨l40,r40⟩,z40⟩ := step5 (by linarith) (by linarith) (by linarith) e0 z30
  obtain ⟨x41,⟨l41,r41⟩,z41⟩ := step5 (by linarith) (by linarith) (by linarith) z30 z31
  obtain ⟨x42,⟨l42,r42⟩,z42⟩ := step5 (by linarith) (by linarith) (by linarith) z31 z32
  obtain ⟨x43,⟨l43,r43⟩,z43⟩ := step5 (by linarith) (by linarith) (by linarith) z32 z33
  obtain ⟨x44,⟨l44,r44⟩,z44⟩ := step5 (by linarith) (by linarith) (by linarith) z33 e1
  apply Barrier.few ![x40,x41,x42,x43,x44]
  · intro i j ij
    fin_cases i <;> fin_cases j <;> first | exact absurd ij (by decide) | (simp; linarith)
  · intro i
    fin_cases i <;> simp <;> constructor <;> linarith
  · intro i
    fin_cases i <;> simp [z40,z41,z42,z43,z44]

end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Count
