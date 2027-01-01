import Arche.Lessons.Astra.GrpCrystalPatterns1.Negative

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Chart
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Point Lattices
open Arche.Lessons.Astra.GrpCrystalPatterns1.Positive

variable {Γ Δ : Group2} {b : Grid} {n : ℕ} {σ : Orth} {x : ℂ}

structure Frame (Γ : Group2) (b : Grid) (n : ℕ) (σ : Orth) (x : ℂ) where
  F : ℂ ≃ₗ[ℝ] ℂ
  s : ℂ
  lat : ∀ v, F v ∈ lattice Γ ↔ v ∈ L b
  r : Motion
  rmem : r ∈ Γ
  rlin : lin r = R n
  rot : ∀ z, r (s + F z) = s + F (R n z)
  y : Motion
  ymem : y ∈ Γ
  ysign : dt (lin y) = -1
  rev : ∀ z, y (s + F z) = s + F (x + σ z)

def Inter (e : ℂ → ℂ) (g h : Motion) := ∀ z, h (e z) = e (g z)

lemma imul {e : ℂ → ℂ} {g h a b : Motion} (l : Inter e g a) (r : Inter e h b) :
    Inter e (g*h) (a*b) := by
  intro z; rw [Count.mul_app',Count.mul_app',r,l]

lemma iinv {e : ℂ → ℂ} {g a : Motion} (l : Inter e g a) :
    Inter e g⁻¹ a⁻¹ := by
  intro z
  apply a.injective
  rw [l,show a (a⁻¹ (e z)) = e z from a.apply_symm_apply _,
    show g (g⁻¹ z) = z from g.apply_symm_apply _]

def matching (e : ℂ → ℂ) (Γ : Group2) : Group2 where
  carrier := {g | ∃ h ∈ Γ, Inter e g h}
  one_mem' := ⟨1,one_mem _,fun _ => rfl⟩
  mul_mem' {g h} ug uh := by
    obtain ⟨a,p,l⟩ := ug
    obtain ⟨b,q,r⟩ := uh
    exact ⟨_,mul_mem p q,imul l r⟩
  inv_mem' {g} ug := by
    obtain ⟨a,p,l⟩ := ug
    exact ⟨_,inv_mem p,iinv l⟩

lemma reversed (e : ℂ ≃ ℂ) {g h : Motion} (p : Inter e g h) :
    Inter e.symm h g := by
  intro z
  apply e.injective
  rw [← p,e.apply_symm_apply,e.apply_symm_apply]

lemma match_iso (e : ℂ ≃ ℂ) (p : Δ ≤ matching e Γ) (q : Γ ≤ matching e.symm Δ) :
    Iso Δ Γ := by
  have v (g : Δ) : ∃ h : Γ, Inter e g h := by
    obtain ⟨a,r,w⟩ := p g.property
    exact ⟨⟨a,r⟩,w⟩
  choose f hf using v
  have unique (g : Δ) (h : Γ) (r : Inter e g h) : f g = h := by
    apply Subtype.ext; ext1 x
    obtain ⟨z,rfl⟩ := e.surjective x
    exact (hf g z).trans (r z).symm
  have bij : Function.Bijective f := by
    constructor
    · intro a b eq
      apply Subtype.ext; ext1 z; apply e.injective
      rw [← hf a,← hf b,eq]
    · intro b
      obtain ⟨a,ma,m⟩ := q b.property
      exact ⟨⟨a,ma⟩,unique _ b (reversed e.symm m)⟩
  exact ⟨{ Equiv.ofBijective f bij with
           map_mul' := fun a b => unique _ _ (imul (hf a) (hf b)) }⟩

/-- Translations and lifts of generators of the point group suffice. -/
lemma generate (p : pointGroup (half Γ) = C n)
    (l : ∀ v ∈ lattice Γ, tr v ∈ Δ)
    {r y : Motion} (ur : r ∈ Γ) (vr : lin r = R n) (dr : r ∈ Δ)
    (uy : y ∈ Γ) (vy : dt (lin y) = -1) (dy : y ∈ Δ) : Γ ≤ Δ := by
  have liftSome (g : Motion) (hg : g ∈ Γ) : ∃ h ∈ Γ, h ∈ Δ ∧ lin h = lin g := by
    rcases two_halves (Γ := Γ) (A := lin g) ⟨y,uy,rfl⟩ vy p ⟨g,hg,rfl⟩ with a|⟨B,hB,e⟩
    · obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp a
      exact ⟨r^k,zpow_mem ur _,zpow_mem dr _,by rw [map_zpow,vr,hk]⟩
    · obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hB
      exact ⟨r^k*y,mul_mem (zpow_mem ur _) uy,mul_mem (zpow_mem dr _) dy,
        by rw [map_mul,map_zpow,vr,hk,e]⟩
  intro g hg
  obtain ⟨h,a,d,v⟩ := liftSome g hg
  have m := eq_tr (γ := g*h⁻¹) (by rw [map_mul,map_inv,v,mul_inv_cancel])
  have shift : g*h⁻¹ ∈ Δ := by
    rw [m]; apply l
    rw [mem_lattice,← m]; exact mul_mem hg (inv_mem a)
  simpa only [inv_mul_cancel_right] using mul_mem shift d

namespace Frame
variable (a : Frame Γ b n σ x)

def coord (a : Frame Γ b n σ x) : ℂ ≃ ℂ := a.F.toEquiv.trans (Equiv.addLeft a.s)
lemma shift (v : ℂ) : Inter a.coord (tr v) (tr (a.F v)) := by
  intro z
  change a.F v + (a.s + a.F z) = a.s + a.F (v+z)
  rw [map_add]; abel

include a in
theorem iso (p : pointGroup (half Γ) = C n) : Iso Γ (Full b n σ x) := by
  have r : Inter a.coord (ρ n) a.r := a.rot
  have y : Inter a.coord (mirrorLift σ x) a.y := a.rev
  apply iso_symm
  apply match_iso a.coord
  · rw [Full,Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl|rfl|rfl|rfl
    · exact ⟨_,(a.lat _).mpr (mem_P b),a.shift _⟩
    · exact ⟨_,(a.lat _).mpr (mem_Q b),a.shift _⟩
    · exact ⟨_,a.rmem,r⟩
    · exact ⟨_,a.ymem,y⟩
  · refine generate p ?_ a.rmem a.rlin ⟨_,base_le _ _ _ _ (rot_base b n),reversed _ r⟩
      a.ymem a.ysign ⟨_,rev_mem b n σ x,reversed _ y⟩
    intro w hw
    obtain ⟨v,rfl⟩ := a.F.surjective w
    exact ⟨_,base_le _ _ _ _ (tr_base ((a.lat _).mp hw) n),reversed _ (a.shift v)⟩

end Frame

namespace Frame
variable (a : Frame Γ b n σ x)

lemma rot_s : a.r a.s = a.s := by simpa using a.rot 0
lemma rev_s : a.y a.s = a.s + a.F x := by simpa using a.rev 0

include a in
lemma necessary : Peak b n x ∧ x+σ x ∈ L b := by
  have e : lin (a.r * a.y * a.r) = lin a.y := by
    have l := Negative.conjugate a.ysign (show dt (lin a.r) = 1 by rw [a.rlin,R_sign])
    rw [mul_inv_eq_iff_eq_mul] at l
    rw [map_mul,map_mul,mul_assoc,l,mul_inv_cancel_left]
  constructor
  · have q := Count.mk_eq.mp (Count.same_lin
      (mul_mem (mul_mem a.rmem a.ymem) a.rmem) a.ymem e a.s)
    rw [Count.mul_app',rot_s,Count.mul_app',rev_s,a.rot,add_sub_add_left_eq_sub] at q
    rw [Peak,← a.lat,map_sub]; exact q
  · have q := Count.mk_eq.mp (Count.same_lin (one_mem Γ) (mul_mem a.ymem a.ymem)
      (by rw [map_one,map_mul,refl_sq a.ysign]) a.s)
    rw [Count.mul_app',rev_s,a.rev,show (1:Motion) a.s = a.s by rfl,add_sub_cancel_left] at q
    exact (a.lat _).mp q

def adjust {x' : ℂ} (e : Cong b x x') : Frame Γ b n σ x' where
  F := a.F
  s := a.s
  lat := a.lat
  r := a.r
  rmem := a.rmem
  rlin := a.rlin
  rot := a.rot
  y := tr (a.F (x'-x))*a.y
  ymem := mul_mem (mem_lattice.mp ((a.lat _).mpr e.symm)) a.ymem
  ysign := by rw [map_mul,lin_tr,one_mul,a.ysign]
  rev z := by rw [Count.mul_app',tr_apply,a.rev]; simp only [map_sub,map_add]; abel

/-- Move the origin to another centre, correcting the lift of the rotation
by a lattice translation. -/
def move {v : ℂ} (e : Peak b n v) : Frame Γ b n σ (x+σ v-v) where
  F := a.F
  s := a.s + a.F v
  lat := a.lat
  r := tr (a.F (v-R n v))*a.r
  rmem := mul_mem (mem_lattice.mp ((a.lat _).mpr e)) a.rmem
  rlin := by rw [map_mul,lin_tr,one_mul,a.rlin]
  rot z := by
    rw [Count.mul_app',tr_apply,add_assoc,← map_add,a.rot]
    simp only [map_add,map_sub]; abel
  y := a.y
  ymem := a.ymem
  ysign := a.ysign
  rev z := by
    rw [add_assoc,← map_add,a.rev]
    simp only [map_add,map_sub]; abel

end Frame

end Arche.Lessons.Astra.GrpCrystalPatterns1.Chart
