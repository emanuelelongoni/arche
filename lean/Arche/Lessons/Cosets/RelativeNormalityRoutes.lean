import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.Group.Subgroup.Pointwise

namespace Arche.Lessons.Cosets.RelativeNormalityRoutes
open scoped Pointwise
open DihedralGroup
variable {G : Type*} [Group G]

private def squareSubgroup (s : Finset (DihedralGroup 4)) (e : 1 ∈ s)
    (m : ∀ a ∈ s, ∀ b ∈ s, a*b ∈ s) (i : ∀ a ∈ s, a⁻¹ ∈ s) : Subgroup (DihedralGroup 4) where
  carrier := s
  one_mem' := e
  mul_mem' {a b} ha hb := m a ha b hb
  inv_mem' {a} ha := i a ha

def K₀ := squareSubgroup {1,sr 0} (by decide) (by decide) (by decide)
def M₀ := squareSubgroup {1,r 2,sr 0,sr 2} (by decide) (by decide) (by decide)

theorem relative (H N K : Subgroup G) :
    (N ≤ H → N.Normal → (N.subgroupOf H).Normal) ∧
    (K ≤ H → ¬ (K.subgroupOf H).Normal → ¬ K.Normal) ∧
    K₀ ≤ M₀ ∧ (K₀.subgroupOf M₀).Normal ∧ M₀.Normal ∧ ¬K₀.Normal := by
  -- s1, s2
  have restrict (A : Subgroup G) (n : A.Normal) : (A.subgroupOf H).Normal :=
    ⟨fun x hx g => n.conj_mem x.val hx g.val⟩
  refine ⟨fun _ => restrict N, fun _ h n => h (restrict K n), ?_, ?_, ?_, ?_⟩
  -- s3: reflection tower in the square
  · exact (by decide : ({1,sr 0} : Finset (DihedralGroup 4)) ⊆ {1,r 2,sr 0,sr 2})
  · constructor
    intro x hx g
    have d : ∀ a ∈ ({1,sr 0} : Finset (DihedralGroup 4)), ∀ b ∈
        ({1,r 2,sr 0,sr 2} : Finset (DihedralGroup 4)), b*a*b⁻¹ = a := by decide
    change g.val*x.val*g.val⁻¹ ∈ K₀
    rw [d x.val hx g.val g.property]
    exact hx
  · constructor
    intro x hx g
    have d : ∀ a ∈ ({1,r 2,sr 0,sr 2} : Finset (DihedralGroup 4)), ∀ b : DihedralGroup 4,
        b*a*b⁻¹ ∈ ({1,r 2,sr 0,sr 2} : Finset (DihedralGroup 4)) := by decide
    exact d _ hx g
  · intro hn
    have d := hn.conj_mem (sr 0) (by exact (by decide : sr 0 ∈ ({1,sr 0} : Finset (DihedralGroup 4)))) (r 1)
    exact (by decide : (r 1 * sr 0 * (r 1)⁻¹) ∉ ({1,sr 0} : Finset (DihedralGroup 4))) d

private theorem joinOfPermuting (H N : Subgroup G) (p : (H : Set G)*N = (N : Set G)*H) :
    (↑(H ⊔ N) : Set G) = (H : Set G)*N := by
  let P : Subgroup G :=
    { carrier := (H : Set G)*N
      one_mem' := ⟨1,H.one_mem,1,N.one_mem,one_mul _⟩
      mul_mem' := by
        rintro _ _ ⟨a,ha,n,hn,rfl⟩ ⟨b,hb,m,hm,rfl⟩
        have d : n*b ∈ (H : Set G)*N := by rw [p]; exact ⟨n,hn,b,hb,rfl⟩
        obtain ⟨c,hc,k,hk,e⟩ := d
        exact ⟨_,H.mul_mem ha hc,_,N.mul_mem hk hm,by
          change c*k = n*b at e
          simp only [mul_assoc]; rw [← mul_assoc c, e, mul_assoc]⟩
      inv_mem' := by
        rintro _ ⟨a,ha,n,hn,rfl⟩
        rw [p,mul_inv_rev]
        exact ⟨_,N.inv_mem hn,_,H.inv_mem ha,rfl⟩ }
  exact Set.Subset.antisymm (show H ⊔ N ≤ P from sup_le
    (fun a ha => ⟨a,ha,1,N.one_mem,mul_one _⟩) (fun n hn => ⟨1,H.one_mem,n,hn,one_mul _⟩))
    (by rintro _ ⟨a,ha,n,hn,rfl⟩; exact (H ⊔ N).mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hn))

theorem move (H N : Subgroup G) [n : N.Normal] :
    (∀ a ∈ H, (fun x => a*x) '' (N : Set G) = (fun x => x*a) '' (N : Set G)) ∧
    (H : Set G)*N = (N : Set G)*H ∧ (↑(H ⊔ N) : Set G) = (H : Set G)*N ∧
    (N.subgroupOf (H ⊔ N)).Normal ∧ (N.subgroupOf H).Normal ∧
    (H.Normal → (H ⊔ N).Normal) := by
  -- s1
  have cross (a : G) : (fun x => a*x) '' (N : Set G) = (fun x => x*a) '' (N : Set G) := by
    ext x
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨_,n.conj_mem b hb a,inv_mul_cancel_right _ _⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨a⁻¹*b*a,by simpa using n.conj_mem b hb a⁻¹,by simp [← mul_assoc]⟩
  have p : (H : Set G)*N = (N : Set G)*H := by
    ext x
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      obtain ⟨c,hc,e⟩ := Set.ext_iff.mp (cross a) (a*b) |>.mp ⟨b,hb,rfl⟩
      exact ⟨c,hc,a,ha,e⟩
    · rintro ⟨b,hb,a,ha,rfl⟩
      obtain ⟨c,hc,e⟩ := Set.ext_iff.mp (cross a) (b*a) |>.mpr ⟨b,hb,rfl⟩
      exact ⟨a,ha,c,hc,e⟩
  -- s2 through s5
  exact ⟨fun a _ => cross a,p,joinOfPermuting H N p,
    (relative (H ⊔ N) N H).1 le_sup_right n,
    ⟨fun x hx g => n.conj_mem x.val hx g.val⟩,fun _ => inferInstance⟩

end Arche.Lessons.Cosets.RelativeNormalityRoutes
