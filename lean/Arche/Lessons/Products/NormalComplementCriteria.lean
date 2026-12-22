import Mathlib.GroupTheory.Complement
import Mathlib.Tactic.Group

namespace Arche.Lessons.Products.NormalComplementCriteria

variable {G : Type*} [Group G] (N H : Subgroup G)

def μ (p : N × H) : G := p.1.val * p.2.val

def preserves {A B : Type*} [Mul A] [Mul B] (f : A → B) :=
  ∀ x y, f (x*y) = f x * f y

-- The two conditions on a complement: NH = G and N ∩ H = {e}.
def compl := (∀ g : G, ∃ n ∈ N, ∃ h ∈ H, n * h = g) ∧ N ⊓ H = ⊥

theorem certificate (hn : N.Normal) (c : compl N H) :
    ∃ ρ : G → N, (∀ n : N, ∀ h : H, ρ (n.val*h.val) = n) ∧
    let B := ∀ h : H, ∀ n : N, h.val*n.val = n.val*h.val
    (H.Normal ↔ B) ∧ (B ↔ preserves ρ) ∧ (B ↔ preserves (μ N H)) ∧
    (B → N.Normal ∧ H.Normal ∧ compl N H ∧
      (∃ e : N × H ≃* G, ⇑e = μ N H) ∧
      ∃ r : G →* N, ⇑r = ρ ∧ (∀ n : N, r n.val = n) ∧ r.ker = H) := by
  classical
  -- Unique factorisation, which the proof quotes
  have comp : N.IsComplement' H :=
    Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr c.2)
      (Set.eq_univ_iff_forall.mpr fun g => by
        obtain ⟨n, hn, h, hh, e⟩ := c.1 g
        exact ⟨n, hn, h, hh, e⟩)
  have bij : Function.Bijective (μ N H) := comp
  let e := Equiv.ofBijective (μ N H) bij
  let ρ := fun g => (e.symm g).1
  have coord (n : N) (h : H) : ρ (n.val*h.val) = n :=
    congrArg Prod.fst (e.symm_apply_apply (n,h))
  have fixN (n : N) : ρ n.val = n := by simpa using coord n 1
  have kill (h : H) : ρ h.val = 1 := by simpa using coord 1 h
  let B := ∀ h : H, ∀ n : N, h.val*n.val = n.val*h.val
  -- Steps 1 and 2
  have s1 (a : H.Normal) : B := fun h n =>
    (Subgroup.commute_of_normal_of_disjoint N H hn a comp.disjoint _ _ n.property h.property).eq.symm
  have s2 (b : B) : H.Normal := by
    constructor
    intro x hx g
    obtain ⟨⟨n,h⟩, rfl⟩ := bij.2 g
    let y : H := h * ⟨x,hx⟩ * h⁻¹
    change n.val*h.val*x*(n.val*h.val)⁻¹ ∈ H
    rw [show n.val*h.val*x*(n.val*h.val)⁻¹ = n.val*y.val*n.val⁻¹ by
          change _ = n.val*(h.val*x*h.val⁻¹)*n.val⁻¹
          group, ← b y n, mul_inv_cancel_right]
    exact y.property
  have move (b : B) (n m : N) (h k : H) :
      n.val*h.val*(m.val*k.val) = (n*m).val*(h*k).val := by
    simp only [Subgroup.coe_mul, mul_assoc]
    rw [← mul_assoc h.val, b h m, mul_assoc]
  -- Steps 3 and 4
  have s3 (b : B) : preserves ρ := by
    intro x y
    obtain ⟨⟨n,h⟩, rfl⟩ := bij.2 x
    obtain ⟨⟨m,k⟩, rfl⟩ := bij.2 y
    unfold μ
    rw [move b, coord, coord, coord]
  have s4 (p : preserves ρ) : B := by
    intro h n
    let z : N := ⟨h.val*n.val*h.val⁻¹, hn.conj_mem _ n.property _⟩
    have hz : z.val*h.val = h.val*n.val := inv_mul_cancel_right _ _
    have eq := coord z h
    rw [hz, p, kill, fixN, one_mul] at eq
    exact hz.symm.trans (congrArg (fun w : N => w.val*h.val) eq.symm)
  -- Step 5
  have s5 : B ↔ preserves (μ N H) := by
    constructor
    · exact fun b x y => (move b x.1 y.1 x.2 y.2).symm
    · intro p h n
      simpa [μ] using (p (1,h) (n,1)).symm
  -- Step 6
  refine ⟨ρ,coord,⟨s1,s2⟩,⟨s3,s4⟩,s5,?_⟩
  intro b
  let r : G →* N := { toFun := ρ, map_one' := fixN 1, map_mul' := s3 b }
  refine ⟨hn,s2 b,c,⟨{ toEquiv := e, map_mul' := s5.mp b },rfl⟩,r,rfl,fixN,?_⟩
  ext g
  change ρ g = 1 ↔ g ∈ H
  constructor
  · obtain ⟨⟨n,h⟩, rfl⟩ := bij.2 g
    unfold μ
    rw [coord]
    intro he
    change n = 1 at he
    subst n
    simp
  · exact fun hg => kill ⟨g,hg⟩

#print axioms certificate
end Arche.Lessons.Products.NormalComplementCriteria
