import Arche.Lessons.Astra.GrpCrystalPatterns2.PlaneTable

/-! Basis transport for the low-order point groups and arbitrary grids for p1 and p2. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.PlaneBases

open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open Arche.Lessons.Astra.GrpCrystalPatterns1
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared
open Catalogue Rows Lattices Point PlaneTable
open scoped Classical
noncomputable section

open scoped RealInnerProductSpace

variable {Γ Δ : Group2} {b : Grid} {p q : ℂ} {n : ℕ}

lemma grid_basis (l : lattice Γ = L b) : BasisFor Γ (P b) (Q b) := by
  rw [BasisFor,l]
  exact ⟨D_ne_iff.mpr (nondegenerate b),fun _ => mem_L⟩

lemma mapped (F : ℂ ≃ₗ[ℝ] ℂ) (l : ∀ z, F z ∈ lattice Δ ↔ z ∈ lattice Γ)
    (h : BasisFor Γ p q) : BasisFor Δ (F p) (F q) := by
  have li := h.1.map' F.toLinearMap (LinearMap.ker_eq_bot.mpr F.injective)
  rw [show (F.toLinearMap ∘ ![p,q]) = ![F p,F q] from
    funext fun i => by fin_cases i <;> rfl] at li
  refine ⟨li,fun z => ?_⟩
  obtain ⟨v,rfl⟩ := F.surjective z
  rw [l,h.2]
  refine exists_congr fun w => ?_
  have e : lc (F p) (F q) w = F (lc p q w) := by
    simp only [lc_apply,← zsmul_eq_mul,map_add,map_zsmul]
  rw [e,F.injective.eq_iff]

lemma any_grid (h : IsCrystallographic Γ) : HasShape Γ .anyGrid := by
  obtain ⟨b,hb⟩ := lattice_basis h
  have hli := b.linearIndependent
  rw [show (b : Fin 2 → ℂ) = ![b 0,b 1] from funext fun i => by fin_cases i <;> rfl] at hli
  refine ⟨b 0,b 1,⟨hli,fun z => ?_⟩,trivial⟩
  rw [hb, show Set.range b = {b 0,b 1} by ext; simp [Fin.exists_fin_two,eq_comm],
    Submodule.mem_span_pair]
  constructor
  · rintro ⟨x,y,h⟩; exact ⟨(x,y),by simpa [lc_apply] using h⟩
  · rintro ⟨w,h⟩; exact ⟨w.1,w.2,by simpa [lc_apply] using h⟩

/-- Neither a trivial point group nor a half turn restricts the choice of lattice. -/
theorem arbitrary (hp : LinearIndependent ℝ ![p,q]) (hn : n = 1 ∨ n = 2) :
    ∃ Γ : Group2, IsCrystallographic Γ ∧ BasisFor Γ p q ∧ pointGroup Γ = C n := by
  have nz : 0 < n := by omega
  have hθ : ∀ v, lin (ρ n) (lc p q v) = lc p q (rotAut n v) := by
    rcases hn with rfl|rfl
    · intro v; rw [lin_ρ,R_one]; rfl
    · intro v; rw [lin_ρ,R_two,← map_neg]; rfl
  have hpw : ρ n ^ n = tr (lc p q 0) := by
    rw [ρ,R,mot_pow,ζ_pow nz.ne',mot_one,map_zero]; ext; simp
  have ord : orderOf (lin (ρ n)) = n := by rw [lin_ρ]; exact ζ_order nz.ne'
  exact ⟨Grp (lc p q) (ρ n) (rotAut n) hθ,crystallographic (D_ne_iff.mp hp) nz hpw,
    ⟨hp,lattice_Grp nz ord hpw⟩,by rw [pointGroup_Grp,lin_ρ]; rfl⟩

/-- A real linear change of coordinates need not preserve angles or lengths.
The orthogonality or equality needed in the table follows again from the
reflection, which is an isometry in the new plane. -/
lemma move_rect (h : IsCrystallographic Γ) (d : IsCrystallographic Δ) (i : Iso Γ Δ)
    (b : BasisFor Γ p q) (u : ∃ A ∈ pointGroup Γ, dt A = -1 ∧ A p = p ∧ A q = -q)
    (w : ∀ A ∈ pointGroup Γ, dt A = -1 → (A p = p ∧ A q = -q) ∨ (A p = -p ∧ A q = q)) :
    HasShape Δ .rectangular := by
  obtain ⟨φ⟩ := i
  obtain ⟨E⟩ := Linear.extension h d φ
  refine ⟨_,_,mapped E.F E.lat b,?_,?_⟩
  · obtain ⟨_,⟨g,m,rfl⟩,_,a,c⟩ := u
    let B := lin (φ ⟨g,m⟩ : Motion)
    have eb : ⟪B (E.F p),B (E.F q)⟫ = ⟪E.F p,E.F q⟫ := B.inner_map_map _ _
    have bp : B (E.F p) = E.F p := (E.acts ⟨g,m⟩ p).symm.trans (congrArg E.F a)
    have bq : B (E.F q) = -E.F q :=
      (E.acts ⟨g,m⟩ q).symm.trans ((congrArg E.F c).trans (map_neg _ _))
    rw [bp,bq,inner_neg_right] at eb
    linarith
  · intro B m s
    obtain ⟨g,rfl⟩ := back φ m
    rw [← E.acts, ← E.acts]
    rw [E.sign] at s
    rcases w _ ⟨_,g.property,rfl⟩ s with ⟨a,c⟩|⟨a,c⟩
    · exact .inl ⟨congrArg E.F a,by rw [c,map_neg]⟩
    · exact .inr ⟨by rw [a,map_neg],congrArg E.F c⟩

lemma move_rhomb (h : IsCrystallographic Γ) (d : IsCrystallographic Δ) (i : Iso Γ Δ)
    (b : BasisFor Γ p q) (u : ∃ A ∈ pointGroup Γ, dt A = -1 ∧ A p = q)
    (w : ∀ A ∈ pointGroup Γ, dt A = -1 → (A p = q ∧ A q = p) ∨ (A p = -q ∧ A q = -p)) :
    HasShape Δ .rhombic := by
  obtain ⟨φ⟩ := i
  obtain ⟨E⟩ := Linear.extension h d φ
  refine ⟨_,_,mapped E.F E.lat b,?_,?_⟩
  · obtain ⟨_,⟨g,m,rfl⟩,_,a⟩ := u
    have e := E.acts ⟨g,m⟩ p
    rw [show lin ((⟨g,m⟩ : Γ) : Motion) p = q from a] at e
    rw [e,LinearIsometryEquiv.norm_map]
  · intro B m s
    obtain ⟨g,rfl⟩ := back φ m
    rw [← E.acts, ← E.acts]
    rw [E.sign] at s
    rcases w _ ⟨_,g.property,rfl⟩ s with ⟨a,c⟩|⟨a,c⟩
    · exact .inl ⟨congrArg E.F a,congrArg E.F c⟩
    · exact .inr ⟨by rw [a,map_neg],by rw [c,map_neg]⟩

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.PlaneBases
