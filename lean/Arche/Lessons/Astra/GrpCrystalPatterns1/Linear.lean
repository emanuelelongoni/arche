import Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Linear
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Submodule Module

variable {Γ Δ : Group2} {φ : Γ ≃* Δ}

/-- The induced action on translations. -/
def Carries (φ : Γ ≃* Δ) := ∀ g : Γ, lin (φ g : Motion) = 1 ↔ lin (g : Motion) = 1

lemma carries (h : IsCrystallographic Γ) (k : IsCrystallographic Δ) (φ : Γ ≃* Δ) :
    Carries φ := by
  obtain ⟨-, -, -, -, e⟩ := bieberbach.{0,0} Complex.finrank_real_complex h
  intro g
  rw [← mem_translations,← mem_translations,← e k φ]
  exact Subgroup.mem_map_iff_mem φ.injective

def translate (φ : Γ ≃* Δ) (p : Carries φ) : lattice Γ →+ ℂ where
  toFun x := (φ ⟨tr (x:ℂ),x.2⟩ : Motion) 0
  map_zero' := by
    have e : (⟨tr ((0:lattice Γ) : ℂ),(0:lattice Γ).2⟩ : Γ) = 1 := by
      apply Subtype.ext
      change tr (0:ℂ) = 1
      ext; simp
    rw [e,map_one]; rfl
  map_add' x y := by
    have e : (⟨tr ((x+y:lattice Γ) : ℂ),(x+y).2⟩ : Γ) =
        ⟨tr (x:ℂ),x.2⟩ * ⟨tr (y:ℂ),y.2⟩ := Subtype.ext (tr_mul _ _).symm
    rw [e,map_mul,Subgroup.coe_mul,mul_zero',(p _).mpr (lin_tr _)]
    rfl

lemma translate_spec (p : Carries φ) (x : lattice Γ) :
    (φ ⟨tr (x:ℂ),x.2⟩ : Motion) = tr (translate φ p x) :=
  eq_tr ((p _).mpr (lin_tr _))

lemma extend (h : IsCrystallographic Γ) (T : lattice Γ →+ ℂ) :
    ∃ F : ℂ →ₗ[ℝ] ℂ, ∀ z (m : z ∈ lattice Γ), F z = T ⟨z,m⟩ := by
  obtain ⟨b,hb⟩ := lattice_basis h
  let f (i : Fin 2) := T ⟨b i,(hb _).mpr (subset_span (Set.mem_range_self _))⟩
  let F : ℂ →ₗ[ℝ] ℂ := b.constr ℝ f
  refine ⟨F,fun z m => ?_⟩
  induction (hb z).mp m using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact b.constr_basis ℝ f i
  | zero => exact (map_zero F).trans (map_zero T).symm
  | add x y mx my ax ay =>
    have ex := ax ((hb x).mpr mx)
    have ey := ay ((hb y).mpr my)
    rw [map_add,ex,ey,← map_add]
    rfl
  | smul a x mx ax =>
    have ex := ax ((hb x).mpr mx)
    rw [map_zsmul,ex,← map_zsmul]
    rfl

/-- Linear extension of an abstract isomorphism on the lattice. -/
structure Extension (φ : Γ ≃* Δ) where
  F : ℂ ≃ₗ[ℝ] ℂ
  lift : ∀ (x : ℂ) (hx : x ∈ lattice Γ), (φ ⟨tr x,hx⟩ : Motion) = tr (F x)
  lat : ∀ x, F x ∈ lattice Δ ↔ x ∈ lattice Γ
  acts : ∀ (g : Γ) (x : ℂ), F (lin (g:Motion) x) = lin (φ g : Motion) (F x)

theorem extension (h : IsCrystallographic Γ) (k : IsCrystallographic Δ) (φ : Γ ≃* Δ) :
    Nonempty (Extension φ) := by
  have p := carries h k φ
  obtain ⟨F,e⟩ := extend h (translate φ p)
  have im (x : ℂ) (hx : x ∈ lattice Γ) :
      (φ ⟨tr x,hx⟩ : Motion) = tr (F x) := by
    rw [e x hx]; exact translate_spec p ⟨x,hx⟩
  have onto (y : ℂ) (hy : y ∈ lattice Δ) : ∃ x ∈ lattice Γ, F x = y := by
    obtain ⟨g,hg⟩ := φ.surjective ⟨tr y,hy⟩
    have gn := eq_tr ((p g).mp (by rw [hg]; exact lin_tr _))
    have mg : (g:Motion) 0 ∈ lattice Γ := by rw [mem_lattice,← gn]; exact g.2
    refine ⟨_,mg,tr_inj ?_⟩
    rw [← im _ mg,show (⟨tr ((g:Motion) 0),mg⟩ : Γ) = g from Subtype.ext gn.symm,hg]
  have sj : Function.Surjective F := by
    rw [← LinearMap.range_eq_top,eq_top_iff,← lattice_span k,span_le]
    intro y hy
    obtain ⟨x,_,e⟩ := onto y hy
    exact ⟨x,e⟩
  have inj := LinearMap.injective_iff_surjective.mpr sj
  refine ⟨⟨LinearEquiv.ofBijective F ⟨inj,sj⟩,im,fun x => ?_,fun g x => ?_⟩⟩
  · constructor
    · intro m
      obtain ⟨y,my,e⟩ := onto (F x) m
      rwa [← inj e]
    · intro m
      change tr (F x) ∈ Δ
      rw [← im x m]; exact (φ _).2
  · obtain ⟨b,hb⟩ := lattice_basis h
    suffices F.comp (lin (g:Motion)).toLinearEquiv.toLinearMap =
        (lin (φ g:Motion)).toLinearEquiv.toLinearMap.comp F from
      LinearMap.congr_fun this x
    apply b.ext
    intro i
    have mi := (hb _).mpr (subset_span (Set.mem_range_self i))
    have ma := pointGroup_maps (Γ := Γ) (A := lin (g:Motion)) ⟨_,g.2,rfl⟩ mi
    have a : (⟨tr (lin (g:Motion) (b i)),ma⟩ : Γ) = g * ⟨tr (b i),mi⟩ * g⁻¹ :=
      Subtype.ext (conj_tr _ _).symm
    change F (lin (g:Motion) (b i)) = lin (φ g:Motion) (F (b i))
    apply tr_inj
    rw [← im _ ma,a,map_mul,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,
      im _ mi,conj_tr]

variable (E : Extension φ)

lemma Extension.sign (E : Extension φ) (g : Γ) :
    dt (lin (φ g:Motion)) = dt (lin (g:Motion)) := by
  have e : (lin (φ g:Motion)).toLinearEquiv.toLinearMap =
      E.F.toLinearMap ∘ₗ (lin (g:Motion)).toLinearEquiv.toLinearMap ∘ₗ E.F.symm.toLinearMap := by
    ext x
    change lin (φ g:Motion) x = E.F (lin (g:Motion) (E.F.symm x))
    rw [E.acts,E.F.apply_symm_apply]
  unfold dt; rw [e,LinearMap.det_conj]

end Arche.Lessons.Astra.GrpCrystalPatterns1.Linear
