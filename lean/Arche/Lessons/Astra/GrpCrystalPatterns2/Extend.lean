import Arche.Lessons.Astra.GrpCrystalPatterns2.Frames

/-! The first two steps of Bieberbach II. We generalize the construction of
`GrpCrystalPatterns1.Linear` from ℂ to any finite-dimensional real inner product space. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.Extend

open Arche.Lessons.Crystals.Bieberbach Module Submodule Frames
open scoped Classical
noncomputable section

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Γ Δ : Subgroup (V ≃ᵃⁱ[ℝ] V)}
variable [FiniteDimensional ℝ V]

/-- An abstract isomorphism marks out the same translations as the geometry. -/
lemma carries (h : IsCrystallographic Γ) (k : IsCrystallographic Δ) (φ : Γ ≃* Δ)
    (g : Γ) : lin (φ g : V ≃ᵃⁱ[ℝ] V) = 1 ↔ lin (g : V ≃ᵃⁱ[ℝ] V) = 1 := by
  obtain ⟨-, -, -, -, e⟩ := bieberbach.{u,u} rfl h
  rw [← mem_translations, ← mem_translations, ← e k φ]
  exact Subgroup.mem_map_iff_mem φ.injective

def translate (h : IsCrystallographic Γ) (k : IsCrystallographic Δ) (φ : Γ ≃* Δ) :
    lattice Γ →+ V where
  toFun x := (φ ⟨tr (x:V),x.2⟩ : V ≃ᵃⁱ[ℝ] V) 0
  map_zero' := by
    have e : (⟨tr ((0:lattice Γ) : V),(0:lattice Γ).2⟩ : Γ) = 1 := by
      apply Subtype.ext
      change tr (0:V) = 1
      ext; simp
    rw [e,map_one]; rfl
  map_add' x y := by
    have e : (⟨tr ((x+y:lattice Γ) : V),(x+y).2⟩ : Γ) =
        ⟨tr (x:V),x.2⟩ * ⟨tr (y:V),y.2⟩ := Subtype.ext (tr_add _ _).symm
    rw [e,map_mul,Subgroup.coe_mul,mul_zero',(carries h k φ _).mpr (lin_tr _)]
    rfl

lemma on_lattice (h : IsCrystallographic Γ) (k : IsCrystallographic Δ) (φ : Γ ≃* Δ)
    (x : lattice Γ) :
    (φ ⟨tr (x:V),x.2⟩ : V ≃ᵃⁱ[ℝ] V) = tr (translate h k φ x) :=
  eq_tr ((carries h k φ _).mpr (lin_tr _))

lemma extend (h : IsCrystallographic Γ) (T : lattice Γ →+ V) :
    ∃ F : V →ₗ[ℝ] V, ∀ z (m : z ∈ lattice Γ), F z = T ⟨z,m⟩ := by
  obtain ⟨⟨b,hb,_⟩,_⟩ := bieberbach.{u,u} rfl h
  let f (i : Fin (finrank ℝ V)) := T ⟨b i,(hb _).mpr (subset_span (Set.mem_range_self _))⟩
  let F : V →ₗ[ℝ] V := b.constr ℝ f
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

structure Extension (φ : Γ ≃* Δ) where
  F : V ≃ₗ[ℝ] V
  lift : ∀ (x : V) (hx : x ∈ lattice Γ), (φ ⟨tr x,hx⟩ : V ≃ᵃⁱ[ℝ] V) = tr (F x)
  lat : ∀ x, F x ∈ lattice Δ ↔ x ∈ lattice Γ
  acts : ∀ (g : Γ) (x : V),
    F (lin (g : V ≃ᵃⁱ[ℝ] V) x) = lin (φ g : V ≃ᵃⁱ[ℝ] V) (F x)

theorem extension (h : IsCrystallographic Γ) (k : IsCrystallographic Δ) (φ : Γ ≃* Δ) :
    Nonempty (Extension φ) := by
  obtain ⟨F,e⟩ := extend h (translate h k φ)
  have im (x : V) (hx : x ∈ lattice Γ) :
      (φ ⟨tr x,hx⟩ : V ≃ᵃⁱ[ℝ] V) = tr (F x) := by
    rw [e x hx]; exact on_lattice h k φ ⟨x,hx⟩
  have onto (y : V) (hy : y ∈ lattice Δ) : ∃ x ∈ lattice Γ, F x = y := by
    obtain ⟨g,hg⟩ := φ.surjective ⟨tr y,hy⟩
    have gn := eq_tr ((carries h k φ g).mp (by rw [hg]; exact lin_tr _))
    have mg : (g : V ≃ᵃⁱ[ℝ] V) 0 ∈ lattice Γ := by rw [mem_lattice,← gn]; exact g.2
    refine ⟨_,mg,tr_injective ?_⟩
    rw [← im _ mg,show (⟨tr ((g : V ≃ᵃⁱ[ℝ] V) 0),mg⟩ : Γ) = g from Subtype.ext gn.symm,hg]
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
  · have hx : x ∈ span ℝ (lattice Γ : Set V) := by rw [lattice_span h]; trivial
    refine LinearMap.eqOn_span
      (f := F.comp (lin (g : V ≃ᵃⁱ[ℝ] V)).toLinearEquiv.toLinearMap)
      (g := (lin (φ g : V ≃ᵃⁱ[ℝ] V)).toLinearEquiv.toLinearMap.comp F) ?_ hx
    intro b mb
    have ma := pointGroup_maps (Γ := Γ) (A := lin (g : V ≃ᵃⁱ[ℝ] V)) ⟨_,g.2,rfl⟩ mb
    have a : (⟨tr (lin (g : V ≃ᵃⁱ[ℝ] V) b),ma⟩ : Γ) = g * ⟨tr b,mb⟩ * g⁻¹ :=
      Subtype.ext (conj_tr _ _).symm
    change F (lin (g : V ≃ᵃⁱ[ℝ] V) b) = lin (φ g : V ≃ᵃⁱ[ℝ] V) (F b)
    apply tr_injective
    rw [← im _ ma,a,map_mul,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,
      im _ mb,conj_tr]

lemma unique (h : IsCrystallographic Γ) {φ : Γ ≃* Δ} (E E' : Extension φ) : E.F = E'.F := by
  ext1 x
  have hx : x ∈ span ℝ (lattice Γ : Set V) := by rw [lattice_span h]; trivial
  apply LinearMap.eqOn_span (f := E.F.toLinearMap) (g := E'.F.toLinearMap) _ hx
  intro b mb
  exact tr_injective ((E.lift b mb).symm.trans (E'.lift b mb))

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.Extend
