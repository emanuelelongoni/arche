import Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Nets
import Arche.Lessons.Astra.GrpCrystalPatterns1.Affine

/-! Rotation centres and similarity of groups with at least three rotations. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Turns
open Set
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared
open Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Shared

variable {Γ Δ : Group2} {m : ℕ}

def OnlyTurns (Γ : Group2) := ∀ A ∈ pointGroup Γ, dt A = 1

lemma order (h : Net Γ) (u : OnlyTurns Γ) :
    allowed (Nat.card (pointGroup Γ)) ∧ pointGroup Γ = C (Nat.card (pointGroup Γ)) := by
  obtain ⟨m,hm,e⟩ := Rotations.step1 h.crystal u
  change pointGroup Γ = C m at e
  have v : m ≠ 0 := by unfold allowed at hm; omega
  rw [e,Point.size v]
  exact ⟨hm,rfl⟩

/-- State the group formula in the original coordinates, with s as new origin. -/
theorem normal (m1 : 1 < m) (e : pointGroup Γ = C m) :
    (∃ r ∈ Γ, lin r = R m) ∧ ∀ r ∈ Γ, lin r = R m →
    ∃ s : ℂ, r s = s ∧ ∀ g : Motion,
      g ∈ Γ ↔ ∃ v ∈ lattice Γ, ∃ k : ℕ, ∀ z, g (s+z) = s+(v+(R m ^ k) z) := by
  have mem : R m ∈ pointGroup Γ := by rw [e]; exact Subgroup.mem_zpowers _
  refine ⟨mem,fun r mr lr => ?_⟩
  obtain ⟨s,rs,_⟩ := movement (g := r) (by rw [lr,R_sign]) (by rw [lr]; exact Coordinates.R_ne m1)
  have act (k : ℕ) (z : ℂ) : (r ^ k) (s+z) = s + (R m ^ k) z := by
    have fs : (r ^ k) s = s := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ]; change (r ^ k) (r s) = s; rwa [rs]
    have w := Count.sub_map (r ^ k) (s+z) s
    rw [fs,add_sub_cancel_left,map_pow,lr] at w
    exact (sub_eq_iff_eq_add.mp w).trans (add_comm _ _)
  have eval (v : ℂ) (k : ℕ) (z : ℂ) : (tr v * r ^ k) (s+z) = s+(v+(R m ^ k) z) := by
    change v + (r ^ k) (s+z) = _
    rw [act]
    abel
  refine ⟨s,rs,fun g => ⟨fun mg => ?_,?_⟩⟩
  · obtain ⟨k,eq⟩ := Point.as_pow (show 0 < m by omega)
      (show lin g ∈ C m by rw [← e]; exact ⟨g,mg,rfl⟩)
    have t := eq_tr (γ := g*(r^k)⁻¹) (by rw [map_mul,map_inv,map_pow,lr,eq,mul_inv_cancel])
    refine ⟨_,show (g*(r^k)⁻¹) 0 ∈ lattice Γ by
      rw [mem_lattice,← t]; exact mul_mem mg (inv_mem (pow_mem mr _)), k,fun z => ?_⟩
    rw [← eval,← t,inv_mul_cancel_right]
  · rintro ⟨v,mv,k,h⟩
    have w : g = tr v * r^k := by
      ext1 z
      simpa using (h (z-s)).trans (eval v k (z-s)).symm
    rw [w]
    exact mul_mem mv (pow_mem mr k)

lemma triangle (a : allowed m) (b : 3 ≤ m) : m = 3 ∨ m = 4 ∨ m = 6 := by
  unfold allowed at a
  omega

lemma det_rot (a : allowed m) (b : 3 ≤ m) {v : ℂ} (nz : v ≠ 0) : D v (R m v) ≠ 0 := by
  obtain ⟨_,_,_,pos,_⟩ := ζ_rel (triangle a b)
  have := norm_pos_iff.mpr nz
  have eq : D v (R m v) = (ζ m : ℂ).im * ‖v‖ ^ 2 := by
    rw [D,R_apply,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  rw [eq]
  positivity

theorem shortest_pair (a : allowed m) (b : 3 ≤ m) (e : pointGroup Γ = C m)
    {v : ℂ} (s : Short Γ v) : Generates (lattice Γ) v (R m v) := by
  have u : R m ∈ pointGroup Γ := by rw [e]; exact Subgroup.mem_zpowers _
  refine Nets.shortest_basis s ⟨pointGroup_maps u s.1, det_rot a b s.2.1,fun z mz hz => ?_⟩
  rw [LinearIsometryEquiv.norm_map]
  exact s.2.2 z mz (right_ne hz)

/-- Conjugating a non-real rotation to an orthogonal rotation forces the
linear map to be a similarity. The target root is the original one or its conjugate. -/
theorem metric (a : allowed m) (b : 3 ≤ m) (F : ℂ ≃ₗ[ℝ] ℂ) (u : Circle)
    (act : ∀ z, F (R m z) = u * F z) (v : ℂ) : Similarity (fun z => F z + v) := by
  obtain ⟨t,_,rel,_,_⟩ := ζ_rel (triangle a b)
  have f1 : F 1 ≠ 0 := by simp
  have act1 : F (ζ m) = u * F 1 := by simpa [R_apply] using act 1
  have rel' : (u:ℂ)^2 = t * u - 1 := by
    have e := act (ζ m)
    rw [R_apply,← pow_two,rel,← zsmul_eq_mul,map_sub,map_zsmul,zsmul_eq_mul,act1] at e
    apply mul_right_cancel₀ f1
    linear_combination -e
  have prod : (ζ m : ℂ) * conj (ζ m : ℂ) = 1 := by
    rw [Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one]
  have sum : (ζ m : ℂ) + conj (ζ m : ℂ) = t := by
    apply mul_left_cancel₀ (Circle.coe_ne_zero (ζ m))
    linear_combination rel + prod
  have roots : ((u:ℂ) - (ζ m : ℂ)) * ((u:ℂ) - conj (ζ m : ℂ)) = 0 := by
    linear_combination rel' - (u:ℂ)*sum + prod
  have norm (z : ℂ) : ‖F z‖ = ‖F 1‖ * ‖z‖ := by
    obtain ⟨p,q,rfl⟩ := write_pair (det_rot a b one_ne_zero) z
    rw [R_apply,mul_one]
    rcases mul_eq_zero.mp roots with e|e
    · have eq : F (p • 1 + q • (ζ m : ℂ)) = F 1 * (p • 1 + q • (ζ m : ℂ)) := by
        rw [map_add,map_smul,map_smul,act1,sub_eq_zero.mp e]
        simp only [Complex.real_smul]
        ring
      rw [eq,norm_mul]
    · have eq : F (p • 1 + q • (ζ m : ℂ)) = F 1 * conj (p • 1 + q • (ζ m : ℂ)) := by
        rw [map_add,map_smul,map_smul,act1,sub_eq_zero.mp e]
        simp only [Complex.real_smul,map_add,map_mul,map_one,Complex.conj_ofReal]
        ring
      rw [eq,norm_mul,Complex.norm_conj]
  refine ⟨_,norm_pos_iff.mpr f1,fun z w => ?_⟩
  rw [dist_eq_norm,add_sub_add_right_eq_sub,← map_sub,norm,dist_eq_norm]

def ByAffine (Γ Δ : Group2) (m : ℕ) :=
  ∃ (F : ℂ ≃ₗ[ℝ] ℂ) (v : ℂ) (φ : Γ ≃* Δ),
    (∀ g : Γ, ∀ z, F ((g:Motion) z) + v = (φ g:Motion) (F z + v)) ∧
    (3 ≤ m → Similarity (fun z => F z + v))

theorem conjugate (h : Net Γ) (u : OnlyTurns Γ) (j : Net Δ) (w : OnlyTurns Δ)
    (same : Nat.card (pointGroup Γ) = Nat.card (pointGroup Δ)) :
    ByAffine Γ Δ (Nat.card (pointGroup Γ)) := by
  obtain ⟨φ⟩ := (fewSymmetries.1.2.2 Γ Δ h.crystal j.crystal u w).mpr same
  obtain ⟨E⟩ := Linear.extension h.crystal j.crystal φ
  obtain ⟨v,hv⟩ := Affine.average h.crystal E
  refine ⟨E.F,v,φ,fun g z => ?_,fun hi => ?_⟩
  · rw [apply_eq (g:Motion) z,apply_eq (φ g:Motion) (E.F z + v),map_add,map_add,E.acts]
    conv_lhs => rw [hv g,Affine.Df]
    abel
  · obtain ⟨a,e⟩ := order h u
    obtain ⟨r,mr,lr⟩ := (normal (by omega) e).1
    let s : Γ := ⟨r,mr⟩
    have pos := w (lin (φ s:Motion)) ⟨_,(φ s).2,rfl⟩
    rcases rot_or_refl (lin (φ s:Motion)) with ⟨_,z,hz⟩ | ⟨neg,_⟩
    · refine metric a hi E.F z (fun x => ?_) _
      have act := E.acts s x
      rw [show lin (s:Motion) = _ from lr,hz] at act
      exact act
    · linarith

theorem certificate (h : Net Γ) (u : OnlyTurns Γ) (n : Nat.card (pointGroup Γ) = m) :
    allowed m ∧ pointGroup Γ = C m ∧
    (2 ≤ m → (∃ r ∈ Γ, lin r = R m) ∧ ∀ r ∈ Γ, lin r = R m →
      ∃ s : ℂ, r s = s ∧ ∀ g : Motion,
        g ∈ Γ ↔ ∃ v ∈ lattice Γ, ∃ k : ℕ, ∀ z, g (s+z) = s+(v+(R m ^ k) z)) ∧
    (3 ≤ m → ∀ v, Short Γ v → Generates (lattice Γ) v (R m v)) ∧
    (∀ Δ, Net Δ → OnlyTurns Δ → (m = Nat.card (pointGroup Δ) → ByAffine Γ Δ m) ∧
      (m ≠ Nat.card (pointGroup Δ) → ¬ Iso Γ Δ)) ∧
    ∀ k, allowed k → ∃ Δ, Net Δ ∧ OnlyTurns Δ ∧ Nat.card (pointGroup Δ) = k := by
  subst m
  obtain ⟨a,e⟩ := order h u
  refine ⟨a,e,fun lo => normal lo e,fun hi _ => shortest_pair a hi e,
    fun Δ j w => ⟨conjugate h u j w, fun d i =>
      d ((fewSymmetries.1.2.2 Γ Δ h.crystal j.crystal u w).mp i)⟩,fun k hk => ?_⟩
  obtain ⟨Δ,j,w,c⟩ := fewSymmetries.1.2.1 k hk
  exact ⟨Δ,Net.of_crystal j,w,c⟩

end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Turns
