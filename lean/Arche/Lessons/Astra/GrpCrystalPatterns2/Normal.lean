import Arche.Lessons.Astra.GrpCrystalPatterns2.Codes
import Arche.Lessons.Astra.GrpCrystalPatterns2.Origin

/-! The complete affine action in integer coordinates, recorded by one word per linear part. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.Normal

open Arche.Lessons.Crystals.Bieberbach Shared RoundBase Frames Origin Integral Codes
open scoped Classical
noncomputable section

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Γ Δ : Subgroup (V ≃ᵃⁱ[ℝ] V)}
variable {n : ℕ} {H : Subgroup (IntGL n)}

def chart (F : V ≃ₗ[ℝ] Vec n) (s : V) := (Equiv.addRight s).trans F.toEquiv

variable (E : Integral.Frame Γ H) (s : V)

def matrix (g : Γ) : H := E.matrices (part g)
def shift (g : Γ) := E.F (offset s (g : V ≃ᵃⁱ[ℝ] V))

lemma in_chart (g : Γ) :
    view (chart E.F s) g = action (matrix E g) (shift E s g) := by
  funext x
  change E.F ((g : V ≃ᵃⁱ[ℝ] V) (E.F.symm x + -s) + s) = _
  have act (z : V) : E.F (lin (g : V ≃ᵃⁱ[ℝ] V) z) = linAct (matrix E g) (E.F z) :=
    E.acts (part g) z
  rw [apply_eq (g : V ≃ᵃⁱ[ℝ] V) (E.F.symm x + -s)]
  simp only [map_add,map_neg,map_sub,action,shift,offset,act,E.F.apply_symm_apply]
  abel

lemma matrix_fibre (g h : Γ) : matrix E g = matrix E h ↔
    lin (g : V ≃ᵃⁱ[ℝ] V) = lin (h : V ≃ᵃⁱ[ℝ] V) := by
  rw [matrix, matrix, E.matrices.injective.eq_iff]
  exact Subtype.ext_iff

lemma fibre (g : Γ) (a : Vec n) :
    (∃ h : Γ, matrix E h = matrix E g ∧ shift E s h = a) ↔ sameCoset a (shift E s g) := by
  constructor
  · rintro ⟨h,hh,rfl⟩
    have e := (matrix_fibre E _ _).mp hh
    have mem := (E.integral _).mpr (same_lin h.property g.property e)
    obtain ⟨u,hu⟩ := mem
    exact ⟨u,by rw [shift,shift,← map_sub,offset_sub s e, hu]⟩
  · rintro ⟨u,hu⟩
    let v := E.F.symm (embedZ u)
    have mv : v ∈ lattice Γ := (E.integral v).mp ⟨u,(E.F.apply_symm_apply _).symm⟩
    let h : Γ := ⟨tr v * (g : V ≃ᵃⁱ[ℝ] V),mul_mem (mem_lattice.mp mv) g.property⟩
    refine ⟨h,(matrix_fibre E _ _).mpr ?_,?_⟩
    · change lin (tr v * (g : V ≃ᵃⁱ[ℝ] V)) = _
      rw [map_mul,lin_tr,one_mul]
    · change E.F (offset s (tr v * (g : V ≃ᵃⁱ[ℝ] V))) = a
      rw [offset_tr,map_add,show E.F v = embedZ u from E.F.apply_symm_apply _,← hu]
      exact sub_add_cancel _ _

def lift (g : H) : Γ := pick (E.matrices.symm g)

lemma matrix_lift (g : H) : matrix E (lift E g) = g := by
  have p : part (lift E g) = E.matrices.symm g := Subtype.ext (pick_lin _)
  rw [matrix,p,E.matrices.apply_symm_apply]

lemma translations (a : Vec n) :
    action 1 a ∈ image (chart E.F s) Γ ↔ a ∈ Set.range embedZ := by
  have zero : shift E s 1 = 0 := by
    change E.F (offset s 1) = _
    rw [offset, map_one]
    change E.F ((0:V) + s - s) = _
    simp
  have ident : matrix E 1 = 1 := by
    rw [matrix,show part (1:Γ) = 1 from Subtype.ext (map_one lin),map_one]
  rw [← show sameCoset a (shift E s 1) ↔ a ∈ Set.range embedZ by
    rw [zero,sameCoset,sub_zero]; exact exists_congr fun _ => eq_comm, ← fibre E s 1]
  constructor
  · rintro ⟨g,m,h⟩
    obtain ⟨p,q⟩ := Codes.unique ((in_chart E s ⟨g,m⟩).symm.trans h)
    exact ⟨⟨g,m⟩,ident.symm ▸ (Subtype.ext p : matrix E ⟨g,m⟩ = 1),q⟩
  · rintro ⟨g,p,q⟩
    exact ⟨_,g.property, by rw [in_chart E s g,p,q,ident]; rfl⟩

lemma encode (hf : Finite H)
    (frac : ∀ g : Γ, Nat.card H • shift E s g ∈ Set.range embedZ) :
    ∃ c : Code H, image (chart E.F s) Γ = decode H c := by
  have nz : Nat.card H ≠ 0 := Nat.card_pos.ne'
  choose z hz using fun g : H => frac (lift E g)
  refine ⟨fun g => word (Nat.card H) (z g),?_⟩
  ext f
  constructor
  · rintro ⟨g,m,rfl⟩
    let h : Γ := ⟨g,m⟩
    let A := matrix E h
    have same := (fibre E s (lift E A) (shift E s h)).mp ⟨h,(matrix_lift E A).symm,rfl⟩
    obtain ⟨u,p,q⟩ := word_shift nz (hz A).symm same
    exact ⟨A,shift E s h,u,in_chart E s h,p,q⟩
  · rintro ⟨A,a,u,rfl,t,w⟩
    have c := (equal_words nz t (hz A).symm).mp w
    obtain ⟨g,p,q⟩ := (fibre E s (lift E A) a).mpr c
    exact ⟨_,g.property,by rw [in_chart E s g,p,q,matrix_lift]⟩

theorem normal_form [FiniteDimensional ℝ V] (hn : Module.finrank ℝ V = n)
    (h : IsCrystallographic Γ) {S : Set (Subgroup (IntGL n))} (cat : Catalogue S) :
    ∃ H ∈ S, ∃ (E : Integral.Frame Γ H) (s : V) (c : Code H),
      Nat.card H = Nat.card (pointGroup Γ) ∧
      (∀ g : Γ, Nat.card H • shift E s g ∈ Set.range embedZ) ∧
      (∀ a, action 1 a ∈ image (chart E.F s) Γ ↔ a ∈ Set.range embedZ) ∧
      image (chart E.F s) Γ = decode H c := by
  obtain ⟨s,hs⟩ := normalize h
  obtain ⟨H,m,⟨E⟩⟩ := coordinates hn h cat
  have card := Nat.card_congr E.matrices.symm.toEquiv
  have frac (g : Γ) : Nat.card H • shift E s g ∈ Set.range embedZ := by
    rw [card,shift, ← map_nsmul, E.integral]
    exact hs g
  obtain ⟨c,hc⟩ := encode E s (cat.2.1 H m).1 frac
  exact ⟨H,m,E,s,c,card,frac,translations E s,hc⟩

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.Normal
