import Arche.Lessons.Astra.GrpCrystalPatterns2.PlaneTable

/-! Rotations in the positive half, the reflection coset, and separation by
the determinant and the cardinality of the point group. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.PlanePoint

open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open Arche.Lessons.Astra.GrpCrystalPatterns1
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared
open Catalogue Rows Lattices Point PlaneTable
open scoped Classical
noncomputable section

variable {Γ Δ : Group2} {n : ℕ} {k : Kind}

lemma signs (h : IsCrystallographic Γ) (d : IsCrystallographic Δ) (i : Iso Γ Δ) :
    HasReflection Γ ↔ HasReflection Δ := by
  obtain ⟨φ⟩ := i
  obtain ⟨E⟩ := Linear.extension h d φ
  constructor
  · rintro ⟨_,⟨a,ma,rfl⟩,s⟩
    exact ⟨_,⟨_,(φ ⟨a,ma⟩).property,rfl⟩,(E.sign ⟨a,ma⟩).trans s⟩
  · rintro ⟨B,m,s⟩
    obtain ⟨a,w⟩ := back φ m
    exact ⟨_,⟨_,a.property,rfl⟩,by rw [← E.sign a,w,s]⟩

lemma positive (u : ¬ HasReflection Γ) (A : Orth) (m : A ∈ pointGroup Γ) : dt A = 1 :=
  ((rot_or_refl A).resolve_right (fun v => u ⟨_,m,v.1⟩)).1

lemma cyclic (h : IsCrystallographic Γ) (u : ¬ HasReflection Γ)
    (a : allowed n) (p : pointGroup (half Γ) = C n) : CyclicData Γ n := by
  have eq : pointGroup Γ = C n := by
    rw [← p]; ext A; rw [rotation_half]
    exact ⟨fun m => ⟨m,positive u A m⟩,And.left⟩
  have nz : n ≠ 0 := by unfold allowed at a; omega
  have card : Nat.card (pointGroup Γ) = n := by rw [eq, size nz]
  obtain ⟨m,hm,φ,w,⟨j⟩⟩ := TurningHalf.classify h (positive u)
  obtain ⟨Δ,d,_,hd,⟨j'⟩⟩ := TurningHalf.realise hm w
  have em := FewSymmetries.card_eq h d (j.trans j'.symm)
  rw [card,hd] at em
  clear hd
  subst m
  exact ⟨eq,card,φ,w,⟨j⟩⟩

theorem point_cases (h : IsCrystallographic Γ) :
    ∃ n, allowed n ∧ pointGroup (half Γ) = C n ∧
      (if HasReflection Γ then PointData Γ n else CyclicData Γ n) := by
  obtain ⟨n,a,p⟩ := Rotations.step1 (half_crystallographic h) (all_rot Γ)
  refine ⟨n,a,p,?_⟩
  split
  · next r =>
    obtain ⟨B,m,s⟩ := r
    exact describe (by unfold allowed at a; omega) m s p
  · next u => exact cyclic h u a p

def total (k : Kind) := if reflected k then 2 * order k else order k

lemma rev_model (k : Kind) (r : reflected k = true) : PointData k.group (order k) := by
  cases k with
  | pos _ => contradiction
  | pm =>
    change PointData pm 1
    rw [Arche.Lessons.Astra.GrpCrystalPatterns1.Models.pm_eq]
    exact Negative.full_point (kappa_zero (.plain .square))
  | pg =>
    change PointData pg 1
    rw [Arche.Lessons.Astra.GrpCrystalPatterns1.Models.pg_eq]
    exact Negative.full_point Arche.Lessons.Astra.GrpCrystalPatterns1.Models.glide
  | cm =>
    change PointData cm 1
    rw [Arche.Lessons.Astra.GrpCrystalPatterns1.Models.cm_eq]
    exact Negative.full_point (kappa_zero (.plain .centred))
  | mixed w => exact row_point w

lemma model (k : Kind) :
    (HasReflection k.group ↔ reflected k = true) ∧ Nat.card (pointGroup k.group) = total k := by
  by_cases r : reflected k = true
  · obtain ⟨_,⟨B,s,hp⟩,card⟩ := rev_model k r
    have m : B ∈ pointGroup k.group := by
      rw [hp]; exact Subgroup.subset_closure (by simp)
    exact ⟨iff_of_true ⟨_,m,s⟩ r,by rw [total,ite_eq_left r]; exact card⟩
  cases k with
  | pos a =>
    have p : pointGroup (Kind.pos a).group = C a.n :=
      Arche.Lessons.Astra.GrpCrystalPatterns1.Positive.base_point (fits a)
    refine ⟨iff_of_false ?_ r,?_⟩
    · rintro ⟨B,m,s⟩
      rw [p] at m
      linarith [pos_sign (fits a).pos m]
    · rw [p,size (fits a).pos.ne']; rfl
  | _ => exact (r rfl).elim

theorem point_of_iso (h : IsCrystallographic Γ) (i : Iso Γ k.group) : HasPoint Γ k := by
  have r := (signs h (crystal k) i).trans (model k).1
  have card := (FewSymmetries.card_eq h (crystal k) i.some).trans (model k).2
  obtain ⟨n,a,p,q⟩ := point_cases h
  have e : n = order k := by
    by_cases b : reflected k = true
    · rw [ite_eq_left (r.mpr b)] at q
      rw [total,ite_eq_left b,q.2.2] at card
      omega
    · rw [ite_eq_right (mt r.mp b)] at q
      rw [total,ite_eq_right b,q.2.1] at card
      exact card
  subst n
  refine ⟨a,ζ_order (by unfold allowed at a; omega),p,r,?_⟩
  by_cases b : reflected k = true
  · rw [ite_eq_left b]; rwa [ite_eq_left (r.mpr b)] at q
  · rw [ite_eq_right b]; rwa [ite_eq_right (mt r.mp b)] at q

lemma invariants {s t : Kind} (i : Iso s.group t.group) :
    reflected s = reflected t ∧ order s = order t := by
  have hr := ((model s).1.symm.trans (signs (crystal s) (crystal t) i)).trans (model t).1
  have eq : reflected s = reflected t := Bool.eq_iff_iff.mpr hr
  have hc := FewSymmetries.card_eq (crystal s) (crystal t) i.some
  rw [(model s).2,(model t).2,total,total,eq] at hc
  exact ⟨eq,by split at hc <;> omega⟩

theorem distinct {s t : Kind} (i : Iso s.group t.group) : s = t := by
  obtain ⟨r,e⟩ := invariants i
  obtain ⟨a,b,c⟩ := fewSymmetries.2.2.1
  have mixed_ne (m : Row) : m.n ≠ 1 := by cases m <;> decide
  cases s <;> cases t <;> try rfl
  all_goals try contradiction
  case pos.pos u v =>
    have inj : ∀ x y : Direct, x.n = y.n → x = y := by decide
    exact congrArg Kind.pos (inj u v e)
  case pm.pg => exact (a.false i.some).elim
  case pm.cm => exact (b.false i.some).elim
  case pg.pm => exact (a.false (iso_symm i).some).elim
  case pg.cm => exact (c.false i.some).elim
  case cm.pm => exact (b.false (iso_symm i).some).elim
  case cm.pg => exact (c.false (iso_symm i).some).elim
  case mixed.mixed => exact congrArg Kind.mixed (Mirrors.distinct i)
  all_goals first | exact (mixed_ne _ e).elim | exact (mixed_ne _ e.symm).elim

theorem unique (h : IsCrystallographic Γ) : ∃! k : Kind, Iso Γ k.group := by
  obtain ⟨k,i⟩ := Catalogue.classify h
  exact ⟨k,i,fun _ j => distinct (iso_trans (iso_symm j) i)⟩

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.PlanePoint
