import Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Survives
import Arche.Lessons.Astra.GrpCrystalPatterns1.Table

namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Mirrorless
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Shared
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations
open scoped ComplexConjugate Classical
open Complex (I I_mul_I I_ne_zero)
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Features
open Arche.Lessons.Astra.GrpCrystalPatterns1
open Marks Bundles Catalogue Crossings Models
open Arche.Lessons.Astra.GrpCrystalPatterns1.Positive

variable {Γ Δ : Group2}

/-- The representatives really count abstract isomorphism classes. -/
lemma reversing (h : IsCrystallographic Γ) (k : IsCrystallographic Δ) (i : Iso Γ Δ)
    (w : turnsOver Γ) : turnsOver Δ := by
  obtain ⟨φ⟩ := i
  obtain ⟨E⟩ := Linear.extension h k φ
  obtain ⟨g,s⟩ := w
  exact ⟨φ g,(E.sign g).trans s⟩

lemma direct (d : Direct) : ¬ turnsOver (Kind.pos d).group := by
  rintro ⟨g,e⟩
  have p : dt (lin (g:Motion)) = 1 := base_sign (fits d) g.2
  linarith

lemma pg_neg : turnsOver Kind.pg.group := by
  rw [Kind.group,pg_eq]
  exact ⟨⟨_,rev_mem .square 1 κ (1/2)⟩,by simp⟩

lemma pgg_neg : turnsOver (Kind.mixed .pgg).group := by
  obtain ⟨σ,⟨g,m,rfl⟩,d⟩ := (Rows.row_mixed .pgg).1
  exact ⟨⟨g,m⟩,d⟩

lemma different : ¬ Iso Kind.pg.group (Kind.pos .p1).group :=
  fun i => direct .p1 (reversing (crystal _) (crystal _) i pg_neg)

lemma unique {s t : Kind} (i : Iso s.group t.group) : s = t := by
  have e := (Transfer.invariant (crystal s) (crystal t) i).1
  rw [Table.compute,Table.compute] at e
  rcases Table.compare_rows s t (congrArg Table.sample e) with u|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact u
  · exact (different (iso_symm i)).elim
  · exact (different i).elim

lemma normal (h : IsCrystallographic Γ) : ∃! k : Kind, Iso Γ k.group := by
  obtain ⟨k,i⟩ := Catalogue.classify h
  exact ⟨k,i,fun _ j => unique (iso_trans (iso_symm j) i)⟩

lemma mkMirror (m : mirror Γ) : Nonempty (Mirror Γ) := by
  obtain ⟨g,d,w⟩ := m
  exact ⟨⟨_,g.2,d,w⟩⟩

lemma pg_none : ¬ mirror Kind.pg.group := by
  rw [Kind.group,pg_eq]
  intro m
  obtain ⟨a⟩ := mkMirror m
  exact Twos.miss_κ glide (by norm_num)
    ⟨_,a.2.1,Rows.only_κ glide a.2.1 a.2.2.1,mirror_sq a⟩

lemma pgg_none : ¬ mirror (Kind.mixed .pgg).group := by
  intro m
  obtain ⟨a⟩ := mkMirror m
  exact Twos.neither ⟨_,a.2.2.1,a.1,a.2.1,rfl,mirror_sq a⟩

lemma zero {k : Kind} (m : ¬mirror k.group) : (table k).borders = 0 := by
  rw [← Table.compute]
  exact disconnected (fun a => m ⟨⟨a.1,a.2.1⟩,a.2.2⟩)

def seven : Finset Kind :=
  {.pos .p1,.pos .p2,.pos .p3,.pos .p4,.pos .p6,.pg,.mixed .pgg}

def both : Finset Kind := {.pg,.mixed .pgg}

lemma cases7 (k : Kind) :
    (k ∈ seven ↔ (table k).borders = 0) ∧
    (k ∈ seven → (∃ r, k = .pos r) ∨ k = .pg ∨ k = .mixed .pgg) := by
  cases k with
  | pos d => cases d <;> decide
  | mixed r => cases r <;> decide
  | pm | pg | cm => decide

lemma mirrorless (k : Kind) : ¬mirror k.group ↔ k ∈ seven := by
  refine ⟨fun h => (cases7 k).1.mpr (zero h),fun m => ?_⟩
  rcases (cases7 k).2 m with ⟨d,rfl⟩|rfl|rfl
  · exact fun ⟨g,e,_⟩ => direct d ⟨g,e⟩
  · exact pg_none
  · exact pgg_none

lemma exceptions (k : Kind) :
    ¬mirror k.group ∧ turnsOver k.group ↔ k ∈ both := by
  constructor
  · rintro ⟨m,n⟩
    rcases (cases7 k).2 ((mirrorless k).mp m) with ⟨d,rfl⟩|rfl|rfl
    · exact (direct d n).elim
    · decide
    · decide
  · simp only [both,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl)
    · exact ⟨pg_none,pg_neg⟩
    · exact ⟨pgg_none,pgg_neg⟩

lemma compare {k : Kind} (h : IsCrystallographic Γ) (i : Iso Γ k.group) :
    (¬mirror Γ ↔ k ∈ seven) ∧ (¬mirror Γ ∧ turnsOver Γ ↔ k ∈ both) := by
  have e : mirror Γ ↔ mirror k.group := by
    obtain ⟨φ⟩ := i
    exact ⟨(Survives.preserves h (crystal _) φ).1,(Survives.preserves (crystal _) h φ.symm).1⟩
  have d : turnsOver Γ ↔ turnsOver k.group :=
    ⟨reversing h (crystal _) i,reversing (crystal _) h (iso_symm i)⟩
  rw [e,d]
  exact ⟨mirrorless k,exceptions k⟩

theorem certificate :
    (∀ k : Kind, IsCrystallographic k.group) ∧
    (∀ Γ, IsCrystallographic Γ → ∃! k : Kind, Iso Γ k.group) ∧
    Fintype.card Kind = 17 ∧
    (∀ (Γ : Group2) (k : Kind), IsCrystallographic Γ → Iso Γ k.group →
      (¬mirror Γ ↔ k ∈ seven) ∧ (¬mirror Γ ∧ turnsOver Γ ↔ k ∈ both)) ∧
    seven.card = 7 ∧ both.card = 2 ∧
    (∀ k ∈ both, bareGlide k.group) := by
  refine ⟨crystal,fun _ => normal,by decide,fun _ _ => compare,by decide,by decide,?_⟩
  intro k hk
  obtain ⟨m,⟨g,d⟩⟩ := (exceptions k).mpr hk
  exact ⟨g,d,fun x e => m ⟨g,d,x,e⟩,fun ⟨r,s,w,_⟩ => m ⟨r,s,w⟩⟩
end
end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Mirrorless
