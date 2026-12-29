import Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Mirrorless

namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Thirds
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
open Flip Peaks

variable {Γ : Group2} {k : Kind} {n : ℕ}

def thirds (Γ : Group2) : Prop :=
  (∃ x, Centre Γ x) ∧ ∀ x, Centre Γ x → Count.order (half Γ) x = 3

def clues (Γ : Group2) :=
  thirds Γ ∧ mirror Γ ∧ ∃ x, Centre Γ x ∧ ¬On Γ x

abbrev present (d : Data) (n : ℕ) := 0 < d.free n ∨ 0 < d.corners n

abbrev threeKinds (k : Kind) :=
  k = .pos .p3 ∨ k = .mixed .p3m1 ∨ k = .mixed .p31m

lemma marksFor (h : IsCrystallographic Γ) (i : Iso Γ k.group) : marks Γ = table k :=
  (Transfer.invariant h (crystal _) i).1.trans (Table.compute k)

lemma seen (h : IsCrystallographic Γ) (i : Iso Γ k.group) :
    present (table k) n ↔ ∃ x, Centre Γ x ∧ Count.order (half Γ) x = n := by
  rw [← marksFor h i]
  change 0 < (Classes Γ n False).ncard ∨ 0 < (Classes Γ n True).ncard ↔ _
  rw [Set.ncard_pos (finite_classes h n False),Set.ncard_pos (finite_classes h n True)]
  constructor
  · rintro (⟨_,x,m,v,_⟩|⟨_,x,m,v,_⟩) <;> exact ⟨x,m,v⟩
  · rintro ⟨x,m,v⟩
    by_cases w : On Γ x
    · exact .inr ⟨_,x,m,v,iff_true_intro w,rfl⟩
    · exact .inl ⟨_,x,m,v,iff_false_intro w,rfl⟩

lemma free (h : IsCrystallographic Γ) (i : Iso Γ k.group) (a : thirds Γ) :
    0 < (table k).free 3 ↔ ∃ x, Centre Γ x ∧ ¬On Γ x := by
  rw [← marksFor h i]
  change 0 < (Classes Γ 3 False).ncard ↔ _
  rw [Set.ncard_pos (finite_classes h 3 False)]
  exact ⟨fun ⟨_,x,m,_,w,_⟩ => ⟨x,m,w.mp⟩,fun ⟨x,m,w⟩ =>
    ⟨_,x,m,a.2 x m,iff_false_intro w,rfl⟩⟩

lemma shortlist (k : Kind) :
    present (table k) 3 → ¬present (table k) 6 → threeKinds k := by
  cases k with
  | pos d => cases d <;> decide
  | mixed r => cases r <;> decide
  | pm | pg | cm => decide

lemma only (v : threeKinds k) (p : present (table k) n) : n = 3 := by
  by_contra e
  rcases v with rfl|rfl|rfl <;>
    simp [present,table,lists,RowFree,RowCorners,Distribution.orders,Direct.n,Ne.symm e] at p

lemma firstClue (h : IsCrystallographic Γ) (i : Iso Γ k.group) :
    thirds Γ ↔ threeKinds k := by
  constructor
  · rintro ⟨⟨x,m⟩,u⟩
    apply shortlist k ((seen h i).mpr ⟨x,m,u x m⟩)
    intro w
    obtain ⟨y,d,e⟩ := (seen h i).mp w
    exact (by decide : (3:ℕ) ≠ 6) ((u y d).symm.trans e)
  · intro v
    have p : present (table k) 3 := by rcases v with rfl|rfl|rfl <;> decide
    obtain ⟨x,m,_⟩ := (seen h i).mp p
    exact ⟨⟨x,m⟩,fun y t => only v ((seen h i).mpr ⟨y,t,rfl⟩)⟩

lemma identify (h : IsCrystallographic Γ) (i : Iso Γ k.group) :
    clues Γ ↔ k = .mixed .p31m := by
  constructor
  · rintro ⟨a,m,w⟩
    have p := (free h i a).mpr w
    rcases (firstClue h i).mp a with rfl|rfl|rfl
    · exact ((Mirrorless.compare h i).1.mpr (by decide) m).elim
    · exact absurd p (by decide)
    · rfl
  · rintro rfl
    have a := (firstClue h i).mpr (by decide)
    refine ⟨a,?_,(free h i a).mp (by decide)⟩
    by_contra v
    exact absurd ((Mirrorless.compare h i).1.mp v) (by decide)

lemma every (h : IsCrystallographic Γ) (i : Iso Γ (Kind.mixed .p3m1).group) :
    ∀ x, Centre Γ x → On Γ x := by
  have a := (firstClue h i).mpr (by decide)
  intro x t
  by_contra w
  exact absurd ((free h i a).mpr ⟨x,t,w⟩) (by decide)
/-- At these centres, the orientation-preserving orbit is just a translation class. -/
lemma byShift (h : IsCrystallographic Γ) (i : Iso Γ (Kind.mixed .p31m).group)
    {x y : ℂ} (a : Centre Γ x) (b : Centre Γ y) :
    idOf a = idOf b ↔ y-x ∈ lattice Γ := by
  rw [Bundles.id_eq]
  constructor
  · rintro ⟨g,⟨m,s⟩,e⟩
    have H := Rows.row_crystal .p31m
    obtain ⟨T⟩ := Affine.transport h H i
    have d := Lattices.data .p31m
    have p : Peak .hex 3 (T.f x) := (at_top d).mp
      ((Transfer.order_map T x).symm.trans (((identify h i).mpr rfl).1.2 x a))
    have l : T.f y - T.f x ∈ lattice Row.p31m.group := by
      rw [Rows.row_lattice]
      apply (translates .three p).mp
      change ∃ v ∈ Base Row.p31m.grid Row.p31m.n, v (T.f x) = T.f y
      rw [← Negative.half_full d]
      let u : Γ := ⟨g,m⟩
      exact ⟨_,mem_half.mpr ⟨(T.φ u).2,(T.sign u).trans s⟩,
        (T.equivariant u x).symm.trans (congrArg T.f e)⟩
    let t : Row.p31m.group := ⟨tr (T.f y-T.f x),l⟩
    let v := T.φ.symm t
    have L : lin (v:Motion) = 1 := (Linear.carries h H T.φ v).mp
      (by rw [show T.φ v = t from T.φ.apply_symm_apply t]; exact lin_tr _)
    have f : (v:Motion) x = y := by
      apply T.f.injective
      rw [T.equivariant,show T.φ v = t from T.φ.apply_symm_apply t]
      exact sub_add_cancel _ _
    have c0 : (v:Motion) 0 = y-x := by
      rw [apply_eq (v:Motion) x,L] at f
      exact eq_sub_of_add_eq' (show x+(v:Motion) 0 = y from f)
    rw [mem_lattice,← c0,← eq_tr L]
    exact v.2
  · intro l
    exact ⟨tr (y-x),mem_half.mpr ⟨l,by rw [lin_tr]; exact dt_one⟩,sub_add_cancel _ _⟩

lemma ratio (h : IsCrystallographic Γ) (i : Iso Γ (Kind.mixed .p31m).group) :
    (direct Γ 3).ncard = 3 ∧ (bundle Γ 3 True).ncard = 1 := by
  obtain ⟨g,s,_⟩ := ((identify h i).mpr rfl).2.1
  have u : Reverses Γ g := ⟨g.2,s⟩
  have w := marksFor h i
  have q : (Classes Γ 3 False).ncard = 1 := congrArg (fun D => D.free 3) w
  have r : (Classes Γ 3 True).ncard = 1 := congrArg (fun D => D.corners 3) w
  constructor
  · rw [counts h u 3,q,r]
  · have one : (bundle Γ 3 True).ncard = 1 * (Classes Γ 3 True).ncard := by
      apply sum_rule h
      rintro _ ⟨x,t,v,w,rfl⟩
      rw [pair u t v]
      have e : idOf t = idOf (Transfer.centre_map (byMotion u.1) t) :=
        id_eq.mpr ((on_test u x).mp (w.mpr trivial))
      rw [← e,Set.insert_eq_of_mem (Set.mem_singleton _),Set.ncard_singleton]
    rw [one,r,one_mul]

/-- Three translation classes, exactly one on mirrors. -/
def oneThird (Γ : Group2) : Prop :=
  (∀ x y, ∀ (a : Centre Γ x) (b : Centre Γ y), idOf a = idOf b ↔ y-x ∈ lattice Γ) ∧
  (∀ x, ∀ a : Centre Γ x, idOf a ∈ direct Γ 3 ∧ (idOf a ∈ bundle Γ 3 True ↔ On Γ x)) ∧
  (direct Γ 3).ncard = 3 ∧ (bundle Γ 3 True).ncard = 1

lemma fraction (h : IsCrystallographic Γ) (i : Iso Γ (Kind.mixed .p31m).group) : oneThird Γ := by
  refine ⟨fun _ _ => byShift h i,fun x a => ?_,ratio h i⟩
  have m := ((identify h i).mpr rfl).1.2 x a
  exact ⟨m,by rw [bundle_iff]; simp [m]⟩

theorem certificate :
    (∀ (Γ : Group2) (k : Kind), IsCrystallographic Γ → Iso Γ k.group →
      (thirds Γ ↔ threeKinds k) ∧ (clues Γ ↔ k = .mixed .p31m)) ∧
    (∀ Γ, IsCrystallographic Γ → (clues Γ ↔ Iso Γ (Kind.mixed .p31m).group)) ∧
    (¬mirror (Kind.pos .p3).group) ∧
    (∀ Γ, IsCrystallographic Γ → Iso Γ (Kind.mixed .p3m1).group →
      ∀ x, Centre Γ x → On Γ x) ∧
    (∀ Γ, IsCrystallographic Γ → Iso Γ (Kind.mixed .p31m).group → oneThird Γ) ∧
    clues (Kind.mixed .p31m).group := by
  refine ⟨fun _ _ h i => ⟨firstClue h i,identify h i⟩,?_,
    (Mirrorless.mirrorless _).mpr (by decide),fun _ => every,fun _ => fraction,
    (identify (crystal _) (iso_refl _)).mpr rfl⟩
  intro Γ h
  constructor
  · intro w
    obtain ⟨k,i⟩ := Catalogue.classify h
    obtain rfl := (identify h i).mp w
    exact i
  · exact fun i => (identify h i).mpr rfl

end
end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Thirds
