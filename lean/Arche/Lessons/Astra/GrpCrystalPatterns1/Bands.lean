import Arche.Lessons.Astra.GrpCrystalPatterns1.Gluing

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Bands
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Marks Papers Rectangles Lattices Residues

/-!
Two crosscaps. Each of the two rectangles is a Möbius band with
its vertical edges glued in reverse. Glue the remaining boundary
circles to each other, top to bottom and bottom to top.
-/
abbrev Piece := Bool × block true

def Seam (u v : Piece) : Prop :=
  (u.1 = v.1 ∧ u.2.val.re = 0 ∧ v.2.val.re = 1/2 ∧ v.2.val.im = -u.2.val.im) ∨
  (u.1 ≠ v.1 ∧ u.2.val.re = v.2.val.re ∧
    (u.2.val.im = 1/2 ∨ u.2.val.im = -(1/2)) ∧ v.2.val.im = -u.2.val.im)

abbrev DoubleBand := Quotient (Relation.EqvGen.setoid Seam)
def spot (u : Piece) : DoubleBand := Quotient.mk _ u

def mid (i : Bool) : ℝ := if i then 1/2 else 0
def place (u : Piece) : ℂ := ⟨u.2.val.re,u.2.val.im/2 + mid u.1⟩

lemma continuous_place : Continuous place := by
  have v : Continuous mid := continuous_of_discreteTopology
  have a : Continuous (fun u : Piece => (u.2.val : ℂ)) :=
    continuous_subtypeVal.comp continuous_snd
  have e : place = fun u : Piece => (u.2.val.re:ℂ) +
      ((u.2.val.im/2+mid u.1:ℝ):ℂ) * Complex.I := by
    funext u; apply Complex.ext <;> simp [place]
  rw [e]
  exact (Complex.continuous_ofReal.comp (Complex.continuous_re.comp a)).add
    ((Complex.continuous_ofReal.comp (((Complex.continuous_im.comp a).div_const 2).add
      (v.comp continuous_fst))).mul continuous_const)

lemma heights (i : Bool) : 0 ≤ mid i ∧ mid i ≤ 1/2 := by cases i <;> norm_num [mid]

lemma glue_iff {z w : ℂ} (r : z.re = w.re) {j : ℤ} (h : w.im - z.im = j) :
    fold pg z = fold pg w := by
  have e : w = (j:ℂ)*Complex.I + z := by
    apply Complex.ext
    · simp [r]
    · simp; linarith
  rw [e]; exact Papers.shift true z (mul_int sqI j)

lemma seam_sound {u v : Piece} (e : Seam u v) : fold pg (place u) = fold pg (place v) := by
  rcases e with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · refine (glide_move _).trans ?_
    have f : (1/2 + conj (place u)).re = (place v).re := by norm_num [place,b,c]
    cases t : u.1
    · apply glue_iff f (j := 0)
      norm_num [place,← a,d,t,mid]; ring
    · apply glue_iff f (j := 1)
      norm_num [place,← a,d,t,mid]; ring
  · have f : (place u).re = (place v).re := b
    cases t : u.1 <;> cases s : v.1 <;> simp only [t,s] at a
    · exact (a rfl).elim
    · rcases c with c|c
      · apply glue_iff f (j := 0); norm_num [place,d,c,t,s,mid]
      · apply glue_iff f (j := 1); norm_num [place,d,c,t,s,mid]
    · rcases c with c|c
      · apply glue_iff f (j := -1); norm_num [place,d,c,t,s,mid]
      · apply glue_iff f (j := 0); norm_num [place,d,c,t,s,mid]
    · exact (a rfl).elim

lemma join {u v : Piece} (h : Seam u v) : spot u = spot v :=
  Quotient.sound (Relation.EqvGen.rel _ _ h)

variable {u v : Piece}

lemma level (r : u.2.val.re = v.2.val.re) {j : ℤ} (e : (place v).im - (place u).im = j) :
    spot u = spot v := by
  obtain ⟨_,_,a,b⟩ := u.2.2
  obtain ⟨_,_,c,d⟩ := v.2.2
  have p := heights u.1
  have q := heights v.1
  have w := Gluing.small e (by simp only [place]; linarith) (by simp only [place]; linarith)
  simp only [place] at w
  by_cases k : u.1 = v.1
  · rw [k] at w
    have z : u.2.val.im = v.2.val.im := by rcases w with w|w|w <;> linarith
    exact congrArg spot (Prod.ext k (Subtype.ext (Complex.ext r z)))
  · have s : mid u.1 - mid v.1 = 1/2 ∨ mid u.1 - mid v.1 = -(1/2) := by
      cases h : u.1 <;> cases f : v.1 <;> first | (exfalso; apply k; rw [h,f]; done) | norm_num [mid]
    apply join; right; refine ⟨k,r,?_⟩
    rcases s with s|s <;> rcases w with w|w|w <;>
      constructor <;> first | linarith | (left; linarith) | (right; linarith)

lemma level_of_eq (r : u.2.val.re = v.2.val.re)
    (e : fold pg (place u) = fold pg (place v)) : spot u = spot v := by
  rcases coords (t := true) e with ⟨_,j,_,f⟩|⟨_,i,_,h,_⟩
  · exact level r f
  · change v.2.val.re - u.2.val.re = 1/2 + i at h
    exact False.elim (half_nonint (-i) (by rw [Int.cast_neg]; linarith))

lemma across (l : u.2.val.re = 0) (r : v.2.val.re = 1/2)
    (e : fold pg (place u) = fold pg (place v)) : spot u = spot v := by
  obtain ⟨_,_,a,b⟩ := u.2.2
  have m : (⟨1/2,-u.2.val.im⟩ : ℂ) ∈ block true := by
    refine ⟨by norm_num,le_rfl,?_,?_⟩ <;> dsimp <;> linarith
  let z : Piece := (u.1,⟨_,m⟩)
  have f : Seam u z := Or.inl ⟨rfl,l,rfl,rfl⟩
  exact (join f).trans (level_of_eq r.symm ((seam_sound f).symm.trans e))

lemma seam_complete (e : fold pg (place u) = fold pg (place v)) : spot u = spot v := by
  obtain ⟨a,b,_⟩ := u.2.2
  obtain ⟨c,d,_⟩ := v.2.2
  norm_num [width] at b d
  rcases coords (t := true) e with ⟨i,_,h,_⟩|⟨_,i,_,h,_⟩
  · change v.2.val.re - u.2.val.re = i at h
    rcases Gluing.small h (by linarith) (by linarith) with k|k|k <;>
      exact level_of_eq (by linarith) e
  · change v.2.val.re - u.2.val.re = 1/2+i at h
    have p : -1 ≤ i := by exact_mod_cast (show (-1:ℝ) ≤ i by linarith)
    have q : i ≤ 0 := by exact_mod_cast (show (i:ℝ) ≤ 0 by linarith)
    interval_cases i <;> norm_num at h
    · exact (across (by linarith) (by linarith) e.symm).symm
    · exact across (by linarith) (by linarith) e

lemma identifies (h : Relation.EqvGen Seam u v) : fold pg (place u) = fold pg (place v) := by
  induction h with
  | rel _ _ p => exact seam_sound p
  | refl => rfl
  | symm _ _ _ a => exact a.symm
  | trans _ _ _ _ _ a b => exact a.trans b

def projectBoth : DoubleBand → Paper pg :=
  Quotient.lift (fun u => fold pg (place u)) (fun _ _ h => identifies h)

lemma hits (x : block true) : ∃ u : Piece, fold pg (place u) = fold pg x.val := by
  obtain ⟨p,q,a,b⟩ := x.2
  by_cases hi : 1/4 ≤ x.val.im
  · have m : (⟨x.val.re,2*x.val.im-1⟩ : ℂ) ∈ block true := by
      exact ⟨p,q,by dsimp; linarith,by dsimp; linarith⟩
    refine ⟨(true,⟨_,m⟩),glue_iff rfl (j := 0) ?_⟩
    norm_num [place,mid]; linarith
  by_cases lo : x.val.im ≤ -(1/4)
  · have m : (⟨x.val.re,2*x.val.im+1⟩ : ℂ) ∈ block true := by
      exact ⟨p,q,by dsimp; linarith,by dsimp; linarith⟩
    refine ⟨(true,⟨_,m⟩),glue_iff rfl (j := -1) ?_⟩
    norm_num [place,mid]; linarith
  · have m : (⟨x.val.re,2*x.val.im⟩ : ℂ) ∈ block true := by
      exact ⟨p,q,by dsimp; linarith,by dsimp; linarith⟩
    refine ⟨(false,⟨_,m⟩),glue_iff rfl (j := 0) ?_⟩
    norm_num [place,mid]

theorem two_crosscaps : Nonempty (Paper pg ≃ₜ DoubleBand) := by
  have : CompactSpace (block true) := isCompact_iff_compactSpace.mp (compact true)
  have : T2Space (Paper pg) := separated facts_pg.1
  have bij : Function.Bijective projectBoth := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact seam_complete
    · intro y
      obtain ⟨x,rfl⟩ := onto true y
      induction x using Quotient.inductionOn with
      | _ z =>
        obtain ⟨u,h⟩ := hits z
        exact ⟨spot u,h⟩
  let e := Equiv.ofBijective projectBoth bij
  have hc : Continuous e := ((fold_quot pg).continuous.comp continuous_place).quotient_lift _
  exact ⟨hc.homeoOfEquivCompactToT2.symm⟩

end Arche.Lessons.Astra.GrpCrystalPatterns1.Bands
