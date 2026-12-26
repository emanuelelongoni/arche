import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle2.Patterns

abbrev Edges := Fin 5 → ℤ

/-- Oriented edges 12, 23, 34, 45, 51. The reverse orientations have opposite signs. -/
def ringDiff : (Fin 5 → ℤ) →+ Edges where
  toFun h := ![h 1-h 0, h 2-h 1, h 3-h 2, h 4-h 3, h 0-h 4]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' h k := by ext i; fin_cases i <;> simp <;> abel

/-- Oriented edges 12, 23, 34, 41, 13. -/
def chordDiff : (Fin 4 → ℤ) →+ Edges where
  toFun h := ![h 1-h 0, h 2-h 1, h 3-h 2, h 0-h 3, h 2-h 0]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' h k := by ext i; fin_cases i <;> simp <;> abel

def ringSum : Edges →+ ℤ where
  toFun d := d 0+d 1+d 2+d 3+d 4
  map_zero' := by simp
  map_add' d e := by simp; abel

def squareSum : Edges →+ ℤ where
  toFun d := d 0+d 1+d 2+d 3
  map_zero' := by simp
  map_add' d e := by simp; abel

/-- The extra equation when triangle 123 is filled. -/
def triangleSum : Edges →+ ℤ where
  toFun d := d 0+d 1-d 4
  map_zero' := by simp
  map_add' d e := by simp; abel

def filledDiff : (Fin 4 → ℤ) →+ triangleSum.ker :=
  chordDiff.codRestrict _ (fun h => by
    rw [AddMonoidHom.mem_ker]
    simp [triangleSum,chordDiff])

private theorem ringKer (d : Edges) : d ∈ ringDiff.range ↔ ringSum d = 0 := by
  constructor
  · rintro ⟨h,rfl⟩
    simp [ringSum,ringDiff]
  · intro h
    change d 0+d 1+d 2+d 3+d 4 = 0 at h
    refine ⟨![0,d 0,d 0+d 1,d 0+d 1+d 2,d 0+d 1+d 2+d 3], ?_⟩
    ext i
    fin_cases i <;> simp [ringDiff]; omega

private theorem chordKer (d : Edges) :
    d ∈ chordDiff.range ↔ squareSum d = 0 ∧ triangleSum d = 0 := by
  constructor
  · rintro ⟨h,rfl⟩
    constructor <;> simp [squareSum,triangleSum,chordDiff]
  · rintro ⟨h,g⟩
    change d 0+d 1+d 2+d 3 = 0 at h
    change d 0+d 1-d 4 = 0 at g
    refine ⟨![0,d 0,d 0+d 1,d 0+d 1+d 2], ?_⟩
    ext i
    fin_cases i <;> simp [chordDiff] <;> omega

theorem certificate :
    Nonempty ((Edges ⧸ ringDiff.range) ≃+ ℤ) ∧
    Nonempty ((Edges ⧸ chordDiff.range) ≃+ (ℤ × ℤ)) ∧
    Nonempty ((triangleSum.ker ⧸ filledDiff.range) ≃+ ℤ) := by
  have a : ringDiff.range = ringSum.ker := by
    ext d; exact ringKer d
  have b : chordDiff.range = (squareSum.prod triangleSum).ker := by
    ext d
    rw [chordKer,AddMonoidHom.mem_ker]
    exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  let s := squareSum.comp triangleSum.ker.subtype
  have c : filledDiff.range = s.ker := by
    ext d
    constructor
    · rintro ⟨h,rfl⟩
      exact ((chordKer _).mp ⟨h,rfl⟩).1
    · intro hd
      obtain ⟨h,hh⟩ := (chordKer d.val).mpr ⟨hd,d.property⟩
      exact ⟨h,Subtype.ext hh⟩
  refine ⟨⟨(QuotientAddGroup.quotientAddEquivOfEq a).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ringSum ?_)⟩,
    ⟨(QuotientAddGroup.quotientAddEquivOfEq b).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ ?_)⟩,
    ⟨(QuotientAddGroup.quotientAddEquivOfEq c).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective s ?_)⟩⟩
  · exact fun x => ⟨![0,0,0,0,x], by simp [ringSum]⟩
  · rintro ⟨x,y⟩
    exact ⟨![0,0,0,x,-y], by simp [squareSum,triangleSum]⟩
  · intro x
    refine ⟨⟨![0,0,0,x,0], ?_⟩, ?_⟩
    · simp [AddMonoidHom.mem_ker,triangleSum]
    · simp [s,squareSum]

end Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle2.Patterns
