import Mathlib
namespace Arche.Lessons.ProjectivePlanes.Duality
variable {P L : Type*} (I : P → L → Prop)
def Frame (a b c d : P) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  ∀ l, ¬(I a l ∧ I b l ∧ I c l) ∧ ¬(I b l ∧ I c l ∧ I d l) ∧
    ¬(I c l ∧ I d l ∧ I a l) ∧ ¬(I d l ∧ I a l ∧ I b l)
def Join : Prop := ∀ a b, a ≠ b → ∃! l, I a l ∧ I b l
def dual (l : L) (p : P) := I p l

/-- geo.projective.duality.proof. Index the distinct pencils by their vertices. -/
theorem certificate (j : Join I) (m : Join (dual I))
    (h : ∃ a b c d, Frame I a b c d) :
    Join (dual I) ∧ Join (dual (dual I)) ∧ Function.Injective (fun p => {l | I p l}) ∧
    ∃ r s t u, Frame (dual I) r s t u := by
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,F⟩ := h
  refine ⟨m,j,?_,?_⟩
  · intro p q eq
    by_contra ne
    obtain ⟨l,⟨pl,ql⟩,uniq⟩ := j p q ne
    have outside : ∃ x, ¬ I x l := by
      by_contra! allOn
      exact (F l).1 ⟨allOn a,allOn b,allOn c⟩
    obtain ⟨x,hx⟩ := outside
    obtain ⟨k,⟨pk,xk⟩,_⟩ := j p x (by rintro rfl; contradiction)
    have qk : k ∈ {y | I q y} := (Set.ext_iff.mp eq k).mp pk
    exact hx (uniq k ⟨pk,qk⟩ ▸ xk)
  obtain ⟨r,⟨ar,br⟩,_⟩ := j a b ab
  obtain ⟨s,⟨bs,cs⟩,_⟩ := j b c bc
  obtain ⟨t,⟨ct,dt⟩,_⟩ := j c d cd
  obtain ⟨u,⟨du,au⟩,_⟩ := j d a ad.symm
  have rs : r ≠ s := fun e => (F s).1 ⟨e ▸ ar,bs,cs⟩
  have rt : r ≠ t := fun e => (F r).1 ⟨ar,br,e.symm ▸ ct⟩
  have ru : r ≠ u := fun e => (F r).2.2.2 ⟨e.symm ▸ du,ar,br⟩
  have st : s ≠ t := fun e => (F s).2.1 ⟨bs,cs,e.symm ▸ dt⟩
  have su : s ≠ u := fun e => (F s).1 ⟨e.symm ▸ au,bs,cs⟩
  have tu : t ≠ u := fun e => (F t).2.2.1 ⟨ct,dt,e.symm ▸ au⟩
  refine ⟨r,s,t,u,rs,rt,ru,st,su,tu,fun x => ?_⟩
  have B := (m r s rs).unique (y₁ := b) (y₂ := x) ⟨br,bs⟩
  have C := (m s t st).unique (y₁ := c) (y₂ := x) ⟨cs,ct⟩
  have D := (m t u tu).unique (y₁ := d) (y₂ := x) ⟨dt,du⟩
  have A := (m r u ru).unique (y₁ := a) (y₂ := x) ⟨ar,au⟩
  exact ⟨fun ⟨i,k,l⟩ => bc ((B ⟨i,k⟩).trans (C ⟨k,l⟩).symm),
    fun ⟨i,k,l⟩ => cd ((C ⟨i,k⟩).trans (D ⟨k,l⟩).symm),
    fun ⟨i,k,l⟩ => ad ((A ⟨l,k⟩).trans (D ⟨i,k⟩).symm),
    fun ⟨i,k,l⟩ => ab ((A ⟨k,i⟩).trans (B ⟨k,l⟩).symm)⟩
end Arche.Lessons.ProjectivePlanes.Duality
