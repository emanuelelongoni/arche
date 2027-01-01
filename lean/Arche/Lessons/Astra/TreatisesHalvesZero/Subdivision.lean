import Arche.Lessons.Astra.TreatisesHalvesZero.Insert
import Arche.Lessons.Astra.TreatisesHalvesZero.Flip
import Arche.Lessons.Astra.TreatisesHalvesZero.Steps
import Arche.Lessons.Astra.TreatisesHalvesZero.Tetra


namespace Arche.Lessons.Astra.TreatisesHalvesZero.Subdivision

open Shared Steps Finset
variable {α : Type*} [DecidableEq α]

def FaceRule (α : Type*) [DecidableEq α] :=
  ∀ (M : Surface α) (a b c z : α), a ≠ b → a ≠ c → b ≠ c →
    {a,b,c} ∈ M.F → z ∉ M.V → moves M {{a,b,c}} {{a,b,z},{a,c,z},{b,c,z}} 1

def FlipRule (α : Type*) [DecidableEq α] :=
  ∀ (M : Surface α) (a b c d : α), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    {a,b,c} ∈ M.F → {a,b,d} ∈ M.F → {c,d} ∉ M.E →
    moves M {{a,b,c},{a,b,d}} {{a,c,d},{b,c,d}} 0

def EdgeRule (α : Type*) [DecidableEq α] :=
  ∀ (M : Surface α) (a b c d z : α), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    {a,b,c} ∈ M.F → {a,b,d} ∈ M.F → z ∉ M.V →
    moves M {{a,b,c},{a,b,d}} {{a,c,z},{b,c,z},{a,d,z},{b,d,z}} 1

/-- Subdivide the first face, then flip the old common side. -/
lemma edgeFromFace (face : FaceRule α) (flip : FlipRule α) : EdgeRule α := by
  intro M a b c d z ab ac ad bc bd cd abc abd hz
  have fresh (t) (ht : t ∈ M.F) : z ∉ t := fun h => hz (M.vertex ht h)
  have az : a ≠ z := by have := fresh _ abc; grind
  have bz : b ≠ z := by have := fresh _ abc; grind
  have cz : c ≠ z := by have := fresh _ abc; grind
  have dz : d ≠ z := by have := fresh _ abd; grind
  obtain ⟨N,hN,nv,nf,nχ⟩ := face M a b c z ab ac bc abc hz
  have nz : {a,b,z} ∈ N.F := by rw [hN]; simp
  have nd : {a,b,d} ∈ N.F := by
    rw [hN]
    apply mem_union_left
    exact mem_sdiff.mpr ⟨abd,by
      simp only [mem_singleton]
      intro h
      have hd : d ∈ ({a,b,c} : Finset α) := h ▸ (by simp : d ∈ ({a,b,d} : Finset α))
      simp [ad.symm,bd.symm,cd.symm] at hd⟩
  have new : {z,d} ∉ N.E := by
    intro he
    obtain ⟨t,ht,st⟩ := (N.memE.mp he).2
    have zt := st (by simp : z ∈ ({z,d} : Finset α))
    have dt := st (by simp : d ∈ ({z,d} : Finset α))
    rw [hN] at ht
    rcases mem_union.mp ht with h|h
    · exact fresh t (mem_sdiff.mp h).1 zt
    · grind
  obtain ⟨P,hP,pv,pf,pχ⟩ := flip N a b z d ab az ad bz bd dz.symm nz nd new
  refine ⟨P,?_,by omega,by omega,pχ.trans nχ⟩
  have ne₁ : ({a,b,z} : Finset α) ≠ {a,c,z} := by
    intro h
    have := congrArg (fun t => b ∈ t) h
    simp [ab.symm,bc,bz] at this
  have ne₂ : ({a,b,z} : Finset α) ≠ {b,c,z} := by
    intro h
    have := congrArg (fun t => a ∈ t) h
    simp [ab,ac,az] at this
  rw [hP,hN,show ({a,z,d} : Finset α) = {a,d,z} by ext; simp; tauto,
    show ({b,z,d} : Finset α) = {b,d,z} by ext; simp; tauto]
  ext t
  simp only [mem_union,mem_sdiff,mem_insert,mem_singleton]
  have zf : ({a,b,z} : Finset α) ∉ M.F := fun h => fresh _ h (by simp)
  have zm := fresh _ abd
  grind

theorem halves_steps : FaceRule α ∧ EdgeRule α ∧ FlipRule α :=
  ⟨Insert.splitFace, edgeFromFace Insert.splitFace Flip.flip, Flip.flip⟩

end Arche.Lessons.Astra.TreatisesHalvesZero.Subdivision
