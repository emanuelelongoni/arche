import Arche.Lessons.Astra.ClaimsHomology1.Bits

namespace Arche.Lessons.Astra.ClaimsHomology1.Mesh

open Bits Module Submodule

/-- Coordinates numbered cyclically, with axis r first. -/
def vertex (r i j k : ℕ) :=
  if r = 0 then 16*i+4*j+k else if r = 1 then 16*k+4*i+j else 16*j+4*k+i

def ends (e : Fin 144) : ℕ :=
  let r := e.val/48
  let i := e.val/16%3
  let j := e.val/4%4
  let k := e.val%4
  2 ^ vertex r i j k ^^^ 2 ^ vertex r (i+1) j k

def edge (r i j k : ℕ) := Fin.ofNat 144 (48*r+16*i+4*j+k)

/-- Fixed coordinate axis, its level, and the two varying intervals. -/
abbrev Face := Fin 3 × Fin 4 × Fin 3 × Fin 3

def faces := (List.finRange 3).flatMap fun r =>
  (List.finRange 4).flatMap fun i =>
  (List.finRange 3).flatMap fun j =>
  (List.finRange 3).map fun k => (r,i,j,k)

def keep (i j k : ℕ) : Bool :=
  ((i != 1 && j != 1) || (i != 1 && k != 1) || (j != 1 && k != 1))

def lower (f : Face) : Bool :=
  let (_,i,j,k) := f
  i.val != 0 && keep (i.val-1) j.val k.val

def upper (f : Face) : Bool :=
  let (_,i,j,k) := f
  i.val != 3 && keep i.val j.val k.val

def solid (f : Face) := lower f || upper f
def shell (f : Face) := lower f != upper f

def border (f : Face) : Fin 144 × Fin 144 × Fin 144 × Fin 144 :=
  let (r,i,j,k) := f
  (edge ((r.val+1)%3) j.val k.val i.val,
   edge ((r.val+1)%3) j.val (k.val+1) i.val,
   edge ((r.val+2)%3) k.val i.val j.val,
   edge ((r.val+2)%3) k.val i.val (j.val+1))

def rim (f : Face) : ℕ :=
  let (a,b,c,d) := border f
  2^a.val ^^^ 2^b.val ^^^ 2^c.val ^^^ 2^d.val

def strips (p : Face → Bool) := (faces.filter p).map rim
def links := (List.finRange 144).map ends

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem edge_pivots : pivots 144 links = 63 := by decide +kernel
theorem shell_pivots : pivots 72 (strips shell) = 71 := by decide +kernel
theorem solid_pivots : pivots 96 (strips solid) = 76 := by decide +kernel

lemma enumeration : faces.Nodup ∧ (∀ f : Face, f ∈ faces) ∧
    (faces.filter shell).length = 72 ∧ (faces.filter solid).length = 96 := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  · rintro ⟨r,i,j,k⟩
    simp [faces]
  · decide +kernel
  · decide +kernel

/-- No spurious one- or zero-cells in the common grid. -/
theorem used : (∀ e : Fin 144, ∃ f : Face, shell f = true ∧
    let (a,b,c,d) := border f; e = a ∨ e = b ∨ e = c ∨ e = d) ∧
    (∀ v : Fin 64, ∃ e : Fin 144, (ends e).testBit v.val = true) := by
  constructor <;> decide +kernel

set_option maxHeartbeats 200000
set_option maxRecDepth 800
noncomputable section

def d₁ : (Fin 144 → K) →ₗ[K] (Fin 64 → K) where
  toFun x := ∑ e, x e • bits 64 (ends e)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' t x := by simp [Finset.smul_sum,mul_smul]

lemma single (e : Fin 144) : d₁ (Pi.single e 1) = bits 64 (ends e) := by
  simp only [d₁,LinearMap.coe_mk,AddHom.coe_mk]
  simp [Pi.single_apply,ite_smul]

lemma image : LinearMap.range d₁ = rows 64 links := by
  apply le_antisymm
  · have sub := (row_le links (rows 64 links)).mp le_rfl
    rintro _ ⟨x,rfl⟩
    simp only [d₁,LinearMap.coe_mk,AddHom.coe_mk]
    apply Submodule.sum_mem
    intro i _
    exact smul_mem _ _ (sub (ends i) (List.mem_map_of_mem (by simp)))
  · rw [row_le]
    intro x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,single e⟩

lemma cycles : finrank K (LinearMap.ker d₁) = 81 := by
  have sm : ∀ i, ends i < 2 ^ 64 := by decide +kernel
  have bound : ∀ x ∈ links, x < 2 ^ 64 := by
    intro x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    exact sm e
  have h := d₁.finrank_range_add_finrank_ker
  rw [image,Bits.rank 64 144 links (by decide +kernel) bound,edge_pivots,
    Module.finrank_pi,Fintype.card_fin] at h
  omega

def boundaries (p : Face → Bool) := rows 144 (strips p)

lemma closed (p : Face → Bool) : boundaries p ≤ LinearMap.ker d₁ := by
  have check : ∀ f : Face, let (a,b,c,d) := border f
      ends a ^^^ ends b ^^^ ends c ^^^ ends d = 0 := by decide +kernel
  rw [boundaries,row_le]
  intro x hx
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
  have h := check f
  rw [LinearMap.mem_ker,rim]
  cases he : border f with
  | mk a t =>
    obtain ⟨b,c,d⟩ := t
    rw [he] at h
    simp only [bits_xor,bits_single,map_add,single]
    rw [← bits_xor,← bits_xor,← bits_xor,h]
    ext
    simp [bits]

def holes (p : Face → Bool) :=
  finrank K ((LinearMap.ker d₁) ⧸ (boundaries p).comap (LinearMap.ker d₁).subtype)

lemma count (p : Face → Bool) (n : ℕ) (len : (strips p).length = n) :
    holes p + pivots n (strips p) = 81 := by
  have sm : ∀ f, rim f < 2 ^ 144 := by decide +kernel
  have bound : ∀ x ∈ strips p, x < 2 ^ 144 := by
    intro x hx
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
    exact sm f
  have h := ((boundaries p).comap (LinearMap.ker d₁).subtype).finrank_quotient_add_finrank
  rw [(comapSubtypeEquivOfLe (closed p)).finrank_eq,cycles,boundaries,
    Bits.rank 144 n (strips p) len.le bound] at h
  exact h

theorem numbers : holes shell = 10 ∧ holes solid = 5 := by
  have hs := count shell 72 (by decide +kernel)
  have hw := count solid 96 (by decide +kernel)
  rw [shell_pivots] at hs
  rw [solid_pivots] at hw
  omega

end

end Arche.Lessons.Astra.ClaimsHomology1.Mesh
