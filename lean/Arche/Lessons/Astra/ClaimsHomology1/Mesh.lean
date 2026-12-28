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

noncomputable section

def d₁ : (Fin 144 → K) →ₗ[K] (Fin 64 → K) where
  toFun x := ∑ e, x e • bits 64 (ends e)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' t x := by simp [Finset.smul_sum,mul_smul]

lemma single (e : Fin 144) : d₁ (Pi.single e 1) = bits 64 (ends e) := by
  change (∑ i, (Pi.single e (1 : K) i) • bits 64 (ends i)) = _
  simp [Pi.single_apply,ite_smul]

lemma image : LinearMap.range d₁ = rows 64 links := by
  apply le_antisymm
  · have sub := (row_le links (rows 64 links)).mp le_rfl
    rintro _ ⟨x,rfl⟩
    exact sum_mem fun i _ => smul_mem _ _ (sub (ends i) (List.mem_map_of_mem (by simp)))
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
