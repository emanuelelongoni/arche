import Mathlib

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Shared
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000


/-- The interval [j·2^k,(j+1)·2^k). -/
@[ext] structure D where
  k : ℤ
  j : ℤ
  deriving DecidableEq, Countable

namespace D

def len (I : D) : ℝ := 2 ^ I.k
def lo (I : D) : ℝ := I.j * I.len
def hi (I : D) := I.lo + I.len
def mid (I : D) := I.lo + I.len/2
def box (I : D) := Ico I.lo I.hi
def triple (I : D) := Ico (I.lo-I.len) (I.hi+I.len)
def first (I : D) : D := ⟨I.k-1,2*I.j⟩
def second (I : D) : D := ⟨I.k-1,2*I.j+1⟩
def atLevel (k : ℤ) (x : ℝ) : D := ⟨k,⌊x / (2:ℝ)^k⌋⟩
def parent (I : D) : D := atLevel (I.k+1) I.lo

end D

@[ext] structure Tile where
  I : D
  ω : D
  area : I.len * ω.len = 1
  deriving DecidableEq

def Under (s t : Tile) := s.I.box ⊆ t.I.box ∧ t.ω.box ⊆ s.ω.box
def Tree (T : Finset Tile) (t : Tile) := ∀ s ∈ T, Under s t
def High (t s : Tile) := t.ω.second.box ⊆ s.ω.second.box
def Upper (T : Finset Tile) (t : Tile) := Tree T t ∧ ∀ s ∈ T, High t s

abbrev Sig := ℝ → ℂ
abbrev Wave := 𝓢(ℝ, ℂ)
def cis (a x : ℝ) : ℂ := Real.fourierChar (a*x)
def packet (φ : Wave) (s : Tile) (x : ℝ) :=
  (Real.sqrt s.I.len : ℂ)⁻¹ * φ ((x-s.I.mid)/s.I.len) * cis s.ω.first.mid x

def Allowed (φ : Wave) :=
  (∀ ξ, 0 ≤ (𝓕 φ ξ).re ∧ (𝓕 φ ξ).im = 0) ∧ (𝓕 φ ≠ 0) ∧
  (∀ ξ, 1/10 < |ξ| → 𝓕 φ ξ = 0)

def slow (I : D) (x : ℝ) := 1 + |x-I.mid|/I.len
def weight (I : D) (x : ℝ) := 1/I.len / (slow I x)^10
def region (E : Set ℝ) (ξ : ℝ → ℝ) (ω : D) := E ∩ (ξ ⁻¹' ω.box)
def active (E : Set ℝ) (ξ : ℝ → ℝ) (s : Tile) := region E ξ s.ω.second

def coef (φ : Wave) (f : Sig) (s : Tile) : ℂ := ∫ x, f x * conj (packet φ s x)

/-- Use the defining upper-bound properties of size and mass.
Mass ranges over all supertiles, including the tile itself. -/
def Size (T : Finset Tile) (a : Tile → ℂ) (σ : ℝ) := 0 ≤ σ ∧
  ∀ U ⊆ T, ∀ t, Upper U t → ∑ s ∈ U, ‖a s‖^2 ≤ σ^2*t.I.len

def Mass (T : Finset Tile) (E : Set ℝ) (ξ : ℝ → ℝ) (m : ℝ) := 0 ≤ m ∧
  ∀ s ∈ T, ∀ v, Under s v → (∫ x in region E ξ v.ω, weight v.I x) ≤ m

def model (φ : Wave) (T : Finset Tile) (f h : Sig) (ξ : ℝ → ℝ) : ℝ :=
  ∑ s ∈ T, ‖coef φ f s * ∫ x in (ξ ⁻¹' s.ω.second.box), packet φ s x * conj (h x)‖

def Good (T : Finset Tile) (J : D) := ∀ s ∈ T, ¬s.I.box ⊆ J.triple
def parts (T : Finset Tile) := {J : D | Good T J ∧ ¬ Good T J.parent}

def piece (P : Tile → Sig) (a : Tile → ℂ) (s : Tile) (x : ℝ) := a s * P s x
def synth (P : Tile → Sig) (a : Tile → ℂ) (T : Finset Tile) (x : ℝ) :=
  ∑ s ∈ T, piece P a s x
def sel (P : Tile → Sig) (a : Tile → ℂ) (E : Set ℝ) (ξ : ℝ → ℝ)
    (T : Finset Tile) (x : ℝ) :=
  ∑ s ∈ T, (active E ξ s).indicator (piece P a s) x
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Shared

