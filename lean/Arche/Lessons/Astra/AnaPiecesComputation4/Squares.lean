import Arche.Lessons.Astra.AnaPiecesComputation4.Local
import Arche.Lessons.Astra.AnaPiecesComputation4.Basis
import Arche.Lessons.Astra.AnaPiecesComputation4.Barrier
import Arche.Lessons.Astra.AnaPiecesComputation4.Particular

noncomputable section
namespace Arche.Lessons.Astra.AnaPiecesComputation4.Squares
open Finset Arche.Lessons.Astra.AnaPiecesComputation4.Basis Local
set_option maxHeartbeats 1300000

abbrev Form := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

-- Each right angle is opposite the ascending diagonal.
def cell (F : Form) (u v : Data) (i j : ℤ) :=
  F (u (i+1) j) (u i j) (u (i+1) (j+1)) (v (i+1) j) (v i j) (v (i+1) (j+1)) +
  F (u i (j+1)) (u i j) (u (i+1) (j+1)) (v i (j+1)) (v i j) (v (i+1) (j+1))

def assemble (m : ℤ) (F : Form) (u v : Data) :=
  ∑ ij ∈ Ico 0 m ×ˢ Ico 0 m, cell F u v ij.1 ij.2

def hat (p q : ℤ) : Data := fun i j => if p=i ∧ q=j then 1 else 0
def rhs (h : ℝ) : Form := fun _ _ _ a b c => tri h (aff h a b c)
def stencil (u : Data) (p q : ℤ) :=
  4*u p q - u (p+1) q - u (p-1) q - u p (q+1) - u p (q-1)

variable {m p q : ℤ} (hp : p ∈ Ioo 0 m) (hq : q ∈ Ioo 0 m)
include hp hq

lemma patch (F : Form) (u : Data) (hf : ∀ a b c, F a b c 0 0 0 = 0) :
    assemble m F u (hat p q) =
      cell F u (hat p q) p q + cell F u (hat p q) (p-1) q +
      cell F u (hat p q) p (q-1) + cell F u (hat p q) (p-1) (q-1) := by
  let s : Finset (ℤ × ℤ) := {(p,q),(p-1,q),(p,q-1),(p-1,q-1)}
  simp only [mem_Ioo] at hp hq
  have hs : s ⊆ Ico 0 m ×ˢ Ico 0 m := by
    rintro ⟨i,j⟩
    simp [s]
    omega
  unfold assemble
  rw [← sum_subset hs]
  · simp [s, sum_insert, show ∀ a : ℤ, a ≠ a-1 from fun _ => by omega]
    ring
  · rintro ⟨i,j⟩ _ hn
    simp [s] at hn
    dsimp [cell,hat]
    split_ifs <;> first | omega | simp [hf]

lemma row (h : ℝ) (hh : 0 < h) (u : Data) :
    assemble m (stiff h) u (hat p q) = stencil u p q ∧
    assemble m (rhs h) u (hat p q) = h^2 := by
  have hs : ∀ a b c, stiff h a b c 0 0 0 = 0 := by
    intros; rw [pair _ _ _ _ _ _ _ hh]; ring
  have hl : ∀ a b c, rhs h a b c 0 0 0 = 0 := by
    intros; unfold rhs; rw [load _ _ _ _ hh]; ring
  rw [patch hp hq _ _ hs, patch hp hq _ _ hl]
  have e : ∀ a : ℤ, a ≠ a-1 := fun _ => by omega
  simp [cell, hat, stencil, rhs, e, fun a b c d f g => pair h a b c d f g hh,
    fun a b c => load h a b c hh]
  constructor <;> ring


def countCorner : Form := fun _ _ _ a _ _ => a
def countEnd : Form := fun _ _ _ _ b c => b+c

lemma counts :
    assemble m countCorner 0 (hat p q) = 2 ∧ assemble m countEnd 0 (hat p q) = 4 := by
  rw [patch hp hq _ _ (by intros; rfl), patch hp hq _ _ (by intros; simp [countEnd])]
  norm_num [cell, countCorner, countEnd, hat, show ∀ a : ℤ, a ≠ a-1 from fun _ => by omega]

lemma entries (h : ℝ) (hh : 0 < h) :
    let a := fun i j => assemble m (stiff h) (hat i j) (hat p q)
    a p q = 4 ∧ a (p+1) q = -1 ∧ a (p-1) q = -1 ∧ a p (q+1) = -1 ∧
    a p (q-1) = -1 ∧ a (p+1) (q+1) = 0 ∧ a (p-1) (q-1) = 0 := by
  dsimp only
  simp only [fun i j => (row hp hq h hh (hat i j)).1, stencil, hat]
  norm_num [show ∀ a : ℤ, a ≠ a-1 from fun _ => by omega,
    show ∀ a : ℤ, a-1 ≠ a from fun _ => by omega,
    show ∀ a : ℤ, a+1 ≠ a-1 from fun _ => by omega,
    show ∀ a : ℤ, a-1 ≠ a+1 from fun _ => by omega]

omit hp hq

def discrete (m : ℤ) (u : Data) :=
  ZeroEdge m u ∧ ∀ p ∈ Ioo 0 m, ∀ q ∈ Ioo 0 m,
    assemble m (stiff (1/m)) u (hat p q) = assemble m (rhs (1/m)) u (hat p q)

def diff (u : Data) (i j : ℤ) (h : ℝ) :=
  -((u (i+1) j - 2*u i j + u (i-1) j)/h^2) -
  (u i (j+1) - 2*u i j + u i (j-1))/h^2

lemma system (hm : 0 < m) (u : Data) : discrete m u ↔ ZeroEdge m u ∧
    ∀ p ∈ Ioo 0 m, ∀ q ∈ Ioo 0 m,
      stencil u p q = (1/(m:ℝ))^2 ∧ diff u p q (1/m) = 1 := by
  apply and_congr_right
  intro _
  refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun j =>
    forall_congr' fun hj => ?_
  have h : (0:ℝ) < 1/m := by positivity
  rw [(row hi hj _ h u).1, (row hi hj _ h u).2]
  refine ⟨fun he => ⟨he,?_⟩, And.left⟩
  rw [show diff u i j (1/m) = stencil u i j / (1/(m:ℝ))^2 by unfold diff stencil; ring,
    he, div_self (by positivity)]


lemma oneNode (u : Data) : discrete 2 u ↔ ZeroEdge 2 u ∧ u 1 1 = 1/16 := by
  rw [system (by decide)]
  apply and_congr_right
  intro h
  have a : u 2 1 = 0 := h 2 1 (by decide) (by decide) (by decide) (by decide) (by simp)
  have b : u 0 1 = 0 := h 0 1 (by decide) (by decide) (by decide) (by decide) (by simp)
  have c : u 1 2 = 0 := h 1 2 (by decide) (by decide) (by decide) (by decide) (by simp)
  have d : u 1 0 = 0 := h 1 0 (by decide) (by decide) (by decide) (by decide) (by simp)
  have e : Ioo (0:ℤ) 2 = {1} := by ext; simp; omega
  norm_num [e, stencil, diff, a,b,c,d]
  constructor
  · intro hh; linarith
  · intro hh; norm_num [hh]

theorem certificate :
    Basis.Result ∧ Local.Result ∧
    (∀ m : ℤ, 0 < m →
      (∀ p ∈ Ioo 0 m, ∀ q ∈ Ioo 0 m,
        assemble m countCorner 0 (hat p q) = 2 ∧ assemble m countEnd 0 (hat p q) = 4 ∧
        (∀ u, assemble m (stiff (1/m)) u (hat p q) = stencil u p q ∧
          assemble m (rhs (1/m)) u (hat p q) = (1/(m:ℝ))^2) ∧
        (let a := fun i j => assemble m (stiff (1/m)) (hat i j) (hat p q)
         a p q = 4 ∧ a (p+1) q = -1 ∧ a (p-1) q = -1 ∧ a p (q+1) = -1 ∧
         a p (q-1) = -1 ∧ a (p+1) (q+1) = 0 ∧ a (p-1) (q-1) = 0)) ∧
      (∀ u, discrete m u ↔ ZeroEdge m u ∧ ∀ p ∈ Ioo 0 m, ∀ q ∈ Ioo 0 m,
        stencil u p q = (1/(m:ℝ))^2 ∧ diff u p q (1/m) = 1)) ∧
    (∀ u, discrete 2 u ↔ ZeroEdge 2 u ∧ u 1 1 = 1/16) ∧
    (∀ u : ℂ → ℝ, ContinuousOn u Maximum.box →
      (∀ z ∈ Maximum.box, z ∉ Maximum.inside → u z = 0) →
      Particular.Poisson u → 0.07365 < u 0 ∧ u 0 < 0.0737) := by
  refine ⟨Basis.basis, localRule, ?_, oneNode,
    fun u hc hb hu => Barrier.center u hc hb (Particular.reduce u hu)⟩
  intro m hm
  refine ⟨?_, system hm⟩
  intro i hi j hj
  exact ⟨(counts hi hj).1, (counts hi hj).2, row hi hj _ (by positivity),
    entries hi hj _ (by positivity)⟩

end Arche.Lessons.Astra.AnaPiecesComputation4.Squares
