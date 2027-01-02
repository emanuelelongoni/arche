import Arche.Lessons.Astra.NtClassOneTheLastOne1.Halves

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Motion
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open PeriodPair Arche.Lessons.Astra.NtClassOneTheLastOne1.Differences Arche.Lessons.Astra.NtClassOneTheLastOne1.Residues Arche.Lessons.Astra.NtClassOneTheLastOne1.Halves

/-- Simultaneous action on all finite points killed by eight. -/
def Acts (L : PeriodPair) (σ : Sym) (u : ℂ) : Prop :=
  ∀ w : ℂ, 8*w ∈ L.lattice → w ∉ L.lattice → u*w ∉ L.lattice ∧
    σ (℘[L] w) = ℘[L] (u*w) ∧ σ (℘'[L] w) = ℘'[L] (u*w)

variable {p : ℕ} {c x y z u v t w : ℂ} {L : PeriodPair} {σ : Sym}

lemma Acts.half (a : Acts L σ u) (hx : Half L x) :
    u*x ∉ L.lattice ∧ σ (℘[L] x) = ℘[L] (u*x) := by
  have he : 8*x ∈ L.lattice := by convert double (double hx.twice) using 1; ring
  exact ⟨(a x he hx.out).1,(a x he hx.out).2.1⟩

lemma Acts.send (a : Acts L σ u) (hx : Half L x) (h : u*x-y ∈ L.lattice) :
    σ (℘[L] x) = ℘[L] y := ((a.half hx).2).trans (periodic h).1

lemma Acts.fval (a : Acts L σ u) (hg : σ L.g₂ = L.g₂)
    (hx : σ (℘[L] x) = ℘[L] x) (ht : 8*t ∈ L.lattice) (hn : t ∉ L.lattice) :
    σ (F L x t) = F L x (u*t) := by
  obtain ⟨_,hx',hy'⟩ := a _ ht hn
  simp only [F, num, map_div₀, map_pow, map_sub, map_mul, map_ofNat, hx,hx',hy',hg]

lemma Acts.A (a : Acts L σ u) (hg : σ L.g₂ = L.g₂)
    (hx : σ (℘[L] x) = ℘[L] x) (hy : Half L y) (hu : u = 1+2*v)
    (h : v*y-w ∈ L.lattice) : σ (F L x (y/2)) = F L x (y/2+w) := by
  rw [a.fval hg hx (by convert double hy.twice using 1;ring) (outside (quarter hy))]
  apply F_periodic
  rwa [hu, show (1+2*v)*(y/2)-(y/2+w) = v*y-w by ring]

lemma Acts.B (a : Acts L σ u) (hg : σ L.g₂ = L.g₂)
    (hx : σ (℘[L] x) = ℘[L] x) (h : Half L x) :
    σ (F L x (x/4)) = F L x (u*(x/4)) :=
  a.fval hg hx (by convert h.twice using 1; ring) (outside (eighth h))

lemma different (l : Laws L) (ht : Triple L x y z)
    (ng : L.g₂ ≠ 0) (nk : L.g₃ ≠ 0) :
    mark (℘[L] x) (℘[L] y) (℘[L] z) ≠ mark (℘[L] y) (℘[L] z) (℘[L] x) := by
  refine Differences.different (l.distinct ht.one.out ht.two ht.ne)
    (l.distinct ht.two.out ht.three ht.turn.ne) (l.distinct ht.three.out ht.one ht.turn.turn.ne)
    (l.sum ht) (l.pair ht.one ht.two ht.ne) ng ?_
  intro he
  have h := root_at l ht.three
  rw [he] at h
  apply nk
  linear_combination -h

/-- Step 3 in stabilizer form. The marked root has the same stabilizer
over K as all three values together. The only other actions are the
two rotations, hence the orbit size is one or three. -/
theorem stabilize (h : PrimeData p) (l : Laws L) (s : Scaled p c L)
    (hx : x = c/2) (hy : y = c*om p/2) (hz : z = c*om p^2/2)
    (ng : L.g₂ ≠ 0) (nk : L.g₃ ≠ 0) (hu : u ∈ ints p) (a : Acts L σ u)
    (he : σ (mark (℘[L] x) (℘[L] y) (℘[L] z)) = mark (℘[L] x) (℘[L] y) (℘[L] z)) :
    ModTwo p u 1 ∧ σ (℘[L] x) = ℘[L] x ∧ σ (℘[L] y) = ℘[L] y ∧ σ (℘[L] z) = ℘[L] z := by
  have ht : Triple L x y z := by rw [hx,hy,hz]; exact frame h s
  rw [mark_map] at he
  rcases times h s hu hx hy hz with ⟨_,e⟩|⟨f,e⟩|⟨_,e⟩|⟨_,e⟩
  · exact ((a.half ht.one).1 (by simpa using e.1)).elim
  · exact ⟨f,a.send ht.one e.1,a.send ht.two e.2.1,a.send ht.three e.2.2⟩
  · rw [a.send ht.one e.1,a.send ht.two e.2.1,a.send ht.three e.2.2] at he
    exact (different l ht ng nk he.symm).elim
  · rw [a.send ht.one e.1,a.send ht.two e.2.1,a.send ht.three e.2.2] at he
    exact (different l ht.turn.turn ng nk he).elim

/-- The kernel on half periods is precisely u ≡ 1 (mod 2). -/
theorem fixes_iff (h : PrimeData p) (l : Laws L) (s : Scaled p c L)
    (hx : x = c/2) (hy : y = c*om p/2) (hz : z = c*om p^2/2)
    (ng : L.g₂ ≠ 0) (nk : L.g₃ ≠ 0) (hu : u ∈ ints p) (a : Acts L σ u) :
    (σ (℘[L] x) = ℘[L] x ∧ σ (℘[L] y) = ℘[L] y ∧ σ (℘[L] z) = ℘[L] z) ↔
      ModTwo p u 1 := by
  have ht : Triple L x y z := by rw [hx,hy,hz]; exact frame h s
  constructor
  · rintro ⟨ex,ey,ez⟩
    exact (stabilize h l s hx hy hz ng nk hu a (by rw [mark_map,ex,ey,ez])).1
  · intro hm
    exact ⟨a.send ht.one (by simpa using hm.half s ht.one),
      a.send ht.two (by simpa using hm.half s ht.two),
      a.send ht.three (by simpa using hm.half s ht.three)⟩
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Motion

