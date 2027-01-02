import Arche.Lessons.Astra.NtClassOneTheLastOne1.Motion

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Signs
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open PeriodPair Arche.Lessons.Astra.NtClassOneTheLastOne1.Residues Arche.Lessons.Astra.NtClassOneTheLastOne1.Halves Arche.Lessons.Astra.NtClassOneTheLastOne1.Motion

variable {p : ℕ} {c x y z u v t w : ℂ} {L : PeriodPair} {σ : Sym}

def Together (σ : Sym) (a b c : ℂ) : Prop :=
  (σ a = a ∧ σ b = b ∧ σ c = c) ∨ (σ a = -a ∧ σ b = -b ∧ σ c = -c)

lemma flips {s a : ℂ} (hs : s ≠ 0) (ha : a ≠ 0)
    (he : (σ s = -s ∧ σ a = a) ∨ (σ s = s ∧ σ a = -a)) :
    σ (s/a) ≠ s/a := by
  intro hn
  have hh : -(s/a) = s/a := by
    rw [map_div₀] at hn
    rcases he with ⟨e,f⟩|⟨e,f⟩ <;> simpa only [e,f,neg_div,div_neg] using hn
  have hz : (2:ℂ) * (s/a) = 0 := by linear_combination -hh
  exact mul_ne_zero (by norm_num) (div_ne_zero hs ha) hz


/-- The four rows list all four signs, including the reversed pair A₁*. -/
def Rows (p : ℕ) (v : ℂ) (σ : Sym) (a b c d : ℂ) : Prop :=
  (ModTwo p v 0 ∧ σ a = a ∧ σ b = b ∧ σ c = c ∧ σ d = d) ∨
  (ModTwo p v 1 ∧ σ a = -a ∧ σ b = -b ∧ σ c = -c ∧ σ d = -d) ∨
  (ModTwo p v (om p) ∧ σ a = a ∧ σ b = b ∧ σ c = c ∧ σ d = -d) ∨
  (ModTwo p v (om p^2) ∧ σ a = -a ∧ σ b = -b ∧ σ c = -c ∧ σ d = d)

theorem rows (h : PrimeData p) (l : Laws L) (s : Scaled p c L)
    (hx : x = c/2) (hy : y = c*om p/2) (hz : z = c*om p^2/2)
    (a : Acts L σ u) (hg : σ L.g₂ = L.g₂)
    (ex : σ (℘[L] x) = ℘[L] x) (ey : σ (℘[L] y) = ℘[L] y) (ez : σ (℘[L] z) = ℘[L] z)
    (hv : v ∈ ints p) (hu : u = 1+2*v) :
    Rows p v σ (F L z (y/2)) (F L x (z/2)) (F L y (x/2)) (F L y (z/2)) := by
  have ht : Triple L x y z := by rw [hx,hy,hz]; exact frame h s
  rcases times h s hv hx hy hz with ⟨r,d⟩|⟨r,d⟩|⟨r,d⟩|⟨r,d⟩
  · refine Or.inl ⟨r,?_,?_,?_,?_⟩
    · rw [a.A hg ez ht.two hu d.2.1,add_zero]
    · rw [a.A hg ex ht.three hu d.2.2,add_zero]
    · rw [a.A hg ey ht.one hu d.1,add_zero]
    · rw [a.A hg ey ht.three hu d.2.2,add_zero]
  · refine Or.inr (Or.inl ⟨r,?_,?_,?_,?_⟩)
    · rw [a.A hg ez ht.two hu d.2.1,other l ht.three ht.two (quarter ht.two) ht.turn.ne]
    · rw [a.A hg ex ht.three hu d.2.2,other l ht.one ht.three (quarter ht.three) ht.turn.turn.ne]
    · rw [a.A hg ey ht.one hu d.1,other l ht.two ht.one (quarter ht.one) ht.ne]
    · rw [a.A hg ey ht.three hu d.2.2,other l ht.two ht.three (quarter ht.three) ht.turn.flip.ne]
  · refine Or.inr (Or.inr (Or.inl ⟨r,?_,?_,?_,?_⟩))
    · rw [a.A hg ez ht.two hu d.2.1,same l ht.three (quarter ht.two)]
    · rw [a.A hg ex ht.three hu d.2.2,same l ht.one (quarter ht.three)]
    · rw [a.A hg ey ht.one hu d.1,same l ht.two (quarter ht.one)]
    · rw [a.A hg ey ht.three hu d.2.2,other l ht.two ht.one (quarter ht.three) ht.ne]
  · refine Or.inr (Or.inr (Or.inr ⟨r,?_,?_,?_,?_⟩))
    · rw [a.A hg ez ht.two hu d.2.1,other l ht.three ht.one (quarter ht.two) ht.turn.turn.flip.ne]
    · rw [a.A hg ex ht.three hu d.2.2,other l ht.one ht.two (quarter ht.three) ht.flip.ne]
    · rw [a.A hg ey ht.one hu d.1,other l ht.two ht.three (quarter ht.one) ht.turn.flip.ne]
    · rw [a.A hg ey ht.three hu d.2.2,same l ht.two (quarter ht.three)]

/-- The three pairs (i,k) have the same quotient modulo two.
The reversed pair supplies the sign on a square root of -1. -/
theorem table (h : PrimeData p) (l : Laws L) (s : Scaled p c L)
    (hx : x = c/2) (hy : y = c*om p/2) (hz : z = c*om p^2/2)
    (a : Acts L σ u) (hg : σ L.g₂ = L.g₂)
    (ex : σ (℘[L] x) = ℘[L] x) (ey : σ (℘[L] y) = ℘[L] y) (ez : σ (℘[L] z) = ℘[L] z)
    (hv : v ∈ ints p) (hu : u = 1+2*v) :
    Together σ (F L z (y/2)) (F L x (z/2)) (F L y (x/2)) ∧
    (σ (F L y (z/2)/F L z (y/2)) = F L y (z/2)/F L z (y/2) ↔
      ModTwo p v 0 ∨ ModTwo p v 1) := by
  have ht : Triple L x y z := by rw [hx,hy,hz]; exact frame h s
  have ne := sub_ne_zero.mpr (l.distinct ht.two.out ht.three ht.turn.ne)
  have na : F L z (y/2) ≠ 0 := by
    intro he
    exact ne (by rw [← A_sq l ht.three ht.two,he]; norm_num)
  have ns : F L y (z/2) ≠ 0 := by
    intro he
    exact ne (by rw [← neg_sub, ← A_sq l ht.two ht.three,he]; norm_num)
  have r := rows h l s hx hy hz a hg ex ey ez hv hu
  refine ⟨?_,?_,?_⟩
  · rcases r with ⟨_,e,f,g,_⟩|⟨_,e,f,g,_⟩|⟨_,e,f,g,_⟩|⟨_,e,f,g,_⟩
    · exact Or.inl ⟨e,f,g⟩
    · exact Or.inr ⟨e,f,g⟩
    · exact Or.inl ⟨e,f,g⟩
    · exact Or.inr ⟨e,f,g⟩
  · intro he
    rcases r with ⟨h0,_⟩|⟨h1,_⟩|⟨_,e,_,_,f⟩|⟨_,e,_,_,f⟩
    · exact Or.inl h0
    · exact Or.inr h1
    · exact (flips ns na (Or.inl ⟨f,e⟩) he).elim
    · exact (flips ns na (Or.inr ⟨f,e⟩) he).elim
  · rintro (hv0|hv1) <;> rw [map_div₀]
    · have by0 : v*y-0 ∈ L.lattice := by simpa using hv0.half s ht.two
      have bz0 : v*z-0 ∈ L.lattice := by simpa using hv0.half s ht.three
      rw [a.A hg ez ht.two hu by0,a.A hg ey ht.three hu bz0,add_zero,add_zero]
    · have by1 : v*y-y ∈ L.lattice := by simpa using hv1.half s ht.two
      have bz1 : v*z-z ∈ L.lattice := by simpa using hv1.half s ht.three
      rw [a.A hg ez ht.two hu by1,a.A hg ey ht.three hu bz1,
        other l ht.three ht.two (quarter ht.two) ht.turn.ne,
        other l ht.two ht.three (quarter ht.three) ht.turn.flip.ne,neg_div_neg_eq]

lemma four_shift (hu : u = 1+4*v) (h : v*x-w ∈ L.lattice) :
    F L x (u*(x/4)) = F L x (x/4+w) := by
  apply F_periodic
  rwa [hu,show (1+4*v)*(x/4)-(x/4+w) = v*x-w by ring]

lemma paired (h : PrimeData p) (l : Laws L) (s : Scaled p c L)
    (hx : x = c/2) (hy : y = c*om p/2) (hz : z = c*om p^2/2)
    (hv : v ∈ ints p) (hu : u = 1+4*v) :
    F L y (u*(y/4)) * F L z (u*(z/4)) = F L y (y/4) * F L z (z/4) := by
  have ht : Triple L x y z := by rw [hx,hy,hz]; exact frame h s
  rcases times h s hv hx hy hz with ⟨_,d⟩|⟨_,d⟩|⟨_,d⟩|⟨_,d⟩ <;>
    rw [four_shift hu d.2.1, four_shift hu d.2.2]
  · simp
  · rw [same l ht.two (eighth ht.two),same l ht.three (eighth ht.three)]
  · rw [other l ht.two ht.three (eighth ht.two) ht.turn.flip.ne,
      other l ht.three ht.one (eighth ht.three) ht.turn.turn.flip.ne,neg_mul_neg]
  · rw [other l ht.two ht.one (eighth ht.two) ht.ne,
      other l ht.three ht.two (eighth ht.three) ht.turn.ne,neg_mul_neg]

theorem eighth_product (h : PrimeData p) (l : Laws L) (s : Scaled p c L)
    (hx : x = c/2) (hy : y = c*om p/2) (hz : z = c*om p^2/2)
    (a : Acts L σ u) (hg : σ L.g₂ = L.g₂)
    (ey : σ (℘[L] y) = ℘[L] y) (ez : σ (℘[L] z) = ℘[L] z)
    (hu : u = 1+2*v) (hv : ModTwo p v 0 ∨ ModTwo p v 1) :
    σ (F L y (y/4) * F L z (z/4)) = F L y (y/4) * F L z (z/4) := by
  have ht : Triple L x y z := by rw [hx,hy,hz]; exact frame h s
  rw [map_mul,a.B hg ey ht.two,a.B hg ez ht.three]
  rcases hv with ⟨w,hw,e⟩|⟨w,hw,e⟩
  · exact paired h l s hx hy hz hw (by rw [hu,e]; ring)
  · have he : -u = 1+4*(-(1+w)) := by rw [hu,e]; ring
    have hh := paired h l s hx hy hz (neg_mem (add_mem (one_mem _) hw)) he
    rwa [neg_mul,neg_mul,odd,odd,neg_mul_neg] at hh
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Signs

