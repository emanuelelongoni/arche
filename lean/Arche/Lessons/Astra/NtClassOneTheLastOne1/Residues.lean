import Arche.Lessons.Astra.NtClassOneTheLastOne1.Orders

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Residues
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared Arche.Lessons.Astra.NtClassOneTheLastOne1.Orders


variable {p : ℕ} {c x y z a b : ℂ} {L : PeriodPair}

structure Half (L : PeriodPair) (x : ℂ) : Prop where
  out : x ∉ L.lattice
  twice : 2*x ∈ L.lattice

lemma double {w : ℂ} (h : w ∈ L.lattice) : 2*w ∈ L.lattice := by
  rw [two_mul]; exact add_mem h h

lemma half_aux (h : PrimeData p) (s : Scaled p c L) (a b : ℤ)
    (hab : ¬ (a % 2 = 0 ∧ b % 2 = 0)) : Half L (c*(a+b*om p)/2) := by
  constructor
  · intro hm
    obtain ⟨v,hv,he⟩ := (s.lattice _).mp hm
    obtain ⟨u,w,rfl⟩ := (coeffs h).mp hv
    have hc : (a:ℂ)+b*om p = 2*((u:ℂ)+w*om p) := by
      apply mul_left_cancel₀ s.nonzero
      linear_combination 2 * he
    have hh := independent (a := a-2*u) (b := b-2*w) h (by push_cast; linear_combination hc)
    exact hab (by omega)
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
    exact (s.lattice _).mpr ⟨_,(coeffs h).mpr ⟨a,b,rfl⟩,rfl⟩

/-- An ordered triple of half-period representatives. -/
structure Triple (L : PeriodPair) (x y z : ℂ) : Prop where
  one : Half L x
  two : Half L y
  three : Half L z
  sum : x+y-z ∈ L.lattice

lemma Triple.turn (h : Triple L x y z) : Triple L y z x := by
  refine ⟨h.two,h.three,h.one,?_⟩
  convert sub_mem h.two.twice h.sum using 1
  ring

lemma Triple.flip (h : Triple L x y z) : Triple L y x z :=
  ⟨h.two,h.one,h.three,by rw [add_comm]; exact h.sum⟩

lemma Triple.ne (h : Triple L x y z) : x - y ∉ L.lattice := by
  intro hn
  apply h.three.out
  convert sub_mem (add_mem hn h.two.twice) h.sum using 1
  ring

lemma om2 (h : PrimeData p) : ∃ t ∈ ints p, om p ^ 2 = 1 + om p + 2*t := by
  have hm := h.mod
  let k := (p+1)/4
  have hk : k+1 = 2*((k+1)/2) := by unfold k; omega
  have hc : (k:ℂ)+1 = 2*↑((k+1)/2 : ℕ) := by exact_mod_cast hk
  refine ⟨-(↑((k+1)/2 : ℕ):ℂ),neg_mem (natCast_mem _ _),?_⟩
  linear_combination om_sq h - hc

lemma frame (h : PrimeData p) (s : Scaled p c L) :
    Triple L (c/2) (c*om p/2) (c*om p^2/2) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa using half_aux h s 1 0 (by decide)
  · simpa using half_aux h s 0 1 (by decide)
  · convert half_aux h s (-↑((p+1)/4 : ℕ)) 1 (by omega) using 1
    rw [om_sq h, Int.cast_neg, Int.cast_natCast, Int.cast_one, one_mul]
    ring
  obtain ⟨t,ht,he⟩ := om2 h
  exact (s.lattice _).mpr ⟨-t,neg_mem ht,by rw [he]; ring⟩

def ModTwo (p : ℕ) (u v : ℂ) := ∃ w ∈ ints p, u = v + 2*w

lemma four (h : PrimeData p) {u : ℂ} (hu : u ∈ ints p) :
    ModTwo p u 0 ∨ ModTwo p u 1 ∨ ModTwo p u (om p) ∨ ModTwo p u (om p^2) := by
  obtain ⟨a,b,rfl⟩ := (coeffs h).mp hu
  let v : ℂ := ↑(a/2) + ↑(b/2) * om p
  have hv : v ∈ ints p := (coeffs h).mpr ⟨a/2,b/2,rfl⟩
  have ha : (a:ℂ) = ↑(a%2) + 2*↑(a/2) := by exact_mod_cast (show a = a%2+2*(a/2) by omega)
  have hb : (b:ℂ) = ↑(b%2) + 2*↑(b/2) := by exact_mod_cast (show b = b%2+2*(b/2) by omega)
  rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with a0|a1 <;>
    rcases (show b%2 = 0 ∨ b%2 = 1 by omega) with b0|b1
  · exact Or.inl ⟨v,hv,by rw [ha,hb,a0,b0]; simp [v]; ring⟩
  · exact Or.inr (Or.inr (Or.inl ⟨v,hv,by rw [ha,hb,a0,b1]; simp [v]; ring⟩))
  · exact Or.inr (Or.inl ⟨v,hv,by rw [ha,hb,a1,b0]; simp [v]; ring⟩)
  · obtain ⟨t,ht,he⟩ := om2 h
    exact Or.inr (Or.inr (Or.inr ⟨v-t,sub_mem hv ht,by rw [ha,hb,a1,b1,he]; simp [v]; ring⟩))

lemma ModTwo.half {u v : ℂ} (hu : ModTwo p u v) (s : Scaled p c L) (hx : Half L x) :
    u*x - v*x ∈ L.lattice := by
  obtain ⟨w,hw,rfl⟩ := hu
  convert multiply s hw hx.twice using 1
  ring

/-- Where multiplication sends all three classes at once. -/
def Sends (L : PeriodPair) (u x y z r s t : ℂ) : Prop :=
  u*x-r ∈ L.lattice ∧ u*y-s ∈ L.lattice ∧ u*z-t ∈ L.lattice

lemma times (h : PrimeData p) (s : Scaled p c L) {u : ℂ} (hu : u ∈ ints p)
    (hx : x = c/2) (hy : y = c*om p/2) (hz : z = c*om p^2/2) :
    (ModTwo p u 0 ∧ Sends L u x y z 0 0 0) ∨ (ModTwo p u 1 ∧ Sends L u x y z x y z) ∨
    (ModTwo p u (om p) ∧ Sends L u x y z y z x) ∨ (ModTwo p u (om p^2) ∧ Sends L u x y z z x y) := by
  subst x y z
  have ht := frame h s
  have cyc : om p * (c*om p^2/2) - c/2 ∈ L.lattice := by
    obtain ⟨v,hv,he⟩ := om2 h
    apply (s.lattice _).mpr
    refine ⟨om p+v+om p*v, add_mem (add_mem (om_mem _) hv) (mul_mem (om_mem _) hv), ?_⟩
    linear_combination (c * (om p+1) / 2) * he
  rcases four h hu with hu|hu|hu|hu
  · exact Or.inl ⟨hu, by simpa [Sends] using And.intro (hu.half s ht.one) (And.intro (hu.half s ht.two) (hu.half s ht.three))⟩
  · exact Or.inr (Or.inl ⟨hu, by simpa [Sends] using And.intro (hu.half s ht.one) (And.intro (hu.half s ht.two) (hu.half s ht.three))⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨hu,?_,?_,?_⟩))
    · convert hu.half s ht.one using 1; ring
    · convert hu.half s ht.two using 1; ring
    · convert add_mem (hu.half s ht.three) cyc using 1; ring
  · refine Or.inr (Or.inr (Or.inr ⟨hu,?_,?_,?_⟩))
    · convert hu.half s ht.one using 1; ring
    · convert add_mem (hu.half s ht.two) cyc using 1; ring
    · convert add_mem (hu.half s ht.three) (multiply s (om_mem _) cyc) using 1; ring
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Residues

