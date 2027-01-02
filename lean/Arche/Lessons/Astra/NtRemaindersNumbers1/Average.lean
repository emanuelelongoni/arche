import Arche.Lessons.Astra.NtRemaindersNumbers1.Region

namespace Arche.Lessons.Astra.NtRemaindersNumbers1.Average
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtRemaindersNumbers1.Shared
open Finset
open Arche.Lessons.Astra.NtRemaindersNumbers1 Arche.Lessons.Astra.NtRemaindersNumbers1.Rows
open Arche.Lessons.Astra.NtRemaindersNumbers1.Region


/-- Sum the individual error estimates over any selected collection
of residue classes. -/
theorem average {I : Type*} [Fintype I] (c : I → ℕ) {k : ℕ}
    (h : ∀ i j, c i ≤ c j + k) (s : Finset I) :
    Fintype.card I * (∑ i ∈ s, c i) ≤ s.card * (∑ i, c i) + s.card * Fintype.card I * k ∧
    s.card * (∑ i, c i) ≤ Fintype.card I * (∑ i ∈ s, c i) + s.card * Fintype.card I * k := by
  constructor
  · have a := Finset.sum_le_sum (s := s) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
    simp only [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ, smul_eq_mul,
      ← Finset.mul_sum] at a
    simpa only [mul_assoc] using a
  · have a := Finset.sum_le_sum (s := s) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => h j i
    simp only [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ, smul_eq_mul,
      ← Finset.mul_sum] at a
    simpa only [mul_assoc] using a

theorem leading {a b k : ℕ}
    (h : ∀ t : ℕ, 1 ≤ t → a * (t^2+1) ≤ b * (t^2+1)+k*t) : a ≤ b := by
  by_contra! h'
  have l := Nat.mul_le_mul_right ((k+1)^2+1) (show b+1 ≤ a from h')
  have u := h (k+1) (by omega)
  nlinarith only [l,u]

variable {q : ℕ} [NeZero q]
variable {P : Form} {g : Numbering}


theorem values (n : ℕ) (r : ZMod q) :
    q * (line (Finset.range (n+1)) r).card ≤ n+1+q ∧
    n+1 ≤ q * (line (Finset.range (n+1)) r).card+q := by
  let A := Finset.range (n+1)
  have hc : Consecutive A :=
    fun _ _ _ hy _ _ le => Finset.mem_range.mpr (le.trans_lt (Finset.mem_range.mp hy))
  have sum : (∑ i : ZMod q, (line A i).card) = n+1 := by
    have e : MapsTo (fun x : ℕ => (x : ZMod q)) (↑A : Set ℕ) (↑(Finset.univ : Finset (ZMod q)) : Set (ZMod q)) :=
      fun x _ => Finset.mem_univ _
    exact (Finset.card_eq_sum_card_fiberwise e).symm.trans (Finset.card_range _)
  have e := average (fun i : ZMod q => (line A i).card) (interval hc) {r}
  rw [sum,ZMod.card] at e
  simpa only [Finset.sum_singleton,Finset.card_singleton,one_mul,mul_one] using e

def group (f : Classes q → ZMod q) (r : ZMod q) :=
  Finset.univ.filter fun z => f z = r

theorem by_input (n : ℕ) (f : Classes q → ZMod q) (r : ZMod q)
    (compatible : ∀ z, f (residue q z) = (g z : ZMod q)) :
    ∑ i ∈ group f r, (box (R g n) i).card = (line (Finset.range (n+1)) r).card := by
  unfold Rows.box
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  have e : (R g n).filter (fun z => residue q z ∈ group f r) =
      (line (Finset.range (n+1)) r).map g.symm.toEmbedding := by
    ext z
    simp only [Finset.mem_filter,Region.mem, group,Finset.mem_univ,true_and,compatible,
      Finset.mem_map,Equiv.toEmbedding_apply,line,Finset.mem_range]
    exact ⟨fun h => ⟨g z,⟨by omega,h.2⟩,g.symm_apply_apply _⟩,
      by rintro ⟨i,⟨lt,eq⟩,rfl⟩; rw [g.apply_symm_apply]; exact ⟨by omega,eq⟩⟩
  rw [e,Finset.card_map]
/-- Every remainder must occur at exactly q of the q² input classes.
We take n = t². Comparing the quadratic terms against the linear
boundary error is the limit argument with an explicit cutoff. -/
theorem balanced (h : Fits P g) (f : Classes q → ZMod q)
    (compatible : ∀ z, f (residue q z) = (g z : ZMod q)) (r : ZMod q) :
    (group f r).card = q := by
  obtain ⟨C,c⟩ := equal_shares (q := q) h
  let m := (group f r).card
  let K := q*q + m*(q*q)*C
  have cmp (t : ℕ) (ht : 1 ≤ t) :
      m * (t^2+1) ≤ q * (t^2+1) + K*t ∧
      q * (t^2+1) ≤ m * (t^2+1) + K*t := by
    let n := t^2
    have sum : (∑ i : Classes q, (Rows.box (R g n) i).card) = n+1 := by
      have e : MapsTo (residue q) (↑(R g n) : Set Grid) (↑(Finset.univ : Finset (Classes q)) : Set (Classes q)) :=
        fun z _ => Finset.mem_univ _
      exact (Finset.card_eq_sum_card_fiberwise e).symm.trans (Region.card g n)
    have a := average (fun i => (Rows.box (R g n) i).card) (c n t ht le_rfl) (group f r)
    rw [sum, by_input n f r compatible, Fintype.card_prod,ZMod.card] at a
    obtain ⟨u,v⟩ := values n r
    have upper := Nat.mul_le_mul_left q u
    have lower := Nat.mul_le_mul_left q v
    have left := Nat.mul_le_mul_left (q*q) ht
    dsimp [K,m,n] at *
    constructor <;> linarith only [a.1,a.2,upper,lower,left]
  exact le_antisymm (leading fun t ht => (cmp t ht).1) (leading fun t ht => (cmp t ht).2)

end
end Arche.Lessons.Astra.NtRemaindersNumbers1.Average

