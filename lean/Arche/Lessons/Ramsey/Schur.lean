import Mathlib
import Arche.Lessons.Ramsey.Hypergraph

namespace Arche.Lessons.Ramsey.Schur

open Finset
open scoped Classical

def distance (s : Finset ℕ) :=
  if h : s.Nonempty then s.max' h - s.min' h else 0

lemma pair {i j : ℕ} (lt : i < j) : distance {i,j} = j-i := by
  have h : ({i,j} : Finset ℕ).Nonempty := by simp
  unfold distance
  rw [dite_eq_left h]
  have hi : ({i,j} : Finset ℕ).min' h = i := by
    apply le_antisymm (min'_le _ _ (by simp))
    apply le_min'
    simp [lt.le]
  have hj : ({i,j} : Finset ℕ).max' h = j := by
    apply le_antisymm _ (le_max' _ _ (by simp))
    apply max'_le
    simp [lt.le]
  rw [hi,hj]

/-- comb.ramsey.schur.proof. Values of f outside [1,N] are irrelevant. -/
theorem schur (c : ℕ) (hc : 1 ≤ c) :
    ∃ N : ℕ, ∀ f : ℕ → Fin c, ∃ x y z : ℕ,
      1 ≤ x ∧ x ≤ N ∧ 1 ≤ y ∧ y ≤ N ∧ 1 ≤ z ∧ z ≤ N ∧
      x + y = z ∧ f x = f y ∧ f x = f z := by
  let inst : Inhabited (Fin c) := ⟨⟨0,hc⟩⟩
  obtain ⟨N,hN⟩ := Hypergraph.finitePart (C := Fin c) (r := 2) (m := 3)
    (by decide) (by decide)
  refine ⟨N,fun f => ?_⟩
  obtain ⟨Y,sub,card,d,mono⟩ := hN (fun s => f (distance s))
  let t := Y.orderEmbOfFin card
  have mem (i : Fin 3) : t i ∈ Y := Y.orderEmbOfFin_mem card i
  have same (i j : Fin 3) (lt : i < j) : f (t j - t i) = d := by
    have l := t.strictMono lt
    rw [← pair l]
    apply mono
    · simp [Set.insert_subset_iff,mem]
    simp [l.ne]
  have ij : t 0 < t 1 := t.strictMono (by decide)
  have jk : t 1 < t 2 := t.strictMono (by decide)
  have bound : t 2 < N := mem_range.mp (sub (mem 2))
  refine ⟨t 1 - t 0,t 2 - t 1,t 2 - t 0,?_,?_,?_,?_,?_,?_,?_,
    (same 0 1 (by decide)).trans (same 1 2 (by decide)).symm,
    (same 0 1 (by decide)).trans (same 0 2 (by decide)).symm⟩ <;> omega

variable {p n : ℕ} [Fact p.Prime]

abbrev power (p n : ℕ) [Fact p.Prime] : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom n

/-- Count the kernel among roots of X^n - 1, then compare the two indices. -/
lemma cosets (p : ℕ) [Fact p.Prime] (hn : 1 ≤ n) : (power p n).range.index ≤ n := by
  let φ := power p n
  let R := Polynomial.nthRoots n (1 : ZMod p)
  have root (u : φ.ker) : (u.val.val) ∈ R.toFinset := by
    rw [Multiset.mem_toFinset,Polynomial.mem_nthRoots hn]
    have eq : u.val ^ n = 1 := u.property
    rw [← Units.val_pow_eq_pow_val,eq]; rfl
  let map (u : φ.ker) : ↥R.toFinset := ⟨_,root u⟩
  have inj : Function.Injective map := by
    intro u v e
    exact Subtype.ext (Units.ext (congrArg Subtype.val e))
  have bound : Nat.card φ.ker ≤ n := by
    apply (Nat.card_le_card_of_injective map inj).trans
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact R.toFinset_card_le.trans (Polynomial.card_nthRoots ..)
  have eq : φ.range.index = Nat.card φ.ker := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card φ.range from Nat.card_pos)
    rw [φ.range.index_mul_card,mul_comm,← Subgroup.index_ker φ,φ.ker.index_mul_card]
  exact eq.le.trans bound

/-- comb.ramsey.fermat.proof -/
theorem fermat (hn : 1 ≤ n) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → ∃ x y z : ℤ,
      ¬ (p : ℤ) ∣ x ∧ ¬ (p : ℤ) ∣ y ∧ ¬ (p : ℤ) ∣ z ∧
      x^n + y^n ≡ z^n [ZMOD (p : ℤ)] := by
  obtain ⟨N,hN⟩ := schur n hn
  refine ⟨N,fun p hp big => ?_⟩
  let inst : Fact p.Prime := ⟨hp⟩
  let H := (power p n).range
  let Q := (ZMod p)ˣ ⧸ H
  let ft : Fintype Q := Fintype.ofFinite Q
  have bound : Fintype.card Q ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact cosets p hn
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le bound
  let u (a : ℕ) : (ZMod p)ˣ :=
    if h : (a : ZMod p) ≠ 0 then Units.mk0 _ h else 1
  have val (a : ℕ) (pos : 1 ≤ a) (le : a ≤ N) : (u a).val = (a : ZMod p) := by
    have ne : (a : ZMod p) ≠ 0 := fun h =>
      (Nat.not_dvd_of_pos_of_lt pos (le.trans_lt big)) ((ZMod.natCast_eq_zero_iff ..).mp h)
    simp [u,ne]
  obtain ⟨a,b,c,ha,la,hb,lb,hc,lc,sum,ab,ac⟩ := hN (fun a => code (u a : Q))
  let g := u a
  have factor (k : ℕ) (pos : 1 ≤ k) (le : k ≤ N) (e : (g : Q) = (u k : Q)) :
      ∃ x : (ZMod p)ˣ, (k : ZMod p) = g.val * x.val ^ n := by
    obtain ⟨x,hx⟩ := QuotientGroup.eq.mp e
    have eq : g * x^n = u k := by
      change x^n = g⁻¹ * u k at hx
      rw [hx,mul_inv_cancel_left]
    exact ⟨x,by rw [← val k pos le,← eq]; simp⟩
  obtain ⟨x,hx⟩ := factor a ha la rfl
  obtain ⟨y,hy⟩ := factor b hb lb (code.injective ab)
  obtain ⟨z,hz⟩ := factor c hc lc (code.injective ac)
  have sol : x.val^n + y.val^n = z.val^n := by
    apply mul_left_cancel₀ g.ne_zero
    rw [mul_add,← hx,← hy,← hz,← Nat.cast_add,sum]
  let rep (x : (ZMod p)ˣ) : ℤ := x.val.val
  have lift (x : (ZMod p)ˣ) : (rep x : ZMod p) = x.val := by simp [rep]
  have nd (x : (ZMod p)ˣ) : ¬ (p : ℤ) ∣ rep x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,lift]
    exact x.ne_zero
  refine ⟨_,_,_,nd x,nd y,nd z,(ZMod.intCast_eq_intCast_iff ..).mp ?_⟩
  rw [Int.cast_add,Int.cast_pow,Int.cast_pow,Int.cast_pow,lift,lift,lift,sol]

end Arche.Lessons.Ramsey.Schur
