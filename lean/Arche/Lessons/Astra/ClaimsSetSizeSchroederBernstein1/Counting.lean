import Mathlib
open Cardinal Polynomial
open scoped Cardinal

namespace Arche.Lessons.Astra.ClaimsSetSizeSchroederBernstein1.Counting
set_option autoImplicit false

def binary (s : Finset ℕ) := ∑ i ∈ s, 2^i

lemma binary_bijective : Function.Bijective binary := Finset.equivBitIndices.symm.bijective

/-- Store the graph of the nonzero coefficients as a finite set of
paired numbers. The support may be empty. -/
def graph (p : ℤ[X]) : Finset ℕ :=
  p.support.image fun i => Nat.pair i (Encodable.encode (p.coeff i))

lemma graph_le {p q : ℤ[X]} (h : graph p ⊆ graph q) {i : ℕ} (hi : p.coeff i ≠ 0) :
    p.coeff i = q.coeff i := by
  have hh : Nat.pair i (Encodable.encode (p.coeff i)) ∈ graph p :=
    Finset.mem_image_of_mem _ (mem_support_iff.mpr hi)
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (h hh)
  obtain ⟨rfl,he⟩ := Nat.pair_eq_pair.mp hj
  exact Encodable.encode_injective he.symm

lemma graph_injective : Function.Injective graph := by
  intro p q h
  ext i
  by_cases hp : p.coeff i = 0
  · by_cases hq : q.coeff i = 0
    · exact hp.trans hq.symm
    · exact (graph_le h.ge hq).symm
  · exact graph_le h.le hp

def code (p : ℤ[X]) : ℕ := binary (graph p)
def word (p : ℤ[X]) : List Bool := (code p).bits

lemma readBits (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h,List.foldr_cons,ih]

lemma word_injective : Function.Injective word := by
  intro p q h
  apply (binary_bijective.1.comp graph_injective)
  change code p = code q
  exact (readBits _).symm.trans ((congrArg (fun w : List Bool => w.foldr Nat.bit 0) h).trans (readBits _))


noncomputable def finiteSets : {s : Set ℕ // s.Finite} ≃ Finset ℕ where
  toFun s := s.property.toFinset
  invFun s := ⟨s,s.finite_toSet⟩
  left_inv := by intro s; ext; simp
  right_inv := by intro s; ext; simp

lemma polynomial_card : #(ℤ[X]) = #ℕ := by
  refine le_antisymm (mk_le_of_injective (binary_bijective.1.comp graph_injective)) ?_
  have h : Function.Injective (fun n : ℕ => C (n : ℤ)) :=
    C_injective.comp (Nat.cast_injective (R := ℤ))
  exact mk_le_of_injective h

theorem as_many_as_n :
    Function.Bijective (fun s : Finset ℕ => ∑ i ∈ s, (2:ℕ)^i) ∧
    #({s : Set ℕ // s.Finite}) = #ℕ ∧
    Function.Injective word ∧ #(ℤ[X]) = #ℕ ∧
    #(ℕ → Bool) = #(Set ℕ) ∧ #(Set ℕ) = 𝔠 ∧
    #(Set.Icc (0:ℝ) 1) = 𝔠 ∧
    #ℕ < #(ℕ → Bool) ∧ #ℕ < #(Set.Icc (0:ℝ) 1) := by
  have hw : #(ℕ → Bool) = 𝔠 := by
    rw [← power_def,mk_bool,mk_nat,two_power_aleph0]
  have hi := mk_Icc_real (a := 0) (b := 1) zero_lt_one
  refine ⟨binary_bijective,mk_congr (finiteSets.trans Finset.equivBitIndices.symm),
    word_injective,polynomial_card,hw.trans mk_set_nat.symm,mk_set_nat,hi,?_,?_⟩
  · rw [mk_nat,hw]; exact aleph0_lt_continuum
  · rw [mk_nat,hi]; exact aleph0_lt_continuum

end Arche.Lessons.Astra.ClaimsSetSizeSchroederBernstein1.Counting
