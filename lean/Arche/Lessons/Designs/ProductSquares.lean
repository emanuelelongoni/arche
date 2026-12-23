import Mathlib
import Arche.Lessons.Designs.Latin

namespace Arche.Lessons.Designs.ProductSquares
open Arche.Lessons.Designs.Latin Fintype
variable {S T I : Type} {m n : ℕ}

def selectPair (L : MOLS S I) (a b : I) (h : a ≠ b) : MOLS S Bool := by
  let f (i : Bool) := if i then a else b
  have inj : Function.Injective f := by
    intro i j
    cases i <;> cases j <;> simp [f,h,h.symm]
  exact ⟨fun i => L.entry (f i),fun i => L.row (f i),fun i => L.col (f i),
    fun _ _ ne => L.orth _ _ (inj.ne ne)⟩

def combine (A : MOLS S Bool) (B : MOLS T Bool) : MOLS (S × T) Bool where
  entry i x y := (A.entry i x.1 y.1,B.entry i x.2 y.2)
  row i x := fun _ _ h => Prod.ext (A.row i x.1 (Prod.mk.inj h).1)
    (B.row i x.2 (Prod.mk.inj h).2)
  col i y := fun _ _ h => Prod.ext (A.col i y.1 (Prod.mk.inj h).1)
    (B.col i y.2 (Prod.mk.inj h).2)
  orth i j ne x y u v a b := by
    have g := A.orth i j ne _ _ _ _ (Prod.mk.inj a).1 (Prod.mk.inj b).1
    have h := B.orth i j ne _ _ _ _ (Prod.mk.inj a).2 (Prod.mk.inj b).2
    exact ⟨Prod.ext g.1 h.1,Prod.ext g.2 h.2⟩

lemma takeTwo {k : ℕ} (a : ExistsFamily n k) (hk : 2 ≤ k) :
    ∃ S : Type, ∃ _ : Fintype S, card S = n ∧ Nonempty (MOLS S Bool) := by
  obtain ⟨S,I,fs,fi,hs,hi,⟨L⟩⟩ := a
  obtain ⟨i,j,h⟩ := Fintype.one_lt_card_iff.mp (show 1 < card I by omega)
  exact ⟨S,fs,hs,⟨selectPair L i j h⟩⟩

lemma product (a : ExistsFamily m 2) (b : ExistsFamily n 2) :
    ExistsFamily (m*n) 2 := by
  obtain ⟨S,fs,rfl,⟨A⟩⟩ := takeTwo a le_rfl
  obtain ⟨T,ft,rfl,⟨B⟩⟩ := takeTwo b le_rfl
  exact ⟨S × T,Bool,inferInstance,inferInstance,card_prod _ _,rfl,⟨combine A B⟩⟩

lemma factor {a b : ℕ} (h : a.Coprime b) (ha : 1 < a) (hm : a*b % 4 ≠ 2) :
    3 ≤ a ∧ a % 4 ≠ 2 := by
  have ne : a % 4 ≠ 2 := by
    intro he
    have hb : ¬ 2 ∣ b := by
      intro hd
      have := h.gcd_eq_one
      have g := Nat.dvd_gcd (show 2 ∣ a by omega) hd
      omega
    apply hm
    rw [Nat.mul_mod,he]
    omega
  omega

lemma multiply (n : ℕ) (hn : 3 ≤ n) (hm : n % 4 ≠ 2) : ExistsFamily n 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero | one => omega
  | prime_pow p k hp hk =>
    have h := fieldFamily ((isPrimePow_nat_iff _).mpr ⟨p,k,hp,hk,rfl⟩)
    obtain ⟨S,fs,e,L⟩ := takeTwo h (by omega)
    exact ⟨S,Bool,fs,inferInstance,e,rfl,L⟩
  | coprime a b ha hb h ia ib =>
    obtain ⟨u,v⟩ := factor h ha hm
    rw [mul_comm] at hm
    obtain ⟨w,z⟩ := factor h.symm hb hm
    exact product (ia u v) (ib w z)

/-- comb.designs.product-squares.proof, by multiplying pairs on the prime-power factors. -/
theorem productSquares (hn : 3 ≤ n) (h : Odd n ∨ 4 ∣ n) : ExistsFamily n 2 := by
  apply multiply n hn
  rcases h with ⟨k,hk⟩ | h <;> omega

end Arche.Lessons.Designs.ProductSquares
