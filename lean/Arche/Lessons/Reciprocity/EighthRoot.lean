import Mathlib

namespace Arche.Lessons.Reciprocity.EighthRoot
open Polynomial Finset
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]

lemma square {z : K} (hz : z^4 = -1) (hn : z ≠ 0) : (z+z⁻¹)^2 = 2 := by
  field_simp
  linear_combination hz

lemma fixed [CharP K p] (x : K) :
    (∃ a : ZMod p, ZMod.castHom (dvd_refl p) K a = x) ↔ x^p = x := by
  classical
  let f := ZMod.castHom (dvd_refl p) K
  have fermat (a : ZMod p) : (f a)^p = f a := by rw [← map_pow, ZMod.pow_card]
  refine ⟨by rintro ⟨a,rfl⟩; exact fermat a, fun hx => ?_⟩
  let P : K[X] := X^p-X
  have deg : P.natDegree = p := natDegree_X_pow_sub_X hp.out.one_lt
  have hn : P ≠ 0 := by
    intro e
    simp [e, hp.out.ne_zero.symm] at deg
  have mem (y : K) : y ∈ P.roots.toFinset ↔ y^p = y := by
    rw [Multiset.mem_toFinset, mem_roots hn]
    simp [IsRoot, P, sub_eq_zero]
  have eq : univ.image f = P.roots.toFinset := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun a _ => (mem _).mpr (fermat a)
    · rw [card_image_of_injective _ f.injective, card_univ, ZMod.card]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' P).trans deg.le)
  exact (mem_image.mp (eq.symm ▸ (mem x).mpr hx)).imp fun _ h => h.2

lemma power [CharP K p] (ho : p % 2 = 1) {z : K} (hz : z^4 = -1) (hn : z ≠ 0) :
    (z+z⁻¹)^p = if p%8 = 1 ∨ p%8 = 7 then z+z⁻¹ else -(z+z⁻¹) := by
  have eight : z^8 = 1 := by rw [show 8 = 4*2 by decide, pow_mul, hz]; norm_num
  have h3 : z^3 = -z⁻¹ := by field_simp; linear_combination hz
  have h5 : z^5 = -z := by rw [pow_succ, hz, neg_one_mul]
  have h7 : z^7 = z⁻¹ := by field_simp; exact eight
  rw [add_pow_char, inv_pow, pow_eq_pow_mod p eight]
  rcases (show p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 by omega) with e|e|e|e <;>
    simp [e, h3, h5, h7, add_comm]

lemma formula (ho : p%2 = 1) (hn : (2 : ZMod p) ≠ 0)
    (hs : IsSquare (2 : ZMod p) ↔ p%8 = 1 ∨ p%8 = 7) :
    legendreSym p 2 = (-1)^((p^2-1)/8) := by
  have mod16 : p^2 % 16 = (p%8)^2 % 16 := by
    have e : p^2 = (p%8)^2 + 16 * (4*(p/8)^2 + p/8*(p%8)) := by
      conv_lhs => rw [← Nat.mod_add_div p 8]
      ring
    omega
  have hn' : ((2 : ℤ) : ZMod p) ≠ 0 := by simpa
  have he := legendreSym.eq_one_iff p hn'
  push_cast at he
  rw [neg_one_pow_eq_pow_mod_two]
  by_cases h : p%8 = 1 ∨ p%8 = 7
  · have e : p^2 % 16 = 1 := by rcases h with h|h <;> rw [mod16,h] <;> decide
    rw [show (p^2-1)/8%2 = 0 by omega, pow_zero]
    exact he.mpr (hs.mpr h)
  · have e : p^2 % 16 = 9 := by
      rcases (show p%8 = 3 ∨ p%8 = 5 by omega) with r|r <;> rw [mod16,r] <;> decide
    rw [show (p^2-1)/8%2 = 1 by omega, pow_one]
    exact (legendreSym.eq_one_or_neg_one p hn').resolve_left (mt (he.trans hs).mp h)

/-- nt.reciprocity.two.proof-an-eighth-root-of-unity. Detect descent of the two roots by Frobenius. -/
theorem two (h : p ≠ 2) :
    (IsSquare (2 : ZMod p) ↔ p%8 = 1 ∨ p%8 = 7) ∧
    legendreSym p 2 = (-1)^((p^2-1)/8) := by
  let K := AlgebraicClosure (ZMod p)
  let f := ZMod.castHom (dvd_refl p) K
  have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two h)
  have hn : (2 : ZMod p) ≠ 0 := by
    have : NeZero (2 : ZMod p) := ⟨by
      have hh := hp.out.two_le
      exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 from
        (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))⟩
    exact two_ne_zero
  have hk : (2 : K) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero_iff f f.injective).mpr hn
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 4)
  have nz : z ≠ 0 := by intro e; simp [e] at hz
  let y := z+z⁻¹
  have hy : y^2 = 2 := square hz nz
  have step2 := fixed (p := p) y
  have step3 := power ho hz nz
  have desc : IsSquare (2 : ZMod p) ↔ ∃ a : ZMod p, f a = y := by
    constructor
    · rintro ⟨a,ha⟩
      have e : (f a)^2 = y^2 := by rw [hy,sq,← map_mul,← ha, map_ofNat]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
      · exact ⟨a,e⟩
      · exact ⟨-a, by rw [map_neg,e,neg_neg]⟩
    · rintro ⟨a,ha⟩
      exact ⟨a, f.injective (by rw [map_mul,ha,← sq,hy,map_ofNat])⟩
  have hs : IsSquare (2 : ZMod p) ↔ p%8 = 1 ∨ p%8 = 7 := by
    rw [desc,step2]
    have ny : -y ≠ y := by
      intro e
      have : 2*y = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact e
      exact hk (hy ▸ (by rw [(mul_eq_zero.mp this).resolve_left hk]; simp : y^2 = 0))
    change y^p = (if _ then y else -y) at step3
    rw [step3]
    split
    · rename_i e; simp only [e, iff_self]
    · rename_i e; exact iff_of_false ny e
  exact ⟨hs,formula ho hn hs⟩
end Arche.Lessons.Reciprocity.EighthRoot
