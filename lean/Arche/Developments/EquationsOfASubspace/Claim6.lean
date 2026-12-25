import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality

set_option autoImplicit false

namespace Arche.Developments.EquationsOfASubspace.Claim6

open Module

/-!
Certificate for the claim `m6` of `dev.lin.dual.annihilator.equations-of-a-subspace`, stated in
the problem "Points and lines change places".

A *point* is a subspace of dimension 1 and a *line* is a subspace of dimension 2.
-/

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two different points span a subspace of dimension 2. -/
theorem finrank_sup_of_ne {P Q : Submodule K V} (hP : finrank K P = 1) (hQ : finrank K Q = 1)
    (h : P ≠ Q) : finrank K ↥(P ⊔ Q) = 2 := by
  have : FiniteDimensional K P := FiniteDimensional.of_finrank_pos (by omega)
  have : FiniteDimensional K Q := FiniteDimensional.of_finrank_pos (by omega)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have h2 : finrank K ↥(P ⊓ Q) ≠ 1 := by
    intro h3
    have e1 := Submodule.eq_of_le_of_finrank_eq (inf_le_left : P ⊓ Q ≤ P) (by omega)
    have e2 := Submodule.eq_of_le_of_finrank_eq (inf_le_right : P ⊓ Q ≤ Q) (by omega)
    exact h (e1.symm.trans e2)
  have h4 := Submodule.finrank_mono (inf_le_left : P ⊓ Q ≤ P)
  omega

/-- Through two different points there is exactly one line. -/
theorem existsUnique_line {P Q : Submodule K V} (hP : finrank K P = 1) (hQ : finrank K Q = 1)
    (h : P ≠ Q) : ∃! L : Submodule K V, finrank K L = 2 ∧ P ≤ L ∧ Q ≤ L := by
  refine ⟨P ⊔ Q, ⟨finrank_sup_of_ne hP hQ h, le_sup_left, le_sup_right⟩, ?_⟩
  rintro L ⟨hL, hPL, hQL⟩
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by omega)
  exact (Submodule.eq_of_le_of_finrank_eq (sup_le hPL hQL)
    (by rw [finrank_sup_of_ne hP hQ h, hL])).symm

/-- In dimension 3 two different lines meet in a point. -/
theorem finrank_inf_of_ne (hV : finrank K V = 3) {L M : Submodule K V} (hL : finrank K L = 2)
    (hM : finrank K M = 2) (h : L ≠ M) : finrank K ↥(L ⊓ M) = 1 := by
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq L M
  have h2 := Submodule.finrank_le (L ⊔ M)
  have h3 : finrank K ↥(L ⊓ M) ≠ 2 := by
    intro h3
    have e1 := Submodule.eq_of_le_of_finrank_eq (inf_le_left : L ⊓ M ≤ L) (by omega)
    have e2 := Submodule.eq_of_le_of_finrank_eq (inf_le_right : L ⊓ M ≤ M) (by omega)
    exact h (e1.symm.trans e2)
  have h4 := Submodule.finrank_mono (inf_le_left : L ⊓ M ≤ L)
  omega

/-- In dimension 3 the annihilator of a subspace has the dimension that is missing to 3. -/
theorem finrank_add (hV : finrank K V = 3) (U : Submodule K V) :
    finrank K U + finrank K U.dualAnnihilator = 3 := by
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  rw [← hV]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq U

/-- In finite dimension every subspace of the dual space is an annihilator. -/
theorem exists_eq_annihilator (hV : finrank K V = 3) (F : Submodule K (Dual K V)) :
    ∃ U : Submodule K V, U.dualAnnihilator = F := by
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  exact ⟨F.dualCoannihilator, Subspace.dualCoannihilator_dualAnnihilator_eq⟩

/-- Three points lie on no common line iff no point of the dual space lies on all three
annihilators. -/
theorem no_common_line_iff (hV : finrank K V = 3) (P Q R : Submodule K V) :
    (¬ ∃ L : Submodule K V, finrank K L = 2 ∧ P ≤ L ∧ Q ≤ L ∧ R ≤ L) ↔
      ¬ ∃ p : Submodule K (Dual K V), finrank K p = 1 ∧ p ≤ P.dualAnnihilator ∧
        p ≤ Q.dualAnnihilator ∧ p ≤ R.dualAnnihilator := by
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨L, hL, h1, h2, h3⟩
    have := finrank_add hV L
    exact ⟨L.dualAnnihilator, by omega, Subspace.dualAnnihilator_le_dualAnnihilator_iff.2 h1,
      Subspace.dualAnnihilator_le_dualAnnihilator_iff.2 h2,
      Subspace.dualAnnihilator_le_dualAnnihilator_iff.2 h3⟩
  · rintro ⟨p, hp, h1, h2, h3⟩
    obtain ⟨L, rfl⟩ := exists_eq_annihilator hV p
    have := finrank_add hV L
    exact ⟨L, by omega, Subspace.dualAnnihilator_le_dualAnnihilator_iff.1 h1,
      Subspace.dualAnnihilator_le_dualAnnihilator_iff.1 h2,
      Subspace.dualAnnihilator_le_dualAnnihilator_iff.1 h3⟩

/-- Over a field with 2 elements a space of dimension `d` has `2 ^ d - 1` points. -/
theorem card_points (hK : Nat.card K = 2) {d : ℕ} (hV : finrank K V = d) (hd : 0 < d) :
    Nat.card {P : Submodule K V // finrank K P = 1} = 2 ^ d - 1 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  have : Finite V := Module.finite_of_finite K
  have hc : Nat.card V = 2 ^ d := by
    have := Fintype.ofFinite K
    have := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K), ← Nat.card_eq_fintype_card,
      hK, hV]
  rw [← Nat.card_congr (Projectivization.equivSubmodule K V), Projectivization.card'' K V, hK, hc]
  simp

/-- Over a field with 2 elements a subspace of dimension 2 contains 3 points. -/
theorem card_points_in (hK : Nat.card K = 2) {L : Submodule K V} (hL : finrank K L = 2) :
    Nat.card {P : Submodule K V // finrank K P = 1 ∧ P ≤ L} = 3 := by
  have h := card_points (V := L) hK hL two_pos
  rw [show (3 : ℕ) = 2 ^ 2 - 1 by norm_num, ← h]
  refine Nat.card_congr ⟨fun P => ⟨P.1.submoduleOf L, ?_⟩, fun P => ⟨P.1.map L.subtype, ?_, ?_⟩,
    fun P => Subtype.ext ?_, fun P => Subtype.ext ?_⟩
  · rw [(Submodule.submoduleOfEquivOfLe P.2.2).finrank_eq, P.2.1]
  · rw [Submodule.finrank_map_subtype_eq, P.2]
  · exact Submodule.map_subtype_le L P.1
  · exact Submodule.map_comap_eq_self (by simpa using P.2.2)
  · exact Submodule.comap_map_eq_of_injective L.injective_subtype P.1

/-- The lines that satisfy a condition are as many as the points of the dual space that satisfy
the translated condition. -/
theorem card_lines (hV : finrank K V = 3) (s : Submodule K V → Prop)
    (t : Submodule K (Dual K V) → Prop) (hst : ∀ L, s L ↔ t L.dualAnnihilator) :
    Nat.card {L : Submodule K V // finrank K L = 2 ∧ s L} =
      Nat.card {p : Submodule K (Dual K V) // finrank K p = 1 ∧ t p} := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun L => ⟨L.1.dualAnnihilator, ?_, (hst _).1 L.2.2⟩) ⟨fun L M h => ?_, fun p => ?_⟩)
  · have := finrank_add hV L.1
    have := L.2.1
    omega
  · exact Subtype.ext (Subspace.dualAnnihilator_inj.1 (Subtype.ext_iff.1 h))
  · obtain ⟨p, hp, htp⟩ := p
    obtain ⟨L, rfl⟩ := exists_eq_annihilator hV p
    have := finrank_add hV L
    exact ⟨⟨L, by omega, (hst L).2 htp⟩, rfl⟩

end

/-- The claim `m6`, for every vector space of dimension 3 over any field. -/
theorem certificate {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (hV : finrank K V = 3) :
    -- through two different points there is exactly one line
    (∀ P Q : Submodule K V, finrank K P = 1 → finrank K Q = 1 → P ≠ Q →
      ∃! L : Submodule K V, finrank K L = 2 ∧ P ≤ L ∧ Q ≤ L) ∧
    -- two different lines meet in a point
    (∀ L M : Submodule K V, finrank K L = 2 → finrank K M = 2 → L ≠ M →
      finrank K ↥(L ⊓ M) = 1) ∧
    -- `P` lies in `L` iff the annihilator of `L` lies in that of `P`
    (∀ P L : Submodule K V, P ≤ L ↔ L.dualAnnihilator ≤ P.dualAnnihilator) ∧
    -- annihilators exchange the dimensions 1 and 2, and every point and every line of the dual
    -- space is the annihilator of exactly one subspace
    (∀ U : Submodule K V, (finrank K U = 1 ↔ finrank K U.dualAnnihilator = 2) ∧
      (finrank K U = 2 ↔ finrank K U.dualAnnihilator = 1)) ∧
    (∀ F : Submodule K (Dual K V), ∃! U : Submodule K V, U.dualAnnihilator = F) ∧
    -- three points on no common line, and their annihilators
    (∀ P Q R : Submodule K V, finrank K P = 1 → finrank K Q = 1 → finrank K R = 1 →
      ((¬ ∃ L : Submodule K V, finrank K L = 2 ∧ P ≤ L ∧ Q ≤ L ∧ R ≤ L) ↔
        ¬ ∃ p : Submodule K (Dual K V), finrank K p = 1 ∧ p ≤ P.dualAnnihilator ∧
          p ≤ Q.dualAnnihilator ∧ p ≤ R.dualAnnihilator)) ∧
    -- a field with 2 elements: 7 points, 7 lines, 3 points on each line, 3 lines through each point
    (Nat.card K = 2 →
      Nat.card {P : Submodule K V // finrank K P = 1} = 7 ∧
      Nat.card {L : Submodule K V // finrank K L = 2} = 7 ∧
      (∀ L : Submodule K V, finrank K L = 2 →
        Nat.card {P : Submodule K V // finrank K P = 1 ∧ P ≤ L} = 3) ∧
      (∀ P : Submodule K V, finrank K P = 1 →
        Nat.card {L : Submodule K V // finrank K L = 2 ∧ P ≤ L} = 3)) := by
  have hV' : finrank K (Dual K V) = 3 := by rw [Subspace.dual_finrank_eq, hV]
  refine ⟨fun P Q => existsUnique_line, fun L M => finrank_inf_of_ne hV,
    fun P L => Subspace.dualAnnihilator_le_dualAnnihilator_iff.symm, fun U => ?_, fun F => ?_,
    fun P Q R _ _ _ => no_common_line_iff hV P Q R, fun hK => ⟨?_, ?_, fun L => card_points_in hK,
      fun P hP => ?_⟩⟩
  · have := finrank_add hV U
    omega
  · obtain ⟨U, hU⟩ := exists_eq_annihilator hV F
    exact ⟨U, hU, fun W hW => Subspace.dualAnnihilator_inj.1 (hW.trans hU.symm)⟩
  · exact card_points hK hV (by norm_num)
  · have h := card_lines hV (fun _ => True) (fun _ => True) fun _ => Iff.rfl
    simp only [and_true] at h
    rw [h]
    exact card_points hK hV' (by norm_num)
  · rw [card_lines hV (fun L => P ≤ L) (fun p => p ≤ P.dualAnnihilator)
      fun L => Subspace.dualAnnihilator_le_dualAnnihilator_iff.symm]
    refine card_points_in hK ?_
    have := finrank_add hV P
    omega

end Arche.Developments.EquationsOfASubspace.Claim6
