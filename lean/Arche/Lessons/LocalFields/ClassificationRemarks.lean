import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Arche.Lessons.LocalFields.Classification

/-!
# Remarks after the classification of local fields

The closing remarks of the atom `nt.local-fields.classification`: `F((t))` is a local field for a
finite field `F`, finite extensions of such a field are again fields of Laurent series, and in
characteristic `0` the number `q` does not determine the field.
-/

namespace Arche.Lessons.LocalFields.ClassificationRemarks

open Basic Classification Shared Module

section Laurent
variable {F : Type*} [Field F]

/-- The valuation of `F((t))`. -/
noncomputable abbrev vt (F : Type*) [Field F] : AddValuation (LaurentSeries F) (WithTop ℤ) :=
  HahnSeries.addVal ℤ F

lemma le_vt_iff {f : LaurentSeries F} {m : ℤ} :
    (m : WithTop ℤ) ≤ vt F f ↔ ∀ d < m, f.coeff d = 0 := by
  by_cases h : f = 0
  · simp [h]
  rw [vt, HahnSeries.addVal_apply_of_ne h, WithTop.coe_le_coe]
  constructor
  · intro hm d hd
    exact HahnSeries.coeff_eq_zero_of_lt_order (hd.trans_le hm)
  · intro H
    by_contra lt
    exact h (HahnSeries.coeff_order_eq_zero.1 (H _ (not_le.1 lt)))

/-- The residue field of `F((t))` is `F`. -/
lemma residue_bijective : Function.Bijective fun a : F =>
    red (vt F) ⟨HahnSeries.C a, le_vt_iff.2 fun d hd => by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hd.ne]⟩ := by
  constructor
  · intro a b h
    have := le_vt_iff.1 ((mem_𝔭 _).1 ((red_eq _).1 h)) 0 one_pos
    change (HahnSeries.C a - HahnSeries.C b : LaurentSeries F).coeff 0 = 0 at this
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.coeff_single_same,
      HahnSeries.coeff_single_same] at this
    exact sub_eq_zero.1 this
  · intro c
    obtain ⟨x, rfl⟩ := red_surjective _ c
    refine ⟨(x : LaurentSeries F).coeff 0, (red_eq _).2 ((mem_𝔭 _).2 (le_vt_iff.2 fun d hd => ?_))⟩
    change (HahnSeries.C ((x : LaurentSeries F).coeff 0) - (x : LaurentSeries F)).coeff d = 0
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply]
    rcases (by omega : d < 0 ∨ d = 0) with h | rfl
    · rw [HahnSeries.coeff_single_of_ne h.ne, (le_vt_iff (m := 0)).1 x.2 d h, sub_zero]
    · rw [HahnSeries.coeff_single_same, sub_self]

theorem resCard_laurent : resCard (vt F) = Nat.card F :=
  (Nat.card_congr (Equiv.ofBijective _ residue_bijective)).symm

/-- For a finite field `F` the field `F((t))` is a local field. -/
theorem isLocalField_laurent [Finite F] : IsLocalField (vt F) where
  exists_one := ⟨HahnSeries.single 1 1, by
    rw [HahnSeries.addVal_apply_of_ne (by simp), HahnSeries.order_single one_ne_zero]⟩
  finite_res := Finite.of_surjective _ residue_bijective.2
  complete x hx := by
    -- each coefficient is constant from some point on
    choose N hN using hx
    have stable {m : ℤ} {n n' : ℕ} (h : N m ≤ n) (h' : N m ≤ n') {d : ℤ} (hd : d < m) :
        (x n).coeff d = (x n').coeff d := by
      have a := le_vt_iff.1 (le_val_sub (hN m) h) d hd
      have b := le_vt_iff.1 (le_val_sub (hN m) h') d hd
      rw [HahnSeries.coeff_sub] at a b
      exact (sub_eq_zero.1 a).trans (sub_eq_zero.1 b).symm
    let c (i : ℕ) : F := (x (N (i + 1))).coeff i - (x (N 0)).coeff i
    let y : LaurentSeries F := x (N 0) + ((PowerSeries.mk c : PowerSeries F) : LaurentSeries F)
    have hy (d : ℤ) (m : ℤ) (hd : d < m) (n : ℕ) (hn : N m ≤ n) (hn0 : N 0 ≤ n) :
        y.coeff d = (x n).coeff d := by
      simp only [y]
      rw [HahnSeries.coeff_add, PowerSeries.coeff_coe]
      split_ifs with h
      · rw [add_zero]; exact stable le_rfl hn0 h
      · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h)
        rw [Int.natAbs_natCast, PowerSeries.coeff_mk]
        simp only [c]
        rw [add_sub_cancel]
        exact (stable (le_max_left _ n) le_rfl (by omega)).symm.trans
          (stable (hn.trans (le_max_right _ _)) hn hd)
    refine ⟨y, fun m => ⟨max (N m) (N 0), fun n hn => le_vt_iff.2 fun d hd => ?_⟩⟩
    rw [HahnSeries.coeff_sub, hy d m hd n (le_of_max_le_left hn) (le_of_max_le_right hn), sub_self]

/-- Every finite extension of `F((t))` is isomorphic to a field `F'((t))`, where `F'` is its residue
field. -/
theorem extension_laurent [Finite F] (L : Type*) [Field L] [Algebra (LaurentSeries F) L]
    [FiniteDimensional (LaurentSeries F) L] :
    ∃ E : L ≃+* LaurentSeries (Res (Extension.extVal L (isLocalField_laurent (F := F)))),
      ∀ x, vt _ (E x) = Extension.extVal L (isLocalField_laurent (F := F)) x := by
  have hL := Extension.isLocalField_ext (L := L) (isLocalField_laurent (F := F))
  obtain ⟨p, hp⟩ := CharP.exists F
  have p0 : p ≠ 0 := CharP.char_ne_zero_of_finite F p
  have : CharP L p := charP_of_injective_ringHom (f := (algebraMap (LaurentSeries F) L).comp
    (HahnSeries.C : F →+* LaurentSeries F)) (RingHom.injective _) p
  obtain ⟨π, hπ⟩ := hL.exists_unif
  obtain ⟨E, hE, -⟩ := (characteristic_p hL (by rwa [ringChar.eq L p])).2 _ rfl π hπ
  exact ⟨E, hE⟩

end Laurent

/-! ### `ℚ_3` and `ℚ_3(√3)` -/

/-- A prime `p` is not a square in `ℚ_p`, because its value `1` is odd. -/
lemma not_square (p : ℕ) [hp : Fact p.Prime] (x : ℚ_[p]) : x ^ 2 ≠ p := by
  intro h
  have h0 : x ≠ 0 := by
    rintro rfl
    exact hp.out.ne_zero (by exact_mod_cast (h.symm.trans (zero_pow two_ne_zero)))
  have h1 := ord_pow (vp p) h0 2
  rw [h, vp_p.ord_eq_one] at h1
  push_cast at h1; omega

/-- In characteristic `0` the number `q` does not determine the field: `ℚ_3` and an extension that
contains `√3` both have `3` residue classes, but `3` is a square only in the second one. -/
theorem not_determined :
    ∃ (L : Type) (_ : Field L) (w : AddValuation L (WithTop ℤ)), CharZero L ∧ IsLocalField w ∧
      resCard w = 3 ∧ resCard (vp 3) = 3 ∧ (∃ x : L, x ^ 2 = 3) ∧ (∀ x : ℚ_[3], x ^ 2 ≠ 3) ∧
      IsEmpty (L ≃+* ℚ_[3]) := by
  let f : Polynomial ℚ_[3] := Polynomial.X ^ 2 - Polynomial.C 3
  have ns (x : ℚ_[3]) : x ^ 2 ≠ 3 := by exact_mod_cast not_square 3 x
  have mon : f.Monic := Polynomial.monic_X_pow_sub_C _ two_ne_zero
  have deg : f.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C _
  have irr : Irreducible f := by
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem fun x hx => ns x ?_
    have := (Polynomial.mem_roots'.1 hx).2
    simpa [f, sub_eq_zero] using this
  have : Fact (Irreducible f) := ⟨irr⟩
  let L := AdjoinRoot f
  have fd : FiniteDimensional ℚ_[3] L := mon.finite_adjoinRoot
  have fr : finrank ℚ_[3] L = 2 := by
    rw [(AdjoinRoot.powerBasis mon.ne_zero).finrank, AdjoinRoot.powerBasis_dim, deg]
  have sq : (AdjoinRoot.root f) ^ 2 = algebraMap ℚ_[3] L 3 := by
    have := AdjoinRoot.eval₂_root f
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at this
    exact this
  have hQ := isLocalField_padic (p := 3)
  have ram := Extension.val_unif (L := L) hQ (vp_p (p := 3))
  have r0 : AdjoinRoot.root f ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at sq
    exact three_ne_zero ((map_eq_zero (algebraMap ℚ_[3] L)).1 sq.symm)
  -- the ramification index is `2 v(√3)`, so it is `2`, and the residue degree is `1`
  have ev : (Extension.ramIdx L hQ : ℤ) = 2 * ord (Extension.extVal L hQ) (AdjoinRoot.root f) := by
    have h1 := ord_pow (Extension.extVal L hQ) r0 2
    rw [sq] at h1
    rw [← ord_eq _ ram]; exact_mod_cast h1
  have ef := Extension.finrank_eq L hQ
  rw [fr] at ef
  have e2 : Extension.ramIdx L hQ = 2 := by
    have d : Extension.ramIdx L hQ ∣ 2 := ⟨_, ef⟩
    rcases (Nat.dvd_prime Nat.prime_two).1 d with h | h
    · rw [h] at ev; push_cast at ev; omega
    · exact h
  have f1 : Extension.resDeg L hQ = 1 := by rw [e2] at ef; omega
  have cz : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[3] L).injective
  have root : (AdjoinRoot.root f : L) ^ 2 = 3 := by rw [sq, map_ofNat]
  refine ⟨L, inferInstance, Extension.extVal L hQ, cz, Extension.isLocalField_ext hQ, ?_,
    resCard_padic, ⟨AdjoinRoot.root f, root⟩, ns, ⟨fun E => ns (E (AdjoinRoot.root f)) ?_⟩⟩
  · rw [Extension.resCard_ext, resCard_padic, f1, pow_one]
  · rw [← map_pow, root, map_ofNat]

end Arche.Lessons.LocalFields.ClassificationRemarks
