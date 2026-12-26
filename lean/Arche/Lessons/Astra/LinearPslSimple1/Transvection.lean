import Mathlib
open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups
namespace Arche.Lessons.Astra.LinearPslSimple1.Transvection
noncomputable section
variable {F : Type*} [Field F]

private def companion (c : F) (hc : c ≠ 0) (t : F) : SL(2,F) :=
  Matrix.SpecialLinearGroup.mk !![0, -c; c⁻¹, t] (by simp [det_fin_two, hc])

private lemma moved (g : SL(2,F)) (hg : g ∉ Subgroup.center SL(2,F)) :
    ∃ x y : F, x * (g.val 1 0 * x + g.val 1 1 * y) -
      y * (g.val 0 0 * x + g.val 0 1 * y) ≠ 0 := by
  by_contra! h
  have h10 := h 1 0
  have h01 := h 0 1
  simp at h10 h01
  have he := h 1 1
  simp [h10, h01, sub_eq_zero] at he
  apply hg
  refine Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨g.val 0 0, ?_, ?_⟩
  · have hd := g.property
    rw [det_fin_two] at hd
    simpa [he, h10, h01, sq] using hd
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [he, h10, h01]

variable {N : Subgroup SL(2,F)} [N.Normal]

private lemma step1 (g : SL(2,F)) (hg : g ∈ N) (hn : g ∉ Subgroup.center SL(2,F)) :
    ∃ c : F, ∃ hc : c ≠ 0, companion c hc (g.val 0 0 + g.val 1 1) ∈ N := by
  obtain ⟨x,y,hδ⟩ := moved g hn
  let p := g.val 0 0 * x + g.val 0 1 * y
  let q := g.val 1 0 * x + g.val 1 1 * y
  let c := (x*q - y*p)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hδ
  let H : SL(2,F) := Matrix.SpecialLinearGroup.mk !![x,c*p;y,c*q] (by
    simp [det_fin_two]
    rw [show x * (c*q) - c*p*y = (x*q-y*p)*c by ring]
    exact mul_inv_cancel₀ hδ)
  refine ⟨c, hc, ?_⟩
  have hd := g.property
  rw [det_fin_two] at hd
  have he : H * companion c hc (g.val 0 0 + g.val 1 1) = g * H := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [H, companion, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, p, q]
    · field_simp
    · linear_combination c*x * hd
    · field_simp
    · linear_combination c*y * hd
  rw [eq_inv_mul_iff_mul_eq.mpr he, ← mul_assoc]
  exact Subgroup.Normal.conj_mem' inferInstance g hg H

private def upper (a : F) (ha : a ≠ 0) (b : F) : SL(2,F) :=
  Matrix.SpecialLinearGroup.mk !![(a⁻¹)^2,b;0,a^2] (by simp [det_fin_two, ha])

private lemma step2 {c : F} {hc : c ≠ 0} {t : F} (hg : companion c hc t ∈ N)
    (a : F) (ha : a ≠ 0) : upper a ha (t*c*(1-a^2)) ∈ N := by
  let g := companion c hc t
  have he : g⁻¹ * (diag2 a ha * g * (diag2 a ha)⁻¹) = upper a ha (t*c*(1-a^2)) := by
    rw [SL2_inv_expl, diag2_inv]
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [g, companion, upper, diag2_coe', Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp
    ring
  rw [← he]
  exact N.mul_mem (N.inv_mem hg) (Subgroup.Normal.conj_mem _ hg _)

private abbrev E (y : F) : SL(2,F) := Matrix.SpecialLinearGroup.transvection zero_ne_one y

private lemma comm {g : SL(2,F)} (hg : g ∈ N) (y : F) :
    g * E y * g⁻¹ * E (-y) ∈ N := by
  rw [show E (-y) = (E y)⁻¹ from (transvection_inv _ _).symm, mul_assoc, mul_assoc,
    ← mul_assoc (E y)]
  exact N.mul_mem hg (Subgroup.Normal.conj_mem _ (N.inv_mem hg) _)

private lemma step3 {a b : F} {ha : a ≠ 0} (hu : upper a ha b ∈ N) (y : F) :
    E (((a⁻¹)^4 - 1)*y) ∈ N := by
  have he : upper a ha b * E y * (upper a ha b)⁻¹ * E (-y) = E (((a⁻¹)^4 - 1)*y) := by
    rw [SL2_inv_expl]
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp [upper, E, transvection_coe] <;> field_simp
    ring
  rw [← he]
  exact comm hu y

private lemma five (hF : 4 ≤ ENat.card F) (bad : ∀ a : F, a ≠ 0 → a^4 = 1) :
    ∃ f : Fintype F, @Fintype.card F f = 5 := by
  classical
  let s := (Polynomial.nthRoots 4 (1:F)).toFinset
  have hs : s.card ≤ 4 := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have hall : ∀ a : F, a ∈ insert 0 s := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · exact Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_nthRoots (by decide : 0 < 4)).mpr (bad a ha)))
  let : Fintype F := ⟨insert 0 s, hall⟩
  refine ⟨inferInstance, ?_⟩
  have hle := Finset.card_le_card (show (Finset.univ : Finset F) ⊆ insert 0 s from fun a _ => hall a)
  rw [Finset.card_univ] at hle
  have h' := Finset.card_insert_le (0:F) s
  rw [ENat.card_eq_coe_fintype_card] at hF
  have hlo : 4 ≤ Fintype.card F := by exact_mod_cast hF
  by_contra ne
  have he : Fintype.card F = 4 := by omega
  have sub : (Finset.univ : Finset F) ⊆ {0,1} := by
    intro a _
    by_cases ha : a = 0
    · simp [ha]
    · have hp := FiniteField.pow_card a
      rw [he, bad a ha] at hp
      simp [← hp]
  have hl := Finset.card_le_card sub
  simp [he] at hl

private lemma noncentral (g : SL(2,F)) (h : g.val 0 1 ≠ 0) :
    g ∉ Subgroup.center SL(2,F) := by
  intro h'
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) F => A 0 1)
    (scalar_eq_self_of_mem_center h' 0)
  exact h (by simpa using he.symm)

private lemma five_nonzero (e : ZMod 5 ≃+* F) {c : F} {hc : c ≠ 0} {t : F}
    (hg : companion c hc t ∈ N) (ht : t ≠ 0) (z : F) : E z ∈ N := by
  have h2 : (2:F) ≠ 0 := by
    have h := e.injective.ne (by decide : (2 : ZMod 5) ≠ 0)
    rw [map_ofNat, map_zero] at h
    exact h
  have hs : (2:F)^2 = -1 := by
    simpa only [map_pow, map_ofNat, map_neg, map_one] using congrArg e (by decide : (2:ZMod 5)^2 = -1)
  have h4 : (-4:F) = 1 := by
    simpa only [map_ofNat, map_neg, map_one] using congrArg e (by decide : (-4:ZMod 5) = 1)
  have hu := step2 hg 2 h2
  have hm : E (t*c) ∈ N := by
    convert N.mul_mem hu hu using 1
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [E, Matrix.SpecialLinearGroup.transvection_coe, upper, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.mul_apply, Fin.sum_univ_two, inv_pow, hs]
    linear_combination -(t*c) * h4
  obtain ⟨r,hr⟩ := e.surjective (z / (t*c))
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective r
  rw [map_natCast, eq_div_iff (mul_ne_zero ht hc)] at hr
  rw [← hr]
  clear hr
  induction n with
  | zero => simp [E]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    unfold E
    rw [transvection_add]
    exact N.mul_mem ih hm

private lemma five_zero (e : ZMod 5 ≃+* F) {c : F} {hc : c ≠ 0}
    (hg : companion c hc 0 ∈ N) (z : F) : E z ∈ N := by
  let m : SL(2,F) := Matrix.SpecialLinearGroup.mk !![1,-c;-c⁻¹,2] (by
    simp [det_fin_two, hc]
    ring)
  have hm : m ∈ N := by
    convert comm hg c using 1
    rw [SL2_inv_expl]
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp [m, companion, E, transvection_coe, hc]
    field_simp
    ring
  have hn := noncentral m (by simp [m,hc])
  obtain ⟨d,hd,hg'⟩ := step1 m hm hn
  refine five_nonzero e hg' ?_ z
  have ht := e.injective.ne (by decide : (1:ZMod 5) + 2 ≠ 0)
  rw [map_add, map_one, map_ofNat, map_zero] at ht
  exact ht

private lemma all_upper (hF : 4 ≤ ENat.card F) (hn : ¬ N ≤ Subgroup.center SL(2,F))
    (z : F) : E z ∈ N := by
  obtain ⟨g,hg,hgn⟩ := Set.not_subset.mp hn
  obtain ⟨c,hc,hg'⟩ := step1 g hg hgn
  by_cases good : ∃ a : F, a ≠ 0 ∧ a^4 ≠ 1
  · obtain ⟨a,ha,ha4⟩ := good
    have h : (a⁻¹)^4 - 1 ≠ 0 := by simpa [sub_ne_zero, inv_pow] using ha4
    have hc1 := step3 (step2 hg' a ha) (z / ((a⁻¹)^4 - 1))
    rw [mul_comm ((a⁻¹)^4 - 1), div_mul_cancel₀ _ h] at hc1
    exact hc1
  push Not at good
  obtain ⟨f,hf⟩ := five hF good
  let : Fintype F := f
  let e := ZMod.ringEquivOfPrime F (by decide : Nat.Prime 5) hf
  by_cases ht : g.val 0 0 + g.val 1 1 = 0
  · rw [ht] at hg'
    exact five_zero e hg' z
  exact five_nonzero e hg' ht z

private lemma full (hF : 4 ≤ ENat.card F) (hn : ¬ N ≤ Subgroup.center SL(2,F)) :
    N = ⊤ := by
  let w : SL(2,F) := companion 1 one_ne_zero 0
  have lower (z : F) : Matrix.SpecialLinearGroup.transvection one_ne_zero z ∈ N := by
    convert Subgroup.Normal.conj_mem _ (all_upper hF hn (-z)) w using 1
    rw [SL2_inv_expl]
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp [w, companion, E, transvection_coe]
  apply top_unique
  intro g _
  refine SL2.transvection_induction (fun x => x ∈ N) ?_ (fun _ _ => N.mul_mem) g
  intro i j hij z
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact all_upper hF hn z
  · exact lower z
  · exact (hij rfl).elim

theorem psl2_simple (hF : 4 ≤ ENat.card F) :
    (∀ H : Subgroup SL(2,F), H.Normal → ¬ H ≤ Subgroup.center SL(2,F) → H = ⊤) ∧
    IsSimpleGroup (SL(2,F) ⧸ Subgroup.center SL(2,F)) := by
  refine ⟨fun _ _ hn => full hF hn, ?_⟩
  let Z := Subgroup.center SL(2,F)
  let π := QuotientGroup.mk' Z
  have hne : π (E 1) ≠ 1 := by
    intro he
    exact noncentral (E (1:F)) (by simp [E, transvection_coe])
      ((QuotientGroup.eq_one_iff (N := Z) _).mp he)
  have : Nontrivial (SL(2,F) ⧸ Z) := ⟨π (E 1), 1, hne⟩
  constructor
  intro H hH
  have inj := Subgroup.comap_injective (QuotientGroup.mk'_surjective Z)
  by_cases h : H.comap π ≤ Z
  · left
    apply inj
    change H.comap π = π.ker
    rw [show π.ker = Z from QuotientGroup.ker_mk' Z]
    refine le_antisymm h ?_
    intro x hx
    change π x ∈ H
    rw [show π x = 1 from (QuotientGroup.eq_one_iff (N := Z) _).mpr hx]
    exact H.one_mem
  · right
    apply inj
    exact full hF h

end
end Arche.Lessons.Astra.LinearPslSimple1.Transvection
