import Mathlib
import Arche.Lessons.CertFour.AbFinite.ConverseLagrange

/-!
Certificates for worked solutions: fibres are cosets (14 to 16) and lift from a quotient (01 to 05).
-/

namespace Arche.Lessons.Sol.L8.B75

open Subgroup
open scoped Pointwise

/-- x.tech.fibres-are-cosets.14.solution -/
theorem only_subgroup_of_order {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hco : Nat.Coprime (Nat.card N) N.index) (K : Subgroup G) (hK : Nat.card K = Nat.card N) :
    Nat.card K = Nat.card (K ⊓ N : Subgroup G) * Nat.card (K.map (QuotientGroup.mk' N)) ∧
      Nat.card (K.map (QuotientGroup.mk' N)) = 1 ∧ K = N := by
  have hfib : Nat.card K
      = Nat.card (K ⊓ N : Subgroup G) * Nat.card (K.map (QuotientGroup.mk' N)) := by
    set f := (QuotientGroup.mk' N).comp K.subtype with hf
    have h1 := f.ker.card_mul_index
    rw [Subgroup.index_ker] at h1
    have h2 : f.range = K.map (QuotientGroup.mk' N) := by rw [hf, MonoidHom.range_comp, range_subtype]
    have h3 : Nat.card f.ker = Nat.card (K ⊓ N : Subgroup G) := by
      have : f.ker = (K ⊓ N).subgroupOf K := by
        ext x
        simp [f, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
      rw [this]
      exact Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv
    rw [← h1, h2, h3]
  have hone : Nat.card (K.map (QuotientGroup.mk' N)) = 1 := by
    have d1 : Nat.card (K.map (QuotientGroup.mk' N)) ∣ Nat.card N :=
      hK ▸ card_map_dvd K _
    have d2 : Nat.card (K.map (QuotientGroup.mk' N)) ∣ N.index :=
      card_subgroup_dvd_card _
    exact Nat.eq_one_of_dvd_coprimes hco d1 d2
  refine ⟨hfib, hone, ?_⟩
  have hle : K ≤ N := by
    intro k hk
    have : QuotientGroup.mk' N k ∈ K.map (QuotientGroup.mk' N) := mem_map_of_mem _ hk
    rw [eq_bot_of_card_eq _ hone, mem_bot] at this
    exact (QuotientGroup.eq_one_iff k).mp this
  exact eq_of_le_of_card_ge hle hK.ge

/-- x.tech.fibres-are-cosets.15.solution: the count. -/
theorem not_union_of_conjugates {G : Type*} [Group G] [Finite G] (H : Subgroup G) (hH : H ≠ ⊤) :
    Nat.card (Set.range fun g : G => H.map (MulAut.conj g).toMonoidHom)
        = (normalizer (H : Set G)).index ∧
    (normalizer (H : Set G)).index ≤ H.index ∧ 2 ≤ H.index ∧
    Nat.card (⋃ g : G, (H.map (MulAut.conj g).toMonoidHom : Set G)) ≤ Nat.card G - H.index + 1 ∧
    Nat.card G - H.index + 1 ≤ Nat.card G - 1 ∧
    ∃ x : G, ∀ g : G, x ∉ H.map (MulAut.conj g).toMonoidHom := by
  classical
  have := Fintype.ofFinite G
  let act : G → Subgroup G := fun g => H.map (MulAut.conj g).toMonoidHom
  -- the conjugates are indexed by the cosets of the normaliser
  have hwd : ∀ a b : G, a⁻¹ * b ∈ normalizer (H : Set G) → act a = act b := by
    intro a b hab
    have hn : H.map (MulAut.conj (a⁻¹ * b)).toMonoidHom = H := by
      ext x
      rw [mem_map_equiv, (mem_normalizer_iff.mp hab)]
      have : a⁻¹ * b * (MulAut.conj (a⁻¹ * b)).symm x * (a⁻¹ * b)⁻¹ = x := by
        rw [← MulAut.conj_apply, MulEquiv.apply_symm_apply]
      rw [this]
    have : act b = (H.map (MulAut.conj (a⁻¹ * b)).toMonoidHom).map (MulAut.conj a).toMonoidHom := by
      rw [map_map]
      change H.map (MulAut.conj b).toMonoidHom = _
      congr 1
      refine MonoidHom.ext fun x => ?_
      simp [mul_assoc]
    rw [this, hn]
  set Nz := normalizer (H : Set G) with hNz
  let c : G ⧸ Nz → Subgroup G := fun q => act q.out
  have hc : ∀ g, act g = c (QuotientGroup.mk g) := by
    intro g
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul Nz g
    change act g = act (QuotientGroup.mk g : G ⧸ Nz).out
    rw [hn]
    exact hwd _ _ (by simp)
  have := Fintype.ofFinite (G ⧸ Nz)
  have hcm : Nz.index ≤ H.index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) (index_dvd_of_le le_normalizer)
  set T : Finset G := Finset.univ.biUnion
    (fun q : G ⧸ Nz => (Finset.univ.filter (fun x => x ∈ c q)).erase 1) with hT
  have hcard : ∀ q, ((Finset.univ.filter (fun x => x ∈ c q)).erase 1).card = Nat.card H - 1 := by
    intro q
    rw [Finset.card_erase_of_mem (by simp [one_mem])]
    congr 1
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr ((MulAut.conj q.out).subgroupMap H).toEquiv).symm
  have hTle : T.card ≤ Nz.index * (Nat.card H - 1) := by
    refine Finset.card_biUnion_le.trans ?_
    rw [Finset.sum_congr rfl (fun q _ => hcard q), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, index_eq_card]
    simp [Nat.card_eq_fintype_card]
  have hm : 2 ≤ H.index := by
    have h1 : H.index ≠ 1 := by rwa [Ne, index_eq_one]
    have h0 : H.index ≠ 0 := index_ne_zero_of_finite
    omega
  have hlag := H.card_mul_index
  have hlt : (insert 1 T).card < Fintype.card G := by
    have h1 := Finset.card_insert_le (1 : G) T
    have h2 : T.card ≤ H.index * (Nat.card H - 1) := hTle.trans (Nat.mul_le_mul_right _ hcm)
    have h3 : H.index * (Nat.card H - 1) + H.index = Nat.card G := by
      have : 0 < Nat.card H := Nat.card_pos
      rw [← hlag, Nat.mul_comm (Nat.card H), Nat.mul_sub_one,
        Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ this)]
    rw [Nat.card_eq_fintype_card (α := G)] at h3
    omega
  have inj : ∀ a b : G, act a = act b → a⁻¹ * b ∈ normalizer (H : Set G) := by
    intro a b hab
    have hn : H.map (MulAut.conj (a⁻¹ * b)).toMonoidHom = H := by
      have h1 := congrArg (fun K : Subgroup G => K.map (MulAut.conj a⁻¹).toMonoidHom) hab
      simp only [act, map_map] at h1
      have e1 : (MulAut.conj a⁻¹).toMonoidHom.comp (MulAut.conj a).toMonoidHom = MonoidHom.id G := by
        ext x; simp [mul_assoc]
      have e2 : (MulAut.conj a⁻¹).toMonoidHom.comp (MulAut.conj b).toMonoidHom
          = (MulAut.conj (a⁻¹ * b)).toMonoidHom := by
        ext x; simp [mul_assoc]
      rw [e1, e2, Subgroup.map_id] at h1
      exact h1.symm
    rw [mem_normalizer_iff]
    intro h
    constructor
    · intro hh
      rw [← hn]
      exact ⟨h, hh, rfl⟩
    · intro hh
      rw [← hn] at hh
      obtain ⟨y, hy, e⟩ := hh
      have : y = h := (MulAut.conj (a⁻¹ * b)).injective (e.trans (by rw [MulAut.conj_apply]))
      exact this ▸ hy
  have cnt : Nat.card (Set.range act) = Nz.index := by
    have cinj : Function.Injective c := by
      intro p q h
      rw [← QuotientGroup.out_eq' p, ← QuotientGroup.out_eq' q]
      exact QuotientGroup.eq.mpr (inj _ _ h)
    have er : Set.range act = Set.range c := by
      ext K
      constructor
      · rintro ⟨g, rfl⟩; exact ⟨_, (hc g).symm⟩
      · rintro ⟨q, rfl⟩; exact ⟨_, rfl⟩
    rw [er, Nat.card_range_of_injective cinj, index_eq_card]
  have hU : (⋃ g : G, (act g : Set G)) ⊆ (insert 1 T : Finset G) := by
    intro x hx
    obtain ⟨g, hg⟩ := Set.mem_iUnion.1 hx
    rw [Finset.coe_insert]
    by_cases h1 : x = 1
    · exact Or.inl h1
    · refine Or.inr ?_
      rw [SetLike.mem_coe] at hg
      rw [Finset.mem_coe, hT, Finset.mem_biUnion]
      refine ⟨QuotientGroup.mk g, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_erase, Finset.mem_filter]
      exact ⟨h1, Finset.mem_univ _, hc g ▸ hg⟩
  have arith : H.index * (Nat.card H - 1) + H.index = Nat.card G := by
    have : 0 < Nat.card H := Nat.card_pos
    rw [← hlag, Nat.mul_comm (Nat.card H), Nat.mul_sub_one,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ this)]
  have ubound : Nat.card (⋃ g : G, (act g : Set G)) ≤ Nat.card G - H.index + 1 := by
    have h0 : Nat.card (⋃ g : G, (act g : Set G)) ≤ (insert 1 T).card := by
      have := Nat.card_mono (Finset.finite_toSet (insert 1 T)) hU
      rwa [Nat.card_coe_set_eq (((insert 1 T : Finset G)) : Set G), Set.ncard_coe_finset] at this
    have h1 := Finset.card_insert_le (1 : G) T
    have h2 : T.card ≤ H.index * (Nat.card H - 1) := hTle.trans (Nat.mul_le_mul_right _ hcm)
    omega
  have small : Nat.card G - H.index + 1 ≤ Nat.card G - 1 := by
    have h1 : H.index ≤ Nat.card G := hlag ▸ Nat.le_mul_of_pos_left _ Nat.card_pos
    omega
  refine ⟨cnt, hcm, hm, ubound, small, ?_⟩
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := insert 1 T) (t := Finset.univ) (by simpa using hlt)
  rw [Finset.mem_insert, not_or] at hx
  refine ⟨x, fun g hg => hx.2 ?_⟩
  rw [hT, Finset.mem_biUnion]
  refine ⟨QuotientGroup.mk g, Finset.mem_univ _, ?_⟩
  rw [Finset.mem_erase, Finset.mem_filter]
  exact ⟨hx.1, Finset.mem_univ _, hc g ▸ hg⟩

open Matrix in
/-- x.tech.fibres-are-cosets.15.solution: finiteness is needed. The invertible upper triangular
matrices form a proper subgroup of `GL₂(ℂ)` whose conjugates cover the group. -/
theorem finiteness_needed :
    ∃ U : Subgroup (GL (Fin 2) ℂ), (∀ A, A ∈ U ↔ (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) ∧ U ≠ ⊤ ∧
      ∀ A : GL (Fin 2) ℂ, ∃ g : GL (Fin 2) ℂ, A ∈ U.map (MulAut.conj g).toMonoidHom := by
  have hmul : ∀ A B : GL (Fin 2) ℂ, (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 →
      (B : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 → ((A * B : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    intro A B hA hB
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
  have hinv : ∀ A : GL (Fin 2) ℂ, (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 →
      ((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    intro A hA
    rw [Matrix.coe_units_inv, Matrix.inv_def]
    simp [Matrix.adjugate_fin_two, hA]
  let U : Subgroup (GL (Fin 2) ℂ) :=
    { carrier := {A | (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => hmul a b ha hb
      inv_mem' := fun {a} ha => hinv a ha }
  refine ⟨U, fun A => Iff.rfl, ?_, ?_⟩
  · intro h
    have hd : (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by simp [det_fin_two]
    have : GeneralLinearGroup.mkOfDetNeZero _ hd ∈ U := h ▸ mem_top _
    change (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 at this
    simp at this
  · intro A
    suffices ∃ g : GL (Fin 2) ℂ, g⁻¹ * A * g ∈ U by
      obtain ⟨g, hg⟩ := this
      exact ⟨g, mem_map.mpr ⟨_, hg, by simp [mul_assoc]⟩⟩
    set a := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 with ha
    set b := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 with hb
    set c := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 with hc
    set d := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 with hd
    by_cases h0 : c = 0
    · exact ⟨1, by simpa [U] using h0⟩
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((a - d) ^ 2 + 4 * b * c) (n := 2) two_pos
    obtain ⟨l, hl⟩ : ∃ l : ℂ, l ^ 2 - (a + d) * l + (a * d - b * c) = 0 :=
      ⟨(a + d + s) / 2, by linear_combination (1 / 4 : ℂ) * hs⟩
    have hP : (!![l - d, 1; c, 0] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by simp [det_fin_two, h0]
    have hdet : (!![l, 1; 0, a + d - l] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
      have hA : (A : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).mp A.isUnit).ne_zero
      rw [det_fin_two, ← ha, ← hb, ← hc, ← hd] at hA
      have : (!![l, 1; 0, a + d - l] : Matrix (Fin 2) (Fin 2) ℂ).det = a * d - b * c := by
        rw [det_fin_two_of]
        linear_combination -hl
      rwa [this]
    set P := GeneralLinearGroup.mkOfDetNeZero _ hP with hPd
    set T := GeneralLinearGroup.mkOfDetNeZero _ hdet with hTd
    have key : A * P = P * T := by
      apply Units.ext
      change (A : Matrix (Fin 2) (Fin 2) ℂ) * !![l - d, 1; c, 0]
        = !![l - d, 1; c, 0] * !![l, 1; 0, a + d - l]
      rw [Matrix.eta_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ), ← ha, ← hb, ← hc, ← hd]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination -hl
      · ring
    refine ⟨P, ?_⟩
    rw [mul_assoc, key, inv_mul_cancel_left]
    change (!![l, 1; 0, a + d - l] : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    simp

/-- x.tech.fibres-are-cosets.15.solution: every complex `2 × 2` matrix, invertible or not,
is conjugate to an upper triangular one. -/
theorem triangularize (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℂ,
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ).val * M * g.val) 1 0 = 0 := by
  set a := M 0 0 with ha
  set b := M 0 1 with hb
  set c := M 1 0 with hc
  set d := M 1 1 with hd
  by_cases h0 : c = 0
  · exact ⟨1, by simpa using h0⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((a - d) ^ 2 + 4 * b * c) (n := 2) two_pos
  obtain ⟨l, hl⟩ : ∃ l : ℂ, l ^ 2 - (a + d) * l + (a * d - b * c) = 0 :=
    ⟨(a + d + s) / 2, by linear_combination (1 / 4 : ℂ) * hs⟩
  have hP : (!![l - d, 1; c, 0] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
    simp [Matrix.det_fin_two, h0]
  set P := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hP with hPd
  have key : M * P.val = P.val * !![l, 1; 0, a + d - l] := by
    change M * !![l - d, 1; c, 0] = !![l - d, 1; c, 0] * !![l, 1; 0, a + d - l]
    rw [Matrix.eta_fin_two M, ← ha, ← hb, ← hc, ← hd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -hl
    · ring
  refine ⟨P, ?_⟩
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  simp

/-- x.tech.fibres-are-cosets.15.solution -/
theorem conjugates_do_not_cover :
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G), H ≠ ⊤ →
      Nat.card (Set.range fun g : G => H.map (MulAut.conj g).toMonoidHom)
          = (normalizer (H : Set G)).index ∧
      (normalizer (H : Set G)).index ≤ H.index ∧ 2 ≤ H.index ∧
      Nat.card (⋃ g : G, (H.map (MulAut.conj g).toMonoidHom : Set G)) ≤ Nat.card G - H.index + 1 ∧
      Nat.card G - H.index + 1 ≤ Nat.card G - 1 ∧
      ∃ x : G, ∀ g : G, x ∉ H.map (MulAut.conj g).toMonoidHom) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℂ, ∃ g : GL (Fin 2) ℂ,
      ((g⁻¹ : GL (Fin 2) ℂ).val * M * g.val) 1 0 = 0) ∧
    (∃ U : Subgroup (GL (Fin 2) ℂ), (∀ A, A ∈ U ↔ (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) ∧ U ≠ ⊤ ∧
      ∀ A : GL (Fin 2) ℂ, ∃ g : GL (Fin 2) ℂ, A ∈ U.map (MulAut.conj g).toMonoidHom) :=
  ⟨fun _ _ _ H hH => not_union_of_conjugates H hH, triangularize, finiteness_needed⟩

section linear

set_option linter.unusedSectionVars false

open Matrix

variable (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] (F : Type*) [Field F] [Finite F]

/-- The quotient map `GLₙ → PGLₙ` by the centre. -/
abbrev proj : GL n F →* GL n F ⧸ center (GL n F) := QuotientGroup.mk' _

/-- `SLₙ` inside `GLₙ`. -/
abbrev SL : Subgroup (GL n F) := (SpecialLinearGroup.toGL : SpecialLinearGroup n F →* GL n F).range

lemma SL_eq_ker : SL n F = (GeneralLinearGroup.det : GL n F →* Fˣ).ker := by
  ext A
  constructor
  · rintro ⟨B, rfl⟩
    rw [MonoidHom.mem_ker]
    apply Units.ext
    exact B.2
  · intro h
    refine ⟨⟨(A : Matrix n n F), ?_⟩, ?_⟩
    · exact congrArg Units.val h
    · apply Units.ext; rfl

lemma det_scalar_unit (a : Fˣ) :
    GeneralLinearGroup.det (GeneralLinearGroup.scalar n a) = a ^ Fintype.card n := by
  apply Units.ext
  simp [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.scalar, Matrix.det_diagonal]

lemma map_det_center :
    (center (GL n F)).map (GeneralLinearGroup.det : GL n F →* Fˣ)
      = (powMonoidHom (Fintype.card n) : Fˣ →* Fˣ).range := by
  rw [GeneralLinearGroup.center_eq_range_scalar, MonoidHom.map_range]
  congr 1
  exact MonoidHom.ext fun a => det_scalar_unit n F a

lemma det_surj : Function.Surjective (GeneralLinearGroup.det : GL n F →* Fˣ) := by
  intro a
  obtain ⟨i⟩ := ‹Nonempty n›
  have h : (Matrix.diagonal (Function.update (1 : n → F) i a)).det = a := by
    rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
    simp
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ (h ▸ a.ne_zero), ?_⟩
  apply Units.ext
  exact h

lemma sup_center :
    SL n F ⊔ center (GL n F) = ((powMonoidHom (Fintype.card n) : Fˣ →* Fˣ).range).comap
      (GeneralLinearGroup.det : GL n F →* Fˣ) := by
  rw [← map_det_center, comap_map_eq, SL_eq_ker, sup_comm]

lemma comap_map_SL :
    ((SL n F).map (proj n F)).comap (proj n F) = SL n F ⊔ center (GL n F) := by
  rw [comap_map_eq, QuotientGroup.ker_mk']

/-- The index of the image of `SLₙ(F_q)` in `PGLₙ(F_q)`. -/
lemma index_image :
    ((SL n F).map (proj n F)).index = (Nat.card F - 1).gcd (Fintype.card n) := by
  rw [← index_comap_of_surjective (f := proj n F) _ (QuotientGroup.mk'_surjective _),
    comap_map_SL, sup_center, index_comap_of_surjective _ (det_surj n F),
    index_eq_card, ← Nat.card_units]
  have h1 := (powMonoidHom (Fintype.card n) : Fˣ →* Fˣ).ker.card_mul_index
  rw [index_ker] at h1
  have h2 := (powMonoidHom (Fintype.card n) : Fˣ →* Fˣ).range.card_mul_index
  rw [index_eq_card] at h2
  have h3 : Nat.card (Fˣ ⧸ (powMonoidHom (Fintype.card n) : Fˣ →* Fˣ).range)
      = Nat.card (powMonoidHom (Fintype.card n) : Fˣ →* Fˣ).ker := by
    have hpos : 0 < Nat.card (powMonoidHom (Fintype.card n) : Fˣ →* Fˣ).range := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [h2, Nat.mul_comm, h1]
  rw [h3, IsCyclic.card_powMonoidHom_ker]

lemma mem_image_iff (A : GL n F) :
    proj n F A ∈ (SL n F).map (proj n F)
      ↔ ∃ a : Fˣ, a ^ Fintype.card n = GeneralLinearGroup.det A := by
  rw [← mem_comap, comap_map_SL, sup_center]
  rfl

lemma nat_card_center : Nat.card (center (GL n F)) = Nat.card F - 1 := by
  rw [GeneralLinearGroup.center_eq_range_scalar, ← Nat.card_units]
  refine (Nat.card_congr (MonoidHom.ofInjective (f := GeneralLinearGroup.scalar n) ?_).toEquiv).symm
  intro a b h
  obtain ⟨i⟩ := ‹Nonempty n›
  have := congrArg (fun M : GL n F => (M : Matrix n n F) i i) h
  apply Units.ext
  simpa [GeneralLinearGroup.scalar] using this

end linear

section two

open Matrix

variable (p : ℕ) [Fact p.Prime]

lemma card_GL2 : Nat.card (GL (Fin 2) (ZMod p)) = p * (p - 1) * (p ^ 2 - 1) := by
  rw [card_GL_field, Fin.prod_univ_two]
  simp only [ZMod.card, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  have : p ^ 2 - p = p * (p - 1) := by rw [Nat.mul_sub_one, pow_two]
  rw [this, Nat.mul_comm]

lemma card_SL2 : Nat.card (SL (Fin 2) (ZMod p)) = p * (p ^ 2 - 1) := by
  have h1 : Nat.card (SL (Fin 2) (ZMod p)) = Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) :=
    (Nat.card_congr (MonoidHom.ofInjective
      SpecialLinearGroup.toGL_injective).toEquiv).symm
  have h2 := card_SL_mul_card_units (n := Fin 2) (R := ZMod p)
  rw [card_GL2, Nat.card_units, Nat.card_zmod] at h2
  have hp := (Fact.out : p.Prime).two_le
  rw [h1]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < p - 1 by omega)
  rw [h2]; ring

lemma card_PGL2 :
    Nat.card (GL (Fin 2) (ZMod p) ⧸ center (GL (Fin 2) (ZMod p))) = p * (p ^ 2 - 1) := by
  have h := card_eq_card_quotient_mul_card_subgroup (center (GL (Fin 2) (ZMod p)))
  rw [card_GL2, nat_card_center, Nat.card_zmod] at h
  have hp := (Fact.out : p.Prime).two_le
  apply Nat.eq_of_mul_eq_mul_right (show 0 < p - 1 by omega)
  rw [← h]; ring

lemma index2 : ((SL (Fin 2) (ZMod p)).map (proj (Fin 2) (ZMod p))).index = (p - 1).gcd 2 := by
  rw [index_image, Nat.card_zmod, Fintype.card_fin]

lemma gcd_odd (hp : p ≠ 2) : (p - 1).gcd 2 = 2 := by
  have h := (Fact.out : p.Prime).odd_of_ne_two hp
  obtain ⟨k, hk⟩ := h
  apply Nat.gcd_eq_right
  omega

lemma inter_eq (g : GL (Fin 2) (ZMod p)) :
    g ∈ SL (Fin 2) (ZMod p) ⊓ center (GL (Fin 2) (ZMod p)) ↔ g = 1 ∨ g = -1 := by
  rw [mem_inf, SL_eq_ker, MonoidHom.mem_ker, GeneralLinearGroup.center_eq_range_scalar]
  constructor
  · rintro ⟨h, a, rfl⟩
    rw [det_scalar_unit, Fintype.card_fin] at h
    have h' : (a : ZMod p) ^ 2 = 1 := by simpa using congrArg Units.val h
    rcases sq_eq_one_iff.mp h' with h1 | h1
    · left
      have : a = 1 := Units.ext h1
      rw [this, map_one]
    · right
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.scalar, h1]
  · rintro (rfl | rfl)
    · exact ⟨map_one _, one_mem _⟩
    · have : GeneralLinearGroup.scalar (Fin 2) (-1 : (ZMod p)ˣ) = -1 := by
        apply Units.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.scalar]
      refine ⟨?_, -1, this⟩
      rw [← this, det_scalar_unit, Fintype.card_fin, neg_one_sq]

/-- x.tech.fibres-are-cosets.16.solution -/
theorem image_of_SL2_in_PGL2 :
    -- orders, the kernel on SL₂ and the order of the image
    (∀ (p : ℕ) [Fact p.Prime],
      Nat.card (GL (Fin 2) (ZMod p)) = p * (p - 1) * (p ^ 2 - 1) ∧
      Nat.card (SL (Fin 2) (ZMod p)) = p * (p ^ 2 - 1) ∧
      Nat.card (center (GL (Fin 2) (ZMod p))) = p - 1 ∧
      Nat.card (GL (Fin 2) (ZMod p) ⧸ center (GL (Fin 2) (ZMod p))) = p * (p ^ 2 - 1) ∧
      (∀ g, g ∈ SL (Fin 2) (ZMod p) ⊓ center (GL (Fin 2) (ZMod p)) ↔ g = 1 ∨ g = -1) ∧
      (p = 2 → (-1 : GL (Fin 2) (ZMod p)) = 1) ∧
      (p ≠ 2 → (-1 : GL (Fin 2) (ZMod p)) ≠ 1) ∧
      -- (b)
      (p = 2 → ((SL (Fin 2) (ZMod p)).map (proj (Fin 2) (ZMod p))).index = 1) ∧
      (p ≠ 2 → ((SL (Fin 2) (ZMod p)).map (proj (Fin 2) (ZMod p))).index = 2) ∧
      -- (c)
      (∀ A : GL (Fin 2) (ZMod p),
        proj (Fin 2) (ZMod p) A ∈ (SL (Fin 2) (ZMod p)).map (proj (Fin 2) (ZMod p))
          ↔ IsSquare (GeneralLinearGroup.det A)) ∧
      (p ≠ 2 → Nat.card {x : (ZMod p)ˣ // IsSquare x} = (p - 1) / 2) ∧
      -- the image is PSL₂
      Nonempty (SpecialLinearGroup (Fin 2) (ZMod p) ⧸ center (SpecialLinearGroup (Fin 2) (ZMod p))
        ≃* (SL (Fin 2) (ZMod p)).map (proj (Fin 2) (ZMod p)))) ∧
    -- (a)
    (∀ p ∈ [(2, 6, 1), (3, 12, 2), (5, 60, 2), (11, 660, 2)], ∀ [Fact p.1.Prime],
      Nat.card ((SL (Fin 2) (ZMod p.1)).map (proj (Fin 2) (ZMod p.1))) = p.2.1 ∧
      ((SL (Fin 2) (ZMod p.1)).map (proj (Fin 2) (ZMod p.1))).index = p.2.2) ∧
    -- general finite field and dimension
    (∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (F : Type) [Field F] [Finite F],
      ((SL n F).map (proj n F)).index = (Nat.card F - 1).gcd (Fintype.card n) ∧
      Nat.card {a : Fˣ // a ^ Fintype.card n = 1} = (Nat.card F - 1).gcd (Fintype.card n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _
    have hneg : p ≠ 2 → (-1 : GL (Fin 2) (ZMod p)) ≠ 1 := by
      intro hp h
      have := congrArg (fun M : GL (Fin 2) (ZMod p) => (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0) h
      have h2 : ((2 : ℕ) : ZMod p) = 0 := by
        have h' : (-1 : ZMod p) = 1 := by simpa using this
        push_cast
        linear_combination -h'
      rw [ZMod.natCast_eq_zero_iff] at h2
      exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2)
    refine ⟨card_GL2 p, card_SL2 p, by rw [nat_card_center, Nat.card_zmod], card_PGL2 p,
      inter_eq p, ?_, hneg, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      apply Units.ext
      ext i j
      simp [CharTwo.neg_eq]
    · rintro rfl
      rw [index2]; rfl
    · intro hp
      rw [index2, gcd_odd p hp]
    · intro A
      rw [mem_image_iff, Fintype.card_fin, isSquare_iff_exists_sq]
      simp [eq_comm]
    · intro hp
      have h : Nat.card {x : (ZMod p)ˣ // IsSquare x}
          = Nat.card (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range := by
        refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
        rw [isSquare_iff_exists_sq, MonoidHom.mem_range]
        simp [eq_comm]
      rw [h, IsCyclic.card_powMonoidHom_range, Nat.card_units, Nat.card_zmod, gcd_odd p hp]
    · let f := (proj (Fin 2) (ZMod p)).comp
        (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) (ZMod p) →* _)
      have hk : f.ker = center (SpecialLinearGroup (Fin 2) (ZMod p)) := by
        ext g
        rw [MonoidHom.mem_ker, ← SpecialLinearGroup.toGL_mem_center_iff]
        exact QuotientGroup.eq_one_iff _
      have hr : f.range = (SL (Fin 2) (ZMod p)).map (proj (Fin 2) (ZMod p)) :=
        MonoidHom.range_comp _ _
      exact ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
        ((QuotientGroup.quotientKerEquivRange f).trans (MulEquiv.subgroupCongr hr))⟩
  · intro q hq _
    have key : ∀ (p k i : ℕ) [Fact p.Prime], (p - 1).gcd 2 = i → k * i = p * (p ^ 2 - 1) → 0 < i →
        Nat.card ((SL (Fin 2) (ZMod p)).map (proj (Fin 2) (ZMod p))) = k ∧
          ((SL (Fin 2) (ZMod p)).map (proj (Fin 2) (ZMod p))).index = i := by
      intro p k i _ hi hk hpos
      have h1 : ((SL (Fin 2) (ZMod p)).map (proj (Fin 2) (ZMod p))).index = i := by
        rw [index2, hi]
      refine ⟨?_, h1⟩
      have h2 := ((SL (Fin 2) (ZMod p)).map (proj (Fin 2) (ZMod p))).card_mul_index
      rw [h1, card_PGL2, ← hk] at h2
      exact Nat.eq_of_mul_eq_mul_right hpos h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact key _ _ _ (by decide) (by norm_num) (by norm_num)
  · intro n _ _ _ F _ _
    refine ⟨index_image n F, ?_⟩
    rw [← Nat.card_units, ← IsCyclic.card_powMonoidHom_ker]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)

end two

section lift

/-- The order of a preimage under a surjection onto `Q`. -/
lemma card_comap_surj {G Q : Type*} [Group G] [Group Q] [Finite G] (f : G →* Q)
    (hf : Function.Surjective f) (K : Subgroup Q) :
    Nat.card (K.comap f) = Nat.card f.ker * Nat.card K := by
  have h1 := (K.comap f).card_mul_index
  rw [index_comap_of_surjective _ hf] at h1
  have h2 := f.ker.card_mul_index
  rw [index_ker, MonoidHom.range_eq_top.mpr hf, card_top] at h2
  have : Finite Q := Finite.of_surjective f hf
  have h3 := K.card_mul_index
  have h0 : 0 < K.index := Nat.pos_of_ne_zero index_ne_zero_of_finite
  apply Nat.eq_of_mul_eq_mul_right h0
  rw [h1, ← h2, ← h3, Nat.mul_assoc]

open DihedralGroup in
/-- The subgroups of `D₄`, as sets. -/
def d4List : Finset (Finset (DihedralGroup 4)) :=
  { {1}, {1, r 2}, {1, sr 0}, {1, sr 1}, {1, sr 2}, {1, sr 3},
    {1, r 1, r 2, r 3}, {1, r 2, sr 0, sr 2}, {1, r 2, sr 1, sr 3}, Finset.univ }

open DihedralGroup in
/-- The normal ones. -/
def d4Normal : Finset (Finset (DihedralGroup 4)) :=
  { {1}, {1, r 2}, {1, r 1, r 2, r 3}, {1, r 2, sr 0, sr 2}, {1, r 2, sr 1, sr 3}, Finset.univ }

set_option maxRecDepth 100000 in
lemma d4_closed : ∀ S : Finset (DihedralGroup 4),
    (1 ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ↔ S ∈ d4List := by
  decide +kernel

lemma d4_normal : ∀ S ∈ d4List, ((∀ x ∈ S, ∀ g, g * x * g⁻¹ ∈ S) ↔ S ∈ d4Normal) := by
  decide +kernel

noncomputable def d4Equiv : Subgroup (DihedralGroup 4) ≃ {S // S ∈ d4List} := by
  classical
  refine
    { toFun := fun H => ⟨Finset.univ.filter (· ∈ H), ?_⟩
      invFun := fun S =>
        { carrier := {x | x ∈ S.1}
          one_mem' := ((d4_closed S.1).mpr S.2).1
          mul_mem' := fun ha hb => ((d4_closed S.1).mpr S.2).2 _ ha _ hb
          inv_mem' := fun {x} hx => ?_ }
      left_inv := fun H => by ext; simp
      right_inv := fun S => by
        apply Subtype.ext
        ext
        simp }
  · refine (d4_closed _).mp ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨H.one_mem, fun a ha b hb => H.mul_mem ha hb⟩
  · have hpow : ∀ n : ℕ, x ^ n ∈ S.1 := by
      intro n
      induction n with
      | zero => simpa using ((d4_closed S.1).mpr S.2).1
      | succ n ih =>
        rw [pow_succ]
        exact ((d4_closed S.1).mpr S.2).2 _ ih _ hx
    have : x⁻¹ = x ^ (orderOf x - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_one_add_one (orderOf_pos x).ne', pow_orderOf_eq_one]
    change x⁻¹ ∈ S.1
    rw [this]
    exact hpow _

lemma d4Equiv_mem (H : Subgroup (DihedralGroup 4)) (x : DihedralGroup 4) :
    x ∈ (d4Equiv H).1 ↔ x ∈ H := by
  classical
  simp [d4Equiv]

lemma d4Equiv_card (H : Subgroup (DihedralGroup 4)) : Nat.card H = (d4Equiv H).1.card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => (d4Equiv_mem H x).symm)

lemma d4_is_normal (H : Subgroup (DihedralGroup 4)) : H.Normal ↔ (d4Equiv H).1 ∈ d4Normal := by
  rw [← d4_normal _ (d4Equiv H).2]
  simp only [d4Equiv_mem]
  exact ⟨fun h x hx g => h.conj_mem x hx g, fun h => ⟨fun x hx g => h x hx g⟩⟩

lemma d4_count (P : Subgroup (DihedralGroup 4) → Prop) (Q : Finset (DihedralGroup 4) → Prop)
    [DecidablePred Q] (h : ∀ H, P H ↔ Q (d4Equiv H).1) :
    Nat.card {H // P H} = (d4List.filter Q).card := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr ((d4Equiv.subtypeEquiv (q := fun S => Q S.1) h).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
      (Equiv.subtypeEquivRight fun S => by rw [Finset.mem_filter])))

open DihedralGroup in
/-- x.tech.lift-from-a-quotient.01.solution -/
theorem subgroups_above_N :
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal], Nat.card N = 5 →
      Nonempty (G ⧸ N ≃* DihedralGroup 4) →
      Nat.card {H : Subgroup G // N ≤ H} = 10 ∧
      Nat.card {H : Subgroup G // N ≤ H ∧ Nat.card H = 5} = 1 ∧
      Nat.card {H : Subgroup G // N ≤ H ∧ Nat.card H = 10} = 5 ∧
      Nat.card {H : Subgroup G // N ≤ H ∧ Nat.card H = 20} = 3 ∧
      Nat.card {H : Subgroup G // N ≤ H ∧ Nat.card H = 40} = 1 ∧
      Nat.card {H : Subgroup G // N ≤ H ∧ H.Normal} = 6) ∧
    -- the subgroups of D₄ and the normal ones
    (∀ H : Subgroup (DihedralGroup 4), ∃ S ∈ d4List, (H : Set (DihedralGroup 4)) = S) ∧
    (∀ S ∈ d4List, ∃ H : Subgroup (DihedralGroup 4), (H : Set (DihedralGroup 4)) = S ∧
      (H.Normal ↔ S ∈ d4Normal)) ∧
    d4List.card = 10 ∧ d4Normal.card = 6 ∧
    (r 1 * sr 0 * (r 1)⁻¹ : DihedralGroup 4) = sr 2 ∧ sr 2 ∉ zpowers (sr 0 : DihedralGroup 4) ∧
    center (DihedralGroup 4) = zpowers (r 2) ∧
    -- the example
    (∃ N : Subgroup (Multiplicative (ZMod 5) × DihedralGroup 4), ∃ _ : N.Normal,
      N = (⊤ : Subgroup (Multiplicative (ZMod 5))).prod ⊥ ∧ Nat.card N = 5 ∧
      Nonempty ((Multiplicative (ZMod 5) × DihedralGroup 4) ⧸ N ≃* DihedralGroup 4)) := by
  have hco : ∀ H : Subgroup (DihedralGroup 4), ∃ S ∈ d4List, (H : Set (DihedralGroup 4)) = S :=
    fun H => ⟨_, (d4Equiv H).2, by ext x; simp [d4Equiv_mem]⟩
  refine ⟨?_, hco, ?_, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro G _ _ N _ hN ⟨e⟩
    set f : G →* DihedralGroup 4 := e.toMonoidHom.comp (QuotientGroup.mk' N) with hf
    have hs : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective N)
    have hk : f.ker = N := by
      ext x
      simp [hf, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
    let E : Subgroup (DihedralGroup 4) ≃ {H : Subgroup G // N ≤ H} :=
      { toFun := fun K => ⟨K.comap f, hk ▸ ker_le_comap f K⟩
        invFun := fun H => H.1.map f
        left_inv := fun K => map_comap_eq_self_of_surjective hs K
        right_inv := fun H => Subtype.ext (comap_map_eq_self (hk.symm ▸ H.2)) }
    have tr : ∀ (R : Subgroup G → Prop) (P : Subgroup (DihedralGroup 4) → Prop),
        (∀ K, P K ↔ R (K.comap f)) →
        Nat.card {H : Subgroup G // N ≤ H ∧ R H} = Nat.card {K // P K} := by
      intro R P h
      exact (Nat.card_congr ((E.subtypeEquiv (q := fun H => R H.1) h).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter (fun H => N ≤ H) R))).symm
    have ho : ∀ m, Nat.card {H : Subgroup G // N ≤ H ∧ Nat.card H = 5 * m}
        = (d4List.filter (fun S => S.card = m)).card := by
      intro m
      rw [tr (fun H => Nat.card H = 5 * m) (fun K => Nat.card K = m), d4_count _ (fun S => S.card = m)]
      · intro K
        rw [d4Equiv_card]
      · intro K
        rw [card_comap_surj f hs, hk, hN]
        omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← Nat.card_congr E, Nat.card_congr d4Equiv, Nat.card_eq_finsetCard]
      decide
    · rw [ho 1]; decide
    · rw [ho 2]; decide
    · rw [ho 4]; decide
    · rw [ho 8]; decide
    · rw [tr (fun H => H.Normal) (fun K => K.Normal),
        d4_count _ (fun S => S ∈ d4Normal) d4_is_normal]
      · decide
      · intro K
        constructor
        · intro h; exact h.comap f
        · intro h
          have := h.map f hs
          rwa [map_comap_eq_self_of_surjective hs] at this
  · intro S hS
    refine ⟨d4Equiv.symm ⟨S, hS⟩, ?_, ?_⟩
    · ext x
      rw [SetLike.mem_coe, ← d4Equiv_mem, Equiv.apply_symm_apply, Finset.mem_coe]
    · rw [d4_is_normal, Equiv.apply_symm_apply]
  · rw [mem_zpowers_iff_mem_range_orderOf]
    have : orderOf (sr 0 : DihedralGroup 4) = 2 := orderOf_sr 0
    rw [this]
    decide
  · ext x
    rw [mem_center_iff, mem_zpowers_iff_mem_range_orderOf]
    have : orderOf (r 2 : DihedralGroup 4) = 2 := orderOf_eq_prime (by decide) (by decide)
    rw [this]
    revert x
    decide
  · let f := MonoidHom.snd (Multiplicative (ZMod 5)) (DihedralGroup 4)
    have hk : f.ker = (⊤ : Subgroup (Multiplicative (ZMod 5))).prod ⊥ := by
      ext x
      simp [f, MonoidHom.mem_ker, Subgroup.mem_prod]
    refine ⟨f.ker, inferInstance, hk, ?_,
      ⟨QuotientGroup.quotientKerEquivOfSurjective f Prod.snd_surjective⟩⟩
    have h := card_comap_surj f Prod.snd_surjective ⊤
    rw [comap_top, card_top, card_top, Nat.card_prod, DihedralGroup.nat_card] at h
    have h5 : Nat.card (Multiplicative (ZMod 5)) = 5 := by
      rw [Nat.card_eq_fintype_card]; rfl
    rw [h5] at h
    omega

/-- The three non-identity elements of the Klein group in `S₄`. -/
def vee (i : Fin 3) : Equiv.Perm (Fin 4) :=
  ![Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.swap 1 3 * Equiv.swap 0 2,
    Equiv.swap 2 3 * Equiv.swap 0 1] i

def act3 (σ : Equiv.Perm (Fin 4)) (i : Fin 3) : Fin 3 :=
  Fin.ofNat 3 ((σ * vee i * σ⁻¹) 3).val

instance : MulAction (Equiv.Perm (Fin 4)) (Fin 3) where
  smul := act3
  one_smul := by
    change ∀ i, act3 1 i = i
    decide
  mul_smul := by
    change ∀ σ τ i, act3 (σ * τ) i = act3 σ (act3 τ i)
    decide +kernel

def toS3 : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3) := MulAction.toPermHom _ _

lemma toS3_surj : Function.Surjective toS3 := by
  unfold Function.Surjective
  decide +kernel

lemma card_ker_toS3 : Nat.card toS3.ker = 4 := by
  have : ∀ σ : Equiv.Perm (Fin 4), σ ∈ toS3.ker ↔ σ ∈ ({1, vee 0, vee 1, vee 2} : Finset _) := by
    simp only [MonoidHom.mem_ker]
    decide +kernel
  rw [Nat.card_congr (Equiv.subtypeEquivRight this), Nat.card_eq_finsetCard]
  decide

def c3 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

lemma s4_part :
    (∃ N : Subgroup (Equiv.Perm (Fin 4)), ∃ _ : N.Normal, Nat.card N = 4 ∧
      (∀ x, x ∈ N ↔ x = 1 ∨ x = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
        x = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ x = Equiv.swap 0 3 * Equiv.swap 1 2) ∧
      Nonempty (Equiv.Perm (Fin 4) ⧸ N ≃* Equiv.Perm (Fin 3))) ∧
    Nat.card (Sylow 3 (Equiv.Perm (Fin 4))) = 4 ∧
    normalizer (zpowers c3 : Set (Equiv.Perm (Fin 4)))
      = MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4) ∧
    Nonempty (MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4) ≃* Equiv.Perm (Fin 3)) := by
  have horder : orderOf c3 = 3 := orderOf_eq_prime (by decide) (by decide)
  have hmem : ∀ x, x ∈ zpowers c3 ↔ x ∈ ({1, c3, c3 ^ 2} : Finset _) := by
    intro x
    rw [mem_zpowers_iff_mem_range_orderOf, horder]
    have : (Finset.range 3).image (c3 ^ ·) = {1, c3, c3 ^ 2} := by decide
    rw [this]
  have hnz : normalizer (zpowers c3 : Set (Equiv.Perm (Fin 4)))
      = MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4) := by
    ext σ
    rw [mem_normalizer_iff, MulAction.mem_stabilizer_iff]
    simp only [SetLike.mem_coe, hmem, Equiv.Perm.smul_def]
    revert σ
    decide +kernel
  have hstab : Nat.card (MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)) = 6 := by
    have : ∀ σ : Equiv.Perm (Fin 4), σ ∈ MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4) ↔
        σ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin 4) => τ 3 = 3) := by
      intro σ; simp
    rw [Nat.card_congr (Equiv.subtypeEquivRight this), Nat.card_eq_finsetCard]
    decide
  have h24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have v4 : ∀ x, x ∈ toS3.ker ↔ x = 1 ∨ x = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
      x = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ x = Equiv.swap 0 3 * Equiv.swap 1 2 := by
    simp only [MonoidHom.mem_ker]
    decide +kernel
  refine ⟨⟨toS3.ker, inferInstance, card_ker_toS3, v4,
    ⟨QuotientGroup.quotientKerEquivOfSurjective toS3 toS3_surj⟩⟩, ?_, hnz, ?_⟩
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hf : (Nat.card (Equiv.Perm (Fin 4))).factorization 3 = 1 := by
      rw [h24, show 24 = 3 * 8 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
        Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_three,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    let P : Sylow 3 (Equiv.Perm (Fin 4)) :=
      Sylow.ofCard (zpowers c3) (by rw [hf, Nat.card_zpowers, horder, pow_one])
    rw [Sylow.card_eq_index_normalizer P]
    change (normalizer (zpowers c3 : Set (Equiv.Perm (Fin 4)))).index = 4
    have h := (MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)).card_mul_index
    rw [hstab, h24, ← hnz] at h
    omega
  · let f := toS3.comp (MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)).subtype
    have hinj : ∀ σ : Equiv.Perm (Fin 4), σ 3 = 3 → toS3 σ = 1 → σ = 1 := by
      decide +kernel
    have hsur : ∀ τ : Equiv.Perm (Fin 3), ∃ σ : Equiv.Perm (Fin 4), σ 3 = 3 ∧ toS3 σ = τ := by
      decide +kernel
    refine ⟨MulEquiv.ofBijective f ⟨?_, ?_⟩⟩
    · rw [injective_iff_map_eq_one]
      intro x hx
      exact Subtype.ext (hinj x.1 x.2 hx)
    · intro τ
      obtain ⟨σ, h1, h2⟩ := hsur τ
      exact ⟨⟨σ, h1⟩, h2⟩

lemma order24 (G : Type*) [Group G] [Finite G] (hG : Nat.card G = 24) :
    ∀ P : Sylow 3 G, Nat.card P = 3 ∧
      (Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4) ∧
      (Nat.card (Sylow 3 G) = 4 → Nat.card (normalizer (P : Set G)) = 6) ∧
      (Nat.card (Sylow 3 G) = 1 → ∃ t : G, orderOf t = 2 ∧
        ∃ H : Subgroup G, (H : Set G) = (P : Set G) * (zpowers t : Set G) ∧ Nat.card H = 6) := by
  intro P
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf : (Nat.card G).factorization 3 = 1 := by
    rw [hG, show 24 = 3 * 8 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  have hP : Nat.card P = 3 := by rw [P.card_eq_multiplicity, hf, pow_one]
  have hidx : (P : Subgroup G).index = 8 := by
    have h := (P : Subgroup G).card_mul_index
    change Nat.card P * _ = _ at h
    rw [hP, hG] at h
    omega
  have hn : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 := by
    have h1 : Nat.card (Sylow 3 G) ∣ 8 := hidx ▸ P.card_dvd_index
    have h2 := card_sylow_modEq_one 3 G
    have h3 := Nat.le_of_dvd (by norm_num) h1
    unfold Nat.ModEq at h2
    interval_cases h : Nat.card (Sylow 3 G) <;> omega
  refine ⟨hP, hn, ?_, ?_⟩
  · intro h4
    have h := (normalizer (P : Set G)).card_mul_index
    rw [← Sylow.card_eq_index_normalizer P, h4, hG] at h
    omega
  · intro h1
    have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp h1).1
    have hnorm : (P : Subgroup G).Normal := P.normal_of_subsingleton
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; norm_num)
    have hz : Nat.card (zpowers t) = 2 := by rw [Nat.card_zpowers, ht]
    refine ⟨t, ht, (P : Subgroup G) ⊔ zpowers t, normal_mul _ _, ?_⟩
    have hco : Nat.Coprime (Nat.card (P : Subgroup G)) (Nat.card (zpowers t)) := by
      change Nat.Coprime (Nat.card P) _
      rw [hP, hz]; decide
    have hbot : (P : Subgroup G) ⊓ zpowers t = ⊥ :=
      eq_bot_of_card_eq _ (Nat.eq_one_of_dvd_coprimes hco (card_dvd_of_le inf_le_left)
        (card_dvd_of_le inf_le_right))
    have h2 : Nat.card ((P : Subgroup G) ⊔ zpowers t : Subgroup G)
        = Nat.card (P : Subgroup G) * Nat.card (zpowers t) := by
      have hinj : Function.Injective (fun x : ↥(P : Subgroup G) × ↥(zpowers t) =>
          (⟨x.1.1 * x.2.1, mul_mem_sup x.1.2 x.2.2⟩ : ((P : Subgroup G) ⊔ zpowers t : Subgroup G))) :=
        fun a b h => Subgroup.mul_injective_of_disjoint (disjoint_iff.mpr hbot) (Subtype.ext_iff.mp h)
      have hsur : Function.Surjective (fun x : ↥(P : Subgroup G) × ↥(zpowers t) =>
          (⟨x.1.1 * x.2.1, mul_mem_sup x.1.2 x.2.2⟩ : ((P : Subgroup G) ⊔ zpowers t : Subgroup G))) := by
        rintro ⟨g, hg⟩
        rw [← SetLike.mem_coe, normal_mul] at hg
        obtain ⟨a, ha, b, hb, rfl⟩ := hg
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
      rw [← Nat.card_prod]
      exact (Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsur⟩)).symm
    rw [h2, hz]
    change Nat.card P * 2 = 6
    rw [hP]

/-- x.tech.lift-from-a-quotient.02.solution -/
theorem subgroup_of_order_six :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 24 → ∃ H : Subgroup G, Nat.card H = 6) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 24 → ∀ P : Sylow 3 G, Nat.card P = 3 ∧
      (Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4) ∧
      (Nat.card (Sylow 3 G) = 4 → Nat.card (normalizer (P : Set G)) = 6) ∧
      (Nat.card (Sylow 3 G) = 1 → ∃ t : G, orderOf t = 2 ∧
        ∃ H : Subgroup G, (H : Set G) = (P : Set G) * (zpowers t : Set G) ∧ Nat.card H = 6)) ∧
    -- the orders of the subgroups containing N
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal], Nat.card N = 4 →
      Nonempty (G ⧸ N ≃* Equiv.Perm (Fin 3)) →
      ∀ m, (∃ H : Subgroup G, N ≤ H ∧ Nat.card H = m) ↔ m ∈ ({4, 8, 12, 24} : Finset ℕ)) ∧
    -- the example S₄
    ((∃ N : Subgroup (Equiv.Perm (Fin 4)), ∃ _ : N.Normal, Nat.card N = 4 ∧
      (∀ x, x ∈ N ↔ x = 1 ∨ x = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
        x = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ x = Equiv.swap 0 3 * Equiv.swap 1 2) ∧
      Nonempty (Equiv.Perm (Fin 4) ⧸ N ≃* Equiv.Perm (Fin 3))) ∧
    Nat.card (Sylow 3 (Equiv.Perm (Fin 4))) = 4 ∧
    normalizer (zpowers c3 : Set (Equiv.Perm (Fin 4)))
      = MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4) ∧
    Nonempty (MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4) ≃* Equiv.Perm (Fin 3))) := by
  refine ⟨?_, fun G _ _ hG => order24 G hG, ?_, s4_part⟩
  · intro G _ _ hG
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨P⟩ : Nonempty (Sylow 3 G) := inferInstance
    obtain ⟨-, hn, h4, h1⟩ := order24 G hG P
    rcases hn with h | h
    · obtain ⟨-, -, H, -, hH⟩ := h1 h
      exact ⟨H, hH⟩
    · exact ⟨_, h4 h⟩
  · intro G _ _ N _ hN ⟨e⟩ m
    set f : G →* Equiv.Perm (Fin 3) := e.toMonoidHom.comp (QuotientGroup.mk' N) with hf
    have hs : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective N)
    have hk : f.ker = N := by
      ext x
      simp [hf, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
    have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]; rfl
    constructor
    · rintro ⟨H, hle, rfl⟩
      have h := card_comap_surj f hs (H.map f)
      rw [comap_map_eq_self (hk.symm ▸ hle), hk, hN] at h
      have hd : Nat.card (H.map f) ∣ 6 := h6 ▸ card_subgroup_dvd_card _
      have key := Nat.mem_divisors.mpr ⟨hd, (by norm_num : (6 : ℕ) ≠ 0)⟩
      rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at key
      simp only [Finset.mem_insert, Finset.mem_singleton] at key
      rw [h]
      rcases key with k | k | k | k <;> rw [k] <;> decide
    · intro hm
      have hK : ∀ d ∈ ({1, 2, 3, 6} : Finset ℕ), ∃ K : Subgroup (Equiv.Perm (Fin 3)),
          Nat.card K = d := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        rcases hd with rfl | rfl | rfl | rfl
        · exact ⟨⊥, card_bot⟩
        · refine ⟨zpowers (Equiv.swap 0 1), ?_⟩
          rw [Nat.card_zpowers]
          exact orderOf_eq_prime (by decide) (by decide)
        · refine ⟨zpowers (Equiv.swap 0 1 * Equiv.swap 1 2), ?_⟩
          rw [Nat.card_zpowers]
          exact orderOf_eq_prime (by decide) (by decide)
        · exact ⟨⊤, by rw [card_top, h6]⟩
      have hm' : ∃ d ∈ ({1, 2, 3, 6} : Finset ℕ), m = 4 * d := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        exacts [⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨3, by decide, rfl⟩,
          ⟨6, by decide, rfl⟩]
      obtain ⟨d, hd, rfl⟩ := hm'
      obtain ⟨K, hK'⟩ := hK d hd
      exact ⟨K.comap f, hk ▸ ker_le_comap f K, by rw [card_comap_surj f hs, hk, hN, hK']⟩

/-- x.tech.lift-from-a-quotient.03.solution -/
theorem missing_step :
    (∀ (G : Type*) [CommGroup G] [Finite G] (H K : Subgroup G), H ≤ K → ∀ d, 0 < d →
      d ∣ H.relIndex K →
      ∃ Lb : Subgroup (K ⧸ H.subgroupOf K), Nat.card Lb = d ∧
        ∃ L : Subgroup G, L = (Lb.comap (QuotientGroup.mk' (H.subgroupOf K))).map K.subtype ∧
          H ≤ L ∧ L ≤ K ∧ H.relIndex L = d) ∧
    -- the example C₄ × C₆
    (∃ H L : AddSubgroup (ZMod 4 × ZMod 6),
      H = AddSubgroup.zmultiples (2, 0) ∧ L = AddSubgroup.closure {(1, 0), (0, 3)} ∧
      Nat.card H = 2 ∧ Nat.card (ZMod 4 × ZMod 6) = 24 ∧ H ≤ L ∧ Nat.card L = 8 ∧
      H.relIndex L = 4) := by
  refine ⟨?_, ?_⟩
  · intro G _ _ H K hHK d _ hd
    obtain ⟨Lb, hLb⟩ := Arche.Lessons.CertFour.AbFinite.ConverseLagrange.by_quotient
      (K ⧸ H.subgroupOf K) d (by rwa [← index_eq_card])
    set f := QuotientGroup.mk' (H.subgroupOf K) with hf
    set L' := Lb.comap f with hL'
    have hle : H.subgroupOf K ≤ L' := by
      have := ker_le_comap f Lb
      rwa [hf, QuotientGroup.ker_mk'] at this
    refine ⟨Lb, hLb, _, rfl, ?_, map_subtype_le _, ?_⟩
    · intro x hx
      exact ⟨⟨x, hHK hx⟩, hle hx, rfl⟩
    · have h1 : H.relIndex (L'.map K.subtype) = (H.subgroupOf K).relIndex L' := by
        have := relIndex_comap H K.subtype L'
        exact this.symm
      rw [h1]
      have h2 := card_comap_surj f (QuotientGroup.mk'_surjective _) Lb
      rw [QuotientGroup.ker_mk', ← hL', hLb] at h2
      have h3 := ((H.subgroupOf K).subgroupOf L').card_mul_index
      have h4 : Nat.card ((H.subgroupOf K).subgroupOf L') = Nat.card (H.subgroupOf K) :=
        Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv
      rw [h4, h2] at h3
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h3
  · have hHm : ∀ x : ZMod 4 × ZMod 6, x ∈ AddSubgroup.zmultiples ((2, 0) : ZMod 4 × ZMod 6)
        ↔ x = 0 ∨ x = (2, 0) := by
      intro x
      have ho : addOrderOf ((2, 0) : ZMod 4 × ZMod 6) = 2 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact addOrderOf_eq_prime (by decide) (by decide)
      rw [mem_zmultiples_iff_mem_range_addOrderOf, ho]
      have : (Finset.range 2).image (fun n => n • ((2, 0) : ZMod 4 × ZMod 6)) = {0, (2, 0)} := by
        decide
      rw [this]
      simp
    have hLm : ∀ x : ZMod 4 × ZMod 6,
        x ∈ AddSubgroup.closure ({(1, 0), (0, 3)} : Set (ZMod 4 × ZMod 6))
          ↔ x.2 = 0 ∨ x.2 = 3 := by
      intro x
      constructor
      · intro hx
        induction hx using AddSubgroup.closure_induction with
        | mem y hy =>
          rcases hy with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        | zero => exact Or.inl rfl
        | add a b _ _ ha hb =>
          rw [Prod.snd_add]
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide
        | neg a _ ha =>
          rw [Prod.snd_neg]
          rcases ha with ha | ha <;> rw [ha] <;> decide
      · intro hx
        have h1 : ∀ y : ZMod 4 × ZMod 6, y.2 = 0 ∨ y.2 = 3 →
            y = y.1.val • (1, 0) + (if y.2 = 0 then 0 else 1 : ℕ) • (0, 3) := by
          decide
        rw [h1 x hx]
        exact add_mem (nsmul_mem (AddSubgroup.subset_closure (by simp)) _)
          (nsmul_mem (AddSubgroup.subset_closure (by simp)) _)
    have hH2 : Nat.card (AddSubgroup.zmultiples ((2, 0) : ZMod 4 × ZMod 6)) = 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [Nat.card_zmultiples]
      exact addOrderOf_eq_prime (by decide) (by decide)
    have hL8 : Nat.card (AddSubgroup.closure ({(1, 0), (0, 3)} : Set (ZMod 4 × ZMod 6))) = 8 := by
      have : ∀ x, x ∈ AddSubgroup.closure ({(1, 0), (0, 3)} : Set (ZMod 4 × ZMod 6)) ↔
          x ∈ Finset.univ.filter (fun y : ZMod 4 × ZMod 6 => y.2 = 0 ∨ y.2 = 3) := by
        intro x; rw [hLm]; simp
      rw [Nat.card_congr (Equiv.subtypeEquivRight this), Nat.card_eq_finsetCard]
      decide
    have hle : AddSubgroup.zmultiples ((2, 0) : ZMod 4 × ZMod 6)
        ≤ AddSubgroup.closure {(1, 0), (0, 3)} := by
      intro x hx
      rw [hLm]
      rcases (hHm x).mp hx with rfl | rfl <;> exact Or.inl rfl
    refine ⟨_, _, rfl, rfl, hH2, by simp, hle, hL8, ?_⟩
    have h := AddSubgroup.relIndex_mul_relIndex ⊥ _ _ bot_le hle
    rw [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left, hH2, hL8] at h
    omega

/-- x.tech.lift-from-a-quotient.04.solution -/
theorem orders_in_a_coset :
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal], Nat.card N = 4 →
      ∀ g : G, orderOf (g : G ⧸ N) = 3 →
        (orderOf g = 3 ∨ orderOf g = 6 ∨ orderOf g = 12) ∧
        ((g ^ 4 : G) : G ⧸ N) = g ∧ orderOf (g ^ 4) = 3 ∧
        N ≤ (zpowers (g : G ⧸ N)).comap (QuotientGroup.mk' N) ∧
        Nat.card ((zpowers (g : G ⧸ N)).comap (QuotientGroup.mk' N)) = 12) ∧
    (∃ N : AddSubgroup (ZMod 12), N = AddSubgroup.zmultiples 3 ∧
      (N : Set (ZMod 12)) = {0, 3, 6, 9} ∧ Nat.card N = 4 ∧ Nat.card (ZMod 12 ⧸ N) = 3 ∧
      addOrderOf (4 : ZMod 12) = 3 ∧ addOrderOf (10 : ZMod 12) = 6 ∧
      addOrderOf (1 : ZMod 12) = 12 ∧
      (∀ x ∈ ({4, 10, 1} : Finset (ZMod 12)), x ∉ N ∧ addOrderOf (x : ZMod 12 ⧸ N) = 3) ∧
      4 • (1 : ZMod 12) = 4) := by
  refine ⟨?_, ?_⟩
  · intro G _ _ N _ hN g hg
    have h3 : g ^ 3 ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hg, pow_orderOf_eq_one]
    have h12 : (g ^ 3) ^ 4 = 1 := by
      have := pow_card_eq_one' (G := N) (x := ⟨_, h3⟩)
      rw [hN] at this
      exact congrArg Subtype.val this
    have hd3 : 3 ∣ orderOf g := hg ▸ orderOf_map_dvd (QuotientGroup.mk' N) g
    have hd12 : orderOf g ∣ 12 := orderOf_dvd_of_pow_eq_one (by rw [← h12, ← pow_mul])
    have h4 : ((g ^ 4 : G) : G ⧸ N) = g := by
      rw [QuotientGroup.mk_pow, pow_succ, ← hg, pow_orderOf_eq_one, one_mul]
    refine ⟨?_, h4, ?_, ?_, ?_⟩
    · have := Nat.le_of_dvd (by norm_num) hd12
      have h0 := orderOf_pos g
      interval_cases h : orderOf g <;> omega
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      refine orderOf_eq_prime ?_ ?_
      · rw [← h12, ← pow_mul, ← pow_mul]
      · intro h
        rw [h, QuotientGroup.mk_one] at h4
        rw [← h4, orderOf_one] at hg
        omega
    · have := ker_le_comap (QuotientGroup.mk' N) (zpowers (g : G ⧸ N))
      rwa [QuotientGroup.ker_mk'] at this
    · rw [card_comap_surj _ (QuotientGroup.mk'_surjective N), QuotientGroup.ker_mk', hN,
        Nat.card_zpowers, hg]
  · have h3 : addOrderOf (3 : ZMod 12) = 4 := by
      rw [addOrderOf_eq_iff (by norm_num)]
      decide
    have hm : ∀ x : ZMod 12, x ∈ AddSubgroup.zmultiples (3 : ZMod 12)
        ↔ x ∈ ({0, 3, 6, 9} : Finset (ZMod 12)) := by
      intro x
      rw [mem_zmultiples_iff_mem_range_addOrderOf, h3]
      have : (Finset.range 4).image (fun n => n • (3 : ZMod 12)) = {0, 3, 6, 9} := by decide
      rw [this]
    have hc : Nat.card (AddSubgroup.zmultiples (3 : ZMod 12)) = 4 := by
      rw [Nat.card_zmultiples, h3]
    refine ⟨_, rfl, ?_, hc, ?_, ?_, ?_, ?_, ?_, by decide⟩
    · ext x
      rw [SetLike.mem_coe, hm]
      simp
    · have h := (AddSubgroup.zmultiples (3 : ZMod 12)).card_mul_index
      rw [hc, Nat.card_zmod, AddSubgroup.index_eq_card] at h
      omega
    · rw [addOrderOf_eq_iff (by norm_num)]; decide
    · rw [addOrderOf_eq_iff (by norm_num)]; decide
    · exact ZMod.addOrderOf_one 12
    · intro x hx
      have key : ∀ x ∈ ({4, 10, 1} : Finset (ZMod 12)),
          x ∉ ({0, 3, 6, 9} : Finset (ZMod 12)) ∧ 3 • x ∈ ({0, 3, 6, 9} : Finset (ZMod 12)) := by
        decide
      obtain ⟨k1, k2⟩ := key x hx
      refine ⟨fun h => k1 ((hm x).mp h), ?_⟩
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      refine addOrderOf_eq_prime ?_ ?_
      · rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, hm]
        exact k2
      · rw [Ne, QuotientAddGroup.eq_zero_iff, hm]
        exact k1

lemma clt56 (G : Type*) [Group G] [Finite G] (hG : Nat.card G = 56) (S : Sylow 7 G)
    [(S : Subgroup G).Normal] (d : ℕ) (hd : d ∣ 56) : ∃ H : Subgroup G, Nat.card H = d := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf : (Nat.card G).factorization 7 = 1 := by
    rw [hG, show 56 = 7 * 8 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self (by norm_num),
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  set N : Subgroup G := (S : Subgroup G) with hNdef
  have hN : Nat.card N = 7 := by
    change Nat.card S = 7
    rw [S.card_eq_multiplicity, hf, pow_one]
  have hQ : Nat.card (G ⧸ N) = 8 := by
    have h := card_eq_card_quotient_mul_card_subgroup N
    rw [hG, hN] at h
    omega
  have key : d ∈ Nat.divisors 56 := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
  have hdiv : Nat.divisors 56 = {1, 2, 4, 8, 7, 14, 28, 56} := by decide
  rw [hdiv] at key
  have two : ∀ k ≤ 3, ∃ H : Subgroup G, Nat.card H = 2 ^ k := fun k hk =>
    Sylow.exists_subgroup_card_pow_prime 2
      (hG ▸ (pow_dvd_pow 2 hk).trans ⟨7, rfl⟩)
  have sev : ∀ k ≤ 3, ∃ H : Subgroup G, Nat.card H = 7 * 2 ^ k := by
    intro k hk
    obtain ⟨X, hX⟩ := Sylow.exists_subgroup_card_pow_prime (G := G ⧸ N) 2 (n := k)
      (hQ ▸ pow_dvd_pow 2 hk)
    refine ⟨X.comap (QuotientGroup.mk' N), ?_⟩
    rw [card_comap_surj _ (QuotientGroup.mk'_surjective N), QuotientGroup.ker_mk', hN, hX]
  simp only [Finset.mem_insert, Finset.mem_singleton] at key
  rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two 0 (by norm_num)
  · exact two 1 (by norm_num)
  · exact two 2 (by norm_num)
  · exact two 3 (by norm_num)
  · exact sev 0 (by norm_num)
  · exact sev 1 (by norm_num)
  · exact sev 2 (by norm_num)
  · exact sev 3 (by norm_num)

section affine

variable (F : Type*) [Field F]

/-- `a` acts on the translations by multiplication. -/
def scale : Fˣ →* MulAut (Multiplicative F) where
  toFun a := AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv F a)
  map_one' := by
    refine MulEquiv.ext fun x => Multiplicative.toAdd.injective ?_
    change (1 : Fˣ) • x.toAdd = x.toAdd
    rw [one_smul]
  map_mul' a b := by
    refine MulEquiv.ext fun x => Multiplicative.toAdd.injective ?_
    change (a * b) • x.toAdd = a • b • x.toAdd
    rw [mul_smul]

/-- The group of maps `v ↦ a v + b`. -/
abbrev Aff := Multiplicative F ⋊[scale F] Fˣ

lemma aff_group [Finite F] (h8 : Nat.card F = 8) :
    Nat.card (Aff F) = 56 ∧ (∀ x : Aff F, orderOf x = 7 ↔ x.right ≠ 1) ∧
      Nat.card {x : Aff F // orderOf x = 7} = 48 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hu : Nat.card Fˣ = 7 := by rw [Nat.card_units, h8]
  have hm : Nat.card (Multiplicative F) = 8 := h8
  have hord : ∀ x : Aff F, orderOf x = 7 ↔ x.right ≠ 1 := by
    intro x
    constructor
    · intro hx h1
      have hxl : x = SemidirectProduct.inl x.left := by
        ext
        · rfl
        · simpa using h1
      have : orderOf x ∣ 8 := by
        rw [hxl, orderOf_injective _ SemidirectProduct.inl_injective, ← hm]
        exact orderOf_dvd_natCard _
      rw [hx] at this
      omega
    · intro ha
      set a := x.right with had
      have ha1 : (1 : F) - (a : F) ≠ 0 := by
        rw [sub_ne_zero]
        intro h
        exact ha (Units.ext h.symm)
      set c : Multiplicative F := Multiplicative.ofAdd (x.left.toAdd * (1 - (a : F))⁻¹) with hc
      have hconj : x = SemidirectProduct.inl c * SemidirectProduct.inr a
          * (SemidirectProduct.inl c)⁻¹ := by
        rw [← map_inv]
        ext
        · apply Multiplicative.toAdd.injective
          simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
            SemidirectProduct.left_inl, SemidirectProduct.right_inl,
            SemidirectProduct.left_inr, SemidirectProduct.right_inr, map_one, mul_one, one_mul]
          change x.left.toAdd = c.toAdd + (a : F) * (-c.toAdd)
          rw [hc, toAdd_ofAdd]
          field_simp
          ring
        · simp [had]
      have horda : orderOf a = 7 := orderOf_eq_prime (hu ▸ pow_card_eq_one') ha
      rw [hconj, ← MulAut.conj_apply, MulEquiv.orderOf_eq,
        orderOf_injective _ SemidirectProduct.inr_injective, horda]
  refine ⟨by rw [SemidirectProduct.card, hm, hu], hord, ?_⟩
  have e : {x : Aff F // orderOf x = 7} ≃ Multiplicative F × {a : Fˣ // a ≠ 1} :=
    { toFun := fun x => (x.1.left, ⟨x.1.right, (hord x.1).mp x.2⟩)
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, (hord _).mpr y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h6 : Nat.card {a : Fˣ // a ≠ 1} = 6 := by
    classical
    have := Fintype.ofFinite Fˣ
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card, hu,
      Fintype.card_subtype_eq]
  rw [Nat.card_congr e, Nat.card_prod, hm, h6]

end affine

lemma aff_bad (F : Type*) [Field F] [Finite F] (h8 : Nat.card F = 8) :
    Nat.card (Sylow 7 (Aff F)) = 8 ∧
      (∀ P : Sylow 7 (Aff F), Nat.card P = 7 ∧ normalizer (P : Set (Aff F)) = P) ∧
      (¬ ∃ H : Subgroup (Aff F), Nat.card H = 28) ∧
      (¬ ∃ H : Subgroup (Aff F), Nat.card H = 14) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hG, -, h48⟩ := aff_group F h8
  have : Finite (Aff F) := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  have hf : (Nat.card (Aff F)).factorization 7 = 1 := by
    rw [hG, show 56 = 7 * 8 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self (by norm_num),
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  have hP : ∀ P : Sylow 7 (Aff F), Nat.card P = 7 := fun P => by
    rw [P.card_eq_multiplicity, hf, pow_one]
  have hidx : ∀ P : Sylow 7 (Aff F), (P : Subgroup (Aff F)).index = 8 := by
    intro P
    have h := (P : Subgroup (Aff F)).card_mul_index
    change Nat.card P * _ = _ at h
    rw [hP, hG] at h
    omega
  have h8s : Nat.card (Sylow 7 (Aff F)) = 8 := by
    obtain ⟨P⟩ : Nonempty (Sylow 7 (Aff F)) := inferInstance
    have h1 : Nat.card (Sylow 7 (Aff F)) ∣ 8 := hidx P ▸ P.card_dvd_index
    have h2 := card_sylow_modEq_one 7 (Aff F)
    have h3 := Nat.le_of_dvd (by norm_num) h1
    have hne : Nat.card (Sylow 7 (Aff F)) ≠ 1 := by
      intro h
      have : Subsingleton (Sylow 7 (Aff F)) := (Nat.card_eq_one_iff_unique.mp h).1
      have hall : ∀ x : Aff F, orderOf x = 7 → x ∈ (P : Subgroup (Aff F)) := by
        intro x hx
        have hp : IsPGroup 7 (zpowers x) :=
          IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
        obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
        rw [Subsingleton.elim P Q]
        exact hQ (mem_zpowers x)
      have : Nat.card {x : Aff F // orderOf x = 7} ≤ Nat.card (P : Subgroup (Aff F)) :=
        Nat.card_le_card_of_injective (fun x => ⟨x.1, hall x.1 x.2⟩)
          (fun a b hab => Subtype.ext (Subtype.ext_iff.mp hab :))
      change _ ≤ Nat.card P at this
      rw [h48, hP] at this
      omega
    unfold Nat.ModEq at h2
    interval_cases h : Nat.card (Sylow 7 (Aff F)) <;> omega
  have hnorm : ∀ P : Sylow 7 (Aff F), normalizer (P : Set (Aff F)) = P := by
    intro P
    have h := (normalizer (P : Set (Aff F))).card_mul_index
    rw [← Sylow.card_eq_index_normalizer P, h8s, hG] at h
    refine (eq_of_le_of_card_ge le_normalizer ?_).symm
    change _ ≤ Nat.card P
    rw [hP]
    exact le_of_eq (Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 8) h)
  refine ⟨h8s, fun P => ⟨hP P, hnorm P⟩, ?_, ?_⟩
  · rintro ⟨H, hH⟩
    have hi : H.index = 2 := by
      have h := H.card_mul_index
      rw [hH, hG] at h
      omega
    have hall : ∀ x : Aff F, orderOf x = 7 → x ∈ H := by
      intro x hx
      have h7 : x ^ 7 = 1 := hx ▸ pow_orderOf_eq_one x
      have : (x ^ 4) ^ 2 = x := by
        rw [← pow_mul, pow_succ, h7, one_mul]
      exact this ▸ sq_mem_of_index_two hi _
    have : Nat.card {x : Aff F // orderOf x = 7} ≤ Nat.card H :=
      Nat.card_le_card_of_injective (fun x => ⟨x.1, hall x.1 x.2⟩)
        (fun a b hab => Subtype.ext (Subtype.ext_iff.mp hab :))
    rw [h48, hH] at this
    omega
  · rintro ⟨Q, hQ⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := Q) 7 (by rw [hQ]; norm_num)
    have hy' : orderOf (y : Aff F) = 7 := by rw [Subgroup.orderOf_coe, hy]
    let P : Sylow 7 (Aff F) := Sylow.ofCard (zpowers (y : Aff F))
      (by rw [hf, Nat.card_zpowers, hy', pow_one])
    have hle : (P : Subgroup (Aff F)) ≤ Q := by
      change zpowers (y : Aff F) ≤ Q
      rw [zpowers_le]
      exact y.2
    have hi : ((P : Subgroup (Aff F)).subgroupOf Q).index = 2 := by
      have h := ((P : Subgroup (Aff F)).subgroupOf Q).card_mul_index
      have h' : Nat.card ((P : Subgroup (Aff F)).subgroupOf Q) = 7 :=
        (Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv).trans (hP P)
      rw [h', hQ] at h
      omega
    have hn : ((P : Subgroup (Aff F)).subgroupOf Q).Normal := normal_of_index_eq_two hi
    have hQN : Q ≤ normalizer (P : Set (Aff F)) :=
      (normal_subgroupOf_iff_le_normalizer hle).mp hn
    have := card_le_of_le (hQN.trans (hnorm P).le)
    change _ ≤ Nat.card P at this
    rw [hQ, hP] at this
    omega

/-- x.tech.lift-from-a-quotient.05.solution -/
theorem every_divisor_of_56 :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 56 → ∀ (S : Sylow 7 G)
      [(S : Subgroup G).Normal], ∀ d, d ∣ 56 → ∃ H : Subgroup G, Nat.card H = d) ∧
    -- the hypothesis cannot be dropped
    (∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = 8 ∧
      Nat.card (Aff F) = 56 ∧ Nat.card {x : Aff F // orderOf x = 7} = 48 ∧
      Nat.card (Sylow 7 (Aff F)) = 8 ∧
      (∀ P : Sylow 7 (Aff F), Nat.card P = 7 ∧ normalizer (P : Set (Aff F)) = P) ∧
      (¬ ∃ H : Subgroup (Aff F), Nat.card H = 28) ∧
      (¬ ∃ H : Subgroup (Aff F), Nat.card H = 14)) := by
  refine ⟨fun G _ _ hG S _ d hd => clt56 G hG S d hd, ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h8 : Nat.card (GaloisField 2 3) = 8 := GaloisField.card 2 3 (by norm_num)
  obtain ⟨hG, -, h48⟩ := aff_group (GaloisField 2 3) h8
  exact ⟨GaloisField 2 3, inferInstance, inferInstance, h8, hG, h48, aff_bad _ h8⟩

end lift

end Arche.Lessons.Sol.L8.B75
