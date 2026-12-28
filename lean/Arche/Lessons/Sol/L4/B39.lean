import Mathlib
import Arche.Lessons.Astra.LinearTransvections1.Perfect
import Arche.Lessons.Astra.LinearTransvections1.Conjugate
import Arche.Lessons.CertFour.LinEuclidean.HeisenbergGroup
import Arche.Lessons.Linear.SylowOfSL2

/-! Certificates for the solutions of the exercises on transvections (10-17) and on
unitriangular and Heisenberg groups (01-04). -/

namespace Arche.Lessons.Sol.L4.B39

open Matrix
open scoped MatrixGroups commutatorElement
open Matrix.SpecialLinearGroup (toGL)
open Arche.Lessons.Astra.LinearTransvections1
open Arche.Lessons.Astra.LinearTransvections1.Relations (E)
open Arche.Lessons.Astra.LinearTransvections1.Conjugate (IsTrans)

universe u

lemma h01 : (0 : Fin 2) ≠ 1 := by decide
lemma h10 : (1 : Fin 2) ≠ 0 := by decide

/-! ### Transvections 10 -/

/-- x.grp.linear.transvections.10.solution -/
theorem t10 :
    (∀ (F : Type u) [Field F], (∃ s : Finset F, 3 < s.card) → ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1) ∧
    (∀ (F : Type u) [Field F] (a : F) (ha : a ≠ 0), a ^ 2 ≠ 1 →
      let D : SL(2,F) := ⟨!![a, 0; 0, a⁻¹], by rw [det_fin_two_of]; field_simp; ring⟩
      (∀ x : F, D * E (h01) x * D⁻¹ = E h01 (a ^ 2 * x) ∧
        ⁅D, E (h01) x⁆ = E h01 ((a ^ 2 - 1) * x) ∧
        ⁅D, E (h10) x⁆ = E h10 (((a ^ 2)⁻¹ - 1) * x)) ∧
      a ^ 2 - 1 ≠ 0 ∧ (a ^ 2)⁻¹ - 1 ≠ 0 ∧
      (∀ c : F, ⁅D, E (h01) (c / (a ^ 2 - 1))⁆ = E h01 c ∧
        ⁅D, E (h10) (c / ((a ^ 2)⁻¹ - 1))⁆ = E h10 c)) ∧
    (∀ (F : Type u) [Field F], (∃ s : Finset F, 3 < s.card) → commutator SL(2,F) = ⊤) ∧
    (∀ (F : Type u) [Field F], Nat.card F = 2 ∨ Nat.card F = 3 →
      (∀ a : F, a ≠ 0 → a ^ 2 = 1) ∧
      (∀ (D : SL(2,F)), D.val 0 1 = 0 → D.val 1 0 = 0 → ∀ x : F,
        Commute D (E (h01) x)) ∧
      commutator SL(2,F) ≠ ⊤) := by
  have big : ∀ (F : Type u) [Field F], (∃ s : Finset F, 3 < s.card) → ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
    intro F _ ⟨s, hs⟩
    classical
    have : ¬ s ⊆ {0, 1, -1} := fun h => by
      have := (Finset.card_le_card h).trans Finset.card_le_three; omega
    obtain ⟨a, _, ha⟩ := Finset.not_subset.mp this
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha.1, fun e => (sq_eq_one_iff.mp e).elim ha.2.1 ha.2.2⟩
  have step : ∀ (F : Type u) [Field F] (a : F) (ha : a ≠ 0), a ^ 2 ≠ 1 →
      let D : SL(2,F) := ⟨!![a, 0; 0, a⁻¹], by rw [det_fin_two_of]; field_simp; ring⟩
      (∀ x : F, D * E (h01) x * D⁻¹ = E h01 (a ^ 2 * x) ∧
        ⁅D, E (h01) x⁆ = E h01 ((a ^ 2 - 1) * x) ∧
        ⁅D, E (h10) x⁆ = E h10 (((a ^ 2)⁻¹ - 1) * x)) ∧
      a ^ 2 - 1 ≠ 0 ∧ (a ^ 2)⁻¹ - 1 ≠ 0 ∧
      (∀ c : F, ⁅D, E (h01) (c / (a ^ 2 - 1))⁆ = E h01 c ∧
        ⁅D, E (h10) (c / ((a ^ 2)⁻¹ - 1))⁆ = E h10 c) := by
    intro F _ a ha h2 D
    have h1 : a ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr h2
    have h3 : (a ^ 2)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using h2)
    have hd : (toGL D).val = diagonal ![a, a⁻¹] := by
      change !![a, 0; 0, a⁻¹] = _
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have e01 : ![a, a⁻¹] 0 * (![a, a⁻¹] 1)⁻¹ = a ^ 2 := by simp [pow_two]
    have e10 : ![a, a⁻¹] 1 * (![a, a⁻¹] 0)⁻¹ = (a ^ 2)⁻¹ := by simp [pow_two, mul_inv]
    have key : ∀ x : F, D * E (h01) x * D⁻¹ = E h01 (a ^ 2 * x) ∧
        ⁅D, E (h01) x⁆ = E h01 ((a ^ 2 - 1) * x) ∧
        ⁅D, E (h10) x⁆ = E h10 (((a ^ 2)⁻¹ - 1) * x) := by
      intro x
      refine ⟨?_, ?_, ?_⟩
      · apply SpecialLinearGroup.toGL_injective
        rw [map_mul, map_mul, map_inv, Relations.diag (toGL D) _ hd, e01]
      · apply SpecialLinearGroup.toGL_injective
        rw [map_commutatorElement, Relations.diagComm (toGL D) _ hd, e01]
      · apply SpecialLinearGroup.toGL_injective
        rw [map_commutatorElement, Relations.diagComm (toGL D) _ hd, e10]
    refine ⟨key, h1, h3, fun c => ⟨?_, ?_⟩⟩
    · rw [(key _).2.1, mul_div_cancel₀ _ h1]
    · rw [(key _).2.2, mul_div_cancel₀ _ h3]
  refine ⟨big, step, ?_, ?_⟩
  · intro F _ h
    refine (Perfect.certificate 1 F).1 (Or.inr ?_)
    obtain ⟨s, hs⟩ := h
    constructor <;> intro hc <;>
    · have : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
      have := Fintype.ofFinite F
      have := s.card_le_univ
      rw [Nat.card_eq_fintype_card] at hc
      omega
  · intro F _ h
    have : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
    have := Fintype.ofFinite F
    have sq : ∀ a : F, a ≠ 0 → a ^ 2 = 1 := by
      intro a ha
      have := FiniteField.pow_card_sub_one_eq_one a ha
      rw [← Nat.card_eq_fintype_card] at this
      rcases h with h | h <;> rw [h] at this
      · have e : a = 1 := by simpa using this
        simp [e]
      · simpa using this
    refine ⟨sq, ?_, ?_⟩
    · intro D h01 h10 x
      have hdet : D.val 0 0 * D.val 1 1 = 1 := by
        have := D.2; rw [det_fin_two, h01, h10] at this; simpa using this
      have h00 : D.val 0 0 ≠ 0 := fun e => by simp [e] at hdet
      have h11 : D.val 1 1 = D.val 0 0 := by
        calc D.val 1 1 = D.val 0 0 ^ 2 * D.val 1 1 := by rw [sq _ h00, one_mul]
          _ = D.val 0 0 * (D.val 0 0 * D.val 1 1) := by ring
          _ = D.val 0 0 := by rw [hdet, mul_one]
      have hs : D.val = scalar (Fin 2) (D.val 0 0) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h11]
      apply Subtype.ext
      change D.val * (E _ x).val = (E _ x).val * D.val
      rw [hs]
      exact (scalar_commute _ (fun _ => Commute.all _ _) _)
    · intro htop
      rcases h with h | h
      · have := ((Perfect.certificate 1 F).2.2.1 h).1
        rw [htop, Subgroup.index_top] at this; omega
      · have := (Perfect.certificate 1 F).2.2.2 h
        rw [htop, Subgroup.index_top] at this; omega

/-! ### Transvections 11 -/

section T11
variable {K : Type*} [Field K]

lemma det_surj : Function.Surjective (GeneralLinearGroup.det : GL (Fin 2) K →* Kˣ) := by
  intro d
  refine ⟨GeneralLinearGroup.mkOfDetNeZero !![(d : K), 0; 0, 1] (by simp [det_fin_two_of]), ?_⟩
  apply Units.ext
  change det !![(d : K), 0; 0, 1] = d
  simp [det_fin_two_of]

lemma homs_cyclic (G : Type*) [CommGroup G] [IsCyclic G] [Finite G] (m : ℕ) [NeZero m] :
    Nat.card (G →* Multiplicative (ZMod m)) = Nat.gcd m (Nat.card G) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have horder : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  have e : (G →* Multiplicative (ZMod m)) ≃
      (powMonoidHom (Nat.card G) : Multiplicative (ZMod m) →* _).ker :=
    { toFun := fun f => ⟨f g, by
        rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow, pow_card_eq_one', map_one]⟩
      invFun := fun y => monoidHomOfForallMemZpowers hg (g' := y.1) (by
        rw [horder]; exact orderOf_dvd_of_pow_eq_one y.2)
      left_inv := fun f => by
        apply (MonoidHom.eq_iff_eq_on_generator hg _ _).mpr
        exact monoidHomOfForallMemZpowers_apply_gen hg _
      right_inv := fun y => Subtype.ext (monoidHomOfForallMemZpowers_apply_gen hg _) }
  rw [Nat.card_congr e, IsCyclic.card_powMonoidHom_ker, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

lemma homs_gl (h : Nat.card K ≠ 2) (A : Type*) [CommGroup A] :
    Nat.card (GL (Fin 2) K →* A) = Nat.card (Kˣ →* A) := by
  have hc := (Perfect.certificate 1 K).2.1 (Or.inr h)
  refine (Nat.card_congr (Equiv.ofBijective (fun ψ : Kˣ →* A => ψ.comp GeneralLinearGroup.det)
    ⟨fun a b e => (MonoidHom.cancel_right det_surj).mp e, fun φ => ?_⟩)).symm
  have hker : (GeneralLinearGroup.det : GL (Fin 2) K →* Kˣ).ker ≤ φ.ker := by
    rw [← SpecialLinearGroup.range_toGL_eq_ker_det, ← hc]
    exact Group.Abelianization.commutator_le_ker _
  refine ⟨(GeneralLinearGroup.det.liftOfSurjective det_surj) ⟨φ, hker⟩, ?_⟩
  exact MonoidHom.liftOfRightInverse_comp _ _ _ ⟨φ, hker⟩

lemma homs_count (h : Nat.card K ≠ 2) [Finite K] (m : ℕ) [NeZero m] :
    Nat.card (GL (Fin 2) K →* Multiplicative (ZMod m)) = Nat.gcd m (Nat.card K - 1) := by
  rw [homs_gl h, homs_cyclic, Nat.card_units]

end T11

lemma card_subgroups_cyclic (G : Type*) [CommGroup G] [IsCyclic G] [Finite G] :
    Nat.card (Subgroup G) = (Nat.card G).divisors.card := by
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have cardker : ∀ d, d ∣ Nat.card G → Nat.card (powMonoidHom d : G →* G).ker = d := by
    intro d hd
    rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right hd]
  have eqker : ∀ H : Subgroup G, H = (powMonoidHom (Nat.card H) : G →* G).ker := by
    intro H
    apply Subgroup.eq_of_le_of_card_ge
    · intro x hx
      rw [MonoidHom.mem_ker, powMonoidHom_apply]
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : H)))
    · rw [cardker _ (Subgroup.card_subgroup_dvd_card H)]
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective
    (fun H : Subgroup G => (⟨Nat.card H, Nat.mem_divisors.mpr
      ⟨Subgroup.card_subgroup_dvd_card H, hn⟩⟩ : (Nat.card G).divisors)) ⟨?_, ?_⟩)
  · intro H K h
    have h' : Nat.card H = Nat.card K := congrArg Subtype.val h
    rw [eqker H, eqker K, h']
  · rintro ⟨d, hd⟩
    exact ⟨(powMonoidHom d : G →* G).ker, Subtype.ext (cardker d (Nat.mem_divisors.mp hd).1)⟩

lemma card_between {K : Type*} [Field K] [Finite K] :
    Nat.card {H : Subgroup (GL (Fin 2) K) // (toGL : SL(2,K) →* GL (Fin 2) K).range ≤ H} =
      (Nat.card K - 1).divisors.card := by
  have hs : Function.Surjective (GeneralLinearGroup.det : GL (Fin 2) K →* Kˣ) := det_surj
  rw [← Nat.card_units, ← card_subgroups_cyclic, SpecialLinearGroup.range_toGL_eq_ker_det]
  refine Nat.card_congr
    { toFun := fun H => H.1.map GeneralLinearGroup.det
      invFun := fun H => ⟨H.comap GeneralLinearGroup.det, MonoidHom.ker_le_comap _ H⟩
      left_inv := fun H => Subtype.ext (Subgroup.comap_map_eq_self H.2)
      right_inv := fun H => Subgroup.map_comap_eq_self_of_surjective hs H }

/-- x.grp.linear.transvections.11.solution -/
theorem t11 :
    Nat.card (GL (Fin 2) (ZMod 7) →* Multiplicative (ZMod 4)) = 2 ∧
    (∀ (K : Type*) [Field K], Nat.card K = 4 →
      Nat.card (GL (Fin 2) K →* Multiplicative (ZMod 6)) = 3) ∧
    Nat.card (GaloisField 2 2) = 4 ∧
    Nat.card (GL (Fin 2) (ZMod 3) →* Multiplicative (ZMod 6)) = 2 ∧
    Nat.card (GL (Fin 2) (ZMod 2) →* Multiplicative (ZMod 4)) = 2 ∧
    Nat.card (commutator (GL (Fin 2) (ZMod 2))) = 3 ∧
    (commutator (GL (Fin 2) (ZMod 2))).index = 2 ∧
    Nat.card {H : Subgroup (GL (Fin 2) (ZMod 7)) //
      (toGL : SL(2,ZMod 7) →* GL (Fin 2) (ZMod 7)).range ≤ H} = 4 ∧
    Nat.card {H : Subgroup (GL (Fin 3) (ZMod 2)) //
      (toGL : SL(3,ZMod 2) →* GL (Fin 3) (ZMod 2)).range ≤ H} = 1 ∧
    (List.map (fun k => (3 : ZMod 7) ^ k) [1, 2, 3, 4, 5, 6] = [3, 2, 6, 4, 5, 1]) ∧
    (∀ φ : GL (Fin 2) (ZMod 2) →* Multiplicative (ZMod 4), φ ≠ 1 → Nat.card φ.ker = 3) ∧
    (toGL : SL(3,ZMod 2) →* GL (Fin 3) (ZMod 2)).range = ⊤ := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have c7 : Nat.card (ZMod 7) = 7 := Nat.card_zmod 7
  have c3 : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  have c2 : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have bij : Function.Bijective (toGL : SL(2,ZMod 2) →* GL (Fin 2) (ZMod 2)) := by
    refine ⟨SpecialLinearGroup.toGL_injective, fun g => ?_⟩
    have : g.val.det = 1 := by
      have h0 : g.val.det ≠ 0 := by
        have := (GeneralLinearGroup.det g).ne_zero
        simpa using this
      revert h0; generalize g.val.det = d; revert d; decide
    exact ⟨⟨g.val, this⟩, Units.ext rfl⟩
  let e := MulEquiv.ofBijective _ bij
  have hcard : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
    rw [Matrix.card_GL_field, ZMod.card]; rfl
  have hidx : (commutator (GL (Fin 2) (ZMod 2))).index = 2 := by
    have h := ((Perfect.certificate 1 (ZMod 2)).2.2.1 c2).1
    have m : (commutator SL(2,ZMod 2)).map e.toMonoidHom = commutator (GL (Fin 2) (ZMod 2)) := by
      have t : (⊤ : Subgroup SL(2,ZMod 2)).map e.toMonoidHom = ⊤ :=
        Subgroup.map_top_of_surjective e.toMonoidHom e.surjective
      rw [commutator_def, Subgroup.map_commutator, t]; rfl
    rw [← m]; exact (Subgroup.index_map_equiv _ e).trans h
  have hder : Nat.card (commutator (GL (Fin 2) (ZMod 2))) = 3 := by
    have := (commutator (GL (Fin 2) (ZMod 2))).card_mul_index
    rw [hidx, hcard] at this; omega
  have kerc : ∀ φ : GL (Fin 2) (ZMod 2) →* Multiplicative (ZMod 4), φ ≠ 1 →
      Nat.card φ.ker = 3 := by
    intro φ hφ
    have le : commutator (GL (Fin 2) (ZMod 2)) ≤ φ.ker := Group.Abelianization.commutator_le_ker _
    have d := Subgroup.index_dvd_of_le le
    rw [hidx] at d
    have ne : φ.ker.index ≠ 1 := fun h =>
      hφ (MonoidHom.ker_eq_top_iff.mp (Subgroup.index_eq_one.mp h))
    have two : φ.ker.index = 2 := ((Nat.dvd_prime Nat.prime_two).mp d).resolve_left ne
    have := φ.ker.card_mul_index
    rw [two, hcard] at this; omega
  have hs : (toGL : SL(3,ZMod 2) →* GL (Fin 3) (ZMod 2)).range = ⊤ := by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det, eq_top_iff]
    intro g _
    exact Subsingleton.elim (α := (ZMod 2)ˣ) _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, hder, hidx, ?_, ?_, by decide, kerc, hs⟩
  · rw [homs_count (by omega), c7]; rfl
  · intro K _ hK
    have : Finite K := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card K)).2
    rw [homs_count (by omega), hK]; rfl
  · rw [GaloisField.card 2 2 (by omega)]; rfl
  · rw [homs_count (by omega), c3]; rfl
  · have q : Nat.card (Group.Abelianization (GL (Fin 2) (ZMod 2))) = 2 := hidx
    have : IsCyclic (Group.Abelianization (GL (Fin 2) (ZMod 2))) := isCyclic_of_prime_card q
    have : Finite (Group.Abelianization (GL (Fin 2) (ZMod 2))) :=
      (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (Group.Abelianization (GL (Fin 2) (ZMod 2))))).2
    rw [Nat.card_congr (Group.Abelianization.lift (G := GL (Fin 2) (ZMod 2))
      (A := Multiplicative (ZMod 4))), homs_cyclic, q]
    rfl
  · rw [card_between, c7]; decide
  · rw [hs, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext ((top_le_iff.mp a.2).trans (top_le_iff.mp b.2).symm)⟩,
      ⟨⊤, le_rfl⟩⟩

/-! ### Transvections 12 -/

/-- x.grp.linear.transvections.12.solution -/
theorem t12 :
    (∀ (n : ℕ), 1 ≤ n → ∀ (F : Type*) [Field F], ¬ (n = 2 ∧ Nat.card F = 2) →
      ∀ (A : Type*) [CommGroup A] (φ : GL (Fin n) F →* A),
        ∃! ψ : Fˣ →* A, φ = ψ.comp GeneralLinearGroup.det) ∧
    (∀ g : GL (Fin 2) (ZMod 2), GeneralLinearGroup.det g = 1) ∧
    ∃ φ : GL (Fin 2) (ZMod 2) →* Multiplicative (ZMod 2),
      φ ≠ 1 ∧ ∀ ψ : (ZMod 2)ˣ →* Multiplicative (ZMod 2), φ ≠ ψ.comp GeneralLinearGroup.det := by
  have triv : ∀ g : GL (Fin 2) (ZMod 2), GeneralLinearGroup.det g = 1 :=
    fun g => Subsingleton.elim (α := (ZMod 2)ˣ) _ _
  refine ⟨?_, triv, ?_⟩
  · intro n hn F _ h A _ φ
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hs : Function.Surjective (GeneralLinearGroup.det : GL (Fin (m+1)) F →* Fˣ) := by
      intro d
      have hdet : (diagonal (Function.update (fun _ : Fin (m+1) => (1:F)) 0 (d:F))).det = d := by
        rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]; simp
      refine ⟨GeneralLinearGroup.mkOfDetNeZero _ (hdet ▸ d.ne_zero), Units.ext ?_⟩
      exact hdet
    have hc := (Perfect.certificate m F).2.1 (by
      by_cases h2 : m + 1 = 2
      · exact Or.inr fun e => h ⟨h2, e⟩
      · exact Or.inl h2)
    have hker : (GeneralLinearGroup.det : GL (Fin (m+1)) F →* Fˣ).ker ≤ φ.ker := by
      rw [← SpecialLinearGroup.range_toGL_eq_ker_det, ← hc]
      exact Group.Abelianization.commutator_le_ker _
    have he : φ = ((GeneralLinearGroup.det.liftOfSurjective hs) ⟨φ, hker⟩).comp
        GeneralLinearGroup.det :=
      (MonoidHom.liftOfRightInverse_comp _ _ _ ⟨φ, hker⟩).symm
    exact ⟨_, he, fun ψ hψ => (MonoidHom.cancel_right hs).mp (hψ.symm.trans he)⟩
  · have h := t11.{0}.2.2.2.2.2.2.1
    have q : Nat.card (Group.Abelianization (GL (Fin 2) (ZMod 2))) = 2 := h
    have : IsCyclic (Group.Abelianization (GL (Fin 2) (ZMod 2))) := isCyclic_of_prime_card q
    let e : Group.Abelianization (GL (Fin 2) (ZMod 2)) ≃* Multiplicative (ZMod 2) :=
      mulEquivOfPrimeCardEq (p := 2) q (by simp)
    let φ := e.toMonoidHom.comp Group.Abelianization.of
    have hne : φ ≠ 1 := by
      intro h1
      have : ∀ x : Multiplicative (ZMod 2), x = 1 := by
        intro x
        obtain ⟨y, rfl⟩ := e.surjective x
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
        exact DFunLike.congr_fun h1 g
      exact absurd (this (Multiplicative.ofAdd 1)) (by decide)
    refine ⟨φ, hne, fun ψ hψ => hne ?_⟩
    rw [hψ]
    ext g
    simp [triv g]

/-! ### Transvections 13 -/

section T13
variable {F : Type*} [Field F]

lemma closure_trans (n : ℕ) :
    Subgroup.closure {A : SL(n+1,F) | IsTrans A} = ⊤ := by
  have h := (Generate.byDimension n F).2
  have e : Generate.allT (Fin (n+1)) F = {A : SL(n+1,F) | IsTrans A} := by
    ext g
    constructor
    · rintro ⟨u, f, hu, hf, hfu, h⟩
      exact ⟨u, f, hf, hu, hfu, h⟩
    · rintro ⟨u, f, hf, hu, hfu, h⟩
      exact ⟨u, f, hu, hf, hfu, h⟩
  rwa [e] at h

lemma part_a (n : ℕ) (N : Subgroup (GL (Fin (n+2)) F)) [N.Normal] (t : SL(n+2,F))
    (ht : IsTrans t) (hN : toGL t ∈ N) : (toGL : SL(n+2,F) →* GL (Fin (n+2)) F).range ≤ N := by
  have h : Subgroup.closure {A : SL(n+2,F) | IsTrans A} ≤ N.comap toGL := by
    rw [Subgroup.closure_le]
    intro s hs
    have c := ((Conjugate.conjugacy F).1 0 1 (by simp [Fin.ext_iff]) t s ht hs).2.1
    obtain ⟨g, hg⟩ := isConj_iff.mp c
    change toGL s ∈ N
    rw [← hg]
    exact ‹N.Normal›.conj_mem _ hN g
  rw [closure_trans (n+1)] at h
  rintro _ ⟨x, rfl⟩
  exact h (Subgroup.mem_top x)

lemma part_b (n : ℕ) (N : Subgroup SL(n+3,F)) [N.Normal] (t : SL(n+3,F))
    (ht : IsTrans t) (hN : t ∈ N) : N = ⊤ := by
  rw [eq_top_iff, ← closure_trans (n+2), Subgroup.closure_le]
  intro s hs
  have c := ((Conjugate.conjugacy F).1 0 1 (by simp [Fin.ext_iff]) t s ht hs).2.2 (by omega)
  obtain ⟨g, hg⟩ := isConj_iff.mp c
  rw [← hg]
  exact ‹N.Normal›.conj_mem _ hN g

lemma part_c [Finite F] (N : Subgroup SL(2,F)) [N.Normal] (t : SL(2,F))
    (ht : IsTrans t) (hN : t ∈ N) : N = ⊤ := by
  obtain ⟨c, hc⟩ := (Conjugate.conjugacy F).2.1 t ht
  have hT : Conjugate.T c ∈ N := by
    obtain ⟨g, hg⟩ := isConj_iff.mp hc.symm
    rw [← hg]
    exact ‹N.Normal›.conj_mem _ hN g
  have eT : Conjugate.T c = E h01 (c:F) := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Conjugate.T, E, SpecialLinearGroup.transvection, Matrix.transvection, single]
  have sq : ∀ a : F, E h01 (a ^ 2 * c) ∈ N := by
    intro a
    by_cases ha : a = 0
    · subst ha
      have z : E h01 (0:F) = 1 := SpecialLinearGroup.transvection_coeff_zero h01
      simp [z]
    let D : SL(2,F) := ⟨!![a, 0; 0, a⁻¹], by rw [det_fin_two_of]; field_simp; ring⟩
    have : D * E h01 (c:F) * D⁻¹ = E h01 (a ^ 2 * c) := by
      apply SpecialLinearGroup.toGL_injective
      have hd : (toGL D).val = diagonal ![a, a⁻¹] := by
        change !![a, 0; 0, a⁻¹] = _
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [map_mul, map_mul, map_inv, Relations.diag (toGL D) _ hd]
      simp [pow_two]
    rw [← this, ← eT]
    exact ‹N.Normal›.conj_mem _ hT D
  have add : ∀ x y : F, E h01 x ∈ N → E h01 y ∈ N → E h01 (x + y) ∈ N := by
    intro x y hx hy
    have : E h01 (x+y) = E h01 x * E h01 y := SpecialLinearGroup.transvection_add h01 x y
    rw [this]; exact mul_mem hx hy
  have neg : ∀ x : F, E h01 x ∈ N → E h01 (-x) ∈ N := by
    intro x hx
    have : (E h01 x)⁻¹ = E h01 (-x) := SpecialLinearGroup.transvection_inv h01 x
    rw [← this]; exact inv_mem hx
  have all : ∀ b : F, E h01 b ∈ N := by
    intro b
    have hc0 : (c:F) ≠ 0 := c.ne_zero
    by_cases h2 : ringChar F = 2
    · obtain ⟨a, ha⟩ := FiniteField.isSquare_of_char_two h2 (b / c)
      have : a ^ 2 * c = b := by rw [pow_two, ← ha, div_mul_cancel₀ _ hc0]
      exact this ▸ sq a
    · have two : (2:F) ≠ 0 := Ring.two_ne_zero h2
      have : b = ((b / c + 1) / 2) ^ 2 * c + -(((b / c - 1) / 2) ^ 2 * c) := by
        field_simp
        ring
      rw [this]
      exact add _ _ (sq _) (neg _ (sq _))
  have low : ∀ b : F, E h10 b ∈ N := by
    intro b
    let W : SL(2,F) := ⟨!![0, 1; -1, 0], by simp [det_fin_two_of]⟩
    have : W * E h01 (-b) * W⁻¹ = E h10 b := by
      rw [mul_inv_eq_iff_eq_mul]
      apply Subtype.ext
      change !![0, 1; -1, 0] * Matrix.transvection (0 : Fin 2) 1 (-b) =
        Matrix.transvection 1 0 b * !![0, 1; -1, 0]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_two, single, Matrix.one_apply]
    rw [← this]
    exact ‹N.Normal›.conj_mem _ (all _) W
  rw [eq_top_iff, ← (Generate.byDimension 1 F).1, Subgroup.closure_le]
  rintro _ ⟨⟨i, j, hij, x⟩, rfl⟩
  change E hij x ∈ N
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact all x
  · exact low x
  · exact absurd rfl hij

end T13

/-- x.grp.linear.transvections.13.solution -/
theorem t13 :
    (∀ (F : Type*) [Field F] (n : ℕ), 2 ≤ n → ∀ (N : Subgroup (GL (Fin n) F)), N.Normal →
      ∀ t : SL(n,F), IsTrans t → toGL t ∈ N → (toGL : SL(n,F) →* GL (Fin n) F).range ≤ N) ∧
    (∀ (F : Type*) [Field F] (n : ℕ), 3 ≤ n → ∀ (N : Subgroup SL(n,F)), N.Normal →
      ∀ t : SL(n,F), IsTrans t → t ∈ N → N = ⊤) ∧
    (∀ (F : Type*) [Field F] [Finite F] (N : Subgroup SL(2,F)), N.Normal →
      ∀ t : SL(2,F), IsTrans t → t ∈ N → N = ⊤) ∧
    (∀ (F : Type*) [Field F] [Finite F], Odd (Nat.card F) → Nat.card (Conjugate.Classes F) = 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ n hn N hN t ht hm
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact part_a m N t ht hm
  · intro F _ n hn N hN t ht hm
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact part_b m N t ht hm
  · intro F _ _ N hN t ht hm
    exact part_c N t ht hm
  · intro F _ _ h
    exact (((Conjugate.conjugacy F).2.2.2.2).2 h).1

/-! ### Transvections 14 -/

lemma order_le : ∀ a b c d e f g h i : ZMod 2,
    det !![a,b,c;d,e,f;g,h,i] = 1 →
    !![a,b,c;d,e,f;g,h,i] ^ 4 = 1 ∨ !![a,b,c;d,e,f;g,h,i] ^ 3 = 1 ∨
      !![a,b,c;d,e,f;g,h,i] ^ 7 = 1 := by
  decide +kernel

lemma card_sl3 : Fintype.card SL(3, ZMod 2) = 168 := by decide +kernel

/-- x.grp.linear.transvections.14.solution -/
theorem t14 :
    Nat.card SL(3, ZMod 2) = 168 ∧
    (∃ P : SL(3, ZMod 2), P.val = !![0,0,1;1,0,0;0,1,0] ∧
      Subgroup.closure {E (show (0 : Fin 3) ≠ 1 by decide) (1 : ZMod 2), P} = ⊤) ∧
    (∀ s t : SL(3, ZMod 2), orderOf s = 2 → orderOf t = 2 → Subgroup.closure {s, t} ≠ ⊤) ∧
    Subgroup.closure {g : SL(3, ZMod 2) | orderOf g = 2} = ⊤ := by
  have hcard : Nat.card SL(3, ZMod 2) = 168 := by rw [Nat.card_eq_fintype_card, card_sl3]
  have gen : ∀ H : Subgroup SL(3, ZMod 2),
      (∀ (i j : Fin 3) (h : i ≠ j), E h (1 : ZMod 2) ∈ H) → H = ⊤ := by
    intro H hH
    rw [eq_top_iff, ← (Generate.byDimension 2 (ZMod 2)).1, Subgroup.closure_le]
    rintro _ ⟨⟨i, j, hij, x⟩, rfl⟩
    change E hij x ∈ H
    have : x = 0 ∨ x = 1 := by revert x; decide
    rcases this with rfl | rfl
    · have z : E hij (0 : ZMod 2) = 1 := SpecialLinearGroup.transvection_coeff_zero hij
      simp [z]
    · exact hH i j hij
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  refine ⟨hcard, ?_, ?_, ?_⟩
  · let P : SL(3, ZMod 2) := ⟨!![0,0,1;1,0,0;0,1,0], by decide⟩
    refine ⟨P, rfl, gen _ fun i j h => ?_⟩
    set H := Subgroup.closure {E h01 (1 : ZMod 2), P}
    have hx : E h01 (1 : ZMod 2) ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
    have hP : P ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have c1 : P * E h01 (1 : ZMod 2) * P⁻¹ = E h12 1 := by
      rw [mul_inv_eq_iff_eq_mul]; apply Subtype.ext
      change (!![0,0,1;1,0,0;0,1,0] : Matrix (Fin 3) (Fin 3) (ZMod 2)) * Matrix.transvection 0 1 1 =
        Matrix.transvection 1 2 1 * !![0,0,1;1,0,0;0,1,0]
      decide
    have c2 : P * E h12 (1 : ZMod 2) * P⁻¹ = E h20 1 := by
      rw [mul_inv_eq_iff_eq_mul]; apply Subtype.ext
      change (!![0,0,1;1,0,0;0,1,0] : Matrix (Fin 3) (Fin 3) (ZMod 2)) * Matrix.transvection 1 2 1 =
        Matrix.transvection 2 0 1 * !![0,0,1;1,0,0;0,1,0]
      decide
    have h12m : E h12 (1 : ZMod 2) ∈ H := c1 ▸ mul_mem (mul_mem hP hx) (inv_mem hP)
    have h20m : E h20 (1 : ZMod 2) ∈ H := c2 ▸ mul_mem (mul_mem hP h12m) (inv_mem hP)
    have comm : ∀ a b : SL(3, ZMod 2), a ∈ H → b ∈ H → ⁅a, b⁆ ∈ H := by
      intro a b ha hb
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
    have h02m : E h02 (1 : ZMod 2) ∈ H := by
      have := comm _ _ hx h12m
      rwa [Relations.chain h01 h12 h02, mul_one] at this
    have h10m : E h10 (1 : ZMod 2) ∈ H := by
      have := comm _ _ h12m h20m
      rwa [Relations.chain h12 h20 h10, mul_one] at this
    have h21m : E h21 (1 : ZMod 2) ∈ H := by
      have := comm _ _ h20m hx
      rwa [Relations.chain h20 h01 h21, mul_one] at this
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | assumption
  · intro s t hs ht htop
    have s2 : s * s = 1 := by
      have := pow_orderOf_eq_one s
      rwa [hs, pow_two] at this
    have t2 : t * t = 1 := by
      have := pow_orderOf_eq_one t
      rwa [ht, pow_two] at this
    have si : s⁻¹ = s := inv_eq_of_mul_eq_one_right s2
    have ti : t⁻¹ = t := inv_eq_of_mul_eq_one_right t2
    set r := s * t with hr
    have srs : s * r * s⁻¹ = r⁻¹ := by
      rw [hr, si, _root_.mul_inv_rev, si, ti, ← mul_assoc s, s2, one_mul]
    have rel : ∀ k : ℤ, s * r ^ k = r ^ (-k) * s := by
      intro k
      have := conj_zpow (i := k) (a := s) (b := r)
      rw [srs, _root_.inv_zpow'] at this
      rw [this, inv_mul_cancel_right]
    let S : Finset SL(3, ZMod 2) := Finset.image (fun k => r ^ k) (Finset.range (orderOf r)) ∪
      Finset.image (fun k => r ^ k * s) (Finset.range (orderOf r))
    have pw : ∀ k : ℤ, r ^ k ∈ Finset.image (fun k => r ^ k) (Finset.range (orderOf r)) := by
      intro k
      have : r ^ k ∈ Subgroup.zpowers r := ⟨k, rfl⟩
      exact ((isOfFinOrder_of_finite r).mem_zpowers_iff_mem_range_orderOf).mp this
    have mem1 : ∀ k : ℤ, r ^ k ∈ S := fun k => Finset.mem_union_left _ (pw k)
    have mem2 : ∀ k : ℤ, r ^ k * s ∈ S := by
      intro k
      obtain ⟨m, hm, e⟩ := Finset.mem_image.mp (pw k)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hm, by simp [e]⟩)
    have all : ∀ g : SL(3, ZMod 2), ∃ k : ℤ, g = r ^ k ∨ g = r ^ k * s := by
      intro g
      have hg : g ∈ Subgroup.closure {s, t} := htop ▸ Subgroup.mem_top g
      have tsr : t = r ^ (-1 : ℤ) * s := by
        rw [_root_.zpow_neg_one, hr, _root_.mul_inv_rev, si, ti, mul_assoc, s2, mul_one]
      have step : ∀ x y : SL(3, ZMod 2), (∃ k : ℤ, x = r ^ k ∨ x = r ^ k * s) →
          (∃ k : ℤ, y = r ^ k ∨ y = r ^ k * s) → ∃ k : ℤ, x * y = r ^ k ∨ x * y = r ^ k * s := by
        rintro x y ⟨k, rfl | rfl⟩ ⟨l, rfl | rfl⟩
        · exact ⟨k + l, Or.inl (_root_.zpow_add r k l).symm⟩
        · exact ⟨k + l, Or.inr (by rw [_root_.zpow_add, mul_assoc])⟩
        · exact ⟨k + -l, Or.inr (by rw [_root_.zpow_add, mul_assoc, rel, mul_assoc])⟩
        · refine ⟨k + -l, Or.inl ?_⟩
          rw [_root_.zpow_add, mul_assoc, ← mul_assoc s, rel, mul_assoc (r ^ (-l)), s2, mul_one]
      induction hg using Subgroup.closure_induction'' with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨0, Or.inr (by simp)⟩
        · rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨-1, Or.inr tsr⟩
      | inv_mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨0, Or.inr (by simp [si])⟩
        · rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨-1, Or.inr (ti.trans tsr)⟩
      | one => exact ⟨0, Or.inl (by simp)⟩
      | mul x y _ _ ihx ihy => exact step x y ihx ihy
    have ro : orderOf r ≤ 7 := by
      have e : r.val = !![r.val 0 0, r.val 0 1, r.val 0 2; r.val 1 0, r.val 1 1, r.val 1 2;
          r.val 2 0, r.val 2 1, r.val 2 2] := eta_fin_three _
      have h := order_le _ _ _ _ _ _ _ _ _ (e ▸ r.2)
      rw [← e] at h
      have lift : ∀ n : ℕ, 0 < n → r.val ^ n = 1 → orderOf r ≤ n := by
        intro n hn h1
        refine orderOf_le_of_pow_eq_one hn (Subtype.ext ?_)
        exact (Matrix.SpecialLinearGroup.coe_pow r n).trans h1
      rcases h with h | h | h
      · exact (lift 4 (by omega) h).trans (by omega)
      · exact (lift 3 (by omega) h).trans (by omega)
      · exact lift 7 (by omega) h
    have : (Finset.univ : Finset SL(3, ZMod 2)) ⊆ S := by
      intro g _
      obtain ⟨k, rfl | rfl⟩ := all g
      · exact mem1 k
      · exact mem2 k
    have h1 := Finset.card_le_card this
    have h2 : S.card ≤ orderOf r + orderOf r :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add
        (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
    rw [Finset.card_univ, card_sl3] at h1
    omega
  · refine gen _ fun i j h => Subgroup.subset_closure ?_
    refine orderOf_eq_prime ?_ ?_
    · have a : E h (1 : ZMod 2) * E h 1 = E h (1 + 1) :=
        (SpecialLinearGroup.transvection_add h 1 1).symm
      rw [pow_two, a, show (1 : ZMod 2) + 1 = 0 from by decide]
      exact SpecialLinearGroup.transvection_coeff_zero h
    · intro e
      have := congrArg (fun g : SL(3, ZMod 2) => g.val i j) e
      simp [E, SpecialLinearGroup.transvection, Matrix.transvection, h] at this

/-! ### Transvections 15 -/

section SL2
variable {F : Type*} [Field F]

lemma entries (g : SL(2,F)) : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
  rw [← det_fin_two]; exact g.2

lemma sl_ext {g h : SL(2,F)} (h00 : g.val 0 0 = h.val 0 0) (h01 : g.val 0 1 = h.val 0 1)
    (h10 : g.val 1 0 = h.val 1 0) (h11 : g.val 1 1 = h.val 1 1) : g = h := by
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- A transvection of `SL₂` is an element other than `1` of trace `2`. -/
lemma isTrans_iff (t : SL(2,F)) : IsTrans t ↔ t ≠ 1 ∧ t.val 0 0 + t.val 1 1 = 2 := by
  have hd := entries t
  constructor
  · rintro ⟨u, f, hf, hu, hfu, h⟩
    have col : ∀ i j : Fin 2, t.val i j = (1 : Matrix (Fin 2) (Fin 2) F) i j +
        f (Pi.single j 1) * u i := by
      intro i j
      have := congrFun (h (Pi.single j 1)) i
      rw [mulVec_single_one] at this
      simpa [Matrix.one_apply, Pi.single_apply] using this
    have fu : f u = u 0 * f (Pi.single 0 1) + u 1 * f (Pi.single 1 1) := by
      have e : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [e]
      simp only [map_add, map_smul, smul_eq_mul]
    refine ⟨fun e => ?_, ?_⟩
    · apply hf
      apply LinearMap.ext
      intro x
      have := h x
      rw [e] at this
      change (1 : Matrix (Fin 2) (Fin 2) F) *ᵥ x = x + f x • u at this
      rw [one_mulVec, left_eq_add, smul_eq_zero] at this
      exact this.resolve_right hu
    · rw [col 0 0, col 1 1]
      simp only [Matrix.one_apply_eq]
      linear_combination hfu - fu
  · rintro ⟨hne, htr⟩
    have h11 : t.val 1 1 = 2 - t.val 0 0 := by linear_combination htr
    rw [h11] at hd
    have sq : (t.val 0 0 - 1) ^ 2 + t.val 0 1 * t.val 1 0 = 0 := by linear_combination -hd
    by_cases hr : t.val 1 0 = 0
    · have h00 : t.val 0 0 = 1 := by
        rw [hr, mul_zero, add_zero] at sq
        exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp sq)
      have h01 : t.val 0 1 ≠ 0 := by
        intro e
        exact hne (sl_ext (by simp [h00]) (by simp [e]) (by simp [hr])
          (by simp [h11, h00]; norm_num))
      refine ⟨![1, 0], t.val 0 1 • LinearMap.proj 1, ?_, ?_, by simp, ?_⟩
      · intro e
        have := LinearMap.congr_fun e ![0, 1]
        simp at this
        exact h01 this
      · intro e
        have := congrFun e 0
        simp at this
      · intro x
        ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h00, hr, h11]
        norm_num
    · refine ⟨![t.val 0 0 - 1, t.val 1 0],
        LinearMap.proj 0 - ((t.val 0 0 - 1) / t.val 1 0) • LinearMap.proj 1, ?_, ?_, ?_, ?_⟩
      · intro e
        have := LinearMap.congr_fun e ![1, 0]
        simp at this
      · intro e
        have := congrFun e 1
        simp [hr] at this
      · simp [hr]
      · have h01 : t.val 0 1 = -((t.val 0 0 - 1) ^ 2) / t.val 1 0 := by
          rw [eq_div_iff hr]; linear_combination sq
        intro x
        ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h11, h01]
        · field_simp
          ring
        · field_simp
          ring

/-- The elements that fix the vector `v`. -/
def Fix (v : Fin 2 → F) : Subgroup SL(2,F) where
  carrier := {g | g.val *ᵥ v = v}
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) F) *ᵥ v = v
    exact one_mulVec v
  mul_mem' := by
    intro a b ha hb
    change (a.val * b.val) *ᵥ v = v
    rw [← mulVec_mulVec, hb, ha]
  inv_mem' := by
    intro a ha
    change (a⁻¹).val *ᵥ v = v
    conv_lhs => rw [← ha]
    rw [mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
    exact one_mulVec v

lemma mem_Fix {v : Fin 2 → F} {g : SL(2,F)} : g ∈ Fix v ↔ g.val *ᵥ v = v := Iff.rfl

lemma trans_of_fix {v : Fin 2 → F} (hv : v ≠ 0) {g : SL(2,F)} (hg : g ∈ Fix v) (h1 : g ≠ 1) :
    IsTrans g := by
  rw [isTrans_iff]
  refine ⟨h1, ?_⟩
  have z : (g.val - 1) *ᵥ v = 0 := by rw [sub_mulVec, one_mulVec, hg, sub_self]
  have d := exists_mulVec_eq_zero_iff.mp ⟨v, hv, z⟩
  rw [det_fin_two] at d
  simp [Matrix.one_apply] at d
  linear_combination entries g - d

lemma parallel {v w : Fin 2 → F} (hv : v ≠ 0) (h : v 0 * w 1 - v 1 * w 0 = 0) :
    ∃ c : F, c • v = w := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1; apply hv; ext i; fin_cases i <;> assumption
    refine ⟨w 1 / v 1, ?_⟩
    have : w 0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h1
    ext i; fin_cases i <;> simp [h0, this, h1]
  · refine ⟨w 0 / v 0, ?_⟩
    ext i; fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -h

/-- The transvection `x ↦ x + det(v, x) v`. -/
def tv (v : Fin 2 → F) : SL(2,F) :=
  ⟨!![1 - v 0 * v 1, v 0 * v 0; -(v 1 * v 1), 1 + v 0 * v 1], by rw [det_fin_two_of]; ring⟩

lemma tv_app (v w : Fin 2 → F) :
    (tv v).val *ᵥ w = w + (v 0 * w 1 - v 1 * w 0) • v := by
  ext i; fin_cases i <;> simp [tv, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma fix_le {v w : Fin 2 → F} (hv : v ≠ 0) (h : Fix v ≤ Fix w) : ∃ c : F, c • v = w := by
  have m : tv v ∈ Fix v := by
    rw [mem_Fix, tv_app, show v 0 * v 1 - v 1 * v 0 = 0 by ring, zero_smul, add_zero]
  have := h m
  rw [mem_Fix, tv_app, add_eq_left, smul_eq_zero] at this
  exact parallel hv (this.resolve_right hv)

lemma fix_smul {v : Fin 2 → F} {c : F} (hc : c ≠ 0) : Fix (c • v) = Fix v := by
  ext g
  rw [mem_Fix, mem_Fix, mulVec_smul]
  exact (smul_right_injective _ hc).eq_iff

lemma fix_eq {v w : Fin 2 → F} (hw : w ≠ 0) {c : F} (h : c • v = w) : Fix w = Fix v := by
  rw [← h]
  refine fix_smul (fun hc => hw ?_)
  rw [← h, hc, zero_smul]

lemma conj_fix (g : SL(2,F)) (v : Fin 2 → F) :
    (Fix v).map (MulAut.conj g).toMonoidHom = Fix (g.val *ᵥ v) := by
  ext x
  rw [Subgroup.mem_map_equiv, mem_Fix, mem_Fix]
  have e : ((MulAut.conj g).symm x).val = (g⁻¹).val * x.val * g.val := rfl
  have i1 : (g⁻¹).val * g.val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  have i2 : g.val * (g⁻¹).val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
  rw [e, ← mulVec_mulVec, ← mulVec_mulVec]
  constructor
  · intro h
    have := congrArg (g.val *ᵥ ·) h
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, i2, Matrix.one_mul] using this
  · intro h
    rw [h, mulVec_mulVec, i1, one_mulVec]

lemma transitive {v : Fin 2 → F} (hv : v ≠ 0) : ∃ g : SL(2,F), g.val *ᵥ ![1, 0] = v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1; apply hv; ext i; fin_cases i <;> assumption
    refine ⟨⟨!![0, -(v 1)⁻¹; v 1, 0], by rw [det_fin_two_of]; field_simp; ring⟩, ?_⟩
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h0]
  · refine ⟨⟨!![v 0, 0; v 1, (v 0)⁻¹], by rw [det_fin_two_of]; field_simp; ring⟩, ?_⟩
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

lemma e1_ne : (![1, 0] : Fin 2 → F) ≠ 0 := by
  intro e
  have := congrFun e 0
  simp at this

lemma fix_e1 : Fix (![1, 0] : Fin 2 → F) = (Arche.Lessons.Linear.SylowOfSL2.unipotentMap).range := by
  ext g
  rw [mem_Fix]
  constructor
  · intro h
    have h0 : g.val 0 0 = 1 := by
      have := congrFun h 0; simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
    have h1 : g.val 1 0 = 0 := by
      have := congrFun h 1; simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
    have h2 : g.val 1 1 = 1 := by
      have := entries g; rw [h0, h1] at this; simpa using this
    refine ⟨Multiplicative.ofAdd (g.val 0 1), sl_ext ?_ ?_ ?_ ?_⟩
    exacts [h0.symm, rfl, h1.symm, h2.symm]
  · rintro ⟨a, rfl⟩
    change !![1, a.toAdd; 0, 1] *ᵥ ![(1:F), 0] = ![1, 0]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

lemma fix_iff {v : Fin 2 → F} (hv : v ≠ 0) (g : SL(2,F)) :
    g ∈ Fix v ↔ g = 1 ∨ (IsTrans g ∧ ∀ x : Fin 2 → F, ∃ c : F, g.val *ᵥ x - x = c • v) := by
  have dec : ∀ (f : (Fin 2 → F) →ₗ[F] F) (x : Fin 2 → F),
      f x = x 0 * f (Pi.single 0 1) + x 1 * f (Pi.single 1 1) := by
    intro f x
    have e : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [e]
    simp only [map_add, map_smul, smul_eq_mul]
  constructor
  · intro hg
    by_cases h1 : g = 1
    · exact Or.inl h1
    have ht := trans_of_fix hv hg h1
    refine Or.inr ⟨ht, ?_⟩
    obtain ⟨u, f, hf, hu, hfu, h⟩ := ht
    have fv : f v = 0 := by
      have := h v
      rw [mem_Fix.mp hg, left_eq_add, smul_eq_zero] at this
      exact this.resolve_right hu
    have det0 : u 0 * v 1 - u 1 * v 0 = 0 := by
      by_contra hne
      have a : (u 0 * v 1 - u 1 * v 0) * f (Pi.single 0 1) = 0 := by
        linear_combination v 1 * (dec f u).symm - u 1 * (dec f v).symm + v 1 * hfu - u 1 * fv
      have b : (u 0 * v 1 - u 1 * v 0) * f (Pi.single 1 1) = 0 := by
        linear_combination u 0 * (dec f v).symm - v 0 * (dec f u).symm + u 0 * fv - v 0 * hfu
      replace a := (mul_eq_zero.mp a).resolve_left hne
      replace b := (mul_eq_zero.mp b).resolve_left hne
      apply hf
      apply LinearMap.ext
      intro x
      rw [dec f x, a, b]; simp
    have det1 : v 0 * u 1 - v 1 * u 0 = 0 := by linear_combination -det0
    obtain ⟨c, hc⟩ := parallel hv det1
    intro x
    refine ⟨f x * c, ?_⟩
    rw [h, add_sub_cancel_left, ← hc, smul_smul]
  · rintro (rfl | ⟨⟨u, f, hf, hu, hfu, h⟩, hd⟩)
    · exact one_mem _
    have : ∃ x, f x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hf (LinearMap.ext hc)
    obtain ⟨x, hx⟩ := this
    obtain ⟨c, hc⟩ := hd x
    rw [h, add_sub_cancel_left] at hc
    have uv : u = ((f x)⁻¹ * c) • v := by
      rw [mul_smul, ← hc, inv_smul_smul₀ hx]
    have c0 : (f x)⁻¹ * c ≠ 0 := by
      intro e; rw [e, zero_smul] at uv; exact hu uv
    have fv : f v = 0 := by
      rw [uv, map_smul, smul_eq_zero] at hfu
      exact hfu.resolve_left c0
    rw [mem_Fix, h, fv, zero_smul, add_zero]

end SL2

/-- x.grp.linear.transvections.15.solution -/
theorem t15 (F : Type*) [Field F] [Finite F] (p : ℕ) [CharP F p] [Fact p.Prime] :
    Nat.card (Sylow p SL(2,F)) = Nat.card F + 1 ∧
    (∃ e : Projectivization F (Fin 2 → F) ≃ Sylow p SL(2,F),
      ∀ (v : Fin 2 → F) (hv : v ≠ 0) (g : SL(2,F)),
        g ∈ (e (Projectivization.mk F v hv) : Subgroup SL(2,F)) ↔ g.val *ᵥ v = v) ∧
    (∀ P : Sylow p SL(2,F),
      Nat.card {g : SL(2,F) // g ∈ (P : Subgroup SL(2,F)) ∧ IsTrans g} = Nat.card F - 1) ∧
    (∀ P : Sylow p SL(2,F), ∀ g ∈ (P : Subgroup SL(2,F)), g ≠ 1 → IsTrans g) ∧
    (∀ t : SL(2,F), IsTrans t → ∃! P : Sylow p SL(2,F), t ∈ (P : Subgroup SL(2,F))) ∧
    Nat.card {t : SL(2,F) // IsTrans t} = (Nat.card F + 1) * (Nat.card F - 1) ∧
    (Nat.card F + 1) * (Nat.card F - 1) = Nat.card F ^ 2 - 1 ∧
    (Nat.card F + 1) % p = 1 % p ∧ (Nat.card F + 1) ∣ (Nat.card F ^ 2 - 1) ∧
    (∀ g : SL(2,F), orderOf g = p → IsTrans g) ∧
    (∀ (v : Fin 2 → F), v ≠ 0 → ∀ g : SL(2,F), g.val *ᵥ v = v ↔
      g = 1 ∨ (IsTrans g ∧ ∀ x : Fin 2 → F, ∃ c : F, g.val *ᵥ x - x = c • v)) := by
  have dirs : ∀ (v : Fin 2 → F), v ≠ 0 → ∀ g : SL(2,F), g.val *ᵥ v = v ↔
      g = 1 ∨ (IsTrans g ∧ ∀ x : Fin 2 → F, ∃ c : F, g.val *ᵥ x - x = c • v) :=
    fun v hv g => fix_iff hv g
  set U := Arche.Lessons.Linear.SylowOfSL2.unipotentSylow (F := F) p with hU
  have hUc : (U : Subgroup SL(2,F)) = Fix ![1, 0] := by
    rw [fix_e1]; exact Arche.Lessons.Linear.SylowOfSL2.coeUnipotentSylow p
  have smulc : ∀ g : SL(2,F), ((g • U : Sylow p SL(2,F)) : Subgroup SL(2,F)) =
      Fix (g.val *ᵥ ![1, 0]) := by
    intro g
    rw [← conj_fix, ← hUc]
    rfl
  have isSyl : ∀ v : Fin 2 → F, v ≠ 0 → ∃ P : Sylow p SL(2,F), (P : Subgroup SL(2,F)) = Fix v := by
    intro v hv
    obtain ⟨g, hg⟩ := transitive hv
    exact ⟨g • U, by rw [smulc, hg]⟩
  have allSyl : ∀ P : Sylow p SL(2,F), ∃ v : Fin 2 → F, v ≠ 0 ∧
      (P : Subgroup SL(2,F)) = Fix v := by
    intro P
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2,F) U P
    refine ⟨_, fun e => ?_, hg ▸ smulc g⟩
    have := congrArg ((g⁻¹).val *ᵥ ·) e
    simp only [mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, mulVec_zero,
      Matrix.SpecialLinearGroup.coe_one, one_mulVec] at this
    exact e1_ne this
  have eP : ∀ L : Projectivization F (Fin 2 → F), ∃ P : Sylow p SL(2,F),
      (P : Subgroup SL(2,F)) = Fix L.rep := fun L => isSyl _ L.rep_ne_zero
  choose e he using eP
  have bij : Function.Bijective e := by
    constructor
    · intro L M h
      have h' : Fix L.rep = Fix M.rep := by rw [← he, ← he, h]
      obtain ⟨c, hc⟩ := fix_le M.rep_ne_zero h'.ge
      rw [← L.mk_rep, ← M.mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨c, hc⟩
    · intro P
      obtain ⟨v, hv, h⟩ := allSyl P
      refine ⟨Projectivization.mk F v hv, Sylow.ext ?_⟩
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
      rw [he, h, ← ha]
      exact fix_smul a.ne_zero
  have card : Nat.card (Sylow p SL(2,F)) = Nat.card F + 1 :=
    Arche.Lessons.Linear.SylowOfSL2.countDefiningSylows p
  have cardP : ∀ P : Sylow p SL(2,F), Nat.card (P : Subgroup SL(2,F)) = Nat.card F := by
    intro P
    rw [Nat.card_congr (Sylow.equiv P U).toEquiv]
    exact Arche.Lessons.Linear.SylowOfSL2.cardUnipotent
  have inP : ∀ P : Sylow p SL(2,F), ∀ g ∈ (P : Subgroup SL(2,F)), g ≠ 1 → IsTrans g := by
    intro P g hg h1
    obtain ⟨v, hv, h⟩ := allSyl P
    exact trans_of_fix hv (h ▸ hg) h1
  have ne1 : ∀ t : SL(2,F), IsTrans t → t ≠ 1 := fun t ht => ((isTrans_iff t).mp ht).1
  have cardT : ∀ P : Sylow p SL(2,F),
      Nat.card {g : SL(2,F) // g ∈ (P : Subgroup SL(2,F)) ∧ IsTrans g} = Nat.card F - 1 := by
    intro P
    have s : {g : SL(2,F) | g ∈ (P : Subgroup SL(2,F)) ∧ IsTrans g} =
        ((P : Subgroup SL(2,F)) : Set SL(2,F)) \ {1} := by
      ext g
      exact ⟨fun h => ⟨h.1, ne1 g h.2⟩, fun h => ⟨h.1, inP P g h.1 h.2⟩⟩
    change Nat.card ({g : SL(2,F) | g ∈ (P : Subgroup SL(2,F)) ∧ IsTrans g} : Set SL(2,F)) = _
    rw [s, Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem (one_mem _),
      ← Nat.card_coe_set_eq]
    exact congrArg (· - 1) (cardP P)
  have one : ∀ t : SL(2,F), IsTrans t → ∃! P : Sylow p SL(2,F), t ∈ (P : Subgroup SL(2,F)) := by
    intro t ht
    obtain ⟨u, f, hf, hu, hfu, h⟩ := ht
    have ht' : IsTrans t := ⟨u, f, hf, hu, hfu, h⟩
    have tu : t ∈ Fix u := by rw [mem_Fix, h, hfu, zero_smul, add_zero]
    obtain ⟨P, hP⟩ := isSyl u hu
    refine ⟨P, show t ∈ (P : Subgroup SL(2,F)) by rw [hP]; exact tu,
      fun Q (hQ : t ∈ (Q : Subgroup SL(2,F))) => Sylow.ext ?_⟩
    obtain ⟨v, hv, hQv⟩ := allSyl Q
    rw [hQv] at hQ
    rw [hQv, hP]
    have fv : f v = 0 := by
      have := h v
      rw [mem_Fix.mp hQ, left_eq_add, smul_eq_zero] at this
      exact this.resolve_right hu
    have dec : ∀ x : Fin 2 → F, f x = x 0 * f (Pi.single 0 1) + x 1 * f (Pi.single 1 1) := by
      intro x
      have e : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [e]
      simp only [map_add, map_smul, smul_eq_mul]
    have det0 : u 0 * v 1 - u 1 * v 0 = 0 := by
      by_contra hne
      have a : (u 0 * v 1 - u 1 * v 0) * f (Pi.single 0 1) = 0 := by
        linear_combination v 1 * (dec u).symm - u 1 * (dec v).symm + v 1 * hfu - u 1 * fv
      have b : (u 0 * v 1 - u 1 * v 0) * f (Pi.single 1 1) = 0 := by
        linear_combination u 0 * (dec v).symm - v 0 * (dec u).symm + u 0 * fv - v 0 * hfu
      replace a := (mul_eq_zero.mp a).resolve_left hne
      replace b := (mul_eq_zero.mp b).resolve_left hne
      apply hf
      apply LinearMap.ext
      intro x
      rw [dec x, a, b]; simp
    obtain ⟨c, hc⟩ := parallel hu det0
    exact fix_eq hv hc
  have total : Nat.card {t : SL(2,F) // IsTrans t} = (Nat.card F + 1) * (Nat.card F - 1) := by
    let := Fintype.ofFinite (Sylow p SL(2,F))
    have eq : (Σ P : Sylow p SL(2,F), {g : SL(2,F) // g ∈ (P : Subgroup SL(2,F)) ∧ IsTrans g}) ≃
        {t : SL(2,F) // IsTrans t} := by
      refine Equiv.ofBijective (fun x => ⟨x.2.1, x.2.2.2⟩) ⟨?_, ?_⟩
      · rintro ⟨P, g, hg, ht⟩ ⟨Q, k, hk, hu⟩ h
        have h' : g = k := congrArg Subtype.val h
        subst h'
        have := (one g ht).unique hg hk
        subst this; rfl
      · rintro ⟨t, ht⟩
        obtain ⟨P, hP, -⟩ := one t ht
        exact ⟨⟨P, t, hP, ht⟩, rfl⟩
    rw [← Nat.card_congr eq, Nat.card_sigma, Finset.sum_congr rfl fun P _ => cardT P,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card, smul_eq_mul]
  have sq : (Nat.card F + 1) * (Nat.card F - 1) = Nat.card F ^ 2 - 1 := by
    simpa using (Nat.sq_sub_sq (Nat.card F) 1).symm
  refine ⟨card, ⟨Equiv.ofBijective e bij, ?_⟩, cardT, inP, one, total, sq, ?_, ⟨_, sq.symm⟩, ?_, dirs⟩
  · intro v hv g
    change g ∈ (e (Projectivization.mk F v hv) : Subgroup SL(2,F)) ↔ _
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
    rw [he, ← ha]
    change g ∈ Fix ((a : F) • v) ↔ _
    rw [fix_smul a.ne_zero, mem_Fix]
  · have : p ∣ Nat.card F := by
      let := Fintype.ofFinite F
      obtain ⟨n, _, hn⟩ := FiniteField.card F p
      rw [Nat.card_eq_fintype_card, hn]
      exact dvd_pow_self p n.pos.ne'
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd this, zero_add, Nat.mod_mod]
  · intro g hg
    have hp : p.Prime := Fact.out
    have g1 : g ≠ 1 := by
      rintro rfl
      rw [orderOf_one] at hg
      exact hp.ne_one hg.symm
    have : IsPGroup p (Subgroup.zpowers g) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
    obtain ⟨P, hP⟩ := this.exists_le_sylow
    exact inP P g (hP (Subgroup.mem_zpowers g)) g1

/-! ### Transvections 16 -/

/-- x.grp.linear.transvections.16.solution -/
theorem t16 :
    (∃ A B C D : SL(2,ℤ), A.val = !![1,0;4,1] ∧ B.val = !![1,3;0,1] ∧ C.val = !![1,0;2,1] ∧
      D.val = !![1,1;0,1] ∧ (A * B * C * D).val = !![7,10;30,43] ∧
      (SpecialLinearGroup.map (Int.castRingHom (ZMod 5)) (A * B * C * D)).val = !![2,0;0,3]) ∧
    (∃ M : SL(2,ℤ), M.val = !![2,5;5,13] ∧
      (SpecialLinearGroup.map (Int.castRingHom (ZMod 5)) M).val = !![2,0;0,3]) ∧
    ¬ Function.Surjective (GeneralLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod 5))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨!![1,0;4,1], by decide⟩, ⟨!![1,3;0,1], by decide⟩, ⟨!![1,0;2,1], by decide⟩,
      ⟨!![1,1;0,1], by decide⟩, rfl, rfl, rfl, rfl, by decide, by decide⟩
  · exact ⟨⟨!![2,5;5,13], by decide⟩, rfl, by decide⟩
  · intro h
    let d : GL (Fin 2) (ZMod 5) := ⟨!![2,0;0,1], !![3,0;0,1], by decide, by decide⟩
    obtain ⟨g, hg⟩ := h d
    have hd := congrArg (fun x : GL (Fin 2) (ZMod 5) => x.val.det) hg
    have l : (GeneralLinearGroup.map (Int.castRingHom (ZMod 5)) g).val.det =
        ((g.val.det : ℤ) : ZMod 5) :=
      (RingHom.map_det (Int.castRingHom (ZMod 5)) g.val).symm
    have r : d.val.det = 2 := by
      change det !![(2 : ZMod 5),0;0,1] = 2
      simp [det_fin_two_of]
    simp only [l, r] at hd
    change (((GeneralLinearGroup.det g : ℤˣ) : ℤ) : ZMod 5) = 2 at hd
    rcases Int.units_eq_one_or (GeneralLinearGroup.det g) with e | e <;>
      rw [e] at hd <;> exact absurd hd (by decide)

/-! ### Transvections 17 -/

section Words
variable {G : Type*} [Group G]

/-- The least number of members of `S` whose product is `g`. -/
noncomputable def len (S : Set G) (g : G) : ℕ :=
  sInf {n | ∃ l : List G, l.length = n ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = g}

lemma len_le (S : Set G) (g : G) (l : List G) (h : ∀ x ∈ l, x ∈ S ∨ x = 1) (e : l.prod = g) :
    len S g ≤ l.length ∧ ∃ l' : List G, (∀ x ∈ l', x ∈ S) ∧ l'.prod = g := by
  have : ∃ l' : List G, l'.length ≤ l.length ∧ (∀ x ∈ l', x ∈ S) ∧ l'.prod = l.prod := by
    clear e
    induction l with
    | nil => exact ⟨[], le_rfl, by simp, rfl⟩
    | cons a t ih =>
      obtain ⟨t', h1, h2, h3⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      rcases h a List.mem_cons_self with ha | ha
      · refine ⟨a :: t', by simpa using h1, ?_, by simp [h3]⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact h2 x hx
      · exact ⟨t', h1.trans (by simp), h2, by simp [ha, h3]⟩
  obtain ⟨l', h1, h2, h3⟩ := this
  exact ⟨(Nat.sInf_le ⟨l', rfl, h2, h3.trans e⟩ : len S g ≤ l'.length).trans h1,
    l', h2, h3.trans e⟩

lemma len_eq (S : Set G) (g : G) (n : ℕ) (l : List G) (hl : l.length = n)
    (h : ∀ x ∈ l, x ∈ S ∨ x = 1) (e : l.prod = g)
    (low : ∀ l' : List G, l'.length < n → (∀ x ∈ l', x ∈ S) → l'.prod ≠ g) : len S g = n := by
  obtain ⟨h1, l', h2, h3⟩ := len_le S g l h e
  have ne : {n | ∃ l : List G, l.length = n ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = g}.Nonempty :=
    ⟨l'.length, l', rfl, h2, h3⟩
  refine le_antisymm (hl ▸ h1) (le_csInf ne ?_)
  rintro m ⟨k, rfl, hk, hp⟩
  by_contra hc
  exact low k (by omega) hk hp

end Words

section Length
variable {F : Type*} [Field F] [DecidableEq F]

/-- The transvections of `SL₂(F)`. -/
def TS (F : Type*) [Field F] : Set SL(2,F) := {t | IsTrans t}

/-- The elementary transvections of `SL₂(F)`. -/
def ES (F : Type*) [Field F] : Set SL(2,F) :=
  {t | ∃ (i j : Fin 2) (h : i ≠ j) (x : F), x ≠ 0 ∧ t = E h x}

/-- The value of `ℓ`. -/
def fT (g : SL(2,F)) : ℕ :=
  if g = 1 then 0 else if g.val 0 0 + g.val 1 1 = 2 then 1
  else if g.val = !![-1, 0; 0, -1] then 3 else 2

def Ux (x : F) : SL(2,F) := ⟨!![1, x; 0, 1], by rw [det_fin_two_of]; ring⟩
def Ly (y : F) : SL(2,F) := ⟨!![1, 0; y, 1], by rw [det_fin_two_of]; ring⟩

lemma Ux_zero : Ux (0:F) = 1 := by apply sl_ext <;> simp [Ux]
lemma Ly_zero : Ly (0:F) = 1 := by apply sl_ext <;> simp [Ly]

lemma E01 (x : F) : E h01 x = Ux x := by
  apply sl_ext <;> simp [Ux, E, SpecialLinearGroup.transvection, Matrix.transvection, single,
    Matrix.one_apply]
lemma E10 (x : F) : E h10 x = Ly x := by
  apply sl_ext <;> simp [Ly, E, SpecialLinearGroup.transvection, Matrix.transvection, single,
    Matrix.one_apply]

lemma ES_iff (t : SL(2,F)) : t ∈ ES F ↔ ∃ x : F, x ≠ 0 ∧ (t = Ux x ∨ t = Ly x) := by
  constructor
  · rintro ⟨i, j, h, x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · exact Or.inl (E01 x)
    · exact Or.inr (E10 x)
    · exact absurd rfl h
  · rintro ⟨x, hx, rfl | rfl⟩
    · exact ⟨0, 1, h01, x, hx, (E01 x).symm⟩
    · exact ⟨1, 0, h10, x, hx, (E10 x).symm⟩

lemma Ux_mem (x : F) : Ux x ∈ ES F ∨ Ux x = 1 := by
  by_cases h : x = 0
  · exact Or.inr (h ▸ Ux_zero)
  · exact Or.inl ((ES_iff _).mpr ⟨x, h, Or.inl rfl⟩)
lemma Ly_mem (x : F) : Ly x ∈ ES F ∨ Ly x = 1 := by
  by_cases h : x = 0
  · exact Or.inr (h ▸ Ly_zero)
  · exact Or.inl ((ES_iff _).mpr ⟨x, h, Or.inr rfl⟩)

lemma ne_one_of {g : SL(2,F)} (h : g.val 0 1 ≠ 0 ∨ g.val 1 0 ≠ 0) : g ≠ 1 := by
  rintro rfl
  simp at h

lemma two_trans (g : SL(2,F)) (h1 : g ≠ 1) (h2 : g.val 0 0 + g.val 1 1 ≠ 2)
    (h3 : g.val ≠ !![-1, 0; 0, -1]) : ∃ s t : SL(2,F), IsTrans s ∧ IsTrans t ∧ s * t = g := by
  have hd := entries g
  have mk : ∀ s : SL(2,F), IsTrans s → (s⁻¹ * g).val 0 0 + (s⁻¹ * g).val 1 1 = 2 →
      s⁻¹ * g ≠ 1 → ∃ s t : SL(2,F), IsTrans s ∧ IsTrans t ∧ s * t = g :=
    fun s hs tr ne => ⟨s, s⁻¹ * g, hs, (isTrans_iff _).mpr ⟨ne, tr⟩, mul_inv_cancel_left _ _⟩
  have inv : ∀ (a b c d : F) (h : (!![a, b; c, d]).det = 1),
      ((⟨!![a,b;c,d], h⟩ : SL(2,F))⁻¹ : SL(2,F)).val = !![d, -b; -c, a] :=
    fun a b c d _ => adjugate_fin_two_of a b c d
  have val : ∀ x y : SL(2,F), (x * y).val = x.val * y.val := fun _ _ => rfl
  by_cases hc : g.val 1 0 ≠ 0
  · set x := (g.val 0 0 + g.val 1 1 - 2) / g.val 1 0 with hx
    have x0 : x ≠ 0 := div_ne_zero (sub_ne_zero.mpr h2) hc
    have xc : x * g.val 1 0 = g.val 0 0 + g.val 1 1 - 2 := div_mul_cancel₀ _ hc
    have sx : IsTrans (Ux x) := by
      rw [isTrans_iff]
      exact ⟨ne_one_of (Or.inl (by simpa [Ux] using x0)), by simp [Ux, one_add_one_eq_two]⟩
    have m : ((Ux x)⁻¹ * g).val = !![1, -x; 0, 1] * g.val := by
      rw [val, show (Ux x)⁻¹.val = !![1, -x; -0, 1] from inv _ _ _ _ _, neg_zero]
    refine mk (Ux x) sx ?_ (ne_one_of (Or.inr ?_))
    · rw [m]; simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination -xc
    · rw [m]; simpa [Matrix.mul_apply, Fin.sum_univ_two] using hc
  rw [not_not] at hc
  by_cases hb : g.val 0 1 ≠ 0
  · set y := (g.val 0 0 + g.val 1 1 - 2) / g.val 0 1 with hy
    have y0 : y ≠ 0 := div_ne_zero (sub_ne_zero.mpr h2) hb
    have yb : y * g.val 0 1 = g.val 0 0 + g.val 1 1 - 2 := div_mul_cancel₀ _ hb
    have sy : IsTrans (Ly y) := by
      rw [isTrans_iff]
      exact ⟨ne_one_of (Or.inr (by simpa [Ly] using y0)), by simp [Ly, one_add_one_eq_two]⟩
    have m : ((Ly y)⁻¹ * g).val = !![1, 0; -y, 1] * g.val := by
      rw [val, show (Ly y)⁻¹.val = !![1, -0; -y, 1] from inv _ _ _ _ _, neg_zero]
    refine mk (Ly y) sy ?_ (ne_one_of (Or.inl ?_))
    · rw [m]; simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination -yb
    · rw [m]; simpa [Matrix.mul_apply, Fin.sum_univ_two] using hb
  rw [not_not] at hb
  rw [hb, hc, mul_zero, sub_zero] at hd
  have ad : g.val 0 0 - g.val 1 1 ≠ 0 := by
    intro e
    rw [sub_eq_zero] at e
    rw [← e] at hd
    rcases mul_self_eq_one_iff.mp hd with h | h
    · apply h1
      apply sl_ext <;> simp [h, hb, hc, ← e]
    · apply h3
      ext i j; fin_cases i <;> fin_cases j <;> simp [h, hb, hc, ← e]
  have d0 : g.val 1 1 ≠ 0 := fun e => by rw [e, mul_zero] at hd; exact zero_ne_one hd
  set p := (g.val 0 0 + g.val 1 1 - 2) / (g.val 0 0 - g.val 1 1) with hp
  have pe : p * (g.val 0 0 - g.val 1 1) = g.val 0 0 + g.val 1 1 - 2 := div_mul_cancel₀ _ ad
  have det1 : (!![1 + p, 1; -p ^ 2, 1 - p]).det = 1 := by rw [det_fin_two_of]; ring
  let s : SL(2,F) := ⟨_, det1⟩
  have ss : IsTrans s := by
    rw [isTrans_iff]
    refine ⟨ne_one_of (Or.inl (by simp [s])), ?_⟩
    change (1 + p) + (1 - p) = 2
    ring
  have m : (s⁻¹ * g).val = !![1 - p, -1; - -p ^ 2, 1 + p] * g.val := by
    rw [val, show s⁻¹.val = _ from inv _ _ _ _ det1]
  refine mk s ss ?_ (ne_one_of (Or.inl ?_))
  · rw [m]; simp [Matrix.mul_apply, Fin.sum_univ_two, hb, hc]; linear_combination -pe
  · rw [m]; simpa [Matrix.mul_apply, Fin.sum_univ_two, hb] using d0

lemma len_T (g : SL(2,F)) : len (TS F) g = fT g := by
  have len0 : ∀ l : List SL(2,F), l.length < 1 → l.prod = 1 := by
    intro l hl
    rw [List.length_eq_zero_iff.mp (by omega : l.length = 0)]; rfl
  have one_le : ∀ (h : g ≠ 1), ∀ l : List SL(2,F), l.length < 1 → l.prod ≠ g :=
    fun h l hl e => h (e ▸ len0 l hl)
  have two_le : g ≠ 1 → ¬ IsTrans g → ∀ l : List SL(2,F), l.length < 2 →
      (∀ x ∈ l, x ∈ TS F) → l.prod ≠ g := by
    intro h nt l hl hm e
    match l, hl, hm, e with
    | [], _, _, e => exact h (e ▸ rfl)
    | [a], _, hm, e =>
      have : a = g := by simpa using e
      exact nt (this ▸ hm a (by simp))
  unfold fT
  split_ifs with h1 h2 h3
  · exact len_eq _ _ 0 [] rfl (by simp) (by simp [h1]) (by intro l hl; omega)
  · have t : IsTrans g := (isTrans_iff g).mpr ⟨h1, h2⟩
    exact len_eq _ _ 1 [g] rfl (by simp [TS, t]) (by simp) (fun l hl _ => one_le h1 l hl)
  · have two : (2:F) ≠ 0 := by
      intro e
      apply h2
      rw [h3, e]
      simp
      linear_combination -e
    have neg : (-1 : SL(2,F)) = g := by
      apply Subtype.ext
      rw [h3]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    set t := Ux (1:F) with ht
    have tt : IsTrans t := by
      rw [isTrans_iff]
      exact ⟨ne_one_of (Or.inl (by simp [t, Ux])), by simp [t, Ux, one_add_one_eq_two]⟩
    have tv' : t⁻¹.val = !![1, -1; 0, 1] := by
      rw [Matrix.SpecialLinearGroup.coe_inv]
      change adjugate !![(1:F), 1; 0, 1] = _
      rw [adjugate_fin_two_of, neg_zero]
    have mv : (-(t⁻¹)).val = !![-1, 1; 0, -1] := by
      rw [Matrix.SpecialLinearGroup.coe_neg, tv']
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have tr : (-1 : F) + -1 ≠ 2 := by
      intro e
      have : (2:F) * 2 = 0 := by linear_combination -e
      exact two (mul_self_eq_zero.mp this)
    obtain ⟨a, b, ha, hb, hab⟩ := two_trans (-(t⁻¹))
      (ne_one_of (Or.inl (by rw [mv]; simp))) (by rw [mv]; simpa using tr)
      (by
        rw [mv]
        intro e
        have := congrFun (congrFun e 0) 1
        simp at this)
    refine len_eq _ _ 3 [t, a, b] rfl ?_ ?_ ?_
    · simp [TS, tt, ha, hb]
    · simp [hab, neg]
    · intro l hl hm e
      have nt : ¬ IsTrans g := fun h => h2 ((isTrans_iff g).mp h).2
      match l, hl, hm, e with
      | [], _, _, e => exact h1 (e ▸ rfl)
      | [a], _, hm, e =>
        have : a = g := by simpa using e
        exact nt (this ▸ hm a (by simp))
      | [a, b], _, hm, e =>
        have e' : a * b = g := by simpa using e
        have hb : b = -(a⁻¹) := by
          have : a⁻¹ * g = b := by rw [← e', inv_mul_cancel_left]
          rw [← this, ← neg, mul_neg, mul_one]
        have ta := ((isTrans_iff a).mp (hm a (by simp))).2
        have tb := ((isTrans_iff b).mp (hm b (by simp))).2
        rw [hb, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two] at tb
        simp at tb
        have : (2:F) * 2 = 0 := by linear_combination -tb - ta
        exact two (mul_self_eq_zero.mp this)
  · have nt : ¬ IsTrans g := fun h => h2 ((isTrans_iff g).mp h).2
    obtain ⟨a, b, ha, hb, hab⟩ := two_trans g h1 h2 h3
    exact len_eq _ _ 2 [a, b] rfl (by simp [TS, ha, hb]) (by simp [hab]) (two_le h1 nt)

/-- The value of `ℓ_e`. -/
def fE (g : SL(2,F)) : ℕ :=
  if g = 1 then 0
  else if g.val 0 0 = 1 ∧ g.val 1 1 = 1 ∧ (g.val 0 1 = 0 ∨ g.val 1 0 = 0) then 1
  else if g.val 0 1 ≠ 0 ∧ g.val 1 0 ≠ 0 ∧ (g.val 0 0 = 1 ∨ g.val 1 1 = 1) then 2
  else if g.val 0 1 = 0 ∧ g.val 1 0 = 0 then 4 else 3

lemma fE_le2 {g : SL(2,F)} (h : g = 1 ∨
    (g.val 0 0 = 1 ∧ g.val 1 1 = 1 ∧ (g.val 0 1 = 0 ∨ g.val 1 0 = 0)) ∨
    (g.val 0 1 ≠ 0 ∧ g.val 1 0 ≠ 0 ∧ (g.val 0 0 = 1 ∨ g.val 1 1 = 1))) : fE g ≤ 2 := by
  unfold fE
  split_ifs <;> first | omega | (exfalso; rcases h with h | h | h <;> contradiction)

lemma two_elem (a b : SL(2,F)) (ha : ∃ x, a = Ux x ∨ a = Ly x) (hb : ∃ x, b = Ux x ∨ b = Ly x) :
    fE (a * b) ≤ 2 := by
  apply fE_le2
  have val : (a*b).val = a.val * b.val := rfl
  obtain ⟨x, rfl | rfl⟩ := ha <;> obtain ⟨y, rfl | rfl⟩ := hb
  · exact Or.inr (Or.inl (by rw [val]; simp [Ux, Matrix.mul_apply, Fin.sum_univ_two]))
  · by_cases hx : x = 0
    · exact Or.inr (Or.inl (by rw [val]; simp [Ux, Ly, hx, Matrix.mul_apply, Fin.sum_univ_two]))
    by_cases hy : y = 0
    · exact Or.inr (Or.inl (by rw [val]; simp [Ux, Ly, hy, Matrix.mul_apply, Fin.sum_univ_two]))
    exact Or.inr (Or.inr (by rw [val]; simp [Ux, Ly, hx, hy, Matrix.mul_apply, Fin.sum_univ_two]))
  · by_cases hx : x = 0
    · exact Or.inr (Or.inl (by rw [val]; simp [Ux, Ly, hx, Matrix.mul_apply, Fin.sum_univ_two]))
    by_cases hy : y = 0
    · exact Or.inr (Or.inl (by rw [val]; simp [Ux, Ly, hy, Matrix.mul_apply, Fin.sum_univ_two]))
    exact Or.inr (Or.inr (by rw [val]; simp [Ux, Ly, hx, hy, Matrix.mul_apply, Fin.sum_univ_two]))
  · exact Or.inr (Or.inl (by rw [val]; simp [Ly, Matrix.mul_apply, Fin.sum_univ_two]))

lemma three_elem (a b c : SL(2,F)) (ha : ∃ x, a = Ux x ∨ a = Ly x)
    (hb : ∃ x, b = Ux x ∨ b = Ly x) (hc : ∃ x, c = Ux x ∨ c = Ly x)
    (h01' : (a*b*c).val 0 1 = 0) (h10' : (a*b*c).val 1 0 = 0) : a*b*c = 1 := by
  have val : (a*b*c).val = a.val * b.val * c.val := rfl
  apply sl_ext
  all_goals
    rw [val] at h01' h10' ⊢
    obtain ⟨x, rfl | rfl⟩ := ha <;> obtain ⟨y, rfl | rfl⟩ := hb <;>
      obtain ⟨z, rfl | rfl⟩ := hc <;>
      simp only [Ux, Ly, mul_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one,
        empty_val', cons_val_fin_one, Matrix.SpecialLinearGroup.coe_one, one_apply_eq, ne_eq,
        zero_ne_one, not_false_eq_true, one_apply_ne, one_ne_zero, mul_one, one_mul, mul_zero,
        zero_mul, add_zero, zero_add] at h01' h10' ⊢ <;> grind

lemma len_E (g : SL(2,F)) : len (ES F) g = fE g := by
  have shape : ∀ x : SL(2,F), x ∈ ES F → ∃ y, x = Ux y ∨ x = Ly y := by
    intro x hx
    obtain ⟨y, _, h⟩ := (ES_iff x).mp hx
    exact ⟨y, h⟩
  have one : ∃ y : F, (1 : SL(2,F)) = Ux y ∨ (1 : SL(2,F)) = Ly y := ⟨0, Or.inl Ux_zero.symm⟩
  -- products of at most two, resp. three, elementary transvections
  have low2 : ∀ l : List SL(2,F), l.length ≤ 2 → (∀ x ∈ l, x ∈ ES F) → fE l.prod ≤ 2 := by
    intro l hl hm
    match l, hl, hm with
    | [], _, _ => simpa using two_elem 1 1 one one
    | [a], _, hm => simpa using two_elem a 1 (shape a (hm a (by simp))) one
    | [a, b], _, hm =>
      simpa using two_elem a b (shape a (hm a (by simp))) (shape b (hm b (by simp)))
  have fE1 : ∀ x : SL(2,F), x ∈ ES F → fE x = 1 := by
    intro x hx
    obtain ⟨y, hy, h | h⟩ := (ES_iff x).mp hx
    · have : x ≠ 1 := h ▸ ne_one_of (Or.inl (by simpa [Ux] using hy))
      rw [fE, if_neg this, if_pos (by simp [h, Ux])]
    · have : x ≠ 1 := h ▸ ne_one_of (Or.inr (by simpa [Ly] using hy))
      rw [fE, if_neg this, if_pos (by simp [h, Ly])]
  have low1 : ∀ l : List SL(2,F), l.length ≤ 1 → (∀ x ∈ l, x ∈ ES F) → fE l.prod ≤ 1 := by
    intro l hl hm
    match l, hl, hm with
    | [], _, _ => simp [fE]
    | [a], _, hm => simp [fE1 a (hm a (by simp))]
  have low0 : ∀ l : List SL(2,F), l.length ≤ 0 → fE l.prod = 0 := by
    intro l hl
    rw [List.length_eq_zero_iff.mp (by omega : l.length = 0)]; simp [fE]
  unfold fE
  split_ifs with h1 h2 h3 h4
  · exact len_eq _ _ 0 [] rfl (by simp) (by simp [h1]) (by intro l hl; omega)
  · have m : g ∈ ES F := by
      rw [ES_iff]
      obtain ⟨a, d, o⟩ := h2
      rcases o with b | c
      · refine ⟨g.val 1 0, fun c => h1 ?_, Or.inr ?_⟩
        · apply sl_ext <;> simp [a, b, c, d]
        · apply sl_ext <;> simp [Ly, a, b, d]
      · refine ⟨g.val 0 1, fun b => h1 ?_, Or.inl ?_⟩
        · apply sl_ext <;> simp [a, b, c, d]
        · apply sl_ext <;> simp [Ux, a, c, d]
    refine len_eq _ _ 1 [g] rfl (by simp [m]) (by simp) (fun l hl _ e => h1 ?_)
    rw [List.length_eq_zero_iff.mp (by omega : l.length = 0)] at e
    exact e.symm
  · have f2 : fE g = 2 := by rw [fE, if_neg h1, if_neg h2, if_pos h3]
    have low : ∀ l : List SL(2,F), l.length < 2 → (∀ x ∈ l, x ∈ ES F) → l.prod ≠ g := by
      intro l hl hm e
      have := low1 l (by omega) hm
      rw [e] at this; omega
    have hd := entries g
    obtain ⟨b0, c0, ad⟩ := h3
    rcases ad with a | d
    · refine len_eq _ _ 2 [Ly (g.val 1 0), Ux (g.val 0 1)] rfl ?_ ?_ low
      · simpa using ⟨Ly_mem _, Ux_mem _⟩
      · simp only [List.prod_cons, List.prod_nil, mul_one]
        have val : (Ly (g.val 1 0) * Ux (g.val 0 1)).val =
            !![1, 0; g.val 1 0, 1] * !![1, g.val 0 1; 0, 1] := rfl
        rw [a, one_mul] at hd
        apply sl_ext <;> rw [val] <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a]
        linear_combination -hd
    · refine len_eq _ _ 2 [Ux (g.val 0 1), Ly (g.val 1 0)] rfl ?_ ?_ low
      · simpa using ⟨Ux_mem _, Ly_mem _⟩
      · simp only [List.prod_cons, List.prod_nil, mul_one]
        have val : (Ux (g.val 0 1) * Ly (g.val 1 0)).val =
            !![1, g.val 0 1; 0, 1] * !![1, 0; g.val 1 0, 1] := rfl
        rw [d, mul_one] at hd
        apply sl_ext <;> rw [val] <;> simp [Matrix.mul_apply, Fin.sum_univ_two, d]
        linear_combination -hd
  · -- diagonal, not the identity
    have f4 : fE g = 4 := by rw [fE, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
    obtain ⟨b0, c0⟩ := h4
    have hd := entries g
    rw [b0, c0, mul_zero, sub_zero] at hd
    have a0 : g.val 0 0 ≠ 0 := fun e => by rw [e, zero_mul] at hd; exact zero_ne_one hd
    have a1 : g.val 0 0 ≠ 1 := by
      intro e
      rw [e, one_mul] at hd
      exact h1 (by apply sl_ext <;> simp [e, hd, b0, c0])
    set h := g * Ux (-1 : F) with hh
    have val : h.val = g.val * !![1, -1; 0, 1] := rfl
    have e00 : h.val 0 0 = g.val 0 0 := by simp [val, Matrix.mul_apply, Fin.sum_univ_two, b0]
    have e01 : h.val 0 1 = -(g.val 0 0) := by simp [val, Matrix.mul_apply, Fin.sum_univ_two, b0]
    have e10 : h.val 1 0 = 0 := by simp [val, Matrix.mul_apply, Fin.sum_univ_two, c0]
    have e11 : h.val 1 1 = g.val 1 1 := by simp [val, Matrix.mul_apply, Fin.sum_univ_two, c0]
    have b' : h.val 0 1 ≠ 0 := by rw [e01]; exact neg_ne_zero.mpr a0
    set x := (h.val 1 1 - 1) / h.val 0 1 with hx
    set y := (h.val 0 0 - 1) / h.val 0 1 with hy
    have form : Ly x * Ux (h.val 0 1) * Ly y = h := by
      have v : (Ly x * Ux (h.val 0 1) * Ly y).val =
          !![1, 0; x, 1] * !![1, h.val 0 1; 0, 1] * !![1, 0; y, 1] := rfl
      have hd' := entries h
      rw [e10, mul_zero, sub_zero] at hd'
      apply sl_ext <;> rw [v] <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy, e10] <;>
        field_simp <;> first | ring1 | linear_combination -hd' | linear_combination hd' |
          linear_combination (2 : F) * hd' | linear_combination (-2 : F) * hd'
    have word : [Ly x, Ux (h.val 0 1), Ly y, Ux 1].prod = g := by
      simp only [List.prod_cons, List.prod_nil, mul_one]
      rw [← mul_assoc, ← mul_assoc, form, hh, mul_assoc]
      have : Ux (-1 : F) * Ux 1 = 1 := by
        have v : (Ux (-1 : F) * Ux 1).val = !![1, -1; 0, 1] * !![1, 1; 0, 1] := rfl
        apply sl_ext <;> rw [v] <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, mul_one]
    refine len_eq _ _ 4 _ rfl ?_ word ?_
    · simpa using ⟨Ly_mem _, Ux_mem _, Ly_mem _, Ux_mem _⟩
    · intro l hl hm e
      by_cases h2l : l.length ≤ 2
      · have := low2 l h2l hm
        rw [e] at this; omega
      match l, hl, h2l, hm, e with
      | [], _, h, _, _ => simp at h
      | [_], _, h, _, _ => simp at h
      | [_, _], _, h, _, _ => simp at h
      | [a, b, c], _, _, hm, e =>
        have e' : a * b * c = g := by simpa [mul_assoc] using e
        have := three_elem a b c (shape a (hm a (by simp))) (shape b (hm b (by simp)))
          (shape c (hm c (by simp))) (e' ▸ b0) (e' ▸ c0)
        exact h1 (e' ▸ this)
  · have f3 : fE g = 3 := by rw [fE, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
    have low : ∀ l : List SL(2,F), l.length < 3 → (∀ x ∈ l, x ∈ ES F) → l.prod ≠ g := by
      intro l hl hm e
      have := low2 l (by omega) hm
      rw [e] at this; omega
    have hd := entries g
    by_cases c0 : g.val 1 0 ≠ 0
    · refine len_eq _ _ 3 [Ux ((g.val 0 0 - 1) / g.val 1 0), Ly (g.val 1 0),
        Ux ((g.val 1 1 - 1) / g.val 1 0)] rfl ?_ ?_ low
      · simpa using ⟨Ux_mem _, Ly_mem _, Ux_mem _⟩
      · simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
        have v : ∀ x y z : F, (Ux x * Ly y * Ux z).val =
            !![1, x; 0, 1] * !![1, 0; y, 1] * !![1, z; 0, 1] := fun _ _ _ => rfl
        apply sl_ext <;> rw [v] <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          field_simp <;> first | ring1 | linear_combination hd | linear_combination -hd
    · rw [not_not] at c0
      have b0 : g.val 0 1 ≠ 0 := fun e => h4 ⟨e, c0⟩
      refine len_eq _ _ 3 [Ly ((g.val 1 1 - 1) / g.val 0 1), Ux (g.val 0 1),
        Ly ((g.val 0 0 - 1) / g.val 0 1)] rfl ?_ ?_ low
      · simpa using ⟨Ly_mem _, Ux_mem _, Ly_mem _⟩
      · simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
        have v : ∀ x y z : F, (Ly x * Ux y * Ly z).val =
            !![1, 0; x, 1] * !![1, y; 0, 1] * !![1, 0; z, 1] := fun _ _ _ => rfl
        apply sl_ext <;> rw [v] <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          field_simp <;> first | ring1 | linear_combination hd | linear_combination -hd

lemma count_fE [Finite F] :
    Nat.card {g : SL(2,F) // fE g = 0} = 1 ∧
    Nat.card {g : SL(2,F) // fE g = 1} = 2 * (Nat.card F - 1) ∧
    Nat.card {g : SL(2,F) // fE g = 2} = 2 * (Nat.card F - 1) ^ 2 ∧
    Nat.card {g : SL(2,F) // fE g = 4} = Nat.card F - 2 := by
  have e0 : ∀ g : SL(2,F), fE g = 0 ↔ g = 1 := by
    intro g; unfold fE; split_ifs <;> simp [*]
  have e1 : ∀ g : SL(2,F), fE g = 1 ↔ g ≠ 1 ∧
      (g.val 0 0 = 1 ∧ g.val 1 1 = 1 ∧ (g.val 0 1 = 0 ∨ g.val 1 0 = 0)) := by
    intro g
    constructor
    · intro h
      unfold fE at h
      split_ifs at h with a b <;> first | exact ⟨a, b⟩ | (exfalso; omega)
    · rintro ⟨a, b⟩
      rw [fE, if_neg a, if_pos b]
  have e2 : ∀ g : SL(2,F), fE g = 2 ↔
      (g.val 0 1 ≠ 0 ∧ g.val 1 0 ≠ 0 ∧ (g.val 0 0 = 1 ∨ g.val 1 1 = 1)) := by
    intro g
    have n1 : g = 1 → g.val 0 1 = 0 := by rintro rfl; simp
    unfold fE; split_ifs with a b c d
    · simp [n1 a]
    · constructor
      · intro h; omega
      · rintro ⟨x, y, -⟩
        exact (b.2.2.elim x y).elim
    · simp [c]
    · simp [c]
    · simp [c]
  have e4 : ∀ g : SL(2,F), fE g = 4 ↔ g ≠ 1 ∧ g.val 0 1 = 0 ∧ g.val 1 0 = 0 := by
    intro g
    have hd := entries g
    unfold fE; split_ifs with a b c d
    · simp [a]
    · constructor
      · intro h; omega
      · rintro ⟨-, x, y⟩
        exfalso
        exact a (by apply sl_ext <;> simp [b.1, b.2.1, x, y])
    · simp [c.1]
    · simp [a, d]
    · simp [d]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight e0)]
    exact Nat.card_unique
  · have ux : ∀ x : F, x ≠ 0 → fE (Ux x) = 1 := by
      intro x hx
      rw [e1]
      exact ⟨ne_one_of (Or.inl (by simpa [Ux] using hx)), by simp [Ux]⟩
    have ly : ∀ x : F, x ≠ 0 → fE (Ly x) = 1 := by
      intro x hx
      rw [e1]
      exact ⟨ne_one_of (Or.inr (by simpa [Ly] using hx)), by simp [Ly]⟩
    have eq : Fˣ ⊕ Fˣ ≃ {g : SL(2,F) // fE g = 1} := by
      refine Equiv.ofBijective (Sum.elim (fun x => ⟨Ux x, ux _ x.ne_zero⟩)
        (fun y => ⟨Ly y, ly _ y.ne_zero⟩)) ⟨?_, ?_⟩
      · rintro (x | x) (y | y) h <;> have h' := congrArg (fun g => g.1.val) h
        · have := congrFun (congrFun h' 0) 1
          simp [Ux] at this
          exact congrArg _ (Units.ext this)
        · have := congrFun (congrFun h' 0) 1
          simp [Ux, Ly] at this
        · have := congrFun (congrFun h' 1) 0
          simp [Ux, Ly] at this
        · have := congrFun (congrFun h' 1) 0
          simp [Ly] at this
          exact congrArg _ (Units.ext this)
      · rintro ⟨g, hg⟩
        rw [e1] at hg
        obtain ⟨n, a, d, o⟩ := hg
        rcases o with b | c
        · have c : g.val 1 0 ≠ 0 := fun c => n (by apply sl_ext <;> simp [a, b, c, d])
          refine ⟨Sum.inr (Units.mk0 _ c), Subtype.ext ?_⟩
          apply sl_ext <;> simp [Ly, a, b, d]
        · have b : g.val 0 1 ≠ 0 := fun b => n (by apply sl_ext <;> simp [a, b, c, d])
          refine ⟨Sum.inl (Units.mk0 _ b), Subtype.ext ?_⟩
          apply sl_ext <;> simp [Ux, a, c, d]
    rw [← Nat.card_congr eq, Nat.card_sum, Nat.card_units]; omega
  · let M : Bool → Fˣ → Fˣ → SL(2,F) := fun s b c =>
      if s then ⟨!![1 + (b:F) * c, b; c, 1], by rw [det_fin_two_of]; ring⟩
      else ⟨!![1, b; c, 1 + (b:F) * c], by rw [det_fin_two_of]; ring⟩
    have m01 : ∀ s b c, (M s b c).val 0 1 = b := by intro s b c; cases s <;> simp [M]
    have m10 : ∀ s b c, (M s b c).val 1 0 = c := by intro s b c; cases s <;> simp [M]
    have mem : ∀ s b c, fE (M s b c) = 2 := by
      intro s b c
      rw [e2, m01, m10]
      exact ⟨b.ne_zero, c.ne_zero, by cases s <;> simp [M]⟩
    have eq : Bool × Fˣ × Fˣ ≃ {g : SL(2,F) // fE g = 2} := by
      refine Equiv.ofBijective (fun p => ⟨M p.1 p.2.1 p.2.2, mem _ _ _⟩) ⟨?_, ?_⟩
      · rintro ⟨s, b, c⟩ ⟨s', b', c'⟩ h
        have h' : M s b c = M s' b' c' := congrArg Subtype.val h
        have hb : b = b' := Units.ext (by rw [← m01 s b c, h', m01])
        have hc : c = c' := Units.ext (by rw [← m10 s b c, h', m10])
        subst hb hc
        have ne : (b:F) * c ≠ 0 := mul_ne_zero b.ne_zero c.ne_zero
        have : s = s' := by
          have := congrArg (fun g : SL(2,F) => g.val 0 0) h'
          cases s <;> cases s' <;> simp [M] at this ⊢
        subst this; rfl
      · rintro ⟨g, hg⟩
        rw [e2] at hg
        obtain ⟨b, c, ad⟩ := hg
        have hd := entries g
        rcases ad with a | d
        · refine ⟨(false, Units.mk0 _ b, Units.mk0 _ c), Subtype.ext ?_⟩
          rw [a, one_mul] at hd
          apply sl_ext <;> simp [M, a]
          linear_combination -hd
        · refine ⟨(true, Units.mk0 _ b, Units.mk0 _ c), Subtype.ext ?_⟩
          rw [d, mul_one] at hd
          apply sl_ext <;> simp [M, d]
          linear_combination -hd
    rw [← Nat.card_congr eq, Nat.card_prod, Nat.card_prod, Nat.card_units,
      Nat.card_eq_fintype_card, Fintype.card_bool, pow_two]
  · have mk : ∀ a : {a : F // a ≠ 0 ∧ a ≠ 1}, (!![a.1, 0; 0, a.1⁻¹]).det = 1 := by
      intro a
      rw [det_fin_two_of, mul_inv_cancel₀ a.2.1]; ring
    have mem : ∀ a, fE (⟨_, mk a⟩ : SL(2,F)) = 4 := by
      intro a
      refine (e4 _).mpr ?_
      refine ⟨fun h => a.2.2 ?_, by simp, by simp⟩
      exact congrArg (fun g : SL(2,F) => g.val 0 0) h
    have eq : {a : F // a ≠ 0 ∧ a ≠ 1} ≃ {g : SL(2,F) // fE g = 4} := by
      refine Equiv.ofBijective (fun a => ⟨⟨_, mk a⟩, mem a⟩) ⟨?_, ?_⟩
      · intro a b h
        exact Subtype.ext (congrArg (fun g : {g : SL(2,F) // fE g = 4} => g.1.val 0 0) h)
      · rintro ⟨g, hg⟩
        rw [e4] at hg
        obtain ⟨n, b, c⟩ := hg
        have hd := entries g
        rw [b, c, mul_zero, sub_zero] at hd
        have a0 : g.val 0 0 ≠ 0 := fun e => by rw [e, zero_mul] at hd; exact zero_ne_one hd
        have a1 : g.val 0 0 ≠ 1 := by
          intro e
          rw [e, one_mul] at hd
          exact n (by apply sl_ext <;> simp [e, hd, b, c])
        refine ⟨⟨g.val 0 0, a0, a1⟩, Subtype.ext ?_⟩
        apply sl_ext <;> simp [b, c]
        exact inv_eq_of_mul_eq_one_right hd
    rw [← Nat.card_congr eq]
    have s : {a : F | a ≠ 0 ∧ a ≠ 1} = ({0, 1} : Set F)ᶜ := by
      ext a; simp
    change Nat.card ({a : F | a ≠ 0 ∧ a ≠ 1} : Set F) = _
    rw [s, Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_pair zero_ne_one]

end Length

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma T3 : ∀ k : Fin 4, Fintype.card {g : SL(2, ZMod 3) // fT g = k.1} = ![1, 8, 14, 1] k := by
  decide +kernel
lemma T5 : ∀ k : Fin 4, Fintype.card {g : SL(2, ZMod 5) // fT g = k.1} = ![1, 24, 94, 1] k := by
  decide +kernel
lemma E3 : ∀ k : Fin 5, Fintype.card {g : SL(2, ZMod 3) // fE g = k.1} = ![1, 4, 8, 10, 1] k := by
  decide +kernel
lemma E5 : ∀ k : Fin 5, Fintype.card {g : SL(2, ZMod 5) // fE g = k.1} = ![1, 8, 32, 76, 3] k := by
  decide +kernel
lemma four3 : ∀ g : SL(2, ZMod 3), fE g = 4 ↔ g.val = !![-1, 0; 0, -1] := by decide +kernel
lemma four5 : ∀ g : SL(2, ZMod 5), fE g = 4 ↔
    g.val = !![2, 0; 0, 3] ∨ g.val = !![3, 0; 0, 2] ∨ g.val = !![-1, 0; 0, -1] := by
  decide +kernel

open Classical in
/-- x.grp.linear.transvections.17.solution. `len S g` is the least number of members of `S` with
product `g`; `TS` are the transvections and `ES` the elementary transvections of `SL₂`. -/
theorem t17 :
    (∀ (k : Fin 4), Nat.card {g : SL(2, ZMod 3) // len (TS (ZMod 3)) g = k.1} = ![1, 8, 14, 1] k) ∧
    (∀ (k : Fin 4), Nat.card {g : SL(2, ZMod 5) // len (TS (ZMod 5)) g = k.1} = ![1, 24, 94, 1] k) ∧
    (∀ (F : Type*) [Field F] [DecidableEq F] (g : SL(2,F)),
      (∃ l : List SL(2,F), l.length = len (TS F) g ∧ (∀ x ∈ l, IsTrans x) ∧ l.prod = g) ∧
      len (TS F) g = (if g = 1 then 0 else if IsTrans g then 1
        else if g.val = !![-1, 0; 0, -1] then 3 else 2)) ∧
    (∀ (F : Type*) [Field F] [DecidableEq F] (g : SL(2,F)),
      (∃ l : List SL(2,F), l.length = len (ES F) g ∧ (∀ x ∈ l, x ∈ ES F) ∧ l.prod = g) ∧
      len (ES F) g = (if g = 1 then 0
        else if g.val 0 0 = 1 ∧ g.val 1 1 = 1 ∧ (g.val 0 1 = 0 ∨ g.val 1 0 = 0) then 1
        else if g.val 0 1 ≠ 0 ∧ g.val 1 0 ≠ 0 ∧ (g.val 0 0 = 1 ∨ g.val 1 1 = 1) then 2
        else if g.val 0 1 = 0 ∧ g.val 1 0 = 0 then 4 else 3)) ∧
    (∀ (F : Type*) [Field F] [DecidableEq F] [Finite F],
      Nat.card {g : SL(2,F) // len (ES F) g = 0} = 1 ∧
      Nat.card {g : SL(2,F) // len (ES F) g = 1} = 2 * (Nat.card F - 1) ∧
      Nat.card {g : SL(2,F) // len (ES F) g = 2} = 2 * (Nat.card F - 1) ^ 2 ∧
      Nat.card {g : SL(2,F) // len (ES F) g = 4} = Nat.card F - 2) ∧
    (∀ (k : Fin 5), Nat.card {g : SL(2, ZMod 3) // len (ES (ZMod 3)) g = k.1} =
      ![1, 4, 8, 10, 1] k) ∧
    (∀ (k : Fin 5), Nat.card {g : SL(2, ZMod 5) // len (ES (ZMod 5)) g = k.1} =
      ![1, 8, 32, 76, 3] k) ∧
    (∀ g : SL(2, ZMod 3), len (ES (ZMod 3)) g = 4 ↔ g.val = !![-1, 0; 0, -1]) ∧
    (∀ g : SL(2, ZMod 5), len (ES (ZMod 5)) g = 4 ↔
      g.val = !![2, 0; 0, 3] ∨ g.val = !![3, 0; 0, 2] ∨ g.val = !![-1, 0; 0, -1]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    simp only [len_T]; rw [Nat.card_eq_fintype_card]; exact T3 k
  · intro k
    simp only [len_T]; rw [Nat.card_eq_fintype_card]; exact T5 k
  · intro F _ _ g
    have val : len (TS F) g = (if g = 1 then 0 else if IsTrans g then 1
        else if g.val = !![-1, 0; 0, -1] then 3 else 2) := by
      by_cases h : g = 1
      · rw [len_T]; simp [fT, h]
      have : IsTrans g ↔ g.val 0 0 + g.val 1 1 = 2 := by
        rw [isTrans_iff]; exact and_iff_right h
      rw [len_T, fT]
      simp only [this, if_neg h]
    refine ⟨?_, val⟩
    have ne : {n | ∃ l : List SL(2,F), l.length = n ∧ (∀ x ∈ l, x ∈ TS F) ∧ l.prod = g}.Nonempty := by
      by_cases h : g = 1
      · exact ⟨0, [], rfl, by simp, by simp [h]⟩
      -- a positive value of `sInf` shows that the set is not empty
      apply Nat.nonempty_of_pos_sInf
      change 0 < len (TS F) g
      rw [val, if_neg h]
      split_ifs <;> omega
    exact Nat.sInf_mem ne
  · intro F _ _ g
    have val : len (ES F) g = fE g := len_E g
    refine ⟨?_, val⟩
    have ne : {n | ∃ l : List SL(2,F), l.length = n ∧ (∀ x ∈ l, x ∈ ES F) ∧ l.prod = g}.Nonempty := by
      by_cases h : g = 1
      · exact ⟨0, [], rfl, by simp, by simp [h]⟩
      apply Nat.nonempty_of_pos_sInf
      change 0 < len (ES F) g
      rw [val, fE, if_neg h]
      split_ifs <;> omega
    exact Nat.sInf_mem ne
  · intro F _ _ _
    simp only [len_E]
    exact count_fE
  · intro k
    simp only [len_E]; rw [Nat.card_eq_fintype_card]; exact E3 k
  · intro k
    simp only [len_E]; rw [Nat.card_eq_fintype_card]; exact E5 k
  · intro g
    rw [len_E]; exact four3 g
  · intro g
    rw [len_E]; exact four5 g

/-! ### Unitriangular and Heisenberg groups 1-4 -/

open Arche.Lessons.CertFour.LinEuclidean.HeisenbergGroup

/-- x.grp.linear.unitriangular-and-heisenberg.01.solution. `el a b c` is the matrix with rows
`(1,a,c)`, `(0,1,b)`, `(0,0,1)`, an element of the Heisenberg group `heis R`. -/
theorem u01 :
    (let x : heis (ZMod 5) := el 1 2 3
     let y : heis (ZMod 5) := el 4 0 1
     x * y = el 0 2 4 ∧ y * x = el 0 2 2 ∧ x⁻¹ = el 4 3 4 ∧ ⁅x, y⁆ = el 0 0 2 ∧
      x * y * x⁻¹ = el 4 0 3 ∧ x ^ 3 = el 3 1 0 ∧ orderOf x = 5 ∧
      ∀ g : heis (ZMod 5), g ≠ 1 → orderOf g = 5) ∧
    ((el 1 2 3 : heis ℤ)⁻¹ = el (-1) (-2) (-1) ∧
      ⁅(el 1 2 3 : heis ℤ), (el 4 0 1 : heis ℤ)⁆ = el 0 0 (-8) ∧
      (((-1 : ℤ) : ZMod 5) = 4 ∧ ((-2 : ℤ) : ZMod 5) = 3 ∧ ((-1 : ℤ) : ZMod 5) = 4 ∧
        ((-8 : ℤ) : ZMod 5) = 2)) ∧
    ((el 1 2 0 : heis (ZMod 3)) ^ 2 = el 2 1 2 ∧ (el 1 2 0 : heis (ZMod 3)) ^ 3 = el 0 0 0) := by
  have pw : ∀ (R : Type) [CommRing R] (a b c : R),
      (el a b c : heis R) ^ 2 = el (a+a) (b+b) (c+c+a*b) ∧
      (el a b c : heis R) ^ 3 = el (a+a+a) (b+b+b) (c+c+a*b+c+(a+a)*b) := by
    intro R _ a b c
    have h2 : (el a b c : heis R) ^ 2 = el (a+a) (b+b) (c+c+a*b) := by rw [pow_two, el_mul]
    exact ⟨h2, by rw [pow_succ, h2, el_mul]⟩
  have p5 : ∀ g : heis (ZMod 5), g ^ 5 = 1 := by
    intro g
    obtain ⟨a, b, c, rfl⟩ := exists_el g
    change (el a b c : heis (ZMod 5)) ^ (2 + 3) = 1
    rw [pow_add, (pw _ a b c).1, (pw _ a b c).2, el_mul, el_one,
      el_inj]
    have five : (5 : ZMod 5) = 0 := by decide
    refine ⟨?_, ?_, ?_⟩
    · linear_combination a * five
    · linear_combination b * five
    · linear_combination (c + 2 * a * b) * five
  have ord : ∀ g : heis (ZMod 5), g ≠ 1 → orderOf g = 5 :=
    fun g hg => orderOf_eq_prime (p5 g) hg
  have inv5 : (el 1 2 3 : heis (ZMod 5))⁻¹ = el 4 3 4 := by
    rw [el_inv, el_inj]; decide
  have comm5 : ⁅(el 1 2 3 : heis (ZMod 5)), (el 4 0 1 : heis (ZMod 5))⁆ = el 0 0 2 := by
    rw [el_comm, el_inj]; decide
  refine ⟨⟨?_, ?_, inv5, comm5, ?_, ?_, ?_, ord⟩, ⟨?_, ?_, by decide⟩, ?_, ?_⟩
  · rw [el_mul, el_inj]; decide
  · rw [el_mul, el_inj]; decide
  · rw [inv5, el_mul, el_mul, el_inj]; decide
  · rw [(pw _ _ _ _).2, el_inj]; decide
  · refine ord _ (fun h => ?_)
    rw [el_one, el_inj] at h
    exact absurd h.1 (by decide)
  · rw [el_inv, el_inj]; decide
  · rw [el_comm, el_inj]; decide
  · rw [(pw _ _ _ _).1, el_inj]; decide
  · rw [(pw _ _ _ _).2, el_inj]; decide

/-- The matrix of `U₃(ℤ/4)` with entries `v` above the diagonal. -/
def M3 (v : Fin 3 → ZMod 4) : Matrix (Fin 3) (Fin 3) (ZMod 4) :=
  !![1, v 0, v 2; 0, 1, v 1; 0, 0, 1]

/-- The matrix of `U₄(𝔽₂)` with entries `v` above the diagonal. -/
def M4 (v : Fin 6 → ZMod 2) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![1, v 0, v 1, v 2; 0, 1, v 3, v 4; 0, 0, 1, v 5; 0, 0, 0, 1]

lemma order_small {G : Type*} [Monoid G] (g : G) :
    (orderOf g = 1 ↔ g = 1) ∧ (orderOf g = 2 ↔ g ^ 2 = 1 ∧ g ≠ 1) ∧
    (orderOf g = 4 ↔ g ^ 4 = 1 ∧ g ^ 2 ≠ 1) ∧ (orderOf g = 8 ↔ g ^ 8 = 1 ∧ g ^ 4 ≠ 1) := by
  refine ⟨orderOf_eq_one_iff, orderOf_eq_prime_iff, ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨h ▸ pow_orderOf_eq_one g, pow_ne_one_of_lt_orderOf two_ne_zero (by omega)⟩
    · rintro ⟨a, b⟩
      exact orderOf_eq_prime_pow (p := 2) (n := 1) b a
  · constructor
    · intro h
      exact ⟨h ▸ pow_orderOf_eq_one g, pow_ne_one_of_lt_orderOf (by omega) (by omega)⟩
    · rintro ⟨a, b⟩
      exact orderOf_eq_prime_pow (p := 2) (n := 2) b a

lemma c3 :
    Fintype.card {v : Fin 3 → ZMod 4 // M3 v = 1} = 1 ∧
    Fintype.card {v : Fin 3 → ZMod 4 // M3 v ^ 2 = 1 ∧ M3 v ≠ 1} = 7 ∧
    Fintype.card {v : Fin 3 → ZMod 4 // M3 v ^ 4 = 1 ∧ M3 v ^ 2 ≠ 1} = 40 ∧
    Fintype.card {v : Fin 3 → ZMod 4 // M3 v ^ 8 = 1 ∧ M3 v ^ 4 ≠ 1} = 16 := by
  decide +kernel

lemma c4 :
    Fintype.card {v : Fin 6 → ZMod 2 // M4 v = 1} = 1 ∧
    Fintype.card {v : Fin 6 → ZMod 2 // M4 v ^ 2 = 1 ∧ M4 v ≠ 1} = 27 ∧
    Fintype.card {v : Fin 6 → ZMod 2 // M4 v ^ 4 = 1 ∧ M4 v ^ 2 ≠ 1} = 36 := by
  decide +kernel

/-- x.grp.linear.unitriangular-and-heisenberg.02.solution. The orders are those of the matrices;
each set of upper unitriangular matrices has 64 members and the listed counts add to 64. -/
theorem u02 :
    (Nat.card {M : Matrix (Fin 3) (Fin 3) (ZMod 4) //
        (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0} = 64 ∧
      ∀ k n : ℕ, (k, n) ∈ [(1, 1), (2, 7), (4, 40), (8, 16)] →
        Nat.card {M : Matrix (Fin 3) (Fin 3) (ZMod 4) //
          ((∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0) ∧ orderOf M = k} = n) ∧
    (Nat.card {M : Matrix (Fin 4) (Fin 4) (ZMod 2) //
        (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0} = 64 ∧
      ∀ k n : ℕ, (k, n) ∈ [(1, 1), (2, 27), (4, 36)] →
        Nat.card {M : Matrix (Fin 4) (Fin 4) (ZMod 2) //
          ((∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0) ∧ orderOf M = k} = n) := by
  have r3 : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 4),
      ((∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0) ↔ ∃ v, M3 v = M := by
    intro M
    constructor
    · rintro ⟨d, z⟩
      refine ⟨![M 0 1, M 1 2, M 0 2], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [M3, d, z]
    · rintro ⟨v, rfl⟩
      constructor
      · intro i; fin_cases i <;> simp [M3]
      · intro i j h; fin_cases i <;> fin_cases j <;> simp [M3] at h ⊢
  have r4 : ∀ M : Matrix (Fin 4) (Fin 4) (ZMod 2),
      ((∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0) ↔ ∃ v, M4 v = M := by
    intro M
    constructor
    · rintro ⟨d, z⟩
      refine ⟨![M 0 1, M 0 2, M 0 3, M 1 2, M 1 3, M 2 3], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [M4, d, z]
    · rintro ⟨v, rfl⟩
      constructor
      · intro i; fin_cases i <;> simp [M4]
      · intro i j h; fin_cases i <;> fin_cases j <;> simp [M4] at h ⊢
  have i3 : Function.Injective M3 := by
    intro a b h
    ext i; fin_cases i
    · exact congrFun (congrFun h 0) 1
    · exact congrFun (congrFun h 1) 2
    · exact congrFun (congrFun h 0) 2
  have i4 : Function.Injective M4 := by
    intro a b h
    ext i; fin_cases i
    · exact congrFun (congrFun h 0) 1
    · exact congrFun (congrFun h 0) 2
    · exact congrFun (congrFun h 0) 3
    · exact congrFun (congrFun h 1) 2
    · exact congrFun (congrFun h 1) 3
    · exact congrFun (congrFun h 2) 3
  have tr : ∀ (α β : Type) (f : α → β) (hf : Function.Injective f) (P Q : β → Prop),
      (∀ b, P b ↔ ∃ a, f a = b) → Nat.card {b // P b ∧ Q b} = Nat.card {a // Q (f a)} := by
    intro α β f hf P Q h
    refine (Nat.card_congr (Equiv.ofBijective
      (fun a : {a // Q (f a)} => (⟨f a.1, (h _).mpr ⟨_, rfl⟩, a.2⟩ : {b // P b ∧ Q b}))
      ⟨?_, ?_⟩)).symm
    · intro a b e
      exact Subtype.ext (hf (congrArg Subtype.val e))
    · rintro ⟨b, hb, hq⟩
      obtain ⟨a, rfl⟩ := (h b).mp hb
      exact ⟨⟨a, hq⟩, rfl⟩
  have total : ∀ (α β : Type) (f : α → β) (hf : Function.Injective f) (P : β → Prop),
      (∀ b, P b ↔ ∃ a, f a = b) → Nat.card {b // P b} = Nat.card α := by
    intro α β f hf P h
    refine (Nat.card_congr (Equiv.ofBijective
      (fun a => (⟨f a, (h _).mpr ⟨_, rfl⟩⟩ : {b // P b})) ⟨?_, ?_⟩)).symm
    · intro a b e
      exact hf (congrArg Subtype.val e)
    · rintro ⟨b, hb⟩
      obtain ⟨a, rfl⟩ := (h b).mp hb
      exact ⟨a, rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [total _ _ M3 i3 _ r3]; simp
  · intro k n h
    rw [tr _ _ M3 i3 _ _ r3]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [(order_small _).1]; rw [Nat.card_eq_fintype_card]; exact c3.1
    · simp only [(order_small _).2.1]; rw [Nat.card_eq_fintype_card]; exact c3.2.1
    · simp only [(order_small _).2.2.1]; rw [Nat.card_eq_fintype_card]; exact c3.2.2.1
    · simp only [(order_small _).2.2.2]; rw [Nat.card_eq_fintype_card]; exact c3.2.2.2
  · rw [total _ _ M4 i4 _ r4]; simp
  · intro k n h
    rw [tr _ _ M4 i4 _ _ r4]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [(order_small _).1]; rw [Nat.card_eq_fintype_card]; exact c4.1
    · simp only [(order_small _).2.1]; rw [Nat.card_eq_fintype_card]; exact c4.2.1
    · simp only [(order_small _).2.2.1]; rw [Nat.card_eq_fintype_card]; exact c4.2.2

/-- The upper unitriangular invertible matrices `Uₙ(F)`. -/
def Uni (n : ℕ) (F : Type*) [Field F] : Set (GL (Fin n) F) :=
  {g | (∀ i, g.val i i = 1) ∧ ∀ i j, j < i → g.val i j = 0}

/-- The upper triangular invertible matrices `Bₙ(F)`. -/
def Upp (n : ℕ) (F : Type*) [Field F] : Set (GL (Fin n) F) :=
  {g | ∀ i j, j < i → g.val i j = 0}

lemma not_normal (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F] :
    ∃ g u : GL (Fin n) F, u ∈ Uni n F ∧ g * u * g⁻¹ ∉ Uni n F := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h01 : (0 : Fin (m+2)) ≠ 1 := by simp [Fin.ext_iff]
  have h10 : (1 : Fin (m+2)) ≠ 0 := h01.symm
  refine ⟨toGL (E h10 1), toGL (E h01 1), ?_, fun h => ?_⟩
  · change (∀ i, Matrix.transvection (0 : Fin (m+2)) 1 (1:F) i i = 1) ∧
      ∀ i j, j < i → Matrix.transvection (0 : Fin (m+2)) 1 (1:F) i j = 0
    constructor
    · intro i
      have : ¬ (0 = i ∧ 1 = i) := fun ⟨a, b⟩ => h01 (a.trans b.symm)
      simp [Matrix.transvection, single, this]
    · intro i j hij
      have : ¬ (0 = i ∧ 1 = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hij (by simp)
      simp [Matrix.transvection, single, this, (ne_of_lt hij).symm]
  · have z := h.2 1 0 (by simp [Fin.lt_def])
    have i : (toGL (E h10 (1:F)))⁻¹ = toGL (E h10 (-1)) := by
      rw [← map_inv]
      exact congrArg _ (SpecialLinearGroup.transvection_inv h10 1)
    rw [i] at z
    change (Matrix.transvection (1 : Fin (m+2)) 0 (1:F) * Matrix.transvection 0 1 1 *
      Matrix.transvection 1 0 (-1) : Matrix (Fin (m+2)) (Fin (m+2)) F) 1 0 = 0 at z
    rw [mul_transvection_apply_same] at z
    simp [Matrix.transvection, Matrix.mul_apply, Matrix.add_apply, single, Matrix.one_apply,
      mul_add, add_mul, Finset.sum_add_distrib, h01, h10] at z

lemma upp_pow {n : ℕ} {F : Type*} [Field F] (M : Matrix (Fin n) (Fin n) F)
    (h : M.BlockTriangular id) (k : ℕ) :
    (M ^ k).BlockTriangular id ∧ ∀ i, (M ^ k) i i = M i i ^ k := by
  induction k with
  | zero => exact ⟨by rw [pow_zero]; exact blockTriangular_one, by simp⟩
  | succ k ih =>
    refine ⟨by rw [pow_succ]; exact ih.1.mul h, fun i => ?_⟩
    rw [pow_succ, pow_succ, ← ih.2 i, Matrix.mul_apply]
    refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
    rcases lt_or_gt_of_ne hj with l | l
    · rw [ih.1 (show id j < id i from l), zero_mul]
    · rw [h (show id i < id j from l), mul_zero]

lemma uni_iff (n : ℕ) (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (g : GL (Fin n) F) : g ∈ Uni n F ↔ g ∈ Upp n F ∧ ∃ k, orderOf g = p ^ k := by
  have hp : p.Prime := Fact.out
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : g = 1 := Units.ext (Subsingleton.elim _ _)
    subst this
    exact ⟨fun _ => ⟨fun i => i.elim0, 0, by simp⟩, fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : CharP (Matrix (Fin n) (Fin n) F) p := inferInstance
  constructor
  · rintro ⟨d, z⟩
    refine ⟨z, ?_⟩
    have tri : g.val.BlockTriangular id := fun i j h => z i j h
    have cp : g.val.charpoly = (Polynomial.X - Polynomial.C 1) ^ n := by
      rw [charpoly_of_isUpperTriangular g.val tri]
      simp [d]
    have nil : (g.val - 1) ^ n = 0 := by
      have := aeval_self_charpoly g.val
      rw [cp] at this
      simpa using this
    have le : n ≤ p ^ n := (Nat.lt_pow_self hp.one_lt).le
    have h1 : (g.val - 1) ^ p ^ n = 0 := pow_eq_zero_of_le le nil
    rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, sub_eq_zero] at h1
    have h2 : g ^ p ^ n = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h1)
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one h2)
    exact ⟨k, hk⟩
  · rintro ⟨z, k, hk⟩
    refine ⟨fun i => ?_, z⟩
    have tri : g.val.BlockTriangular id := fun i j h => z i j h
    have h1 : g.val ^ p ^ k = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← hk, pow_orderOf_eq_one, Units.val_one]
    have h2 := (upp_pow g.val tri (p ^ k)).2 i
    rw [h1, Matrix.one_apply_eq] at h2
    have h3 : (g.val i i - 1) ^ p ^ k = 0 := by
      rw [sub_pow_char_pow, one_pow, ← h2, sub_self]
    exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero) |>.mp h3)

/-- x.grp.linear.unitriangular-and-heisenberg.03.solution -/
theorem u03 :
    (∀ (n : ℕ), 2 ≤ n → ∀ (F : Type*) [Field F],
      ∃ g u : GL (Fin n) F, u ∈ Uni n F ∧ g * u * g⁻¹ ∉ Uni n F) ∧
    (∀ (n : ℕ) (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p],
      Uni n F = {g | g ∈ Upp n F ∧ ∃ k, orderOf g = p ^ k}) ∧
    (∀ (F : Type*) [Field F], ∀ c ∈ commutator (heis F), ∃ g h : heis F, c = ⁅g, h⁆) := by
  refine ⟨fun n hn F _ => not_normal n hn F, fun n F _ p _ _ => ?_, fun F _ c hc => ?_⟩
  · ext g; exact uni_iff n F p g
  · rw [commutator_eq] at hc
    obtain ⟨d, rfl⟩ := hc
    refine ⟨el 1 0 0, el 0 d 0, ?_⟩
    rw [el_comm, el_inj]
    exact ⟨rfl, rfl, by ring⟩

section U4
variable (F : Type*) [Field F]

/-- The preimage in `H(F)` of the line `L` under `(a,b,c) ↦ (a,b)`. -/
def Pre (L : Projectivization F (F × F)) : Subgroup (heis F) :=
  (AddSubgroup.toSubgroup L.submodule.toAddSubgroup).comap (proj F)

variable {F}

lemma mem_Pre (L : Projectivization F (F × F)) (a b c : F) :
    el a b c ∈ Pre F L ↔ (a, b) ∈ L.submodule := by
  change (proj F (el a b c)).toAdd ∈ L.submodule ↔ _
  rw [proj_el]; rfl

lemma commute_el (a b c a' b' c' : F) :
    el a b c * el a' b' c' = el a' b' c' * el a b c ↔ a * b' - a' * b = 0 := by
  rw [el_mul, el_mul, el_inj]
  constructor
  · rintro ⟨_, _, h⟩; linear_combination h
  · intro h; exact ⟨add_comm _ _, add_comm _ _, by linear_combination h⟩

lemma card_Pre [Finite F] (L : Projectivization F (F × F)) :
    Nat.card (Pre F L) = Nat.card F ^ 2 := by
  have e : L.submodule × F ≃ Pre F L := by
    refine Equiv.ofBijective (fun x => ⟨el x.1.1.1 x.1.1.2 x.2, (mem_Pre _ _ _ _).mpr x.1.2⟩)
      ⟨?_, ?_⟩
    · rintro ⟨u, c⟩ ⟨v, d⟩ h
      have := el_inj.mp (congrArg Subtype.val h)
      exact Prod.ext (Subtype.ext (Prod.ext this.1 this.2.1)) this.2.2
    · rintro ⟨g, hg⟩
      obtain ⟨a, b, c, rfl⟩ := exists_el g
      exact ⟨(⟨(a, b), (mem_Pre _ _ _ _).mp hg⟩, c), rfl⟩
  have l : Nat.card L.submodule = Nat.card F := by
    rw [Module.natCard_eq_pow_finrank (K := F), L.finrank_submodule, pow_one]
  rw [← Nat.card_congr e, Nat.card_prod, l, pow_two]

lemma parallel_mem (L : Projectivization F (F × F)) {u w : F × F} (hu : u ∈ L.submodule)
    (u0 : u ≠ 0) (h : u.1 * w.2 - w.1 * u.2 = 0) : w ∈ L.submodule := by
  have : ∃ c : F, c • u = w := by
    by_cases h1 : u.1 = 0
    · have h2 : u.2 ≠ 0 := fun e => u0 (Prod.ext h1 e)
      have : w.1 = 0 := by
        rw [h1, zero_mul, zero_sub, neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_right h2
      refine ⟨w.2 / u.2, Prod.ext ?_ ?_⟩
      · simp [h1, this]
      · simp [h2]
    · refine ⟨w.1 / u.1, Prod.ext (by simp [h1]) ?_⟩
      simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
      linear_combination -h
  obtain ⟨c, rfl⟩ := this
  exact Submodule.smul_mem _ c hu

lemma Pre_comm (L : Projectivization F (F × F)) :
    ∀ g ∈ Pre F L, ∀ h ∈ Pre F L, g * h = h * g := by
  intro g hg h hh
  obtain ⟨a, b, c, rfl⟩ := exists_el g
  obtain ⟨a', b', c', rfl⟩ := exists_el h
  rw [commute_el]
  rw [mem_Pre, L.submodule_eq, Submodule.mem_span_singleton] at hg hh
  obtain ⟨s, hs⟩ := hg
  obtain ⟨t, ht⟩ := hh
  have a1 := congrArg Prod.fst hs
  have a2 := congrArg Prod.snd hs
  have b1 := congrArg Prod.fst ht
  have b2 := congrArg Prod.snd ht
  simp at a1 a2 b1 b2
  rw [← a1, ← a2, ← b1, ← b2]; ring

lemma abelian_le [Finite F] (S : Subgroup (heis F)) (hS : ∀ g ∈ S, ∀ h ∈ S, g * h = h * g) :
    Nat.card S ≤ Nat.card F ^ 2 ∧ (Nat.card S = Nat.card F ^ 2 → ∃ L, S = Pre F L) := by
  have q1 : 1 < Nat.card F := Finite.one_lt_card
  by_cases h : ∀ a b c : F, el a b c ∈ S → a = 0 ∧ b = 0
  · have le : Nat.card S ≤ Nat.card F := by
      have : Function.Surjective (fun c : {c : F // el 0 0 c ∈ S} =>
          (⟨el 0 0 c.1, c.2⟩ : S)) := by
        rintro ⟨g, hg⟩
        obtain ⟨a, b, c, rfl⟩ := exists_el g
        obtain ⟨rfl, rfl⟩ := h a b c hg
        exact ⟨⟨c, hg⟩, rfl⟩
      exact (Nat.card_le_card_of_surjective _ this).trans
        (Nat.card_le_card_of_injective _ Subtype.val_injective)
    have lt : Nat.card F < Nat.card F ^ 2 := by
      rw [pow_two]; exact lt_mul_of_one_lt_left (by omega) q1
    exact ⟨by omega, fun e => by omega⟩
  · push Not at h
    obtain ⟨a, b, c, hm, hne⟩ := h
    have u0 : (a, b) ≠ 0 := fun e => hne (congrArg Prod.fst e) (congrArg Prod.snd e)
    set L := Projectivization.mk F (a, b) u0 with hL
    have mem : (a, b) ∈ L.submodule := by
      rw [hL, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
    have le : S ≤ Pre F L := by
      intro g hg
      obtain ⟨a', b', c', rfl⟩ := exists_el g
      rw [mem_Pre]
      exact parallel_mem L mem u0 ((commute_el _ _ _ _ _ _).mp (hS _ hm _ hg))
    have : Finite (Pre F L) := (Nat.card_pos_iff.mp (by
      rw [card_Pre]; exact pow_pos (by omega) _)).2
    refine ⟨?_, fun e => ⟨L, ?_⟩⟩
    · rw [← card_Pre L]; exact Subgroup.card_le_of_le le
    · exact Subgroup.eq_of_le_of_card_ge le (by rw [card_Pre, e])

lemma Pre_injective : Function.Injective (Pre F) := by
  intro L M h
  apply Projectivization.submodule_injective
  ext ⟨a, b⟩
  rw [← mem_Pre L a b 0, ← mem_Pre M a b 0, h]

/-- The block matrix with identity diagonal blocks and upper right block `v`. -/
def B4 (v : Fin 4 → F) : Matrix (Fin 4) (Fin 4) F :=
  !![1, 0, v 0, v 1; 0, 1, v 2, v 3; 0, 0, 1, 0; 0, 0, 0, 1]

lemma B4_mul (v w : Fin 4 → F) : B4 v * B4 w = B4 (v + w) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [B4, Matrix.mul_apply, Fin.sum_univ_four, add_comm]

lemma B4_zero : B4 (0 : Fin 4 → F) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [B4]

def B4hom : Multiplicative (Fin 4 → F) →* GL (Fin 4) F :=
  (Units.map (MonoidHom.mk ⟨fun v : Multiplicative (Fin 4 → F) => B4 v.toAdd, B4_zero⟩
    fun v w => (B4_mul v.toAdd w.toAdd).symm)).comp
    (toUnits (G := Multiplicative (Fin 4 → F))).toMonoidHom

end U4

/-- x.grp.linear.unitriangular-and-heisenberg.04.solution. `heis F` is `U₃(F)`. -/
theorem u04 (F : Type*) [Field F] [Finite F] :
    (∀ S : Subgroup (heis F), (∀ g ∈ S, ∀ h ∈ S, g * h = h * g) → Nat.card S ≤ Nat.card F ^ 2) ∧
    (∃ S : Subgroup (heis F), (∀ g, g ∈ S ↔ ∃ a c : F, g = el a 0 c) ∧
      (∀ g ∈ S, ∀ h ∈ S, g * h = h * g) ∧ Nat.card S = Nat.card F ^ 2) ∧
    Nat.card {S : Subgroup (heis F) // (∀ g ∈ S, ∀ h ∈ S, g * h = h * g) ∧
      Nat.card S = Nat.card F ^ 2} = Nat.card F + 1 ∧
    (∃ e : Projectivization F (F × F) ≃ {S : Subgroup (heis F) //
        (∀ g ∈ S, ∀ h ∈ S, g * h = h * g) ∧ Nat.card S = Nat.card F ^ 2},
      ∀ L (a b c : F), el a b c ∈ (e L).1 ↔ (a, b) ∈ L.submodule) ∧
    (∃ S : Subgroup (GL (Fin 4) F),
      (∀ g, g ∈ S ↔ ∃ v : Fin 4 → F,
        g.val = !![1, 0, v 0, v 1; 0, 1, v 2, v 3; 0, 0, 1, 0; 0, 0, 0, 1]) ∧
      (∀ g ∈ S, g ∈ Uni 4 F) ∧ (∀ g ∈ S, ∀ h ∈ S, g * h = h * g) ∧
      Nat.card S = Nat.card F ^ 4) := by
  have eq : Projectivization F (F × F) ≃ {S : Subgroup (heis F) //
      (∀ g ∈ S, ∀ h ∈ S, g * h = h * g) ∧ Nat.card S = Nat.card F ^ 2} :=
    Equiv.ofBijective (fun L => ⟨Pre F L, Pre_comm L, card_Pre L⟩)
      ⟨fun L M h => Pre_injective (congrArg Subtype.val h), fun ⟨S, hS, hc⟩ => by
        obtain ⟨L, hL⟩ := (abelian_le S hS).2 hc
        exact ⟨L, Subtype.ext hL.symm⟩⟩
  have eq' : ∃ e : Projectivization F (F × F) ≃ {S : Subgroup (heis F) //
        (∀ g ∈ S, ∀ h ∈ S, g * h = h * g) ∧ Nat.card S = Nat.card F ^ 2},
      ∀ L (a b c : F), el a b c ∈ (e L).1 ↔ (a, b) ∈ L.submodule := by
    refine ⟨Equiv.ofBijective (fun L => ⟨Pre F L, Pre_comm L, card_Pre L⟩)
      ⟨fun L M h => Pre_injective (congrArg Subtype.val h), fun ⟨S, hS, hc⟩ => ?_⟩,
      fun L a b c => mem_Pre L a b c⟩
    obtain ⟨L, hL⟩ := (abelian_le S hS).2 hc
    exact ⟨L, Subtype.ext hL.symm⟩
  refine ⟨fun S hS => (abelian_le S hS).1, ?_, ?_, eq', ?_⟩
  · have u0 : ((1 : F), (0 : F)) ≠ 0 := fun e => one_ne_zero (congrArg Prod.fst e)
    set L := Projectivization.mk F ((1 : F), (0 : F)) u0 with hL
    refine ⟨Pre F L, fun g => ?_, Pre_comm L, card_Pre L⟩
    obtain ⟨a, b, c, rfl⟩ := exists_el g
    rw [mem_Pre, hL, Projectivization.submodule_mk, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨s, hs⟩
      have : b = 0 := by simpa using (congrArg Prod.snd hs).symm
      exact ⟨a, c, by rw [this]⟩
    · rintro ⟨a', c', h⟩
      obtain ⟨-, rfl, -⟩ := el_inj.mp h
      exact ⟨a, by simp⟩
  · rw [← Nat.card_congr eq,
      Projectivization.card_of_finrank_two F (F × F) (by simp)]
  · have val : ∀ v : Multiplicative (Fin 4 → F), (B4hom v).val = B4 v.toAdd := fun _ => rfl
    have inj : Function.Injective (B4hom (F := F)) := by
      intro v w h
      have h' : B4 v.toAdd = B4 w.toAdd := by rw [← val, ← val, h]
      apply Multiplicative.toAdd.injective
      ext i; fin_cases i
      · exact congrFun (congrFun h' 0) 2
      · exact congrFun (congrFun h' 0) 3
      · exact congrFun (congrFun h' 1) 2
      · exact congrFun (congrFun h' 1) 3
    refine ⟨B4hom.range, fun g => ?_, ?_, ?_, ?_⟩
    · constructor
      · rintro ⟨v, rfl⟩
        exact ⟨v.toAdd, rfl⟩
      · rintro ⟨v, hv⟩
        exact ⟨Multiplicative.ofAdd v, Units.ext hv.symm⟩
    · rintro _ ⟨v, rfl⟩
      constructor
      · intro i; fin_cases i <;> simp [val, B4]
      · intro i j h; fin_cases i <;> fin_cases j <;> simp [val, B4] at h ⊢
    · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
      rw [← map_mul, ← map_mul, mul_comm]
    · rw [Nat.card_congr (MonoidHom.ofInjective inj).toEquiv.symm,
        Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin 4),
        Fintype.card_fin]

end Arche.Lessons.Sol.L4.B39
