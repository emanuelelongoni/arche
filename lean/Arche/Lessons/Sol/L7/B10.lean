import Arche.Lessons.GroupSeries.NormalSubgroupsOfSimpleProducts
import Arche.Lessons.GroupSeries.RemakDecompositionTools
import Arche.Lessons.GroupSeries.OrderFromFactors
import Arche.Lessons.Astra.SeriesIndecomposableGroups1.Chain
import Arche.Lessons.Astra.SeriesJordanHolder1.Length
import Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.RecursiveCount
import Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Shuffles
import Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Socle
import Arche.Lessons.Permutations.FinitaryAlternating
import Arche.Lessons.GroupProofs.Order.SubgroupLatticeAndProducts

/-!
Certificates for eight worked solutions (batch L7 B10): the mixed sheet on series, exercises 12
to 19.
-/

namespace Arche.Lessons.Sol.L7.B10

open Arche.Lessons.GroupSeries.Defs
open Arche.Lessons.GroupSeries.SimplePowers (IsInternalProduct)
open Arche.Lessons.GroupSeries.NormalSubgroupsOfSimpleProducts
open Arche.Lessons.GroupSeries.RemakDecompositionTools

/-! ### Exercise 19 -/

theorem part_inf_compl {G : Type*} [Group G] {k : ℕ} {S : Fin k → Subgroup G}
    (h : IsInternalProduct S) (hS : NonabelianSimple S) (I : Set (Fin k)) :
    IsDirectProduct (part S I) (part S Iᶜ) := by
  refine ⟨part_normal h I, part_normal h _, ?_, ?_⟩
  · refine top_unique ?_
    rw [← part_univ h]
    refine iSup₂_le fun i _ => ?_
    by_cases hi : i ∈ I
    · exact le_sup_of_le_left (le_part hi)
    · exact le_sup_of_le_right (le_part (I := Iᶜ) hi)
  · have := part_normal h I
    have := part_normal h Iᶜ
    obtain ⟨K, hK⟩ := normal_subgroups_by_centralisers h hS (part S I ⊓ part S Iᶜ) inferInstance
    have h1 : K ⊆ I := (part_le_iff h hS).1 (hK ▸ inf_le_left)
    have h2 : K ⊆ Iᶜ := (part_le_iff h hS).1 (hK ▸ inf_le_right)
    have : K = ∅ := Set.eq_empty_of_forall_notMem fun i hi => h2 hi (h1 hi)
    rw [hK, this, part_empty]

/-- x.grp.series.mixed-sheet.19.solution -/
theorem ex19 {G : Type*} [Group G] {k : ℕ} {S : Fin k → Subgroup G}
    (h : IsInternalProduct S) (hS : NonabelianSimple S) :
    (∀ I : Set (Fin k), IsDirectProduct (part S I) (part S Iᶜ) ∧
      NormalEnd (proj (part S I) (part S Iᶜ)) ∧ (proj (part S I) (part S Iᶜ)).range = part S I) ∧
    Function.Injective (fun I : Set (Fin k) => proj (part S I) (part S Iᶜ)) ∧
    (∀ f : G →* G, NormalEnd f ↔ ∃ I : Set (Fin k), f = proj (part S I) (part S Iᶜ)) ∧
    Nat.card {f : G →* G // NormalEnd f} = 2 ^ k ∧
    (∀ f : G →* G, NormalEnd f → f.comp f = f) ∧
    (∀ (p n : ℕ) [Fact p.Prime],
      (∀ f : (Fin n → Multiplicative (ZMod p)) →* (Fin n → Multiplicative (ZMod p)), NormalEnd f) ∧
      Nat.card ((Fin n → Multiplicative (ZMod p)) →* (Fin n → Multiplicative (ZMod p)))
        = p ^ (n ^ 2)) := by
  have hd := part_inf_compl h hS
  have hrange : ∀ I : Set (Fin k), (proj (part S I) (part S Iᶜ)).range = part S I := by
    intro I
    refine le_antisymm ?_ fun x hx => ⟨x, proj_left (hd I) hx⟩
    rintro _ ⟨x, rfl⟩
    exact (proj_spec (hd I) x).1
  have hinj : Function.Injective (fun I : Set (Fin k) => proj (part S I) (part S Iᶜ)) := by
    intro I J e
    have := congrArg MonoidHom.range e
    simp only [hrange] at this
    exact part_injective h hS this
  have hiff : ∀ f : G →* G, NormalEnd f ↔ ∃ I : Set (Fin k), f = proj (part S I) (part S Iᶜ) := by
    intro f
    constructor
    · intro hf
      have hn : f.range.Normal := ⟨by
        rintro _ ⟨x, rfl⟩ g
        exact ⟨g * x * g⁻¹, hf g x⟩⟩
      obtain ⟨I, hI⟩ := normal_subgroups_by_centralisers h hS f.range hn
      refine ⟨I, MonoidHom.ext fun g => ?_⟩
      have hfg : f g ∈ part S I := hI ▸ ⟨g, rfl⟩
      have hc : ∀ y ∈ part S I, y * (g⁻¹ * f g) = (g⁻¹ * f g) * y := by
        intro y hy
        obtain ⟨x, rfl⟩ : y ∈ f.range := hI ▸ hy
        have e : f g * f x * (f g)⁻¹ = g * f x * g⁻¹ := by
          rw [← map_inv, ← map_mul, ← map_mul]; exact hf g x
        have e2 : f g * f x = g * f x * g⁻¹ * f g := by rw [← e]; group
        calc f x * (g⁻¹ * f g) = g⁻¹ * (g * f x * g⁻¹ * f g) := by group
          _ = g⁻¹ * (f g * f x) := by rw [e2]
          _ = g⁻¹ * f g * f x := by group
      have hmem : g⁻¹ * f g ∈ part S Iᶜ := by
        obtain ⟨a, ha, b, hb, hab⟩ := exists_mul (hd I) (g⁻¹ * f g)
        have ha1 : a ∈ Subgroup.center G := by
          rw [Subgroup.mem_center_iff]
          intro z
          obtain ⟨u, hu, v, hv, rfl⟩ := exists_mul (hd I) z
          have hau : u * a = a * u := by
            have h1 := hc u hu
            rw [← hab] at h1
            have h2 := factors_commute (hd I) hu hb
            have : u * a * b = a * u * b := by
              calc u * a * b = u * (a * b) := by group
                _ = a * b * u := h1
                _ = a * (b * u) := by group
                _ = a * (u * b) := by rw [h2]
                _ = a * u * b := by group
            exact mul_right_cancel this
          have hav : a * v = v * a := factors_commute (hd I) ha hv
          calc u * v * a = u * (v * a) := by group
            _ = u * (a * v) := by rw [hav]
            _ = u * a * v := by group
            _ = a * u * v := by rw [hau]
            _ = a * (u * v) := by group
        rw [center_eq_bot h hS, Subgroup.mem_bot] at ha1
        rw [← hab, ha1, one_mul]; exact hb
      refine (proj_unique (hd I) hfg ?_).symm
      have := (part S Iᶜ).inv_mem hmem
      rwa [mul_inv_rev, inv_inv] at this
    · rintro ⟨I, rfl⟩
      exact proj_normal (hd I)
  refine ⟨fun I => ⟨hd I, proj_normal (hd I), hrange I⟩, hinj, hiff, ?_, ?_, ?_⟩
  · let F : Set (Fin k) → {f : G →* G // NormalEnd f} :=
      fun I => ⟨proj (part S I) (part S Iᶜ), proj_normal (hd I)⟩
    have hF : Function.Bijective F := ⟨fun I J e => hinj (congrArg Subtype.val e), fun f => by
      obtain ⟨I, hI⟩ := (hiff f.1).1 f.2
      exact ⟨I, Subtype.ext hI.symm⟩⟩
    rw [← Nat.card_eq_of_bijective F hF, Nat.card_eq_fintype_card, Fintype.card_set,
      Fintype.card_fin]
  · intro f hf
    obtain ⟨I, rfl⟩ := (hiff f).1 hf
    exact MonoidHom.ext fun x => proj_left (hd I) (proj_spec (hd I) x).1
  · intro p n _
    refine ⟨fun f g x => by simp, ?_⟩
    let e1 : ((Fin n → Multiplicative (ZMod p)) →* (Fin n → Multiplicative (ZMod p))) ≃
        ((Fin n → ZMod p) →+ (Fin n → ZMod p)) :=
      { toFun := fun f =>
          { toFun := fun x i => (f (fun j => Multiplicative.ofAdd (x j)) i).toAdd
            map_zero' := by
              funext i
              have : (fun j : Fin n => Multiplicative.ofAdd ((0 : Fin n → ZMod p) j)) = 1 := rfl
              rw [this, map_one]; rfl
            map_add' := fun x y => by
              funext i
              have : (fun j => Multiplicative.ofAdd ((x + y) j))
                  = (fun j => Multiplicative.ofAdd (x j)) * (fun j => Multiplicative.ofAdd (y j)) :=
                rfl
              rw [this, map_mul]; rfl }
        invFun := fun g => MonoidHom.mk' (fun x i => Multiplicative.ofAdd
            (g (fun j => (x j).toAdd) i)) (fun x y => by
          funext i
          have : (fun j => ((x * y) j).toAdd) = (fun j => (x j).toAdd) + (fun j => (y j).toAdd) := rfl
          rw [this, map_add]; rfl)
        left_inv := fun f => MonoidHom.ext fun _ => rfl
        right_inv := fun g => AddMonoidHom.ext fun _ => rfl }
    let e2 : ((Fin n → ZMod p) →+ (Fin n → ZMod p)) ≃
        ((Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)) :=
      { toFun := fun f => f.toZModLinearMap p
        invFun := fun f => f.toAddMonoidHom
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr (e1.trans (e2.trans LinearMap.toMatrix'.toEquiv))]
    simp [Matrix, ← pow_mul, pow_two]

/-! ### Exercise 17 -/

/-- A series of characteristic subgroups without repetition into which no characteristic subgroup
can be inserted. -/
def CharSeries {G : Type*} [Group G] (S : Series G) : Prop :=
  (∀ i, (S.term i).Characteristic) ∧ S.Strict ∧ ∀ i : Fin S.length, ∀ X : Subgroup G,
    X.Characteristic → ¬ (S.term i.succ < X ∧ X < S.term i.castSucc)

/-- The series `G > 1`. -/
def two (G : Type*) [Group G] : Series G where
  length := 1
  term := ![⊤, ⊥]
  first := rfl
  last := rfl
  step i := by fin_cases i; exact bot_le

theorem minN_minimal {G : Type*} [Group G] [Nontrivial G] (h : MinOn G Subgroup.Normal) :
    ∃ N : Subgroup G, MinimalNormal N := by
  by_contra hc
  have step : ∀ N : {N : Subgroup G // N.Normal ∧ N ≠ ⊥},
      ∃ M : {N : Subgroup G // N.Normal ∧ N ≠ ⊥}, M.1 < N.1 := by
    rintro ⟨N, hn, hne⟩
    by_contra h'
    refine hc ⟨N, hn, hne, fun M hM hle => ?_⟩
    by_cases h0 : M = ⊥
    · exact .inl h0
    by_cases h1 : M = N
    · exact .inr h1
    exact absurd ⟨⟨M, hM, h0⟩, lt_of_le_of_ne hle h1⟩ h'
  choose f hf using step
  let s : ℕ → {N : Subgroup G // N.Normal ∧ N ≠ ⊥} :=
    fun n => Nat.rec ⟨⊤, inferInstance, top_ne_bot⟩ (fun _ N => f N) n
  have hs : ∀ n, (s (n + 1)).1 < (s n).1 := fun n => hf (s n)
  obtain ⟨n, hn⟩ := h (fun n => (s n).1) (fun n => (s n).2.1)
    (antitone_nat_of_succ_le fun n => (hs n).le)
  exact (hs n).ne (hn (n + 1) (Nat.le_succ n))

abbrev Z := Multiplicative ℤ

theorem maxN_int : MaxOn Z Subgroup.Normal := by
  intro H _ hm
  let e : Subgroup Z ≃o Submodule ℤ ℤ :=
    (AddSubgroup.toSubgroup (A := ℤ)).symm.trans (AddSubgroup.toIntSubmodule)
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian ℤ ℤ)
    ⟨fun i => e (H i), fun a b hab => e.monotone (hm hab)⟩
  exact ⟨n, fun i hi => e.injective (hn i hi).symm⟩

theorem zpow_mem_int (N : Subgroup Z) {x : Z} (hx : x ∈ N) (hx1 : x ≠ 1) :
    ∃ M : Subgroup Z, M ≤ N ∧ M ≠ ⊥ ∧ M ≠ N := by
  have hc : IsCyclic N := inferInstance
  obtain ⟨g, hg⟩ := hc.exists_generator
  have hg1 : (g : Z) ≠ 1 := by
    intro h
    have hg' : g = 1 := Subtype.ext h
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨x, hx⟩)
    rw [hg', one_zpow] at hn
    exact hx1 (congrArg Subtype.val hn).symm
  refine ⟨Subgroup.zpowers ((g : Z) ^ (2 : ℤ)), ?_, ?_, ?_⟩
  · rw [Subgroup.zpowers_le]; exact zpow_mem g.2 _
  · intro h
    rw [Subgroup.zpowers_eq_bot] at h
    have := congrArg Multiplicative.toAdd h
    rw [toAdd_zpow, toAdd_one] at this
    apply hg1
    apply Multiplicative.toAdd.injective
    simpa using this
  · intro h
    have : (g : Z) ∈ Subgroup.zpowers ((g : Z) ^ (2 : ℤ)) := by rw [h]; exact g.2
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 this
    have := congrArg Multiplicative.toAdd hn
    rw [toAdd_zpow, toAdd_zpow] at this
    have h0 : (g : Z).toAdd ≠ 0 := fun h => hg1 (Multiplicative.toAdd.injective (by simpa using h))
    have h2 : (n * 2) * (g : Z).toAdd = 1 * (g : Z).toAdd := by
      simp only [smul_eq_mul] at this
      linear_combination this
    have := mul_right_cancel₀ h0 h2
    omega

abbrev Qm := Multiplicative ℚ

theorem char_rat (X : Subgroup Qm) [hX : X.Characteristic] : X = ⊥ ∨ X = ⊤ := by
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨⟨x, hx⟩, hx1'⟩ := X.ne_bot_iff_exists_ne_one.1 h
  have hx1 : x ≠ 1 := fun e => hx1' (Subtype.ext e)
  refine top_unique fun y _ => ?_
  by_cases hy : y = 1
  · exact hy ▸ one_mem X
  have hx0 : x.toAdd ≠ 0 := fun h => hx1 (Multiplicative.toAdd.injective h)
  have hy0 : y.toAdd ≠ 0 := fun h => hy (Multiplicative.toAdd.injective h)
  let q := y.toAdd / x.toAdd
  have hq : q ≠ 0 := div_ne_zero hy0 hx0
  let φ : Qm ≃* Qm := AddEquiv.toMultiplicative
    { toFun := fun a => q * a
      invFun := fun a => q⁻¹ * a
      left_inv := fun a => by field_simp
      right_inv := fun a => by field_simp
      map_add' := fun a b => mul_add q a b }
  have e : φ x = y := by
    apply Multiplicative.toAdd.injective
    change y.toAdd / x.toAdd * x.toAdd = y.toAdd
    exact div_mul_cancel₀ _ hx0
  rw [← e]
  exact (Subgroup.characteristic_iff_le_comap.1 hX φ) hx

theorem rat_two_le (M : Subgroup Qm) (hM : M ≠ ⊥) : ∃ X : Subgroup Qm, ⊥ < X ∧ X < M := by
  obtain ⟨⟨x, hx⟩, hx1⟩ := M.ne_bot_iff_exists_ne_one.1 hM
  have hx0 : x.toAdd ≠ 0 := fun h => hx1 (Subtype.ext (Multiplicative.toAdd.injective h))
  refine ⟨Subgroup.zpowers (x ^ (2 : ℤ)), bot_lt_iff_ne_bot.2 ?_, lt_of_le_of_ne ?_ ?_⟩
  · intro h
    rw [Subgroup.zpowers_eq_bot] at h
    have := congrArg Multiplicative.toAdd h
    rw [toAdd_zpow, toAdd_one] at this
    exact hx0 (by simpa using this)
  · rw [Subgroup.zpowers_le]; exact zpow_mem hx _
  · intro h
    have : x ∈ Subgroup.zpowers (x ^ (2 : ℤ)) := by rw [h]; exact hx
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 this
    have := congrArg Multiplicative.toAdd hn
    rw [toAdd_zpow, toAdd_zpow] at this
    simp only [zsmul_eq_mul, Int.cast_ofNat] at this
    have h2 : ((n : ℚ) * 2) * x.toAdd = 1 * x.toAdd := by linear_combination this
    have h3 : ((n * 2 : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
      push_cast; exact mul_right_cancel₀ hx0 h2
    have := Int.cast_injective h3
    omega

/-- The last non-trivial term of a series without repetition of positive length. -/
theorem last_term {G : Type*} [Group G] [Nontrivial G] (S : Series G) (hs : S.Strict) :
    ∃ i : Fin S.length, S.term i.succ = ⊥ ∧ S.term i.castSucc ≠ ⊥ := by
  have h0 : S.length ≠ 0 := by
    intro h
    have e : Fin.last S.length = 0 := Fin.ext h
    have := S.last
    rw [e, S.first] at this
    exact top_ne_bot this
  refine ⟨⟨S.length - 1, by omega⟩, ?_, ?_⟩
  · have : (⟨S.length - 1, by omega⟩ : Fin S.length).succ = Fin.last S.length :=
      Fin.ext (by simp; omega)
    rw [this, S.last]
  · intro h
    refine hs ⟨S.length - 1, by omega⟩ ?_
    rw [h]
    have : (⟨S.length - 1, by omega⟩ : Fin S.length).succ = Fin.last S.length :=
      Fin.ext (by simp; omega)
    rw [this, S.last]

/-- x.grp.series.mixed-sheet.17.solution -/
theorem ex17 :
    -- (a) true
    (∀ (G : Type*) [Group G] [Nontrivial G], MinOn G Subgroup.Normal →
      ∃ N : Subgroup G, MinimalNormal N) ∧
    -- (b) false, witness ℤ
    (Nontrivial Z ∧ MaxOn Z Subgroup.Normal ∧ ∀ N : Subgroup Z, ¬ MinimalNormal N) ∧
    -- (c) true
    (∀ (G : Type*) [Group G] (S : Series G), S.IsChief →
      (∀ i : Fin S.length, ∀ h : ((S.term i.succ).subgroupOf (S.term i.castSucc)).Normal,
        Finite (S.term i.castSucc ⧸ (S.term i.succ).subgroupOf (S.term i.castSucc))) →
      Finite G) ∧
    -- (d) true: ℚ has a characteristic series, but no chief and no composition series
    ((∃ S : Series Qm, CharSeries S) ∧ (∀ X : Subgroup Qm, X.Characteristic ↔ X = ⊥ ∨ X = ⊤) ∧
      (¬ ∃ S : Series Qm, S.IsChief) ∧ ¬ ∃ S : Series Qm, S.IsComposition) ∧
    -- (e) false
    (¬ ∃ S : Series Z, CharSeries S) ∧
    -- (f) false
    (∃ (G : Type) (_ : Group G), Infinite G ∧ IsSimpleGroup G ∧ MaxOn G Subgroup.Normal ∧
      MinOn G Subgroup.Normal ∧ ∀ H : Subgroup G, H.Normal → IsDirectFactor H) := by
  have hZne : Nontrivial Z := inferInstance
  refine ⟨fun G _ _ h => minN_minimal h, ⟨hZne, maxN_int, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro N ⟨_, hne, hmin⟩
    obtain ⟨⟨x, hx⟩, hx1⟩ := N.ne_bot_iff_exists_ne_one.1 hne
    obtain ⟨M, hle, h0, h1⟩ := zpow_mem_int N hx (fun e => hx1 (Subtype.ext e))
    rcases hmin M inferInstance hle with h | h
    · exact h0 h
    · exact h1 h
  · intro G _ S hS hfin
    have hsub : S.IsSubnormal := fun i => by
      have := hS.1 i.succ
      infer_instance
    exact ((Arche.Lessons.GroupSeries.OrderFromFactors.order_from_factors.2 S hsub).2.1).2
      fun i => hfin i (hsub i)
  · have hchar : ∀ X : Subgroup Qm, X.Characteristic ↔ X = ⊥ ∨ X = ⊤ := by
      intro X
      constructor
      · intro h; exact char_rat X
      · rintro (rfl | rfl) <;> infer_instance
    refine ⟨⟨two Qm, ?_, ?_, ?_⟩, hchar, ?_, ?_⟩
    · intro i
      rw [hchar]
      change Fin 2 at i
      fin_cases i
      · exact .inr rfl
      · exact .inl rfl
    · intro i
      change Fin 1 at i
      fin_cases i
      exact (bot_ne_top : (⊥ : Subgroup Qm) ≠ ⊤)
    · intro i X hX
      change Fin 1 at i
      fin_cases i
      change ¬ ((⊥ : Subgroup Qm) < X ∧ X < ⊤)
      rintro ⟨h1, h2⟩
      rcases (hchar X).1 hX with rfl | rfl
      · exact lt_irrefl _ h1
      · exact lt_irrefl _ h2
    · rintro ⟨S, hn, hs, hmax⟩
      obtain ⟨i, hb, hne⟩ := last_term S hs
      obtain ⟨X, h1, h2⟩ := rat_two_le _ hne
      have hb' : Arche.Lessons.GroupSeries.Tools.tm S (i.val + 1) = ⊥ := by
        rw [← hb, ← Arche.Lessons.GroupSeries.Tools.term_succ]
      have hc' : Arche.Lessons.GroupSeries.Tools.tm S i.val = S.term i.castSucc := by
        rw [Arche.Lessons.GroupSeries.Tools.term_castSucc]
      have k1 : Arche.Lessons.GroupSeries.Tools.tm S (i.val + 1) < X := hb' ▸ h1
      have k2 : X < Arche.Lessons.GroupSeries.Tools.tm S i.val := hc' ▸ h2
      refine hmax (Arche.Lessons.GroupSeries.UnrefinableSeries.insertTerm S i.val i.2 X k1.le k2.le)
        (fun j => inferInstance) ?_
      exact Arche.Lessons.GroupSeries.UnrefinableSeries.insert_properlyRefines
        (S := S) (i := i.val) (hi := i.2) (K := X) (h := k1.le) (h' := k2.le) k1 k2
    · rintro ⟨S, hc⟩
      have hs := Arche.Lessons.GroupSeries.UnrefinableSeries.strict_of_isComposition hc
      obtain ⟨i, hb, hne⟩ := last_term S hs
      obtain ⟨X, h1, h2⟩ := rat_two_le _ hne
      obtain ⟨_, hsimp⟩ := hc i
      have hX : (X.subgroupOf (S.term i.castSucc)).Normal := inferInstance
      have key : ∀ (H K : Subgroup Qm) [(K.subgroupOf H).Normal], K = ⊥ → X < H →
          ⊥ < X → IsSimpleGroup (H ⧸ K.subgroupOf H) → False := by
        intro H K _ hK hlt hbot hsim
        have hmap : ((X.subgroupOf H).map (QuotientGroup.mk' (K.subgroupOf H))).Normal :=
          inferInstance
        have hker : ∀ z : H, z ∈ K.subgroupOf H → z = 1 := by
          intro z hz
          rw [Subgroup.mem_subgroupOf, hK, Subgroup.mem_bot] at hz
          exact Subtype.ext hz
        rcases hsim.eq_bot_or_eq_top_of_normal
          ((X.subgroupOf H).map (QuotientGroup.mk' (K.subgroupOf H))) with h | h
        · obtain ⟨⟨x, hx⟩, hx1⟩ := X.ne_bot_iff_exists_ne_one.1 hbot.ne'
          have : QuotientGroup.mk' (K.subgroupOf H) ⟨x, hlt.le hx⟩ ∈
              (X.subgroupOf H).map (QuotientGroup.mk' (K.subgroupOf H)) := ⟨_, hx, rfl⟩
          rw [h, Subgroup.mem_bot] at this
          have := hker _ ((QuotientGroup.eq_one_iff _).1 this)
          exact hx1 (Subtype.ext (congrArg Subtype.val this :))
        · refine hlt.not_ge fun y hy => ?_
          have : QuotientGroup.mk' (K.subgroupOf H) ⟨y, hy⟩ ∈
              (X.subgroupOf H).map (QuotientGroup.mk' (K.subgroupOf H)) := h ▸ Subgroup.mem_top _
          obtain ⟨a, ha, e⟩ := this
          have := hker _ (QuotientGroup.eq.1 e)
          rw [inv_mul_eq_one] at this
          rw [this] at ha
          exact ha
      exact key _ _ hb h2 h1 hsimp
  · rintro ⟨S, hchar, hs, hmax⟩
    obtain ⟨i, hb, hne⟩ := last_term S hs
    have all : ∀ X : Subgroup Z, X.Characteristic := by
      intro X
      rw [Subgroup.characteristic_iff_le_comap]
      intro φ x hx
      have hc : IsCyclic Z := inferInstance
      obtain ⟨m, hm⟩ := MonoidHom.map_cyclic (G := Z) φ.toMonoidHom
      have : φ x = x ^ m := hm x
      change φ x ∈ X
      rw [this]
      exact zpow_mem hx m
    obtain ⟨⟨x, hx⟩, hx1⟩ := (S.term i.castSucc).ne_bot_iff_exists_ne_one.1 hne
    obtain ⟨M, hle, h0, h1⟩ := zpow_mem_int _ hx (fun e => hx1 (Subtype.ext e))
    refine hmax i M (all M) ⟨?_, lt_of_le_of_ne hle h1⟩
    rw [hb]; exact bot_lt_iff_ne_bot.2 h0
  · have hfa := Arche.Lessons.Permutations.FinitaryAlternating.infinite_and_simple ℕ
    have := hfa.2
    refine ⟨Arche.Lessons.Permutations.FinitaryAlternating.finitaryAlternating ℕ, inferInstance,
      hfa.1, hfa.2, ?_, ?_, ?_⟩
    · intro H hn _
      by_cases h : ∃ n, H n = ⊤
      · obtain ⟨n, hn'⟩ := h
        rename_i hm
        exact ⟨n, fun i hi => (top_unique (hn' ▸ hm hi)).trans hn'.symm⟩
      · have : ∀ i, H i = ⊥ := fun i => by
          have := hn i
          exact (hfa.2.eq_bot_or_eq_top_of_normal (H i)).resolve_right fun e => h ⟨i, e⟩
        exact ⟨0, fun i _ => by rw [this, this]⟩
    · intro H hn hm
      by_cases h : ∃ n, H n = ⊥
      · obtain ⟨n, hn'⟩ := h
        exact ⟨n, fun i hi => (bot_unique (hn' ▸ hm hi)).trans hn'.symm⟩
      · have : ∀ i, H i = ⊤ := fun i => by
          have := hn i
          exact (hfa.2.eq_bot_or_eq_top_of_normal (H i)).resolve_left fun e => h ⟨i, e⟩
        exact ⟨0, fun i _ => by rw [this, this]⟩
    · intro H hn
      rcases hfa.2.eq_bot_or_eq_top_of_normal H with rfl | rfl
      · exact ⟨⊤, inferInstance, inferInstance, by simp, by simp⟩
      · exact ⟨⊥, inferInstance, inferInstance, by simp, by simp⟩

/-! ### Exercise 14 -/

open Arche.Lessons.Astra.SeriesIndecomposableGroups1.Chain

/-- The countable elementary abelian 2-group. -/
abbrev E := Multiplicative (ℕ →₀ ZMod 2)

theorem E_factor (H : Subgroup E) : IsDirectFactor H := by
  let e : Subgroup E ≃o Submodule (ZMod 2) (ℕ →₀ ZMod 2) :=
    (AddSubgroup.toSubgroup (A := ℕ →₀ ZMod 2)).symm.trans (AddSubgroup.toZModSubmodule 2)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (e H)
  have h : IsCompl H (e.symm W) := by
    rw [e.isCompl_iff, e.apply_symm_apply]; exact hW
  exact ⟨e.symm W, inferInstance, inferInstance, h.sup_eq_top, h.inf_eq_bot⟩

/-- The sequences supported in the first `n` places. -/
noncomputable def low (n : ℕ) : Subgroup E :=
  AddSubgroup.toSubgroup (A := ℕ →₀ ZMod 2)
    (Finsupp.supported (ZMod 2) (ZMod 2) (Set.Iio n)).toAddSubgroup

/-- The sequences that vanish in the first `n` places. -/
noncomputable def high (n : ℕ) : Subgroup E :=
  AddSubgroup.toSubgroup (A := ℕ →₀ ZMod 2)
    (Finsupp.supported (ZMod 2) (ZMod 2) (Set.Ici n)).toAddSubgroup

noncomputable def unit (n : ℕ) : E := Multiplicative.ofAdd (Finsupp.single n 1)

theorem mem_low (n m : ℕ) : unit m ∈ low n ↔ m < n := by
  change Finsupp.single m (1 : ZMod 2) ∈ Finsupp.supported (ZMod 2) (ZMod 2) (Set.Iio n) ↔ _
  rw [Finsupp.mem_supported, Finsupp.support_single _ (one_ne_zero' (ZMod 2))]
  simp

theorem mem_high (n m : ℕ) : unit m ∈ high n ↔ n ≤ m := by
  change Finsupp.single m (1 : ZMod 2) ∈ Finsupp.supported (ZMod 2) (ZMod 2) (Set.Ici n) ↔ _
  rw [Finsupp.mem_supported, Finsupp.support_single _ (one_ne_zero' (ZMod 2))]
  simp

theorem E_not_max : ¬ MaxOn E Subgroup.Normal := by
  intro h
  obtain ⟨n, hn⟩ := h low (fun i => inferInstance) (fun a b hab x hx =>
    Finsupp.supported_mono (M := ZMod 2) (R := ZMod 2) (Set.Iio_subset_Iio hab) hx)
  have : unit n ∈ low (n + 1) := (mem_low _ _).2 (Nat.lt_succ_self n)
  rw [hn (n + 1) (Nat.le_succ n), mem_low] at this
  exact lt_irrefl n this

theorem E_not_min : ¬ MinOn E Subgroup.Normal := by
  intro h
  obtain ⟨n, hn⟩ := h high (fun i => inferInstance) (fun a b hab x hx =>
    Finsupp.supported_mono (M := ZMod 2) (R := ZMod 2) (Set.Ici_subset_Ici.2 hab) hx)
  have : unit n ∈ high n := (mem_high _ _).2 le_rfl
  rw [← hn (n + 1) (Nat.le_succ n), mem_high] at this
  omega

theorem E_not_product : ¬ ∃ (n : ℕ) (H : Fin n → Subgroup E),
    IsInternalProduct H ∧ ∀ i, IsSimpleGroup (H i) := by
  rintro ⟨n, H, h, hs⟩
  have hfin : ∀ i, Finite (H i) := fun i => by
    have := hs i
    exact Nat.finite_of_card_ne_zero (IsSimpleGroup.prime_card (α := H i)).ne_zero
  have comm : Pairwise fun i j => ∀ x y : E, x ∈ H i → y ∈ H j → Commute x y :=
    fun i j _ x y _ _ => Commute.all x y
  have hsur : Function.Surjective (Subgroup.noncommPiCoprod (H := H) comm) := by
    rw [← MonoidHom.range_eq_top, Subgroup.noncommPiCoprod_range, h.generate]
  have : Finite E := Finite.of_surjective _ hsur
  have : Finite ℕ := Finite.of_injective unit fun a b e => by
    have := Multiplicative.ofAdd.injective e
    exact (Finsupp.single_left_inj one_ne_zero).1 this
  exact not_finite ℕ

/-- x.grp.series.mixed-sheet.14.solution -/
theorem ex14 :
    (∀ (G : Type*) [Group G], MaxOn G Subgroup.Normal ∨ MinOn G Subgroup.Normal →
      (∀ N : Subgroup G, N.Normal → IsDirectFactor N) →
      ∃ (n : ℕ) (H : Fin n → Subgroup G), IsInternalProduct H ∧ ∀ i, IsSimpleGroup (H i)) ∧
    (Infinite E ∧ (∀ N : Subgroup E, IsDirectFactor N) ∧
      (¬ ∃ (n : ℕ) (H : Fin n → Subgroup E), IsInternalProduct H ∧ ∀ i, IsSimpleGroup (H i)) ∧
      ¬ MaxOn E Subgroup.Normal ∧ ¬ MinOn E Subgroup.Normal) := by
  refine ⟨fun G _ hc hf => ?_, ?_, E_factor, E_not_product, E_not_max, E_not_min⟩
  · rcases subsingleton_or_nontrivial G with _ | _
    · exact ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0,
        Subsingleton.elim _ _⟩, fun i => i.elim0⟩
    obtain ⟨r, _, H, hr⟩ := (extremalCertificate G).1 hc
    refine ⟨r, H, ⟨hr.normal, hr.independent, hr.generate⟩, fun i => ?_⟩
    have hd := hr.isDirectProduct i
    obtain ⟨hne, hind⟩ := hr.indecomposable i
    refine { toNontrivial := hne, eq_bot_or_eq_top_of_normal := fun L hL => ?_ }
    set M : Subgroup G := L.map (H i).subtype with hM
    have hle : M ≤ H i := Subgroup.map_subtype_le L
    have hMn : M.Normal := by
      refine ⟨fun m hm g => ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := exists_mul hd g
      have hbm : b * m * b⁻¹ = m := by
        rw [← factors_commute hd (hle hm) hb, mul_inv_cancel_right]
      obtain ⟨x, hx, rfl⟩ := hm
      have : a * b * (x : G) * (a * b)⁻¹ = a * (x : G) * a⁻¹ := by
        calc a * b * (x : G) * (a * b)⁻¹ = a * (b * (H i).subtype x * b⁻¹) * a⁻¹ := by
              simp only [Subgroup.coe_subtype]; group
          _ = a * (x : G) * a⁻¹ := by rw [hbm]; rfl
      change a * b * (x : G) * (a * b)⁻¹ ∈ M
      rw [this]
      exact ⟨⟨a, ha⟩ * x * ⟨a, ha⟩⁻¹, hL.conj_mem x hx _, rfl⟩
    obtain ⟨M', _, hM'n, hsup, hinf⟩ := hf M hMn
    set K : Subgroup (H i) := M'.subgroupOf (H i) with hK
    have hKn : K.Normal := inferInstance
    have hprod : IsDirectProduct L K := by
      refine ⟨hL, hKn, ?_, ?_⟩
      · refine top_unique fun y _ => ?_
        obtain ⟨a, ha, b, hb, hab⟩ := exists_mul
          (H := M) (L := M') ⟨hMn, hM'n, hsup, hinf⟩ (y : G)
        have hbH : b ∈ H i := by
          have : b = a⁻¹ * y := by rw [← hab]; group
          rw [this]; exact mul_mem (inv_mem (hle ha)) y.2
        obtain ⟨x, hx, rfl⟩ := ha
        have : y = x * ⟨b, hbH⟩ := Subtype.ext hab.symm
        rw [this]
        exact mul_mem (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right hb)
      · rw [eq_bot_iff]
        rintro y ⟨hy, hy'⟩
        have : (y : G) ∈ M ⊓ M' := ⟨⟨y, hy, rfl⟩, hy'⟩
        rw [hinf, Subgroup.mem_bot] at this
        exact Subtype.ext this
    by_cases h1 : L = ⊥
    · exact .inl h1
    by_cases h2 : K = ⊥
    · refine .inr ?_
      have := hprod.2.2.1
      rwa [h2, sup_bot_eq] at this
    exact absurd ⟨L, K, h1, h2, hprod⟩ hind
  · exact Infinite.of_injective unit fun a b e =>
      (Finsupp.single_left_inj one_ne_zero).1 (Multiplicative.ofAdd.injective e)

/-! ### Exercise 15 -/

open Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Socle (soc)

/-- The orbit argument: a normal subgroup that is an internal product of non-abelian simple groups
lies in the socle. -/
theorem le_soc {G : Type*} [Group G] [Finite G] (N : Subgroup G) [hN : N.Normal] {k : ℕ}
    {S : Fin k → Subgroup N} (h : IsInternalProduct S) (hS : NonabelianSimple S) :
    N ≤ soc G ∧ ∃ 𝓜 : Set (Subgroup G), (∀ M ∈ 𝓜, MinimalNormal M ∧
      ∃ I : Set (Fin k), M = (part S I).map N.subtype) ∧ N = sSup 𝓜 := by
  have inj := N.subtype_injective
  have key : ∀ i, ∃ M : Subgroup G, (MinimalNormal M ∧
      ∃ I : Set (Fin k), M = (part S I).map N.subtype) ∧ (S i).map N.subtype ≤ M := by
    intro i
    set I : Set (Fin k) := {j | ∃ g : G,
      (S i).map (MulAut.conjNormal (H := N) g).toMonoidHom = S j} with hI
    have perm : ∀ (g : G) (j : Fin k), ∃ j', (S j).map (MulAut.conjNormal (H := N) g).toMonoidHom
        = S j' := fun g j => by
      obtain ⟨π, hπ⟩ := automorphism_permutes h hS (MulAut.conjNormal (H := N) g)
      exact ⟨π j, hπ j⟩
    have compose : ∀ (g g' : G) (A : Subgroup N),
        (A.map (MulAut.conjNormal (H := N) g).toMonoidHom).map
          (MulAut.conjNormal (H := N) g').toMonoidHom
          = A.map (MulAut.conjNormal (H := N) (g' * g)).toMonoidHom := by
      intro g g' A
      rw [Subgroup.map_map, map_mul]; rfl
    have mem_conj : ∀ (g : G) (A : Subgroup N) (x : N), x ∈ A →
        g * (x : G) * g⁻¹ ∈ (A.map (MulAut.conjNormal (H := N) g).toMonoidHom).map N.subtype := by
      intro g A x hx
      exact ⟨_, ⟨x, hx, rfl⟩, MulAut.conjNormal_apply g x⟩
    set M : Subgroup G := (part S I).map N.subtype with hM
    have hMn : M.Normal := by
      refine ⟨fun m hm g => ?_⟩
      have : M ≤ M.comap (MulAut.conj g).toMonoidHom := by
        rw [hM, Subgroup.map_le_iff_le_comap]
        refine iSup₂_le fun j hj x hx => ?_
        obtain ⟨g0, hg0⟩ := hj
        obtain ⟨j', hj'⟩ := perm g j
        have hj'I : j' ∈ I := ⟨g * g0, by rw [← compose, hg0, hj']⟩
        have h1 := mem_conj g (S j) x hx
        rw [hj'] at h1
        exact Subgroup.map_mono (le_part hj'I) h1
      exact this hm
    have hiI : i ∈ I := ⟨1, by
      rw [map_one]; exact Subgroup.map_id _⟩
    have hle : (S i).map N.subtype ≤ M := Subgroup.map_mono (le_part hiI)
    have hMN : M ≤ N := Subgroup.map_subtype_le _
    have hMne : M ≠ ⊥ := fun e => by
      rw [e, le_bot_iff, Subgroup.map_eq_bot_iff_of_injective _ inj] at hle
      exact ne_bot hS i hle
    refine ⟨M, ⟨⟨hMn, hMne, fun L hL hLM => ?_⟩, I, rfl⟩, hle⟩
    have hLN : (L.subgroupOf N).map N.subtype = L := by
      rw [Subgroup.map_subgroupOf_eq_of_le (hLM.trans hMN)]
    obtain ⟨J, hJ⟩ := normal_subgroups_by_centralisers h hS (L.subgroupOf N) inferInstance
    have hJI : J ⊆ I := by
      rw [← part_le_iff h hS, ← Subgroup.map_le_map_iff_of_injective inj, ← hJ, hLN]
      exact hLM
    rcases J.eq_empty_or_nonempty with h0 | ⟨j, hj⟩
    · left
      rw [← hLN, hJ, h0, part_empty, Subgroup.map_bot]
    · right
      refine le_antisymm hLM ?_
      have hjL : (S j).map N.subtype ≤ L := by
        rw [← hLN, hJ]; exact Subgroup.map_mono (le_part hj)
      obtain ⟨g0, hg0⟩ := hJI hj
      rw [hM, Subgroup.map_le_iff_le_comap]
      refine iSup₂_le fun j' hj' y hy => ?_
      obtain ⟨g1, hg1⟩ := hj'
      have e : (S j).map (MulAut.conjNormal (H := N) (g1 * g0⁻¹)).toMonoidHom = S j' := by
        rw [← hg0, compose, inv_mul_cancel_right, hg1]
      rw [← e] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have := hL.conj_mem _ (hjL ⟨x, hx, rfl⟩) (g1 * g0⁻¹)
      change ((MulAut.conjNormal (H := N) (g1 * g0⁻¹) x : N) : G) ∈ L
      rw [MulAut.conjNormal_apply]
      exact this
  choose M hM hle using key
  have hsup : N = sSup (Set.range M) := by
    refine le_antisymm ?_ (sSup_le ?_)
    · have : (⊤ : Subgroup N).map N.subtype ≤ sSup (Set.range M) := by
        rw [← h.generate, Subgroup.map_iSup]
        exact iSup_le fun i => (hle i).trans (le_sSup ⟨i, rfl⟩)
      rwa [← MonoidHom.range_eq_map, Subgroup.range_subtype] at this
    · rintro _ ⟨i, rfl⟩
      obtain ⟨I, hI⟩ := (hM i).2
      rw [hI]; exact Subgroup.map_subtype_le _
  refine ⟨?_, Set.range M, ?_, hsup⟩
  · conv_lhs => rw [hsup]
    refine sSup_le ?_
    rintro _ ⟨i, rfl⟩
    exact Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Socle.below (hM i).1
  · rintro _ ⟨i, rfl⟩
    exact hM i

open DihedralGroup in
/-- The Klein four-group `⟨r², s⟩` in the dihedral group of order 8. -/
def N4 : Subgroup (DihedralGroup 4) where
  carrier := {x | x = r 0 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [Set.mem_ofPred_eq] <;> decide
  inv_mem' := by
    intro a ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp only [Set.mem_ofPred_eq] <;> decide

instance : DecidablePred (· ∈ N4) := fun x => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

theorem card_two_simple {G : Type*} [Group G] (H : Subgroup G) (h : Nat.card H = 2) :
    IsSimpleGroup H :=
  isSimpleGroup_of_prime_card (p := 2) h

open DihedralGroup in
/-- x.grp.series.mixed-sheet.15.solution -/
theorem ex15 :
    -- the witness: N is normal, a product of two simple groups A = ⟨r²⟩ and B = ⟨s⟩,
    -- B is normal in N but not in G (step 3 fails), and N is not in the socle ⟨r²⟩
    (N4.Normal ∧ Nat.card N4 = 4 ∧
      (∃ A B : Subgroup N4, IsSimpleGroup A ∧ IsSimpleGroup B ∧ IsDirectProduct A B ∧
        A.map N4.subtype = Subgroup.zpowers (r 2) ∧ B.map N4.subtype = Subgroup.zpowers (sr 0)) ∧
      ¬ (Subgroup.zpowers (sr 0 : DihedralGroup 4)).Normal ∧
      ¬ MinimalNormal (Subgroup.zpowers (sr 0 : DihedralGroup 4)) ∧
      soc (DihedralGroup 4) = Subgroup.zpowers (r 2) ∧ ¬ N4 ≤ soc (DihedralGroup 4)) ∧
    -- what is true: N meets the socle
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G), N.Normal → N ≠ ⊥ → N ⊓ soc G ≠ ⊥) ∧
    -- and the claim holds for non-abelian factors
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (k : ℕ)
      (S : Fin k → Subgroup N), IsInternalProduct S → NonabelianSimple S →
      N ≤ soc G ∧ ∃ 𝓜 : Set (Subgroup G), (∀ M ∈ 𝓜, MinimalNormal M ∧
        ∃ I : Set (Fin k), M = (part S I).map N.subtype) ∧ N = sSup 𝓜) := by
  have hN : N4.Normal := ⟨by
    intro n hn g
    revert hn g n
    decide⟩
  have hc : Nat.card N4 = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have two : ∀ x : DihedralGroup 4, orderOf x = 2 → Nat.card (Subgroup.zpowers x) = 2 :=
    fun x h => by rw [Nat.card_zpowers, h]
  have o1 : orderOf (r 2 : DihedralGroup 4) = 2 := orderOf_eq_prime (by decide) (by decide)
  have o2 : orderOf (sr 0 : DihedralGroup 4) = 2 := orderOf_eq_prime (by decide) (by decide)
  have le1 : Subgroup.zpowers (r 2) ≤ N4 := Subgroup.zpowers_le.2 (by decide)
  have le2 : Subgroup.zpowers (sr 0) ≤ N4 := Subgroup.zpowers_le.2 (by decide)
  have mem2 : ∀ (x y : DihedralGroup 4), orderOf x = 2 → y ∈ Subgroup.zpowers x → y = 1 ∨ y = x := by
    intro x y h hy
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    have h2 : x ^ (2 : ℤ) = 1 := by
      have := pow_orderOf_eq_one x
      rw [h] at this; exact_mod_cast this
    obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Int.even_or_odd n
    · left
      rw [hm, ← two_mul, zpow_mul, h2, one_zpow]
    · right
      rw [hm, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  have hsr : ¬ (Subgroup.zpowers (sr 0 : DihedralGroup 4)).Normal := by
    intro h
    have := h.conj_mem _ (Subgroup.mem_zpowers (sr 0)) (r 1)
    rcases mem2 _ _ o2 this with h | h <;> revert h <;> decide
  have zn : (Subgroup.zpowers (r 2 : DihedralGroup 4)).Normal := by
    refine ⟨fun n hn g => ?_⟩
    rcases mem2 _ _ o1 hn with rfl | rfl
    · simp
    · have : ∀ g : DihedralGroup 4, g * r 2 * g⁻¹ = r 2 := by decide
      rw [this]; exact Subgroup.mem_zpowers _
  have zne : Subgroup.zpowers (r 2 : DihedralGroup 4) ≠ ⊥ := by
    rw [Ne, Subgroup.zpowers_eq_bot]; decide
  have zmin : MinimalNormal (Subgroup.zpowers (r 2 : DihedralGroup 4)) := by
    refine ⟨zn, zne, fun M _ hle => ?_⟩
    by_cases h : M = ⊥
    · exact .inl h
    obtain ⟨⟨y, hy⟩, hy1⟩ := M.ne_bot_iff_exists_ne_one.1 h
    rcases mem2 _ _ o1 (hle hy) with rfl | rfl
    · exact absurd (Subtype.ext rfl) hy1
    · exact .inr (le_antisymm hle (Subgroup.zpowers_le.2 hy))
  have contains : ∀ M : Subgroup (DihedralGroup 4), M.Normal → M ≠ ⊥ → r 2 ∈ M := by
    intro M hM hne
    obtain ⟨⟨y, hy⟩, hy1⟩ := M.ne_bot_iff_exists_ne_one.1 hne
    have hy1' : y ≠ 1 := fun e => hy1 (Subtype.ext e)
    have : ∀ y : DihedralGroup 4, y ≠ 1 → y = r 2 ∨ y * y = r 2 ∨
        r 1 * y * (r 1)⁻¹ * y⁻¹ = r 2 ∨ sr 0 * y * (sr 0)⁻¹ * y⁻¹ = r 2 := by decide
    rcases this y hy1' with h | h | h | h
    · exact h ▸ hy
    · exact h ▸ mul_mem hy hy
    · exact h ▸ mul_mem (hM.conj_mem _ hy _) (inv_mem hy)
    · exact h ▸ mul_mem (hM.conj_mem _ hy _) (inv_mem hy)
  have hsoc : soc (DihedralGroup 4) = Subgroup.zpowers (r 2) := by
    refine le_antisymm (iSup₂_le fun M hM => ?_)
      (Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Socle.below zmin)
    have h2 : Subgroup.zpowers (r 2) ≤ M := Subgroup.zpowers_le.2 (contains M hM.1 hM.2.1)
    rcases hM.2.2 _ zn h2 with h | h
    · exact absurd h zne
    · exact h ▸ le_rfl
  refine ⟨⟨hN, hc, ?_, hsr, fun h => hsr h.1, hsoc, ?_⟩, ?_, ?_⟩
  · have m1 := Subgroup.map_subgroupOf_eq_of_le le1
    have m2 := Subgroup.map_subgroupOf_eq_of_le le2
    refine ⟨(Subgroup.zpowers (r 2)).subgroupOf N4, (Subgroup.zpowers (sr 0)).subgroupOf N4,
      ?_, ?_, ?_, m1, m2⟩
    · exact card_two_simple _ (by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le1).toEquiv, two _ o1])
    · exact card_two_simple _ (by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le2).toEquiv, two _ o2])
    · have comm : ∀ a b : N4, a * b = b * a := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        apply Subtype.ext
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
          (simp only [Subgroup.coe_mul]; try decide)
      have nrm : ∀ A : Subgroup N4, A.Normal := fun A => ⟨fun a ha g => by
        rw [comm g a, mul_inv_cancel_right]; exact ha⟩
      refine ⟨nrm _, nrm _, ?_, ?_⟩
      · refine top_unique fun x _ => ?_
        have gA : (⟨r 2, by decide⟩ : N4) ∈ (Subgroup.zpowers (r 2)).subgroupOf N4 :=
          Subgroup.mem_zpowers (r 2 : DihedralGroup 4)
        have gB : (⟨sr 0, by decide⟩ : N4) ∈ (Subgroup.zpowers (sr 0)).subgroupOf N4 :=
          Subgroup.mem_zpowers (sr 0 : DihedralGroup 4)
        obtain ⟨x, hx⟩ := x
        rcases hx with rfl | rfl | rfl | rfl
        · exact one_mem _
        · exact Subgroup.mem_sup_left gA
        · exact Subgroup.mem_sup_right gB
        · have := mul_mem (Subgroup.mem_sup_left (T := (Subgroup.zpowers (sr 0)).subgroupOf N4) gA)
            (Subgroup.mem_sup_right (S := (Subgroup.zpowers (r 2)).subgroupOf N4) gB)
          have e : (⟨sr 2, by decide⟩ : N4) = ⟨r 2, by decide⟩ * ⟨sr 0, by decide⟩ :=
            Subtype.ext (show (sr 2 : DihedralGroup 4) = r 2 * sr 0 by decide)
          exact e ▸ this
      · rw [eq_bot_iff]
        rintro ⟨x, hx⟩ ⟨h1, h2⟩
        rcases mem2 _ _ o1 h1 with h | h
        · exact Subtype.ext h
        · change x = r 2 at h
          rcases mem2 _ _ o2 h2 with h' | h'
          · exact Subtype.ext h'
          · change x = sr 0 at h'
            rw [h] at h'
            exact absurd h' (by decide)
  · intro h
    rw [hsoc] at h
    have : (sr 0 : DihedralGroup 4) ∈ Subgroup.zpowers (r 2) := h (by decide)
    rcases mem2 _ _ o1 this with h | h <;> revert h <;> decide
  · intro G _ _ N hn hne
    exact ((Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Socle.socle G).2.2 inferInstance).2.1
      N hn hne
  · intro G _ _ N _ k S h hS
    exact le_soc N h hS

/-! ### Exercise 12 -/

open Arche.Lessons.GroupSeries.JordanHolder (multiplicity_of_equivalent)
open Arche.Lessons.GroupSeries.Tools

universe u

/-- In a finite solvable group, the multiplicity of a factor is read from the order. -/
theorem mult_solvable {G : Type u} [Group G] [Finite G] [Group.IsSolvable G] (S : Series G)
    (hS : S.IsComposition) (X : Type u) [Group X] :
    Arche.Lessons.GroupSeries.JordanHolder.multiplicity S X = if (Nat.card X).Prime then (Nat.card G).factorization (Nat.card X) else 0 := by
  classical
  have hsub : S.IsSubnormal := fun i => (hS i).choose
  have hfac : ∀ i : Fin S.length, haveI := hsub i
      (Nat.card (Factor (S.term i.castSucc) (S.term i.succ))).Prime := by
    intro i
    have := hsub i
    have : IsSimpleGroup (Factor (S.term i.castSucc) (S.term i.succ)) := (hS i).choose_spec
    have hsol : Group.IsSolvable (Factor (S.term i.castSucc) (S.term i.succ)) := inferInstance
    have hc := (IsSimpleGroup.comm_iff_isSolvable
      (G := Factor (S.term i.castSucc) (S.term i.succ))).2 hsol
    let : CommGroup (Factor (S.term i.castSucc) (S.term i.succ)) :=
      { (inferInstance : Group (Factor (S.term i.castSucc) (S.term i.succ))) with mul_comm := hc }
    exact IsSimpleGroup.prime_card
  set q : Fin S.length → ℕ := fun i => haveI := hsub i
    Nat.card (Factor (S.term i.castSucc) (S.term i.succ)) with hq
  have hcard : Nat.card G = ∏ i, q i :=
    ((Arche.Lessons.GroupSeries.OrderFromFactors.order_from_factors.2 S hsub).2.2
      inferInstance).1
  have hiff : ∀ i, FactorHas (fun R _ => Nonempty (R ≃* X)) (S.term i.castSucc) (S.term i.succ)
      ↔ q i = Nat.card X := by
    intro i
    have := hsub i
    constructor
    · rintro ⟨_, ⟨e⟩⟩
      exact Nat.card_congr e.toEquiv
    · intro h
      have : Fact (q i).Prime := ⟨hfac i⟩
      exact ⟨hsub i, ⟨mulEquivOfPrimeCardEq (p := q i) rfl h.symm⟩⟩
  rw [Arche.Lessons.GroupSeries.JordanHolder.multiplicity, Nat.card_congr (Equiv.subtypeEquivRight hiff)]
  split_ifs with hp
  · have : Fact (Nat.card X).Prime := ⟨hp⟩
    rw [hcard, Nat.factorization_prod_apply
      (fun i _ => (hfac i).ne_zero)]
    have : ∀ i, (q i).factorization (Nat.card X) = if q i = Nat.card X then 1 else 0 := by
      intro i
      have h : (q i).Prime := hfac i
      rw [h.factorization, Finsupp.single_apply]
      split_ifs <;> first | rfl | omega
    rw [Finset.sum_congr rfl (fun i _ => this i)]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  · have : IsEmpty {i // q i = Nat.card X} := ⟨fun ⟨i, h⟩ => hp (h ▸ hfac i)⟩
    exact Nat.card_of_isEmpty

theorem val_eq (p k m : ℕ) (hp : p.Prime) (h : ¬ p ∣ m) : (p ^ k * m).factorization p = k := by
  have hm : m ≠ 0 := fun e => h (e ▸ dvd_zero p)
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm,
    add_apply, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd h, add_zero]

abbrev C2 := Multiplicative (ZMod 2)
abbrev C3 := Multiplicative (ZMod 3)
abbrev S4 := Equiv.Perm (Fin 4)
abbrev A4 := alternatingGroup (Fin 4)

theorem card_C2 : Nat.card C2 = 2 := by rw [Nat.card_eq_fintype_card]; rfl
theorem card_C3 : Nat.card C3 = 3 := by rw [Nat.card_eq_fintype_card]; rfl

def kleinA : Subgroup A4 where
  carrier := {x | x * x = 1}
  one_mem' := one_mul 1
  mul_mem' := by
    intro a b ha hb
    change a * b * (a * b) = 1
    change a * a = 1 at ha
    change b * b = 1 at hb
    revert a b
    decide
  inv_mem' := by
    intro a ha
    change a * a = 1 at ha
    change a⁻¹ * a⁻¹ = 1
    rw [← mul_inv_rev, ha, inv_one]

instance : DecidablePred (· ∈ kleinA) := fun x => inferInstanceAs (Decidable (x * x = 1))

theorem solvA4 : Group.IsSolvable A4 := by
  have hn : kleinA.Normal := ⟨fun n hn g => by
    change g * n * g⁻¹ * (g * n * g⁻¹) = 1
    change n * n = 1 at hn
    calc g * n * g⁻¹ * (g * n * g⁻¹) = g * (n * n) * g⁻¹ := by group
      _ = 1 := by rw [hn, mul_one, mul_inv_cancel]⟩
  have h1 : Group.IsSolvable kleinA := by
    have : ∀ a b : A4, a * a = 1 → b * b = 1 → a * b = b * a := by decide
    exact Group.isSolvable_of_comm fun a b => Subtype.ext (this a.1 b.1 a.2 b.2)
  have h2 : Group.IsSolvable (A4 ⧸ kleinA) := by
    have hk : Nat.card kleinA = 4 := by
      rw [Nat.card_eq_fintype_card]
      decide
    have h12 : Nat.card A4 = 12 := by rw [Nat.card_eq_fintype_card]; decide
    have h3 : Nat.card (A4 ⧸ kleinA) = 3 := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup kleinA
      rw [h12, hk] at this
      omega
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have := isCyclic_of_prime_card h3
    let : CommGroup (A4 ⧸ kleinA) := IsCyclic.commGroup
    infer_instance
  exact Group.isSolvable_of_ker_le_range kleinA.subtype (QuotientGroup.mk' kleinA)
    (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

theorem solvS4 : Group.IsSolvable S4 := by
  have := solvA4
  exact Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 4)).subtype
    (Equiv.Perm.sign : S4 →* ℤˣ) (by rw [Subgroup.range_subtype, alternatingGroup_eq_sign_ker])

def S3in : Subgroup S4 := MulAction.stabilizer S4 (3 : Fin 4)

def V4in : Subgroup S4 where
  carrier := {x | x * x = 1 ∧ Equiv.Perm.sign x = 1}
  one_mem' := ⟨one_mul 1, map_one _⟩
  mul_mem' := by
    intro a b ha hb
    change a * b * (a * b) = 1 ∧ Equiv.Perm.sign (a * b) = 1
    change a * a = 1 ∧ Equiv.Perm.sign a = 1 at ha
    change b * b = 1 ∧ Equiv.Perm.sign b = 1 at hb
    revert a b
    decide
  inv_mem' := by
    intro a ha
    change a * a = 1 ∧ Equiv.Perm.sign a = 1 at ha
    change a⁻¹ * a⁻¹ = 1 ∧ Equiv.Perm.sign a⁻¹ = 1
    refine ⟨by rw [← mul_inv_rev, ha.1, inv_one], by rw [map_inv, ha.2, inv_one]⟩

/-- A Sylow 2-subgroup of `S₄`: the permutations that preserve the parity classes. -/
def D8in : Subgroup S4 where
  carrier := {σ | ∀ x y : Fin 4, ((σ x).val % 2 = (σ y).val % 2 ↔ x.val % 2 = y.val % 2)}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {a b} ha hb x y => (ha (b x) (b y)).trans (hb x y)
  inv_mem' := fun {a} ha x y => by
    have := ha (a.symm x) (a.symm y)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm

instance : DecidablePred (· ∈ S3in) := fun x =>
  inferInstanceAs (Decidable (x 3 = 3))
instance : DecidablePred (· ∈ V4in) := fun x =>
  inferInstanceAs (Decidable (x * x = 1 ∧ Equiv.Perm.sign x = 1))
instance : DecidablePred (· ∈ D8in) := fun σ =>
  inferInstanceAs (Decidable (∀ x y : Fin 4, ((σ x).val % 2 = (σ y).val % 2 ↔ x.val % 2 = y.val % 2)))

/-- x.grp.series.mixed-sheet.12.solution -/
theorem ex12 :
    -- the proof, with its lines T, V, P, R, U
    (∀ (G : Type u) [Group G] [Finite G] (H N : Subgroup G) [N.Normal], H ⊔ N = ⊤ →
      Nonempty (H ⧸ N.subgroupOf H ≃* G ⧸ N) ∧
      ∀ (S : Series G) (T : Series H) (U : Series N) (V : Series (N.subgroupOf H))
        (W : Series (H ⧸ N.subgroupOf H)) (Q : Series (G ⧸ N)),
        S.IsComposition → T.IsComposition → U.IsComposition → V.IsComposition →
        W.IsComposition → Q.IsComposition → ∀ (X : Type u) [Group X],
          Arche.Lessons.GroupSeries.JordanHolder.multiplicity T X = Arche.Lessons.GroupSeries.JordanHolder.multiplicity V X + Arche.Lessons.GroupSeries.JordanHolder.multiplicity W X ∧
          Arche.Lessons.GroupSeries.JordanHolder.multiplicity Q X = Arche.Lessons.GroupSeries.JordanHolder.multiplicity W X ∧
          Arche.Lessons.GroupSeries.JordanHolder.multiplicity Q X ≤ Arche.Lessons.GroupSeries.JordanHolder.multiplicity T X ∧
          Arche.Lessons.GroupSeries.JordanHolder.multiplicity S X = Arche.Lessons.GroupSeries.JordanHolder.multiplicity U X + Arche.Lessons.GroupSeries.JordanHolder.multiplicity Q X ∧
          Arche.Lessons.GroupSeries.JordanHolder.multiplicity S X ≤ Arche.Lessons.GroupSeries.JordanHolder.multiplicity T X + Arche.Lessons.GroupSeries.JordanHolder.multiplicity U X ∧
          (Arche.Lessons.GroupSeries.JordanHolder.multiplicity S X ≠ 0 → Arche.Lessons.GroupSeries.JordanHolder.multiplicity T X ≠ 0 ∨ Arche.Lessons.GroupSeries.JordanHolder.multiplicity U X ≠ 0)) ∧
    -- (Q) does hold for subnormal subgroups
    (∀ (G : Type u) [Group G] [Finite G] (H : Subgroup G), H.IsSubnormal →
      ∀ (S : Series G) (T : Series H), S.IsComposition → T.IsComposition →
        ∀ (X : Type u) [Group X], Arche.Lessons.GroupSeries.JordanHolder.multiplicity T X ≤ Arche.Lessons.GroupSeries.JordanHolder.multiplicity S X) ∧
    -- (Q) is false in general: A₄ ≤ A₅
    (∃ H : Subgroup (alternatingGroup (Fin 5)), Nonempty (A4 ≃* H) ∧
      (∃ S : Series (alternatingGroup (Fin 5)), S.IsComposition) ∧
      (∃ T : Series H, T.IsComposition) ∧
      ∀ (S : Series (alternatingGroup (Fin 5))) (T : Series H), S.IsComposition →
        T.IsComposition → Arche.Lessons.GroupSeries.JordanHolder.multiplicity T C2 = 2 ∧ Arche.Lessons.GroupSeries.JordanHolder.multiplicity S C2 = 0) ∧
    -- the instance S₄ = S₃ V₄
    (V4in.Normal ∧ Nat.card S3in = 6 ∧ Nat.card V4in = 4 ∧ S3in ⊓ V4in = ⊥ ∧ S3in ⊔ V4in = ⊤ ∧
      ∀ (S : Series S4) (T : Series S3in) (U : Series V4in), S.IsComposition → T.IsComposition →
        U.IsComposition → Arche.Lessons.GroupSeries.JordanHolder.multiplicity T C2 = 1 ∧ Arche.Lessons.GroupSeries.JordanHolder.multiplicity T C3 = 1 ∧
          Arche.Lessons.GroupSeries.JordanHolder.multiplicity U C2 = 2 ∧ ∀ (X : Type) [Group X],
            Arche.Lessons.GroupSeries.JordanHolder.multiplicity S X = Arche.Lessons.GroupSeries.JordanHolder.multiplicity T X + Arche.Lessons.GroupSeries.JordanHolder.multiplicity U X) ∧
    -- the instance S₄ = D A₄; here H ∩ N ≠ 1, so line (S) is not available
    (Nat.card D8in = 8 ∧ D8in ⊔ alternatingGroup (Fin 4) = ⊤ ∧
      D8in ⊓ alternatingGroup (Fin 4) = V4in ∧ D8in ⊓ alternatingGroup (Fin 4) ≠ ⊥ ∧
      ∀ (S : Series S4) (T : Series D8in) (U : Series A4), S.IsComposition → T.IsComposition →
        U.IsComposition → Arche.Lessons.GroupSeries.JordanHolder.multiplicity S C2 = 3 ∧ Arche.Lessons.GroupSeries.JordanHolder.multiplicity T C2 = 3 ∧
          Arche.Lessons.GroupSeries.JordanHolder.multiplicity U C2 = 2 ∧ Arche.Lessons.GroupSeries.JordanHolder.multiplicity S C2 < Arche.Lessons.GroupSeries.JordanHolder.multiplicity T C2 + Arche.Lessons.GroupSeries.JordanHolder.multiplicity U C2) := by
  have claim := @Arche.Lessons.Astra.SeriesJordanHolder1.Length.byCutting
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ H N _ htop
    let f : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype
    have hf : Function.Surjective f := by
      intro y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
      have hx : x ∈ H ⊔ N := htop ▸ Subgroup.mem_top x
      obtain ⟨h, hh, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hx
      refine ⟨⟨h, hh⟩, ?_⟩
      change (h : G ⧸ N) = ((h * n : G) : G ⧸ N)
      rw [QuotientGroup.eq]
      simpa using hn
    have hk : f.ker = N.subgroupOf H := by
      ext x
      change (((x : G)) : G ⧸ N) = 1 ↔ (x : G) ∈ N
      exact QuotientGroup.eq_one_iff _
    let e : H ⧸ N.subgroupOf H ≃* G ⧸ N :=
      (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hf)
    refine ⟨⟨e⟩, fun S T U V W Q hS hT hU hV hW hQ X _ => ?_⟩
    have h1 := (((claim T hT).1 (N.subgroupOf H)).2 V W hV hW).2 X
    have h2 := (((claim S hS).1 N).2 U Q hU hQ).2 X
    have h3 : Arche.Lessons.GroupSeries.JordanHolder.multiplicity Q X = Arche.Lessons.GroupSeries.JordanHolder.multiplicity W X := by
      have hs : W.IsSubnormal := isSubnormal_of_factorsHave hW
      have hc : (transport W e).IsComposition := transport_factorsHave
        Arche.Lessons.GroupSeries.UnrefinableSeries.isSimpleGroup_invariant hW e
      rw [(Arche.Lessons.GroupSeries.JordanHolder.by_refinements Q _ hQ hc).multiplicity_eq X]
      exact (multiplicity_of_equivalent (transport_equivalent hs e) X).symm
    refine ⟨h1, h3, by omega, h2, by omega, by omega⟩
  · intro G _ _ H hH S T hS hT X _
    exact (((claim S hS).2 H hH).2 T hT) X
  · let e5 : Fin 4 ≃ {x : Fin 5 // x ≠ 4} := finSuccAboveEquiv 4
    let g : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 5) := Equiv.Perm.extendDomainHom e5
    let f : A4 →* alternatingGroup (Fin 5) :=
      (g.comp (alternatingGroup (Fin 4)).subtype).codRestrict _ fun x => by
        change Equiv.Perm.sign ((x : S4).extendDomain e5) = 1
        rw [Equiv.Perm.sign_extendDomain]
        exact x.2
    have hf : Function.Injective f := fun a b h => by
      have h' : g a = g b := congrArg Subtype.val h
      exact Subtype.ext (Equiv.Perm.extendDomainHom_injective e5 h')
    let e : A4 ≃* f.range := MonoidHom.ofInjective hf
    have := solvA4
    have : Group.IsSolvable f.range :=
      Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
    have h12 : Nat.card f.range = 12 := by
      rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]; decide
    have h60 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
      alternatingGroup.isSimpleGroup (by simp)
    refine ⟨f.range, ⟨e⟩, Arche.Lessons.GroupSeries.UnrefinableSeries.exists_composition_by_length _,
      Arche.Lessons.GroupSeries.UnrefinableSeries.exists_composition_by_length _,
      fun S T hS hT => ⟨?_, ?_⟩⟩
    · rw [mult_solvable T hT C2, card_C2, ite_eq_left Nat.prime_two, h12,
        show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, val_eq 2 2 3 (by norm_num) (by norm_num)]
    · have : IsEmpty {i : Fin S.length // FactorHas (fun R _ => Nonempty (R ≃* C2))
          (S.term i.castSucc) (S.term i.succ)} := by
        refine ⟨fun ⟨i, hn, ⟨φ⟩⟩ => ?_⟩
        have hc : (S.term i.succ).relIndex (S.term i.castSucc) = 2 := by
          rw [← card_C2]; exact Nat.card_congr φ.toEquiv
        have hsub : S.IsSubnormal := fun i => (hS i).choose
        have h0 : 0 < S.length := by have := i.2; omega
        have t0 : tm S 0 = ⊤ := tm_zero S
        have t1 : tm S 1 = ⊥ := by
          have hn1 : ((tm S 1).subgroupOf (tm S 0)).Normal :=
            (factorsHave_iff.1 hS 0 h0).choose
          have : (tm S 1).Normal := ⟨fun x hx g => by
            have := hn1.conj_mem ⟨x, by rw [t0]; trivial⟩ hx ⟨g, by rw [t0]; trivial⟩
            exact this⟩
          refine (hsimple.eq_bot_or_eq_top_of_normal (tm S 1)).resolve_right fun h => ?_
          have := Arche.Lessons.GroupSeries.UnrefinableSeries.strict_of_isComposition hS
          exact (Arche.Lessons.GroupSeries.Tools.strict_iff.1 this 0 h0)
            (h.trans t0.symm)
        rw [← Arche.Lessons.GroupSeries.Tools.tm_val, ← Arche.Lessons.GroupSeries.Tools.tm_val] at hc
        simp only [Fin.val_succ, Fin.val_castSucc] at hc
        rcases Nat.eq_zero_or_pos i.val with hi | hi
        · rw [hi, t0, show (0 : ℕ) + 1 = 1 from rfl, t1, Subgroup.relIndex_top_right,
            Subgroup.index_bot, h60] at hc
          omega
        · have : tm S i.val = ⊥ := le_bot_iff.1 (t1 ▸ tm_antitone S hi)
          have h' : tm S (i.val + 1) = ⊥ := le_bot_iff.1 (this ▸ tm_antitone S i.val.le_succ)
          rw [this, h', Subgroup.relIndex_self] at hc
          omega
      exact Nat.card_of_isEmpty
  · have := solvS4
    have hn : V4in.Normal := ⟨fun n hn g => by
      change g * n * g⁻¹ * (g * n * g⁻¹) = 1 ∧ Equiv.Perm.sign (g * n * g⁻¹) = 1
      change n * n = 1 ∧ Equiv.Perm.sign n = 1 at hn
      refine ⟨?_, by rw [map_mul, map_mul, hn.2, map_inv, mul_one, mul_inv_cancel]⟩
      calc g * n * g⁻¹ * (g * n * g⁻¹) = g * (n * n) * g⁻¹ := by group
        _ = 1 := by rw [hn.1, mul_one, mul_inv_cancel]⟩
    have c6 : Nat.card S3in = 6 := by rw [Nat.card_eq_fintype_card]; decide
    have c4 : Nat.card V4in = 4 := by rw [Nat.card_eq_fintype_card]; decide
    have c24 : Nat.card S4 = 24 := by rw [Nat.card_eq_fintype_card]; decide
    have hinf : S3in ⊓ V4in = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have : ∀ x : S4, x ∈ S3in → x ∈ V4in → x = 1 := by decide
      exact this x hx.1 hx.2
    have hsup : S3in ⊔ V4in = ⊤ := by
      refine top_unique fun x _ => ?_
      have : ∀ x : S4, ∃ a : S4, a ∈ S3in ∧ a⁻¹ * x ∈ V4in := by decide
      obtain ⟨a, ha, hb⟩ := this x
      have := mul_mem (Subgroup.mem_sup_left (T := V4in) ha) (Subgroup.mem_sup_right (S := S3in) hb)
      rwa [mul_inv_cancel_left] at this
    refine ⟨hn, c6, c4, hinf, hsup, fun S T U hS hT hU => ?_⟩
    have v2 : (Nat.factorization 6) 2 = 1 := by
      rw [show (6 : ℕ) = 2 ^ 1 * 3 by norm_num, val_eq 2 1 3 (by norm_num) (by norm_num)]
    have v3 : (Nat.factorization 6) 3 = 1 := by
      rw [show (6 : ℕ) = 3 ^ 1 * 2 by norm_num, val_eq 3 1 2 Nat.prime_three (by norm_num)]
    have v4 : (Nat.factorization 4) 2 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 * 1 by norm_num, val_eq 2 2 1 (by norm_num) (by norm_num)]
    refine ⟨?_, ?_, ?_, fun X _ => ?_⟩
    · rw [mult_solvable T hT C2, card_C2, ite_eq_left Nat.prime_two, c6, v2]
    · rw [mult_solvable T hT C3, card_C3, ite_eq_left Nat.prime_three, c6, v3]
    · rw [mult_solvable U hU C2, card_C2, ite_eq_left Nat.prime_two, c4, v4]
    · rw [mult_solvable S hS X, mult_solvable T hT X, mult_solvable U hU X]
      split_ifs with hp
      · have : Fact (Nat.card X).Prime := ⟨hp⟩
        rw [c24, c6, c4, show (24 : ℕ) = 6 * 4 by norm_num,
          Nat.factorization_mul (by norm_num) (by norm_num), add_apply]
      · rfl
  · have := solvS4
    have := solvA4
    have c8 : Nat.card D8in = 8 := by rw [Nat.card_eq_fintype_card]; decide
    have c12 : Nat.card A4 = 12 := by rw [Nat.card_eq_fintype_card]; decide
    have c24 : Nat.card S4 = 24 := by rw [Nat.card_eq_fintype_card]; decide
    have hinf : D8in ⊓ alternatingGroup (Fin 4) = V4in := by
      ext x
      have : ∀ x : S4, (x ∈ D8in ∧ Equiv.Perm.sign x = 1) ↔ x ∈ V4in := by decide
      exact this x
    have hsup : D8in ⊔ alternatingGroup (Fin 4) = ⊤ := by
      refine top_unique fun x _ => ?_
      have : ∀ x : S4, ∃ a : S4, a ∈ D8in ∧ Equiv.Perm.sign (a⁻¹ * x) = 1 := by decide
      obtain ⟨a, ha, hb⟩ := this x
      have := mul_mem (Subgroup.mem_sup_left (T := alternatingGroup (Fin 4)) ha)
        (Subgroup.mem_sup_right (S := D8in) (Equiv.Perm.mem_alternatingGroup.2 hb))
      rwa [mul_inv_cancel_left] at this
    refine ⟨c8, hsup, hinf, ?_, fun S T U hS hT hU => ?_⟩
    · rw [hinf, Ne, Subgroup.eq_bot_iff_card]
      have c4 : Nat.card V4in = 4 := by rw [Nat.card_eq_fintype_card]; decide
      omega
    have s3 : Arche.Lessons.GroupSeries.JordanHolder.multiplicity S C2 = 3 := by
      rw [mult_solvable S hS C2, card_C2, ite_eq_left Nat.prime_two, c24,
        show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, val_eq 2 3 3 (by norm_num) (by norm_num)]
    have t3 : Arche.Lessons.GroupSeries.JordanHolder.multiplicity T C2 = 3 := by
      rw [mult_solvable T hT C2, card_C2, ite_eq_left Nat.prime_two, c8,
        show (8 : ℕ) = 2 ^ 3 * 1 by norm_num, val_eq 2 3 1 (by norm_num) (by norm_num)]
    have u2 : Arche.Lessons.GroupSeries.JordanHolder.multiplicity U C2 = 2 := by
      rw [mult_solvable U hU C2, card_C2, ite_eq_left Nat.prime_two, c12,
        show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, val_eq 2 2 3 (by norm_num) (by norm_num)]
    exact ⟨s3, t3, u2, by omega⟩

/-! ### Exercise 16 -/

open Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1
open Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Recursion

/-- `A` and `B` have no composition factor in common. -/
def NoCommon (A B : Type u) [Group A] [Group B] : Prop :=
  ∀ (S : Series A) (T : Series B), S.IsComposition → T.IsComposition →
    ∀ (X : Type u) [Group X], Arche.Lessons.GroupSeries.JordanHolder.multiplicity S X = 0 ∨
      Arche.Lessons.GroupSeries.JordanHolder.multiplicity T X = 0

theorem quot_simple {G : Type*} [Group G] (M : Subgroup G) [M.Normal] (h : MaximalNormal M) :
    IsSimpleGroup (G ⧸ M) := by
  have hs : Function.Surjective (QuotientGroup.mk' M) := QuotientGroup.mk'_surjective M
  have : Nontrivial (G ⧸ M) := by
    rw [← not_subsingleton_iff_nontrivial, QuotientGroup.subsingleton_iff]
    exact h.2.1
  refine ⟨fun N hN => ?_⟩
  have e : (N.comap (QuotientGroup.mk' M)).map (QuotientGroup.mk' M) = N :=
    Subgroup.map_comap_eq_self_of_surjective hs N
  have hle : M ≤ N.comap (QuotientGroup.mk' M) := fun x hx => by
    change (x : G ⧸ M) ∈ N
    rw [(QuotientGroup.eq_one_iff x).2 hx]; exact one_mem N
  rcases h.2.2 _ (hN.comap _) hle with k | k
  · left
    rw [← e, k, QuotientGroup.map_mk'_self]
  · right
    rw [← e, k, Subgroup.map_top_of_surjective _ hs]

theorem exComp (G : Type u) [Group G] [Finite G] : ∃ S : Series G, S.IsComposition :=
  Arche.Lessons.GroupSeries.UnrefinableSeries.exists_composition_by_length G

theorem len_simple (Q : Type u) [Group Q] [Finite Q] [IsSimpleGroup Q] : len Q = 1 := by
  have h : MaximalNormal (⊥ : Subgroup Q) := by
    refine ⟨inferInstance, bot_ne_top, fun M hM _ => ?_⟩
    exact hM.eq_bot_or_eq_top
  rw [step ⟨⊥, h⟩]
  have : len (⊥ : Subgroup Q) = 0 :=
    Arche.Lessons.GroupSeries.JordanHolder.length_eq_zero (chosen (⊥ : Subgroup Q)).property
  rw [this]

theorem cs_simple (Q : Type u) [Group Q] [Finite Q] [IsSimpleGroup Q] : Nat.card (CS Q) = 1 := by
  have : Nontrivial Q := IsSimpleGroup.toNontrivial
  have h : MaximalNormal (⊥ : Subgroup Q) :=
    ⟨inferInstance, bot_ne_top, fun M hM _ => hM.eq_bot_or_eq_top⟩
  have u : ∀ M : MN Q, M = ⟨⊥, h⟩ := fun M => Subtype.ext (by
    have := M.2.1
    exact this.eq_bot_or_eq_top.resolve_right M.2.2.1)
  rw [Recursion.sum, Fintype.sum_eq_single (⟨⊥, h⟩ : MN Q) fun M hM => absurd (u M) hM]
  exact Recursion.trivial (⊥ : Subgroup Q)

/-- The only composition factor of a simple group is itself. -/
theorem simple_factor (Q : Type u) [Group Q] [Finite Q] [IsSimpleGroup Q] (S : Series Q)
    (hS : S.IsComposition) (X : Type u) [Group X]
    (h : Arche.Lessons.GroupSeries.JordanHolder.multiplicity S X ≠ 0) :
    Nat.card X = Nat.card Q := by
  rw [Arche.Lessons.GroupSeries.JordanHolder.multiplicity] at h
  obtain ⟨⟨i, hn, ⟨e⟩⟩⟩ := (Nat.card_ne_zero.1 h).1
  have hl : S.length = 1 := (Recursion.length ⟨S, hS⟩).trans (len_simple Q)
  rw [← Nat.card_congr e.toEquiv]
  have h0 : i.val = 0 := by have := i.2; omega
  have a : S.term i.castSucc = ⊤ := by
    rw [← tm_val, Fin.val_castSucc, h0, tm_zero]
  have b : S.term i.succ = ⊥ := by
    rw [← tm_val, Fin.val_succ, h0]; exact tm_of_le S (by omega)
  change (S.term i.succ).relIndex (S.term i.castSucc) = _
  rw [a, b, Subgroup.relIndex_top_right, Subgroup.index_bot]

/-- A simple group occurs among its own composition factors. -/
theorem simple_occurs (Q : Type u) [Group Q] [Finite Q] [IsSimpleGroup Q] (S : Series Q)
    (hS : S.IsComposition) : Arche.Lessons.GroupSeries.JordanHolder.multiplicity S Q ≠ 0 := by
  have hl : S.length = 1 := (Recursion.length ⟨S, hS⟩).trans (len_simple Q)
  rw [Arche.Lessons.GroupSeries.JordanHolder.multiplicity, Nat.card_ne_zero]
  refine ⟨?_, inferInstance⟩
  let i : Fin S.length := ⟨0, by omega⟩
  have a : S.term i.castSucc = ⊤ := by
    rw [← tm_val, Fin.val_castSucc]; exact tm_zero S
  have b : S.term i.succ = ⊥ := by
    rw [← tm_val, Fin.val_succ]; exact tm_of_le S (by change S.length ≤ 0 + 1; omega)
  have key : ∀ H K : Subgroup Q, H = ⊤ → K = ⊥ →
      FactorHas (fun R _ => Nonempty (R ≃* Q)) H K := by
    rintro _ _ rfl rfl
    refine ⟨inferInstance, ⟨?_⟩⟩
    exact (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf _)).trans
      (QuotientGroup.quotientBot.trans Subgroup.topEquiv)
  exact ⟨⟨i, key _ _ a b⟩⟩

theorem mult_parts {A : Type u} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (S : Series A) (hS : S.IsComposition) (T : Series N) (hT : T.IsComposition)
    (U : Series (A ⧸ N)) (hU : U.IsComposition) (X : Type u) [Group X] :
    Arche.Lessons.GroupSeries.JordanHolder.multiplicity S X
      = Arche.Lessons.GroupSeries.JordanHolder.multiplicity T X
      + Arche.Lessons.GroupSeries.JordanHolder.multiplicity U X :=
  (((Arche.Lessons.Astra.SeriesJordanHolder1.Length.byCutting S hS).1 N).2 T U hT hU).2 X

theorem NoCommon.symm {A B : Type u} [Group A] [Group B] (h : NoCommon A B) : NoCommon B A :=
  fun S T hS hT X _ => (h T S hT hS X).symm

theorem NoCommon.sub {A B : Type u} [Group A] [Group B] [Finite A] (h : NoCommon A B)
    (N : Subgroup A) [N.Normal] : NoCommon N B := by
  intro S T hS hT X _
  obtain ⟨R, hR⟩ := exComp A
  obtain ⟨U, hU⟩ := exComp (A ⧸ N)
  refine (h R T hR hT X).imp_left fun h0 => ?_
  have := mult_parts N R hR S hS U hU X
  omega

/-- Two groups with no common composition factor have no common non-trivial quotient. -/
theorem no_common_quotient {A B W : Type u} [Group A] [Group B] [Group W] [Finite A] [Finite B]
    (h : NoCommon A B) (f : A →* W) (hf : Function.Surjective f) (g : B →* W)
    (hg : Function.Surjective g) : Subsingleton W := by
  have : Finite W := Finite.of_surjective f hf
  rcases subsingleton_or_nontrivial W with hW | hW
  · exact hW
  exfalso
  obtain ⟨M, hM, hM1⟩ : ∃ M : Subgroup W, MaximalNormal M ∧ True := by
    obtain ⟨S, hS⟩ := exComp W
    exact ⟨_, (first hS).1, _root_.trivial⟩
  have := hM.1
  have : IsSimpleGroup (W ⧸ M) := by
    exact quot_simple M hM
  have key : ∀ (C : Type u) [Group C] [Finite C] (k : C →* W), Function.Surjective k →
      ∀ S : Series C, S.IsComposition →
        Arche.Lessons.GroupSeries.JordanHolder.multiplicity S (W ⧸ M) ≠ 0 := by
    intro C _ _ k hk S hS
    let q : C →* W ⧸ M := (QuotientGroup.mk' M).comp k
    have hq : Function.Surjective q := (QuotientGroup.mk'_surjective M).comp hk
    obtain ⟨T, hT⟩ := exComp q.ker
    obtain ⟨U, hU⟩ := exComp (C ⧸ q.ker)
    let e := QuotientGroup.quotientKerEquivOfSurjective q hq
    have hs : U.IsSubnormal := isSubnormal_of_factorsHave hU
    have hc : (transport U e).IsComposition := transport_factorsHave
      Arche.Lessons.GroupSeries.UnrefinableSeries.isSimpleGroup_invariant hU e
    have h1 := simple_occurs (W ⧸ M) _ hc
    rw [← Arche.Lessons.GroupSeries.JordanHolder.multiplicity_of_equivalent
      (transport_equivalent hs e) (W ⧸ M)] at h1
    have h2 := mult_parts q.ker S hS T hT U hU (W ⧸ M)
    omega
  obtain ⟨S, hS⟩ := exComp A
  obtain ⟨T, hT⟩ := exComp B
  rcases h S T hS hT (W ⧸ M) with h0 | h0
  · exact key A f hf S hS h0
  · exact key B g hg T hT h0

theorem classify {A B : Type u} [Group A] [Group B] [Finite A] [Finite B] (cp : NoCommon A B)
    (K : Subgroup (A × B)) (h : MaximalNormal K) :
    (∃ M : Subgroup A, MaximalNormal M ∧ K = M.prod ⊤) ∨
    (∃ N : Subgroup B, MaximalNormal N ∧ K = (⊤ : Subgroup A).prod N) := by
  have := h.1
  have split : ∀ (x : A) (y : B), (x, (1 : B)) ∈ K → ((1 : A), y) ∈ K → (x, y) ∈ K := by
    intro x y hx hy
    simpa using K.mul_mem hx hy
  have one : (∀ x : A, (x, (1 : B)) ∈ K) ∨ (∀ y : B, ((1 : A), y) ∈ K) := by
    by_contra hc
    rw [not_or] at hc
    let q := QuotientGroup.mk' K
    let f := q.comp (MonoidHom.inl A B)
    let g := q.comp (MonoidHom.inr A B)
    have big : ∀ (C : Type u) [Group C] (i : C →* A × B), i.range.Normal →
        ¬ (∀ c, i c ∈ K) → Function.Surjective (q.comp i) := by
      intro C _ i hn hne
      have hsup : K ⊔ i.range = ⊤ := by
        refine (h.2.2 _ inferInstance le_sup_left).resolve_left fun e => hne fun c => ?_
        exact e ▸ Subgroup.mem_sup_right ⟨c, rfl⟩
      intro w
      obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective K w
      have hz : z ∈ i.range ⊔ K := by rw [sup_comm, hsup]; trivial
      obtain ⟨a, ⟨c, rfl⟩, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hz
      refine ⟨c, ?_⟩
      change q (i c) = q (i c * k)
      rw [map_mul, show q k = 1 from (QuotientGroup.eq_one_iff _).2 hk, mul_one]
    have n1 : (MonoidHom.inl A B).range.Normal := ⟨by
      rintro _ ⟨x, rfl⟩ g
      exact ⟨g.1 * x * g.1⁻¹, Prod.ext rfl (by simp)⟩⟩
    have n2 : (MonoidHom.inr A B).range.Normal := ⟨by
      rintro _ ⟨x, rfl⟩ g
      exact ⟨g.2 * x * g.2⁻¹, Prod.ext (by simp) rfl⟩⟩
    have := no_common_quotient cp f (big A _ n1 hc.1) g (big B _ n2 hc.2)
    exact h.2.1 ((QuotientGroup.subsingleton_iff.1 this))
  rcases one with one | one
  · right
    set N := K.comap (MonoidHom.inr A B) with hN
    have e : K = (⊤ : Subgroup A).prod N := by
      ext ⟨x, y⟩
      refine ⟨fun hk => ⟨_root_.trivial, ?_⟩, fun hk => split x y (one x) hk.2⟩
      have := K.mul_mem (K.inv_mem (one x)) hk
      simpa [hN] using this
    have : N.Normal := inferInstance
    refine ⟨N, ?_, e⟩
    rcases (Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.MaxProduct.maximal
      (⊤ : Subgroup A) N).1 (e ▸ h) with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd rfl h1.2.1
    · exact h2
  · left
    set M := K.comap (MonoidHom.inl A B) with hM
    have e : K = M.prod (⊤ : Subgroup B) := by
      ext ⟨x, y⟩
      refine ⟨fun hk => ⟨?_, _root_.trivial⟩, fun hk => split x y hk.1 (one y)⟩
      have := K.mul_mem hk (K.inv_mem (one y))
      simpa [hM] using this
    have : M.Normal := inferInstance
    refine ⟨M, ?_, e⟩
    rcases (Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.MaxProduct.maximal
      M (⊤ : Subgroup B)).1 (e ▸ h) with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact absurd rfl h2.2.1

noncomputable def branch {A B : Type u} [Group A] [Group B] [Finite A] [Finite B]
    (cp : NoCommon A B) : MN A ⊕ MN B ≃ MN (A × B) := by
  have mx := fun (M : Subgroup A) (N : Subgroup B) [M.Normal] [N.Normal] =>
    Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.MaxProduct.maximal M N
  let f : MN A ⊕ MN B → MN (A × B) := Sum.elim
    (fun M => ⟨M.val.prod ⊤, by have := M.property.1; exact (mx _ _).2 (.inl ⟨M.property, rfl⟩)⟩)
    (fun N => ⟨(⊤ : Subgroup A).prod N.val, by
      have := N.property.1; exact (mx _ _).2 (.inr ⟨rfl, N.property⟩)⟩)
  have inj := @Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Peel.prod_inj A B _ _
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (m | n) (m' | n') e
    · exact congrArg Sum.inl (Subtype.ext (inj (congrArg Subtype.val e :
        m.val.prod (⊤ : Subgroup B) = m'.val.prod ⊤)).1)
    · exact (m.property.2.1 (inj (congrArg Subtype.val e :
        m.val.prod ⊤ = (⊤ : Subgroup A).prod n'.val)).1).elim
    · exact (n.property.2.1 (inj (congrArg Subtype.val e :
        (⊤ : Subgroup A).prod n.val = m'.val.prod ⊤)).2).elim
    · exact congrArg Sum.inr (Subtype.ext (inj (congrArg Subtype.val e :
        (⊤ : Subgroup A).prod n.val = (⊤ : Subgroup A).prod n'.val)).2)
  · rintro ⟨K, h⟩
    rcases classify cp K h with ⟨M, m, rfl⟩ | ⟨N, n, rfl⟩
    · exact ⟨.inl ⟨M, m⟩, rfl⟩
    · exact ⟨.inr ⟨N, n⟩, rfl⟩

noncomputable def peel (A B : Type u) [Group A] [Group B] [Finite A] [Finite B] [Nontrivial A]
    [Nontrivial B] (cp : NoCommon A B) :
    CS (A × B) ≃ ((Σ M : MN A, CS (M.val × B)) ⊕ (Σ N : MN B, CS (A × N.val))) :=
  (Recursion.split (A × B)).trans <|
    (Equiv.sigmaCongrLeft (β := fun K : MN (A × B) => CS K.val) (branch cp)).symm.trans <|
    (Equiv.sumSigmaDistrib _).trans <|
    Equiv.sumCongr
      (Equiv.sigmaCongrRight fun M : MN A =>
        Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Transport.transport
          ((M.val.prodEquiv (⊤ : Subgroup B)).trans
            ((MulEquiv.refl _).prodCongr Subgroup.topEquiv)))
      (Equiv.sigmaCongrRight fun N : MN B =>
        Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Transport.transport
          (((⊤ : Subgroup A).prodEquiv N.val).trans
            (Subgroup.topEquiv.prodCongr (MulEquiv.refl _))))

open Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Positions
open Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Shuffles (pack uniq)

theorem encode (A B : Type u) [Group A] [Group B] [Finite A] [Finite B] (cp : NoCommon A B) :
    Nonempty (CS (A × B) ≃ Shuffle (len A) (len B) × CS A × CS B) := by
  induction h : len A + len B using Nat.strong_induction_on generalizing A B with
  | ind n ih =>
    subst n
    have tr := @Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Transport.transport
    rcases subsingleton_or_nontrivial A with a | a
    · let e : A × B ≃* B := MulEquiv.ofBijective (MonoidHom.snd A B)
        ⟨fun _ _ eq => Prod.ext (a.elim _ _) eq, fun b => ⟨(1, b), rfl⟩⟩
      have h : len A = 0 :=
        Arche.Lessons.GroupSeries.JordanHolder.length_eq_zero (chosen A).property
      rw [h]
      let : Unique (CS A) := uniq _ (Recursion.trivial A)
      exact ⟨(tr e).trans <| (Equiv.uniqueProd _ (CS A)).symm.trans <|
        (Equiv.uniqueProd _ Unit).symm.trans
          (Equiv.prodCongr (singleLeft _).symm (Equiv.refl _))⟩
    rcases subsingleton_or_nontrivial B with b | b
    · let e : A × B ≃* A := MulEquiv.ofBijective (MonoidHom.fst A B)
        ⟨fun _ _ eq => Prod.ext eq (b.elim _ _), fun x => ⟨(x, 1), rfl⟩⟩
      have h : len B = 0 :=
        Arche.Lessons.GroupSeries.JordanHolder.length_eq_zero (chosen B).property
      rw [h]
      let : Unique (CS B) := uniq _ (Recursion.trivial B)
      exact ⟨(tr e).trans <| (Equiv.prodUnique _ (CS B)).symm.trans <|
        (Equiv.uniqueProd _ Unit).symm.trans
          (Equiv.prodCongr (singleRight _).symm (Equiv.refl _))⟩
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show len A ≠ 0 by
      rw [step ((Recursion.split A) (chosen A)).1]; omega)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show len B ≠ 0 by
      rw [step ((Recursion.split B) (chosen B)).1]; omega)
    rw [Nat.succ_eq_add_one] at hi hj
    have l (M : MN A) : Nonempty (CS (M.val × B) ≃ Shuffle i (j + 1) × CS M.val × CS B) := by
      have hm := step M
      have := M.property.1
      rw [show i = len M.val by omega, ← hj]
      exact ih (len M.val + len B) (by omega) M.val B (cp.sub M.val) rfl
    have r (N : MN B) : Nonempty (CS (A × N.val) ≃ Shuffle (i + 1) j × CS N.val × CS A) := by
      have hn := step N
      have := N.property.1
      rw [show j = len N.val by omega, ← hi]
      obtain ⟨e⟩ := ih (len A + len N.val) (by omega) A N.val (cp.symm.sub N.val).symm rfl
      exact ⟨e.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))⟩
    rw [hi, hj]
    exact ⟨(peel A B cp).trans <|
      (Equiv.sumCongr
        ((Equiv.sigmaCongrRight fun M => (l M).some).trans (pack A _ _))
        (((Equiv.sigmaCongrRight fun N => (r N).some).trans (pack B _ _)).trans
          (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)))).trans <|
      (Equiv.sumProdDistrib _ _ _).symm.trans <|
      Equiv.prodCongr (Positions.split i j).symm (Equiv.refl _)⟩

theorem product_count (A B : Type u) [Group A] [Group B] [Finite A] [Finite B]
    (cp : NoCommon A B) :
    Nat.card (CS (A × B)) = (len A + len B).choose (len A) * Nat.card (CS A) * Nat.card (CS B) := by
  rw [Nat.card_congr (encode A B cp).some, Nat.card_prod, Nat.card_prod, Positions.count,
    mul_assoc]

theorem subnormal_splits {H K : Type u} [Group H] [Group K] [Finite H] [Finite K]
    (cp : NoCommon H K) (U : Subgroup (H × K)) (hU : U.IsSubnormal) :
    U = (U.comap (MonoidHom.inl H K)).prod (U.comap (MonoidHom.inr H K)) := by
  have key : ∀ x ∈ U, ((x.1, 1) : H × K) ∈ U := by
    let p : U →* H := (MonoidHom.fst H K).comp U.subtype
    let q : U →* K := (MonoidHom.snd H K).comp U.subtype
    set N : Subgroup U := U.comap (MonoidHom.inl H K) |>.comap p with hN
    have other : ∀ u : U, u ∈ N ↔ ((1, q u) : H × K) ∈ U := by
      intro u
      change ((p u, 1) : H × K) ∈ U ↔ _
      have e : ((p u, 1) : H × K) * (1, q u) = (u : H × K) := by
        ext <;> simp [p, q]
      constructor
      · intro h
        have := U.mul_mem (U.inv_mem h) (e ▸ u.2 : ((p u, 1) : H × K) * (1, q u) ∈ U)
        rwa [inv_mul_cancel_left] at this
      · intro h
        have := U.mul_mem (e ▸ u.2 : ((p u, 1) : H × K) * (1, q u) ∈ U) (U.inv_mem h)
        rwa [mul_inv_cancel_right] at this
    have hNn : N.Normal := ⟨fun n hn g => by
      change ((p (g * n * g⁻¹), 1) : H × K) ∈ U
      have : ((p (g * n * g⁻¹), 1) : H × K)
          = (g : H × K) * (p n, 1) * (g : H × K)⁻¹ := by
        ext <;> simp [p]
      rw [this]
      exact U.mul_mem (U.mul_mem g.2 hn) (U.inv_mem g.2)⟩
    have hsp : p.range.IsSubnormal := by
      have : p.range = U.map (MonoidHom.fst H K) := by
        rw [MonoidHom.range_comp, Subgroup.range_subtype]
      rw [this]
      exact hU.map Prod.fst_surjective
    have hsq : q.range.IsSubnormal := by
      have : q.range = U.map (MonoidHom.snd H K) := by
        rw [MonoidHom.range_comp, Subgroup.range_subtype]
      rw [this]
      exact hU.map Prod.snd_surjective
    -- the composition factors of U / N are among those of H and among those of K
    have tri : Subsingleton (U ⧸ N) := by
      rcases subsingleton_or_nontrivial (U ⧸ N) with h | h
      · exact h
      exfalso
      obtain ⟨W, hW⟩ := exComp (U ⧸ N)
      have hM := (first hW).1
      set M := tm W 1
      have := hM.1
      have : IsSimpleGroup ((U ⧸ N) ⧸ M) :=
        quot_simple M hM
      let w : U →* (U ⧸ N) ⧸ M := (QuotientGroup.mk' M).comp (QuotientGroup.mk' N)
      have hw : Function.Surjective w :=
        (QuotientGroup.mk'_surjective M).comp (QuotientGroup.mk'_surjective N)
      have occ : ∀ (C : Type u) [Group C] [Finite C] (r : U →* C), r.range.IsSubnormal →
          (∀ u, r u = 1 → u ∈ N) → ∀ S : Series C, S.IsComposition →
            Arche.Lessons.GroupSeries.JordanHolder.multiplicity S ((U ⧸ N) ⧸ M) ≠ 0 := by
        intro C _ _ r hsn hker S hS
        -- the image of U maps onto the simple quotient
        have hk : r.rangeRestrict.ker ≤ w.ker := by
          intro u hu
          have : u ∈ N := hker u (congrArg Subtype.val hu)
          change ((u : U ⧸ N) : (U ⧸ N) ⧸ M) = 1
          rw [(QuotientGroup.eq_one_iff u).2 this]; rfl
        let w' : r.range →* (U ⧸ N) ⧸ M :=
          r.rangeRestrict.liftOfSurjective r.rangeRestrict_surjective ⟨w, hk⟩
        have hw' : Function.Surjective w' := by
          intro y
          obtain ⟨u, rfl⟩ := hw y
          exact ⟨r.rangeRestrict u, by simp [w']⟩
        obtain ⟨T, hT⟩ := exComp w'.ker
        obtain ⟨V, hV⟩ := exComp (r.range ⧸ w'.ker)
        obtain ⟨R, hR⟩ := exComp r.range
        let e := QuotientGroup.quotientKerEquivOfSurjective w' hw'
        have hc : (transport V e).IsComposition := transport_factorsHave
          Arche.Lessons.GroupSeries.UnrefinableSeries.isSimpleGroup_invariant hV e
        have h1 := simple_occurs _ _ hc
        rw [← Arche.Lessons.GroupSeries.JordanHolder.multiplicity_of_equivalent
          (transport_equivalent (isSubnormal_of_factorsHave hV) e) ((U ⧸ N) ⧸ M)] at h1
        have h2 := mult_parts w'.ker R hR T hT V hV ((U ⧸ N) ⧸ M)
        have h3 := (((Arche.Lessons.Astra.SeriesJordanHolder1.Length.byCutting S hS).2
          r.range hsn).2 R hR) ((U ⧸ N) ⧸ M)
        omega
      obtain ⟨S, hS⟩ := exComp H
      obtain ⟨T, hT⟩ := exComp K
      rcases cp S T hS hT ((U ⧸ N) ⧸ M) with h0 | h0
      · refine occ H p hsp (fun u hu => ?_) S hS h0
        change ((p u, 1) : H × K) ∈ U
        rw [hu]; exact U.one_mem
      · refine occ K q hsq (fun u hu => ?_) T hT h0
        rw [other, hu]; exact U.one_mem
    intro x hx
    have : (⟨x, hx⟩ : U) ∈ N := by
      rw [QuotientGroup.subsingleton_iff.1 tri]; trivial
    exact this
  ext ⟨a, b⟩
  constructor
  · intro h
    have h1 : ((a, 1) : H × K) ∈ U := key _ h
    refine ⟨h1, ?_⟩
    change ((1, b) : H × K) ∈ U
    have := U.mul_mem (U.inv_mem h1) h
    simpa using this
  · rintro ⟨h1, h2⟩
    have := U.mul_mem (show ((a, 1) : H × K) ∈ U from h1) (show ((1, b) : H × K) ∈ U from h2)
    simpa using this

abbrev A5 := alternatingGroup (Fin 5)
abbrev S3 := Equiv.Perm (Fin 3)
abbrev A3 := alternatingGroup (Fin 3)
abbrev P := S3 × ℤˣ

theorem a5_simple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)

theorem card_A5 : Nat.card A5 = 60 := by rw [Nat.card_eq_fintype_card]; decide

instance : DecidablePred (· ∈ (A3 : Subgroup S3)) := fun x =>
  decidable_of_iff (Equiv.Perm.sign x = 1) Equiv.Perm.mem_alternatingGroup.symm

theorem s3_normal (M : Subgroup S3) (h : MaximalNormal M) : M = A3 := by
  have hA3 : (A3 : Subgroup S3).Normal := inferInstance
  have c3 : Nat.card A3 = 3 := by rw [Nat.card_eq_fintype_card]; decide
  have hne : (A3 : Subgroup S3) ≠ ⊤ := fun e => by
    have : Equiv.swap (0 : Fin 3) 1 ∈ A3 := e ▸ Subgroup.mem_top _
    exact absurd this (by decide)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsSimpleGroup A3 := isSimpleGroup_of_prime_card (p := 3) c3
  have hle : M ≤ A3 := by
    intro x hx
    by_contra hx'
    have gen : ∀ x : S3, x ∉ A3 → x * x = 1 → ∀ y : S3, ∃ g h : S3,
        y = g * x * g⁻¹ ∨ y = (g * x * g⁻¹) * (h * x * h⁻¹) := by decide
    have odd3 : ∀ x : S3, x ∉ A3 → x * x = 1 := by decide
    refine h.2.1 (top_unique fun y _ => ?_)
    obtain ⟨g, k, e | e⟩ := gen x hx' (odd3 x hx') y
    · exact e ▸ h.1.conj_mem x hx g
    · exact e ▸ M.mul_mem (h.1.conj_mem x hx g) (h.1.conj_mem x hx k)
  rcases h.2.2 A3 hA3 hle with e | e
  · exact e.symm
  · exact absurd e hne

theorem s3_data : len S3 = 2 ∧ Nat.card (CS S3) = 1 := by
  have c3 : Nat.card A3 = 3 := by rw [Nat.card_eq_fintype_card]; decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsSimpleGroup A3 := isSimpleGroup_of_prime_card (p := 3) c3
  have hm : MaximalNormal (A3 : Subgroup S3) := by
    obtain ⟨S, hS⟩ := exComp S3
    have h := (first hS).1
    exact (s3_normal _ h) ▸ h
  have u : ∀ M : MN S3, M = ⟨A3, hm⟩ := fun M => Subtype.ext (s3_normal _ M.2)
  refine ⟨?_, ?_⟩
  · rw [step ⟨A3, hm⟩]
    change len A3 + 1 = 2
    rw [len_simple]
  · rw [Recursion.sum, Fintype.sum_eq_single (⟨A3, hm⟩ : MN S3) fun M hM => absurd (u M) hM]
    exact cs_simple A3

theorem c2_data : len ℤˣ = 1 ∧ Nat.card (CS ℤˣ) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsSimpleGroup ℤˣ := isSimpleGroup_of_prime_card (p := 2)
    (by rw [Nat.card_eq_fintype_card]; rfl)
  exact ⟨len_simple _, cs_simple _⟩

theorem a5_noCommon (B : Type) [Group B] [Finite B] [Group.IsSolvable B] : NoCommon A5 B := by
  intro S T hS hT X _
  have := a5_simple
  refine or_iff_not_imp_left.2 fun h => ?_
  have h60 := simple_factor A5 S hS X h
  rw [card_A5] at h60
  rw [mult_solvable T hT X, ite_eq_right (by rw [h60]; decide)]

/-- The index two subgroup of `S₃ × C₂` of pairs of equal parity. -/
def Dg : Subgroup P := (Equiv.Perm.sign.comp (MonoidHom.fst S3 ℤˣ) *
  MonoidHom.snd S3 ℤˣ : P →* ℤˣ).ker

instance : DecidablePred (· ∈ Dg) := fun x =>
  inferInstanceAs (Decidable (Equiv.Perm.sign x.1 * x.2 = 1))

abbrev M1 : Subgroup P := (⊤ : Subgroup S3).prod ⊥
abbrev M2 : Subgroup P := (A3 : Subgroup S3).prod ⊤

instance : DecidablePred (· ∈ M1) := fun x =>
  decidable_of_iff (x.2 = 1) (by simp [M1, Subgroup.mem_prod])
instance : DecidablePred (· ∈ M2) := fun x =>
  decidable_of_iff (Equiv.Perm.sign x.1 = 1) (by simp [M2, Subgroup.mem_prod])

theorem mem_Dg (x : P) : x ∈ Dg ↔ Equiv.Perm.sign x.1 * x.2 = 1 := Iff.rfl

theorem s3c2_count : Nat.card (CS P) = 4 := by
  classical
  have hD : Dg.Normal := MonoidHom.normal_ker _
  have s3s : IsSimpleGroup ℤˣ := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact isSimpleGroup_of_prime_card (p := 2) (by rw [Nat.card_eq_fintype_card]; rfl)
  have mx := fun (M : Subgroup S3) (N : Subgroup ℤˣ) [M.Normal] [N.Normal] =>
    Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.MaxProduct.maximal M N
  have s3a : MaximalNormal (A3 : Subgroup S3) := by
    obtain ⟨S, hS⟩ := exComp S3
    have h := (first hS).1
    exact (s3_normal _ h) ▸ h
  have h1 : MaximalNormal M1 := (mx _ _).2 (.inr ⟨rfl,
    ⟨inferInstance, bot_ne_top, fun N hN _ => hN.eq_bot_or_eq_top⟩⟩)
  have h2 : MaximalNormal M2 := (mx _ _).2 (.inl ⟨s3a, rfl⟩)
  have h3 : MaximalNormal Dg := by
    refine ⟨hD, ?_, fun K _ hle => ?_⟩
    · intro e
      have : (Equiv.swap (0 : Fin 3) 1, (1 : ℤˣ)) ∈ Dg := e ▸ Subgroup.mem_top _
      exact absurd this (by decide)
    · by_cases h : K ≤ Dg
      · exact .inl (le_antisymm h hle)
      refine .inr (top_unique fun y _ => ?_)
      obtain ⟨x, hx, hx'⟩ := not_le_iff_exists_mem_notMem.1 h
      have : ∀ x y : P, x ∉ Dg → y ∈ Dg ∨ y * x⁻¹ ∈ Dg := by decide
      rcases this x y hx' with h | h
      · exact hle h
      · have := K.mul_mem (hle h) hx
        rwa [inv_mul_cancel_right] at this
  let c : P := (finRotate 3, 1)
  have all : ∀ K : Subgroup P, MaximalNormal K → K = M1 ∨ K = M2 ∨ K = Dg := by
    intro K hK
    have contain : ∀ M : Subgroup P, MaximalNormal M → M ≤ K → K = M := by
      intro M hM hle
      exact (hM.2.2 K hK.1 hle).resolve_right hK.2.1
    have hc : c ∈ K := by
      by_contra hc
      have comm : ∀ x ∈ K, x ∈ M2 := by
        intro x hx
        have e1 : c * x * c⁻¹ * x⁻¹ ∈ K := by
          have := K.mul_mem (hK.1.conj_mem x hx c) (K.inv_mem hx)
          exact this
        have : ∀ x : P, x ∈ M2 ∨ c * x * c⁻¹ * x⁻¹ = c ∨ c * x * c⁻¹ * x⁻¹ = c⁻¹ := by decide
        rcases this x with h | h | h
        · exact h
        · exact absurd (h ▸ e1) hc
        · exact absurd (by have := K.inv_mem (h ▸ e1); rwa [inv_inv] at this) hc
      have := (hK.2.2 M2 h2.1 comm).resolve_right h2.2.1
      exact hc (this ▸ (show c ∈ M2 by decide))
    by_cases hA : ∀ x ∈ K, x.2 = 1 ∧ Equiv.Perm.sign x.1 = 1
    · refine .inl ?_
      have hle : K ≤ M1 := fun x hx => ⟨_root_.trivial, (hA x hx).1⟩
      exact (hK.2.2 M1 h1.1 hle).resolve_right h1.2.1 |>.symm
    push Not at hA
    obtain ⟨x, hx, hx'⟩ := hA
    have word : ∀ M : Subgroup P, (∀ y ∈ M, y = 1 ∨ y = c ∨ y = c * c ∨ y = x ∨ y = c * x ∨
        y = c * c * x) → M ≤ K := by
      intro M hM y hy
      rcases hM y hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact K.one_mem
      · exact hc
      · exact K.mul_mem hc hc
      · exact hx
      · exact K.mul_mem hc hx
      · exact K.mul_mem (K.mul_mem hc hc) hx
    have f1 : ∀ x : P, x.2 = 1 → Equiv.Perm.sign x.1 ≠ 1 → ∀ y ∈ M1,
        y = 1 ∨ y = c ∨ y = c * c ∨ y = x ∨ y = c * x ∨ y = c * c * x := by decide
    have f2 : ∀ x : P, x.2 ≠ 1 → Equiv.Perm.sign x.1 = 1 → ∀ y ∈ M2,
        y = 1 ∨ y = c ∨ y = c * c ∨ y = x ∨ y = c * x ∨ y = c * c * x := by decide
    have f3 : ∀ x : P, x.2 ≠ 1 → Equiv.Perm.sign x.1 ≠ 1 → ∀ y ∈ Dg,
        y = 1 ∨ y = c ∨ y = c * c ∨ y = x ∨ y = c * x ∨ y = c * c * x := by decide
    by_cases e2 : x.2 = 1
    · exact .inl (contain M1 h1 (word M1 (f1 x e2 (hx' e2))))
    by_cases e1 : Equiv.Perm.sign x.1 = 1
    · exact .inr (.inl (contain M2 h2 (word M2 (f2 x e2 e1))))
    · exact .inr (.inr (contain Dg h3 (word Dg (f3 x e2 e1))))
  have n12 : M1 ≠ M2 := fun e => by
    have : ((1 : S3), (-1 : ℤˣ)) ∈ M1 := e ▸ (show ((1 : S3), (-1 : ℤˣ)) ∈ M2 by decide)
    exact absurd this (by decide)
  have n13 : M1 ≠ Dg := fun e => by
    have : (Equiv.swap (0 : Fin 3) 1, (1 : ℤˣ)) ∈ Dg :=
      e ▸ (show (Equiv.swap (0 : Fin 3) 1, (1 : ℤˣ)) ∈ M1 by decide)
    exact absurd this (by decide)
  have n23 : M2 ≠ Dg := fun e => by
    have : ((1 : S3), (-1 : ℤˣ)) ∈ Dg := e ▸ (show ((1 : S3), (-1 : ℤˣ)) ∈ M2 by decide)
    exact absurd this (by decide)
  have : Nontrivial P := inferInstance
  rw [Recursion.sum]
  have huniv : (Finset.univ : Finset (MN P))
      = {⟨M1, h1⟩, ⟨M2, h2⟩, ⟨Dg, h3⟩} := by
    ext ⟨K, hK⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    exact all K hK
  rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · have tr := @Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Transport.transport
    have c1 : Nat.card (CS M1) = 1 := by
      let f : S3 →* P := MonoidHom.inl S3 ℤˣ
      have hr : f.range = M1 := by
        ext ⟨a, b⟩
        simp [f, M1, Subgroup.mem_prod, eq_comm]
      let e : S3 ≃* M1 := (MonoidHom.ofInjective (f := f) fun a b h =>
        congrArg Prod.fst h).trans (MulEquiv.subgroupCongr hr)
      rw [← Nat.card_congr (tr e)]
      exact s3_data.2
    have c2 : Nat.card (CS M2) = 2 := by
      let e : M2 ≃* A3 × ℤˣ := ((A3 : Subgroup S3).prodEquiv (⊤ : Subgroup ℤˣ)).trans
        ((MulEquiv.refl _).prodCongr Subgroup.topEquiv)
      rw [Nat.card_congr (tr e)]
      have c3 : Nat.card A3 = 3 := by rw [Nat.card_eq_fintype_card]; decide
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have : IsSimpleGroup A3 := isSimpleGroup_of_prime_card (p := 3) c3
      have c2' : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; rfl
      rw [(Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Shuffles.count.2 A3 ℤˣ
        (by rw [c3, c2']; decide)).2, len_simple, c2_data.1, cs_simple, c2_data.2]
      rfl
    have c3 : Nat.card (CS Dg) = 1 := by
      let f : S3 →* P := (MonoidHom.id S3).prod Equiv.Perm.sign
      have hr : f.range = Dg := by
        ext ⟨a, b⟩
        rw [mem_Dg]
        change (∃ z, (z, Equiv.Perm.sign z) = (a, b)) ↔ Equiv.Perm.sign a * b = 1
        constructor
        · rintro ⟨z, hz⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
          exact Int.units_mul_self _
        · intro h
          refine ⟨a, Prod.ext rfl ?_⟩
          have := congrArg (Equiv.Perm.sign a * ·) h
          simpa [← mul_assoc, Int.units_mul_self] using this.symm
      let e : S3 ≃* Dg := (MonoidHom.ofInjective (f := f) fun a b h =>
        congrArg Prod.fst h).trans (MulEquiv.subgroupCongr hr)
      rw [← Nat.card_congr (tr e)]
      exact s3_data.2
    change Nat.card (CS M1) + (Nat.card (CS M2) + Nat.card (CS Dg)) = 4
    rw [c1, c2, c3]
  · simp only [Finset.mem_singleton, Subtype.mk.injEq]; exact n23
  · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, not_or]
    exact ⟨n12, n13⟩

/-- x.grp.series.mixed-sheet.16.solution -/
theorem ex16 :
    (∀ (H K : Type u) [Group H] [Group K] [Finite H] [Finite K], NoCommon H K →
      -- (a)
      (∀ U : Subgroup (H × K), U.IsSubnormal →
        U = (U.comap (MonoidHom.inl H K)).prod (U.comap (MonoidHom.inr H K))) ∧
      -- (b)
      Nat.card (CS (H × K))
        = (len H + len K).choose (len H) * Nat.card (CS H) * Nat.card (CS K)) ∧
    -- (c)
    (Nat.card (CS (A5 × ℤˣ)) = 2 ∧ Nat.card (CS (A5 × S3)) = 3 ∧ Nat.card (CS A5) = 1) ∧
    -- (d)
    (Dg.Normal ∧ Dg.index = 2 ∧
      Dg.comap (MonoidHom.inl S3 ℤˣ) = A3 ∧ Dg.comap (MonoidHom.inr S3 ℤˣ) = ⊥ ∧
      Nat.card Dg = 6 ∧
      Nat.card ((Dg.comap (MonoidHom.inl S3 ℤˣ)).prod (Dg.comap (MonoidHom.inr S3 ℤˣ))) = 3 ∧
      Dg ≠ (Dg.comap (MonoidHom.inl S3 ℤˣ)).prod (Dg.comap (MonoidHom.inr S3 ℤˣ)) ∧
      len S3 = 2 ∧ len ℤˣ = 1 ∧ Nat.card (CS S3) = 1 ∧ Nat.card (CS ℤˣ) = 1 ∧
      Nat.card (CS (S3 × ℤˣ)) = 4 ∧
      (len S3 + len ℤˣ).choose (len S3) * Nat.card (CS S3) * Nat.card (CS ℤˣ) = 3 ∧
      ¬ NoCommon S3 ℤˣ) := by
  refine ⟨fun H K _ _ _ _ cp => ⟨subnormal_splits cp, product_count H K cp⟩, ?_, ?_⟩
  · have := a5_simple
    have : Group.IsSolvable ℤˣ := Group.isSolvable_of_comm mul_comm
    have solvS3 : Group.IsSolvable S3 := by
      have c3 : Nat.card A3 = 3 := by rw [Nat.card_eq_fintype_card]; decide
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have := isCyclic_of_prime_card c3
      let : CommGroup A3 := IsCyclic.commGroup
      have : Group.IsSolvable A3 := Group.isSolvable_of_comm mul_comm
      exact Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 3)).subtype
        (Equiv.Perm.sign : S3 →* ℤˣ)
        (by rw [Subgroup.range_subtype, alternatingGroup_eq_sign_ker])
    refine ⟨?_, ?_, cs_simple A5⟩
    · rw [product_count A5 ℤˣ (a5_noCommon ℤˣ), len_simple, c2_data.1, cs_simple, c2_data.2]
      rfl
    · rw [product_count A5 S3 (a5_noCommon S3), len_simple, s3_data.1, cs_simple, s3_data.2]
      rfl
  · have hD : Dg.Normal := MonoidHom.normal_ker _
    have a : Dg.comap (MonoidHom.inl S3 ℤˣ) = A3 := by
      ext x
      change Equiv.Perm.sign x * 1 = 1 ↔ Equiv.Perm.sign x = 1
      rw [mul_one]
    have b : Dg.comap (MonoidHom.inr S3 ℤˣ) = ⊥ := by
      ext x
      change Equiv.Perm.sign (1 : S3) * x = 1 ↔ x = 1
      rw [map_one, one_mul]
    have c6 : Nat.card Dg = 6 := by rw [Nat.card_eq_fintype_card]; decide
    have c12 : Nat.card P = 12 := by rw [Nat.card_eq_fintype_card]; decide
    have idx : Dg.index = 2 := by
      have := Subgroup.card_mul_index Dg
      rw [c6, c12] at this
      omega
    have c3 : Nat.card ((Dg.comap (MonoidHom.inl S3 ℤˣ)).prod
        (Dg.comap (MonoidHom.inr S3 ℤˣ))) = 3 := by
      rw [a, b, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
        Subgroup.card_bot, mul_one, Nat.card_eq_fintype_card]
      decide
    refine ⟨hD, idx, a, b, c6, c3, fun e => ?_, s3_data.1, c2_data.1, s3_data.2, c2_data.2,
      s3c2_count, by rw [s3_data.1, c2_data.1, s3_data.2, c2_data.2]; rfl, fun h => ?_⟩
    · have := congrArg (fun U : Subgroup P => Nat.card U) e
      exact absurd (c6.symm.trans (this.trans c3)) (by decide)
    · have := congrArg (fun U : Subgroup P => Nat.card U) (subnormal_splits h Dg hD.isSubnormal)
      exact absurd (c6.symm.trans (this.trans c3)) (by decide)

/-! ### Exercise 13 -/

open scoped commutatorElement

open Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.FlagBridge (spaces)
open Arche.Lessons.GroupSeries.UnrefinableSeries

abbrev V := Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.FlagBridge.G 2 2
abbrev Bv := V × C3
abbrev G13 := Bv × A5

instance : DecidableEq V := inferInstanceAs (DecidableEq (Multiplicative (Fin 2 → ZMod 2)))
instance : Fintype V := inferInstanceAs (Fintype (Multiplicative (Fin 2 → ZMod 2)))

def vx : Fin 3 → V := ![Multiplicative.ofAdd ![1, 0], Multiplicative.ofAdd ![0, 1],
  Multiplicative.ofAdd ![1, 1]]

def w (i : Fin 3) : Subgroup V := Subgroup.zpowers (vx i)

theorem vx_mem (i : Fin 3) (y : V) : y ∈ w i ↔ y = 1 ∨ y = vx i := by
  have sq : ∀ i, vx i ^ (2 : ℤ) = 1 := by decide
  constructor
  · intro hy
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Int.even_or_odd n
    · left
      rw [hm, ← two_mul, zpow_mul, sq, one_zpow]
    · right
      rw [hm, zpow_add, zpow_mul, sq, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

theorem subV (H : Subgroup V) : H = ⊥ ∨ H = ⊤ ∨ ∃ i, H = w i := by
  by_cases h : H = ⊥
  · exact .inl h
  obtain ⟨⟨g, hg⟩, hg1⟩ := H.ne_bot_iff_exists_ne_one.1 h
  have hg1' : g ≠ 1 := fun e => hg1 (Subtype.ext e)
  have all : ∀ g : V, g ≠ 1 → ∃ i, g = vx i := by decide
  obtain ⟨i, rfl⟩ := all g hg1'
  have le : w i ≤ H := Subgroup.zpowers_le.2 hg
  by_cases h2 : H ≤ w i
  · exact .inr (.inr ⟨i, le_antisymm h2 le⟩)
  obtain ⟨k, hk, hk'⟩ := not_le_iff_exists_mem_notMem.1 h2
  rw [vx_mem, not_or] at hk'
  refine .inr (.inl (top_unique fun y _ => ?_))
  have gen : ∀ (i : Fin 3) (k y : V), k ≠ 1 → k ≠ vx i →
      y = 1 ∨ y = vx i ∨ y = k ∨ y = vx i * k := by decide
  rcases gen i k y hk'.1 hk'.2 with rfl | rfl | rfl | rfl
  · exact one_mem _
  · exact hg
  · exact hk
  · exact mul_mem hg hk

theorem w_ne_bot (i : Fin 3) : w i ≠ ⊥ := by
  rw [w, Ne, Subgroup.zpowers_eq_bot]
  revert i; decide

theorem w_ne_top (i : Fin 3) : w i ≠ ⊤ := fun e => by
  have : ∀ i : Fin 3, ∃ y : V, ¬ (y = 1 ∨ y = vx i) := by decide
  obtain ⟨y, hy⟩ := this i
  exact hy ((vx_mem i y).1 (e ▸ Subgroup.mem_top y))

theorem w_inj : Function.Injective w := by
  intro i j e
  have : vx i ∈ w j := e ▸ Subgroup.mem_zpowers _
  have n1 : ∀ i, vx i ≠ 1 := by decide
  have inj : ∀ i j, vx i = vx j → i = j := by decide
  rcases (vx_mem j _).1 this with h | h
  · exact absurd h (n1 i)
  · exact inj _ _ h

theorem w_inf {i j : Fin 3} (h : i ≠ j) : w i ⊓ w j = ⊥ := by
  rw [eq_bot_iff]
  rintro y ⟨h1, h2⟩
  have : ∀ (i j : Fin 3), i ≠ j → ∀ y : V, (y = 1 ∨ y = vx i) → (y = 1 ∨ y = vx j) → y = 1 := by
    decide
  exact this i j h y ((vx_mem i y).1 h1) ((vx_mem j y).1 h2)

theorem w_sup {i j : Fin 3} (h : i ≠ j) : w i ⊔ w j = ⊤ := by
  rcases subV (w i ⊔ w j) with e | e | ⟨k, e⟩
  · exact absurd (le_bot_iff.1 (le_sup_left.trans_eq e)) (w_ne_bot i)
  · exact e
  · have key : ∀ i, w i ≤ w k → i = k := fun i hi => by
      have : vx i ∈ w k := hi (Subgroup.mem_zpowers _)
      have n1 : ∀ i, vx i ≠ 1 := by decide
      have inj : ∀ i j, vx i = vx j → i = j := by decide
      rcases (vx_mem k _).1 this with h | h
      · exact absurd h (n1 i)
      · exact inj _ _ h
    exact absurd ((key i (le_sup_left.trans_eq e)).trans (key j (le_sup_right.trans_eq e)).symm) h

theorem card_subV : Nat.card (Subgroup V) = 5 := by
  let f : Fin 3 ⊕ Bool → Subgroup V := Sum.elim w (fun b => cond b ⊤ ⊥)
  have hb : (⊥ : Subgroup V) ≠ ⊤ := by
    have : Nontrivial V := inferInstance
    exact bot_ne_top
  have hf : Function.Bijective f := by
    constructor
    · rintro (i | a) (j | b) e
      · exact congrArg _ (w_inj e)
      · cases b
        · exact absurd e (w_ne_bot i)
        · exact absurd e (w_ne_top i)
      · cases a
        · exact absurd e.symm (w_ne_bot j)
        · exact absurd e.symm (w_ne_top j)
      · cases a <;> cases b
        · rfl
        · exact absurd e hb
        · exact absurd e.symm hb
        · rfl
    · intro H
      rcases subV H with rfl | rfl | ⟨i, rfl⟩
      · exact ⟨.inr false, rfl⟩
      · exact ⟨.inr true, rfl⟩
      · exact ⟨.inl i, rfl⟩
  rw [← Nat.card_eq_of_bijective f hf]
  simp

theorem card_C3' : Nat.card C3 = 3 := card_C3

theorem subT (H : Subgroup C3) : H = ⊥ ∨ H = ⊤ := by
  have : Fact (Nat.card C3).Prime := ⟨by rw [card_C3]; exact Nat.prime_three⟩
  exact H.eq_bot_or_eq_top_of_prime_card

theorem botC3 : (⊥ : Subgroup C3) ≠ ⊤ := by
  have : Nontrivial C3 := inferInstanceAs (Nontrivial (Multiplicative (ZMod 3)))
  exact bot_ne_top

theorem card_subT : Nat.card (Subgroup C3) = 2 := by
  let f : Bool → Subgroup C3 := fun b => cond b ⊤ ⊥
  have hf : Function.Bijective f := by
    constructor
    · intro a b e
      cases a <;> cases b
      · rfl
      · exact absurd e botC3
      · exact absurd e.symm botC3
      · rfl
    · intro H
      rcases subT H with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  rw [← Nat.card_eq_of_bijective f hf]
  simp

theorem card_V : Nat.card V = 4 := by rw [Nat.card_eq_fintype_card]; decide

theorem coprimeVC : Nat.Coprime (Nat.card V) (Nat.card C3) := by
  rw [card_V, card_C3]; decide

/-- The subgroups of `V₄ × C₃` are the products. -/
theorem subB : ∃ E : Subgroup V × Subgroup C3 ≃o Subgroup Bv, ∀ A B, E (A, B) = A.prod B :=
  (Arche.Lessons.GroupProofs.Order.SubgroupLatticeAndProducts.a_power_isolates_each_coordinate
    coprimeVC).2.1

/-- `⊥` or the whole of `A₅`. -/
def bA (e : Bool) : Subgroup A5 := cond e ⊤ ⊥

instance (e : Bool) : (bA e).Normal := by
  cases e
  · exact inferInstanceAs (⊥ : Subgroup A5).Normal
  · exact inferInstanceAs (⊤ : Subgroup A5).Normal

theorem center_A5 : Subgroup.center A5 = ⊥ := by
  have := a5_simple
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center A5)).resolve_right
    fun h => ?_
  have comm : ∀ x y : A5, x * y = y * x := fun x y =>
    (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top y)) x
  have : ∃ x y : A5, x * y ≠ y * x := by decide
  obtain ⟨x, y, hxy⟩ := this
  exact hxy (comm x y)

/-- A subgroup of `B × A₅` with `B` abelian that is normalised by `A₅` is a product. -/
theorem prod_form {B : Type*} [CommGroup B] (N : Subgroup (B × A5))
    (hN : ∀ x : A5, ∀ n ∈ N, ((1 : B), x) * n * ((1 : B), x)⁻¹ ∈ N) :
    ∃ (U : Subgroup B) (e : Bool), N = U.prod (bA e) := by
  have := a5_simple
  have hn : (N.comap (MonoidHom.inr B A5)).Normal := ⟨fun a ha x => by
    have := hN x _ ha
    change ((1 : B), x * a * x⁻¹) ∈ N
    simpa using this⟩
  refine ⟨N.comap (MonoidHom.inl B A5), ?_⟩
  rcases hn.eq_bot_or_eq_top with h | h
  · refine ⟨false, ?_⟩
    have triv : ∀ b a, (b, a) ∈ N → a = 1 := by
      intro b a hm
      have : a ∈ Subgroup.center A5 := by
        rw [Subgroup.mem_center_iff]
        intro x
        have h1 := N.mul_mem (hN x _ hm) (N.inv_mem hm)
        have : x * a * x⁻¹ * a⁻¹ ∈ N.comap (MonoidHom.inr B A5) := by
          change ((1 : B), x * a * x⁻¹ * a⁻¹) ∈ N
          simpa using h1
        rw [h, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
        exact this
      rwa [center_A5, Subgroup.mem_bot] at this
    ext ⟨b, a⟩
    constructor
    · intro hm
      obtain rfl := triv b a hm
      exact ⟨hm, rfl⟩
    · rintro ⟨h1, h2⟩
      obtain rfl : a = 1 := h2
      exact h1
  · refine ⟨true, ?_⟩
    have all : ∀ x : A5, ((1 : B), x) ∈ N := fun x => by
      have : x ∈ N.comap (MonoidHom.inr B A5) := h ▸ Subgroup.mem_top x
      exact this
    ext ⟨b, a⟩
    constructor
    · intro hm
      refine ⟨?_, _root_.trivial⟩
      change ((b, 1) : B × A5) ∈ N
      have := N.mul_mem hm (N.inv_mem (all a))
      simpa using this
    · rintro ⟨h1, _⟩
      have := N.mul_mem (show ((b, 1) : B × A5) ∈ N from h1) (all a)
      simpa using this

theorem prod_normal {B : Type*} [CommGroup B] (U : Subgroup B) (e : Bool) :
    (U.prod (bA e)).Normal := Subgroup.prod_normal _ _

theorem subnormal_normal (H : Subgroup G13) (h : H.IsSubnormal) : H.Normal := by
  induction h with
  | top => infer_instance
  | step H K le _ hn ih =>
    obtain ⟨U, e, rfl⟩ := prod_form K (fun x n hn => ih.conj_mem n hn _)
    have conj : ∀ k ∈ U.prod (bA e), ∀ y ∈ H, k * y * k⁻¹ ∈ H := by
      intro k hk y hy
      exact hn.conj_mem ⟨y, le hy⟩ hy ⟨k, hk⟩
    cases e
    · refine ⟨fun y hy g => ?_⟩
      have h1 : y.2 = 1 := (le hy).2
      have : g * y * g⁻¹ = y := by
        ext1
        · simp
        · simp [h1]
      rwa [this]
    · obtain ⟨U', e', rfl⟩ := prod_form H (fun x y hy => conj _ ⟨one_mem _, _root_.trivial⟩ y hy)
      exact prod_normal _ _

theorem bA_le {e f : Bool} : bA e ≤ bA f ↔ e ≤ f := by
  have : Nontrivial A5 := a5_simple.toNontrivial
  cases e <;> cases f <;> simp [bA]

theorem bA_inj : Function.Injective bA := fun _ _ h =>
  le_antisymm (bA_le.1 h.le) (bA_le.1 h.ge)

theorem prod_inj' {M N : Type*} [Group M] [Group N] {U U' : Subgroup M} {W W' : Subgroup N}
    (h : U.prod W = U'.prod W') : U = U' ∧ W = W' := by
  constructor
  · ext x
    simpa only [Subgroup.mem_prod, one_mem, and_true] using SetLike.ext_iff.mp h (x, 1)
  · ext y
    simpa only [Subgroup.mem_prod, one_mem, true_and] using SetLike.ext_iff.mp h (1, y)

theorem card_normal : Nat.card {N : Subgroup G13 // N.Normal} = 20 := by
  let f : Subgroup Bv × Bool → {N : Subgroup G13 // N.Normal} :=
    fun x => ⟨x.1.prod (bA x.2), prod_normal _ _⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨U, e⟩ ⟨U', e'⟩ h
      have := prod_inj' (congrArg Subtype.val h)
      exact Prod.ext this.1 (bA_inj this.2)
    · rintro ⟨N, hN⟩
      obtain ⟨U, e, rfl⟩ := prod_form N (fun x n hn => hN.conj_mem n hn _)
      exact ⟨(U, e), rfl⟩
  obtain ⟨E, _⟩ := subB
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_prod, ← Nat.card_congr E.toEquiv, Nat.card_prod,
    card_subV, card_subT]
  simp

theorem len_prod (A B : Type) [Group A] [Group B] [Finite A] [Finite B] :
    len (A × B) = len A + len B := by
  let f : A × B →* A := MonoidHom.fst A B
  have hf : Function.Surjective f := Prod.fst_surjective
  let e1 : (A × B) ⧸ f.ker ≃* A := QuotientGroup.quotientKerEquivOfSurjective f hf
  let g : B →* f.ker := (MonoidHom.inr A B).codRestrict f.ker (fun _ => rfl)
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      exact congrArg (fun z : f.ker => (z : A × B).2) h
    · rintro ⟨⟨a, b⟩, h⟩
      have h : a = 1 := h
      exact ⟨b, Subtype.ext (by subst h; rfl)⟩
  let e2 : B ≃* f.ker := MulEquiv.ofBijective g hg
  let T := Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Transport.transport e2 (chosen B)
  let Q := Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Transport.transport e1.symm
    (chosen A)
  have h := ((((Arche.Lessons.Astra.SeriesJordanHolder1.Length.byCutting
    (chosen (A × B)).val (chosen (A × B)).property).1 f.ker).2 T.val Q.val T.property Q.property).1)
  have t : T.val.length = len B := rfl
  have q : Q.val.length = len A := rfl
  unfold len at t q ⊢
  omega

theorem V_data : len V = 2 ∧ Nat.card (CS V) = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_⟩
  · exact Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.FlagBridge.length (chosen V)
  · exact Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.RecursiveCount.plane 2

theorem T_data : len C3 = 1 ∧ Nat.card (CS C3) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsSimpleGroup C3 := isSimpleGroup_of_prime_card (p := 3) card_C3
  exact ⟨len_simple _, cs_simple _⟩

theorem len_G13 : len G13 = 4 := by
  have := a5_simple
  rw [len_prod, len_prod, V_data.1, T_data.1, len_simple A5]

theorem card_CS_G13 : Nat.card (CS G13) = 36 := by
  have := a5_simple
  have solvB : Group.IsSolvable Bv := Group.isSolvable_of_comm mul_comm
  have cB : Nat.card (CS Bv) = 9 := by
    rw [(Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Shuffles.count.2 V C3
      coprimeVC).2, V_data.1, V_data.2, T_data.1, T_data.2]
    rfl
  rw [product_count Bv A5 (a5_noCommon Bv).symm, cB, cs_simple A5, len_prod, len_simple A5, V_data.1,
    T_data.1]
  rfl

theorem term_subnormal {G : Type*} [Group G] (S : Series G) (hS : S.IsSubnormal) :
    ∀ i, (S.term i).IsSubnormal := by
  intro i
  induction i using Fin.induction with
  | zero => rw [S.first]; exact Subgroup.IsSubnormal.top
  | succ i ih => exact Subgroup.IsSubnormal.step _ _ (S.step i) ih (hS i)

theorem chief_iff (S : Series G13) : S.IsChief ↔ S.IsComposition := by
  have nrm : ∀ T : Series G13, T.IsSubnormal → T.IsNormal := fun T hT i =>
    subnormal_normal _ (term_subnormal T hT i)
  constructor
  · rintro ⟨hn, hs, hm⟩
    refine (isComposition_iff_unrefinable S
      (Arche.Lessons.GroupSeries.Tools.isSubnormal_of_isNormal hn) hs).2 ?_
    rintro ⟨T, hT, hp⟩
    exact hm T (nrm T hT) hp
  · intro hc
    have hsub : S.IsSubnormal := fun i => (hc i).choose
    have hs := strict_of_isComposition hc
    refine ⟨nrm S hsub, hs, fun T hT hp => ?_⟩
    exact (isComposition_iff_unrefinable S hsub hs).1 hc
      ⟨T, Arche.Lessons.GroupSeries.Tools.isSubnormal_of_isNormal hT, hp⟩

/-! #### Characteristic subgroups and series -/

abbrev Cube := Bool × Bool × Bool

def bV (e : Bool) : Subgroup V := cond e ⊤ ⊥
def bT (e : Bool) : Subgroup C3 := cond e ⊤ ⊥

def Cc (c : Cube) : Subgroup G13 := ((bV c.1).prod (bT c.2.1)).prod (bA c.2.2)

theorem bV_le {e f : Bool} : bV e ≤ bV f ↔ e ≤ f := by
  have : Nontrivial V := inferInstance
  cases e <;> cases f <;> simp [bV]

theorem bT_le {e f : Bool} : bT e ≤ bT f ↔ e ≤ f := by
  have : Nontrivial C3 := inferInstanceAs (Nontrivial (Multiplicative (ZMod 3)))
  cases e <;> cases f <;> simp [bT]

theorem prod_le_iff' {M N : Type*} [Group M] [Group N] {U U' : Subgroup M} {W W' : Subgroup N} :
    U.prod W ≤ U'.prod W' ↔ U ≤ U' ∧ W ≤ W' := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · exact (h (show (x, (1 : N)) ∈ U.prod W from ⟨hx, one_mem _⟩)).1
    · exact (h (show ((1 : M), y) ∈ U.prod W from ⟨one_mem _, hy⟩)).2
  · rintro ⟨h1, h2⟩ x hx
    exact ⟨h1 hx.1, h2 hx.2⟩

theorem Cc_le {c d : Cube} : Cc c ≤ Cc d ↔ c ≤ d := by
  rw [Cc, Cc, prod_le_iff', prod_le_iff', bV_le, bT_le, bA_le, Prod.le_def, Prod.le_def, and_assoc]

theorem Cc_lt {c d : Cube} : Cc c < Cc d ↔ c < d := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, Cc_le, Cc_le]

theorem Cc_inj : Function.Injective Cc := fun _ _ h =>
  le_antisymm (Cc_le.1 h.le) (Cc_le.1 h.ge)

theorem center_G13 (x : G13) : x ∈ Subgroup.center G13 ↔ x.2 = 1 := by
  constructor
  · intro h
    have : x.2 ∈ Subgroup.center A5 := by
      rw [Subgroup.mem_center_iff]
      intro a
      exact congrArg Prod.snd (Subgroup.mem_center_iff.1 h (1, a))
    rwa [center_A5, Subgroup.mem_bot] at this
  · intro h
    rw [Subgroup.mem_center_iff]
    intro g
    exact Prod.ext (mul_comm _ _) (by simp [h])

theorem char_of_powers (X : Subgroup G13) (n : ℕ)
    (h : ∀ x, x ∈ X ↔ x ∈ Subgroup.center G13 ∧ x ^ n = 1) : X.Characteristic := by
  rw [Subgroup.characteristic_iff_le_comap]
  intro φ x hx
  change φ x ∈ X
  rw [h] at hx ⊢
  refine ⟨?_, by rw [← map_pow, hx.2, map_one]⟩
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨y, rfl⟩ := φ.surjective g
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hx.1 y]

theorem Cc_char (c : Cube) : (Cc c).Characteristic := by
  have hV : (Cc (true, false, false)).Characteristic := by
    refine char_of_powers _ 2 fun x => ?_
    rw [center_G13]
    obtain ⟨⟨v, t⟩, a⟩ := x
    have h1 : ∀ v : V, v ^ 2 = 1 := by decide
    have h2 : ∀ t : C3, t ^ 2 = 1 ↔ t = 1 := by decide
    simp only [Cc, bV, bT, bA, cond_true, cond_false, Subgroup.mem_prod, Subgroup.mem_top,
      Subgroup.mem_bot, true_and, Prod.pow_mk, Prod.mk_eq_one, h1, h2]
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · rintro ⟨rfl, ht, _⟩; exact ⟨ht, rfl⟩
  have hT : (Cc (false, true, false)).Characteristic := by
    refine char_of_powers _ 3 fun x => ?_
    rw [center_G13]
    obtain ⟨⟨v, t⟩, a⟩ := x
    have h1 : ∀ v : V, v ^ 3 = 1 ↔ v = 1 := by decide
    have h2 : ∀ t : C3, t ^ 3 = 1 := by decide
    simp only [Cc, bV, bT, bA, cond_true, cond_false, Subgroup.mem_prod, Subgroup.mem_top,
      Subgroup.mem_bot, and_true, Prod.pow_mk, Prod.mk_eq_one, h1, h2]
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · rintro ⟨rfl, hv, _⟩; exact ⟨hv, rfl⟩
  have hA : (Cc (false, false, true)).Characteristic := by
    have : Cc (false, false, true) = commutator G13 := by
      apply le_antisymm
      · rintro ⟨b, a⟩ ⟨hb, _⟩
        have hb : b = 1 := by
          simpa [bV, bT, Subgroup.mem_prod, Prod.ext_iff] using hb
        subst hb
        have := a5_simple
        have perf : commutator A5 = ⊤ := by
          refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator A5)).resolve_left
            fun h => ?_
          have : ∃ x y : A5, x * y ≠ y * x := by decide
          obtain ⟨x, y, hxy⟩ := this
          have : ⁅x, y⁆ ∈ commutator A5 := by
            rw [commutator_eq_closure]
            exact Subgroup.subset_closure ⟨x, y, rfl⟩
          rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
          exact hxy this
        have ha : a ∈ commutator A5 := perf ▸ Subgroup.mem_top a
        have le : commutator A5 ≤ (commutator G13).comap (MonoidHom.inr Bv A5) := by
          rw [commutator_eq_closure, Subgroup.closure_le]
          rintro _ ⟨x, y, rfl⟩
          change MonoidHom.inr Bv A5 ⁅x, y⁆ ∈ commutator G13
          rw [map_commutatorElement, commutator_eq_closure]
          exact Subgroup.subset_closure ⟨_, _, rfl⟩
        exact le ha
      · rw [commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨x, y, rfl⟩
        refine ⟨?_, _root_.trivial⟩
        have : (⁅x, y⁆ : G13).1 = 1 := by
          change (MonoidHom.fst Bv A5) ⁅x, y⁆ = 1
          rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
        change (⁅x, y⁆ : G13).1 ∈ (bV false).prod (bT false)
        rw [this]
        exact one_mem _
    rw [this]
    infer_instance
  have dec : Cc c = (cond c.1 (Cc (true, false, false)) ⊥) ⊔
      (cond c.2.1 (Cc (false, true, false)) ⊥) ⊔ (cond c.2.2 (Cc (false, false, true)) ⊥) := by
    obtain ⟨a, b, d⟩ := c
    apply le_antisymm
    · rintro ⟨⟨v, t⟩, x⟩ ⟨⟨hv, ht⟩, hx⟩
      have e : (((v, t), x) : G13) = ((v, 1), 1) * ((1, t), 1) * ((1, 1), x) := by
        simp [Prod.ext_iff]
      rw [e]
      refine mul_mem (mul_mem (Subgroup.mem_sup_left (Subgroup.mem_sup_left ?_))
        (Subgroup.mem_sup_left (Subgroup.mem_sup_right ?_))) (Subgroup.mem_sup_right ?_)
      · cases a
        · obtain rfl : v = 1 := hv
          exact one_mem _
        · exact ⟨⟨_root_.trivial, one_mem _⟩, one_mem _⟩
      · cases b
        · obtain rfl : t = 1 := ht
          exact one_mem _
        · exact ⟨⟨one_mem _, _root_.trivial⟩, one_mem _⟩
      · cases d
        · obtain rfl : x = 1 := hx
          exact one_mem _
        · exact ⟨one_mem _, _root_.trivial⟩
    · refine sup_le (sup_le ?_ ?_) ?_
      · cases a
        · exact bot_le
        · exact Cc_le.2 ⟨le_rfl, Bool.false_le _, Bool.false_le _⟩
      · cases b
        · exact bot_le
        · exact Cc_le.2 ⟨Bool.false_le _, le_rfl, Bool.false_le _⟩
      · cases d
        · exact bot_le
        · exact Cc_le.2 ⟨Bool.false_le _, Bool.false_le _, le_rfl⟩
  have sup : ∀ H K : Subgroup G13, H.Characteristic → K.Characteristic → (H ⊔ K).Characteristic := by
    intro H K hH hK
    rw [Subgroup.characteristic_iff_map_eq] at hH hK ⊢
    intro φ
    rw [Subgroup.map_sup, hH, hK]
  have opt : ∀ (b : Bool) (H : Subgroup G13), H.Characteristic → (cond b H ⊥).Characteristic := by
    intro b H h
    cases b
    · exact inferInstanceAs (⊥ : Subgroup G13).Characteristic
    · exact h
  rw [dec]
  exact sup _ _ (sup _ _ (opt _ _ hV) (opt _ _ hT)) (opt _ _ hA)

theorem char_iff (X : Subgroup G13) : X.Characteristic ↔ ∃ c, X = Cc c := by
  constructor
  · intro hX
    have hn : X.Normal := inferInstance
    obtain ⟨U, e, rfl⟩ := prod_form X (fun x n hn' => hn.conj_mem n hn' _)
    obtain ⟨E, hE⟩ := subB
    obtain ⟨⟨W, T⟩, rfl⟩ := E.surjective U
    rw [hE] at hX ⊢
    have inv : ∀ φ : V ≃* V, ∀ x ∈ W, φ x ∈ W := by
      intro φ x hx
      let ψ : G13 ≃* G13 := (φ.prodCongr (MulEquiv.refl C3)).prodCongr (MulEquiv.refl A5)
      have m : (((x, 1), 1) : G13) ∈ (W.prod T).prod (bA e) := ⟨⟨hx, one_mem _⟩, one_mem _⟩
      exact ((Subgroup.characteristic_iff_le_comap.1 hX ψ) m).1.1
    have hW : W = ⊥ ∨ W = ⊤ := by
      rcases subV W with h | h | ⟨i, rfl⟩
      · exact .inl h
      · exact .inr h
      exfalso
      -- an automorphism of V₄ moves each subgroup of order two
      have move : ∀ i : Fin 3, ∃ φ : V ≃* V, φ (vx i) ≠ 1 ∧ φ (vx i) ≠ vx i := by
        let σ : V ≃* V :=
          { toFun := fun x => Multiplicative.ofAdd ![x.toAdd 1, x.toAdd 0 + x.toAdd 1]
            invFun := fun x => Multiplicative.ofAdd ![x.toAdd 0 + x.toAdd 1, x.toAdd 0]
            left_inv := by intro x; revert x; decide
            right_inv := by intro x; revert x; decide
            map_mul' := by intro x y; revert x y; decide }
        have : ∀ i : Fin 3, σ (vx i) ≠ 1 ∧ σ (vx i) ≠ vx i := by decide
        exact fun i => ⟨σ, this i⟩
      obtain ⟨φ, h1, h2⟩ := move i
      rcases (vx_mem i _).1 (inv φ _ (Subgroup.mem_zpowers _)) with h | h
      · exact h1 h
      · exact h2 h
    obtain ⟨v, rfl⟩ : ∃ v, W = bV v := by
      rcases hW with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨t, rfl⟩ : ∃ t, T = bT t := by
      rcases subT T with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    exact ⟨(v, t, e), rfl⟩
  · rintro ⟨c, rfl⟩; exact Cc_char c

def Cov (x y : Cube) : Prop := x < y ∧ ∀ z, ¬ (x < z ∧ z < y)

def rk (c : Cube) : ℕ := c.1.toNat + c.2.1.toNat + c.2.2.toNat

instance : DecidableLE Cube := fun a b =>
  inferInstanceAs (Decidable (a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2))
instance : DecidableLT Cube := fun a b =>
  decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm
instance : DecidableRel Cov := fun x y =>
  inferInstanceAs (Decidable (x < y ∧ ∀ z, ¬ (x < z ∧ z < y)))

theorem cov_rk : ∀ x y : Cube, Cov x y → rk y = rk x + 1 := by
  decide

theorem cover_step (S : Series G13) (hS : CharSeries S) (c : Fin (S.length + 1) → Cube)
    (hc : ∀ i, S.term i = Cc (c i)) (i : Fin S.length) : Cov (c i.succ) (c i.castSucc) := by
  refine ⟨?_, fun z hz => ?_⟩
  · rw [← Cc_lt, ← hc, ← hc]
    exact lt_of_le_of_ne (S.step i) (hS.2.1 i)
  · refine hS.2.2 i (Cc z) (Cc_char z) ?_
    rw [hc, hc, Cc_lt, Cc_lt]; exact hz

theorem char_length (S : Series G13) (hS : CharSeries S) : S.length = 3 := by
  choose c hc using fun i => (char_iff _).1 (hS.1 i)
  have h0 : c 0 = (true, true, true) := Cc_inj (by
    rw [← hc, S.first]
    refine (top_unique fun x _ => ?_).symm
    exact ⟨⟨_root_.trivial, _root_.trivial⟩, _root_.trivial⟩)
  have hl : c (Fin.last S.length) = (false, false, false) := Cc_inj (by
    rw [← hc, S.last]
    show ⊥ = ((⊥ : Subgroup V).prod (⊥ : Subgroup C3)).prod (⊥ : Subgroup A5)
    rw [Subgroup.bot_prod_bot, Subgroup.bot_prod_bot])
  have rank : ∀ i : Fin (S.length + 1), rk (c i) + i.val = 3 := by
    intro i
    induction i using Fin.induction with
    | zero => rw [h0]; rfl
    | succ i ih =>
      have := cov_rk _ _ (cover_step S hS c hc i)
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      omega
  have := rank (Fin.last _)
  rw [hl] at this
  simpa [rk] using this

abbrev Chains := {p : Cube × Cube // Cov p.1 (true, true, true) ∧ Cov p.2 p.1 ∧
  Cov (false, false, false) p.2}

def ofChain (p : Chains) : Series G13 where
  length := 3
  term := ![⊤, Cc p.1.1, Cc p.1.2, ⊥]
  first := rfl
  last := rfl
  step i := by
    change Fin 3 at i
    fin_cases i
    · exact le_top
    · exact Cc_le.2 p.2.2.1.1.le
    · exact bot_le

theorem ofChain_char (p : Chains) : CharSeries (ofChain p) := by
  have htop : (⊤ : Subgroup G13) = Cc (true, true, true) :=
    (top_unique fun x _ => ⟨⟨_root_.trivial, _root_.trivial⟩, _root_.trivial⟩).symm
  have hbot : (⊥ : Subgroup G13) = Cc (false, false, false) := by
    show ⊥ = ((⊥ : Subgroup V).prod (⊥ : Subgroup C3)).prod (⊥ : Subgroup A5)
    rw [Subgroup.bot_prod_bot, Subgroup.bot_prod_bot]
  let c : Fin 4 → Cube := ![(true, true, true), p.1.1, p.1.2, (false, false, false)]
  have hc : ∀ i : Fin 4, (ofChain p).term i = Cc (c i) := by
    intro i
    change Fin 4 at i
    fin_cases i
    · exact htop
    · rfl
    · rfl
    · exact hbot
  have cov : ∀ i : Fin 3, Cov (c i.succ) (c i.castSucc) := by
    intro i
    fin_cases i
    · exact p.2.1
    · exact p.2.2.1
    · exact p.2.2.2
  refine ⟨fun i => (hc i).symm ▸ Cc_char _, fun i e => ?_, fun i X hX h => ?_⟩
  · have e' : Cc (c (Fin.succ (n := 3) i)) = Cc (c (Fin.castSucc (n := 3) i)) :=
      (hc _).symm.trans (e.trans (hc _))
    exact (cov i).1.ne (Cc_inj e')
  · obtain ⟨z, rfl⟩ := (char_iff X).1 hX
    have h1 : (ofChain p).term (Fin.succ (n := 3) i) = _ := hc _
    have h2 : (ofChain p).term (Fin.castSucc (n := 3) i) = _ := hc _
    change (ofChain p).term (Fin.succ (n := 3) i) < Cc z ∧
      Cc z < (ofChain p).term (Fin.castSucc (n := 3) i) at h
    rw [h1, h2, Cc_lt, Cc_lt] at h
    exact (cov i).2 z h

theorem card_charSeries : Nat.card {S : Series G13 // CharSeries S} = 6 := by
  let f : Chains → {S : Series G13 // CharSeries S} := fun p => ⟨ofChain p, ofChain_char p⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      have h : ofChain p = ofChain q := congrArg Subtype.val h
      have e1 := congrArg (fun S => Arche.Lessons.GroupSeries.Tools.tm S 1) h
      have e2 := congrArg (fun S => Arche.Lessons.GroupSeries.Tools.tm S 2) h
      apply Subtype.ext
      exact Prod.ext (Cc_inj e1) (Cc_inj e2)
    · rintro ⟨S, hS⟩
      have hl := char_length S hS
      choose c hc using fun i => (char_iff _).1 (hS.1 i)
      obtain ⟨n, term, first, last, step⟩ := S
      change n = 3 at hl
      subst hl
      have htop : c 0 = (true, true, true) := Cc_inj (by
        rw [← hc]
        change term 0 = _
        rw [first]
        exact (top_unique fun x _ => ⟨⟨_root_.trivial, _root_.trivial⟩, _root_.trivial⟩).symm)
      have hbot : c 3 = (false, false, false) := Cc_inj (by
        rw [← hc]
        change term (Fin.last 3) = _
        rw [last]
        show ⊥ = ((⊥ : Subgroup V).prod (⊥ : Subgroup C3)).prod (⊥ : Subgroup A5)
        rw [Subgroup.bot_prod_bot, Subgroup.bot_prod_bot])
      have cv := cover_step _ hS c hc
      have c0 : Cov (c 1) (c 0) := cv (0 : Fin 3)
      have c1 : Cov (c 2) (c 1) := cv (1 : Fin 3)
      have c2 : Cov (c 3) (c 2) := cv (2 : Fin 3)
      refine ⟨⟨(c 1, c 2), htop ▸ c0, c1, hbot ▸ c2⟩, Subtype.ext ?_⟩
      have key : term = ![⊤, Cc (c 1), Cc (c 2), ⊥] := by
        funext i
        change Fin 4 at i
        fin_cases i
        · exact first
        · exact hc (1 : Fin 4)
        · exact hc (2 : Fin 4)
        · exact last
      change ofChain _ = _
      unfold ofChain
      congr 1
      exact key.symm
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card]
  decide

/-! #### Remak decompositions -/

/-- The five indecomposable normal subgroups: three of order 2, `C₃` and `A₅`. -/
def Mm : Fin 3 ⊕ Bool → Subgroup G13
  | .inl i => ((w i).prod (⊥ : Subgroup C3)).prod (⊥ : Subgroup A5)
  | .inr false => Cc (false, true, false)
  | .inr true => Cc (false, false, true)

/-- A Remak decomposition, as the set of its members. -/
def RemakSet (F : Finset (Subgroup G13)) : Prop :=
  IsRemak (fun H : F => (H : Subgroup G13))

theorem not_indec {G : Type*} [Group G] (N H K : Subgroup G) [H.Normal] [K.Normal]
    (hs : H ⊔ K = N) (hi : H ⊓ K = ⊥) (h : H ≠ ⊥) (k : K ≠ ⊥) : ¬ Indecomposable N := by
  rintro ⟨_, hind⟩
  have hH : H ≤ N := hs ▸ le_sup_left
  have hK : K ≤ N := hs ▸ le_sup_right
  have ne : ∀ L : Subgroup G, L ≤ N → L ≠ ⊥ → L.subgroupOf N ≠ ⊥ := fun L hL h e =>
    h (by rw [← Subgroup.map_subgroupOf_eq_of_le hL, e, Subgroup.map_bot])
  refine hind ⟨H.subgroupOf N, K.subgroupOf N, ne H hH h, ne K hK k, inferInstance, inferInstance,
    ?_, ?_⟩
  · rw [← Subgroup.subgroupOf_sup hH hK, hs, Subgroup.subgroupOf_self]
  · rw [eq_bot_iff]
    intro x hx
    have : (x : G) ∈ H ⊓ K := hx
    rw [hi, Subgroup.mem_bot] at this
    exact Subtype.ext this

theorem simple_indec (G : Type*) [Group G] [IsSimpleGroup G] : Indecomposable G := by
  refine ⟨IsSimpleGroup.toNontrivial, ?_⟩
  rintro ⟨H, K, h, k, hH, hK, _, hi⟩
  rcases hH.eq_bot_or_eq_top with e | e
  · exact h e
  · rw [e, top_inf_eq] at hi; exact k hi

theorem prod_sup' {M N : Type*} [Group M] [Group N] (U U' : Subgroup M) (W W' : Subgroup N) :
    U.prod W ⊔ U'.prod W' = (U ⊔ U').prod (W ⊔ W') := by
  refine le_antisymm (sup_le (prod_le_iff'.2 ⟨le_sup_left, le_sup_left⟩)
    (prod_le_iff'.2 ⟨le_sup_right, le_sup_right⟩)) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  change x ∈ U ⊔ U' at hx
  change y ∈ W ⊔ W' at hy
  have h1 : U ⊔ U' ≤ (U.prod W ⊔ U'.prod W').comap (MonoidHom.inl M N) :=
    sup_le (fun a ha => Subgroup.mem_sup_left ⟨ha, one_mem _⟩)
      (fun a ha => Subgroup.mem_sup_right ⟨ha, one_mem _⟩)
  have h2 : W ⊔ W' ≤ (U.prod W ⊔ U'.prod W').comap (MonoidHom.inr M N) :=
    sup_le (fun a ha => Subgroup.mem_sup_left ⟨one_mem _, ha⟩)
      (fun a ha => Subgroup.mem_sup_right ⟨one_mem _, ha⟩)
  have a := Subgroup.mem_comap.1 (h1 hx)
  have b := Subgroup.mem_comap.1 (h2 hy)
  simpa using mul_mem a b

/-- The normal subgroups as triples. -/
def Ee (W : Subgroup V) (T : Subgroup C3) (e : Bool) : Subgroup G13 := (W.prod T).prod (bA e)

theorem Ee_sup (W W' : Subgroup V) (T T' : Subgroup C3) (e e' : Bool) :
    Ee W T e ⊔ Ee W' T' e' = Ee (W ⊔ W') (T ⊔ T') (e || e') := by
  have : bA e ⊔ bA e' = bA (e || e') := by
    cases e <;> cases e' <;> simp [bA]
  rw [Ee, Ee, prod_sup', prod_sup', this, Ee]

theorem Ee_le {W W' : Subgroup V} {T T' : Subgroup C3} {e e' : Bool} :
    Ee W T e ≤ Ee W' T' e' ↔ W ≤ W' ∧ T ≤ T' ∧ e ≤ e' := by
  rw [Ee, Ee, prod_le_iff', prod_le_iff', bA_le, and_assoc]

theorem Ee_bot : Ee ⊥ ⊥ false = ⊥ := by
  show ((⊥ : Subgroup V).prod (⊥ : Subgroup C3)).prod (⊥ : Subgroup A5) = ⊥
  rw [Subgroup.bot_prod_bot, Subgroup.bot_prod_bot]

theorem Ee_top : Ee ⊤ ⊤ true = ⊤ :=
  top_unique fun _ _ => ⟨⟨_root_.trivial, _root_.trivial⟩, _root_.trivial⟩

theorem Ee_inf (W W' : Subgroup V) (T T' : Subgroup C3) (e e' : Bool)
    (hW : W ⊓ W' = ⊥) (hT : T ⊓ T' = ⊥) (he : (e && e') = false) :
    Ee W T e ⊓ Ee W' T' e' = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨⟨v, t⟩, x⟩ ⟨⟨⟨h1, h2⟩, h3⟩, ⟨⟨h4, h5⟩, h6⟩⟩
  have a : v ∈ W ⊓ W' := ⟨h1, h4⟩
  have b : t ∈ T ⊓ T' := ⟨h2, h5⟩
  rw [hW, Subgroup.mem_bot] at a
  rw [hT, Subgroup.mem_bot] at b
  have c : x = 1 := by
    cases e
    · exact h3
    · cases e'
      · exact h6
      · exact absurd he (by decide)
  rw [Subgroup.mem_bot, a, b, c]
  rfl

theorem Ee_normal (W : Subgroup V) (T : Subgroup C3) (e : Bool) : (Ee W T e).Normal :=
  prod_normal _ _

theorem Mm_eq (i : Fin 3 ⊕ Bool) : Mm i = match i with
    | .inl i => Ee (w i) ⊥ false
    | .inr false => Ee ⊥ ⊤ false
    | .inr true => Ee ⊥ ⊥ true := by
  rcases i with i | b
  · rfl
  · cases b <;> rfl

theorem card_Ee (W : Subgroup V) (T : Subgroup C3) (e : Bool) :
    Nat.card (Ee W T e) = Nat.card W * Nat.card T * Nat.card (bA e) := by
  unfold Ee
  rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
    Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod]

theorem card_Mm (i : Fin 3 ⊕ Bool) : Nat.card (Mm i) = match i with
    | .inl _ => 2 | .inr false => 3 | .inr true => 60 := by
  rw [Mm_eq]
  rcases i with i | b
  · have : Nat.card (w i) = 2 := by
      rw [w, Nat.card_zpowers]
      have : ∀ i : Fin 3, vx i ^ 2 = 1 ∧ vx i ≠ 1 := by decide
      exact orderOf_eq_prime (this i).1 (this i).2
    change Nat.card (Ee (w i) ⊥ false) = 2
    rw [card_Ee, this]
    simp [bA]
  · cases b
    · change Nat.card (Ee ⊥ ⊤ false) = 3
      rw [card_Ee, Subgroup.card_top, card_C3]
      simp [bA]
    · change Nat.card (Ee ⊥ ⊥ true) = 60
      rw [card_Ee, show bA true = ⊤ from rfl, Subgroup.card_top, card_A5]
      simp

theorem Mm_normal (i : Fin 3 ⊕ Bool) : (Mm i).Normal := by
  rw [Mm_eq]
  rcases i with i | b
  · exact Ee_normal _ _ _
  · cases b <;> exact Ee_normal _ _ _

theorem Mm_indec (i : Fin 3 ⊕ Bool) : Indecomposable (Mm i) := by
  have : IsSimpleGroup (Mm i) := by
    have h := card_Mm i
    rcases i with i | b
    · exact isSimpleGroup_of_prime_card (p := 2) h
    · cases b
      · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        exact isSimpleGroup_of_prime_card (p := 3) h
      · have := a5_simple
        let f : A5 →* G13 := MonoidHom.inr Bv A5
        have hr : f.range = Mm (.inr true) := by
          rw [Mm_eq]
          ext ⟨⟨v, t⟩, x⟩
          constructor
          · rintro ⟨y, hy⟩
            obtain ⟨h1, rfl⟩ := Prod.mk.inj hy
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1.symm
            exact ⟨⟨one_mem _, one_mem _⟩, _root_.trivial⟩
          · rintro ⟨⟨h1, h2⟩, _⟩
            obtain rfl : v = 1 := h1
            obtain rfl : t = 1 := h2
            exact ⟨x, rfl⟩
        let e : A5 ≃* Mm (.inr true) := (MonoidHom.ofInjective (f := f) fun a b h =>
          congrArg Prod.snd h).trans (MulEquiv.subgroupCongr hr)
        exact e.symm.isSimpleGroup
  exact simple_indec _

theorem Mm_inj : Function.Injective Mm := by
  intro i j e
  have c := congrArg (fun H : Subgroup G13 => Nat.card H) e
  simp only [card_Mm] at c
  rcases i with i | a <;> rcases j with j | b
  · rw [Mm_eq, Mm_eq] at e
    have := Ee_le.1 e.le
    have := Ee_le.1 e.ge
    exact congrArg _ (w_inj (le_antisymm (by tauto) (by tauto)))
  · cases b <;> simp at c
  · cases a <;> simp at c
  · cases a <;> cases b <;> first | rfl | simp at c

theorem indec_mem (N : Subgroup G13) (hN : N.Normal) (hi : Indecomposable N) :
    ∃ i, N = Mm i := by
  obtain ⟨U, e, rfl⟩ := prod_form N (fun x n hn => hN.conj_mem n hn _)
  obtain ⟨E, hE⟩ := subB
  obtain ⟨⟨W, T⟩, rfl⟩ := E.surjective U
  rw [hE] at hi ⊢
  change Indecomposable (Ee W T e) at hi
  change ∃ i, Ee W T e = Mm i
  have := Ee_normal
  have split : ∀ (W1 W2 : Subgroup V) (T1 T2 : Subgroup C3) (e1 e2 : Bool),
      W1 ⊔ W2 = W → T1 ⊔ T2 = T → (e1 || e2) = e → W1 ⊓ W2 = ⊥ → T1 ⊓ T2 = ⊥ →
      (e1 && e2) = false → Ee W1 T1 e1 ≠ ⊥ → Ee W2 T2 e2 ≠ ⊥ → False := by
    intro W1 W2 T1 T2 e1 e2 h1 h2 h3 h4 h5 h6 n1 n2
    have := Ee_normal W1 T1 e1
    have := Ee_normal W2 T2 e2
    exact not_indec (Ee W T e) (Ee W1 T1 e1) (Ee W2 T2 e2) (by rw [Ee_sup, h1, h2, h3])
      (Ee_inf _ _ _ _ _ _ h4 h5 h6) n1 n2 hi
  have nb : ∀ (W1 : Subgroup V) (T1 : Subgroup C3) (e1 : Bool),
      W1 ≠ ⊥ ∨ T1 ≠ ⊥ ∨ e1 = true → Ee W1 T1 e1 ≠ ⊥ := by
    intro W1 T1 e1 h hb
    rw [← Ee_bot] at hb
    have := Ee_le.1 hb.le
    rcases h with h | h | h
    · exact h (le_bot_iff.1 this.1)
    · exact h (le_bot_iff.1 this.2.1)
    · exact absurd (h ▸ this.2.2) (by decide)
  have nt : Ee W T e ≠ ⊥ := by
    intro h
    have := hi.1
    exact (Subgroup.nontrivial_iff_ne_bot _).1 this h
  cases e
  swap
  · refine ⟨.inr true, ?_⟩
    have hW : W = ⊥ := by
      by_contra h
      exact split W ⊥ T ⊥ false true (by simp) (by simp) rfl (by simp) (by simp) rfl
        (nb _ _ _ (.inl h)) (nb _ _ _ (.inr (.inr rfl)))
    have hT : T = ⊥ := by
      by_contra h
      exact split ⊥ ⊥ T ⊥ false true (by simp [hW]) (by simp) rfl (by simp) (by simp) rfl
        (nb _ _ _ (.inr (.inl h))) (nb _ _ _ (.inr (.inr rfl)))
    rw [hW, hT, Mm_eq]
  · by_cases hW : W = ⊥
    · rcases subT T with h | h
      · exact absurd (by rw [hW, h, Ee_bot]) nt
      · exact ⟨.inr false, by rw [hW, h, Mm_eq]⟩
    have hT : T = ⊥ := by
      by_contra h
      exact split W ⊥ ⊥ T false false (by simp) (by simp) rfl (by simp) (by simp) rfl
        (nb _ _ _ (.inl hW)) (nb _ _ _ (.inr (.inl h)))
    rcases subV W with h | h | ⟨i, h⟩
    · exact absurd h hW
    · exact (split (w 0) (w 1) ⊥ ⊥ false false (by rw [h, w_sup (by decide)]) (by simp [hT]) rfl
        (w_inf (by decide)) (by simp) rfl (nb _ _ _ (.inl (w_ne_bot _)))
        (nb _ _ _ (.inl (w_ne_bot _)))).elim
    · exact ⟨.inl i, by rw [h, hT, Mm_eq]⟩

/-- The member sets of the three decompositions, as sets of indices. -/
def idx (k : Fin 3) : Finset (Fin 3 ⊕ Bool) :=
  Finset.univ.erase (.inl k)

theorem remak_idx (k : Fin 3) : RemakSet (by classical exact (idx k).image Mm) := by
  classical
  set F := (idx k).image Mm with hF
  have mem : ∀ H ∈ F, ∃ i ∈ idx k, Mm i = H := fun H h => Finset.mem_image.1 h
  obtain ⟨a, b, hab, hak, hbk, hex⟩ : ∃ a b : Fin 3, a ≠ b ∧ a ≠ k ∧ b ≠ k ∧
      ∀ i, i ≠ k → i = a ∨ i = b := by
    have : ∀ k : Fin 3, ∃ a b : Fin 3, a ≠ b ∧ a ≠ k ∧ b ≠ k ∧ ∀ i, i ≠ k → i = a ∨ i = b := by
      decide
    exact this k
  have inF : ∀ i ∈ idx k, Mm i ≤ ⨆ H : F, (H : Subgroup G13) := fun i hi =>
    le_iSup (fun H : F => (H : Subgroup G13)) ⟨Mm i, Finset.mem_image_of_mem _ hi⟩
  refine ⟨fun H => ?_, fun H => ?_, ?_, ?_⟩
  · obtain ⟨i, _, e⟩ := mem _ H.2
    change (H.1).Normal
    rw [← e]; exact Mm_normal i
  · obtain ⟨i, _, e⟩ := mem _ H.2
    change Indecomposable H.1
    rw [← e]; exact Mm_indec i
  · rintro ⟨H, hH⟩
    obtain ⟨i, hi, rfl⟩ := mem _ hH
    have bound : ∀ K : Subgroup G13, Disjoint (Mm i) K → (∀ j ∈ idx k, j ≠ i → Mm j ≤ K) →
        Disjoint (Mm i) (⨆ (H' : F) (_ : H' ≠ ⟨Mm i, hH⟩), (H' : Subgroup G13)) := by
      intro K d h
      refine d.mono_right (iSup₂_le fun ⟨H', hH'⟩ ne => ?_)
      obtain ⟨j, hj, rfl⟩ := mem _ hH'
      exact h j hj fun e => ne (Subtype.ext (congrArg Mm e))
    have other : ∀ x y : Fin 3, x ≠ y → (∀ i, i ≠ k → i = x ∨ i = y) →
        Disjoint (Mm (.inl x)) (⨆ (H' : F) (_ : H'.1 ≠ Mm (.inl x)), (H' : Subgroup G13)) := by
      intro x y hxy hex'
      have d : Disjoint (Mm (.inl x)) (Ee (w y) ⊤ true) := by
        rw [disjoint_iff, Mm_eq]
        exact Ee_inf _ _ _ _ _ _ (w_inf hxy) (by simp) rfl
      refine d.mono_right (iSup₂_le fun ⟨H', hH'⟩ ne => ?_)
      obtain ⟨j, hj, rfl⟩ := mem _ hH'
      change Mm j ≤ _
      rw [Mm_eq]
      rcases j with j | c
      · have hjk : j ≠ k := by simpa [idx] using hj
        rcases hex' j hjk with h | h
        · exact absurd (congrArg (fun z => Mm (.inl z)) h) ne
        · exact Ee_le.2 ⟨h ▸ le_rfl, bot_le, Bool.false_le _⟩
      · cases c
        · exact Ee_le.2 ⟨bot_le, le_top, Bool.false_le _⟩
        · exact Ee_le.2 ⟨bot_le, bot_le, le_rfl⟩
    change Disjoint (Mm i) (⨆ (H' : F) (_ : H' ≠ ⟨Mm i, hH⟩), (H' : Subgroup G13))
    rcases i with x | c
    · have hxk : x ≠ k := by simpa [idx] using hi
      obtain ⟨y, hxy, hy⟩ : ∃ y, x ≠ y ∧ ∀ i, i ≠ k → i = x ∨ i = y := by
        rcases hex x hxk with h | h
        · exact ⟨b, h ▸ hab, h ▸ hex⟩
        · exact ⟨a, h ▸ hab.symm, fun i hi => h ▸ (hex i hi).symm⟩
      refine (other x y hxy hy).mono_right (iSup₂_le fun H' ne => ?_)
      exact le_iSup₂_of_le H' (fun e => ne (Subtype.ext e)) le_rfl
    · cases c
      · refine bound (Ee ⊤ ⊥ true) ?_ fun j _ ne => ?_
        · rw [disjoint_iff, Mm_eq]
          exact Ee_inf _ _ _ _ _ _ (by simp) (by simp) rfl
        · rw [Mm_eq]
          rcases j with j | c
          · exact Ee_le.2 ⟨le_top, bot_le, Bool.false_le _⟩
          · cases c
            · exact absurd rfl ne
            · exact Ee_le.2 ⟨bot_le, bot_le, le_rfl⟩
      · refine bound (Ee ⊤ ⊤ false) ?_ fun j _ ne => ?_
        · rw [disjoint_iff, Mm_eq]
          exact Ee_inf _ _ _ _ _ _ (by simp) (by simp) rfl
        · rw [Mm_eq]
          rcases j with j | c
          · exact Ee_le.2 ⟨le_top, bot_le, le_rfl⟩
          · cases c
            · exact Ee_le.2 ⟨bot_le, le_top, le_rfl⟩
            · exact absurd rfl ne
  · refine top_unique ?_
    have h1 := inF (.inl a) (by simpa [idx] using hak)
    have h2 := inF (.inl b) (by simpa [idx] using hbk)
    have h3 := inF (.inr false) (by simp [idx])
    have h4 := inF (.inr true) (by simp [idx])
    have := sup_le (sup_le (sup_le h1 h2) h3) h4
    rw [Mm_eq, Mm_eq, Mm_eq, Mm_eq] at this
    change Ee (w a) ⊥ false ⊔ Ee (w b) ⊥ false ⊔ Ee ⊥ ⊤ false ⊔ Ee ⊥ ⊥ true ≤ _ at this
    rw [Ee_sup, Ee_sup, Ee_sup, w_sup hab] at this
    simpa [Ee_top] using this

theorem card_remak : Nat.card {F : Finset (Subgroup G13) // RemakSet F} = 3 := by
  classical
  let f : Fin 3 → {F : Finset (Subgroup G13) // RemakSet F} :=
    fun k => ⟨(idx k).image Mm, remak_idx k⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have h := Finset.image_injective Mm_inj (congrArg Subtype.val h)
      have key : ∀ a b : Fin 3, idx a = idx b → a = b := by decide
      exact key a b h
    · rintro ⟨F, hF⟩
      set I : Finset (Fin 3 ⊕ Bool) := Finset.univ.filter fun i => Mm i ∈ F with hI
      have img : I.image Mm = F := by
        ext H
        simp only [hI, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hH
          obtain ⟨i, e⟩ := indec_mem H (hF.normal ⟨H, hH⟩) (hF.indecomposable ⟨H, hH⟩)
          exact ⟨i, e ▸ hH, e.symm⟩
      -- the orders of the members multiply to the order of the group
      have comm : Pairwise fun i j : F => ∀ x y : G13, x ∈ (i : Subgroup G13) →
          y ∈ (j : Subgroup G13) → Commute x y := by
        intro i j ne x y hx hy
        exact commute_of_inf (hF.normal i) (hF.normal j)
          (disjoint_iff.1 (hF.independent.pairwiseDisjoint ne)) hx hy
      have bij : Function.Bijective
          (Subgroup.noncommPiCoprod (H := fun i : F => (i : Subgroup G13)) comm) := by
        refine ⟨Subgroup.injective_noncommPiCoprod_of_iSupIndep (hcomm := comm) hF.independent, ?_⟩
        rw [← MonoidHom.range_eq_top, Subgroup.noncommPiCoprod_range]
        exact hF.generate
      have prod : ∏ H ∈ F, Nat.card H = 720 := by
        have := Nat.card_eq_of_bijective _ bij
        rw [Nat.card_pi, Finset.prod_coe_sort F fun H => Nat.card H] at this
        rw [this, Nat.card_prod, Nat.card_prod, card_V, card_C3, card_A5]
      rw [← img, Finset.prod_image (fun a _ b _ h => Mm_inj h)] at prod
      simp only [card_Mm] at prod
      have key : ∀ I : Finset (Fin 3 ⊕ Bool),
          (∏ i ∈ I, match i with | .inl _ => 2 | .inr false => 3 | .inr true => 60) = 720 →
          ∃ k, idx k = I := by decide
      obtain ⟨k, hk⟩ := key I prod
      exact ⟨k, Subtype.ext (by change (idx k).image Mm = F; rw [hk, img])⟩
  rw [← Nat.card_eq_of_bijective f hf]
  simp

/-- x.grp.series.mixed-sheet.13.solution -/
theorem ex13 :
    Nat.card G13 = 720 ∧
    Nat.card {N : Subgroup G13 // N.Normal} = 20 ∧
    Nat.card {N : Subgroup G13 // N.IsSubnormal} = 20 ∧
    Nat.card {S : Series G13 // S.IsChief} = 36 ∧
    Nat.card {S : Series G13 // S.IsComposition} = 36 ∧
    Nat.card {F : Finset (Subgroup G13) // RemakSet F} = 3 ∧
    (∀ S : Series G13, S.IsChief → S.length = 4) ∧
    (∀ S : Series G13, S.IsComposition → S.length = 4) ∧
    ((∃ S : Series G13, CharSeries S) ∧ ∀ S : Series G13, CharSeries S → S.length = 3) ∧
    Nat.card {X : Subgroup G13 // X.Characteristic} = 8 ∧
    Nat.card {S : Series G13 // CharSeries S} = 6 := by
  have l : ∀ S : Series G13, S.IsComposition → S.length = 4 := fun S hS =>
    (Recursion.length ⟨S, hS⟩).trans len_G13
  refine ⟨?_, card_normal, ?_, ?_, card_CS_G13, card_remak, fun S h => l S ((chief_iff S).1 h), l,
    ⟨?_, char_length⟩, ?_, card_charSeries⟩
  · rw [Nat.card_prod, Nat.card_prod, card_V, card_C3, card_A5]
  · rw [← card_normal]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun N =>
      ⟨subnormal_normal N, fun h => h.isSubnormal⟩)
  · rw [Nat.card_congr (Equiv.subtypeEquivRight chief_iff)]
    exact card_CS_G13
  · have : Nonempty {S : Series G13 // CharSeries S} :=
      (Nat.card_pos_iff.1 (by rw [card_charSeries]; norm_num)).1
    exact ⟨this.some.1, this.some.2⟩
  · let f : Cube → {X : Subgroup G13 // X.Characteristic} := fun c => ⟨Cc c, Cc_char c⟩
    have hf : Function.Bijective f := ⟨fun a b h => Cc_inj (congrArg Subtype.val h), fun X => by
      obtain ⟨c, hc⟩ := (char_iff _).1 X.2
      exact ⟨c, Subtype.ext hc.symm⟩⟩
    rw [← Nat.card_eq_of_bijective f hf]
    simp

/-! ### Exercise 18 -/

-- one heavy kernel check at a time, to keep the memory low
set_option Elab.async false

/-! A matrix `(a, b; c, d)` over `F₃` is coded by the number `27a + 9b + 3c + d`, so that the
computations in the kernel are computations with natural numbers. -/

abbrev GL23 := Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)

def code (a b c d : ℕ) : ℕ := 27 * a + 9 * b + 3 * c + d
def dA (x : ℕ) := x / 27 % 3
def dB (x : ℕ) := x / 9 % 3
def dC (x : ℕ) := x / 3 % 3
def dD (x : ℕ) := x % 3
def qm (x y : ℕ) : ℕ := code ((dA x * dA y + dB x * dC y) % 3) ((dA x * dB y + dB x * dD y) % 3)
  ((dC x * dA y + dD x * dC y) % 3) ((dC x * dB y + dD x * dD y) % 3)
def qd (x : ℕ) : ℕ := (dA x * dD x + 2 * (dB x * dC x)) % 3
/-- The inverse of an invertible matrix, as `det⁻¹ = det`. -/
def qi (x : ℕ) : ℕ := code (qd x * dD x % 3) (qd x * (2 * dB x) % 3) (qd x * (2 * dC x) % 3)
  (qd x * dA x % 3)
def q1 : ℕ := 28

def enc (g : GL23) : ℕ :=
  code (g.val 0 0).val (g.val 0 1).val (g.val 1 0).val (g.val 1 1).val

theorem digits {a b c d : ℕ} (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3) :
    dA (code a b c d) = a ∧ dB (code a b c d) = b ∧ dC (code a b c d) = c ∧
      dD (code a b c d) = d := by
  unfold dA dB dC dD code
  omega

theorem enc_digits (g : GL23) : dA (enc g) = (g.val 0 0).val ∧ dB (enc g) = (g.val 0 1).val ∧
    dC (enc g) = (g.val 1 0).val ∧ dD (enc g) = (g.val 1 1).val :=
  digits (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _)

theorem enc_mul (g h : GL23) : enc (g * h) = qm (enc g) (enc h) := by
  have key : ∀ x y z w : ZMod 3, (x * y + z * w).val = (x.val * y.val + z.val * w.val) % 3 := by
    decide
  obtain ⟨a, b, c, d⟩ := enc_digits g
  obtain ⟨e, f, i, j⟩ := enc_digits h
  rw [qm, a, b, c, d, e, f, i, j, enc]
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, key]

theorem enc_inj : Function.Injective enc := by
  intro g h e
  obtain ⟨a, b, c, d⟩ := enc_digits g
  obtain ⟨a', b', c', d'⟩ := enc_digits h
  rw [e] at a b c d
  apply Units.ext
  ext i j
  apply ZMod.val_injective
  fin_cases i <;> fin_cases j
  exacts [a.symm.trans a', b.symm.trans b', c.symm.trans c', d.symm.trans d']

theorem enc_one : enc 1 = q1 := by decide

def units : List ℕ := (List.range 81).filter fun t => qd t ≠ 0

theorem units_det : ∀ t ∈ units, qd t ≠ 0 := by
  intro t ht
  simpa [units] using (List.mem_filter.1 ht).2

theorem units_lt : ∀ t ∈ units, t < 81 := fun _ ht => List.mem_range.1 (List.mem_filter.1 ht).1

theorem enc_det (g : GL23) : qd (enc g) ≠ 0 := by
  have h : (g.val).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det g.val).1 g.isUnit).ne_zero
  have key : ∀ x y z w : ZMod 3, x * w - y * z ≠ 0 →
      (x.val * w.val + 2 * (y.val * z.val)) % 3 ≠ 0 := by decide
  obtain ⟨a, b, c, d⟩ := enc_digits g
  rw [Matrix.det_fin_two] at h
  rw [qd, a, b, c, d]
  exact key _ _ _ _ h

theorem in_units (g : GL23) : enc g ∈ units := by
  refine List.mem_filter.2 ⟨List.mem_range.2 ?_, by simpa using enc_det g⟩
  have := ZMod.val_lt (g.val 0 0)
  have := ZMod.val_lt (g.val 0 1)
  have := ZMod.val_lt (g.val 1 0)
  have := ZMod.val_lt (g.val 1 1)
  unfold enc code; omega

def mat (t : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  !![(dA t : ZMod 3), (dB t : ZMod 3); (dC t : ZMod 3), (dD t : ZMod 3)]

theorem mat_det : ∀ t ∈ units, (mat t).det ≠ 0 := by
  have : ∀ t ∈ units, (dA t : ZMod 3) * (dD t : ZMod 3) - (dB t : ZMod 3) * (dC t : ZMod 3) ≠ 0 := by
    decide +kernel
  intro t ht
  rw [mat, Matrix.det_fin_two_of]
  exact this t ht

def mk (t : ℕ) (h : t ∈ units) : GL23 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (mat t) (mat_det t h)

theorem enc_mk (t : ℕ) (h : t ∈ units) : enc (mk t h) = t := by
  have v : ∀ n : ℕ, n < 3 → (n : ZMod 3).val = n := fun n hn => ZMod.val_natCast_of_lt hn
  have m : (mk t h).val = mat t := rfl
  have ht := units_lt t h
  rw [enc, m]
  change code (dA t : ZMod 3).val (dB t : ZMod 3).val (dC t : ZMod 3).val (dD t : ZMod 3).val = t
  rw [v _ (show dA t < 3 from Nat.mod_lt _ (by norm_num)),
    v _ (show dB t < 3 from Nat.mod_lt _ (by norm_num)),
    v _ (show dC t < 3 from Nat.mod_lt _ (by norm_num)),
    v _ (show dD t < 3 from Nat.mod_lt _ (by norm_num))]
  unfold code dA dB dC dD; omega

theorem enc_inv (g : GL23) : enc g⁻¹ = qi (enc g) := by
  have key : ∀ t ∈ units, qm t (qi t) = q1 ∧ qi t ∈ units := by decide +kernel
  obtain ⟨k1, k2⟩ := key _ (in_units g)
  have : g * mk _ k2 = 1 := enc_inj (by rw [enc_mul, enc_mk, enc_one, k1])
  rw [inv_eq_of_mul_eq_one_right this, enc_mk]

/-- The products of at most `n` members of `gens`. -/
def bfs (gens : List ℕ) : ℕ → List ℕ
  | 0 => [q1]
  | n + 1 => (bfs gens n ++ (bfs gens n).flatMap fun a => gens.map (qm a)).dedup

theorem bfs_mem (N : Subgroup GL23) (gens : List ℕ) (h : ∀ s ∈ gens, ∃ g ∈ N, enc g = s) :
    ∀ n, ∀ t ∈ bfs gens n, ∃ g ∈ N, enc g = t := by
  intro n
  induction n with
  | zero =>
    intro t ht
    rw [bfs, List.mem_singleton] at ht
    exact ⟨1, one_mem N, ht ▸ enc_one⟩
  | succ n ih =>
    intro t ht
    rw [bfs, List.mem_dedup, List.mem_append, List.mem_flatMap] at ht
    rcases ht with ht | ⟨a, ha, ht⟩
    · exact ih t ht
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
      obtain ⟨g, hg, rfl⟩ := ih a ha
      obtain ⟨k, hk, rfl⟩ := h b hb
      exact ⟨g * k, mul_mem hg hk, enc_mul g k⟩

/-- Levels: `1`, `Z`, `Q`, `SL₂`, `GL₂`. -/
def inL : ℕ → ℕ → Prop
  | 0, t => t = q1
  | 1, t => t = q1 ∨ t = 56
  | 2, t => (t = q1 ∨ t = 56) ∨ (qd t = 1 ∧ (dA t + dD t) % 3 = 0)
  | 3, t => qd t = 1
  | _, t => qd t ≠ 0

instance (n : ℕ) : DecidablePred (inL n) := fun t => by
  unfold inL; split <;> infer_instance

def gensL : ℕ → List ℕ
  | 0 => []
  | 1 => [56]
  | 2 => [21, 41]
  | 3 => [37, 21]
  | _ => [37, 21, 55]

def MulClosed (n : ℕ) : Prop := ∀ x ∈ units, ∀ y ∈ units, inL n x → inL n y → inL n (qm x y)
instance (n : ℕ) : Decidable (MulClosed n) :=
  inferInstanceAs (Decidable (∀ x ∈ units, ∀ y ∈ units, inL n x → inL n y → inL n (qm x y)))

theorem m0 : MulClosed 0 := by decide +kernel
theorem m1 : MulClosed 1 := by decide +kernel
theorem m2 : MulClosed 2 := by decide +kernel
theorem m3 : MulClosed 3 := by decide +kernel
theorem m4 : MulClosed 4 := by decide +kernel

theorem mul_all (n : Fin 5) : MulClosed n := by
  match n with
  | 0 => exact m0
  | 1 => exact m1
  | 2 => exact m2
  | 3 => exact m3
  | 4 => exact m4

def lv (n : Fin 5) : Subgroup GL23 where
  carrier := {g | inL n (enc g)}
  one_mem' := by
    change inL n (enc 1)
    rw [enc_one]; revert n; decide
  mul_mem' := by
    intro a b ha hb
    change inL n (enc (a * b))
    rw [enc_mul]
    exact mul_all n _ (in_units a) _ (in_units b) ha hb
  inv_mem' := by
    intro a ha
    change inL n (enc a⁻¹)
    rw [enc_inv]
    have key : ∀ n : Fin 5, ∀ x ∈ units, inL n x → inL n (qi x) := by decide +kernel
    exact key n _ (in_units a) ha

theorem mem_lv (n : Fin 5) (g : GL23) : g ∈ lv n ↔ inL n (enc g) := Iff.rfl

/-- A level is generated by its generators. -/
theorem lv_le (n : Fin 5) (N : Subgroup GL23) (h : ∀ s ∈ gensL n, ∃ g ∈ N, enc g = s) :
    lv n ≤ N := by
  intro g hg
  have key : ∀ n : Fin 5, ∀ t ∈ units, inL n t → t ∈ bfs (gensL n) 8 := by decide +kernel
  obtain ⟨k, hk, e⟩ := bfs_mem N _ h 8 _ (key n _ (in_units g) hg)
  exact enc_inj e ▸ hk

def conjs (xs : List ℕ) (t : ℕ) : List ℕ := (xs.map fun x => qm (qm x t) (qi x)).dedup

/-- The smallest level that contains `t`. -/
def lev (t : ℕ) : Fin 5 :=
  if inL 0 t then 0 else if inL 1 t then 1 else if inL 2 t then 2 else if inL 3 t then 3 else 4

theorem normal_gen (N : Subgroup GL23) (xs : List ℕ) (hxs : ∀ x ∈ xs, x ∈ units)
    (hN : ∀ x : GL23, enc x ∈ xs → ∀ g ∈ N, x * g * x⁻¹ ∈ N) (g : GL23) (hg : g ∈ N) :
    ∀ t ∈ bfs (conjs xs (enc g)) 4, ∃ k ∈ N, enc k = t := by
  refine bfs_mem N _ (fun s hs => ?_) 4
  rw [conjs, List.mem_dedup, List.mem_map] at hs
  obtain ⟨x, hx, rfl⟩ := hs
  have e := enc_mk x (hxs x hx)
  refine ⟨mk x (hxs x hx) * g * (mk x (hxs x hx))⁻¹, hN _ (e.symm ▸ hx) g hg, ?_⟩
  rw [enc_mul, enc_mul, enc_inv, e]

theorem lv_normal (n : Fin 5) : (lv n).Normal := ⟨fun g hg x => by
  have key : ∀ n : Fin 5, ∀ t ∈ units, inL n t → ∀ x ∈ units, inL n (qm (qm x t) (qi x)) := by
    decide +kernel
  change inL n (enc (x * g * x⁻¹))
  rw [enc_mul, enc_mul, enc_inv]
  exact key n _ (in_units g) hg _ (in_units x)⟩

theorem lv_bot : lv 0 = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  exact enc_inj (hg.trans enc_one.symm)

/-- Representatives of the non-trivial conjugacy classes of `GL₂(F₃)`. -/
def repsG : List ℕ := [12, 13, 14, 15, 16, 17, 56]
/-- Representatives of the non-trivial conjugacy classes of `SL₂(F₃)`. -/
def repsS : List ℕ := [15, 16, 17, 22, 23, 56]

theorem classG : ∀ t ∈ units, t = q1 ∨ ∃ x ∈ units, qm (qm x t) (qi x) ∈ repsG := by
  decide +kernel

theorem classS : ∀ t ∈ units, qd t = 1 → t = q1 ∨
    ∃ x ∈ units, qd x = 1 ∧ qm (qm x t) (qi x) ∈ repsS := by
  decide +kernel

def Gen (xs : List ℕ) (r : ℕ) : Prop := ∀ s ∈ gensL (lev r), s ∈ bfs (conjs xs r) 4
instance (xs : List ℕ) (r : ℕ) : Decidable (Gen xs r) :=
  inferInstanceAs (Decidable (∀ s ∈ gensL (lev r), s ∈ bfs (conjs xs r) 4))

def slU : List ℕ := units.filter fun t => qd t = 1

theorem g12 : Gen units 12 := by decide +kernel
theorem g13 : Gen units 13 := by decide +kernel
theorem g14 : Gen units 14 := by decide +kernel
theorem g15 : Gen units 15 := by decide +kernel
theorem g16 : Gen units 16 := by decide +kernel
theorem g17 : Gen units 17 := by decide +kernel
theorem g56 : Gen units 56 := by decide +kernel
theorem h15 : Gen slU 15 := by decide +kernel
theorem h16 : Gen slU 16 := by decide +kernel
theorem h17 : Gen slU 17 := by decide +kernel
theorem h22 : Gen slU 22 := by decide +kernel
theorem h23 : Gen slU 23 := by decide +kernel
theorem h56 : Gen slU 56 := by decide +kernel

theorem genG : ∀ r ∈ repsG, Gen units r := by
  intro r hr
  simp only [repsG, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [g12, g13, g14, g15, g16, g17, g56]

theorem genS : ∀ r ∈ repsS, Gen slU r := by
  intro r hr
  simp only [repsS, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h15, h16, h17, h22, h23, h56]

theorem rep_data : (∀ r ∈ repsG, r ∈ units ∧ inL (lev r) r) ∧
    (∀ r ∈ repsS, r ∈ units ∧ inL (lev r) r ∧ lev r ≤ 3) := by
  decide +kernel

/-- An element of a subgroup that is normalised by `xs` lies, with its whole level, inside it. -/
theorem rep_level (N : Subgroup GL23) (xs : List ℕ) (hxs : ∀ x ∈ xs, x ∈ units)
    (hN : ∀ x : GL23, enc x ∈ xs → ∀ g ∈ N, x * g * x⁻¹ ∈ N) (g : GL23) (hg : g ∈ N)
    (x : ℕ) (hx : x ∈ xs) (r : ℕ) (hr : qm (qm x (enc g)) (qi x) = r) (gen : Gen xs r)
    (lr : inL (lev r) r) : g ∈ lv (lev r) ∧ lv (lev r) ≤ N := by
  have e := enc_mk x (hxs x hx)
  set h := mk x (hxs x hx) with hh
  have eg : enc (h * g * h⁻¹) = r := by rw [enc_mul, enc_mul, enc_inv, e, hr]
  have mem : h * g * h⁻¹ ∈ N := hN h (e.symm ▸ hx) g hg
  constructor
  · have : h * g * h⁻¹ ∈ lv (lev r) := by
      change inL (lev r) (enc _)
      rw [eg]; exact lr
    have := (lv_normal (lev r)).conj_mem _ this h⁻¹
    simpa [mul_assoc] using this
  · refine lv_le _ _ fun s hs => ?_
    exact normal_gen N xs hxs hN _ mem s (eg.symm ▸ gen s hs)

theorem level_one (N : Subgroup GL23) (g : GL23) (e : enc g = q1) :
    g ∈ lv 0 ∧ lv 0 ≤ N := by
  have : g = 1 := enc_inj (e.trans enc_one.symm)
  exact ⟨this ▸ one_mem _, lv_bot ▸ bot_le⟩

theorem lv_mono : Monotone lv := fun m n h x hx => by
  have : ∀ m n : Fin 5, m ≤ n → ∀ t ∈ units, inL m t → inL n t := by decide +kernel
  exact this m n h _ (in_units x) hx

/-- A subgroup whose elements each lie in a level inside it is a level. -/
theorem is_level (N : Subgroup GL23) (big : ∀ g ∈ N, ∃ n : Fin 5, g ∈ lv n ∧ lv n ≤ N) :
    ∃ n : Fin 5, N = lv n ∧ ∃ g ∈ N, g ∈ lv n ∧ ∀ m : Fin 5, lv m ≤ N → lv m ≤ lv n := by
  choose c hc using big
  have : Nonempty N := ⟨1⟩
  obtain ⟨g, hmax⟩ := Finite.exists_max fun g : N => c g.1 g.2
  have e : N = lv (c g.1 g.2) := by
    refine le_antisymm (fun x hx => ?_) (hc g.1 g.2).2
    exact lv_mono (hmax ⟨x, hx⟩) (hc x hx).1
  exact ⟨_, e, g.1, g.2, (hc g.1 g.2).1, fun m hm => e ▸ hm⟩


/-- The normal subgroups of `GL₂(F₃)` are the five levels. -/
theorem normal_lv (N : Subgroup GL23) (hN : N.Normal) : ∃ n : Fin 5, N = lv n := by
  obtain ⟨n, e, _⟩ := is_level N fun g hg => by
    rcases classG _ (in_units g) with h | ⟨x, hx, hr⟩
    · exact ⟨0, level_one N g h⟩
    · exact ⟨_, rep_level N units (fun _ h => h) (fun y _ z hz => hN.conj_mem z hz y) g hg x hx
        _ rfl (genG _ hr) (rep_data.1 _ hr).2⟩
  exact ⟨n, e⟩

theorem card_lv (n : Fin 5) : Nat.card (lv n) = ![1, 2, 8, 24, 48] n := by
  have key : ∀ n : Fin 5, (units.filter fun t => inL n t).length = ![1, 2, 8, 24, 48] n := by
    decide +kernel
  have nd : units.Nodup := by decide +kernel
  let e : lv n ≃ {t // t ∈ units.filter fun t => inL n t} :=
    Equiv.ofBijective (fun g => ⟨enc g.1, List.mem_filter.2 ⟨in_units _, by
        simpa using (show inL n (enc g.1) from g.2)⟩⟩) <| by
      constructor
      · intro a b h
        exact Subtype.ext (enc_inj (congrArg Subtype.val h))
      · rintro ⟨t, ht⟩
        obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
        refine ⟨⟨mk t h1, ?_⟩, Subtype.ext (enc_mk t h1)⟩
        change inL n (enc (mk t h1))
        rw [enc_mk]; simpa using h2
  rw [Nat.card_congr e, ← key n, ← List.toFinset_card_of_nodup (nd.filter _),
    Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype _ fun x => List.mem_toFinset

theorem lv_strictMono : StrictMono lv := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => lt_of_le_of_ne (fun x hx => ?_) fun e => ?_
  · have : ∀ i : Fin 4, ∀ t ∈ units, inL (i.castSucc : Fin 5) t → inL (i.succ : Fin 5) t := by
      decide +kernel
    exact this i _ (in_units x) hx
  · have c := congrArg (fun H : Subgroup GL23 => Nat.card H) e
    simp only [card_lv] at c
    have ne : ∀ i : Fin 4, (![1, 2, 8, 24, 48] : Fin 5 → ℕ) i.castSucc
        ≠ (![1, 2, 8, 24, 48] : Fin 5 → ℕ) i.succ := by decide
    exact ne i c

theorem lv_top : lv 4 = ⊤ := top_unique fun g _ => enc_det g

/-! #### The series -/

/-- The descending chain `GL₂ > SL₂ > Q > Z > 1`. -/
def chainGL : Series GL23 where
  length := 4
  term i := lv (Fin.rev i)
  first := lv_top
  last := lv_bot
  step i := lv_strictMono.monotone (Fin.rev_le_rev.2 (Fin.castSucc_lt_succ (i := i)).le)

/-- A strict series with terms of the kind `P` and nothing of that kind to insert is the chain. -/
theorem series_unique (P : Subgroup GL23 → Prop) (hP : ∀ X, P X ↔ X.Normal) (S : Series GL23)
    (hn : ∀ i, P (S.term i)) (hs : S.Strict)
    (hm : ∀ i : Fin S.length, ∀ X, P X → ¬ (S.term i.succ < X ∧ X < S.term i.castSucc)) :
    S.length = 4 ∧ ∀ i : Fin (S.length + 1), ∀ j : Fin 5, i.val = j.val → S.term i = lv j.rev := by
  have anti : StrictAnti S.term := Fin.strictAnti_iff_succ_lt.2 fun i =>
    lt_of_le_of_ne (S.step i) (hs i)
  have hr : ∀ i, ∃ n : Fin 5, S.term i = lv n := fun i => normal_lv _ ((hP _).1 (hn i))
  choose c hc using hr
  have canti : StrictAnti c := fun a b h => by
    have := anti h
    rw [hc, hc] at this
    exact lv_strictMono.lt_iff_lt.1 this
  have surj : Function.Surjective c := by
    intro m
    by_contra h
    push Not at h
    have first : m < c 0 := by
      have e : c 0 = 4 := lv_strictMono.injective (by
        rw [← hc, S.first, lv_top])
      have := h 0
      omega
    have last : c (Fin.last _) < m := by
      have e : c (Fin.last _) = 0 := lv_strictMono.injective (by
        rw [← hc, S.last, lv_bot])
      have := h (Fin.last _)
      omega
    have step : ∃ i : Fin S.length, c i.succ < m ∧ m < c i.castSucc := by
      by_contra hno
      have : ∀ i : Fin (S.length + 1), m < c i := by
        intro i
        induction i using Fin.induction with
        | zero => exact first
        | succ i ih =>
          rcases lt_trichotomy m (c i.succ) with h1 | h1 | h1
          · exact h1
          · exact absurd h1.symm (h _)
          · exact absurd ⟨i, h1, ih⟩ hno
      exact lt_asymm last (this _)
    obtain ⟨i, h1, h2⟩ := step
    refine hm i (lv m) ((hP _).2 (lv_normal m)) ?_
    rw [hc, hc]
    exact ⟨lv_strictMono h1, lv_strictMono h2⟩
  have hl : S.length = 4 := by
    have := Fintype.card_of_bijective ⟨canti.injective, surj⟩
    simpa using this
  refine ⟨hl, fun i j hij => ?_⟩
  rw [hc]
  congr 1
  obtain ⟨n, term, first, last, step⟩ := S
  change n = 4 at hl
  subst hl
  have : StrictMono fun i : Fin 5 => (c i).rev := fun a b h => Fin.rev_lt_rev.2 (canti h)
  have mono : ∀ f : Fin 5 → Fin 5, StrictMono f → f = id := by
    intro f hf
    have h := Subsingleton.elim (α := Fin 5 ≃o Fin 5)
      (StrictMono.orderIsoOfSurjective f hf (Finite.injective_iff_surjective.1 hf.injective))
      (OrderIso.refl _)
    funext x
    exact congrArg (fun e : Fin 5 ≃o Fin 5 => e x) h
  have e := congrFun (mono _ this) i
  have e' : c i = i.rev := by
    have := congrArg Fin.rev e
    simpa using this
  have ij : (i : Fin 5) = j := Fin.ext hij
  exact e'.trans (congrArg Fin.rev ij)

theorem no_between (S : Series GL23) (h : S.IsChief) (i : Fin S.length) (X : Subgroup GL23)
    (hX : X.Normal) : ¬ (S.term i.succ < X ∧ X < S.term i.castSucc) := by
  rintro ⟨h1, h2⟩
  obtain ⟨hn, hs, hmax⟩ := h
  have k1 : Arche.Lessons.GroupSeries.Tools.tm S (i.val + 1) < X := by
    rwa [show i.val + 1 = (i.succ).val from rfl, Arche.Lessons.GroupSeries.Tools.tm_val]
  have k2 : X < Arche.Lessons.GroupSeries.Tools.tm S i.val := by
    rwa [show i.val = (i.castSucc).val from rfl, Arche.Lessons.GroupSeries.Tools.tm_val]
  refine hmax (insertTerm S i.val i.2 X k1.le k2.le) (fun j => ?_)
    (insert_properlyRefines (S := S) (i := i.val) (hi := i.2) (K := X) (h := k1.le) (h' := k2.le)
      k1 k2)
  change (ite _ _ (ite _ X _)).Normal
  split_ifs
  · rw [Arche.Lessons.GroupSeries.Tools.tm]; exact hn _
  · exact hX
  · rw [Arche.Lessons.GroupSeries.Tools.tm]; exact hn _

theorem chain_chief : chainGL.IsChief := by
  refine ⟨fun i => lv_normal _, fun i e => ?_, fun T hT => ?_⟩
  · have := lv_strictMono (Fin.rev_lt_rev.2 (Fin.castSucc_lt_succ (i := i)))
    exact this.ne e
  · rintro ⟨_, j, hj⟩
    obtain ⟨n, hn⟩ := normal_lv _ (hT j)
    refine hj (Fin.rev n) ?_
    change T.term j = lv (Fin.rev (Fin.rev n))
    rw [Fin.rev_rev, hn]

theorem lv_char (n : Fin 5) : (lv n).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  intro φ
  have : (lv n).Normal := lv_normal n
  obtain ⟨m, hm⟩ := normal_lv ((lv n).map φ.toMonoidHom)
    ((lv_normal n).map φ.toMonoidHom φ.surjective)
  have c : Nat.card ((lv n).map φ.toMonoidHom) = Nat.card (lv n) :=
    (Nat.card_congr (MulEquiv.subgroupMap φ (lv n)).toEquiv).symm
  rw [hm, card_lv, card_lv] at c
  have : ∀ m n : Fin 5, ![1, 2, 8, 24, 48] m = ![1, 2, 8, 24, 48] n → m = n := by decide
  rw [hm, this m n c]

theorem char_iff_normal (X : Subgroup GL23) : X.Characteristic ↔ X.Normal := by
  refine ⟨fun h => inferInstance, fun h => ?_⟩
  obtain ⟨n, rfl⟩ := normal_lv X h
  exact lv_char n

/-! #### Composition series -/

theorem solv_step {G : Type*} [Group G] (H K : Subgroup G) (le : H ≤ K) (hH : Group.IsSolvable H)
    (hn : (H.subgroupOf K).Normal) (comm : ∀ a ∈ K, ∀ b ∈ K, a * b * a⁻¹ * b⁻¹ ∈ H) :
    Group.IsSolvable K := by
  have := hn
  have : Group.IsSolvable (K ⧸ H.subgroupOf K) := by
    refine Group.isSolvable_of_comm fun x y => ?_
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have := comm _ (inv_mem b.2) _ (inv_mem a.2)
    change (((a : G) * b)⁻¹ * (b * a)) ∈ H
    simpa [mul_assoc] using this
  exact Group.isSolvable_of_ker_le_range (Subgroup.inclusion le) (QuotientGroup.mk' (H.subgroupOf K))
    (by rw [QuotientGroup.ker_mk', Subgroup.inclusion_range])

def CommIn (m n : ℕ) : Prop := ∀ a ∈ units, ∀ b ∈ units, inL m a → inL m b →
  inL n (qm (qm (qm a b) (qi a)) (qi b))
instance (m n : ℕ) : Decidable (CommIn m n) := inferInstanceAs (Decidable
  (∀ a ∈ units, ∀ b ∈ units, inL m a → inL m b → inL n (qm (qm (qm a b) (qi a)) (qi b))))

theorem c1 : CommIn 1 0 := by decide +kernel
theorem c2 : CommIn 2 1 := by decide +kernel
theorem c3 : CommIn 3 2 := by decide +kernel
theorem c4 : CommIn 4 3 := by decide +kernel

theorem comm_lv (i : Fin 4) : CommIn (i.succ : Fin 5) (i.castSucc : Fin 5) := by
  match i with
  | 0 => exact c1
  | 1 => exact c2
  | 2 => exact c3
  | 3 => exact c4

theorem solvGL : Group.IsSolvable GL23 := by
  have c : ∀ i : Fin 4, ∀ a ∈ lv i.succ, ∀ b ∈ lv i.succ, a * b * a⁻¹ * b⁻¹ ∈ lv i.castSucc := by
    intro i a ha b hb
    change inL (i.castSucc : Fin 5) (enc (a * b * a⁻¹ * b⁻¹))
    rw [enc_mul, enc_mul, enc_mul, enc_inv, enc_inv]
    exact comm_lv i _ (in_units a) _ (in_units b) ha hb
  have all : ∀ n : Fin 5, Group.IsSolvable (lv n) := by
    intro n
    induction n using Fin.induction with
    | zero =>
      rw [lv_bot]; infer_instance
    | succ i ih =>
      have := lv_normal i.castSucc
      exact solv_step _ _ (lv_strictMono.monotone (Fin.castSucc_lt_succ (i := i)).le) ih
        inferInstance (c i)
  have := all 4
  rw [lv_top] at this
  exact Group.isSolvable_of_surjective (f := (⊤ : Subgroup GL23).subtype)
    fun x => ⟨⟨x, trivial⟩, rfl⟩

/-- A cyclic group of order 4 has one composition series. -/
theorem cs_four {C : Type} [Group C] [Finite C] (g : C) (hg : orderOf g = 4)
    (hc : Nat.card C = 4) : Nat.card (CS C) = 1 ∧ len C = 2 := by
  have top : Subgroup.zpowers g = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers, hg, hc])
  have mz : ∀ x, x ∈ Subgroup.zpowers g := fun x => by rw [top]; trivial
  have cyc : IsCyclic C := ⟨g, mz⟩
  let : CommGroup C := IsCyclic.commGroup
  have o2 : orderOf (g ^ 2) = 2 := by
    rw [orderOf_pow, hg]; rfl
  set D := Subgroup.zpowers (g ^ 2) with hD
  have cD : Nat.card D = 2 := by rw [hD, Nat.card_zpowers, o2]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have sD : IsSimpleGroup D := isSimpleGroup_of_prime_card (p := 2) cD
  have below : ∀ M : Subgroup C, M ≠ ⊤ → M ≤ D := by
    intro M hM x hx
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (mz x)
    obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Int.even_or_odd k
    · refine Subgroup.mem_zpowers_iff.2 ⟨m, ?_⟩
      rw [← hk, hm, ← two_mul, zpow_mul, zpow_ofNat]
    · exfalso
      refine hM (top_unique fun y _ => (Subgroup.zpowers_le.2 ?_ : Subgroup.zpowers g ≤ M) (mz y))
      have g4 : g ^ (4 : ℤ) = 1 := by
        rw [zpow_ofNat, ← hg]; exact pow_orderOf_eq_one g
      have : x ^ k = g := by
        rw [← hk, ← zpow_mul, hm]
        have : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by ring
        rw [this, zpow_add, zpow_mul, g4, one_zpow, one_mul, zpow_one]
      exact this ▸ zpow_mem hx _
  have hDtop : D ≠ ⊤ := fun e => by
    rw [e, Subgroup.card_top, hc] at cD; omega
  have mD : MaximalNormal D := by
    refine ⟨inferInstance, hDtop, fun M _ hle => ?_⟩
    by_cases h : M = ⊤
    · exact .inr h
    · exact .inl (le_antisymm (below M h) hle)
  have u : ∀ M : MN C, M = ⟨D, mD⟩ := fun M => Subtype.ext
    ((M.2.2.2 D inferInstance (below _ M.2.2.1)).resolve_right hDtop).symm
  have : Nontrivial C := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  refine ⟨?_, ?_⟩
  · rw [Recursion.sum, Fintype.sum_eq_single (⟨D, mD⟩ : MN C) fun M hM => absurd (u M) hM]
    exact cs_simple D
  · rw [step ⟨D, mD⟩]
    change len D + 1 = 2
    rw [len_simple D]

/-- The normal subgroups of `SL₂(F₃)` are the levels below it. -/
theorem normal_in_S (M : Subgroup (lv 3)) (hM : M.Normal) :
    ∃ n : Fin 5, n ≤ 3 ∧ M = (lv n).subgroupOf (lv 3) := by
  set N := M.map (lv 3).subtype with hN
  have hle : N ≤ lv 3 := Subgroup.map_subtype_le M
  have eM : N.subgroupOf (lv 3) = M := Subgroup.comap_map_eq_self_of_injective
    (lv 3).subtype_injective M
  have conj : ∀ x : GL23, enc x ∈ slU → ∀ g ∈ N, x * g * x⁻¹ ∈ N := by
    intro x hx g hg
    have x3 : x ∈ lv 3 := show qd (enc x) = 1 by simpa using (List.mem_filter.1 hx).2
    obtain ⟨y, hy, rfl⟩ := hg
    refine ⟨⟨x, x3⟩ * y * ⟨x, x3⟩⁻¹, hM.conj_mem y hy _, ?_⟩
    simp only [map_mul, map_inv, Subgroup.coe_subtype]
  have big : ∀ g ∈ N, ∃ n : Fin 5, g ∈ lv n ∧ (lv n ≤ N ∧ n ≤ 3) := by
    intro g hg
    rcases classS _ (in_units g) (show qd (enc g) = 1 from hle hg) with h | ⟨x, hx, dx, hr⟩
    · exact ⟨0, (level_one N g h).1, (level_one N g h).2, by decide⟩
    · have hx' : x ∈ slU := List.mem_filter.2 ⟨hx, by simpa using dx⟩
      have := rep_level N slU (fun _ h => (List.mem_filter.1 h).1) conj g hg x hx' _ rfl
        (genS _ hr) (rep_data.2 _ hr).2.1
      exact ⟨_, this.1, this.2, (rep_data.2 _ hr).2.2⟩
  choose c hc using big
  have : Nonempty N := ⟨1⟩
  obtain ⟨g, hmax⟩ := Finite.exists_max fun g : N => c g.1 g.2
  have eN : N = lv (c g.1 g.2) := by
    refine le_antisymm (fun x hx => ?_) (hc g.1 g.2).2.1
    exact lv_mono (hmax ⟨x, hx⟩) (hc x hx).1
  exact ⟨_, (hc g.1 g.2).2.2, by rw [← eN, eM]⟩

/-- The three elements of order 4 that generate the maximal subgroups of `Q`. -/
def qv : Fin 3 → ℕ := ![21, 41, 67]

theorem comp_data : Nat.card (CS (lv 2)) = 3 ∧ len (lv 2) = 3 := by
  have hq : ∀ i : Fin 3, qv i ∈ units ∧ inL 2 (qv i) := by decide +kernel
  let g : Fin 3 → lv 2 := fun i => ⟨mk (qv i) (hq i).1, by
    change inL 2 (enc _)
    rw [enc_mk]; exact (hq i).2⟩
  have encg : ∀ i, enc (g i).1 = qv i := fun i => enc_mk (qv i) (hq i).1
  have mem4 : ∀ i (x : lv 2), x ∈ Subgroup.zpowers (g i) ↔
      enc x.1 ∈ bfs [qv i] 4 := by
    intro i x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 hx
      have o : ∀ k : ℕ, ∃ t ∈ bfs [qv i] 4, enc ((g i : GL23) ^ k) = t := by
        intro k
        induction k with
        | zero =>
          have z : ∀ i : Fin 3, q1 ∈ bfs [qv i] 4 := by decide +kernel
          exact ⟨q1, z i, by rw [pow_zero, enc_one]⟩
        | succ k ih =>
          obtain ⟨t, ht, e⟩ := ih
          have closed : ∀ i : Fin 3, ∀ t ∈ bfs [qv i] 4, qm t (qv i) ∈ bfs [qv i] 4 := by
            decide +kernel
          exact ⟨_, closed i t ht, by rw [pow_succ, enc_mul, e, encg]⟩
      obtain ⟨t, ht, e⟩ := o k
      rw [← hk]
      change enc ((g i : GL23) ^ k) ∈ _
      rw [e]; exact ht
    · intro hx
      obtain ⟨y, hy, e⟩ := bfs_mem (Subgroup.zpowers (g i : GL23)) [qv i]
        (fun s hs => ⟨_, Subgroup.mem_zpowers _, by
          rw [encg, List.mem_singleton.1 hs]⟩) 4 _ hx
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hy
      have : y = x.1 := enc_inj e
      exact Subgroup.mem_zpowers_iff.2 ⟨k, Subtype.ext (by
        rw [SubgroupClass.coe_zpow, hk, this])⟩
  have o4 : ∀ i, orderOf (g i) = 4 := by
    intro i
    have h : ∀ i : Fin 3, qm (qm (qv i) (qv i)) (qm (qv i) (qv i)) = q1 ∧ qm (qv i) (qv i) ≠ q1 := by
      decide +kernel
    refine orderOf_eq_prime_pow (p := 2) (n := 1) (fun e => ?_) ?_
    · have := congrArg (fun z : lv 2 => enc z.1) e
      simp only [pow_one, pow_two, Subgroup.coe_mul, OneMemClass.coe_one, enc_mul, encg,
        enc_one] at this
      exact (h i).2 this
    · apply Subtype.ext
      apply enc_inj
      have e4 : (g i) ^ (2 ^ (1 + 1)) = (g i * g i) * (g i * g i) := by
        rw [show (2 : ℕ) ^ (1 + 1) = 2 + 2 from rfl, pow_add, pow_two]
      rw [e4]
      simp only [Subgroup.coe_mul, OneMemClass.coe_one, enc_mul, encg, enc_one]
      exact (h i).1
  have c4 : ∀ i, Nat.card (Subgroup.zpowers (g i)) = 4 := fun i => by
    rw [Nat.card_zpowers, o4]
  have c8 : Nat.card (lv 2) = 8 := by rw [card_lv]; rfl
  have nrm : ∀ i, (Subgroup.zpowers (g i)).Normal := fun i => by
    refine Subgroup.normal_of_index_eq_two ?_
    have := Subgroup.card_mul_index (Subgroup.zpowers (g i))
    rw [c4, c8] at this
    omega
  have ntop : ∀ i, Subgroup.zpowers (g i) ≠ ⊤ := fun i e => by
    have := c4 i
    rw [e, Subgroup.card_top, c8] at this
    omega
  have mx : ∀ i, MaximalNormal (Subgroup.zpowers (g i)) := by
    intro i
    refine ⟨nrm i, ntop i, fun M _ hle => ?_⟩
    have d1 := Subgroup.card_dvd_of_le hle
    have d2 := Subgroup.card_subgroup_dvd_card M
    rw [c4] at d1
    rw [c8] at d2
    have : Nat.card M = 4 ∨ Nat.card M = 8 := by
      have h1 := Nat.le_of_dvd (by norm_num) d2
      have h0 : Nat.card M ≠ 0 := Nat.card_pos.ne'
      obtain ⟨a, ha⟩ := d1
      omega
    rcases this with h | h
    · exact .inl (Subgroup.eq_of_le_of_card_ge hle (by rw [h, c4])).symm
    · exact .inr (Subgroup.eq_top_of_card_eq M (by rw [h, c8]))
  have all : ∀ M : Subgroup (lv 2), MaximalNormal M → ∃ i, M = Subgroup.zpowers (g i) := by
    intro M hM
    have noncentral : ∃ x ∈ M, ¬ inL 1 (enc x.1) := by
      by_contra h
      push Not at h
      have le : M ≤ Subgroup.zpowers (g 0) := fun x hx => by
        rw [mem4]
        have : ∀ t ∈ units, inL 1 t → t ∈ bfs [qv 0] 4 := by decide +kernel
        exact this _ (in_units _) (h x hx)
      rcases hM.2.2 _ (nrm 0) le with e | e
      · have := h (g 0) (e ▸ Subgroup.mem_zpowers _)
        rw [encg] at this
        exact absurd this (by decide +kernel)
      · exact ntop 0 e
    obtain ⟨x, hx, hx'⟩ := noncentral
    have find : ∀ t ∈ units, inL 2 t → ¬ inL 1 t →
        ∃ i : Fin 3, qv i = t ∨ qm (qm t t) t = qv i := by decide +kernel
    obtain ⟨i, h⟩ := find _ (in_units x.1) x.2 hx'
    have gi : g i ∈ M := by
      rcases h with h | h
      · have : g i = x := Subtype.ext (enc_inj (by rw [encg, h]))
        rwa [this]
      · have : g i = x * x * x := Subtype.ext (enc_inj (by
          rw [encg, ← h]; simp only [Subgroup.coe_mul, enc_mul]))
        rw [this]; exact mul_mem (mul_mem hx hx) hx
    refine ⟨i, ?_⟩
    rcases (mx i).2.2 M hM.1 (Subgroup.zpowers_le.2 gi) with e | e
    · exact e
    · exact absurd e hM.2.1
  have inj : Function.Injective (fun i => (⟨_, mx i⟩ : MN (lv 2))) := by
    intro i j e
    have e : Subgroup.zpowers (g i) = Subgroup.zpowers (g j) := congrArg Subtype.val e
    have : g i ∈ Subgroup.zpowers (g j) := e ▸ Subgroup.mem_zpowers _
    rw [mem4, encg] at this
    have : ∀ i j : Fin 3, qv i ∈ bfs [qv j] 4 → i = j := by decide +kernel
    exact this i j ‹_›
  let f : Fin 3 ≃ MN (lv 2) := Equiv.ofBijective _ ⟨inj, fun M => by
    obtain ⟨i, hi⟩ := all M.1 M.2
    exact ⟨i, Subtype.ext hi.symm⟩⟩
  have C4 : ∀ i, Nat.card (CS (Subgroup.zpowers (g i))) = 1 ∧ len (Subgroup.zpowers (g i)) = 2 := by
    intro i
    refine cs_four ⟨g i, Subgroup.mem_zpowers _⟩ ?_ (c4 i)
    rw [Subgroup.orderOf_mk, o4]
  have : Nontrivial (lv 2) := Finite.one_lt_card_iff_nontrivial.1 (by rw [c8]; norm_num)
  refine ⟨?_, ?_⟩
  · rw [Recursion.sum, ← Equiv.sum_comp f]
    have : ∀ i : Fin 3, Nat.card (CS (f i).1) = 1 := fun i => (C4 i).1
    simp [this]
  · rw [step (f 0)]
    change len (Subgroup.zpowers (g 0)) + 1 = 3
    rw [(C4 0).2]

theorem comp_S : Nat.card (CS (lv 3)) = 3 ∧ len (lv 3) = 4 := by
  have le23 : lv 2 ≤ lv 3 := lv_strictMono.monotone (by decide)
  set M := (lv 2).subgroupOf (lv 3) with hM
  have nrm : M.Normal := by
    have := lv_normal 2
    infer_instance
  have c24 : Nat.card (lv 3) = 24 := by rw [card_lv]; rfl
  have cM : Nat.card M = 8 := by
    rw [hM, Nat.card_congr (Subgroup.subgroupOfEquivOfLe le23).toEquiv, card_lv]; rfl
  have ne : M ≠ ⊤ := fun e => by
    rw [e, Subgroup.card_top, c24] at cM; omega
  have below : ∀ K : Subgroup (lv 3), K.Normal → K ≠ ⊤ → K ≤ M := by
    intro K hK hne
    obtain ⟨n, hn, rfl⟩ := normal_in_S K hK
    have : n ≠ 3 := fun e => hne (by rw [e, Subgroup.subgroupOf_self])
    exact Subgroup.comap_mono (lv_strictMono.monotone (by omega))
  have mx : MaximalNormal M := by
    refine ⟨nrm, ne, fun K hK hle => ?_⟩
    by_cases h : K = ⊤
    · exact .inr h
    · exact .inl (le_antisymm (below K hK h) hle)
  have u : ∀ K : MN (lv 3), K = ⟨M, mx⟩ := fun K => Subtype.ext
    ((K.2.2.2 M nrm (below _ K.2.1 K.2.2.1)).resolve_right ne).symm
  have : Nontrivial (lv 3) := Finite.one_lt_card_iff_nontrivial.1 (by rw [c24]; norm_num)
  have tr := Subgroup.subgroupOfEquivOfLe le23
  have cs : Nat.card (CS M) = 3 := by
    rw [Nat.card_congr (Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Transport.transport
      tr)]
    exact comp_data.1
  have ln : len M = 3 := by
    have h := Recursion.length (Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Transport.transport
      tr.symm (chosen (lv 2)))
    exact h.symm.trans comp_data.2
  refine ⟨?_, ?_⟩
  · rw [Recursion.sum, Fintype.sum_eq_single (⟨M, mx⟩ : MN (lv 3)) fun K hK => absurd (u K) hK]
    exact cs
  · rw [step ⟨M, mx⟩]
    change len M + 1 = 4
    rw [ln]

theorem comp_G : Nat.card (CS GL23) = 3 ∧ len GL23 = 5 := by
  have c48 : Nat.card GL23 = 48 := by
    have := card_lv 4
    rwa [lv_top, Subgroup.card_top] at this
  have c24 : Nat.card (lv 3) = 24 := by rw [card_lv]; rfl
  have ne : lv 3 ≠ ⊤ := fun e => by
    rw [e, Subgroup.card_top, c48] at c24; omega
  have below : ∀ K : Subgroup GL23, K.Normal → K ≠ ⊤ → K ≤ lv 3 := by
    intro K hK hne
    obtain ⟨n, rfl⟩ := normal_lv K hK
    have : n ≠ 4 := fun e => hne (by rw [e, lv_top])
    exact lv_strictMono.monotone (by omega)
  have mx : MaximalNormal (lv 3) := by
    refine ⟨lv_normal 3, ne, fun K hK hle => ?_⟩
    by_cases h : K = ⊤
    · exact .inr h
    · exact .inl (le_antisymm (below K hK h) hle)
  have u : ∀ K : MN GL23, K = ⟨_, mx⟩ := fun K => Subtype.ext
    ((K.2.2.2 _ (lv_normal 3) (below _ K.2.1 K.2.2.1)).resolve_right ne).symm
  have : Nontrivial GL23 := Finite.one_lt_card_iff_nontrivial.1 (by rw [c48]; norm_num)
  refine ⟨?_, ?_⟩
  · rw [Recursion.sum, Fintype.sum_eq_single (⟨_, mx⟩ : MN GL23) fun K hK => absurd (u K) hK]
    exact comp_S.1
  · rw [step ⟨_, mx⟩]
    change len (lv 3) + 1 = 5
    rw [comp_S.2]

open Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Socle (soc)

/-- x.grp.series.mixed-sheet.18.solution -/
theorem ex18 :
    -- the normal subgroups are a chain 1 < Z < Q < SL₂ < G
    (StrictMono lv ∧ lv 0 = ⊥ ∧ lv 4 = ⊤ ∧ (∀ N : Subgroup GL23, N.Normal ↔ ∃ n, N = lv n) ∧
      (∀ g : GL23, g ∈ lv 1 ↔ g.val = 1 ∨ g.val = -1) ∧
      (∀ g : GL23, g ∈ lv 3 ↔ g.val.det = 1) ∧
      (∀ n : Fin 5, Nat.card (lv n) = ![1, 2, 8, 24, 48] n)) ∧
    -- one chief series, with factors C₂, C₃, V₄, C₂ from the top
    (chainGL.IsChief ∧ (∀ S : Series GL23, S.IsChief → S.length = 4 ∧
        ∀ i : Fin (S.length + 1), ∀ j : Fin 5, i.val = j.val → S.term i = lv j.rev) ∧
      (lv 3).relIndex (lv 4) = 2 ∧ (lv 2).relIndex (lv 3) = 3 ∧ (lv 1).relIndex (lv 2) = 4 ∧
      (∀ g ∈ lv 2, g * g ∈ lv 1) ∧ (lv 0).relIndex (lv 1) = 2) ∧
    -- which factors are central
    ((∀ g : GL23, ∀ k : GL23, g * k * g⁻¹ * k⁻¹ ∈ lv 3) ∧
      (∀ g : GL23, ∀ k ∈ lv 1, g * k * g⁻¹ * k⁻¹ ∈ lv 0) ∧
      (∃ g : GL23, ∃ k ∈ lv 3, g * k * g⁻¹ * k⁻¹ ∉ lv 2) ∧
      (∃ g : GL23, ∃ k ∈ lv 2, g * k * g⁻¹ * k⁻¹ ∉ lv 1)) ∧
    -- socle, r = 1
    (soc GL23 = lv 1 ∧ Indecomposable GL23) ∧
    -- composition series
    (Nat.card (CS GL23) = 3 ∧ Nat.card (CS (lv 3)) = 3 ∧ Nat.card (CS (lv 2)) = 3 ∧
      len GL23 = 5 ∧
      (∀ S : Series GL23, S.IsComposition → S.length = 5 ∧
        Arche.Lessons.GroupSeries.JordanHolder.multiplicity S C2 = 4 ∧
        Arche.Lessons.GroupSeries.JordanHolder.multiplicity S C3 = 1)) ∧
    -- characteristic series
    ((∀ X : Subgroup GL23, X.Characteristic ↔ X.Normal) ∧ (∃ S : Series GL23, CharSeries S) ∧
      ∀ S : Series GL23, CharSeries S → S.length = 4) := by
  have c48 : Nat.card GL23 = 48 := by
    have := card_lv 4
    rwa [lv_top, Subgroup.card_top] at this
  have rel : ∀ i : Fin 4, (lv i.castSucc).relIndex (lv i.succ) = ![2, 4, 3, 2] i := by
    intro i
    have h := Subgroup.card_mul_index ((lv i.castSucc).subgroupOf (lv i.succ))
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (lv_strictMono.monotone (Fin.castSucc_lt_succ (i := i)).le)).toEquiv, card_lv, card_lv] at h
    change _ * (lv i.castSucc).relIndex (lv i.succ) = _ at h
    revert h
    generalize (lv i.castSucc).relIndex (lv i.succ) = r
    fin_cases i <;> simp <;> omega
  have comm : ∀ g k : GL23, enc (g * k * g⁻¹ * k⁻¹)
      = qm (qm (qm (enc g) (enc k)) (qi (enc g))) (qi (enc k)) := fun g k => by
    rw [enc_mul, enc_mul, enc_mul, enc_inv, enc_inv]
  have ncen : ∀ (m n : Fin 5) (a b : ℕ) (ha : a ∈ units) (hb : b ∈ units), inL m b →
      ¬ inL n (qm (qm (qm a b) (qi a)) (qi b)) →
      ∃ g : GL23, ∃ k ∈ lv m, g * k * g⁻¹ * k⁻¹ ∉ lv n := by
    intro m n a b ha hb h1 h2
    refine ⟨mk a ha, mk b hb, ?_, ?_⟩
    · change inL m (enc _)
      rwa [enc_mk]
    · change ¬ inL n (enc _)
      rwa [comm, enc_mk, enc_mk]
  have indec : Indecomposable GL23 := by
    refine ⟨Finite.one_lt_card_iff_nontrivial.1 (by rw [c48]; norm_num), ?_⟩
    rintro ⟨H, K, h, k, hH, hK, _, hi⟩
    obtain ⟨m, rfl⟩ := normal_lv H hH
    obtain ⟨n, rfl⟩ := normal_lv K hK
    have le1 : ∀ n : Fin 5, lv n ≠ ⊥ → lv 1 ≤ lv n := fun n h => by
      refine lv_strictMono.monotone ?_
      have : n ≠ 0 := fun e => h (e ▸ lv_bot)
      omega
    have : lv 1 ≤ ⊥ := hi ▸ le_inf (le1 m h) (le1 n k)
    have e : lv 1 = lv 0 := by rw [lv_bot]; exact le_bot_iff.1 this
    exact absurd (lv_strictMono.injective e) (by decide)
  have socle : soc GL23 = lv 1 := by
    have min1 : MinimalNormal (lv 1) := by
      refine ⟨lv_normal 1, fun e => ?_, fun M hM hle => ?_⟩
      · exact absurd (lv_strictMono.injective (e.trans lv_bot.symm)) (by decide)
      obtain ⟨n, rfl⟩ := normal_lv M hM
      have : n ≤ 1 := lv_strictMono.le_iff_le.1 hle
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · exact .inl lv_bot
      · exact .inr rfl
    refine le_antisymm (iSup₂_le fun M hM => ?_)
      (Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Socle.below min1)
    obtain ⟨n, rfl⟩ := normal_lv M hM.1
    have n0 : n ≠ 0 := fun e => hM.2.1 (e ▸ lv_bot)
    rcases hM.2.2 _ (lv_normal 1) (lv_strictMono.monotone (by omega : (1 : Fin 5) ≤ n)) with e | e
    · exact absurd (lv_strictMono.injective (e.trans lv_bot.symm)) (by decide)
    · exact e ▸ le_rfl
  have comps : ∀ S : Series GL23, S.IsComposition → S.length = 5 ∧
      Arche.Lessons.GroupSeries.JordanHolder.multiplicity S C2 = 4 ∧
      Arche.Lessons.GroupSeries.JordanHolder.multiplicity S C3 = 1 := by
    intro S hS
    have := solvGL
    refine ⟨(Recursion.length ⟨S, hS⟩).trans comp_G.2, ?_, ?_⟩
    · rw [mult_solvable S hS C2, card_C2, ite_eq_left Nat.prime_two, c48,
        show (48 : ℕ) = 2 ^ 4 * 3 by norm_num, val_eq 2 4 3 (by norm_num) (by norm_num)]
    · rw [mult_solvable S hS C3, card_C3, ite_eq_left Nat.prime_three, c48,
        show (48 : ℕ) = 3 ^ 1 * 16 by norm_num, val_eq 3 1 16 Nat.prime_three (by norm_num)]
  have charchain : CharSeries chainGL := by
    refine ⟨fun i => lv_char _, chain_chief.2.1, fun i X hX h => ?_⟩
    obtain ⟨n, rfl⟩ := normal_lv X inferInstance
    have h1 := lv_strictMono.lt_iff_lt.1 (show lv i.succ.rev < lv n from h.1)
    have h2 := lv_strictMono.lt_iff_lt.1 (show lv n < lv i.castSucc.rev from h.2)
    have key : ∀ (i : Fin 4) (n : Fin 5), i.succ.rev < n → ¬ n < i.castSucc.rev := by decide
    exact key i n h1 h2
  refine ⟨⟨lv_strictMono, lv_bot, lv_top, fun N => ⟨normal_lv N, ?_⟩, ?_, ?_, card_lv⟩,
    ⟨chain_chief, fun S hS => series_unique Subgroup.Normal (fun _ => Iff.rfl) S hS.1 hS.2.1
      (no_between S hS), ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨socle, indec⟩,
    ⟨comp_G.1, comp_S.1, comp_data.1, comp_G.2, comps⟩,
    ⟨char_iff_normal, ⟨chainGL, charchain⟩, fun S hS =>
      (series_unique Subgroup.Characteristic char_iff_normal S hS.1 hS.2.1 hS.2.2).1⟩⟩
  · rintro ⟨n, rfl⟩; exact lv_normal n
  · intro g
    have e1 : enc g = q1 ↔ g.val = 1 := by
      rw [← enc_one, enc_inj.eq_iff, Units.ext_iff, Units.val_one]
    have e2 : enc g = 56 ↔ g.val = -1 := by
      have d : 56 ∈ units := by decide +kernel
      have n : (mk _ d).val = -1 := by
        change mat 56 = -1
        decide
      rw [← enc_mk _ d, enc_inj.eq_iff, Units.ext_iff, n]
    exact or_congr e1 e2
  · intro g
    have key : ∀ x y z w : ZMod 3, (x.val * w.val + 2 * (y.val * z.val)) % 3 = 1 ↔
        x * w - y * z = 1 := by decide
    obtain ⟨a, b, c, d⟩ := enc_digits g
    change qd (enc g) = 1 ↔ _
    rw [qd, a, b, c, d, Matrix.det_fin_two]
    exact key _ _ _ _
  · exact rel 3
  · exact rel 2
  · exact rel 1
  · intro g hg
    have : ∀ t ∈ units, inL 2 t → inL 1 (qm t t) := by decide +kernel
    change inL 1 (enc (g * g))
    rw [enc_mul]
    exact this _ (in_units g) hg
  · exact rel 0
  · intro g k
    have : ∀ a ∈ units, ∀ b ∈ units, inL 3 (qm (qm (qm a b) (qi a)) (qi b)) := by decide +kernel
    change inL 3 (enc _)
    rw [comm]
    exact this _ (in_units g) _ (in_units k)
  · intro g k hk
    have : ∀ a ∈ units, ∀ b ∈ units, inL 1 b → inL 0 (qm (qm (qm a b) (qi a)) (qi b)) := by
      decide +kernel
    change inL 0 (enc _)
    rw [comm]
    exact this _ (in_units g) _ (in_units k) hk
  · exact ncen 3 2 55 37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact ncen 2 1 37 21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end Arche.Lessons.Sol.L7.B10
