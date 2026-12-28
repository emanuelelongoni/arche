import Mathlib
import Arche.Lessons.SmallSimple.Alternating
import Arche.Lessons.Catalogue.Sylow.SimpleOfOrder168
import Arche.Lessons.Catalogue.Sylow.OrderPQPresented
import Arche.Lessons.Catalogue.Sylow.OrderPQ
import Arche.Lessons.Catalogue.Sylow.OrderThirty
import Arche.Lessons.Catalogue.Sylow.OrderTwelve
import Arche.Lessons.Catalogue.Sylow.OrderSixtySylowNumbers
import Arche.Lessons.Catalogue.Sylow.SimpleOfOrderSixty
import Arche.Lessons.Permutations.SubgroupOrdersOfSn

/-! Solutions of the exercises on groups of order `60`, `168` and `p q`. -/

set_option autoImplicit false

namespace Arche.Lessons.Sol.L5.C11

open Subgroup Equiv Equiv.Perm MulAction
open scoped Pointwise
open Arche.Lessons.Catalogue.Sylow
open Arche.Lessons.Catalogue.Sylow.SharedS06
open Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared

/-! ### Simple groups of order 168 -/

/-- `x.grp.sylow.order-60-and-168.15.solution`. -/
theorem simple168_sylowThree (G : Type*) [Group G] [IsSimpleGroup G] (hG : Nat.card G = 168) :
    Nat.card (Sylow 3 G) = 28 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have data := SimpleOfOrder168.factorialsAndEightPoints G hG
  obtain ⟨-, -, -, h3, -⟩ := data default
  refine h3.resolve_left fun seven => ?_
  have c3 : ∀ T : Sylow 3 G, Nat.card T = 3 := fun T => by
    simpa using sylowCard (p := 3) (n := 1) (m := 56) (by rw [hG]; rfl) (by decide) T
  have inN : ∀ (P : Sylow 7 G) (T : Sylow 3 G),
      (T : Subgroup G) ≤ normalizer ((P : Subgroup G) : Set G) := by
    intro P T
    obtain ⟨-, ⟨-, cN, -⟩, ⟨nab, -⟩, -⟩ := data P
    have nc : ¬ IsCyclic (normalizer ((P : Subgroup G) : Set G)) := fun h =>
      nab fun g k => (IsCyclic.commGroup.mul_comm g k)
    have c := (counts (G := normalizer ((P : Subgroup G) : Set G)) (p := 3) (q := 7)
      (by decide) (by decide) (by decide) cN nc).2.2.1
    have ex : ∀ H : {H : Subgroup (normalizer ((P : Subgroup G) : Set G)) // Nat.card H = 3},
        ∃ S : Sylow 3 G, (S : Subgroup G) = H.1.map (Subgroup.subtype _) := by
      intro H
      have hc : Nat.card (H.1.map (Subgroup.subtype _)) = 3 ^ 1 := by
        rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective _), H.2, pow_one]
      have pg : IsPGroup 3 (H.1.map (Subgroup.subtype (normalizer ((P : Subgroup G) : Set G)))) :=
        IsPGroup.of_card hc
      obtain ⟨S, hS⟩ := pg.exists_le_sylow
      exact ⟨S, (Subgroup.eq_of_le_of_card_ge hS (by rw [c3 S, hc, pow_one])).symm⟩
    choose f hf using ex
    have inj : Function.Injective f := by
      intro H H' e
      refine Subtype.ext (Subgroup.map_injective (Subgroup.subtype_injective _) ?_)
      rw [← hf, ← hf, e]
    have bij := (Nat.bijective_iff_injective_and_card f).2 ⟨inj, by rw [c, seven]⟩
    obtain ⟨H, hH⟩ := bij.2 T
    rw [← hH, hf]
    exact Subgroup.map_subtype_le _
  let K := (MulAction.toPermHom G (Sylow 7 G)).ker
  have inK : ∀ T : Sylow 3 G, (T : Subgroup G) ≤ K := by
    intro T g hg
    refine MonoidHom.mem_ker.2 (Equiv.ext fun P => ?_)
    exact Sylow.smul_eq_iff_mem_normalizer.2 (inN P T hg)
  have : K.Normal := by infer_instance
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with e | e
  · have h := inK default
    rw [e, le_bot_iff] at h
    have := c3 default
    rw [show ((default : Sylow 3 G) : Subgroup G) = ⊥ from h, Subgroup.card_bot] at this
    omega
  · obtain ⟨-, ⟨-, cN, -⟩, -⟩ := data default
    have top : normalizer (((default : Sylow 7 G) : Subgroup G) : Set G) = ⊤ := by
      refine eq_top_iff.2 fun g _ => Sylow.smul_eq_iff_mem_normalizer.1 ?_
      have : g ∈ K := e ▸ Subgroup.mem_top g
      exact Equiv.ext_iff.1 (MonoidHom.mem_ker.1 this) _
    rw [top, Subgroup.card_top, hG] at cN
    omega

/-! ### Subgroups of order 60 in `A₆` -/

local notation "A5" => alternatingGroup (Fin 5)
local notation "A6" => alternatingGroup (Fin 6)

lemma cardA5 : Nat.card A5 = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; rfl

lemma cardA6 : Nat.card A6 = 360 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; rfl

lemma simpleA6 : IsSimpleGroup A6 :=
  Arche.Lessons.SmallSimple.Alternating.alternating_simple (n := 6) (by omega)

lemma even_of_simple {X : Type*} [Group X] [IsSimpleGroup X] {n : ℕ} (hX : 2 < Nat.card X)
    (f : X →* Perm (Fin n)) (x : X) : sign (f x) = 1 := by
  let s := (sign (α := Fin n)).comp f
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal s.ker with e | e
  · have inj : Function.Injective s := (MonoidHom.ker_eq_bot_iff s).1 e
    have := Nat.card_le_card_of_injective s inj
    rw [show Nat.card ℤˣ = 2 by simp] at this
    omega
  · exact MonoidHom.mem_ker.1 (e ▸ Subgroup.mem_top x : x ∈ s.ker)

/-- Subgroups of order ten in a simple group of order sixty are conjugate. -/
lemma tenConj {X : Type*} [Group X] [IsSimpleGroup X] (hX : Nat.card X = 60)
    (L M : Subgroup X) (hL : Nat.card L = 10) (hM : Nat.card M = 10) :
    ∃ x : X, L.map (MulAut.conj x).toMonoidHom = M := by
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have norm := (OrderSixtySylowNumbers.byReadingOffA5 X hX).2.2.1
  have key : ∀ L : Subgroup X, Nat.card L = 10 →
      ∃ R : Sylow 5 X, L = normalizer ((R : Subgroup X) : Set X) := by
    intro L hL
    have hc := SharedS05.counting (G := L) (q := 5) (k := 1) (m := 2) (by rw [hL]; rfl) (by decide)
    have one : Nat.card (Sylow 5 L) = 1 := by
      obtain ⟨d, m⟩ := hc
      have le := Nat.le_of_dvd (by decide) d
      have pos : 0 < Nat.card (Sylow 5 L) := Nat.card_pos
      have : Nat.card (Sylow 5 L) = 1 ∨ Nat.card (Sylow 5 L) = 2 := by omega
      refine this.resolve_right fun h => ?_
      rw [h] at m
      exact absurd m (by decide)
    let Q : Sylow 5 L := default
    have nQ : (Q : Subgroup L).Normal := normalOfOne one Q
    have cQ : Nat.card Q = 5 := by
      simpa using sylowCard (p := 5) (n := 1) (m := 2) (by rw [hL]; rfl) (by decide) Q
    have hc' : Nat.card ((Q : Subgroup L).map L.subtype) = 5 := by
      rw [Subgroup.card_map_of_injective L.subtype_injective]; exact cQ
    have pg : IsPGroup 5 ((Q : Subgroup L).map L.subtype) :=
      IsPGroup.of_card (n := 1) (by rw [hc', pow_one])
    obtain ⟨R, hR⟩ := pg.exists_le_sylow
    have cR : Nat.card R = 5 := by
      simpa using sylowCard (p := 5) (n := 1) (m := 12) (by rw [hX]; rfl) (by decide) R
    have e : (Q : Subgroup L).map L.subtype = R := Subgroup.eq_of_le_of_card_ge hR (by rw [cR, hc'])
    refine ⟨R, Subgroup.eq_of_le_of_card_ge ?_ (le_of_eq ((norm R).trans hL.symm))⟩
    intro g hg
    have inQ : ∀ h : X, h ∈ (R : Subgroup X) → ∀ k ∈ L, k * h * k⁻¹ ∈ (R : Subgroup X) := by
      intro h hh k hk
      rw [← e] at hh ⊢
      obtain ⟨y, hy, rfl⟩ := hh
      exact ⟨⟨k, hk⟩ * y * ⟨k, hk⟩⁻¹, nQ.conj_mem y hy _, rfl⟩
    refine Subgroup.mem_normalizer_iff.2 fun h => ⟨fun hh => inQ h hh g hg, fun hh => ?_⟩
    have := inQ _ hh g⁻¹ (inv_mem hg)
    simpa [mul_assoc] using this
  obtain ⟨R, rfl⟩ := key L hL
  obtain ⟨S, rfl⟩ := key M hM
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq X R S
  refine ⟨x, ?_⟩
  rw [Subgroup.map_equiv_normalizer_eq]
  subst hx
  rfl

set_option maxRecDepth 100000 in
/-- The stabiliser of a point in `A₆` has order sixty. -/
lemma cardStab (i : Fin 6) : Nat.card (stabilizer A6 i) = 60 := by
  have tr : ∀ a b : Fin 6, ∃ g : Perm (Fin 6), sign g = 1 ∧ g a = b := by decide
  have : IsPretransitive A6 (Fin 6) := ⟨fun a b => by
    obtain ⟨g, hg, h⟩ := tr a b
    exact ⟨⟨g, mem_alternatingGroup.2 hg⟩, h⟩⟩
  have h := index_stabilizer_of_transitive A6 i
  have m := (stabilizer A6 i).card_mul_index
  rw [h, cardA6, Nat.card_fin] at m
  omega

/-- A subgroup of order sixty of `A₆` is isomorphic to `A₅` and is its own normaliser. -/
lemma sixty (J : Subgroup A6) (hJ : Nat.card J = 60) :
    Nonempty (J ≃* A5) ∧ normalizer (J : Set A6) = J := by
  have := simpleA6
  have normEq : normalizer (J : Set A6) = J := by
    refine (Subgroup.eq_of_le_of_card_ge le_normalizer ?_).symm
    have d1 : 60 ∣ Nat.card (normalizer (J : Set A6)) := hJ ▸ Subgroup.card_dvd_of_le le_normalizer
    have d2 : Nat.card (normalizer (J : Set A6)) ∣ 360 := cardA6 ▸ Subgroup.card_subgroup_dvd_card _
    have top : normalizer (J : Set A6) ≠ ⊤ := by
      intro h
      have : J.Normal := Subgroup.normalizer_eq_top_iff.1 h
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal J with e | e
      · rw [e, Subgroup.card_bot] at hJ; omega
      · rw [e, Subgroup.card_top, cardA6] at hJ; omega
    have idx := Arche.Lessons.Permutations.SubgroupOrdersOfSn.smallIndexInAn (n := 6) (by decide) _ top
    have m := (normalizer (J : Set A6)).card_mul_index
    rw [cardA6] at m
    have : Nat.card (normalizer (J : Set A6)) ≤ 60 := by
      have h1 : Nat.card (normalizer (J : Set A6)) * 6 ≤ 360 := m ▸ Nat.mul_le_mul_left _ idx
      omega
    omega
  refine ⟨?_, normEq⟩
  have : Finite (A6 ⧸ J) := inferInstance
  have idx : J.index = 6 := by
    have m := J.card_mul_index
    rw [hJ, cardA6] at m; omega
  have e : A6 ⧸ J ≃ Fin 6 := Finite.equivFinOfCardEq (by rw [← Subgroup.index_eq_card, idx])
  obtain ⟨e, he⟩ : ∃ e : A6 ⧸ J ≃ Fin 6, e (QuotientGroup.mk 1) = 5 :=
    ⟨e.trans (swap (e (QuotientGroup.mk 1)) 5), by simp⟩
  let f : A6 →* Perm (Fin 6) := e.permCongrHom.toMonoidHom.comp (toPermHom A6 (A6 ⧸ J))
  have fap : ∀ (g : A6) (x : A6 ⧸ J), f g (e x) = e (g • x) := fun g x => by
    simp [f, Equiv.permCongrHom, Equiv.permCongr_apply]
  have ev : ∀ g, sign (f g) = 1 := even_of_simple (by rw [cardA6]; omega) f
  let f' : A6 →* A6 := f.codRestrict _ fun g => mem_alternatingGroup.2 (ev g)
  have inj : Function.Injective f' := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f'.ker with h | h
    · exact h
    exfalso
    have : J = ⊤ := by
      refine eq_top_iff.2 fun g _ => ?_
      have k : f' g = 1 := MonoidHom.mem_ker.1 (h ▸ Subgroup.mem_top g)
      have k' : f g = 1 := congrArg Subtype.val k
      have := fap g (QuotientGroup.mk 1)
      rw [k', Perm.one_apply] at this
      have t := e.injective this
      have t' : ((1 : A6) : A6 ⧸ J) = ((g * 1 : A6) : A6 ⧸ J) := t
      rw [QuotientGroup.eq] at t'
      simpa using t'
    rw [this, Subgroup.card_top, cardA6] at hJ; omega
  have img : J.map f' = stabilizer A6 (5 : Fin 6) := by
    refine Subgroup.eq_of_le_of_card_ge ?_ (by
      rw [cardStab, Subgroup.card_map_of_injective inj, hJ])
    rintro _ ⟨g, hg, rfl⟩
    show f g 5 = 5
    rw [← he, fap]
    congr 1
    show ((g * 1 : A6) : A6 ⧸ J) = ((1 : A6) : A6 ⧸ J)
    rw [QuotientGroup.eq]
    simpa using hg
  have st : (alternatingGroup.ofSubtype (Finset.univ.erase (5 : Fin 6))).range
      = stabilizer A6 (5 : Fin 6) := by
    ext x
    rw [SimpleOfOrderSixty.mem_five]
    rfl
  have c5 : Nonempty (alternatingGroup (Finset.univ.erase (5 : Fin 6)) ≃* A5) := by
    have eq : (Finset.univ.erase (5 : Fin 6) : Finset (Fin 6)) ≃ Fin 5 :=
      Fintype.equivFinOfCardEq (by simp)
    exact ⟨eq.altCongrHom⟩
  obtain ⟨c5⟩ := c5
  have oi : Function.Injective (alternatingGroup.ofSubtype (Finset.univ.erase (5 : Fin 6))) := by
    intro a b h
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Perm.ofSubtype_injective h')
  exact ⟨(J.equivMapOfInjective f' inj).trans <| (MulEquiv.subgroupCongr (img.trans st.symm)).trans <|
    (MonoidHom.ofInjective oi).symm.trans c5⟩

/-- A subgroup of order sixty of `A₆` has six conjugates. -/
lemma sixConj (J : Subgroup A6) (hJ : Nat.card J = 60) :
    (Set.range fun g : A6 => J.map (MulAut.conj g).toMonoidHom).ncard = 6 := by
  let : MulAction A6 (Subgroup A6) := MulAction.compHom _ (MulAut.conj : A6 →* MulAut A6)
  have st : stabilizer A6 J = normalizer (J : Set A6) := by
    ext g
    have : g ∈ stabilizer A6 J ↔ J.map (MulAut.conj g).toMonoidHom = J := Iff.rfl
    rw [this]
    constructor
    · intro h
      refine Subgroup.mem_normalizer_iff.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · have m : (MulAut.conj g) x ∈ J.map (MulAut.conj g).toMonoidHom := ⟨x, hx, rfl⟩
        rwa [h] at m
      · have m : g * x * g⁻¹ ∈ J.map (MulAut.conj g).toMonoidHom := by rw [h]; exact hx
        obtain ⟨y, hy, e⟩ := m
        have : y = x := (MulAut.conj g).injective e
        exact this ▸ hy
    · intro h
      rw [Subgroup.map_equiv_eq_comap_symm']
      ext x
      rw [Subgroup.mem_comap]
      have := Subgroup.mem_normalizer_iff.1 h ((MulAut.conj g).symm x)
      rw [show g * (MulAut.conj g).symm x * g⁻¹ = x by
        simp [MulAut.conj_symm_apply, mul_assoc]] at this
      exact this
  have h := MulAction.index_stabilizer A6 J
  rw [st, (sixty J hJ).2] at h
  have m := J.card_mul_index
  rw [hJ, cardA6] at m
  change (orbit A6 J).ncard = 6
  omega

set_option maxRecDepth 100000 in
/-- `x.grp.sylow.order-60-and-168.16.solution`. -/
theorem sixtyInA6 : Nonempty (Sylow 5 A5 ≃ Fin 6) ∧ ∀ e : Sylow 5 A5 ≃ Fin 6,
    ∃ K : Subgroup A6,
      (∀ g : A6, g ∈ K ↔ ∃ a : A5, ∀ P : Sylow 5 A5, (g : Perm (Fin 6)) (e P) = e (a • P)) ∧
      (∀ g : A6, K.map (MulAut.conj g).toMonoidHom ≠ stabilizer A6 (5 : Fin 6)) ∧
      (∀ J : Subgroup A6, Nat.card J = 60 →
        Nonempty (J ≃* A5) ∧ normalizer (J : Set A6) = J) ∧
      12 ≤ {J : Subgroup A6 | Nat.card J = 60}.ncard ∧
      {J : Subgroup A6 | Nat.card J = 60}.ncard = 12 ∧
      {J : Subgroup A6 | Nat.card J = 60} = (Set.range fun i : Fin 6 => stabilizer A6 i) ∪
        (Set.range fun g : A6 => K.map (MulAut.conj g).toMonoidHom) ∧
      (Set.range fun i : Fin 6 => stabilizer A6 i).ncard = 6 ∧
      (Set.range fun g : A6 => K.map (MulAut.conj g).toMonoidHom).ncard = 6 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨?_, fun e => ?_⟩
  · have : IsSimpleGroup A5 := Arche.Lessons.SmallSimple.Alternating.alternating_simple (n := 5) (by omega)
    exact ⟨Finite.equivFinOfCardEq
      (Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Shared.six cardA5)⟩
  have := simpleA6
  have : IsSimpleGroup A5 := Arche.Lessons.SmallSimple.Alternating.alternating_simple (n := 5) (by omega)
  let Φ : Perm (Fin 5) →* Perm (Fin 6) := e.permCongrHom.toMonoidHom.comp
    ((toPermHom (MulAut A5) (Sylow 5 A5)).comp (MulAut.conjNormal (H := A5)))
  have Φap : ∀ (s : Perm (Fin 5)) (P : Sylow 5 A5),
      Φ s (e P) = e (MulAut.conjNormal (H := A5) s • P) := fun s P => by
    simp [Φ, Equiv.permCongrHom, Equiv.permCongr_apply]
  have Φa : ∀ (a : A5) (P : Sylow 5 A5), Φ a.1 (e P) = e (a • P) := by
    intro a P
    have h : MulAut.conjNormal (H := A5) (a : Perm (Fin 5)) = MulAut.conj a := by
      ext x : 1
      exact Subtype.ext (by simp [MulAut.conjNormal_apply])
    rw [Φap, h]
    rfl
  let f : A5 →* Perm (Fin 6) := Φ.comp (Subgroup.subtype A5)
  have tr : ∀ i j : Fin 6, ∃ a : A5, f a i = j := by
    intro i j
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A5 (e.symm i) (e.symm j)
    refine ⟨a, ?_⟩
    have h := Φa a (e.symm i)
    rw [ha, e.apply_symm_apply, e.apply_symm_apply] at h
    exact h
  have finj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with h | h
    · exact h
    exfalso
    obtain ⟨a, ha⟩ := tr 0 1
    have k : f a = 1 := MonoidHom.mem_ker.1 (h ▸ Subgroup.mem_top a)
    rw [k] at ha
    exact absurd ha (by decide)
  have ev : ∀ a, sign (f a) = 1 := even_of_simple (by rw [cardA5]; omega) f
  let f' : A5 →* A6 := f.codRestrict _ fun a => mem_alternatingGroup.2 (ev a)
  have f'inj : Function.Injective f' := fun a b h => finj (congrArg Subtype.val h)
  let K : Subgroup A6 := f'.range
  have cK : Nat.card K = 60 := by
    rw [← cardA5]; exact (Nat.card_congr (MonoidHom.ofInjective f'inj).toEquiv).symm
  have eK : K ≃* A5 := (MonoidHom.ofInjective f'inj).symm
  have Kmem : ∀ g : A6, g ∈ K ↔
      ∃ a : A5, ∀ P : Sylow 5 A5, (g : Perm (Fin 6)) (e P) = e (a • P) := by
    intro g
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, Φa a⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, Subtype.ext (Equiv.ext fun i => ?_)⟩
      have h1 := ha (e.symm i)
      have h2 := Φa a (e.symm i)
      rw [e.apply_symm_apply] at h1 h2
      exact h2.trans h1.symm
  have notconj : ∀ g : A6, K.map (MulAut.conj g).toMonoidHom ≠ stabilizer A6 (5 : Fin 6) := by
    intro g h
    let i : Fin 6 := (g⁻¹ : A6) • (5 : Fin 6)
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨a, ha⟩ := tr i j
    have m : MulAut.conj g (f' a) ∈ stabilizer A6 (5 : Fin 6) := h ▸ ⟨f' a, ⟨a, rfl⟩, rfl⟩
    have m' : (g * f' a * g⁻¹) • (5 : Fin 6) = 5 := m
    rw [mul_smul, mul_smul] at m'
    have : (f' a) • i = i := by
      have := congrArg (fun x => (g⁻¹ : A6) • x) m'
      simpa [i] using this
    have : f a i = i := this
    exact hj (ha.symm.trans this)
  have inClass : ∀ J : Subgroup A6, Nat.card J = 60 →
      (∃ g : A6, (stabilizer A6 (5 : Fin 6)).map (MulAut.conj g).toMonoidHom = J) ∨
      (∃ g : A6, K.map (MulAut.conj g).toMonoidHom = J) := by
    intro J hJ
    obtain ⟨⟨eJ⟩, -⟩ := sixty J hJ
    have : IsSimpleGroup J := eJ.isSimpleGroup
    have noSmall := (OrderSixtySylowNumbers.byReadingOffA5 J hJ).1
    have conjStab : ∀ i : Fin 6, J ≤ stabilizer A6 i →
        ∃ g : A6, (stabilizer A6 (5 : Fin 6)).map (MulAut.conj g).toMonoidHom = J := by
      intro i hi
      have J_eq : J = stabilizer A6 i := Subgroup.eq_of_le_of_card_ge hi (by rw [cardStab, hJ])
      have tr6 : ∀ a b : Fin 6, ∃ g : Perm (Fin 6), sign g = 1 ∧ g a = b := by decide
      obtain ⟨g, hg, h⟩ := tr6 5 i
      let g' : A6 := ⟨g, mem_alternatingGroup.2 hg⟩
      refine ⟨g', Subgroup.eq_of_le_of_card_ge ?_ (by
        rw [Subgroup.card_map_of_injective (MulAut.conj g').injective, cardStab, hJ])⟩
      rw [J_eq]
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x • (5 : Fin 6) = 5 := hx
      have hg' : g' • (5 : Fin 6) = i := h
      show (g' * x * g'⁻¹) • i = i
      rw [mul_smul, mul_smul, ← hg', inv_smul_smul, hx']
    have orb : ∀ x : Fin 6, Nat.card (orbit J x) = 1 ∨ Nat.card (orbit J x) = 5 ∨
        Nat.card (orbit J x) = 6 := by
      intro x
      have h := MulAction.index_stabilizer J x
      rw [← Nat.card_coe_set_eq] at h
      have le : Nat.card (orbit J x) ≤ 6 := by
        have := Nat.card_le_card_of_injective (Subtype.val : orbit J x → Fin 6)
          Subtype.val_injective
        simpa using this
      have : Nonempty (orbit J x) := ⟨⟨x, mem_orbit_self x⟩⟩
      have pos : 0 < Nat.card (orbit J x) := Nat.card_pos
      have := noSmall (stabilizer J x)
      omega
    have fixed_of_one : ∀ x : Fin 6, Nat.card (orbit J x) ≤ 1 → J ≤ stabilizer A6 x := by
      intro x hx j hj
      have : Subsingleton (orbit J x) := (Finite.card_le_one_iff_subsingleton.1 hx)
      have : (⟨(⟨j, hj⟩ : J) • x, mem_orbit x _⟩ : orbit J x) = ⟨x, mem_orbit_self x⟩ :=
        Subsingleton.elim _ _
      exact congrArg Subtype.val this
    have split : (∃ i : Fin 6, J ≤ stabilizer A6 i) ∨ IsPretransitive J (Fin 6) := by
      by_cases h6 : ∃ x : Fin 6, Nat.card (orbit J x) = 6
      · obtain ⟨x, hx⟩ := h6
        refine .inr ?_
        have : orbit J x = Set.univ := by
          refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
          rw [Set.ncard_univ, Nat.card_fin, ← Nat.card_coe_set_eq, hx]
        refine (MulAction.isPretransitive_iff_orbit_eq_univ x).2 this
      left
      by_cases h5 : ∃ x : Fin 6, Nat.card (orbit J x) = 5
      · obtain ⟨x, hx⟩ := h5
        have c : (orbit J x)ᶜ.ncard = 1 := by
          have := Set.ncard_add_ncard_compl (orbit J x)
          rw [← Nat.card_coe_set_eq (orbit J x), hx, Nat.card_fin] at this
          omega
        obtain ⟨y, hy⟩ := Set.ncard_eq_one.1 c
        have ym : y ∈ (orbit J x)ᶜ := hy ▸ rfl
        refine ⟨y, fixed_of_one y ?_⟩
        have sub : orbit J y ⊆ (orbit J x)ᶜ := by
          intro z hz hz'
          have a := orbit_eq_iff.2 hz
          have b := orbit_eq_iff.2 hz'
          exact ym (orbit_eq_iff.1 (a.symm.trans b))
        have := Set.ncard_le_ncard sub (Set.toFinite _)
        rw [c, ← Nat.card_coe_set_eq] at this
        exact this
      refine ⟨0, fixed_of_one 0 ?_⟩
      rcases orb 0 with h | h | h
      · omega
      · exact absurd ⟨0, h⟩ h5
      · exact absurd ⟨0, h⟩ h6
    rcases split with ⟨i, hi⟩ | trans
    · exact .inl (conjStab i hi)
    right
    have : IsPretransitive K (Fin 6) := ⟨fun i j => by
      obtain ⟨a, ha⟩ := tr i j
      exact ⟨⟨f' a, a, rfl⟩, ha⟩⟩
    have : IsSimpleGroup K := eK.isSimpleGroup
    have stab10 : ∀ (H : Subgroup A6) [IsPretransitive H (Fin 6)], Nat.card H = 60 →
        Nat.card (stabilizer H (0 : Fin 6)) = 10 := by
      intro H _ hH
      have h := index_stabilizer_of_transitive H (0 : Fin 6)
      have m := (stabilizer H (0 : Fin 6)).card_mul_index
      rw [h, hH, Nat.card_fin] at m
      omega
    let θ : J ≃* K := eJ.trans eK.symm
    have cmap : Nat.card ((stabilizer J (0 : Fin 6)).map θ.toMonoidHom) = 10 := by
      rw [Subgroup.card_map_of_injective θ.injective, stab10 J hJ]
    obtain ⟨k, hk⟩ := tenConj (X := K) cK _ _ cmap (stab10 K cK)
    let θ' : J ≃* K := θ.trans (MulAut.conj k)
    have stabIff : ∀ j : J, j • (0 : Fin 6) = 0 ↔ θ' j • (0 : Fin 6) = 0 := by
      intro j
      have : θ' j ∈ stabilizer K (0 : Fin 6) ↔ j ∈ stabilizer J (0 : Fin 6) := by
        rw [← hk, Subgroup.map_map,
          show (MulAut.conj k).toMonoidHom.comp θ.toMonoidHom = θ'.toMonoidHom from rfl]
        exact Subgroup.mem_map_iff_mem θ'.injective
      exact this.symm
    choose c hc using fun x : Fin 6 => MulAction.exists_smul_eq J (0 : Fin 6) x
    have main : ∀ j j' : J, j • (0 : Fin 6) = j' • (0 : Fin 6) ↔
        θ' j • (0 : Fin 6) = θ' j' • (0 : Fin 6) := by
      intro j j'
      rw [eq_comm, ← inv_smul_eq_iff, ← mul_smul, stabIff, map_mul, map_inv, mul_smul,
        inv_smul_eq_iff, eq_comm]
    let σf : Fin 6 → Fin 6 := fun x => θ' (c x) • (0 : Fin 6)
    have σinj : Function.Injective σf := by
      intro x y h
      have := (main (c x) (c y)).2 h
      rwa [hc, hc] at this
    let σ : Perm (Fin 6) := Equiv.ofBijective σf (Finite.injective_iff_bijective.1 σinj)
    have comm : ∀ (j : J) (x : Fin 6), σ (j • x) = θ' j • σ x := by
      intro j x
      show θ' (c (j • x)) • (0 : Fin 6) = θ' j • θ' (c x) • (0 : Fin 6)
      rw [← mul_smul, ← map_mul]
      exact (main _ _).1 (by rw [hc, mul_smul, hc])
    have even : ∃ ρ : Perm (Fin 6), sign ρ = 1 ∧ ∀ j : J, ∃ y : K,
        ρ * ((j : A6) : Perm (Fin 6)) * ρ⁻¹ = ((y : A6) : Perm (Fin 6)) := by
      have σconj : ∀ j : J, σ * ((j : A6) : Perm (Fin 6)) * σ⁻¹ = ((θ' j : A6) : Perm (Fin 6)) := by
        intro j
        rw [mul_inv_eq_iff_eq_mul]
        exact Equiv.ext fun x => comm j x
      rcases Int.units_eq_one_or (sign σ) with h | h
      · exact ⟨σ, h, fun j => ⟨θ' j, σconj j⟩⟩
      let t : Perm (Fin 5) := swap 0 1
      have Φinj : Function.Injective Φ := by
        rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
        intro s hs
        have comm5 : ∀ a : Perm (Fin 5), sign a = 1 → Commute s a := by
          intro a ha
          have am : a ∈ A5 := mem_alternatingGroup.2 ha
          have m : s * a * s⁻¹ * a⁻¹ ∈ Φ.ker := by
            have n : a * s⁻¹ * a⁻¹ ∈ Φ.ker :=
              (MonoidHom.normal_ker Φ).conj_mem _ (inv_mem hs) a
            have := mul_mem hs n
            simpa [mul_assoc] using this
          have m2 : s * a * s⁻¹ * a⁻¹ ∈ A5 := by
            have : s * a * s⁻¹ ∈ A5 := (alternatingGroup.normal (α := Fin 5)).conj_mem a am s
            exact mul_mem this (inv_mem am)
          have z : (⟨_, m2⟩ : A5) = 1 := finj (by
            rw [map_one]; exact MonoidHom.mem_ker.1 m)
          have z' : s * a * s⁻¹ * a⁻¹ = 1 := congrArg Subtype.val z
          rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at z'
          exact z'
        have triv : ∀ s : Perm (Fin 5), Commute s (c[0, 1, 2]) → Commute s (c[0, 1, 2, 3, 4]) →
            s = 1 := by
          unfold Commute SemiconjBy
          decide
        exact Subgroup.mem_bot.2 (triv s (comm5 _ (by decide)) (comm5 _ (by decide)))
      have odd : sign (Φ t) = -1 := by
        refine (Int.units_eq_one_or (sign (Φ t))).resolve_left fun ht => ?_
        have all : ∀ s, Φ s ∈ A6 := by
          intro s
          rcases Int.units_eq_one_or (sign s) with hs | hs
          · exact mem_alternatingGroup.2 (ev ⟨s, mem_alternatingGroup.2 hs⟩)
          have tt : sign (t * s) = 1 := by
            rw [Perm.sign_mul, hs, show sign t = -1 by decide]; rfl
          have m : sign (Φ (t * s)) = 1 := ev ⟨t * s, mem_alternatingGroup.2 tt⟩
          rw [map_mul, Perm.sign_mul, ht, one_mul] at m
          exact mem_alternatingGroup.2 m
        let g : Perm (Fin 5) →* A6 := Φ.codRestrict _ all
        have gi : Function.Injective g := fun a b h => Φinj (congrArg Subtype.val h)
        have cr : Nat.card g.range = 120 := by
          rw [← Nat.card_congr (MonoidHom.ofInjective gi).toEquiv, Nat.card_perm, Nat.card_fin]
          rfl
        have ne : g.range ≠ ⊤ := by
          intro h
          rw [h, Subgroup.card_top, cardA6] at cr; omega
        have idx := Arche.Lessons.Permutations.SubgroupOrdersOfSn.smallIndexInAn (n := 6)
          (by decide) _ ne
        have m := g.range.card_mul_index
        rw [cr, cardA6] at m
        omega
      refine ⟨Φ t * σ, by rw [Perm.sign_mul, odd, h]; rfl, fun j => ?_⟩
      obtain ⟨a, ha⟩ : ∃ a : A5, f' a = (θ' j : A6) := (θ' j).2
      have av : f a = ((θ' j : A6) : Perm (Fin 6)) := congrArg Subtype.val ha
      have nm : t * a.1 * t⁻¹ ∈ A5 := (alternatingGroup.normal (α := Fin 5)).conj_mem a.1 a.2 t
      refine ⟨⟨f' ⟨_, nm⟩, _, rfl⟩, ?_⟩
      show Φ t * σ * _ * (Φ t * σ)⁻¹ = Φ (t * a.1 * t⁻¹)
      have av' : Φ a.1 = ((θ' j : A6) : Perm (Fin 6)) := av
      rw [map_mul, map_mul, map_inv, av', ← σconj j, mul_inv_rev]
      simp only [mul_assoc]
    obtain ⟨ρ, hρ, hconj⟩ := even
    let g : A6 := ⟨ρ, mem_alternatingGroup.2 hρ⟩
    have le : J.map (MulAut.conj g).toMonoidHom ≤ K := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := hconj ⟨x, hx⟩
      have : MulAut.conj g x = (y : A6) := Subtype.ext hy
      exact this ▸ y.2
    have eq : J.map (MulAut.conj g).toMonoidHom = K := Subgroup.eq_of_le_of_card_ge le (by
      rw [Subgroup.card_map_of_injective (MulAut.conj g).injective, hJ, cK])
    refine ⟨g⁻¹, ?_⟩
    rw [← eq, Subgroup.map_map]
    have : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id _ := by
      ext x : 1
      simp [mul_assoc]
    rw [this, Subgroup.map_id]
  have cH := cardStab (5 : Fin 6)
  let OH := Set.range fun g : A6 => (stabilizer A6 (5 : Fin 6)).map (MulAut.conj g).toMonoidHom
  let OK := Set.range fun g : A6 => K.map (MulAut.conj g).toMonoidHom
  have set : {J : Subgroup A6 | Nat.card J = 60} = OH ∪ OK := by
    ext J
    constructor
    · exact inClass J
    · rintro (⟨g, rfl⟩ | ⟨g, rfl⟩)
      · show Nat.card (Subgroup.map _ _) = 60
        rw [Subgroup.card_map_of_injective (MulAut.conj g).injective, cH]
      · show Nat.card (Subgroup.map _ _) = 60
        rw [Subgroup.card_map_of_injective (MulAut.conj g).injective, cK]
  have disj : Disjoint OH OK := by
    rw [Set.disjoint_left]
    rintro J ⟨g, rfl⟩ ⟨h, hh⟩
    apply notconj (g⁻¹ * h)
    have := congrArg (Subgroup.map (MulAut.conj g⁻¹).toMonoidHom) hh
    simp only [Subgroup.map_map] at this
    have a : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj h).toMonoidHom
        = (MulAut.conj (g⁻¹ * h)).toMonoidHom := by
      ext x : 1; simp [mul_assoc]
    have b : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id _ := by
      ext x : 1; simp [mul_assoc]
    rw [a, b, Subgroup.map_id] at this
    exact this
  have twelve : {J : Subgroup A6 | Nat.card J = 60}.ncard = 12 := by
    rw [set, Set.ncard_union_eq disj (Set.toFinite _) (Set.toFinite _), sixConj _ cH, sixConj _ cK]
  have OHst : OH = Set.range fun i : Fin 6 => stabilizer A6 i := by
    have tr6 : ∀ a b : Fin 6, ∃ g : Perm (Fin 6), sign g = 1 ∧ g a = b := by decide
    have key : ∀ g : A6, (stabilizer A6 (5 : Fin 6)).map (MulAut.conj g).toMonoidHom
        = stabilizer A6 (g • (5 : Fin 6)) := fun g =>
      (stabilizer_smul_eq_stabilizer_map_conj g (5 : Fin 6)).symm
    ext J
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g • (5 : Fin 6), (key g).symm⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨g, hg, h⟩ := tr6 5 i
      refine ⟨⟨g, mem_alternatingGroup.2 hg⟩, ?_⟩
      exact (key _).trans (congrArg (stabilizer A6) h)
  refine ⟨K, Kmem, notconj, sixty, by omega, twelve, ?_, ?_, sixConj _ cK⟩
  · rw [← OHst]; exact set
  · rw [← OHst]; exact sixConj _ cH

/-! ### A simple group of order 60 on the cosets of a subgroup of order 12 -/

/-- `x.grp.sylow.order-60-and-168.17.solution`. -/
theorem cosetsOfTwelve (G : Type*) [Group G] [IsSimpleGroup G] (hG : Nat.card G = 60)
    (H : Subgroup G) (hH : Nat.card H = 12) [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] :
    Nat.card (G ⧸ H) = 5 ∧ (toPermHom G (G ⧸ H)).ker = ⊥ ∧
      (toPermHom G (G ⧸ H)).range = alternatingGroup (G ⧸ H) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have idx : H.index = 5 := by
    have m := H.card_mul_index
    rw [hH, hG] at m; omega
  have c5 : Nat.card (G ⧸ H) = 5 := by rw [← Subgroup.index_eq_card, idx]
  have inj := cosetsFaithful H (by omega)
  refine ⟨c5, (MonoidHom.ker_eq_bot_iff _).2 inj, ?_⟩
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rintro _ ⟨g, rfl⟩
    exact cosetsEven (by omega) H g
  · have : Nontrivial (G ⧸ H) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    have cr : Nat.card (toPermHom G (G ⧸ H)).range = 60 := by
      rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, hG]
    rw [cr, nat_card_alternatingGroup, c5]
    decide

/-! ### The normaliser of a Sylow 5-subgroup when there are six -/

/-- `x.grp.sylow.order-60-and-168.18.solution`. -/
theorem sixtySixSylow (G : Type*) [Group G] (hG : Nat.card G = 60)
    (h6 : Nat.card (Sylow 5 G) = 6) (P : Sylow 5 G) :
    Nat.card (normalizer ((P : Subgroup G) : Set G)) = 10 ∧
    (∀ L : Subgroup G, Nat.card L = 3 ∨ Nat.card L = 4 ∨ Nat.card L = 6 →
      ¬ (P : Subgroup G) ≤ normalizer (L : Set G)) ∧
    (∀ N : Subgroup G, N.Normal →
      Nat.card N ≠ 3 ∧ Nat.card N ≠ 4 ∧ Nat.card N ≠ 6 ∧ Nat.card N ≠ 12) ∧
    (∀ N : Subgroup G, N.Normal → Nat.card N = 2 →
      Nat.card ((P : Subgroup G) ⊔ N : Subgroup G) = 10 ∧
        (P : Subgroup G) ⊔ N ≤ normalizer ((P : Subgroup G) : Set G)) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have cP : Nat.card (P : Subgroup G) = 5 := by
    simpa using sylowCard (p := 5) (n := 1) (m := 12) (by rw [hG]; rfl) (by decide) P
  have cN : Nat.card (normalizer ((P : Subgroup G) : Set G)) = 10 := by
    have h := normaliserCard (p := 5) P
    rw [h6, hG] at h
    exact Nat.eq_of_mul_eq_mul_left (show 0 < 6 by omega) h
  have prod : ∀ L : Subgroup G, (Nat.card L).Coprime 5 →
      (P : Subgroup G) ≤ normalizer (L : Set G) →
      Nat.card ((P : Subgroup G) ⊔ L : Subgroup G) = 5 * Nat.card L := by
    intro L co hn
    set M : Subgroup G := (P : Subgroup G) ⊔ L with hM
    have PM : (P : Subgroup G) ≤ M := le_sup_left
    have LM : L ≤ M := le_sup_right
    have nL : (L.subgroupOf M).Normal :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer LM).2 (sup_le hn le_normalizer)
    have cP' : Nat.card ((P : Subgroup G).subgroupOf M) = 5 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe PM).toEquiv, cP]
    have cL' : Nat.card (L.subgroupOf M) = Nat.card L :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe LM).toEquiv
    have top : (P : Subgroup G).subgroupOf M ⊔ L.subgroupOf M = ⊤ := by
      rw [← Subgroup.subgroupOf_sup PM LM, ← hM, Subgroup.subgroupOf_self]
    have dis : Disjoint ((P : Subgroup G).subgroupOf M) (L.subgroupOf M) := by
      rw [disjoint_iff, ← Subgroup.card_eq_one]
      refine Nat.eq_one_of_dvd_coprimes co.symm ?_ ?_
      · have h := Subgroup.card_dvd_of_le (inf_le_left : (P : Subgroup G).subgroupOf M ⊓ L.subgroupOf M ≤ _)
        rwa [cP'] at h
      · have h := Subgroup.card_dvd_of_le (inf_le_right : (P : Subgroup G).subgroupOf M ⊓ L.subgroupOf M ≤ _)
        rwa [cL'] at h
    have comp : Subgroup.IsComplement' ((P : Subgroup G).subgroupOf M) (L.subgroupOf M) := by
      refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ dis ?_
      rw [← Subgroup.mul_normal, top, Subgroup.coe_top]
    have := comp.card_mul_card
    rw [cP', cL'] at this
    exact this.symm
  have noNorm : ∀ L : Subgroup G, Nat.card L = 3 ∨ Nat.card L = 4 ∨ Nat.card L = 6 →
      ¬ (P : Subgroup G) ≤ normalizer (L : Set G) := by
    intro L hL hn
    have co : (Nat.card L).Coprime 5 := by rcases hL with h | h | h <;> rw [h] <;> decide
    have cM := prod L co hn
    set M : Subgroup G := (P : Subgroup G) ⊔ L with hM
    have PM : (P : Subgroup G) ≤ M := le_sup_left
    have one : Nat.card (Sylow 5 M) = 1 := by
      have pos : 0 < Nat.card (Sylow 5 M) := Nat.card_pos
      have c := SharedS05.counting (G := M) (q := 5) (k := 1) (m := Nat.card L)
        (by rw [cM, pow_one, Nat.mul_comm]) (by rcases hL with h | h | h <;> rw [h] <;> decide)
      obtain ⟨d, m⟩ := c
      have le := Nat.le_of_dvd (by omega) d
      unfold Nat.ModEq at m
      rcases hL with h | h | h
      · omega
      · omega
      · rw [h] at cM d le
        have : Nat.card (Sylow 5 M) = 1 ∨ Nat.card (Sylow 5 M) = 6 := by omega
        refine this.resolve_right fun _ => ?_
        have s := (OrderThirty.byParity M (by rw [cM])).2.1
        omega
    have cP' : Nat.card ((P : Subgroup G).subgroupOf M) = 5 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe PM).toEquiv, cP]
    have pg : IsPGroup 5 ((P : Subgroup G).subgroupOf M) :=
      IsPGroup.of_card (n := 1) (by rw [cP', pow_one])
    obtain ⟨R, hR⟩ := pg.exists_le_sylow
    have cR : Nat.card (R : Subgroup M) = 5 := by
      simpa using sylowCard (p := 5) (n := 1) (m := Nat.card L)
        (show Nat.card M = 5 ^ 1 * Nat.card L by rw [cM, pow_one])
        (by rcases hL with h | h | h <;> rw [h] <;> decide) R
    have nR := normalOfOne one R
    rw [← Subgroup.eq_of_le_of_card_ge hR (by rw [cR, cP'])] at nR
    have le : M ≤ normalizer ((P : Subgroup G) : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer PM).1 nR
    have := Subgroup.card_le_of_le le
    rw [cM, cN] at this
    omega
  refine ⟨cN, noNorm, fun N hN => ?_, fun N hN h2 => ?_⟩
  · have nrm : ∀ K : Subgroup G, K.Normal → (P : Subgroup G) ≤ normalizer (K : Set G) :=
      fun K hK => by rw [Subgroup.normalizer_eq_top_iff.2 hK]; exact le_top
    have small : ∀ K : Subgroup G, K.Normal →
        Nat.card K = 3 ∨ Nat.card K = 4 ∨ Nat.card K = 6 → False :=
      fun K hK h => noNorm K h (nrm K hK)
    refine ⟨fun h => small N hN (.inl h), fun h => small N hN (.inr (.inl h)),
      fun h => small N hN (.inr (.inr h)), fun h12 => ?_⟩
    have three : ∀ (r k : ℕ) [Fact r.Prime], Nat.card (Sylow r N) = 1 →
        (∀ S : Sylow r N, Nat.card S = k) → k = 3 ∨ k = 4 → False := by
      intro r k _ one ck hk
      let S : Sylow r N := default
      have nS : (S : Subgroup N).Normal := normalOfOne one S
      have : (S : Subgroup N).Characteristic := Sylow.characteristic_of_normal S nS
      have nm : ((S : Subgroup N).map N.subtype).Normal := inferInstance
      have cm : Nat.card ((S : Subgroup N).map N.subtype) = k := by
        rw [Subgroup.card_map_of_injective N.subtype_injective]; exact ck S
      exact small _ nm (by omega)
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    rcases (OrderTwelve.byCosets N h12).1 with one | one
    · exact three 2 4 one (fun S => by
        simpa using sylowCard (p := 2) (n := 2) (m := 3) (by rw [h12]; rfl) (by decide) S) (.inr rfl)
    · exact three 3 3 one (fun S => by
        simpa using sylowCard (p := 3) (n := 1) (m := 4) (by rw [h12]; rfl) (by decide) S) (.inl rfl)
  · have hn : (P : Subgroup G) ≤ normalizer (N : Set G) := by
      rw [Subgroup.normalizer_eq_top_iff.2 hN]; exact le_top
    have cM := prod N (by rw [h2]; decide) hn
    rw [h2] at cM
    refine ⟨cM, ?_⟩
    have PM : (P : Subgroup G) ≤ (P : Subgroup G) ⊔ N := le_sup_left
    refine (Subgroup.normal_subgroupOf_iff_le_normalizer PM).1 ?_
    have idx : ((P : Subgroup G).subgroupOf ((P : Subgroup G) ⊔ N)).index = 2 := by
      have m := ((P : Subgroup G).subgroupOf ((P : Subgroup G) ⊔ N)).card_mul_index
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe PM).toEquiv, cP, cM] at m
      omega
    exact Subgroup.normal_of_index_eq_two idx

/-! ### Groups of order `p q` -/

/-- Up to isomorphism there is exactly one group of order `n`. -/
def OneGroup.{u} (n : ℕ) : Prop :=
  Nat.card (C n) = n ∧ ∀ (G : Type u) [Group G], Nat.card G = n → Nonempty (G ≃* C n)

/-- Up to isomorphism there are exactly two groups of order `n`. -/
def TwoGroups.{u} (n : ℕ) : Prop :=
  Nat.card (C n) = n ∧ ∃ (N : Type) (_ : Group N), Nat.card N = n ∧ IsEmpty (C n ≃* N) ∧
    ∀ (G : Type u) [Group G], Nat.card G = n → Nonempty (G ≃* C n) ∨ Nonempty (G ≃* N)

lemma one_of.{u} (p q n : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hd : ¬ p ∣ q - 1)
    (hn : p * q = n) : OneGroup.{u} n := by
  have := Fact.mk hq
  obtain ⟨h0, h1, -⟩ := OrderPQPresented.classification.{u} (q := q) hp hpq
  subst hn
  exact ⟨h0.1, fun G _ hG => (h1 hd G hG).2⟩

lemma two_of.{u} (p q n : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hd : p ∣ q - 1)
    (hn : p * q = n) : TwoGroups.{u} n := by
  have := Fact.mk hq
  obtain ⟨h0, -, h2⟩ := OrderPQPresented.classification.{u} (q := q) hp hpq
  obtain ⟨N, _, ⟨cN, -, ne⟩, all, -⟩ := h2 hd
  subst hn
  exact ⟨h0.1, N, inferInstance, cN, ne, all⟩

/-- `x.grp.sylow.order-pq.01.solution`. -/
theorem numberOfGroups.{u} :
    OneGroup.{u} 15 ∧ TwoGroups.{u} 21 ∧ TwoGroups.{u} 22 ∧ OneGroup.{u} 33 ∧ OneGroup.{u} 35 ∧
    TwoGroups.{u} 39 ∧ TwoGroups.{u} 55 ∧ OneGroup.{u} 77 ∧ OneGroup.{u} 85 ∧ OneGroup.{u} 91 ∧
    TwoGroups.{u} 93 := by
  refine ⟨one_of 3 5 _ ?_ ?_ ?_ ?_ rfl, two_of 3 7 _ ?_ ?_ ?_ ?_ rfl, two_of 2 11 _ ?_ ?_ ?_ ?_ rfl,
    one_of 3 11 _ ?_ ?_ ?_ ?_ rfl, one_of 5 7 _ ?_ ?_ ?_ ?_ rfl, two_of 3 13 _ ?_ ?_ ?_ ?_ rfl,
    two_of 5 11 _ ?_ ?_ ?_ ?_ rfl, one_of 7 11 _ ?_ ?_ ?_ ?_ rfl, one_of 5 17 _ ?_ ?_ ?_ ?_ rfl,
    one_of 7 13 _ ?_ ?_ ?_ ?_ rfl, two_of 3 31 _ ?_ ?_ ?_ ?_ rfl⟩
  all_goals norm_num

/-- `x.grp.sylow.order-pq.02.solution`. -/
theorem rootsAndPresentations :
    (∀ t : ZMod 13, t ^ 3 = 1 ↔ t = 1 ∨ t = 3 ∨ t = 9) ∧
    (∀ t : ZMod 11, t ^ 5 = 1 ↔ t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 9) ∧
    (∀ t : ZMod 31, t ^ 5 = 1 ↔ t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 8 ∨ t = 16) ∧
    (Nat.card (Pres 3 13 3) = 39 ∧ NonAbelian (Pres 3 13 3) ∧
      ∀ t : ℤ, (t : ZMod 13) ^ 3 = 1 → (t : ZMod 13) ≠ 1 →
        Nonempty (Pres 3 13 t ≃* Pres 3 13 3)) ∧
    (Nat.card (Pres 5 11 3) = 55 ∧ NonAbelian (Pres 5 11 3) ∧
      ∀ t : ℤ, (t : ZMod 11) ^ 5 = 1 → (t : ZMod 11) ≠ 1 →
        Nonempty (Pres 5 11 t ≃* Pres 5 11 3)) ∧
    (Nat.card (Pres 5 31 2) = 155 ∧ NonAbelian (Pres 5 31 2) ∧
      ∀ t : ℤ, (t : ZMod 31) ^ 5 = 1 → (t : ZMod 31) ≠ 1 →
        Nonempty (Pres 5 31 t ≃* Pres 5 31 2)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have key : ∀ (p q : ℕ) (s : ℤ), p.Prime → q.Prime → p < q → orderOf (s : ZMod q) = p →
      (∀ t : ℤ, (t : ZMod q) ^ p = 1 → (t : ZMod q) ≠ 1 → orderOf (t : ZMod q) = p) →
      Nat.card (Pres p q s) = p * q ∧ NonAbelian (Pres p q s) ∧
        ∀ t : ℤ, (t : ZMod q) ^ p = 1 → (t : ZMod q) ≠ 1 → Nonempty (Pres p q t ≃* Pres p q s) := by
    intro p q s hp hq hpq hs ht
    have h := presented hp hq hpq hs
    exact ⟨h.1, h.2.1, fun t a b => OrderPQPresented.sameness hp hq hpq (ht t a b) hs⟩
  have : Fact (1 < 13) := ⟨by decide⟩
  have : Fact (1 < 11) := ⟨by decide⟩
  have : Fact (1 < 31) := ⟨by decide⟩
  have o13 : orderOf ((3 : ℤ) : ZMod 13) = 3 := orderOf_eq_prime (by decide) (by decide)
  have o11 : orderOf ((3 : ℤ) : ZMod 11) = 5 := orderOf_eq_prime (by decide) (by decide)
  have o31 : orderOf ((2 : ℤ) : ZMod 31) = 5 := orderOf_eq_prime (by decide) (by decide)
  refine ⟨by decide, by decide, by decide +kernel, ?_, ?_, ?_⟩
  · exact key 3 13 3 (by norm_num) (by norm_num) (by decide) o13
      fun t a b => orderOf_eq_prime a b
  · exact key 5 11 3 (by norm_num) (by norm_num) (by decide) o11
      fun t a b => orderOf_eq_prime a b
  · exact key 5 31 2 (by norm_num) (by norm_num) (by decide) o31
      fun t a b => orderOf_eq_prime a b

/-- `x.grp.sylow.order-pq.04.solution`. -/
theorem trueOrFalse.{u} :
    (∀ (G : Type u) [Group G], Nat.card G = 85 → ∀ x y : G, x * y = y * x) ∧
    ((∀ n : ℕ, Nat.card (C n) = n ∧ ∀ x y : C n, x * y = y * x) ∧
      ¬ ∀ p q : ℕ, p.Prime → q.Prime → p < q → p ∣ q - 1 →
        ∀ (G : Type) [Group G], Nat.card G = p * q → ∀ x : G, ¬ ∀ y : G, x * y = y * x) ∧
    (¬ ∀ p q : ℕ, p.Prime → q.Prime → p < q → p ∣ q - 1 →
        ∀ (G : Type) [Group G], Nat.card G = p * q → NonAbelian G) ∧
    (∀ q : ℕ, q.Prime → Odd q → ∀ (G : Type u) [Group G], Nat.card G = 2 * q →
      1 < Nat.card {g : G // orderOf g = 2} → Nat.card {g : G // orderOf g = 2} = q) ∧
    (∀ (G H : Type u) [Group G] [Group H], Nat.card G = 39 → Nat.card H = 39 →
      NonAbelian G → NonAbelian H → Nonempty (G ≃* H)) ∧
    (∀ (G : Type u) [Group G], Nat.card G = 21 →
      (∃ N : Subgroup G, N.Normal ∧ Nat.card N = 3) → IsCyclic G) := by
  have ab : ∀ n : ℕ, Nat.card (C n) = n ∧ ∀ x y : C n, x * y = y * x :=
    fun n => ⟨cardC n, fun x y => mul_comm x y⟩
  have c6 : ¬ NonAbelian (C 6) := fun ⟨a, b, h⟩ => h ((ab 6).2 a b)
  refine ⟨?_, ⟨ab, fun h => ?_⟩, fun h => ?_, ?_, ?_, ?_⟩
  · intro G _ hG x y
    obtain ⟨e⟩ := (one_of.{u} 5 17 85 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl).2 G hG
    exact e.injective (by rw [map_mul, map_mul, mul_comm])
  · exact h 2 3 Nat.prime_two Nat.prime_three (by omega) (by decide) (C 6) (cardC 6) 1
      (fun y => by simp)
  · exact c6 (h 2 3 Nat.prime_two Nat.prime_three (by omega) (by decide) (C 6) (cardC 6))
  · intro q hq odd G _ hG more
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; have := hq.pos; omega)
    have h2q : 2 < q := by
      have := hq.two_le
      rcases odd with ⟨k, hk⟩; omega
    have nc : ¬ IsCyclic G := by
      intro c
      classical
      have := Fintype.ofFinite G
      have := IsCyclic.card_orderOf_eq_totient (α := G) (d := 2) (by
        rw [← Nat.card_eq_fintype_card, hG]; exact Dvd.intro q rfl)
      rw [Nat.card_eq_fintype_card] at more
      rw [show Nat.totient 2 = 1 by decide] at this
      rw [Fintype.card_subtype] at more
      omega
    have := (counts Nat.prime_two hq h2q hG nc).2.2.2.2
    simpa using this
  · intro G H _ _ hG hH nG nH
    obtain ⟨-, N, _, -, -, all⟩ := two_of.{u} 3 13 39 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl
    have pick : ∀ (X : Type u) [Group X], Nat.card X = 39 → NonAbelian X → Nonempty (X ≃* N) := by
      intro X _ hX nX
      refine (all X hX).resolve_left fun ⟨e⟩ => ?_
      obtain ⟨a, b, h⟩ := nX
      exact h (e.injective (by rw [map_mul, map_mul, mul_comm]))
    obtain ⟨a⟩ := pick G hG nG
    obtain ⟨b⟩ := pick H hH nH
    exact ⟨a.trans b.symm⟩
  · rintro G _ hG ⟨N, nN, cN⟩
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    by_contra nc
    have h7 := (counts (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num) hG nc).2.2.1
    have h1 := oneOfNormal (G := G) (l := 3) (m := 7) Nat.prime_three hG (by norm_num) N cN nN
    omega

set_option maxRecDepth 100000 in
/-- `x.grp.sylow.order-pq.05.solution`. -/
theorem fifteen :
    (∀ H : Subgroup (alternatingGroup (Fin 5)), Nat.card H ≠ 15) ∧
    ((∀ H : Subgroup (alternatingGroup (Fin 5)), H.index = 4 → IsCyclic H) ∧
      (∀ H : Subgroup (alternatingGroup (Fin 5)), H.index = 4 → ¬ IsCyclic H) ∧
      ∀ (G : Type*) [Group G], Nat.card G = 15 → IsCyclic G) ∧
    (orderOf (c[0, 1, 2] * c[3, 4, 5, 6, 7] : Perm (Fin 8)) = 15 ∧
      Nat.card (zpowers (c[0, 1, 2] * c[3, 4, 5, 6, 7] : Perm (Fin 8))) = 15) := by
  have no4 : ∀ H : Subgroup A5, H.index ≠ 4 := by
    intro H h
    have ne : H ≠ ⊤ := by
      rintro rfl
      rw [Subgroup.index_top] at h; omega
    have := Arche.Lessons.Permutations.SubgroupOrdersOfSn.smallIndexInAn (n := 5) (by decide) H ne
    omega
  have o : orderOf (c[0, 1, 2] * c[3, 4, 5, 6, 7] : Perm (Fin 8)) = 15 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm h0 => ?_⟩
    have : ∀ m ∈ List.range 15, 0 < m →
        (c[0, 1, 2] * c[3, 4, 5, 6, 7] : Perm (Fin 8)) ^ m ≠ 1 := by decide
    exact this m (List.mem_range.2 hm) h0
  refine ⟨fun H h => ?_, ⟨fun H h => absurd h (no4 H), fun H h => absurd h (no4 H),
    fun G _ hG => ?_⟩, o, by rw [Nat.card_zpowers, o]⟩
  · apply no4 H
    have m := H.card_mul_index
    rw [h, cardA5] at m
    omega
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    exact SharedS04.cyclicFifteen hG

/-- `x.grp.sylow.order-pq.07.solution`. -/
theorem oneSubgroupOfOrderQ (G : Type*) [Group G] (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hG : Nat.card G = p * q) :
    ∃ Q : Subgroup G, Nat.card Q = q ∧ (∀ Q' : Subgroup G, Nat.card Q' = q → Q' = Q) ∧
      Q.Normal := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (Nat.mul_pos hp.pos hq.pos).ne')
  have := Fact.mk hq
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) q (by rw [hG]; exact Dvd.intro_left p rfl)
  have cQ : Nat.card (zpowers x) = q := by rw [Nat.card_zpowers, hx]
  have uniq : ∀ Q' : Subgroup G, Nat.card Q' = q → Q' = zpowers x := by
    intro Q' hQ'
    by_contra ne
    have bot : Q' ⊓ zpowers x = ⊥ := by
      have d : Nat.card (Q' ⊓ zpowers x : Subgroup G) ∣ q := hQ' ▸ Subgroup.card_dvd_of_le inf_le_left
      rcases (Nat.dvd_prime hq).1 d with h | h
      · exact Subgroup.card_eq_one.1 h
      · have a : Q' ⊓ zpowers x = Q' :=
          Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h, hQ'])
        exact absurd (Subgroup.eq_of_le_of_card_ge (inf_eq_left.1 a) (by rw [cQ, hQ'])) ne
    have inj := Subgroup.mul_injective_of_disjoint (disjoint_iff.2 bot)
    have := Nat.card_le_card_of_injective _ inj
    rw [Nat.card_prod, hQ', cQ, hG] at this
    exact absurd (Nat.le_of_mul_le_mul_right this hq.pos) (not_le.2 hpq)
  refine ⟨zpowers x, cQ, uniq, ⟨fun y hy g => ?_⟩⟩
  have c : Nat.card ((zpowers x).map (MulAut.conj g).toMonoidHom) = q := by
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective, cQ]
  rw [← uniq _ c]
  exact ⟨y, hy, rfl⟩

lemma ord72 : orderOf ((2 : ℤ) : ZMod 7) = 3 :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  orderOf_eq_prime (by decide) (by decide)

lemma ord74 : orderOf ((4 : ℤ) : ZMod 7) = 3 :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  orderOf_eq_prime (by decide) (by decide)

/-- `x.grp.sylow.order-pq.08.solution`: the facts behind every step, with `a`, `b` the generators of
`G₂` and `c`, `d` those of `G₄`. -/
theorem flawIsStepFour :
    let a : Pres 3 7 2 := .of 0
    let b : Pres 3 7 2 := .of 1
    let c : Pres 3 7 4 := .of 0
    let d : Pres 3 7 4 := .of 1
    -- orders and normal form
    (Nat.card (Pres 3 7 2) = 21 ∧ Nat.card (Pres 3 7 4) = 21 ∧ orderOf c = 7 ∧ orderOf d = 3 ∧
      ∀ g : Pres 3 7 4, ∃! z : Fin 7 × Fin 3, c ^ (z.1 : ℕ) * d ^ (z.2 : ℕ) = g) ∧
    -- the computation behind step (4)
    ((∀ i j m : ℕ, (c ^ m * d ^ j) * c ^ i * (c ^ m * d ^ j)⁻¹ = c ^ (4 ^ j * i)) ∧
      (∀ i m : ℕ, (c ^ m * d ^ 1) * c ^ i * (c ^ m * d ^ 1)⁻¹ = c ^ (4 * i)) ∧
      (∀ i m : ℕ, (c ^ m * d ^ 2) * c ^ i * (c ^ m * d ^ 2)⁻¹ = c ^ (2 * i)) ∧
      ∀ i m : ℕ, ¬ 7 ∣ i → (c ^ m * d ^ 2) * c ^ i * (c ^ m * d ^ 2)⁻¹ ≠ c ^ (4 * i)) ∧
    -- the isomorphism that exists
    (∃ f : Pres 3 7 2 ≃* Pres 3 7 4, f a = c ∧ f b = d ^ 2 ∧ (d ^ 2) ^ 2 = d) ∧
    -- steps (1), (2), (3), (5)
    ((∀ H : Subgroup (Pres 3 7 2), Nat.card H = 7 ↔ H = zpowers a) ∧
      (∀ H : Subgroup (Pres 3 7 4), Nat.card H = 7 ↔ H = zpowers c) ∧
      (∀ f : Pres 3 7 2 ≃* Pres 3 7 4, ∃ i : ℕ, ¬ 7 ∣ i ∧ f a = c ^ i) ∧
      (∀ f : Pres 3 7 2 ≃* Pres 3 7 4, orderOf (f b) = 3 ∧ f b ∉ zpowers c ∧
        ∃ m j : ℕ, (j = 1 ∨ j = 2) ∧ f b = c ^ m * d ^ j) ∧
      (∀ x ∈ zpowers c, orderOf x = 1 ∨ orderOf x = 7) ∧
      (∀ (f : Pres 3 7 2 ≃* Pres 3 7 4) (i : ℕ), f a = c ^ i →
        f b * c ^ i * (f b)⁻¹ = c ^ (2 * i)) ∧
      (∀ i : ℕ, c ^ (4 * i) = c ^ (2 * i) → 7 ∣ i)) := by
  intro a b c d
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (1 < 7) := ⟨by decide⟩
  have h3 : (3 : ℕ).Prime := by decide
  have h7 : (7 : ℕ).Prime := by decide
  have o2 : orderOf ((2 : ℤ) : ZMod 7) = 3 := ord72
  have o4 : orderOf ((4 : ℤ) : ZMod 7) = 3 := ord74
  obtain ⟨c2, -, oa, ob⟩ := presented h3 h7 (by decide) o2
  obtain ⟨c4, -, oc, od⟩ := presented h3 h7 (by decide) o4
  have : Finite (Pres 3 7 2) := Nat.finite_of_card_ne_zero (by omega)
  have : Finite (Pres 3 7 4) := Nat.finite_of_card_ne_zero (by omega)
  have relb : b * a * b⁻¹ = a ^ (2 : ℤ) :=
    mul_inv_eq_one.mp (PresentedGroup.one_of_mem (rels := relations 3 7 2) (.inr (.inr rfl)))
  have reld : d * c * d⁻¹ = c ^ (4 : ℤ) :=
    mul_inv_eq_one.mp (PresentedGroup.one_of_mem (rels := relations 3 7 4) (.inr (.inr rfl)))
  have c7 : c ^ 7 = 1 := orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq oc)
  have d3 : d ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq od)
  have red : ∀ x y : ℕ, c ^ x = c ^ y ↔ x % 7 = y % 7 := fun x y => by
    rw [pow_eq_pow_iff_modEq, oc]; rfl
  have conj : ∀ i j m : ℕ, (c ^ m * d ^ j) * c ^ i * (c ^ m * d ^ j)⁻¹ = c ^ (4 ^ j * i) := by
    intro i j m
    have h1 : d ^ j * c * (d ^ j)⁻¹ = c ^ 4 ^ j := by
      rw [conjTimes reld, ← zpow_natCast]; push_cast; rfl
    have h2 : d ^ j * c ^ i * (d ^ j)⁻¹ = c ^ (4 ^ j * i) := by
      rw [← conj_pow, h1, pow_mul]
    rw [mul_inv_rev, show c ^ m * d ^ j * c ^ i * ((d ^ j)⁻¹ * (c ^ m)⁻¹)
      = c ^ m * (d ^ j * c ^ i * (d ^ j)⁻¹) * (c ^ m)⁻¹ by group, h2,
      ((Commute.refl c).pow_pow _ _).eq, mul_inv_cancel_right]
  have two : ∀ i m : ℕ, (c ^ m * d ^ 2) * c ^ i * (c ^ m * d ^ 2)⁻¹ = c ^ (2 * i) := by
    intro i m
    rw [conj, red]
    omega
  have str := OrderPQ.by_sylow_counts (G := Pres 3 7 4) h3 h7 (by decide) c4
  have str2 := OrderPQ.by_sylow_counts (G := Pres 3 7 2) h3 h7 (by decide) c2
  have nf := str.normal_form c d (by rw [Nat.card_zpowers, oc]) (by rw [Nat.card_zpowers, od])
  have d4 : (d ^ 2) ^ 2 = d := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, d3, one_mul, pow_one]
  have iso : ∃ f : Pres 3 7 2 ≃* Pres 3 7 4, f a = c ∧ f b = d ^ 2 := by
    obtain ⟨f, fa, fb⟩ := recognise (G := Pres 3 7 4) (t := 2) h3 h7 (by decide) c4 (a := c)
      (b := d ^ 2) oc
      (by
        have co : Nat.Coprime (orderOf d) 2 := by rw [od]; decide
        rw [Nat.Coprime.orderOf_pow co, od])
      (by
        have := two 1 0
        rw [pow_zero, one_mul, pow_one, mul_one] at this
        rw [this]; rfl)
    exact ⟨f, fa, fb⟩
  have only2 : ∀ H : Subgroup (Pres 3 7 2), Nat.card H = 7 ↔ H = zpowers a := by
    have ca : Nat.card (zpowers a) = 7 := by rw [Nat.card_zpowers]; exact oa
    intro H
    exact ⟨fun h => str2.one_q.unique h ca, fun h => h ▸ ca⟩
  have only4 : ∀ H : Subgroup (Pres 3 7 4), Nat.card H = 7 ↔ H = zpowers c := by
    have cc : Nat.card (zpowers c) = 7 := by rw [Nat.card_zpowers]; exact oc
    intro H
    exact ⟨fun h => str.one_q.unique h cc, fun h => h ▸ cc⟩
  have inC : ∀ x ∈ zpowers c, orderOf x = 1 ∨ orderOf x = 7 := by
    intro x hx
    have d7 : orderOf x ∣ 7 := by
      have := _root_.orderOf_dvd_natCard (⟨x, hx⟩ : zpowers c)
      rwa [Subgroup.orderOf_mk, Nat.card_zpowers, oc] at this
    exact (Nat.dvd_prime h7).1 d7
  refine ⟨⟨c2, c4, oc, od, nf⟩, ⟨conj, fun i m => by rw [conj, pow_one], two, fun i m hi h => ?_⟩,
    ?_, only2, only4, fun f => ?_, fun f => ?_, inC, fun f i hf => ?_, fun i h => ?_⟩
  · rw [two, red] at h
    omega
  · obtain ⟨f, fa, fb⟩ := iso
    exact ⟨f, fa, fb, d4⟩
  · have ofa : orderOf (f a) = 7 := by rw [MulEquiv.orderOf_eq]; exact oa
    have m : f a ∈ zpowers c := by
      have h : Nat.card (zpowers (f a)) = 7 := by rw [Nat.card_zpowers, ofa]
      exact (only4 _).1 h ▸ mem_zpowers (f a)
    obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers.2 m : f a ∈ Submonoid.powers c)
    have hi : c ^ i = f a := hi
    refine ⟨i, fun h => ?_, hi.symm⟩
    have : c ^ i = 1 := orderOf_dvd_iff_pow_eq_one.1 ((dvd_of_eq oc).trans h)
    rw [hi] at this
    rw [this, orderOf_one] at ofa
    omega
  · have ofb : orderOf (f b) = 3 := by rw [MulEquiv.orderOf_eq]; exact ob
    have out : f b ∉ zpowers c := fun h => by
      rcases inC _ h with e | e <;> omega
    refine ⟨ofb, out, ?_⟩
    obtain ⟨⟨m, j⟩, h, -⟩ := nf (f b)
    refine ⟨m, j, ?_, h.symm⟩
    have : (j : ℕ) ≠ 0 := by
      intro z
      simp only [z, pow_zero, mul_one] at h
      exact out (h ▸ pow_mem (mem_zpowers c) _)
    have := j.2
    omega
  · have h := congrArg f relb
    rw [map_mul, map_mul, map_inv, map_zpow, hf] at h
    rw [h, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_mul, Nat.mul_comm]
  · rw [red] at h
    omega

end Arche.Lessons.Sol.L5.C11
