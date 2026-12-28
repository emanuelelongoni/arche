import Arche.Lessons.Astra.SeriesKrullRemakSchmidt1.Cancel
import Arche.Lessons.Astra.SeriesKrullRemakSchmidt1.Central
import Arche.Lessons.Astra.SeriesKrullRemakSchmidt2.Centreless
import Arche.Lessons.Astra.SeriesIndecomposableGroups1.Examples
import Mathlib

/-!
Certificates of the solutions of the exercises x.grp.series.krull-remak-schmidt.02 to .09.
-/

namespace Arche.Lessons.Sol.L7.B04

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.RemakDecompositionTools
open Arche.Lessons.GroupSeries.RemakCentralAutomorphisms
open Arche.Lessons.Astra.SeriesKrullRemakSchmidt1
open Subgroup Equiv
open scoped commutatorElement

abbrev C2 := Multiplicative (ZMod 2)
abbrev C3 := Multiplicative (ZMod 3)
abbrev C4 := Multiplicative (ZMod 4)
abbrev C6 := Multiplicative (ZMod 6)
abbrev V4 := C2 × C2
abbrev S3 := Perm (Fin 3)

/-! ### Tools -/

lemma indec_of {G : Type*} [Group G] [Nontrivial G] (z : G)
    (h : ∀ M : Subgroup G, M ≠ ⊥ → z ∈ M) (hz : z ≠ 1) : Indecomposable G := by
  refine ⟨inferInstance, ?_⟩
  rintro ⟨H, K, hH, hK, d⟩
  have : z ∈ H ⊓ K := ⟨h H hH, h K hK⟩
  rw [d.2.2.2, mem_bot] at this
  exact hz this

/-- A subgroup containing `z ≠ 1`, whose non-trivial elements are `z` or square to `z`,
is indecomposable. -/
lemma indec_sub {G : Type*} [Group G] (K : Subgroup G) (z : G) (hz : z ≠ 1) (hm : z ∈ K)
    (h : ∀ x ∈ K, x ≠ 1 → x = z ∨ x ^ 2 = z) : Indecomposable K := by
  have : Nontrivial K := K.nontrivial_iff_ne_bot.mpr fun e => hz (by rw [e] at hm; exact hm)
  refine indec_of (⟨z, hm⟩ : K) (fun M hM => ?_) (fun e => hz (congrArg Subtype.val e))
  obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hM
  have hx1 : (x.1 : G) ≠ 1 := fun e => hx (Subtype.ext (Subtype.ext e))
  rcases h _ x.1.2 hx1 with e | e
  · have : x.1 = ⟨z, hm⟩ := Subtype.ext e
    exact this ▸ x.2
  · have : x.1 ^ 2 = (⟨z, hm⟩ : K) := Subtype.ext e
    exact this ▸ M.pow_mem x.2 2

lemma mem_zp {G : Type*} [Group G] {x y : G} {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) :
    y ∈ zpowers x ↔ ∃ k : Fin n, x ^ (k : ℕ) = y := by
  constructor
  · rintro ⟨k, rfl⟩
    have h0 : (0:ℤ) ≤ k % n := Int.emod_nonneg _ (by omega)
    have h1 : k % n < n := Int.emod_lt_of_pos _ (by omega)
    refine ⟨⟨(k % n).toNat, by omega⟩, ?_⟩
    change x ^ (k % n).toNat = x ^ k
    rw [← zpow_natCast, Int.toNat_of_nonneg h0]
    conv_rhs => rw [← Int.emod_add_mul_ediv k n, zpow_add, zpow_mul, zpow_natCast, hx, one_zpow,
      mul_one]
  · rintro ⟨k, rfl⟩
    exact pow_mem (mem_zpowers x) _

universe u in
lemma isRemak_equiv {G H : Type u} [Group G] [Group H] {ι : Type*} {A : ι → Subgroup G}
    (a : IsRemak A) (e : G ≃* H) : IsRemak fun i => (A i).map e.toMonoidHom := {
  normal := fun i => (a.normal i).map _ e.surjective
  indecomposable := fun i => indecomposable_of_equiv
    ((A i).equivMapOfInjective e.toMonoidHom e.injective) (a.indecomposable i)
  independent := a.independent.map_orderIso e.mapSubgroup
  generate := by rw [← Subgroup.map_iSup, a.generate, map_top_of_surjective _ e.surjective] }

lemma card_remak_le {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    ∃ f : RemakSets G → RemakSets H, Function.Injective f := by
  refine ⟨fun R => ⟨(fun X => X.map e.toMonoidHom) '' R.1, ?_⟩, fun R R' h => ?_⟩
  · obtain ⟨_, r, A, hA, rfl⟩ := R
    exact ⟨r, _, isRemak_equiv hA e, Set.range_comp (fun X : Subgroup G => X.map e.toMonoidHom) A⟩
  · have hinj : Function.Injective fun X : Subgroup G => X.map e.toMonoidHom :=
      map_injective e.injective
    exact Subtype.ext (hinj.image_injective (congrArg Subtype.val h))

lemma finite_remak (G : Type) [Group G] [Finite G] : Finite (RemakSets G) := by
  have : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G))
    SetLike.coe_injective
  unfold RemakSets
  infer_instance

lemma card_remak {G H : Type} [Group G] [Group H] [Finite G] [Finite H] (e : G ≃* H) :
    Nat.card (RemakSets G) = Nat.card (RemakSets H) := by
  have := finite_remak G
  have := finite_remak H
  obtain ⟨f, hf⟩ := card_remak_le e
  obtain ⟨g, hg⟩ := card_remak_le e.symm
  exact le_antisymm (Nat.card_le_card_of_injective f hf) (Nat.card_le_card_of_injective g hg)

/-! ### x.grp.series.krull-remak-schmidt.02 -/

section Count

variable {V : Type} [CommGroup V]

def chi (hv : ∀ v : V, v * v = 1) (v : V) : S3 →* V :=
  MonoidHom.mk' (fun s => if Perm.sign s = 1 then 1 else v) fun s t => by
    rcases Int.units_eq_one_or (Perm.sign s) with a | a <;>
    rcases Int.units_eq_one_or (Perm.sign t) with b | b <;> simp [a, b, hv]

lemma chi_one (hv : ∀ v : V, v * v = 1) : chi hv 1 = 1 := by
  ext s
  exact ite_self (1 : V)

abbrev Ngr (hv : ∀ v : V, v * v = 1) (v : V) : Subgroup (S3 × V) :=
  (MonoidHom.prod (MonoidHom.id S3) (chi hv v)).range

lemma center_S3V (p : S3 × V) : p ∈ center (S3 × V) ↔ p.1 = 1 := by
  have key : ∀ s : S3, (∀ t, t * s = s * t) → s = 1 := by decide
  rw [mem_center_iff]
  constructor
  · intro h
    exact key _ fun t => congrArg Prod.fst (h (t, 1))
  · intro h g
    ext1
    · simp [h]
    · exact mul_comm _ _

lemma hom_S3 (hv : ∀ v : V, v * v = 1) (w : S3 →* V) : w = chi hv (w (swap 0 1)) := by
  have key : ∀ s : S3, (Perm.sign s = 1 ∧ s ^ 3 = 1) ∨
      (Perm.sign s ≠ 1 ∧ ∃ t : S3, t ^ 3 = 1 ∧ s = swap 0 1 * t) := by decide
  have three : ∀ t : S3, t ^ 3 = 1 → w t = 1 := by
    intro t ht
    have h3 : w t ^ 3 = 1 := by rw [← map_pow, ht, map_one]
    rwa [pow_succ, pow_two, hv, one_mul] at h3
  ext s
  change w s = if Perm.sign s = 1 then 1 else w (swap 0 1)
  rcases key s with ⟨a, b⟩ | ⟨a, t, ht, e⟩
  · rw [if_pos a, three s b]
  · rw [if_neg a, e, map_mul, three t ht, mul_one]

lemma count (hv : ∀ v : V, v * v = 1) [Finite V] [DecidableEq V] (n : ℕ) (e : Fin n → V)
    (he : Function.Injective e) (he1 : ∀ i, e i ≠ 1)
    (coord : Fin n → (V →* V))
    (cmem : ∀ k v, coord k v ∈ zpowers (e k))
    (cself : ∀ k, coord k (e k) = e k)
    (cother : ∀ j k, j ≠ k → coord k (e j) = 1)
    (csum : ∀ v, ∏ k, coord k v = v)
    (aut : ∀ S : Finset V, S.card = n → (1 : V) ∉ S → ∃ f : V ≃* V,
      Finset.univ.image (f ∘ e) = S) :
    Nat.card (RemakSets (S3 × V)) =
      Nat.card V * Nat.card {S : Finset V // S.card = n ∧ (1 : V) ∉ S} := by
  let Z : V → Subgroup (S3 × V) := fun a => zpowers (1, a)
  have zmem : ∀ (a : V) (p : S3 × V), p ∈ Z a → p.1 = 1 ∧ p.2 ∈ zpowers a := by
    rintro a p ⟨k, rfl⟩
    exact ⟨by simp, ⟨k, by simp⟩⟩
  have two : ∀ (a x : V), x ∈ zpowers a → x = 1 ∨ x = a := by
    intro a x hx
    obtain ⟨k, rfl⟩ := (mem_zp (n := 2) (by omega) (by rw [pow_two, hv])).mp hx
    fin_cases k <;> simp
  let fam : Fin (n + 1) → Subgroup (S3 × V) := Fin.cons (Ngr hv 1) fun i => Z (e i)
  have N1 : ∀ p : S3 × V, p ∈ Ngr hv 1 ↔ p.2 = 1 := by
    intro p
    constructor
    · rintro ⟨s, rfl⟩
      change chi hv 1 s = 1
      rw [chi_one]; rfl
    · intro h
      refine ⟨p.1, Prod.ext rfl ?_⟩
      change chi hv 1 p.1 = p.2
      rw [chi_one, h]; rfl
  have indecS : Indecomposable S3 :=
    Arche.Lessons.Astra.SeriesIndecomposableGroups1.Examples.certificate.1 3 le_rfl
  have hfam : IsRemak fam := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · refine ⟨fun p hp g => ?_⟩
        change g * p * g⁻¹ ∈ Ngr hv 1
        have hp' := (N1 p).mp hp
        exact (N1 _).mpr (by simp [hp'])
      · change (Z (e k)).Normal
        refine ⟨fun p hp g => ?_⟩
        have hc : p ∈ center (S3 × V) := (center_S3V p).mpr (zmem _ _ hp).1
        rw [mem_center_iff.mp hc g, mul_inv_cancel_right]
        exact hp
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · exact indecomposable_of_equiv
          (MonoidHom.ofInjective (f := MonoidHom.prod (MonoidHom.id S3) (chi hv 1))
            fun _ _ h => congrArg Prod.fst h) indecS
      · change Indecomposable (Z (e k))
        refine indec_sub _ (1, e k) (fun h => he1 k (congrArg Prod.snd h)) (mem_zpowers _)
          fun x hx hx1 => Or.inl ?_
        obtain ⟨a, b⟩ := zmem _ _ hx
        rcases two _ _ b with h | h
        · exact (hx1 (Prod.ext a h)).elim
        · exact Prod.ext a h
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · have le : (⨆ j, ⨆ _ : j ≠ (0 : Fin (n+1)), fam j) ≤ (MonoidHom.fst S3 V).ker := by
          refine iSup₂_le fun j hj => ?_
          obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
          intro p hp
          exact (zmem _ _ hp).1
        refine Disjoint.mono_right le (disjoint_def.mpr fun {p} hp hq => ?_)
        exact Prod.ext hq ((N1 p).mp hp)
      · let π : S3 × V →* V := (coord k).comp (MonoidHom.snd S3 V)
        have le : (⨆ j, ⨆ _ : j ≠ k.succ, fam j) ≤ π.ker := by
          refine iSup₂_le fun j => Fin.cases (fun _ => ?_) (fun m hm => ?_) j
          · intro p hp
            change coord k p.2 = 1
            rw [(N1 p).mp hp, map_one]
          · change zpowers ((1 : S3), e m) ≤ π.ker
            rw [zpowers_le]
            exact cother m k fun h => hm (congrArg _ h)
        refine Disjoint.mono_right le (disjoint_def.mpr fun {p} hp hq => ?_)
        obtain ⟨a, b⟩ := zmem _ _ hp
        rcases two _ _ b with h | h
        · exact Prod.ext a h
        · change coord k p.2 = 1 at hq
          rw [h, cself] at hq
          exact (he1 k hq).elim
    · refine top_le_iff.mp fun p _ => ?_
      have hp : p = (p.1, 1) * MonoidHom.inr S3 V p.2 := by ext1 <;> simp
      rw [hp]
      refine mul_mem (le_iSup fam 0 ((N1 _).mpr rfl)) ?_
      change p.2 ∈ (⨆ i, fam i).comap (MonoidHom.inr S3 V)
      rw [← csum p.2]
      refine prod_mem fun k _ => ?_
      refine le_iSup fam k.succ ?_
      change MonoidHom.inr S3 V (coord k p.2) ∈ zpowers ((1 : S3), e k)
      obtain ⟨m, hm⟩ := cmem k p.2
      refine ⟨m, ?_⟩
      rw [← hm]
      ext1 <;> simp
  let g : V × {S : Finset V // S.card = n ∧ (1 : V) ∉ S} → Set (Subgroup (S3 × V)) :=
    fun q => insert (Ngr hv q.1) (Z '' (q.2.1 : Set V))
  -- the image of the standard decomposition under (s, z) ↦ (s, f z * χ_w s)
  have image : ∀ (w : V) (f : V ≃* V), ∃ θ : (S3 × V) ≃* (S3 × V),
      Set.range (fun i => (fam i).map θ.toMonoidHom) =
        insert (Ngr hv w) (Z '' (Finset.univ.image (f ∘ e) : Set V)) := by
    intro w f
    let θ : (S3 × V) ≃* (S3 × V) := {
      toFun := fun p => (p.1, f p.2 * chi hv w p.1)
      invFun := fun p => (p.1, f.symm (p.2 * chi hv w p.1))
      left_inv := fun p => by
        refine Prod.ext rfl ?_
        change f.symm (f p.2 * chi hv w p.1 * chi hv w p.1) = p.2
        rw [mul_assoc, hv, mul_one, f.symm_apply_apply]
      right_inv := fun p => by
        refine Prod.ext rfl ?_
        change f (f.symm (p.2 * chi hv w p.1)) * chi hv w p.1 = p.2
        rw [f.apply_symm_apply, mul_assoc, hv, mul_one]
      map_mul' := fun p q => by
        refine Prod.ext rfl ?_
        change f (p.2 * q.2) * chi hv w (p.1 * q.1) =
          f p.2 * chi hv w p.1 * (f q.2 * chi hv w q.1)
        rw [map_mul, map_mul, mul_mul_mul_comm] }
    refine ⟨θ, ?_⟩
    have h0 : (Ngr hv 1).map θ.toMonoidHom = Ngr hv w := by
      rw [Ngr, MonoidHom.map_range]
      refine congrArg MonoidHom.range (MonoidHom.ext fun s => Prod.ext rfl ?_)
      change f (chi hv 1 s) * chi hv w s = chi hv w s
      rw [chi_one, MonoidHom.one_apply, map_one, one_mul]
    have hk : ∀ a, (Z a).map θ.toMonoidHom = Z (f a) := by
      intro a
      rw [MonoidHom.map_zpowers]
      refine congrArg zpowers (Prod.ext rfl ?_)
      change f a * chi hv w 1 = f a
      rw [map_one, mul_one]
    have : (fun i => (fam i).map θ.toMonoidHom) =
        Fin.cons (α := fun _ => Subgroup (S3 × V)) (Ngr hv w) (Z ∘ (f ∘ e)) := by
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · exact h0
      · exact hk (e k)
    rw [this, Fin.range_cons, Set.range_comp]
    simp [Function.comp_def]
  have mem : ∀ q, ∃ (r : ℕ) (H : Fin r → Subgroup (S3 × V)), IsRemak H ∧ Set.range H = g q := by
    rintro ⟨w, S, hS⟩
    obtain ⟨f, hf⟩ := aut S hS.1 hS.2
    obtain ⟨θ, hθ⟩ := image w f
    exact ⟨_, _, isRemak_equiv hfam θ, by rw [hθ, hf]⟩
  let F : V × {S : Finset V // S.card = n ∧ (1 : V) ∉ S} → RemakSets (S3 × V) :=
    fun q => ⟨g q, mem q⟩
  have inj : Function.Injective F := by
    rintro ⟨v, S, hS⟩ ⟨v', S', hS'⟩ h
    have h' : g (v, ⟨S, hS⟩) = g (v', ⟨S', hS'⟩) := congrArg Subtype.val h
    have sw : ∀ (u a : V), Ngr hv u ≠ Z a := by
      intro u a h
      have m : (swap (0 : Fin 3) 1, chi hv u (swap 0 1)) ∈ Ngr hv u := ⟨_, rfl⟩
      rw [h] at m
      exact (by decide : swap (0 : Fin 3) 1 ≠ 1) (zmem _ _ m).1
    have hN : Ngr hv v ∈ g (v', ⟨S', hS'⟩) := h' ▸ Set.mem_insert _ _
    have vv : v = v' := by
      rcases hN with hN | ⟨a, _, ha⟩
      · have m : (swap (0 : Fin 3) 1, chi hv v (swap 0 1)) ∈ Ngr hv v := ⟨_, rfl⟩
        rw [hN] at m
        obtain ⟨s, hs⟩ := m
        have a : s = swap 0 1 := congrArg Prod.fst hs
        have b : chi hv v' s = chi hv v (swap 0 1) := congrArg Prod.snd hs
        rw [a] at b
        have sg : Perm.sign (swap (0 : Fin 3) 1) ≠ 1 := by decide
        simp only [chi, MonoidHom.mk'_apply, if_neg sg] at b
        exact b.symm
      · exact (sw _ _ ha.symm).elim
    have sub : ∀ (u u' : V) (A B : Finset V) (hA : (1 : V) ∉ A),
        insert (Ngr hv u) (Z '' (A : Set V)) = insert (Ngr hv u') (Z '' (B : Set V)) → A ⊆ B := by
      intro u u' A B hA h a ha
      have : Z a ∈ insert (Ngr hv u') (Z '' (B : Set V)) := h ▸ Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩
      rcases this with t | ⟨b, hb, t⟩
      · exact (sw _ _ t.symm).elim
      · have m : ((1 : S3), a) ∈ Z b := t ▸ mem_zpowers _
        rcases two _ _ (zmem _ _ m).2 with c | c
        · change a = 1 at c
          exact (hA (c ▸ ha)).elim
        · change a = b at c
          exact c ▸ hb
    have SS : S = S' := Finset.Subset.antisymm (sub v v' S S' hS.2 h') (sub v' v S' S hS'.2 h'.symm)
    subst vv SS
    rfl
  have surj : Function.Surjective F := by
    intro R
    have : Finite (S3 × V) := inferInstance
    obtain ⟨hmax, hmin⟩ := conditions_of_finite (G := S3 × V) fun N => N.Normal
    obtain ⟨α, hα⟩ := transitive hmax hmin ⟨Set.range fam, _, fam, hfam, rfl⟩ R
    have cen : ∀ x, x⁻¹ * (α : MulAut (S3 × V)) x ∈ center (S3 × V) := α.2
    have first : ∀ p, ((α : MulAut (S3 × V)) p).1 = p.1 := by
      intro p
      have h := (center_S3V _).mp (cen p)
      exact (inv_mul_eq_one.mp h).symm
    have onZ : ∀ z : V, ((α : MulAut (S3 × V)) (1, z)).1 = 1 := fun z => first _
    let f0 : V →* V := ((MonoidHom.snd S3 V).comp (α : MulAut (S3 × V)).toMonoidHom).comp
      (MonoidHom.inr S3 V)
    have αz : ∀ z, (α : MulAut (S3 × V)) (1, z) = (1, f0 z) := fun z => Prod.ext (onZ z) rfl
    have f0inj : Function.Injective f0 := by
      intro a b h
      have : (α : MulAut (S3 × V)) (1, a) = (α : MulAut (S3 × V)) (1, b) := by rw [αz, αz, h]
      exact congrArg Prod.snd ((α : MulAut (S3 × V)).injective this)
    let w : S3 →* V := ((MonoidHom.snd S3 V).comp (α : MulAut (S3 × V)).toMonoidHom).comp
      (MonoidHom.inl S3 V)
    have αs : ∀ s, (α : MulAut (S3 × V)) (s, 1) = (s, w s) := fun s => Prod.ext (first _) rfl
    let v := w (swap 0 1)
    have wv : w = chi hv v := hom_S3 hv w
    let S : Finset V := Finset.univ.image (f0 ∘ e)
    have hS : S.card = n ∧ (1 : V) ∉ S := by
      constructor
      · rw [Finset.card_image_of_injective _ (f0inj.comp he), Finset.card_univ, Fintype.card_fin]
      · simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i h
        exact he1 i (f0inj (h.trans (map_one f0).symm))
    refine ⟨(v, ⟨S, hS⟩), ?_⟩
    rw [← hα]
    apply Subtype.ext
    change g (v, ⟨S, hS⟩) = (fun X => X.map (α : MulAut (S3 × V)).toMonoidHom) '' Set.range fam
    have h0 : (Ngr hv 1).map (α : MulAut (S3 × V)).toMonoidHom = Ngr hv v := by
      rw [Ngr, MonoidHom.map_range]
      refine congrArg MonoidHom.range (MonoidHom.ext fun s => ?_)
      change (α : MulAut (S3 × V)) (s, chi hv 1 s) = (s, chi hv v s)
      rw [chi_one, ← wv]
      exact αs s
    have hk : ∀ a, (Z a).map (α : MulAut (S3 × V)).toMonoidHom = Z (f0 a) := by
      intro a
      rw [MonoidHom.map_zpowers]
      exact congrArg zpowers (αz a)
    have : (fun X => X.map (α : MulAut (S3 × V)).toMonoidHom) ∘ fam =
        Fin.cons (α := fun _ => Subgroup (S3 × V)) (Ngr hv v) (Z ∘ (f0 ∘ e)) := by
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · exact h0
      · exact hk (e k)
    rw [← Set.range_comp, this, Fin.range_cons, Set.range_comp]
    simp [g, S, Function.comp_def]
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective F ⟨inj, surj⟩)).symm

end Count

def t : C2 := Multiplicative.ofAdd 1

def d6f : DihedralGroup 6 → S3 × C2
  | .r i => (finRotate 3 ^ i.val, t ^ i.val)
  | .sr i => (swap 0 1 * finRotate 3 ^ i.val, t ^ i.val)

noncomputable def d6iso : DihedralGroup 6 ≃* S3 × C2 :=
  MulEquiv.ofBijective (MonoidHom.mk' d6f (by decide))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨show Function.Injective d6f by decide, by decide⟩)

lemma two_C2 : ∀ v : C2, v * v = 1 := by decide
lemma two_V4 : ∀ v : V4, v * v = 1 := by decide

lemma countC2 : Nat.card (RemakSets (S3 × C2)) = 2 := by
  have h := count two_C2 1 (fun _ => t) (fun a b _ => Subsingleton.elim a b) (fun _ => by decide)
    (fun _ => MonoidHom.id C2)
    (fun _ v => by
      have : ∀ x : C2, x = 1 ∨ x = t := by decide
      rcases this v with h | h <;> rw [h]
      · exact one_mem _
      · exact mem_zpowers _)
    (fun _ => rfl) (fun j k h => (h (Subsingleton.elim j k)).elim)
    (fun v => by simp)
    (fun S hS h1 => ⟨MulEquiv.refl _, by
      have key : ∀ S : Finset C2, S.card = 1 → (1 : C2) ∉ S →
          Finset.univ.image (fun _ : Fin 1 => t) = S := by decide
      exact key S hS h1⟩)
  rw [h, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

lemma countV4 : Nat.card (RemakSets (S3 × V4)) = 12 := by
  let e : Fin 2 → V4 := ![(t, 1), (1, t)]
  let coord : Fin 2 → (V4 →* V4) :=
    ![(MonoidHom.inl C2 C2).comp (MonoidHom.fst C2 C2),
      (MonoidHom.inr C2 C2).comp (MonoidHom.snd C2 C2)]
  have c2 : ∀ x : C2, x = 1 ∨ x = t := by decide
  have h := count two_V4 2 e (by decide) (by decide) coord
    (fun k v => by
      obtain ⟨a, b⟩ := v
      fin_cases k
      · change ((a, 1) : V4) ∈ zpowers ((t, 1) : V4)
        rcases c2 a with h | h <;> rw [h]
        · exact one_mem _
        · exact mem_zpowers _
      · change ((1, b) : V4) ∈ zpowers ((1, t) : V4)
        rcases c2 b with h | h <;> rw [h]
        · exact one_mem _
        · exact mem_zpowers _)
    (by decide) (by decide) (by decide)
    (fun S hS h1 => by
      obtain ⟨x, y, xy, hS'⟩ := Finset.card_eq_two.mp hS
      have x1 : x ≠ 1 := fun h => h1 (by rw [hS', h]; exact Finset.mem_insert_self _ _)
      have y1 : y ≠ 1 := fun h => h1 (by
        rw [hS', h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have inj : ∀ x y : V4, x ≠ 1 → y ≠ 1 → x ≠ y → ∀ a b : V4,
          x ^ a.1.toAdd.val * y ^ a.2.toAdd.val = x ^ b.1.toAdd.val * y ^ b.2.toAdd.val →
          a = b := by decide
      have hm : ∀ q : V4 × V4, ∀ a b : V4,
          q.1 ^ (a*b).1.toAdd.val * q.2 ^ (a*b).2.toAdd.val =
          (q.1 ^ a.1.toAdd.val * q.2 ^ a.2.toAdd.val) *
            (q.1 ^ b.1.toAdd.val * q.2 ^ b.2.toAdd.val) := by decide
      let p : V4 × V4 := (x, y)
      let f : V4 →* V4 := MonoidHom.mk'
        (fun a => p.1 ^ a.1.toAdd.val * p.2 ^ a.2.toAdd.val) (hm p)
      refine ⟨MulEquiv.ofBijective f (Finite.injective_iff_bijective.mp
        fun a b => inj x y x1 y1 xy a b), ?_⟩
      have hS'' : Finset.univ.image ![p.1, p.2] = S := by
        rw [hS']
        ext z
        simp [p, Fin.exists_fin_two, eq_comm]
      rw [← hS'']
      congr 1
      funext i
      have v0 : ∀ q : V4 × V4, q.1 ^ (t : C2).toAdd.val * q.2 ^ (1 : C2).toAdd.val = q.1 := by decide
      have v1 : ∀ q : V4 × V4, q.1 ^ (1 : C2).toAdd.val * q.2 ^ (t : C2).toAdd.val = q.2 := by decide
      fin_cases i
      · exact v0 p
      · exact v1 p)
  rw [h, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-- x.grp.series.krull-remak-schmidt.02.solution -/
theorem ex02 : Nat.card (RemakSets (DihedralGroup 6)) = 2 ∧
    Nat.card (RemakSets (S3 × C2 × C2)) = 12 :=
  ⟨(card_remak d6iso).trans countC2, countV4⟩

/-! ### x.grp.series.krull-remak-schmidt.03 -/

/-- x.grp.series.krull-remak-schmidt.03.solution -/
theorem ex03 :
    (∀ (G : Type) [Group G] (H L K : Subgroup G), IsDirectProduct H L → ∀ π : G →* G,
      (∀ h ∈ H, ∀ l ∈ L, π (h * l) = h) → K.map π = H →
      (∀ g, ∃ k ∈ K, π k = π g) ∧ ∀ g, ∃ k ∈ K, ∃ l ∈ L, g = k * l) ∧
    (∀ (G : Type) [Group G] (H L : Subgroup G), IsDirectProduct H L → H ≠ ⊥ →
      ¬ ∀ g, ∃ k ∈ (⊥ : Subgroup G), ∃ l ∈ L, g = k * l) := by
  constructor
  · intro G _ H L K d π hπ hK
    have mem : ∀ g, π g ∈ H ∧ (π g)⁻¹ * g ∈ L := by
      intro g
      obtain ⟨h, hh, l, hl, rfl⟩ := exists_mul d g
      rw [hπ h hh l hl, inv_mul_cancel_left]
      exact ⟨hh, hl⟩
    have step : ∀ g, ∃ k ∈ K, π k = π g := by
      intro g
      have : π g ∈ K.map π := by rw [hK]; exact (mem g).1
      exact this
    refine ⟨step, fun g => ?_⟩
    obtain ⟨k, hk, e⟩ := step g
    have : π (k⁻¹ * g) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
    have l := (mem (k⁻¹ * g)).2
    rw [this, inv_one, one_mul] at l
    exact ⟨k, hk, _, l, (mul_inv_cancel_left _ _).symm⟩
  · intro G _ H L d ne h
    apply ne
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨k, hk, l, hl, e⟩ := h x
    rw [mem_bot] at hk
    rw [hk, one_mul] at e
    have : x ∈ H ⊓ L := ⟨hx, e ▸ hl⟩
    rwa [d.2.2.2] at this

/-! ### x.grp.series.krull-remak-schmidt.04 -/

/-- x.grp.series.krull-remak-schmidt.04.solution -/
theorem ex04 (G : Type*) [Group G] :
    (∀ g : G, MulAut.conj g ∈ centralAut G ↔ (g : G ⧸ center G) ∈ center (G ⧸ center G)) ∧
    ((∀ g : G, MulAut.conj g ∈ centralAut G) ↔ ∀ a b : G ⧸ center G, a * b = b * a) ∧
    (center G = ⊥ → ∀ g : G, MulAut.conj g ∈ centralAut G → MulAut.conj g = 1) ∧
    (∀ g : G, MulAut.conj g ∈ centralAut G ↔ g ∈ upperCentralSeries G 2) ∧
    ((MulAut.conj : G →* MulAut G).range ⊓ centralAut G =
      (upperCentralSeries G 2).map MulAut.conj) := by
  have main : ∀ g : G, MulAut.conj g ∈ centralAut G ↔
      (g : G ⧸ center G) ∈ center (G ⧸ center G) := by
    intro g
    have one : ∀ x : G, x⁻¹ * MulAut.conj g x ∈ center G ↔
        (x : G ⧸ center G) * g = g * x := by
      intro x
      rw [← QuotientGroup.eq_one_iff]
      change ((x⁻¹ * (g * x * g⁻¹) : G) : G ⧸ center G) = 1 ↔ _
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv]
      rw [inv_mul_eq_one, eq_mul_inv_iff_mul_eq]
    rw [mem_center_iff]
    constructor
    · intro h a
      induction a using QuotientGroup.induction_on with
      | _ x => exact (one x).mp (h x)
    · intro h x
      exact (one x).mpr (h x)
  have upper : ∀ g : G, MulAut.conj g ∈ centralAut G ↔ g ∈ upperCentralSeries G 2 := by
    intro g
    rw [show (2 : ℕ) = 1 + 1 from rfl, mem_upperCentralSeries_succ_iff, upperCentralSeries_one]
    constructor
    · intro h y
      have h1 := inv_mem (h y⁻¹)
      have e : (y⁻¹⁻¹ * MulAut.conj g y⁻¹)⁻¹ = ⁅g, y⁆ * (1 : G) := by
        simp only [MulAut.conj_apply, commutatorElement_def]; group
      rw [e, mul_one] at h1
      exact h1
    · intro h x
      have h2 := inv_mem (h x⁻¹)
      have e : (⁅g, x⁻¹⁆)⁻¹ = x⁻¹ * MulAut.conj g x := by
        simp only [MulAut.conj_apply, commutatorElement_def]; group
      rwa [e] at h2
  refine ⟨main, ?_, ?_, upper, ?_⟩
  · simp only [main]
    constructor
    · intro h a b
      induction b using QuotientGroup.induction_on with
      | _ g => exact mem_center_iff.mp (h g) a
    · intro h g
      exact mem_center_iff.mpr fun a => h a _
  · intro hz g h
    ext x
    have := h x
    rw [hz, mem_bot, inv_mul_eq_one] at this
    exact this.symm
  · ext α
    constructor
    · rintro ⟨⟨g, rfl⟩, h⟩
      exact ⟨g, (upper g).mp h, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, rfl⟩, (upper g).mpr hg⟩

/-! ### x.grp.series.krull-remak-schmidt.05 -/

/-- Central automorphisms of a finite group are the injective `id + z`. -/
noncomputable def autEquiv (G : Type) [Group G] [Finite G] :
    {z : G →* center G // Function.Injective (Central.shift z)} ≃ centralAut G := by
  obtain ⟨mx, mn⟩ := conditions_of_finite (G := G) fun H => H.Normal
  refine Equiv.ofBijective (fun z => ⟨MulEquiv.ofBijective (Central.shift z.1)
    ((Central.auto z.1 mx mn).mpr z.2), Central.central z.1⟩) ⟨?_, ?_⟩
  · intro z w h
    apply Subtype.ext
    have h' := congrArg (fun a : centralAut G => (a : MulAut G).toMonoidHom) h
    have : Central.shift z.1 = Central.shift w.1 := MonoidHom.ext fun x => DFunLike.congr_fun h' x
    exact (Central.unique _ (Central.central z.1)).unique rfl this.symm
  · intro α
    obtain ⟨z, hz, _⟩ := Central.unique (α : MulAut G).toMonoidHom α.2
    have hi : Function.Injective (Central.shift z) := by
      rw [hz]; exact (α : MulAut G).injective
    refine ⟨⟨z, hi⟩, Subtype.ext (MulEquiv.ext fun x => ?_)⟩
    exact DFunLike.congr_fun hz x

def powHom {Z : Type*} [Group Z] (p : Z) (h : p ^ 2 = 1) : C2 →* Z :=
  MonoidHom.mk' (fun a => p ^ a.toAdd.val) fun a b => by
    change p ^ (a.toAdd + b.toAdd).val = _
    rw [ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ h).symm

/-- Homomorphisms `G → Z(G)` when they are those of a Klein quotient. -/
noncomputable def kleinHoms {G : Type} [Group G] (ε : G →* V4) (g1 g2 : G)
    (h1 : ε g1 = (t, 1)) (h2 : ε g2 = (1, t)) (exp : ∀ z ∈ center G, z ^ 2 = 1)
    (fac : ∀ z : G →* center G, ∀ x, z x =
      z g1 ^ (ε x).1.toAdd.val * z g2 ^ (ε x).2.toAdd.val) :
    (G →* center G) ≃ center G × center G := by
  have e2 : ∀ p : center G, p ^ 2 = 1 := fun p => Subtype.ext (exp p p.2)
  letI : CommGroup (center G) :=
    { (inferInstance : Group (center G)) with
      mul_comm := fun x y => Subtype.ext (mem_center_iff.mp y.property x) }
  let mk : center G × center G → (G →* center G) := fun q =>
    ((powHom q.1 (e2 _)).coprod (powHom q.2 (e2 _))).comp ε
  have val : ∀ q, mk q g1 = q.1 ∧ mk q g2 = q.2 := by
    intro q
    have a : (t : C2).toAdd.val = 1 := by decide
    have b : (1 : C2).toAdd.val = 0 := by decide
    constructor
    · change q.1 ^ (ε g1).1.toAdd.val * q.2 ^ (ε g1).2.toAdd.val = q.1
      rw [h1]; simp only [a, b, pow_one, pow_zero, mul_one]
    · change q.1 ^ (ε g2).1.toAdd.val * q.2 ^ (ε g2).2.toAdd.val = q.2
      rw [h2]; simp only [a, b, pow_one, pow_zero, one_mul]
  refine ⟨fun z => (z g1, z g2), mk, fun z => ?_, fun q => ?_⟩
  · exact MonoidHom.ext fun x => (fac z x).symm
  · exact Prod.ext (val q).1 (val q).2

lemma fac_of {G : Type} [Group G] (ε : G →* V4) (g1 g2 : G)
    (w : ∀ x, ∃ c, x = g1 ^ (ε x).1.toAdd.val * g2 ^ (ε x).2.toAdd.val * c ∧
      ∀ z : G →* center G, z c = 1) :
    ∀ z : G →* center G, ∀ x, z x =
      z g1 ^ (ε x).1.toAdd.val * z g2 ^ (ε x).2.toAdd.val := by
  intro z x
  obtain ⟨c, hx, hc⟩ := w x
  conv_lhs => rw [hx]
  rw [map_mul, map_mul, map_pow, map_pow, hc, mul_one]

lemma count_klein {G : Type} [Group G] [Finite G] (ε : G →* V4) (g1 g2 : G)
    (h1 : ε g1 = (t, 1)) (h2 : ε g2 = (1, t)) (exp : ∀ z ∈ center G, z ^ 2 = 1)
    (w : ∀ x, ∃ c, x = g1 ^ (ε x).1.toAdd.val * g2 ^ (ε x).2.toAdd.val * c ∧
      ∀ z : G →* center G, z c = 1) (hc : Nat.card (center G) = 2) :
    Nat.card (G →* center G) = 4 := by
  rw [Nat.card_congr (kleinHoms ε g1 g2 h1 h2 exp (fac_of ε g1 g2 w)), Nat.card_prod, hc]

lemma aut_all {G : Type} [Group G] [Finite G]
    (h : ∀ z : G →* center G, ∀ c ∈ center G, z c = 1) :
    Nat.card (centralAut G) = Nat.card (G →* center G) := by
  rw [← Nat.card_congr (autEquiv G)]
  apply Nat.card_congr
  refine Equiv.subtypeUnivEquiv fun z => (Central.inj z).mpr fun c hc ne e => ?_
  rw [h z c hc] at e
  exact ne (inv_eq_one.mp e.symm)

open DihedralGroup in
def eD : DihedralGroup 4 →* V4 :=
  MonoidHom.mk' (fun x => match x with
    | .r i => (t ^ i.val, 1)
    | .sr i => (t ^ i.val, t)) (by decide)

lemma d4 : Nat.card (DihedralGroup 4 →* center (DihedralGroup 4)) = 4 ∧
    Nat.card (centralAut (DihedralGroup 4)) = 4 := by
  have cen : ∀ x : DihedralGroup 4, (∀ g, g * x = x * g) ↔ x = 1 ∨ x = .r 2 := by decide
  have cmem : ∀ x : DihedralGroup 4, x ∈ center _ ↔ x = 1 ∨ x = .r 2 := fun x =>
    mem_center_iff.trans (cen x)
  have exp : ∀ z ∈ center (DihedralGroup 4), z ^ 2 = 1 := by
    intro z hz
    rcases (cmem z).mp hz with rfl | rfl <;> decide
  have kill : ∀ z : DihedralGroup 4 →* center (DihedralGroup 4), z (.r 2) = 1 := by
    intro z
    have : (DihedralGroup.r 2 : DihedralGroup 4) = .r 1 ^ 2 := by decide
    rw [this, map_pow]
    exact Subtype.ext (exp _ (z _).2)
  have w : ∀ x : DihedralGroup 4, ∃ c, x = (.r 1) ^ (eD x).1.toAdd.val *
      (.sr 0) ^ (eD x).2.toAdd.val * c ∧ ∀ z : DihedralGroup 4 →* center (DihedralGroup 4),
        z c = 1 := by
    intro x
    have key : ∀ x : DihedralGroup 4, ∃ c, (c = 1 ∨ c = .r 2) ∧
        x = (.r 1) ^ (eD x).1.toAdd.val * (.sr 0) ^ (eD x).2.toAdd.val * c := by decide
    obtain ⟨c, hc, e⟩ := key x
    refine ⟨c, e, fun z => ?_⟩
    rcases hc with rfl | rfl
    · exact map_one z
    · exact kill z
  have card : Nat.card (center (DihedralGroup 4)) = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight cmem), Nat.card_eq_fintype_card]
    decide
  have h4 := count_klein eD (.r 1) (.sr 0) (by decide) (by decide) exp w card
  refine ⟨h4, (aut_all fun z c hc => ?_).trans h4⟩
  rcases (cmem c).mp hc with rfl | rfl
  · exact map_one z
  · exact kill z

def eQ : QuaternionGroup 2 →* V4 :=
  MonoidHom.mk' (fun x => match x with
    | .a i => (t ^ (show Fin 4 from i).val, 1)
    | .xa i => (t ^ (show Fin 4 from i).val, t)) (by decide)

lemma q8 : Nat.card (QuaternionGroup 2 →* center (QuaternionGroup 2)) = 4 ∧
    Nat.card (centralAut (QuaternionGroup 2)) = 4 := by
  have cen : ∀ x : QuaternionGroup 2, (∀ g, g * x = x * g) ↔ x = 1 ∨ x = .a 2 := by decide
  have cmem : ∀ x : QuaternionGroup 2, x ∈ center _ ↔ x = 1 ∨ x = .a 2 := fun x =>
    mem_center_iff.trans (cen x)
  have exp : ∀ z ∈ center (QuaternionGroup 2), z ^ 2 = 1 := by
    intro z hz
    rcases (cmem z).mp hz with rfl | rfl <;> decide
  have kill : ∀ z : QuaternionGroup 2 →* center (QuaternionGroup 2), z (.a 2) = 1 := by
    intro z
    have : (QuaternionGroup.a 2 : QuaternionGroup 2) = .a 1 ^ 2 := by decide
    rw [this, map_pow]
    exact Subtype.ext (exp _ (z _).2)
  have w : ∀ x : QuaternionGroup 2, ∃ c, x = (.a 1) ^ (eQ x).1.toAdd.val *
      (.xa 0) ^ (eQ x).2.toAdd.val * c ∧
        ∀ z : QuaternionGroup 2 →* center (QuaternionGroup 2), z c = 1 := by
    intro x
    have key : ∀ x : QuaternionGroup 2, ∃ c, (c = 1 ∨ c = .a 2) ∧
        x = (.a 1) ^ (eQ x).1.toAdd.val * (.xa 0) ^ (eQ x).2.toAdd.val * c := by decide
    obtain ⟨c, hc, e⟩ := key x
    refine ⟨c, e, fun z => ?_⟩
    rcases hc with rfl | rfl
    · exact map_one z
    · exact kill z
  have card : Nat.card (center (QuaternionGroup 2)) = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight cmem), Nat.card_eq_fintype_card]
    decide
  have h4 := count_klein eQ (.a 1) (.xa 0) (by decide) (by decide) exp w card
  refine ⟨h4, (aut_all fun z c hc => ?_).trans h4⟩
  rcases (cmem c).mp hc with rfl | rfl
  · exact map_one z
  · exact kill z

def eS : S3 × C2 →* V4 :=
  MonoidHom.mk' (fun x => (if Perm.sign x.1 = 1 then 1 else t, x.2)) (by decide)

lemma s3c2 : Nat.card (S3 × C2 →* center (S3 × C2)) = 4 ∧
    Nat.card (centralAut (S3 × C2)) = 2 := by
  have cmem : ∀ x : S3 × C2, x ∈ center _ ↔ x.1 = 1 := center_S3V
  have exp : ∀ z ∈ center (S3 × C2), z ^ 2 = 1 := by
    intro z hz
    have : ∀ x : S3 × C2, x.1 = 1 → x ^ 2 = 1 := by decide
    exact this z ((cmem z).mp hz)
  have three : ∀ z : S3 × C2 →* center (S3 × C2), ∀ c : S3 × C2, c ^ 3 = 1 → z c = 1 := by
    intro z c hc
    have h3 : z c ^ 3 = 1 := by rw [← map_pow, hc, map_one]
    have h2 : z c ^ 2 = 1 := Subtype.ext (exp _ (z c).2)
    rwa [pow_succ, h2, one_mul] at h3
  have w : ∀ x : S3 × C2, ∃ c, x = (swap 0 1, 1) ^ (eS x).1.toAdd.val *
      (1, t) ^ (eS x).2.toAdd.val * c ∧ ∀ z : S3 × C2 →* center (S3 × C2), z c = 1 := by
    intro x
    have key : ∀ x : S3 × C2, ∃ c : S3 × C2, c ^ 3 = 1 ∧ x = (swap 0 1, 1) ^ (eS x).1.toAdd.val *
      (1, t) ^ (eS x).2.toAdd.val * c := by decide
    obtain ⟨c, hc, e⟩ := key x
    exact ⟨c, e, fun z => three z c hc⟩
  have card : Nat.card (center (S3 × C2)) = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight cmem), Nat.card_eq_fintype_card]
    decide
  have h4 := count_klein eS (swap 0 1, 1) (1, t) (by decide) (by decide) exp w card
  refine ⟨h4, ?_⟩
  let E := kleinHoms eS (swap 0 1, 1) (1, t) (by decide) (by decide) exp (fac_of eS _ _ w)
  have c0 : ((1, t) : S3 × C2) ∈ center (S3 × C2) := (cmem _).mpr rfl
  have inj : ∀ z : S3 × C2 →* center (S3 × C2),
      Function.Injective (Central.shift z) ↔ (E z).2 = 1 := by
    intro z
    rw [Central.inj]
    change _ ↔ z (1, t) = 1
    have two : ∀ x : S3 × C2, x.1 = 1 → x = 1 ∨ x = (1, t) := by decide
    have inv : ((1, t) : S3 × C2)⁻¹ = (1, t) := by decide
    have ne1 : ((1, t) : S3 × C2) ≠ 1 := by decide
    constructor
    · intro h
      have := h _ c0 ne1
      rw [inv] at this
      rcases two _ ((cmem _).mp (z (1, t)).2) with a | a
      · exact Subtype.ext a
      · exact (this a).elim
    · intro h c hc ne
      rcases two c ((cmem c).mp hc) with rfl | rfl
      · exact (ne rfl).elim
      · rw [h, inv]
        exact fun a => ne1 a.symm
  rw [← Nat.card_congr (autEquiv _), Nat.card_congr (Equiv.subtypeEquiv (q := fun p => p.2 = 1) E inj)]
  rw [Nat.card_congr (β := center (S3 × C2))
    ⟨fun p => p.1.1, fun a => ⟨(a, 1), rfl⟩, fun p => Subtype.ext (Prod.ext rfl p.2.symm),
      fun _ => rfl⟩, card]

abbrev A8 := C2 × C4

def abHom (p : A8 × A8) (h : p.1 ^ 2 = 1 ∧ p.2 ^ 4 = 1) : A8 →* A8 :=
  MonoidHom.mk' (fun x => p.1 ^ x.1.toAdd.val * p.2 ^ x.2.toAdd.val) (by
    have key : ∀ p : A8 × A8, p.1 ^ 2 = 1 → p.2 ^ 4 = 1 → ∀ x y : A8,
        p.1 ^ (x*y).1.toAdd.val * p.2 ^ (x*y).2.toAdd.val =
        (p.1 ^ x.1.toAdd.val * p.2 ^ x.2.toAdd.val) *
          (p.1 ^ y.1.toAdd.val * p.2 ^ y.2.toAdd.val) := by decide
    exact key p h.1 h.2)

def abEquiv : (A8 →* A8) ≃ {p : A8 × A8 // p.1 ^ 2 = 1 ∧ p.2 ^ 4 = 1} where
  toFun f := ⟨(f (t, 1), f (1, Multiplicative.ofAdd 1)), by
    have a : ((t, 1) : A8) ^ 2 = 1 := by decide
    have b : ((1, Multiplicative.ofAdd 1) : A8) ^ 4 = 1 := by decide
    exact ⟨by rw [← map_pow, a, map_one], by rw [← map_pow, b, map_one]⟩⟩
  invFun p := abHom p.1 p.2
  left_inv f := by
    ext1 x
    change f (t, 1) ^ x.1.toAdd.val * f (1, Multiplicative.ofAdd 1) ^ x.2.toAdd.val = f x
    have key : ∀ x : A8, (t, 1) ^ x.1.toAdd.val * (1, Multiplicative.ofAdd 1) ^ x.2.toAdd.val = x := by
      decide
    rw [← map_pow, ← map_pow, ← map_mul, key]
  right_inv p := by
    have a : ∀ p : A8 × A8, p.1 ^ (t : C2).toAdd.val * p.2 ^ (1 : C4).toAdd.val = p.1 := by decide
    have b : ∀ p : A8 × A8, p.1 ^ (1 : C2).toAdd.val *
        p.2 ^ (Multiplicative.ofAdd 1 : C4).toAdd.val = p.2 := by decide
    exact Subtype.ext (Prod.ext (a p.1) (b p.1))

lemma c2c4 : Nat.card (A8 →* center A8) = 32 ∧ Nat.card (centralAut A8) = 8 := by
  have top : center A8 = ⊤ := CommGroup.center_eq_top
  have homs : Nat.card (A8 →* center A8) = Nat.card (A8 →* A8) := by
    refine Nat.card_congr ⟨fun f => (center A8).subtype.comp f,
      fun f => f.codRestrict (center A8) (fun x => by rw [top]; trivial), fun f => ?_, fun f => ?_⟩
    · ext1 x; rfl
    · ext1 x; rfl
  have h32 : Nat.card (A8 →* A8) = 32 := by
    rw [Nat.card_congr abEquiv, Nat.card_eq_fintype_card]
    decide
  refine ⟨homs.trans h32, ?_⟩
  have all : centralAut A8 = ⊤ :=
    top_unique fun α _ x => by rw [top]; trivial
  have E : MulAut A8 ≃ {f : A8 →* A8 // Function.Injective f} := by
    refine ⟨fun α => ⟨α.toMonoidHom, α.injective⟩,
      fun f => MulEquiv.ofBijective f.1 (Finite.injective_iff_bijective.mp f.2), fun α => ?_,
      fun f => ?_⟩
    · exact MulEquiv.ext fun _ => rfl
    · exact Subtype.ext (MonoidHom.ext fun _ => rfl)
  rw [all, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr E,
    Nat.card_congr (Equiv.subtypeEquiv (q := fun p => Function.Injective (abHom p.1 p.2)) abEquiv
      (fun f => by
        have : abHom (abEquiv f).1 (abEquiv f).2 = f := abEquiv.left_inv f
        rw [this])), Nat.card_eq_fintype_card]
  decide

/-- x.grp.series.krull-remak-schmidt.05.solution -/
theorem ex05 :
    (Nat.card (DihedralGroup 4 →* center (DihedralGroup 4)) = 4 ∧
      Nat.card (centralAut (DihedralGroup 4)) = 4) ∧
    (Nat.card (QuaternionGroup 2 →* center (QuaternionGroup 2)) = 4 ∧
      Nat.card (centralAut (QuaternionGroup 2)) = 4) ∧
    (Nat.card (S3 × C2 →* center (S3 × C2)) = 4 ∧ Nat.card (centralAut (S3 × C2)) = 2) ∧
    (Nat.card (C2 × C4 →* center (C2 × C4)) = 32 ∧ Nat.card (centralAut (C2 × C4)) = 8) :=
  ⟨d4, q8, s3c2, c2c4⟩

/-! ### x.grp.series.krull-remak-schmidt.06 -/

lemma complements {G : Type*} [Group G] {H K L : Subgroup G} (a : IsDirectProduct H K)
    (b : IsDirectProduct H L) :
    Function.Bijective fun l : L => (⟨proj K H l, (proj_spec
      (show IsDirectProduct K H from ⟨a.2.1, a.1, by rw [sup_comm]; exact a.2.2.1,
        by rw [inf_comm]; exact a.2.2.2⟩) l).1⟩ : K) := by
  have a' : IsDirectProduct K H := ⟨a.2.1, a.1, by rw [sup_comm]; exact a.2.2.1,
    by rw [inf_comm]; exact a.2.2.2⟩
  constructor
  · intro x y h
    have h' : proj K H (x : G) = proj K H y := congrArg Subtype.val h
    have m : (x : G) * (y : G)⁻¹ ∈ H := by
      rw [← proj_eq_one a', map_mul, map_inv, h', mul_inv_cancel]
    have : (x : G) * (y : G)⁻¹ ∈ H ⊓ L :=
      Subgroup.mem_inf.mpr ⟨m, L.mul_mem x.2 (L.inv_mem y.2)⟩
    rw [b.2.2.2, mem_bot, mul_inv_eq_one] at this
    exact Subtype.ext this
  · intro k
    obtain ⟨h, hh, l, hl, e⟩ := exists_mul b (k : G)
    refine ⟨⟨l, hl⟩, Subtype.ext ?_⟩
    change proj K H l = k
    have : l = h⁻¹ * k := by rw [← e, inv_mul_cancel_left]
    rw [this, map_mul, map_inv, (proj_eq_one a').mpr hh, inv_one, one_mul,
      proj_left a' k.2]

/-- x.grp.series.krull-remak-schmidt.06.solution -/
theorem ex06 :
    (∀ (G : Type) [Group G] (H K L : Subgroup G), IsDirectProduct H K → IsDirectProduct H L →
      (∃ f : L →* K, Function.Bijective f ∧ ∀ l : L, (f l : G) = proj K H l) ∧
      Nonempty (K ≃* L)) ∧
    (∃ H K L : Subgroup V4, IsDirectProduct H K ∧ IsDirectProduct H L ∧ K ≠ L) ∧
    (∀ (G H K : Type) [Group G] [Group H] [Group K],
      ∀ (W : Type) [Group W], Cancel.CC W → ∀ (L : Type) [Group L], Nonempty (G ≃* L) →
      Nonempty (G × H ≃* W) → Nonempty (L × K ≃* W) → Nonempty (H ≃* K)) ∧
    (∃ (G : Type) (_ : Group G) (H K H' L : Subgroup G), IsDirectProduct H K ∧
      IsDirectProduct H' L ∧ Nonempty (H ≃* H') ∧ ¬ Nonempty (K ≃* L)) := by
  refine ⟨fun G _ H K L a b => ?_, ?_, fun G H K _ _ _ W _ w L _ e x y => ?_, ?_⟩
  · have h := complements a b
    have a' : IsDirectProduct K H := ⟨a.2.1, a.1, by rw [sup_comm]; exact a.2.2.1,
      by rw [inf_comm]; exact a.2.2.2⟩
    let fn : L → K := fun l => ⟨proj K H l, (proj_spec a' l).1⟩
    let f : L →* K := MonoidHom.mk' fn fun x y => Subtype.ext (map_mul (proj K H) _ _)
    exact ⟨⟨f, h, fun _ => rfl⟩, ⟨(MulEquiv.ofBijective f h).symm⟩⟩
  · have dp : ∀ A B : Subgroup V4, (∀ x : V4, ∃ a ∈ A, ∃ b ∈ B, a * b = x) →
        (∀ x, x ∈ A → x ∈ B → x = 1) → IsDirectProduct A B := by
      intro A B s d
      refine ⟨inferInstance, inferInstance, top_unique fun x _ => ?_,
        eq_bot_iff.mpr fun x hx => d x hx.1 hx.2⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := s x
      exact mul_mem_sup ha hb
    have two : ∀ a : V4, a ^ 2 = 1 := by decide
    have m : ∀ a x : V4, x ∈ zpowers a ↔ ∃ k : Fin 2, a ^ (k : ℕ) = x := fun a x =>
      mem_zp (by omega) (two a)
    refine ⟨zpowers (t, 1), zpowers (1, t), zpowers (t, t), dp _ _ ?_ ?_, dp _ _ ?_ ?_, ?_⟩
    all_goals simp only [ne_eq, SetLike.ext_iff, m]
    · have : ∀ x : V4, ∃ i j : Fin 2, ((t, 1) : V4) ^ (i:ℕ) * (1, t) ^ (j:ℕ) = x := by decide
      intro x
      obtain ⟨i, j, h⟩ := this x
      exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩
    · decide
    · have : ∀ x : V4, ∃ i j : Fin 2, ((t, 1) : V4) ^ (i:ℕ) * (t, t) ^ (j:ℕ) = x := by decide
      intro x
      obtain ⟨i, j, h⟩ := this x
      exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩
    · decide
    · decide
  · exact (Cancel.remak (G := G) (H := H) (K := K)).2.2.2.2 W w L e x y
  · let G := ℕ → C2
    let H : Subgroup G := (Pi.evalMonoidHom (fun _ => C2) 0).ker
    let K : Subgroup G := {
      carrier := {f | ∀ n, f (n + 1) = 1}
      one_mem' := fun _ => rfl
      mul_mem' := fun {a b} ha hb n => by
        change a (n+1) * b (n+1) = 1
        rw [ha n, hb n, one_mul]
      inv_mem' := fun {a} ha n => by
        change (a (n+1))⁻¹ = 1
        rw [ha n, inv_one] }
    have dp : IsDirectProduct H K := by
      refine ⟨inferInstance, inferInstance, top_unique fun f _ => ?_, eq_bot_iff.mpr ?_⟩
      · let a : G := fun n => if n = 0 then 1 else f n
        let b : G := fun n => if n = 0 then f 0 else 1
        have e : f = a * b := by
          funext n
          change f n = (if n = 0 then 1 else f n) * (if n = 0 then f 0 else 1)
          split <;> simp [*]
        have ha : a ∈ H := rfl
        have hb : b ∈ K := fun _ => rfl
        rw [e]
        exact mul_mem_sup ha hb
      · rintro f ⟨h0, h1⟩
        rw [mem_bot]
        funext n
        cases n with
        | zero => exact h0
        | succ n => exact h1 n
    have dp' : IsDirectProduct (⊤ : Subgroup G) ⊥ :=
      ⟨inferInstance, inferInstance, by simp, by simp⟩
    let s : G →* H := {
      toFun := fun f => ⟨fun n => match n with | 0 => 1 | m + 1 => f m, rfl⟩
      map_one' := Subtype.ext (funext fun n => by cases n <;> rfl)
      map_mul' := fun a b => Subtype.ext (funext fun n => by
        cases n
        · exact (one_mul (1 : C2)).symm
        · rfl) }
    have sb : Function.Bijective s := by
      constructor
      · intro a b h
        funext n
        exact congrFun (congrArg Subtype.val h) (n + 1)
      · intro f
        refine ⟨fun n => f.1 (n + 1), Subtype.ext (funext fun n => ?_)⟩
        cases n with
        | zero => exact f.2.symm
        | succ n => rfl
    refine ⟨G, inferInstance, H, K, ⊤, ⊥, dp, dp',
      ⟨(MulEquiv.ofBijective s sb).symm.trans Subgroup.topEquiv.symm⟩, ?_⟩
    rintro ⟨e⟩
    let k : K := ⟨fun n => if n = 0 then t else 1, fun _ => rfl⟩
    have : k = 1 := e.injective (Subsingleton.elim _ _)
    have := congrFun (congrArg Subtype.val this) 0
    exact (by decide : t ≠ 1) this

/-! ### x.grp.series.krull-remak-schmidt.07 -/

/-- x.grp.series.krull-remak-schmidt.07.solution -/
theorem ex07 :
    ¬ Nonempty (C2 × DihedralGroup 4 ≃* C2 × QuaternionGroup 2) ∧
    Nonempty (DihedralGroup 6 × C3 ≃* S3 × C6) := by
  constructor
  · rintro ⟨e⟩
    have h : Nat.card {x : C2 × DihedralGroup 4 // x ^ 2 = 1} =
        Nat.card {x : C2 × QuaternionGroup 2 // x ^ 2 = 1} :=
      Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun x => by
        change x ^ 2 = 1 ↔ e x ^ 2 = 1
        rw [← map_pow, map_eq_one_iff _ e.injective])
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    revert h
    decide
  · let f : C6 →* C2 × C3 := MonoidHom.mk' (fun a =>
      (Multiplicative.ofAdd ((a.toAdd.val : ℕ) : ZMod 2),
        Multiplicative.ofAdd ((a.toAdd.val : ℕ) : ZMod 3))) (by decide)
    have fb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨show Function.Injective f by decide, by decide⟩
    exact ⟨(MulEquiv.prodCongr d6iso (MulEquiv.refl C3)).trans
      (MulEquiv.prodAssoc.trans
        (MulEquiv.prodCongr (MulEquiv.refl S3) (MulEquiv.ofBijective f fb).symm))⟩

/-! ### x.grp.series.krull-remak-schmidt.08 -/

lemma pow_val {X : Type*} [Monoid X] {n : ℕ} [NeZero n] {x : X} (h : x ^ n = 1)
    (a b : ZMod n) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ h).symm

def cyc (X : Type*) [Group X] (n : ℕ) [NeZero n] [Fact (1 < n)] :
    (Multiplicative (ZMod n) →* X) ≃ {x : X // x ^ n = 1} := by
  have gen : ∀ a : Multiplicative (ZMod n), Multiplicative.ofAdd (1 : ZMod n) ^ (ZMod.val (n := n) (Multiplicative.toAdd a)) = a := by
    intro a
    apply Multiplicative.toAdd.injective
    simp
  have gn : Multiplicative.ofAdd (1 : ZMod n) ^ n = 1 := by
    apply Multiplicative.toAdd.injective
    simp
  refine ⟨fun f => ⟨f (Multiplicative.ofAdd 1), by rw [← map_pow, gn, map_one]⟩,
    fun x => MonoidHom.mk' (fun a => x.1 ^ (ZMod.val (n := n) (Multiplicative.toAdd a))) fun a b => pow_val x.2 _ _,
    fun f => ?_, fun x => ?_⟩
  · refine MonoidHom.ext fun a => ?_
    change f (Multiplicative.ofAdd 1) ^ (ZMod.val (n := n) (Multiplicative.toAdd a)) = f a
    rw [← map_pow, gen]
  · apply Subtype.ext
    change x.1 ^ (1 : ZMod n).val = x.1
    rw [ZMod.val_one, pow_one]

def klein (X : Type*) [Group X] :
    (V4 →* X) ≃ {p : X × X // p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1 ∧ p.1 * p.2 = p.2 * p.1} := by
  have a : ((t, 1) : V4) ^ 2 = 1 := by decide
  have b : ((1, t) : V4) ^ 2 = 1 := by decide
  have c : ((t, 1) : V4) * (1, t) = (1, t) * (t, 1) := by decide
  refine ⟨fun f => ⟨(f (t, 1), f (1, t)), by rw [← map_pow, a, map_one],
      by rw [← map_pow, b, map_one], by rw [← map_mul, c, map_mul]⟩,
    fun p => MonoidHom.mk' (fun x => p.1.1 ^ x.1.toAdd.val * p.1.2 ^ x.2.toAdd.val) fun x y => ?_,
    fun f => ?_, fun p => ?_⟩
  · have cm : Commute p.1.1 p.1.2 := p.2.2.2
    change p.1.1 ^ (x.1.toAdd + y.1.toAdd).val * p.1.2 ^ (x.2.toAdd + y.2.toAdd).val = _
    rw [pow_val p.2.1, pow_val p.2.2.1]
    exact (cm.pow_pow _ _).mul_mul_mul_comm _ _
  · ext1 x
    change f (t, 1) ^ x.1.toAdd.val * f (1, t) ^ x.2.toAdd.val = f x
    have key : ∀ x : V4, (t, 1) ^ x.1.toAdd.val * (1, t) ^ x.2.toAdd.val = x := by decide
    rw [← map_pow, ← map_pow, ← map_mul, key]
  · have u : (t : C2).toAdd.val = 1 := by decide
    have o : (1 : C2).toAdd.val = 0 := by decide
    apply Subtype.ext
    apply Prod.ext
    · change p.1.1 ^ (t : C2).toAdd.val * p.1.2 ^ (1 : C2).toAdd.val = p.1.1
      rw [u, o, pow_one, pow_zero, mul_one]
    · change p.1.1 ^ (1 : C2).toAdd.val * p.1.2 ^ (t : C2).toAdd.val = p.1.2
      rw [u, o, pow_one, pow_zero, one_mul]

/-- x.grp.series.krull-remak-schmidt.08.solution -/
theorem ex08 :
    Nat.card (C2 →* C2 × DihedralGroup 4) = 12 ∧ Nat.card (C2 →* C2 × QuaternionGroup 2) = 4 ∧
    Nat.card (C4 →* C2 × DihedralGroup 4) = 16 ∧ Nat.card (C4 →* C2 × QuaternionGroup 2) = 16 ∧
    Nat.card (V4 →* C2 × DihedralGroup 4) = 112 ∧ Nat.card (V4 →* C2 × QuaternionGroup 2) = 16 := by
  have : Fact (1 < 4) := ⟨by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_congr (cyc _ 2), Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_congr (cyc _ 2), Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_congr (cyc _ 4), Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_congr (cyc _ 4), Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_congr (klein _), Nat.card_eq_fintype_card]; decide +kernel
  · rw [Nat.card_congr (klein _), Nat.card_eq_fintype_card]; decide +kernel

/-! ### x.grp.series.krull-remak-schmidt.09 -/

lemma remak_pair {G : Type} [Group G] {A B : Subgroup G} (d : IsDirectProduct A B)
    (a : Indecomposable A) (b : Indecomposable B) : IsRemak ![A, B] := by
  refine ⟨fun i => ?_, fun i => ?_, ?_, top_unique ?_⟩
  · fin_cases i
    exacts [d.1, d.2.1]
  · fin_cases i
    exacts [a, b]
  · rw [iSupIndep_pair (i := 0) (j := 1) (by decide) (by decide)]
    exact disjoint_iff.mpr d.2.2.2
  · rw [← d.2.2.1]
    exact sup_le (le_iSup ![A, B] 0) (le_iSup ![A, B] 1)

lemma dp_comm {G : Type*} [CommGroup G] {A B : Subgroup G} (s : ∀ x : G, ∃ a ∈ A, ∃ b ∈ B, a * b = x)
    (d : ∀ x, x ∈ A → x ∈ B → x = 1) : IsDirectProduct A B := by
  refine ⟨inferInstance, inferInstance, top_unique fun x _ => ?_,
    eq_bot_iff.mpr fun x hx => d x hx.1 hx.2⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := s x
  exact mul_mem_sup ha hb

lemma v4_two (a x : V4) : x ∈ zpowers a ↔ ∃ k : Fin 2, a ^ (k : ℕ) = x := by
  have two : ∀ a : V4, a ^ 2 = 1 := by decide
  exact mem_zp (by omega) (two a)

lemma v4_indec (a : V4) (ha : a ≠ 1) : Indecomposable (zpowers a) := by
  refine indec_sub _ a ha (mem_zpowers _) fun x hx hx1 => Or.inl ?_
  obtain ⟨k, rfl⟩ := (v4_two _ _).mp hx
  fin_cases k
  · exact (hx1 (pow_zero a)).elim
  · exact pow_one a

lemma v4_dp (a b : V4) (s : ∀ x : V4, ∃ i j : Fin 2, a ^ (i:ℕ) * b ^ (j:ℕ) = x)
    (d : ∀ x, (∃ k : Fin 2, a ^ (k : ℕ) = x) → (∃ k : Fin 2, b ^ (k : ℕ) = x) → x = 1) :
    IsDirectProduct (zpowers a) (zpowers b) := by
  refine dp_comm (fun x => ?_) fun x h h' => d x ((v4_two _ _).mp h) ((v4_two _ _).mp h')
  obtain ⟨i, j, h⟩ := s x
  exact ⟨_, pow_mem (mem_zpowers a) _, _, pow_mem (mem_zpowers b) _, h⟩

set_option synthInstance.maxSize 1000 in
lemma v4_all : ∀ a b x : V4, a ≠ 1 → b ≠ 1 → b ≠ a → x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
  decide

set_option synthInstance.maxSize 1000 in
lemma v4_meet : ∀ S S' : Finset V4, 2 ≤ S.card → 2 ≤ S'.card → (1 : V4) ∉ S → (1 : V4) ∉ S' →
    ∃ a ∈ S, a ∈ S' := by decide

lemma v4_share (R R' : RemakSets V4) : (R.1 ∩ R'.1).Nonempty := by
  have dec : ¬ Indecomposable (⊤ : Subgroup V4) := by
    intro h
    have h' := indecomposable_of_equiv Subgroup.topEquiv h
    refine h'.2 ⟨zpowers (t, 1), zpowers (1, t), ?_, ?_, v4_dp _ _ (by decide) (by decide)⟩
    · rw [Ne, zpowers_eq_bot]; decide
    · rw [Ne, zpowers_eq_bot]; decide
  have big : ∀ R : RemakSets V4, ∃ S : Finset V4, 2 ≤ S.card ∧ (1 : V4) ∉ S ∧
      ∀ a ∈ S, zpowers a ∈ R.1 := by
    rintro ⟨_, r, H, hH, rfl⟩
    have cyc : ∀ i, ∃ a : V4, a ≠ 1 ∧ H i = zpowers a := by
      intro i
      obtain ⟨⟨a, ha⟩, h1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (hH.ne_bot i)
      have a1 : a ≠ 1 := fun e => h1 (Subtype.ext e)
      refine ⟨a, a1, le_antisymm (fun b hb => ?_) (zpowers_le.mpr ha)⟩
      by_contra hn
      have b1 : b ≠ 1 := fun e => hn (e ▸ one_mem _)
      have ba : b ≠ a := fun e => hn (e ▸ mem_zpowers _)
      have all := v4_all
      have : H i = ⊤ := by
        refine top_unique fun x _ => ?_
        rcases all a b x a1 b1 ba with h | h | h | h <;> rw [h]
        exacts [one_mem _, ha, hb, mul_mem ha hb]
      exact dec (this ▸ hH.indecomposable i)
    choose f f1 fH using cyc
    have gen : ∀ i, ∃ j, H j ≠ H i := by
      intro i
      by_contra h
      push Not at h
      have : H i = ⊤ := top_unique (hH.generate ▸ iSup_le fun j => (h j).le)
      exact dec (this ▸ hH.indecomposable i)
    have ne : Nonempty (Fin r) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := hH.generate
      rw [iSup_of_empty] at this
      exact bot_ne_top this
    obtain ⟨i⟩ := ne
    obtain ⟨j, hj⟩ := gen i
    have fne : f j ≠ f i := fun e => hj (by rw [fH i, fH j, e])
    refine ⟨{f i, f j}, ?_, ?_, ?_⟩
    · rw [Finset.card_pair fne.symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(f1 i).symm, (f1 j).symm⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with h | h
      · exact ⟨i, h ▸ fH i⟩
      · exact ⟨j, (Finset.mem_singleton.mp h) ▸ fH j⟩
  obtain ⟨S, c, o, m⟩ := big R
  obtain ⟨S', c', o', m'⟩ := big R'
  have key := v4_meet
  obtain ⟨a, ha, ha'⟩ := key S S' c c' o o'
  exact ⟨_, m a ha, m' a ha'⟩

def a0 : A8 := (t, 1)
def b0 : A8 := (1, Multiplicative.ofAdd 1)

lemma c2c4_disjoint : ∃ R R' : RemakSets (C2 × C4), R.1 ∩ R'.1 = ∅ ∧
    R.1 = {zpowers a0, zpowers b0} ∧ R'.1 = {zpowers (a0 * b0 ^ 2), zpowers (a0 * b0)} := by
  have four : ∀ a : A8, a ^ 4 = 1 := by decide
  have m : ∀ a x : A8, x ∈ zpowers a ↔ ∃ k : Fin 4, a ^ (k : ℕ) = x := fun a x =>
    mem_zp (by omega) (four a)
  have indec : ∀ a z : A8, z ≠ 1 → (∃ k : Fin 4, a ^ (k : ℕ) = z) →
      (∀ k : Fin 4, a ^ (k:ℕ) ≠ 1 → a ^ (k:ℕ) = z ∨ (a ^ (k:ℕ)) ^ 2 = z) →
      Indecomposable (zpowers a) := by
    intro a z hz hm h
    refine indec_sub _ z hz ((m _ _).mpr hm) fun x hx hx1 => ?_
    obtain ⟨k, rfl⟩ := (m _ _).mp hx
    exact h k hx1
  have dp : ∀ a b : A8, (∀ x : A8, ∃ i j : Fin 4, a ^ (i:ℕ) * b ^ (j:ℕ) = x) →
      (∀ x, (∃ k : Fin 4, a ^ (k : ℕ) = x) → (∃ k : Fin 4, b ^ (k : ℕ) = x) → x = 1) →
      IsDirectProduct (zpowers a) (zpowers b) := by
    intro a b s d
    refine dp_comm (fun x => ?_) fun x h h' => d x ((m _ _).mp h) ((m _ _).mp h')
    obtain ⟨i, j, h⟩ := s x
    exact ⟨_, pow_mem (mem_zpowers a) _, _, pow_mem (mem_zpowers b) _, h⟩
  have R1 : IsRemak ![zpowers a0, zpowers b0] :=
    remak_pair (dp _ _ (by decide) (by decide))
      (indec a0 a0 (by decide) (by decide) (by decide))
      (indec b0 (b0 ^ 2) (by decide) (by decide) (by decide))
  have R2 : IsRemak ![zpowers (a0 * b0 ^ 2), zpowers (a0 * b0)] :=
    remak_pair (dp _ _ (by decide) (by decide))
      (indec (a0 * b0 ^ 2) (a0 * b0 ^ 2) (by decide) (by decide) (by decide))
      (indec (a0 * b0) (b0 ^ 2) (by decide) (by decide) (by decide))
  have range2 : ∀ A B : Subgroup A8, Set.range ![A, B] = {A, B} := by
    intro A B
    simp [Set.pair_comm]
  refine ⟨⟨_, 2, _, R1, range2 _ _⟩, ⟨_, 2, _, R2, range2 _ _⟩, ?_, rfl, rfl⟩
  have ne : ∀ a b : A8, (¬ ∃ k : Fin 4, b ^ (k : ℕ) = a) → zpowers a ≠ zpowers b := by
    intro a b h e
    exact h ((m _ _).mp (e ▸ mem_zpowers a))
  rw [Set.eq_empty_iff_forall_notMem]
  rintro X ⟨h, h'⟩
  change X ∈ ({zpowers a0, zpowers b0} : Set (Subgroup A8)) at h
  change X ∈ ({zpowers (a0 * b0 ^ 2), zpowers (a0 * b0)} : Set (Subgroup A8)) at h'
  rcases h with rfl | rfl <;> rcases h' with h' | h'
  all_goals exact ne _ _ (by decide) h'

/-- x.grp.series.krull-remak-schmidt.09.solution -/
theorem ex09 :
    (∀ (G : Type) [Group G] [Finite G], Finite (RemakSets G)) ∧
    ((∃ R R' : RemakSets (C2 × C4), R.1 ∩ R'.1 = ∅ ∧
        R.1 = {zpowers a0, zpowers b0} ∧ R'.1 = {zpowers (a0 * b0 ^ 2), zpowers (a0 * b0)}) ∧
      (∀ R R' : RemakSets V4, (R.1 ∩ R'.1).Nonempty)) ∧
    (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
      Nonempty (G × G × G ≃* H × H × H) → Nonempty (G ≃* H)) ∧
    (∀ (G : Type) [Group G] (α : MulAut G), α ∈ centralAut G →
      ∀ x y : G, α (x * y * x⁻¹ * y⁻¹) = x * y * x⁻¹ * y⁻¹) ∧
    (∃ H L K : Subgroup V4, IsDirectProduct H L ∧ Indecomposable H ∧ Indecomposable K ∧
      IsDirectFactor K ∧ Nonempty (K ≃* H) ∧ ¬ IsDirectProduct K L) ∧
    (∀ (G : Type) [Group G] [Finite G], center G = ⊥ → ∀ (α : MulAut G) (r : ℕ)
      (H : Fin r → Subgroup G), IsRemak H →
      Set.range (fun i => (H i).map α.toMonoidHom) = Set.range H) := by
  refine ⟨fun G _ _ => finite_remak G, ⟨c2c4_disjoint, v4_share⟩, ?_, ?_, ?_, ?_⟩
  · intro G H _ _ _ _ ⟨e⟩
    have three : ∀ (X : Type) [Group X], Nonempty ((Fin 3 → X) ≃* X × X × X) := by
      intro X _
      refine ⟨{
        toFun := fun f => (f 0, f 1, f 2)
        invFun := fun p => ![p.1, p.2.1, p.2.2]
        left_inv := fun f => by funext i; fin_cases i <;> rfl
        right_inv := fun p => rfl
        map_mul' := fun _ _ => rfl }⟩
    obtain ⟨a⟩ := three G
    obtain ⟨b⟩ := three H
    exact (Cancel.homs (G := G) (H := H) (K := H)).2 3 (by omega) ⟨a.trans (e.trans b.symm)⟩
  · intro G _ α hα x y
    have c : ∀ g : G, ∃ z ∈ center G, α g = g * z := fun g =>
      ⟨g⁻¹ * α g, hα g, (mul_inv_cancel_left _ _).symm⟩
    obtain ⟨z, hz, ez⟩ := c x
    obtain ⟨w, hw, ew⟩ := c y
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ez, ew]
    have cz := fun g => mem_center_iff.mp hz g
    have cw := fun g => mem_center_iff.mp hw g
    have i1 : (x * z)⁻¹ = z⁻¹ * x⁻¹ := mul_inv_rev _ _
    have i2 : (y * w)⁻¹ = w⁻¹ * y⁻¹ := mul_inv_rev _ _
    have k1 : x * z * (y * w) = x * y * (z * w) := by
      rw [mul_assoc x, ← mul_assoc z, ← cz y]
      simp only [mul_assoc]
    have zw : z * w ∈ center G := mul_mem hz hw
    have k2 : (z * w) * (z⁻¹ * x⁻¹) = x⁻¹ * w := by
      rw [← mul_assoc, cw z, mul_inv_cancel_right, ← cw x⁻¹]
    rw [i1, i2, k1, mul_assoc (x * y), k2, mul_assoc, mul_assoc x⁻¹, mul_inv_cancel_left,
      ← mul_assoc]
  · have d : IsDirectProduct (zpowers ((t, 1) : V4)) (zpowers ((1, t) : V4)) :=
      v4_dp _ _ (by decide) (by decide)
    have d' : IsDirectProduct (zpowers ((1, t) : V4)) (zpowers ((t, 1) : V4)) :=
      v4_dp _ _ (by decide) (by decide)
    have iH := v4_indec (t, 1) (by decide)
    have iK := v4_indec (1, t) (by decide)
    refine ⟨_, _, _, d, iH, iK, ⟨_, d'⟩, ?_, ?_⟩
    · have c : ∀ a : V4, a ≠ 1 → Nat.card (zpowers a) = 2 := by
        intro a ha
        have two : ∀ a : V4, a ^ 2 = 1 := by decide
        rw [Nat.card_zpowers]
        exact orderOf_eq_prime (two a) ha
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact ⟨mulEquivOfPrimeCardEq (c _ (by decide)) (c _ (by decide))⟩
    · intro h
      have := h.2.2.2
      rw [inf_idem, zpowers_eq_bot] at this
      exact (by decide : ((1, t) : V4) ≠ 1) this
  · intro G _ _ hz α r H hH
    exact (Arche.Lessons.Astra.SeriesKrullRemakSchmidt2.Centreless.certificate hz).2.2 _ H
      (isRemak_map hH α) hH

end Arche.Lessons.Sol.L7.B04
