import Arche.Lessons.CertFour.AbFinite.LiftCosets
import Arche.Lessons.CertFour.AbFinite.InvariantFactors

namespace Arche.Lessons.Astra.AbelianInvariantFactors1.Exponent

open Arche.Lessons.CertFour.AbFinite.InvariantFactors
open Subgroup Monoid

noncomputable section

universe u

variable {G : Type u} [CommGroup G] [Finite G]

omit [Finite G] in
lemma split {P : Type} [CommGroup P] {u : G} (e : P ≃* (G ⧸ zpowers u))
    (s : P →* G) (hs : ∀ x, QuotientGroup.mk' (zpowers u) (s x) = e x) :
    Nonempty (G ≃* P × zpowers u) := by
  let m : P × zpowers u →* G :=
    { toFun := fun x => s x.1 * x.2.val
      map_one' := by simp
      map_mul' := fun x y => by simp [mul_mul_mul_comm] }
  have coset (x : P × zpowers u) : QuotientGroup.mk' (zpowers u) (m x) = e x.1 := by
    change QuotientGroup.mk' (zpowers u) (s x.1 * x.2.val) = _
    rw [map_mul,hs,QuotientGroup.mk'_apply,(QuotientGroup.eq_one_iff _).mpr x.2.property,mul_one]
  refine ⟨(MulEquiv.ofBijective m ⟨?_,?_⟩).symm⟩
  · rintro ⟨x,a⟩ ⟨y,b⟩ h
    have eq : x = y := e.injective <| (coset (x,a)).symm.trans
      ((congrArg (QuotientGroup.mk' (zpowers u)) h).trans (coset (y,b)))
    subst y
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel (show s x * a.val = s x * b.val from h)))
  · intro g
    obtain ⟨x,hx⟩ := e.surjective (QuotientGroup.mk' (zpowers u) g)
    have mem : (s x)⁻¹ * g ∈ zpowers u := by
      rw [← QuotientGroup.eq_one_iff,← QuotientGroup.mk'_apply,map_mul,map_inv,hs,hx,
        inv_mul_cancel]
    exact ⟨(x,⟨_,mem⟩),mul_inv_cancel_left _ _⟩

omit [Finite G] in
lemma assemble {r : ℕ} {d : Fin r → ℕ} {u : G}
    (e : (∀ i, C (d i)) ≃* (G ⧸ zpowers u))
    (f : ∀ i, C (d i) →* G)
    (hf : ∀ i x, QuotientGroup.mk' (zpowers u) (f i x) = e (Pi.mulSingle i x)) :
    Nonempty (G ≃* (∀ i, C (d i)) × zpowers u) := by
  let s : (∀ i, C (d i)) →* G :=
    { toFun := fun x => ∏ i, f i (x i)
      map_one' := by simp
      map_mul' := fun x y => by simp [Finset.prod_mul_distrib] }
  apply split e s
  intro x
  change QuotientGroup.mk' (zpowers u) (∏ i, f i (x i)) = _
  rw [map_prod]
  simp_rw [hf]
  rw [← map_prod,Finset.univ_prod_mulSingle]

lemma lift_factor {u : G} (hu : orderOf u = exponent G) {n : ℕ}
    (j : C n →* (G ⧸ zpowers u)) (hj : Function.Injective j) :
    n ∣ exponent G ∧ ∃ f : C n →* G, ∀ x, QuotientGroup.mk' (zpowers u) (f x) = j x := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_generator (α := C n)
  have ord : orderOf a = n :=
    (orderOf_eq_card_of_forall_mem_zpowers ha).trans (Nat.card_zmod n)
  obtain ⟨b,hb⟩ := QuotientGroup.mk_surjective (j a)
  have h : orderOf (b : G ⧸ zpowers u) = n := by rw [hb,orderOf_injective j hj,ord]
  obtain ⟨dvd,c,hc,oc⟩ :=
    Arche.Lessons.CertFour.AbFinite.LiftCosets.lift_coset u hu b n h
  have pow (x : C n) : ∃ k : ℤ, a ^ k = x := mem_zpowers_iff.mp (ha x)
  choose k hk using pow
  have agree (x y : ℤ) (he : a ^ x = a ^ y) : c ^ x = c ^ y := by
    rwa [zpow_eq_zpow_iff_modEq,oc,← ord,← zpow_eq_zpow_iff_modEq]
  let f : C n →* G :=
    { toFun := fun x => c ^ k x
      map_one' := (agree (k 1) 0 (by rw [hk,zpow_zero])).trans (zpow_zero _)
      map_mul' := fun x y => by
        rw [← zpow_add]
        exact agree _ _ (by rw [zpow_add,hk,hk,hk]) }
  refine ⟨dvd,f,fun x => ?_⟩
  change QuotientGroup.mk' (zpowers u) (c ^ k x) = _
  rw [map_zpow,QuotientGroup.mk'_apply,hc,hb,← map_zpow,hk]

def Chain (G : Type u) [CommGroup G] : Prop :=
  ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, 1 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
    Nonempty (G ≃* ∀ i, C (d i))

lemma extend [Nontrivial G] {u : G} (hu : orderOf u = exponent G)
    (ih : Chain (G ⧸ zpowers u)) : Chain G := by
  obtain ⟨r,d,hpos,hdiv,⟨iso⟩⟩ := ih
  let e := iso.symm
  have lift (i : Fin r) : d i ∣ exponent G ∧
      ∃ f : C (d i) →* G, ∀ x, QuotientGroup.mk' (zpowers u) (f x) = e (Pi.mulSingle i x) :=
    lift_factor hu (e.toMonoidHom.comp (MonoidHom.mulSingle (fun i => C (d i)) i))
      (e.injective.comp (Pi.mulSingle_injective (M := fun j => C (d j)) i))
  choose f hf using fun i => (lift i).2
  obtain ⟨t⟩ := assemble e f hf
  let v : zpowers u ≃* C (exponent G) := mulEquivOfCyclicCardEq
    ((Nat.card_zpowers u).trans (hu.trans (Nat.card_zmod _).symm))
  let D : Fin (r+1) → ℕ := Fin.snoc (α := fun _ => ℕ) d (exponent G)
  have dc (i : Fin r) : D i.castSucc = d i := Fin.snoc_castSucc (α := fun _ => ℕ) _ _ i
  have dl : D (Fin.last r) = exponent G := Fin.snoc_last (α := fun _ => ℕ) _ _
  obtain ⟨s⟩ := snoc_equiv d _ D dc dl
  refine ⟨r+1,D,fun i => ?_,fun i j => ?_,
    ⟨t.trans (((MulEquiv.refl _).prodCongr v).trans s)⟩⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [dl]; exact one_lt_exponent
    · rw [dc]; exact hpos j
  · refine Fin.lastCases (fun _ => ?_) (fun j' => ?_) j
    · refine Fin.lastCases dvd_rfl (fun i' => ?_) i
      rw [dl,dc]
      exact (lift i').1
    · refine Fin.lastCases (fun h => ?_) (fun i' h => ?_) i
      · exact absurd h (not_le.mpr (Fin.castSucc_lt_last j'))
      · rw [dc,dc]; exact hdiv _ _ (Fin.castSucc_le_castSucc_iff.mp h)

theorem exists_chain (G : Type u) [CommGroup G] [Finite G] :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, 1 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
      Nonempty (G ≃* ∀ i, C (d i)) := by
  suffices all : ∀ n : ℕ, ∀ (H : Type u) [CommGroup H] [Finite H], Nat.card H = n → Chain H from
    all _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H _ _ hn
    rcases subsingleton_or_nontrivial H with hs|ht
    · refine ⟨0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,?_⟩
      exact ⟨MulEquiv.ofBijective (1 : H →* ∀ i : Fin 0, C (Fin.elim0 i)) ⟨fun _ _ _ => Subsingleton.elim _ _,
        fun _ => ⟨1,Subsingleton.elim _ _⟩⟩⟩
    obtain ⟨u,hu⟩ := exists_orderOf_eq_exponent (G := H) ExponentExists.of_finite
    have order : Nat.card (zpowers u) * Nat.card (H ⧸ zpowers u) = Nat.card H :=
      (zpowers u).card_mul_index
    have smaller : Nat.card (H ⧸ zpowers u) < n := by
      rw [← hn,← order,Nat.card_zpowers,hu]
      exact lt_mul_of_one_lt_left Nat.card_pos one_lt_exponent
    exact extend hu (ih _ smaller _ rfl)


end
end Arche.Lessons.Astra.AbelianInvariantFactors1.Exponent
