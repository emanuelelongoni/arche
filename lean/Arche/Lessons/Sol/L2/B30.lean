import Arche.Lessons.Astra.AbelianFiniteStructure1.Isomorphism
import Arche.Lessons.Astra.ClassificationOrder1.Partitions
import Mathlib

/-!
Certificates for the solutions of exercises 13 to 20 of the lesson on sets, families and multisets.
-/

namespace Arche.Lessons.Sol.L2.B30

open Equiv MulAction

/-! ## Exercise 13 -/

section Thirteen

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The cycles of `σ`, fixed points included: the orbits of the group it generates. -/
abbrev Cyc (σ : Perm α) := orbitRel.Quotient (Subgroup.zpowers σ) α

noncomputable instance (σ : Perm α) : Fintype (Cyc σ) := Fintype.ofFinite _

noncomputable abbrev len (σ : Perm α) (ω : Cyc σ) : ℕ := Nat.card ω.orbit

/-- Multisets of values agree exactly when there is a value-preserving bijection. -/
lemma pairing_iff {I J : Type*} [Fintype I] [Fintype J] (f : I → ℕ) (g : J → ℕ) :
    (∃ e : I ≃ J, ∀ i, g (e i) = f i) ↔
      Finset.univ.val.map f = Finset.univ.val.map g := by
  classical
  constructor
  · rintro ⟨e, he⟩
    have h : (Finset.univ : Finset J) = Finset.univ.map e.toEmbedding :=
      (Finset.map_univ_equiv e).symm
    rw [h, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => (he i).symm
  · intro h
    have card (n : ℕ) : Fintype.card {i // f i = n} = Fintype.card {j // g j = n} := by
      have := congrArg (Multiset.count n) h
      rw [Multiset.count_map, Multiset.count_map] at this
      rw [Fintype.card_subtype, Fintype.card_subtype]
      simpa only [Finset.card_def, Finset.filter_val, eq_comm] using this
    let m (n : ℕ) : {i // f i = n} ≃ {j // g j = n} := Fintype.equivOfCardEq (card n)
    refine ⟨(sigmaFiberEquiv f).symm.trans ((sigmaCongrRight m).trans (sigmaFiberEquiv g)), ?_⟩
    intro i
    exact (m (f i) ⟨i, rfl⟩).2

omit [DecidableEq α] in
lemma orbit_transport (σ τ : Perm α) (x y : α)
    (h : Nat.card (orbit (Subgroup.zpowers σ) x) = Nat.card (orbit (Subgroup.zpowers τ) y)) :
    ∃ E : orbit (Subgroup.zpowers σ) x ≃ orbit (Subgroup.zpowers τ) y,
      ∀ z z' : orbit (Subgroup.zpowers σ) x, (z' : α) = σ z → (E z' : α) = τ (E z) := by
  classical
  have key (ρ : Perm α) (a : α) (k : ℤ) :
      (((orbitZPowersEquiv ρ a).symm (k : ZMod (Function.minimalPeriod (ρ • ·) a))) : α)
        = (ρ ^ k) a := by
    have : NeZero (Function.minimalPeriod (ρ • ·) a) := by
      rw [minimalPeriod_eq_card]
      exact ⟨Fintype.card_pos_iff.mpr ⟨⟨a, mem_orbit_self a⟩⟩ |>.ne'⟩
    rw [orbitZPowersEquiv_symm_apply, ZMod.coe_intCast]
    exact zpow_smul_mod_minimalPeriod ρ a k
  have hp : Function.minimalPeriod (σ • ·) x = Function.minimalPeriod (τ • ·) y := by
    rw [minimalPeriod_eq_card, minimalPeriod_eq_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, h]
  let E := (orbitZPowersEquiv σ x).trans
    ((ZMod.ringEquivCongr hp).toEquiv.trans (orbitZPowersEquiv τ y).symm)
  have hE (k : ℤ) (z : orbit (Subgroup.zpowers σ) x) (hz : (z : α) = (σ ^ k) x) :
      (E z : α) = (τ ^ k) y := by
    have : z = (orbitZPowersEquiv σ x).symm k := Subtype.ext (hz.trans (key σ x k).symm)
    subst this
    have : E ((orbitZPowersEquiv σ x).symm k) = (orbitZPowersEquiv τ y).symm k := by
      simp [E]
    rw [this, key]
  refine ⟨E, fun z z' hz => ?_⟩
  obtain ⟨⟨g, hg⟩, hgz⟩ := z.2
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hz0 : (z : α) = (σ ^ k) x := hgz.symm
  have hz1 : (z' : α) = (σ ^ (1 + k)) x := by rw [hz, hz0, zpow_one_add]; rfl
  rw [hE k z hz0, hE (1 + k) z' hz1, zpow_one_add]
  rfl

omit [DecidableEq α] in
/-- Steps (4) to (6): a length-preserving pairing of the cycles gives a conjugating permutation. -/
lemma conj_of_pairing (σ τ : Perm α) (e : Cyc σ ≃ Cyc τ) (he : ∀ ω, len τ (e ω) = len σ ω) :
    ∃ ρ : Perm α, ρ * σ * ρ⁻¹ = τ := by
  have F (ω : Cyc σ) : ∃ E : ω.orbit ≃ (e ω).orbit,
      ∀ z z' : ω.orbit, (z' : α) = σ z → (E z' : α) = τ (E z) := by
    have h1 : ω.orbit = orbit (Subgroup.zpowers σ) ω.out :=
      orbitRel.Quotient.orbit_eq_orbit_out ω Quotient.out_eq'
    have h2 : (e ω).orbit = orbit (Subgroup.zpowers τ) (e ω).out :=
      orbitRel.Quotient.orbit_eq_orbit_out (e ω) Quotient.out_eq'
    have h : Nat.card (orbit (Subgroup.zpowers σ) ω.out) =
        Nat.card (orbit (Subgroup.zpowers τ) (e ω).out) := by
      rw [← h1, ← h2]; exact (he ω).symm
    obtain ⟨E, hE⟩ := orbit_transport σ τ _ _ h
    have sc (s t : Set α) (h : s = t) : ∃ c : s ≃ t, ∀ z, (c z : α) = z :=
      ⟨Equiv.subtypeEquivRight fun x => by rw [h], fun _ => rfl⟩
    obtain ⟨c1, v1⟩ := sc _ _ h1
    obtain ⟨c2, v2⟩ := sc _ _ h2
    refine ⟨c1.trans (E.trans c2.symm), fun z z' hz => ?_⟩
    have v3 (w) : (c2.symm w : α) = w := by
      rw [← v2 (c2.symm w), c2.apply_symm_apply]
    simp only [Equiv.trans_apply, v3]
    exact hE (c1 z) (c1 z') (by rw [v1, v1]; exact hz)
  choose E hE using F
  have mem (z : α) : z ∈ orbitRel.Quotient.orbit (Quotient.mk'' z : Cyc σ) :=
    orbitRel.Quotient.mem_orbit.mpr rfl
  let ρ : α → α := fun z => (E _ ⟨z, mem z⟩ : α)
  have hρ (ω : Cyc σ) (z : α) (hz : z ∈ ω.orbit) : ρ z = E ω ⟨z, hz⟩ := by
    obtain rfl := orbitRel.Quotient.mem_orbit.mp hz
    rfl
  have inj : Function.Injective ρ := by
    intro a b hab
    have ha : (Quotient.mk'' (ρ a) : Cyc τ) = e (Quotient.mk'' a) :=
      orbitRel.Quotient.mem_orbit.mp (E _ ⟨a, mem a⟩).2
    have hb : (Quotient.mk'' (ρ b) : Cyc τ) = e (Quotient.mk'' b) :=
      orbitRel.Quotient.mem_orbit.mp (E _ ⟨b, mem b⟩).2
    have hq : (Quotient.mk'' a : Cyc σ) = Quotient.mk'' b :=
      e.injective (by rw [← ha, ← hb, hab])
    have hb' : b ∈ orbitRel.Quotient.orbit (Quotient.mk'' a : Cyc σ) :=
      orbitRel.Quotient.mem_orbit.mpr hq.symm
    rw [hρ _ a (mem a), hρ _ b hb'] at hab
    exact congrArg Subtype.val ((E _).injective (Subtype.ext hab))
  have comm (z : α) : ρ (σ z) = τ (ρ z) := by
    have hz : σ z ∈ orbitRel.Quotient.orbit (Quotient.mk'' z : Cyc σ) := by
      refine orbitRel.Quotient.mem_orbit.mpr (Quotient.sound' ?_)
      exact orbitRel_apply.mpr ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩
    rw [hρ _ (σ z) hz]
    exact hE _ ⟨z, mem z⟩ ⟨σ z, hz⟩ rfl
  let r : Perm α := Equiv.ofBijective ρ (Finite.injective_iff_bijective.mp inj)
  refine ⟨r, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  ext z
  exact comm z

omit [Fintype α] in
/-- Step (2): conjugation relabels the entries of a written cycle. -/
lemma formPerm_conj (ρ : Perm α) : ∀ l : List α,
    ρ * l.formPerm * ρ⁻¹ = (l.map ρ).formPerm
  | [] => by simp
  | [_] => by simp
  | x :: y :: l => by
    have ih := formPerm_conj ρ (y :: l)
    rw [List.map_cons] at ih
    rw [List.map_cons, List.map_cons, List.formPerm_cons_cons, List.formPerm_cons_cons, ← ih,
      swap_apply_apply]
    group

private def s5 : Perm (Fin 5) := swap 0 1
private def t5 : Perm (Fin 5) := swap 0 1 * swap 2 3

lemma len_involution (σ : Perm α) (h : σ ^ 2 = 1) (x : α) :
    Nat.card (orbit (Subgroup.zpowers σ) x) = if σ x = x then 1 else 2 := by
  classical
  rw [Nat.card_eq_fintype_card, ← minimalPeriod_eq_card]
  split
  · next hx => exact Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hx
  · next hx =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine Function.minimalPeriod_eq_prime ?_ hx
    change σ (σ x) = x
    have := congrArg (fun p : Perm α => p x) h
    simpa [sq] using this

lemma lengths_of_reps (σ : Perm α) (h : σ ^ 2 = 1) {n : ℕ} (r : Fin n → α)
    (inj : ∀ i j, σ.SameCycle (r i) (r j) → i = j) (sur : ∀ x, ∃ i, σ.SameCycle (r i) x) :
    Finset.univ.val.map (len σ) =
      Finset.univ.val.map (fun i => if σ (r i) = r i then 1 else 2) := by
  have rel (a b : α) : (Quotient.mk'' a : Cyc σ) = Quotient.mk'' b ↔ σ.SameCycle b a := by
    rw [Quotient.eq'', orbitRel_apply]
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨⟨σ ^ k, Subgroup.zpow_mem _ (Subgroup.mem_zpowers σ) k⟩, rfl⟩
  have bij : Function.Bijective (fun i => (Quotient.mk'' (r i) : Cyc σ)) := by
    refine ⟨fun i j hij => (inj _ _ ((rel _ _).mp hij)).symm, fun ω => ?_⟩
    induction ω using Quotient.inductionOn with
    | h x =>
      obtain ⟨i, hi⟩ := sur x
      exact ⟨i, (rel _ _).mpr hi.symm⟩
  refine ((pairing_iff _ _).mp ⟨Equiv.ofBijective _ bij, fun i => ?_⟩).symm
  change Nat.card (orbitRel.Quotient.orbit (Quotient.mk'' (r i) : Cyc σ)) = _
  rw [orbitRel.Quotient.orbit_mk]
  exact len_involution σ h (r i)

/-- x.grp.order.sets-families-multisets.13.solution -/
theorem ex13 :
    -- a length-preserving pairing of the cycles exists exactly when the multisets agree
    (∀ (n : ℕ) (σ τ : Perm (Fin n)), (∃ e : Cyc σ ≃ Cyc τ, ∀ ω, len τ (e ω) = len σ ω) ↔
      Finset.univ.val.map (len σ) = Finset.univ.val.map (len τ)) ∧
    -- step (3) is wrong: equal sets of lengths, no pairing, not conjugate
    (∃ σ τ : Perm (Fin 5), σ = swap 0 1 ∧ τ = swap 0 1 * swap 2 3 ∧
      Set.range (len σ) = {1, 2} ∧ Set.range (len τ) = {1, 2} ∧
      Finset.univ.val.map (len σ) = {2, 1, 1, 1} ∧
      Finset.univ.val.map (len τ) = {2, 2, 1} ∧
      (¬ ∃ e : Cyc σ ≃ Cyc τ, ∀ ω, len τ (e ω) = len σ ω) ∧ ¬ IsConj σ τ) ∧
    -- step (2)
    (∀ (n : ℕ) (ρ : Perm (Fin n)) (l : List (Fin n)),
      ρ * l.formPerm * ρ⁻¹ = (l.map ρ).formPerm) ∧
    -- the corrected argument: the same multiset of lengths implies conjugate
    (∀ (n : ℕ) (σ τ : Perm (Fin n)),
      Finset.univ.val.map (len σ) = Finset.univ.val.map (len τ) →
      ∃ ρ : Perm (Fin n), ρ * σ * ρ⁻¹ = τ) := by
  refine ⟨fun n σ τ => pairing_iff _ _, ?_, fun n ρ l => formPerm_conj ρ l, ?_⟩
  · have hs : Finset.univ.val.map (len s5) = {2, 1, 1, 1} := by
      rw [lengths_of_reps s5 (by decide) ![0, 2, 3, 4] (by decide) (by decide)]
      decide
    have ht : Finset.univ.val.map (len t5) = {2, 2, 1} := by
      rw [lengths_of_reps t5 (by decide) ![0, 2, 4] (by decide) (by decide)]
      decide
    have range (σ : Perm (Fin 5)) : Set.range (len σ) =
        {n | n ∈ Finset.univ.val.map (len σ)} := by
      ext n; simp
    have no : ¬ ∃ e : Cyc s5 ≃ Cyc t5, ∀ ω, len t5 (e ω) = len s5 ω := by
      rw [pairing_iff, hs, ht]; decide
    refine ⟨s5, t5, rfl, rfl, ?_, ?_, hs, ht, no, ?_⟩
    · rw [range, hs]; ext n; simp; omega
    · rw [range, ht]; ext n; simp; omega
    · rw [Perm.isConj_iff_cycleType_eq]
      intro h
      have := congrArg Multiset.card h
      rw [show s5.cycleType = {2} from (Perm.isCycle_swap (by decide)).cycleType.trans (by decide),
        show t5.cycleType = {2, 2} by
          rw [t5, Perm.Disjoint.cycleType_mul (by
              intro x; fin_cases x <;> decide),
            (Perm.isSwap_iff_cycleType.mp ⟨0, 1, by decide, rfl⟩),
            (Perm.isSwap_iff_cycleType.mp ⟨2, 3, by decide, rfl⟩)]
          rfl] at this
      simp at this
  · intro n σ τ h
    obtain ⟨e, he⟩ := (pairing_iff _ _).mpr h
    exact conj_of_pairing σ τ e he

end Thirteen

/-! ## Exercise 14 -/

/-- x.grp.order.sets-families-multisets.14.solution -/
theorem ex14 :
    -- the chain B, F, C, A, E
    (∀ (X Y : Type*) (f : X → Y) (g h : Y → X), g ∘ f = id → f ∘ h = id →
      g = g ∘ id ∧ g ∘ id = g ∘ (f ∘ h) ∧ g ∘ (f ∘ h) = (g ∘ f) ∘ h ∧
      (g ∘ f) ∘ h = id ∘ h ∧ id ∘ h = h ∧ g = h) ∧
    -- D's reason does not justify D
    (∃ f : Fin 2 → Fin 3, f = Fin.castSucc ∧ (∃ g : Fin 3 → Fin 2, g ∘ f = id) ∧
      ∀ g : Fin 3 → Fin 2, (∀ y, (f ∘ g) y ≠ 2) ∧ f ∘ g ≠ id) ∧
    -- G's reason does not justify G
    (∃ f : Fin 2 → Fin 3, Function.Injective f ∧
      ∃ g g' : Fin 3 → Fin 2, g ∘ f = id ∧ g' ∘ f = id ∧ g ≠ g') ∧
    -- under the hypotheses D holds
    (∀ (X Y : Type*) (f : X → Y) (g h : Y → X), g ∘ f = id → f ∘ h = id →
      f ∘ g = (f ∘ g) ∘ (f ∘ h) ∧ (f ∘ g) ∘ (f ∘ h) = f ∘ (g ∘ f) ∘ h ∧
      f ∘ (g ∘ f) ∘ h = f ∘ h ∧ f ∘ h = id ∧ f ∘ g = id) ∧
    -- under the hypotheses G holds, and only surjectivity is used
    (∀ (X Y : Type*) (f : X → Y) (h : Y → X), f ∘ h = id →
      Function.Surjective f ∧ ∀ g g' : Y → X, g ∘ f = id → g' ∘ f = id → g = g') := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y f g h hg hh
    have a : g ∘ (f ∘ h) = (g ∘ f) ∘ h := rfl
    have b : (g ∘ f) ∘ h = id ∘ h := by rw [hg]
    refine ⟨rfl, by rw [hh], a, b, rfl, ?_⟩
    calc g = g ∘ (f ∘ h) := by rw [hh]; rfl
      _ = h := by rw [a, b]; rfl
  · refine ⟨Fin.castSucc, rfl, ⟨![0, 1, 0], by decide⟩, fun g => ?_⟩
    have h2 : ∀ x : Fin 2, x.castSucc ≠ 2 := by decide
    exact ⟨fun y => h2 (g y), fun h => h2 (g 2) (congrFun h 2)⟩
  · exact ⟨Fin.castSucc, Fin.castSucc_injective 2, ![0, 1, 0], ![0, 1, 1], by decide, by decide,
      by decide⟩
  · intro X Y f g h hg hh
    have a : f ∘ g = (f ∘ g) ∘ (f ∘ h) := by rw [hh]; rfl
    have b : (f ∘ g) ∘ (f ∘ h) = f ∘ (g ∘ f) ∘ h := rfl
    have c : f ∘ (g ∘ f) ∘ h = f ∘ h := by rw [hg]; rfl
    exact ⟨a, b, c, hh, a.trans (b.trans (c.trans hh))⟩
  · intro X Y f h hh
    have s : Function.Surjective f := fun y => ⟨h y, congrFun hh y⟩
    refine ⟨s, fun g g' hg hg' => funext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := s y
    exact (congrFun hg x).trans (congrFun hg' x).symm

/-! ## Exercise 15 -/

section Fifteen

variable {S : Type*}

/-- `Q ∘ R`: first `R`, then `Q`. -/
def cp (Q R : S → S → Prop) : S → S → Prop := fun x z => ∃ y, R x y ∧ Q y z
def Rf (R : S → S → Prop) : Prop := ∀ a, R a a
def Sy (R : S → S → Prop) : Prop := ∀ a b, R a b → R b a
def An (R : S → S → Prop) : Prop := ∀ a b, R a b → R b a → a = b
def Tr (R : S → S → Prop) : Prop := ∀ a b c, R a b → R b c → R a c

/-- The relation on `Fin n` with the listed pairs. -/
def rel {n : ℕ} (l : List (Fin n × Fin n)) : Fin n → Fin n → Prop := fun a b => (a, b) ∈ l

instance {n : ℕ} (l : List (Fin n × Fin n)) : DecidableRel (rel l) :=
  fun a b => inferInstanceAs (Decidable ((a, b) ∈ l))
instance {n : ℕ} (Q R : Fin n → Fin n → Prop) [DecidableRel Q] [DecidableRel R] :
    DecidableRel (cp Q R) := fun x z => inferInstanceAs (Decidable (∃ y, R x y ∧ Q y z))
instance {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] : Decidable (Rf R) :=
  inferInstanceAs (Decidable (∀ a, R a a))
instance {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] : Decidable (Sy R) :=
  inferInstanceAs (Decidable (∀ a b, R a b → R b a))
instance {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] : Decidable (An R) :=
  inferInstanceAs (Decidable (∀ a b, R a b → R b a → a = b))
instance {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] : Decidable (Tr R) :=
  inferInstanceAs (Decidable (∀ a b c, R a b → R b c → R a c))

/-- x.grp.order.sets-families-multisets.15.solution -/
theorem ex15 :
    (∀ (S : Type*) (R Q : S → S → Prop), flip (cp Q R) = cp (flip R) (flip Q)) ∧
    (¬ ∀ (S : Type) (R Q : S → S → Prop), flip (cp Q R) = cp (flip Q) (flip R)) ∧
    -- converse
    (∀ (S : Type*) (R : S → S → Prop), (Rf R → Rf (flip R)) ∧ (Sy R → Sy (flip R)) ∧
      (An R → An (flip R)) ∧ (Tr R → Tr (flip R))) ∧
    -- intersection
    (∀ (S : Type*) (R Q : S → S → Prop), (Rf R → Rf Q → Rf (R ⊓ Q)) ∧
      (Sy R → Sy Q → Sy (R ⊓ Q)) ∧ (An R → An Q → An (R ⊓ Q)) ∧ (Tr R → Tr Q → Tr (R ⊓ Q))) ∧
    -- union
    (∀ (S : Type*) (R Q : S → S → Prop), (Rf R → Rf Q → Rf (R ⊔ Q)) ∧
      (Sy R → Sy Q → Sy (R ⊔ Q))) ∧
    (¬ ∀ (S : Type) (R Q : S → S → Prop), An R → An Q → An (R ⊔ Q)) ∧
    (¬ ∀ (S : Type) (R Q : S → S → Prop), Tr R → Tr Q → Tr (R ⊔ Q)) ∧
    -- composite
    (∀ (S : Type*) (R Q : S → S → Prop), Rf R → Rf Q → Rf (cp Q R)) ∧
    (¬ ∀ (S : Type) (R Q : S → S → Prop), Sy R → Sy Q → Sy (cp Q R)) ∧
    (¬ ∀ (S : Type) (R Q : S → S → Prop), An R → An Q → An (cp Q R)) ∧
    (¬ ∀ (S : Type) (R Q : S → S → Prop), Tr R → Tr Q → Tr (cp Q R)) ∧
    -- the witnesses, with the points 1, 2, ... written 0, 1, ...
    -- (a)
    ((∀ z x, flip (cp (rel [((1 : Fin 3), 2)]) (rel [(0, 1)])) z x ↔ (z, x) = (2, 0)) ∧
      (∀ z x, ¬ cp (flip (rel [((1 : Fin 3), 2)])) (flip (rel [(0, 1)])) z x)) ∧
    -- union, antisymmetric
    (An (rel [((0 : Fin 2), 1)]) ∧ An (rel [((1 : Fin 2), 0)]) ∧
      ¬ An (rel [((0 : Fin 2), 1)] ⊔ rel [(1, 0)])) ∧
    -- union, transitive
    (Tr (rel [((0 : Fin 3), 1)]) ∧ Tr (rel [((1 : Fin 3), 2)]) ∧
      ¬ (rel [((0 : Fin 3), 1)] ⊔ rel [(1, 2)]) 0 2 ∧
      ¬ Tr (rel [((0 : Fin 3), 1)] ⊔ rel [(1, 2)])) ∧
    -- composite, symmetric
    (Sy (rel [((0 : Fin 3), 1), (1, 0)]) ∧ Sy (rel [((1 : Fin 3), 2), (2, 1)]) ∧
      (∀ x z, cp (rel [((1 : Fin 3), 2), (2, 1)]) (rel [(0, 1), (1, 0)]) x z ↔ (x, z) = (0, 2)) ∧
      ¬ Sy (cp (rel [((1 : Fin 3), 2), (2, 1)]) (rel [(0, 1), (1, 0)]))) ∧
    -- composite, antisymmetric
    (An (rel [((0 : Fin 4), 2), (1, 3)]) ∧ An (rel [((2 : Fin 4), 1), (3, 0)]) ∧
      (∀ x z, cp (rel [((2 : Fin 4), 1), (3, 0)]) (rel [(0, 2), (1, 3)]) x z ↔
        (x, z) = (0, 1) ∨ (x, z) = (1, 0)) ∧
      ¬ An (cp (rel [((2 : Fin 4), 1), (3, 0)]) (rel [(0, 2), (1, 3)]))) ∧
    -- composite, transitive
    (Tr (rel [((0 : Fin 5), 1), (2, 3)]) ∧ Tr (rel [((1 : Fin 5), 2), (3, 4)]) ∧
      (∀ x z, cp (rel [((1 : Fin 5), 2), (3, 4)]) (rel [(0, 1), (2, 3)]) x z ↔
        (x, z) = (0, 2) ∨ (x, z) = (2, 4)) ∧
      ¬ cp (rel [((1 : Fin 5), 2), (3, 4)]) (rel [(0, 1), (2, 3)]) 0 4 ∧
      ¬ Tr (cp (rel [((1 : Fin 5), 2), (3, 4)]) (rel [(0, 1), (2, 3)]))) := by
  have wa : (∀ z x, flip (cp (rel [((1 : Fin 3), 2)]) (rel [(0, 1)])) z x ↔ (z, x) = (2, 0)) ∧
      (∀ z x, ¬ cp (flip (rel [((1 : Fin 3), 2)])) (flip (rel [(0, 1)])) z x) :=
    ⟨show ∀ z x : Fin 3, cp (rel [(1, 2)]) (rel [(0, 1)]) x z ↔ (z, x) = (2, 0) by decide,
      show ∀ z x : Fin 3, ¬ ∃ y : Fin 3, rel [(0, 1)] y z ∧ rel [(1, 2)] x y by decide⟩
  have u1 : ¬ An (rel [((0 : Fin 2), 1)] ⊔ rel [(1, 0)]) := fun h =>
    absurd (h 0 1 (Or.inl (by decide)) (Or.inr (by decide))) (by decide)
  have u2 : ¬ (rel [((0 : Fin 3), 1)] ⊔ rel [(1, 2)]) 0 2 := fun c =>
    c.elim (show ¬ rel [((0 : Fin 3), (1 : Fin 3))] 0 2 by decide)
      (show ¬ rel [((1 : Fin 3), (2 : Fin 3))] 0 2 by decide)
  have u3 : ¬ Tr (rel [((0 : Fin 3), 1)] ⊔ rel [(1, 2)]) := fun h =>
    u2 (h 0 1 2 (Or.inl (by decide)) (Or.inr (by decide)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, wa,
    ⟨by decide, by decide, u1⟩, ⟨by decide, by decide, u2, u3⟩,
    ⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
  · intro S R Q
    funext z x
    exact propext ⟨fun ⟨y, a, b⟩ => ⟨y, b, a⟩, fun ⟨y, a, b⟩ => ⟨y, b, a⟩⟩
  · intro h
    have := congrFun (congrFun (h (Fin 3) (rel [(0, 1)]) (rel [(1, 2)])) 2) 0
    have l : flip (cp (rel [((1 : Fin 3), (2 : Fin 3))]) (rel [(0, 1)])) 2 0 :=
      show cp (rel [((1 : Fin 3), (2 : Fin 3))]) (rel [(0, 1)]) 0 2 by decide
    have r : ¬ cp (flip (rel [((1 : Fin 3), (2 : Fin 3))])) (flip (rel [(0, 1)])) 2 0 :=
      show ¬ ∃ y : Fin 3, rel [(0, 1)] y 2 ∧ rel [(1, 2)] 0 y by decide
    exact r (this ▸ l)
  · intro S R
    exact ⟨fun h a => h a, fun h a b x => h b a x, fun h a b x y => h a b y x,
      fun h a b c x y => h c b a y x⟩
  · intro S R Q
    exact ⟨fun r q a => ⟨r a, q a⟩, fun r q a b h => ⟨r a b h.1, q a b h.2⟩,
      fun r _ a b h h' => r a b h.1 h'.1,
      fun r q a b c h h' => ⟨r a b c h.1 h'.1, q a b c h.2 h'.2⟩⟩
  · intro S R Q
    exact ⟨fun r _ a => Or.inl (r a), fun r q a b h => h.imp (r a b) (q a b)⟩
  · intro h
    have := h (Fin 2) (rel [(0, 1)]) (rel [(1, 0)]) (by decide) (by decide)
    exact absurd (this 0 1 (Or.inl (by decide)) (Or.inr (by decide))) (by decide)
  · intro h
    have := h (Fin 3) (rel [(0, 1)]) (rel [(1, 2)]) (by decide) (by decide)
    have c := this 0 1 2 (Or.inl (by decide)) (Or.inr (by decide))
    exact c.elim (show ¬ rel [((0 : Fin 3), (1 : Fin 3))] 0 2 by decide)
      (show ¬ rel [((1 : Fin 3), (2 : Fin 3))] 0 2 by decide)
  · intro S R Q r q a
    exact ⟨a, r a, q a⟩
  · intro h
    have := h (Fin 3) (rel [(0, 1), (1, 0)]) (rel [(1, 2), (2, 1)]) (by decide) (by decide)
    exact absurd this (by decide)
  · intro h
    have := h (Fin 4) (rel [(0, 2), (1, 3)]) (rel [(2, 1), (3, 0)]) (by decide) (by decide)
    exact absurd this (by decide)
  · intro h
    have := h (Fin 5) (rel [(0, 1), (2, 3)]) (rel [(1, 2), (3, 4)]) (by decide) (by decide)
    exact absurd this (by decide)

end Fifteen

/-! ## Exercise 16 -/

/-- x.grp.order.sets-families-multisets.16.solution -/
theorem ex16 {X Y : Type*} (R : X → Y → Prop) :
    ((∀ x, ∃ y, R x y ∧ flip R y x) ↔ ∀ x, ∃ y, R x y) ∧
    ((∀ y y', (∃ x, flip R y x ∧ R x y') → y = y') ↔ ∀ x y y', R x y → R x y' → y = y') ∧
    ((∃ f : X → Y, ∀ x y, R x y ↔ f x = y) ↔
      (∀ x x', x = x' → ∃ y, R x y ∧ flip R y x') ∧
      (∀ y y', (∃ x, flip R y x ∧ R x y') → y = y')) ∧
    (∀ f : X → Y, (∀ x y, R x y ↔ f x = y) →
      (∀ x x', (∃ y, R x y ∧ flip R y x') ↔ f x = f x') ∧
      (∀ y y', (∃ x, flip R y x ∧ R x y') ↔ y = y' ∧ y ∈ Set.range f)) := by
  refine ⟨⟨fun h x => (h x).imp fun _ a => a.1, fun h x => (h x).imp fun _ a => ⟨a, a⟩⟩,
    ⟨fun h x y y' a b => h y y' ⟨x, a, b⟩, fun h y y' ⟨x, a, b⟩ => h x y y' a b⟩, ?_, ?_⟩
  · constructor
    · rintro ⟨f, hf⟩
      refine ⟨fun x x' e => ?_, fun y y' ⟨x, a, b⟩ => ?_⟩
      · subst e
        exact ⟨f x, (hf _ _).mpr rfl, (hf _ _).mpr rfl⟩
      · exact ((hf _ _).mp a).symm.trans ((hf _ _).mp b)
    · rintro ⟨t, s⟩
      have tot (x : X) : ∃ y, R x y := (t x x rfl).imp fun _ a => a.1
      choose f hf using tot
      exact ⟨f, fun x y => ⟨fun h => s _ _ ⟨x, hf x, h⟩, fun h => h ▸ hf x⟩⟩
  · intro f hf
    refine ⟨fun x x' => ?_, fun y y' => ?_⟩
    · simp [flip, hf, eq_comm]
    · simp only [flip, hf, Set.mem_range]
      constructor
      · rintro ⟨x, a, b⟩
        exact ⟨a.symm.trans b, x, a⟩
      · rintro ⟨rfl, x, a⟩
        exact ⟨x, a, a⟩

/-! ## Exercise 17 -/

open scoped symmDiff in
/-- x.grp.order.sets-families-multisets.17.solution -/
theorem ex17 (X : Type*) :
    (∃ χ : Set X ≃ (X → ZMod 2), (∀ A x, χ A x = 1 ↔ x ∈ A) ∧
      ∀ A B x, χ ((A \ B) ∪ (B \ A)) x = χ A x + χ B x) ∧
    (∀ [Finite X], Nat.card (Set X) = 2 ^ Nat.card X) ∧
    (∃ G : CommGroup (Set X), (∀ A B : Set X, G.mul A B = (A \ B) ∪ (B \ A)) ∧
      G.one = ∅ ∧ (∀ A : Set X, G.inv A = A) ∧ ∀ A : Set X, G.mul A A = G.one) ∧
    (∀ φ : X → Set X, {x | x ∉ φ x} ∉ Set.range φ ∧ ¬ Function.Surjective φ) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · have two : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
    let χ : Set X ≃ (X → ZMod 2) :=
      { toFun := fun A x => if x ∈ A then 1 else 0
        invFun := fun f => {x | f x = 1}
        left_inv := fun A => by
          ext x
          by_cases h : x ∈ A <;> simp [h]
        right_inv := fun f => by
          funext x
          by_cases h : f x = 1
          · simp [h]
          · simp [two _ h] }
    refine ⟨χ, fun A x => ?_, fun A B x => ?_⟩
    · by_cases h : x ∈ A <;> simp [χ, h]
    · have d : (1 : ZMod 2) + 1 = 0 := by decide
      by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> simp [χ, a, b, d]
  · intro _
    have := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_set]
  · let G : CommGroup (Set X) :=
      { mul := fun A B => A ∆ B
        mul_assoc := fun A B C => symmDiff_assoc A B C
        one := ∅
        one_mul := fun A => bot_symmDiff A
        mul_one := fun A => symmDiff_bot A
        inv := fun A => A
        inv_mul_cancel := fun A => symmDiff_self A
        mul_comm := fun A B => symmDiff_comm A B }
    exact ⟨G, fun A B => Set.symmDiff_def A B, rfl, fun _ => rfl, fun A => symmDiff_self A⟩
  · intro φ
    have h : {x | x ∉ φ x} ∉ Set.range φ := by
      rintro ⟨d, hd⟩
      have : d ∈ φ d ↔ d ∉ φ d := by
        conv_lhs => rw [hd]
        rfl
      exact iff_not_self this
    exact ⟨h, fun s => h (s _)⟩

/-! ## Exercise 18 -/

section Eighteen

open Pointwise

abbrev V := Multiplicative (ZMod 2 × ZMod 2)

/-- x.grp.order.sets-families-multisets.18.solution -/
theorem ex18 :
    -- (a)
    (∀ (α : Type*) [DecidableEq α] (A B C : Finset α),
      ((A ∪ B).card : ℤ) = A.card + B.card - (A ∩ B).card ∧
      ((A ∪ B ∪ C).card : ℤ) = A.card + B.card + C.card - (A ∩ B).card - (A ∩ C).card
        - (B ∩ C).card + (A ∩ B ∩ C).card) ∧
    (∀ j ∈ ([1, 2, 3] : List ℕ), (j : ℤ) - j.choose 2 + j.choose 3 = 1) ∧
    -- (b)
    (∀ H K : Subgroup (Perm (Fin 3)), H = Subgroup.zpowers (swap 0 1) →
      K = Subgroup.zpowers (swap 0 2) →
      (H : Set (Perm (Fin 3))) = {1, swap 0 1} ∧ (K : Set (Perm (Fin 3))) = {1, swap 0 2} ∧
      (H : Set (Perm (Fin 3))) ∩ K = {1} ∧
      ((H : Set (Perm (Fin 3))) ∪ K).ncard = 3 ∧
      (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3)))
        = {1, swap 0 2, swap 0 1, swap 0 1 * swap 0 2} ∧
      ((H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3)))).ncard = 4) ∧
    -- (c)
    (∃ A B C : Subgroup V, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
      Nat.card A = 2 ∧ Nat.card B = 2 ∧ Nat.card C = 2 ∧
      (∀ D : Subgroup V, Nat.card D = 2 → D = A ∨ D = B ∨ D = C) ∧
      (A : Set V) ∩ B = {1} ∧ (A : Set V) ∩ C = {1} ∧ (B : Set V) ∩ C = {1} ∧
      (A : Set V) ∩ B ∩ C = {1} ∧
      ((A : Set V) ∪ B ∪ C).ncard = 4 ∧ (A : Set V) ∪ B ∪ C = Set.univ) ∧
    -- (d)
    (∀ H K : Subgroup (Perm (Fin 4)), H = stabilizer (Perm (Fin 4)) (3 : Fin 4) →
      K = Subgroup.zpowers (finRotate 4) →
      Nonempty (H ≃* Perm (Fin 3)) ∧ Nat.card H = 6 ∧ Nat.card K = 4 ∧
      (∀ k ∈ K, k ≠ 1 → k 3 ≠ 3) ∧ (H : Set (Perm (Fin 4))) ∩ K = {1} ∧
      ((H : Set (Perm (Fin 4))) ∪ K).ncard = 9 ∧
      ((H : Set (Perm (Fin 4))) * (K : Set (Perm (Fin 4)))).ncard = 24 ∧
      Nat.card (Perm (Fin 4)) = 24 ∧ ∀ g, ∃ h ∈ H, ∃ k ∈ K, g = h * k) := by
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro α _ A B C
    have two (A B : Finset α) : ((A ∪ B).card : ℤ) = A.card + B.card - (A ∩ B).card := by
      have := Finset.card_union_add_card_inter A B
      omega
    refine ⟨two A B, ?_⟩
    have e : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := Finset.union_inter_distrib_right A B C
    have f : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
      ext x; simp only [Finset.mem_inter]; tauto
    rw [two (A ∪ B) C, two A B, e, two (A ∩ C) (B ∩ C), f]
    ring
  · rintro H K rfl rfl
    have z (a b : Fin 3) (h : a ≠ b) :
        (Subgroup.zpowers (swap a b) : Set (Perm (Fin 3))) = {1, swap a b} := by
      ext g
      rw [SetLike.mem_coe, (isOfFinOrder_of_finite _).mem_zpowers_iff_mem_range_orderOf,
        show orderOf (swap a b) = 2 from (Perm.IsSwap.orderOf ⟨a, b, h, rfl⟩)]
      simp [Finset.range_add_one, or_comm, eq_comm]
    rw [z 0 1 (by decide), z 0 2 (by decide)]
    have p : ({1, swap 0 1} : Set (Perm (Fin 3))) * {1, swap 0 2}
        = {1, swap 0 2, swap 0 1, swap 0 1 * swap 0 2} := by
      ext g
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert g; decide
    refine ⟨rfl, rfl, ?_, ?_, p, ?_⟩
    · ext g
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert g; decide
    · rw [Set.ncard_eq_toFinset_card']; decide
    · rw [p, Set.ncard_eq_toFinset_card']; decide
  · let a : V := .ofAdd (1, 0)
    let b : V := .ofAdd (0, 1)
    let c : V := .ofAdd (1, 1)
    have z (x : V) (hx : x ≠ 1) : (Subgroup.zpowers x : Set V) = {1, x} := by
      have o : orderOf x = 2 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        refine orderOf_eq_prime ?_ hx
        revert x; decide
      ext g
      rw [SetLike.mem_coe, (isOfFinOrder_of_finite _).mem_zpowers_iff_mem_range_orderOf, o]
      simp [Finset.range_add_one, or_comm, eq_comm]
    have ha := z a (by decide)
    have hb := z b (by decide)
    have hc := z c (by decide)
    have card (x : V) (hx : x ≠ 1) : Nat.card (Subgroup.zpowers x) = 2 := by
      have e : Nat.card (Subgroup.zpowers x) = (Subgroup.zpowers x : Set V).ncard :=
        Nat.card_coe_set_eq _
      rw [e, z x hx, Set.ncard_pair hx.symm]
    have ne (x y : V) (hy : y ≠ 1) (h : x ≠ y) : Subgroup.zpowers x ≠ Subgroup.zpowers y := by
      intro e
      have : y ∈ (Subgroup.zpowers x : Set V) := by rw [e]; exact Subgroup.mem_zpowers y
      by_cases hx : x = 1
      · subst hx
        rw [Subgroup.zpowers_one_eq_bot] at this
        exact hy (by simpa using this)
      · rw [z x hx] at this
        rcases this with h' | h'
        · exact hy h'
        · exact h (Set.mem_singleton_iff.mp h').symm
    refine ⟨Subgroup.zpowers a, Subgroup.zpowers b, Subgroup.zpowers c,
      ne a b (by decide) (by decide), ne a c (by decide) (by decide),
      ne b c (by decide) (by decide), card a (by decide), card b (by decide),
      card c (by decide), ?_, ?_⟩
    · intro D hD
      obtain ⟨y, hy, u⟩ := (Nat.card_eq_two_iff' (1 : D)).mp hD
      have y1 : (y : V) ≠ 1 := fun h => hy (Subtype.ext h)
      have e : Subgroup.zpowers (y : V) = D :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr y.2) (by rw [hD, card _ y1])
      have three : ∀ x : V, x ≠ 1 → x = a ∨ x = b ∨ x = c := by decide
      rcases three y y1 with h | h | h <;> rw [h] at e <;> simp [← e]
    · rw [ha, hb, hc]
      have i (x y : V) (hx : x ≠ 1) (h : x ≠ y) : ({1, x} : Set V) ∩ {1, y} = {1} := by
        ext g
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1 | h1, h2 | h2⟩
          · exact h1
          · exact h1
          · exact h2
          · exact absurd (h1.symm.trans h2) h
        · exact fun h => ⟨.inl h, .inl h⟩
      have all : ({1, a} : Set V) ∪ {1, b} ∪ {1, c} = Set.univ := by
        ext g
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        revert g; decide
      refine ⟨i a b (by decide) (by decide), i a c (by decide) (by decide),
        i b c (by decide) (by decide), ?_, ?_, all⟩
      · rw [i a b (by decide) (by decide)]
        ext g; simp
      · rw [all, Set.ncard_univ, Nat.card_eq_fintype_card]; decide
  · rintro H K rfl rfl
    have o : orderOf (finRotate 4) = 4 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
    have zk : (Subgroup.zpowers (finRotate 4) : Set (Perm (Fin 4)))
        = {1, finRotate 4, finRotate 4 ^ 2, finRotate 4 ^ 3} := by
      ext g
      rw [SetLike.mem_coe, (isOfFinOrder_of_finite _).mem_zpowers_iff_mem_range_orderOf, o]
      simp [Finset.range_add_one]
      tauto
    have mk (k : Perm (Fin 4)) : k ∈ Subgroup.zpowers (finRotate 4) ↔
        k = 1 ∨ k = finRotate 4 ∨ k = finRotate 4 ^ 2 ∨ k = finRotate 4 ^ 3 := by
      rw [← SetLike.mem_coe, zk]; simp
    have mh (h : Perm (Fin 4)) : h ∈ stabilizer (Perm (Fin 4)) (3 : Fin 4) ↔ h 3 = 3 := Iff.rfl
    have sh : (stabilizer (Perm (Fin 4)) (3 : Fin 4) : Set (Perm (Fin 4)))
        = {h | h 3 = 3} := rfl
    have mv : ∀ k : Perm (Fin 4), k = 1 ∨ k = finRotate 4 ∨ k = finRotate 4 ^ 2 ∨
        k = finRotate 4 ^ 3 → k ≠ 1 → k 3 ≠ 3 := by
      rintro k (rfl | rfl | rfl | rfl) h
      · exact absurd rfl h
      all_goals decide
    have c6 : ({h : Perm (Fin 4) | h 3 = 3}).ncard = 6 := by
      rw [Set.ncard_eq_toFinset_card']; decide
    have fac : ∀ g : Perm (Fin 4), ∃ h : Perm (Fin 4), h 3 = 3 ∧ ∃ k : Perm (Fin 4),
        (k = 1 ∨ k = finRotate 4 ∨ k = finRotate 4 ^ 2 ∨ k = finRotate 4 ^ 3) ∧ g = h * k := by
      decide +kernel
    refine ⟨?_, ?_, ?_, fun k hk => mv k ((mk k).mp hk), ?_, ?_, ?_, ?_, ?_⟩
    · let f : Perm (Fin 3) →* Perm (Fin 4) := Perm.viaEmbeddingHom Fin.castSuccEmb
      have inj : Function.Injective f := Perm.viaEmbeddingHom_injective _
      have r : f.range = stabilizer (Perm (Fin 4)) (3 : Fin 4) := by
        apply Subgroup.eq_of_le_of_card_ge
        · rintro _ ⟨p, rfl⟩
          exact Perm.viaEmbedding_apply_of_notMem p Fin.castSuccEmb 3 (by
            rintro ⟨x, hx⟩; exact Fin.castSucc_ne_last x hx)
        · rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv]
          have e : Nat.card (stabilizer (Perm (Fin 4)) (3 : Fin 4)) = 6 :=
            (Nat.card_coe_set_eq _).trans c6
          rw [e, Nat.card_eq_fintype_card]
          decide
      exact ⟨((MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr r)).symm⟩
    · exact (Nat.card_coe_set_eq _).trans c6
    · rw [Nat.card_zpowers, o]
    · rw [sh, zk]
      ext g
      constructor
      · rintro ⟨h, k⟩
        by_contra ne
        exact mv g (by simpa using k) ne h
      · rintro rfl
        exact ⟨rfl, Or.inl rfl⟩
    · rw [sh, zk, Set.ncard_eq_toFinset_card']; decide +kernel
    · have : (stabilizer (Perm (Fin 4)) (3 : Fin 4) : Set (Perm (Fin 4))) *
          (Subgroup.zpowers (finRotate 4) : Set (Perm (Fin 4))) = Set.univ := by
        refine Set.eq_univ_of_forall fun g => ?_
        obtain ⟨h, hh, k, hk, e⟩ := fac g
        exact ⟨h, hh, k, (mk k).mpr hk, e.symm⟩
      rw [this, Set.ncard_univ, Nat.card_eq_fintype_card]; decide
    · rw [Nat.card_eq_fintype_card]; decide
    · intro g
      obtain ⟨h, hh, k, hk, e⟩ := fac g
      exact ⟨h, hh, k, (mk k).mpr hk, e⟩

end Eighteen

/-! ## Exercise 19 -/

/-- The multiset of prime factors. -/
def pf (n : ℕ) : Multiset ℕ := n.primeFactorsList

lemma count_pf (n p : ℕ) : (pf n).count p = n.factorization p := by
  simp [pf, Nat.primeFactorsList_count_eq]

/-- x.grp.order.sets-families-multisets.19.solution -/
theorem ex19 :
    pf 360 = {2, 2, 2, 3, 3, 5} ∧ pf 84 = {2, 2, 3, 7} ∧ 84 = 2 ^ 2 * 3 * 7 ∧
    (pf 360 + pf 84 = {2, 2, 2, 2, 2, 3, 3, 3, 5, 7} ∧ pf 30240 = pf 360 + pf 84 ∧
      30240 = 360 * 84) ∧
    (pf 360 ∪ pf 84 = {2, 2, 2, 3, 3, 5, 7} ∧ pf 2520 = pf 360 ∪ pf 84 ∧
      Nat.lcm 360 84 = 2520) ∧
    (pf 360 ∩ pf 84 = {2, 2, 3} ∧ pf 12 = pf 360 ∩ pf 84 ∧ Nat.gcd 360 84 = 12) ∧
    (∀ a b : ℕ, 0 < a → 0 < b →
      pf (a * b) = pf a + pf b ∧ (a ∣ b ↔ pf a ≤ pf b) ∧
      pf (Nat.gcd a b) = pf a ∩ pf b ∧ pf (Nat.lcm a b) = pf a ∪ pf b ∧
      pf a ∩ pf b + (pf a ∪ pf b) = pf a + pf b ∧
      Nat.gcd a b * Nat.lcm a b = a * b) := by
  have h360 : pf 360 = {2, 2, 2, 3, 3, 5} := by
    unfold pf; norm_num [Nat.primeFactorsList_ofNat]; rfl
  have h84 : pf 84 = {2, 2, 3, 7} := by
    unfold pf; norm_num [Nat.primeFactorsList_ofNat]; rfl
  have mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : pf (a * b) = pf a + pf b := by
    unfold pf
    rw [Multiset.coe_add, Multiset.coe_eq_coe]
    exact Nat.perm_primeFactorsList_mul ha.ne' hb.ne'
  have g (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : pf (Nat.gcd a b) = pf a ∩ pf b := by
    ext p
    rw [Multiset.count_inter, count_pf, count_pf, count_pf, Nat.factorization_gcd ha.ne' hb.ne']
    rfl
  have l (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : pf (Nat.lcm a b) = pf a ∪ pf b := by
    ext p
    rw [Multiset.count_union, count_pf, count_pf, count_pf, Nat.factorization_lcm ha.ne' hb.ne']
    rfl
  have lc : Nat.lcm 360 84 = 2520 := by decide +kernel
  have gc : Nat.gcd 360 84 = 12 := by decide +kernel
  refine ⟨h360, h84, by norm_num, ⟨?_, mul 360 84 (by norm_num) (by norm_num), by norm_num⟩,
    ⟨?_, ?_, lc⟩, ⟨?_, ?_, gc⟩, ?_⟩
  · rw [h360, h84]; decide
  · rw [h360, h84]; decide
  · rw [← lc]; exact l _ _ (by norm_num) (by norm_num)
  · rw [h360, h84]; decide
  · rw [← gc]; exact g _ _ (by norm_num) (by norm_num)
  · intro a b ha hb
    refine ⟨mul a b ha hb, ?_, g a b ha hb, l a b ha hb, ?_, Nat.gcd_mul_lcm a b⟩
    · rw [← Nat.factorization_le_iff_dvd ha.ne' hb.ne', Multiset.le_iff_count]
      simp only [count_pf]
      exact Iff.rfl
    · ext p
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_inter, Multiset.count_union]
      omega

/-! ## Exercise 20 -/

section Twenty

open Arche.Lessons.Astra.ClassificationOrder1
open Arche.Lessons.Astra.AbelianFiniteStructure1

/-- The multiset of the orders of the elements. -/
noncomputable def om (G : Type*) [Group G] [Fintype G] : Multiset ℕ :=
  Finset.univ.val.map (fun x : G => orderOf x)

def ord {G : Type*} [Monoid G] [DecidableEq G] (x : G) : ℕ :=
  if x = 1 then 1 else if x ^ 2 = 1 then 2 else if x ^ 4 = 1 then 4
  else if x ^ 8 = 1 then 8 else 16

lemma ord_eq {G : Type*} [Monoid G] [DecidableEq G] (x : G) (h : x ^ 16 = 1) :
    orderOf x = ord x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold ord
  split_ifs with h1 h2 h4 h8
  · exact orderOf_eq_one_iff.mpr h1
  · exact orderOf_eq_prime h2 h1
  · exact orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4
  · exact orderOf_eq_prime_pow (p := 2) (n := 2) h4 h8
  · exact orderOf_eq_prime_pow (p := 2) (n := 3) h8 h

lemma om_eq (G : Type*) [Group G] [Fintype G] [DecidableEq G] (h : ∀ x : G, x ^ 16 = 1) :
    om G = Finset.univ.val.map (fun x : G => ord x) :=
  Multiset.map_congr rfl fun x _ => ord_eq x (h x)

lemma om_congr {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H] (e : G ≃* H) :
    om G = om H :=
  (pairing_iff _ _).mp ⟨e.toEquiv, fun x => e.orderOf_eq x⟩

lemma count_om (G : Type*) [Group G] [Fintype G] (n : ℕ) :
    (om G).count n = Nat.card {x : G // orderOf x = n} := by
  classical
  rw [om, Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_def,
    Finset.filter_val]
  simp only [eq_comm]

lemma solutions_sum (G : Type*) [Group G] [Fintype G] (d : ℕ) (hd : 0 < d) :
    Nat.card {x : G // x ^ d = 1} = ∑ k ∈ d.divisors, (om G).count k := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := fun x : G => orderOf x) (t := d.divisors)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [count_om, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_of_mem_divisors hk)
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
    exact Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one hx, hd.ne'⟩

/-- Counting the solutions of `x ^ d = 1` for every `d` is the same information as `om`. -/
lemma om_iff_solutions (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H] :
    om G = om H ↔
      ∀ d, 0 < d → Nat.card {x : G // x ^ d = 1} = Nat.card {x : H // x ^ d = 1} := by
  constructor
  · intro h d hd
    rw [solutions_sum G d hd, solutions_sum H d hd, h]
  · intro h
    ext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [count_om, count_om]
        have : IsEmpty {x : G // orderOf x = 0} := ⟨fun x => (orderOf_pos x.1).ne' x.2⟩
        have : IsEmpty {x : H // orderOf x = 0} := ⟨fun x => (orderOf_pos x.1).ne' x.2⟩
        rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
      · have e := h n hn
        rw [solutions_sum G n hn, solutions_sum H n hn, ← Nat.cons_self_properDivisors hn.ne',
          Finset.sum_cons, Finset.sum_cons] at e
        rw [Finset.sum_congr rfl fun k hk => ih k (Nat.mem_properDivisors.mp hk).2] at e
        exact Nat.add_right_cancel e

/-- Two finite abelian groups with the same multiset of orders are isomorphic. -/
lemma abelian_determined (G H : Type*) [CommGroup G] [CommGroup H] [Fintype G] [Fintype H]
    (h : om G = om H) : Nonempty (G ≃* H) := by
  have s : Isomorphism.sameOrders G H := fun n _ => by
    rw [← count_om, ← count_om, h]
  exact ((Isomorphism.certificate G H).out 1 5).mpr s

abbrev C (n : ℕ) := Multiplicative (ZMod n)
abbrev D4 := DihedralGroup 4
abbrev Q8 := QuaternionGroup 2

/-- `⟨a, b : a^8 = b^2 = 1, b a b⁻¹ = a^5⟩`, with `⟨x, y⟩` standing for `a^x b^y`. -/
structure M16 where
  x : ZMod 8
  y : ZMod 2
deriving DecidableEq

instance : Fintype M16 :=
  Fintype.ofEquiv (ZMod 8 × ZMod 2)
    ⟨fun p => ⟨p.1, p.2⟩, fun m => (m.x, m.y), fun _ => rfl, fun _ => rfl⟩

def act (y : ZMod 2) (x : ZMod 8) : ZMod 8 := if y = 0 then x else 5 * x

instance : Mul M16 := ⟨fun p q => ⟨p.x + act p.y q.x, p.y + q.y⟩⟩
instance : One M16 := ⟨⟨0, 0⟩⟩
instance : Inv M16 := ⟨fun p => ⟨-act p.y p.x, p.y⟩⟩

instance : Group M16 :=
  Group.ofLeftAxioms (by decide +kernel) (by decide +kernel) (by decide +kernel)

def ma : M16 := ⟨1, 0⟩
def mb : M16 := ⟨0, 1⟩

def relators : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 8, FreeGroup.of 1 ^ 2,
    FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ 5)⁻¹}

/-- The presented group of the atom is the concrete group `M16`. -/
lemma presented : Nonempty (PresentedGroup relators ≃* M16) := by
  let a : PresentedGroup relators := PresentedGroup.of 0
  let b : PresentedGroup relators := PresentedGroup.of 1
  have rel (r) (hr : r ∈ relators) : PresentedGroup.mk relators r = 1 :=
    PresentedGroup.one_of_mem hr
  have a8 : a ^ 8 = 1 := by
    have := rel (FreeGroup.of 0 ^ 8) (Or.inl rfl)
    rwa [map_pow] at this
  have b2 : b ^ 2 = 1 := by
    have := rel (FreeGroup.of 1 ^ 2) (Or.inr (Or.inl rfl))
    rwa [map_pow] at this
  have c : b * a * b⁻¹ = a ^ 5 := by
    have := rel _ (Or.inr (Or.inr rfl))
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow] at this
    exact mul_inv_eq_one.mp this
  have powmod (n : ℕ) : a ^ n = a ^ (n % 8) := pow_eq_pow_mod n a8
  have bmod (n : ℕ) : b ^ n = b ^ (n % 2) := pow_eq_pow_mod n b2
  have ca (n : ℕ) : b * a ^ n = a ^ (5 * n) * b := by
    have : b * a ^ n * b⁻¹ = a ^ (5 * n) := by
      rw [← conj_pow, c, ← pow_mul]
    rw [← this, inv_mul_cancel_right]
  let f : M16 → PresentedGroup relators := fun m => a ^ m.x.val * b ^ m.y.val
  have key (y : ZMod 2) (x : ZMod 8) : b ^ y.val * a ^ x.val = a ^ (act y x).val * b ^ y.val := by
    have two : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    rcases two y with rfl | rfl
    · simp [act]
    · have v : (act 1 x).val = (5 * x.val) % 8 := by
        revert x; decide
      rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, ca, v, ← powmod]
  have hom (p q : M16) : f (p * q) = f p * f q := by
    change a ^ (p.x + act p.y q.x).val * b ^ (p.y + q.y).val =
      (a ^ p.x.val * b ^ p.y.val) * (a ^ q.x.val * b ^ q.y.val)
    rw [ZMod.val_add, ZMod.val_add, ← powmod, ← bmod, pow_add, pow_add]
    calc a ^ p.x.val * a ^ (act p.y q.x).val * (b ^ p.y.val * b ^ q.y.val)
        = a ^ p.x.val * (a ^ (act p.y q.x).val * b ^ p.y.val) * b ^ q.y.val := by group
      _ = _ := by rw [← key]; group
  let F : M16 →* PresentedGroup relators := MonoidHom.mk' f hom
  have sur : Function.Surjective F := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of relators,
      Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨ma, show a ^ 1 * b ^ 0 = a by simp⟩
    · exact ⟨mb, show a ^ 0 * b ^ 1 = b by simp⟩
  have vals : ∀ r ∈ relators, FreeGroup.lift ![ma, mb] r = 1 := by
    rintro r (rfl | rfl | rfl) <;>
      simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of] <;> decide +kernel
  let T : PresentedGroup relators →* M16 := PresentedGroup.toGroup vals
  have TF : T.comp F = MonoidHom.id M16 := by
    ext1 m
    change T (a ^ m.x.val * b ^ m.y.val) = m
    have ta : T a = ma := PresentedGroup.toGroup.of vals
    have tb : T b = mb := PresentedGroup.toGroup.of vals
    rw [map_mul, map_pow, map_pow, ta, tb]
    revert m; decide +kernel
  have inj : Function.Injective F := fun p q h => by
    have := congrArg T h
    rwa [show T (F p) = p from DFunLike.congr_fun TF p,
      show T (F q) = q from DFunLike.congr_fun TF q] at this
  exact ⟨(MulEquiv.ofBijective F ⟨inj, sur⟩).symm⟩

lemma orders8 :
    om (C 8) = {1, 2, 4, 4, 8, 8, 8, 8} ∧
    om (C 4 × C 2) = {1, 2, 2, 2, 4, 4, 4, 4} ∧
    om (C 2 × C 2 × C 2) = {1, 2, 2, 2, 2, 2, 2, 2} ∧
    om D4 = {1, 2, 2, 2, 2, 2, 4, 4} ∧
    om Q8 = {1, 2, 4, 4, 4, 4, 4, 4} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [om_eq _ (by decide +kernel)] <;> decide +kernel

lemma orders16 :
    om (C 4 × C 4) = {1, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4} ∧
    om (C 2 × Q8) = {1, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4} ∧
    om (C 8 × C 2) = om M16 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [om_eq _ (by decide +kernel)]; decide +kernel
  · rw [om_eq _ (by decide +kernel)]; decide +kernel
  · rw [om_eq _ (by decide +kernel), om_eq _ (by decide +kernel)]; decide +kernel

/-- x.grp.order.sets-families-multisets.20.solution -/
theorem ex20 :
    -- (a)
    (om (C 8) = {1, 2, 4, 4, 8, 8, 8, 8} ∧
      om (C 4 × C 2) = {1, 2, 2, 2, 4, 4, 4, 4} ∧
      om (C 2 × C 2 × C 2) = {1, 2, 2, 2, 2, 2, 2, 2} ∧
      om D4 = {1, 2, 2, 2, 2, 2, 4, 4} ∧
      om Q8 = {1, 2, 4, 4, 4, 4, 4, 4}) ∧
    -- (b)
    [om (C 8), om (C 4 × C 2), om (C 2 × C 2 × C 2), om D4, om Q8].Nodup ∧
    (∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H],
      Nat.card G = 8 → Nat.card H = 8 → (om G = om H ↔ Nonempty (G ≃* H))) ∧
    ((om (C 4 × C 2)).toFinset = {1, 2, 4} ∧ (om D4).toFinset = {1, 2, 4} ∧
      (om Q8).toFinset = {1, 2, 4} ∧ IsEmpty (C 4 × C 2 ≃* D4) ∧
      IsEmpty (C 4 × C 2 ≃* Q8) ∧ IsEmpty (D4 ≃* Q8)) ∧
    -- (c)
    (Nat.card (C 4 × C 4) = 16 ∧ Nat.card (C 2 × Q8) = 16 ∧
      om (C 4 × C 4) = {1, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4} ∧
      om (C 2 × Q8) = om (C 4 × C 4) ∧ IsEmpty (C 4 × C 4 ≃* C 2 × Q8)) ∧
    -- (d)
    (∀ (G H : Type) [CommGroup G] [CommGroup H] [Fintype G] [Fintype H],
      om G = om H → Nonempty (G ≃* H)) ∧
    (Nonempty (PresentedGroup relators ≃* M16) ∧ Nat.card M16 = 16 ∧
      Nat.card (C 8 × C 2) = 16 ∧ om (C 8 × C 2) = om M16 ∧ IsEmpty (C 8 × C 2 ≃* M16)) ∧
    (∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H],
      om G = om H ↔
        ∀ d, 0 < d → Nat.card {x : G // x ^ d = 1} = Nat.card {x : H // x ^ d = 1}) ∧
    (Nat.card (Subgroup.center (C 4 × C 4)) = 16 ∧ Nat.card (Subgroup.center (C 2 × Q8)) = 4) := by
  have five : [om (C 8), om (C 4 × C 2), om (C 2 × C 2 × C 2), om D4, om Q8].Nodup := by
    rw [orders8.1, orders8.2.1, orders8.2.2.1, orders8.2.2.2.1, orders8.2.2.2.2]
    decide
  have noiso {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H] (h : om G ≠ om H) :
      IsEmpty (G ≃* H) := ⟨fun e => h (om_congr e)⟩
  have ne (i j : Fin 5) (h : i ≠ j) :
      [om (C 8), om (C 4 × C 2), om (C 2 × C 2 × C 2), om D4, om Q8].get i ≠
      [om (C 8), om (C 4 × C 2), om (C 2 × C 2 × C 2), om D4, om Q8].get j :=
    fun e => h (five.injective_get e)
  have models (G : Type) [Group G] [Fintype G] (n : Nat.card G = 8) :
      ∃ i : Fin 5, Models.matchesGroup G i ∧
        om G = [om (C 8), om (C 4 × C 2), om (C 2 × C 2 × C 2), om D4, om Q8].get i := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, i, hi, _⟩ := Partitions.certificate n
    refine ⟨i, hi, ?_⟩
    fin_cases i
    · obtain ⟨e⟩ : Nonempty (G ≃* C 8) := hi
      exact om_congr e
    · obtain ⟨e⟩ : Nonempty (G ≃* C 4 × C 2) := hi
      exact om_congr e
    · obtain ⟨e⟩ : Nonempty (G ≃* C 2 × C 2 × C 2) := hi
      exact om_congr e
    · obtain ⟨e⟩ : Nonempty (G ≃* D4) := hi
      exact om_congr e
    · obtain ⟨e⟩ : Nonempty (G ≃* Q8) := hi
      exact om_congr e
  have det (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H]
      (hG : Nat.card G = 8) (hH : Nat.card H = 8) : om G = om H ↔ Nonempty (G ≃* H) := by
    refine ⟨fun h => ?_, fun ⟨e⟩ => om_congr e⟩
    obtain ⟨i, mi, oi⟩ := models G hG
    obtain ⟨j, mj, oj⟩ := models H hH
    have : i = j := five.injective_get (oi.symm.trans (h.trans oj))
    subst this
    fin_cases i
    · exact ⟨(Classical.choice (α := G ≃* C 8) mi).trans
        (Classical.choice (α := H ≃* C 8) mj).symm⟩
    · exact ⟨(Classical.choice (α := G ≃* C 4 × C 2) mi).trans
        (Classical.choice (α := H ≃* C 4 × C 2) mj).symm⟩
    · exact ⟨(Classical.choice (α := G ≃* C 2 × C 2 × C 2) mi).trans
        (Classical.choice (α := H ≃* C 2 × C 2 × C 2) mj).symm⟩
    · exact ⟨(Classical.choice (α := G ≃* D4) mi).trans
        (Classical.choice (α := H ≃* D4) mj).symm⟩
    · exact ⟨(Classical.choice (α := G ≃* Q8) mi).trans
        (Classical.choice (α := H ≃* Q8) mj).symm⟩
  have q : ¬ ∀ p q : C 2 × Q8, p * q = q * p := by decide +kernel
  have m : ¬ ∀ p q : M16, p * q = q * p := by decide +kernel
  refine ⟨orders8, five, det, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, orders16.1, ?_, ?_⟩,
    fun G H _ _ _ _ h => abelian_determined G H h,
    ⟨presented, ?_, ?_, orders16.2.2, ?_⟩, fun G H _ _ _ _ => om_iff_solutions G H, ?_, ?_⟩
  · rw [orders8.2.1]; decide
  · rw [orders8.2.2.2.1]; decide
  · rw [orders8.2.2.2.2]; decide
  · exact noiso (ne 1 3 (by decide))
  · exact noiso (ne 1 4 (by decide))
  · exact noiso (ne 3 4 (by decide))
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · rw [orders16.1, orders16.2.1]
  · refine ⟨fun e => q fun p r => e.symm.injective ?_⟩
    rw [map_mul, map_mul, mul_comm]
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · refine ⟨fun e => m fun p r => e.symm.injective ?_⟩
    rw [map_mul, map_mul, mul_comm]
  · rw [CommGroup.center_eq_top, Subgroup.card_top, Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide +kernel

end Twenty

end Arche.Lessons.Sol.L2.B30
