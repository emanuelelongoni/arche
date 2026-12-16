import Arche.Lessons.OrderTransport
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Tactic.LinearCombination

/-! Roman IV 5.3 and a change of base in a concrete biquadratic extension. -/
noncomputable section
namespace Arche.Fixing

open IntermediateField IsCyclotomicExtension

section General
variable {k L : Type*} [Field k] [Field L] [Algebra k L] {J : Type*} [Group J]

theorem degreeOne (K : IntermediateField k L) :
    Module.finrank K L = 1 ↔ K = ⊤ := by
  rw [finrank_eq_one_iff']
  constructor
  · rintro ⟨v, _, spans⟩
    obtain ⟨c, hc⟩ := spans 1
    change (c : L) * v = 1 at hc
    have hv : v ∈ K := (inv_eq_of_mul_eq_one_right hc) ▸ K.inv_mem c.property
    apply top_unique
    intro x _
    obtain ⟨a, rfl⟩ := spans x
    exact K.mul_mem a.property hv
  · rintro rfl
    exact ⟨1, one_ne_zero, fun x => ⟨⟨x, mem_top⟩, mul_one x⟩⟩

theorem indexOne (I : Subgroup J) : I.index = 1 ↔ I = ⊤ := by
  change Nat.card (J ⧸ I) = 1 ↔ _
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨h, _⟩
    exact top_unique fun j _ => QuotientGroup.mk_eq_one_iff.mp (h.elim _ _)
  · intro h
    have same (x : J ⧸ I) : x = (1 : J) := by
      induction x using Quotient.inductionOn with
      | _ j => exact QuotientGroup.mk_eq_one_iff.mpr (h.symm ▸ Subgroup.mem_top j)
    exact ⟨⟨fun x y => (same x).trans (same y).symm⟩, ⟨((1 : J) : J ⧸ I)⟩⟩

theorem bothTests (K : IntermediateField k L) (I : Subgroup J) :
    (Module.finrank K L = 1 ↔ K = ⊤) ∧ (I.index = 1 ↔ I = ⊤) :=
  ⟨degreeOne K, indexOne I⟩

theorem reversal : Antitone (@fixedField k _ L _ _) ∧ Antitone (@fixingSubgroup k _ L _ _) := by
  constructor
  · intro I B h x hx
    exact (mem_fixedField_iff _ _).mpr fun σ hσ => (mem_fixedField_iff _ _).mp hx σ (h hσ)
  · intro K M h σ hσ
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x (h hx)

theorem checklist (K : IntermediateField k L) (I : Subgroup (L ≃ₐ[k] L)) :
    (K ≤ fixedField I ↔ I ≤ K.fixingSubgroup) ∧ K ≤ fixedField K.fixingSubgroup ∧
      I ≤ (fixedField I).fixingSubgroup := by
  have both (A : IntermediateField k L) (B : Subgroup (L ≃ₐ[k] L)) :
      A ≤ fixedField B ↔ B ≤ A.fixingSubgroup := by
    constructor
    · intro h σ hσ
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx => (mem_fixedField_iff _ _).mp (h hx) σ hσ
    · intro h x hx
      exact (mem_fixedField_iff _ _).mpr fun σ hσ => (IntermediateField.mem_fixingSubgroup_iff _ _).mp (h hσ) x hx
  exact ⟨both K I, (both _ _).mpr le_rfl, (both _ _).mp le_rfl⟩

def forget (_ : Bool) : Bool := true

theorem wrongReturn :
    (∀ x y : Bool, y ≤ forget x ↔ x ≤ forget y) ∧ forget (forget false) ≠ false := by decide

theorem recover [FiniteDimensional k L] [IsGalois k L] (K : IntermediateField k L)
    (I : Subgroup (L ≃ₐ[k] L)) :
    fixedField K.fixingSubgroup = K ∧ (fixedField I).fixingSubgroup = I :=
  ⟨OrderTransport.fieldInput.symm_apply_apply K,
    congrArg OrderDual.ofDual (OrderTransport.fieldInput.apply_symm_apply (OrderDual.toDual I))⟩

theorem generator (x : L) (σ : L ≃ₐ[k] L) :
    σ ∈ k⟮x⟯.fixingSubgroup ↔ σ x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h => h x (adjoin_simple_le_iff.mp le_rfl), ?_⟩
  intro h y hy
  induction hy using adjoin_induction with
  | mem z hz => exact Set.mem_singleton_iff.mp hz ▸ h
  | algebraMap a => exact σ.commutes a
  | add _ _ _ _ ha hb => rw [map_add, ha, hb]
  | inv _ _ ha => rw [map_inv₀, ha]
  | mul _ _ _ _ ha hb => rw [map_mul, ha, hb]

end General

abbrev E := CyclotomicField 8 ℚ
local instance ratAlg : Algebra ℚ E := CyclotomicField.algebra 8 ℚ
local instance cyclo : IsCyclotomicExtension {8} ℚ E :=
  CyclotomicField.isCyclotomicExtension 8 ℚ
abbrev G := E ≃ₐ[ℚ] E
abbrev Fields := IntermediateField ℚ E
abbrev Label := (ZMod 8)ˣ

local instance : IsGalois ℚ E := IsCyclotomicExtension.isGalois {8} ℚ E
local instance : FiniteDimensional ℚ E := IsCyclotomicExtension.finiteDimensional {8} ℚ E

def ζ : E := zeta 8 ℚ E
def r := ζ - ζ ^ 3
def i := ζ ^ 2
def s := r * i

def σ : Label ≃* G :=
  (autEquivPow E (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 8))).symm
def three : Label := ⟨3, 3, by decide, by decide⟩
def five : Label := ⟨5, 5, by decide, by decide⟩
def seven : Label := ⟨7, 7, by decide, by decide⟩

theorem cyclotomicInput :
    IsPrimitiveRoot ζ 8 ∧ IsGalois ℚ E ∧ Module.finrank ℚ E = 4 ∧
      ∀ a : Label, σ a ζ = ζ ^ (a : ZMod 8).val := by
  refine ⟨zeta_spec 8 ℚ E, inferInstance, ?_, autEquivPow_symm_apply_zeta E (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 8))⟩
  rw [IsCyclotomicExtension.finrank E (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 8))]
  decide

theorem labels (a : Label) : a = 1 ∨ a = three ∨ a = five ∨ a = seven := by
  revert a
  decide

theorem halfway : ζ ^ 4 = -1 := by
  have h := cyclotomicInput.1
  have h2 : (ζ ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact h.pow_eq_one
  exact (sq_eq_one_iff.mp h2).resolve_left fun e => (by decide : ¬8 ∣ 4) ((h.pow_eq_one_iff_dvd 4).mp e)

theorem squares : r ^ 2 = 2 ∧ i ^ 2 = -1 ∧ s ^ 2 = -2 := by
  have hr : r ^ 2 = 2 := by
    unfold r
    linear_combination (ζ ^ 2 - 2) * halfway
  have hi : i ^ 2 = -1 := by unfold i; rw [← pow_mul]; exact halfway
  exact ⟨hr, hi, by rw [s, mul_pow, hr, hi]; ring⟩

theorem changes : -r ≠ r ∧ -i ≠ i ∧ -s ≠ s := by
  obtain ⟨hr, hi, hs⟩ := squares
  simp only [Ne, CharZero.neg_eq_self_iff]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · norm_num [h] at hr
  · norm_num [h] at hi
  · norm_num [h] at hs

theorem signs :
    (σ three r = -r ∧ σ three i = -i ∧ σ three s = s) ∧
    (σ five r = -r ∧ σ five i = i ∧ σ five s = -s) ∧
    (σ seven r = r ∧ σ seven i = -i ∧ σ seven s = -s) := by
  have z3 : σ three ζ = ζ ^ 3 := cyclotomicInput.2.2.2 three
  have z5 : σ five ζ = -ζ := by
    calc σ five ζ = ζ ^ 5 := cyclotomicInput.2.2.2 five
         _ = -ζ := by rw [pow_succ, halfway, neg_one_mul]
  have z7 : σ seven ζ = -(ζ ^ 3) := by
    calc σ seven ζ = ζ ^ 7 := cyclotomicInput.2.2.2 seven
         _ = -(ζ ^ 3) := by rw [show 7 = 4 + 3 from rfl, pow_add, halfway, neg_one_mul]
  have swap : (ζ ^ 3) ^ 3 = ζ := by
    rw [← pow_mul, show 3 * 3 = 8 + 1 from rfl, pow_succ, cyclotomicInput.1.pow_eq_one, one_mul]
  have flip : (ζ ^ 3) ^ 2 = -(ζ ^ 2) := by
    rw [← pow_mul, show 3 * 2 = 4 + 2 from rfl, pow_add, halfway, neg_one_mul]
  simp only [s, r, i, map_mul, map_sub, map_pow, z3, z5, z7, Odd.neg_pow (by decide : Odd 3),
    neg_sq, swap, flip]
  constructor
  · exact ⟨by ring, trivial, by ring⟩
  · exact ⟨⟨by ring, trivial, by ring⟩, ⟨by ring, trivial, by ring⟩⟩

theorem culprit : σ three r ≠ r ∧ σ three i ≠ i ∧ σ three (r * i) = r * i :=
  ⟨signs.1.1.trans_ne changes.1, signs.1.2.1.trans_ne changes.2.1, signs.1.2.2⟩

theorem ambient : ℚ⟮ζ⟯ = (⊤ : Fields) :=
  adjoin_eq_top_of_algebra ℚ _ (adjoin_primitive_root_eq_top cyclotomicInput.1)

def Row (K : Fields) (a : Label) : Prop :=
  ∀ b, σ b ∈ K.fixingSubgroup ↔ b = 1 ∨ b = a

theorem rows : Row ℚ⟮r⟯ seven ∧ Row ℚ⟮i⟯ five ∧ Row ℚ⟮s⟯ three := by
  obtain ⟨⟨hr3, hi3, hs3⟩, ⟨hr5, hi5, hs5⟩, hr7, hi7, hs7⟩ := signs
  obtain ⟨nr, ni, ns⟩ := changes
  refine ⟨?_, ?_, ?_⟩ <;> intro a <;> rw [generator] <;>
    rcases labels a with h|h|h|h <;> subst a <;>
    simp only [map_one, AlgEquiv.one_apply, hr3, hi3, hs3, hr5, hi5, hs5, hr7, hi7, hs7,
      nr, ni, ns] <;> decide

theorem endpoints : (⊥ : Fields).fixingSubgroup = ⊤ ∧ (⊤ : Fields).fixingSubgroup = ⊥ ∧
    fixedField (⊤ : Subgroup G) = (⊥ : Fields) ∧ fixedField (⊥ : Subgroup G) = (⊤ : Fields) := by
  have b : (⊥ : Fields).fixingSubgroup = ⊤ := fixingSubgroup_bot
  have t : (⊤ : Fields).fixingSubgroup = ⊥ := fixingSubgroup_top
  exact ⟨b, t, IsGalois.fixedField_eq_iff_fixingSubgroup_eq.mpr b,
    IsGalois.fixedField_eq_iff_fixingSubgroup_eq.mpr t⟩

theorem compareGroups {A B : Subgroup G} :
    A ≤ B ↔ (σ three ∈ A → σ three ∈ B) ∧ (σ five ∈ A → σ five ∈ B) ∧
      (σ seven ∈ A → σ seven ∈ B) := by
  refine ⟨fun h => ⟨fun e => h e, fun e => h e, fun e => h e⟩, ?_⟩
  rintro ⟨h3, h5, h7⟩ x
  obtain ⟨a, rfl⟩ := σ.surjective x
  rcases labels a with h|h|h|h <;> subst a
  · simp
  · exact h3
  · exact h5
  · exact h7

theorem twoForceThird (H : Subgroup G) :
    (σ three ∈ H → σ five ∈ H → σ seven ∈ H) ∧
    (σ three ∈ H → σ seven ∈ H → σ five ∈ H) ∧
    (σ five ∈ H → σ seven ∈ H → σ three ∈ H) := by
  have force (a b c : Label) (e : a * b = c) (ha : σ a ∈ H) (hb : σ b ∈ H) :
      σ c ∈ H := by rw [← e, map_mul]; exact H.mul_mem ha hb
  exact ⟨force _ _ _ (by decide), force _ _ _ (by decide), force _ _ _ (by decide)⟩

theorem bitPatterns (P Q R : Prop) (u : P → Q → R) (v : P → R → Q) (w : Q → R → P) :
    (P ∧ Q ∧ R) ∨ (¬P ∧ ¬Q ∧ ¬R) ∨ (¬P ∧ ¬Q ∧ R) ∨ (¬P ∧ Q ∧ ¬R) ∨ (P ∧ ¬Q ∧ ¬R) := by
  by_cases p : P <;> by_cases q : Q <;> by_cases r : R <;> simp [p, q, r] at *

theorem groupEq {A B : Subgroup G} :
    A = B ↔ (σ three ∈ A ↔ σ three ∈ B) ∧ (σ five ∈ A ↔ σ five ∈ B) ∧
      (σ seven ∈ A ↔ σ seven ∈ B) := by
  rw [le_antisymm_iff, compareGroups, compareGroups]
  exact ⟨fun ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ => ⟨⟨a,d⟩,⟨b,e⟩,⟨c,f⟩⟩,
    fun ⟨a,b,c⟩ => ⟨⟨a.mp,b.mp,c.mp⟩,⟨a.mpr,b.mpr,c.mpr⟩⟩⟩

theorem allGroups (H : Subgroup G) :
    H = (⊥ : Fields).fixingSubgroup ∨ H = (⊤ : Fields).fixingSubgroup ∨
    H = ℚ⟮r⟯.fixingSubgroup ∨ H = ℚ⟮i⟯.fixingSubgroup ∨ H = ℚ⟮s⟯.fixingSubgroup := by
  have extract (a : Label) : σ a = 1 ↔ a = 1 := σ.map_eq_one_iff
  obtain ⟨u, v, w⟩ := twoForceThird H
  obtain ⟨hr, hi, hs⟩ := rows
  unfold Row at hr hi hs
  simp only [endpoints.1, endpoints.2.1, groupEq, hr, hi, hs,
    Subgroup.mem_top, Subgroup.mem_bot, extract, show three ≠ 1 by decide, show five ≠ 1 by decide,
    show seven ≠ 1 by decide, show three ≠ five by decide, show three ≠ seven by decide,
    show five ≠ three by decide, show five ≠ seven by decide, show seven ≠ three by decide,
    show seven ≠ five by decide, iff_true, iff_false, false_or]
  exact bitPatterns _ _ _ u v w

theorem allFields (K : Fields) : K = ⊥ ∨ K = ⊤ ∨ K = ℚ⟮r⟯ ∨ K = ℚ⟮i⟯ ∨ K = ℚ⟮s⟯ := by
  have unique : Function.Injective (fun M : Fields => M.fixingSubgroup) :=
    Function.LeftInverse.injective (g := fixedField) fun M => (recover M ⊥).1
  simpa only [unique.eq_iff] using allGroups K.fixingSubgroup

theorem partners (K : Fields) (a : Label) (h : Row K a) (H : Subgroup G) :
    (∀ b, σ b ∈ H ↔ b = 1 ∨ b = a) ↔ fixedField H = K := by
  rw [IsGalois.fixedField_eq_iff_fixingSubgroup_eq]
  constructor
  · intro hh
    ext x
    obtain ⟨b, rfl⟩ := σ.surjective x
    exact (h b).trans (hh b).symm
  · rintro rfl
    exact h

theorem full {H : Subgroup G} {a b : Label}
    (na : a ≠ 1) (nb : b ≠ 1) (ne : a ≠ b) (ha : σ a ∈ H) (hb : σ b ∈ H) : H = ⊤ := by
  have noPair (K : Fields) (c : Label) (row : Row K c) (h : H = K.fixingSubgroup) : False := by
    rw [h] at ha hb
    exact ne ((((row a).mp ha).resolve_left na).trans (((row b).mp hb).resolve_left nb).symm)
  rcases allGroups H with h|h|h|h|h
  · exact h.trans endpoints.1
  · rw [h, endpoints.2.1, Subgroup.mem_bot] at ha
    exact (na (σ.map_eq_one_iff.mp ha)).elim
  · exact (noPair _ _ rows.1 h).elim
  · exact (noPair _ _ rows.2.1 h).elim
  · exact (noPair _ _ rows.2.2 h).elim

theorem twoBranches {K L : Fields} {a b : Label} (ka : Row K a) (lb : Row L b)
    (na : a ≠ 1) (nb : b ≠ 1) (ne : a ≠ b) :
    K ⊓ L = ⊥ ∧ K ⊔ L = ⊤ := by
  obtain ⟨meet, join⟩ := OrderTransport.fields K L
  have both : K.fixingSubgroup ⊔ L.fixingSubgroup = ⊤ :=
    full na nb ne
      (show σ a ∈ K.fixingSubgroup ⊔ L.fixingSubgroup from
        (le_sup_left : K.fixingSubgroup ≤ K.fixingSubgroup ⊔ L.fixingSubgroup) ((ka a).mpr (.inr rfl)))
      ((le_sup_right : L.fixingSubgroup ≤ K.fixingSubgroup ⊔ L.fixingSubgroup) ((lb b).mpr (.inr rfl)))
  have common : K.fixingSubgroup ⊓ L.fixingSubgroup = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    obtain ⟨c, rfl⟩ := σ.surjective x
    have e : c = 1 := by
      by_contra h
      exact ne ((((ka c).mp hx.1).resolve_left h).symm.trans (((lb c).mp hx.2).resolve_left h))
    rw [e, map_one]
  rw [← (recover (K ⊓ L) ⊥).1, ← (recover (K ⊔ L) ⊥).1, meet, join, both, common,
    endpoints.2.2.1, endpoints.2.2.2]
  exact ⟨rfl, rfl⟩

theorem quadratic {K : Fields} {a : Label} (ka : Row K a) (na : a ≠ 1) :
    Module.finrank ℚ K = 2 := by
  have two : Nat.card K.fixingSubgroup = 2 := by
    refine (Nat.card_eq_two_iff' 1).mpr ⟨⟨σ a, (ka a).mpr (.inr rfl)⟩, ?_, ?_⟩
    · intro h
      exact na (σ.map_eq_one_iff.mp (congrArg Subtype.val h))
    · rintro ⟨x, hx⟩ h
      obtain ⟨b, rfl⟩ := σ.surjective x
      rcases (ka b).mp hx with e|e
      · exact (h (Subtype.ext (σ.map_eq_one_iff.mpr e))).elim
      · exact Subtype.ext (congrArg σ e)
  rw [IntermediateField.finrank_eq_fixingSubgroup_index E K]
  have h := K.fixingSubgroup.index_mul_card
  rw [two, IsGalois.card_aut_eq_finrank ℚ E, cyclotomicInput.2.2.1] at h
  omega

theorem changeBase :
    (∀ a, σ a ∈ ℚ⟮i⟯.fixingSubgroup ↔ a = 1 ∨ a = five) ∧
    fixedField ℚ⟮i⟯.fixingSubgroup = ℚ⟮i⟯ ∧
    ∀ τ ∈ ℚ⟮i⟯.fixingSubgroup, τ (r * i) = r * i → τ r = r := by
  refine ⟨rows.2.1, (recover ℚ⟮i⟯ ⊥).1, ?_⟩
  intro τ h eq
  have hi : i ≠ 0 := by intro e; exact changes.2.1 (by rw [e, neg_zero])
  rw [map_mul, (generator _ _).mp h] at eq
  exact mul_right_cancel₀ hi eq

theorem distinctBranches {K L : Fields} {a b : Label} (ka : Row K a) (lb : Row L b)
    (na : a ≠ 1) (nb : b ≠ 1) (ne : a ≠ b) :
    ¬ K.fixingSubgroup ≤ L.fixingSubgroup ∧ ¬K ≤ L := by
  constructor
  · intro h
    exact ne (((lb a).mp (h ((ka a).mpr (.inr rfl)))).resolve_left na)
  · intro h
    exact ne ((((ka b).mp (reversal.2 h ((lb b).mpr (.inr rfl)))).resolve_left nb).symm)

theorem productDiagram :
    (σ three r ≠ r ∧ σ three i ≠ i ∧ σ three (r * i) = r * i) ∧
    (Row ℚ⟮r⟯ seven ∧ Row ℚ⟮i⟯ five ∧ Row ℚ⟮s⟯ three) ∧
    (∀ K : Fields, K = ⊥ ∨ K = ⊤ ∨ K = ℚ⟮r⟯ ∨ K = ℚ⟮i⟯ ∨ K = ℚ⟮s⟯) ∧
    (Module.finrank ℚ ℚ⟮r⟯ = 2 ∧ Module.finrank ℚ ℚ⟮i⟯ = 2 ∧ Module.finrank ℚ ℚ⟮s⟯ = 2) ∧
    (ℚ⟮r⟯ ⊓ ℚ⟮i⟯ = (⊥ : Fields) ∧ ℚ⟮r⟯ ⊔ ℚ⟮i⟯ = (⊤ : Fields)) :=
  ⟨culprit, rows, allFields,
    ⟨quadratic rows.1 (by decide), quadratic rows.2.1 (by decide), quadratic rows.2.2 (by decide)⟩,
    twoBranches rows.1 rows.2.1 (by decide) (by decide) (by decide)⟩

end Arche.Fixing
