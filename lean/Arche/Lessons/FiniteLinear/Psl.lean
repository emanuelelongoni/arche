import Arche.Lessons.FiniteLinear.Table
import Arche.Lessons.FiniteLinear.IndexTwo
import Arche.Lessons.FiniteLinear.FalseOneDimensional

/-!
# The degrees for the projective special linear groups (`grp.finite-linear.psl`)
-/
noncomputable section
namespace Arche.Lessons.FiniteLinear.Psl
open Representation hiding ind
open Matrix Module _root_.Arche.Lessons.Induction.Support SupportB Setting
open IndexTwo (Res sgn sgn_in sgn_sq sgn_mul_sgn twist_irr res_chars)
open Cuspidal (cus cus_tab cus_eq inc Reg cyclic_count)
open scoped Classical
attribute [local instance 2000] Fintype.ofFinite

/-! ### Multisets of degrees -/

section Degrees
variable {G : Type*} [Group G]

/-- The degrees of the functions in a finite set, with multiplicities. -/
def degs (S : Set (G → ℂ)) (h : S.Finite) : Multiset ℂ := h.toFinset.val.map fun f => f 1

lemma degs_congr {S T : Set (G → ℂ)} (e : S = T) (h : S.Finite) :
    degs S h = degs T (e ▸ h) := by subst e; rfl

lemma degs_union {S T : Set (G → ℂ)} (hS : S.Finite) (hT : T.Finite) (d : Disjoint S T) :
    degs (S ∪ T) (hS.union hT) = degs S hS + degs T hT := by
  have d' : Disjoint hS.toFinset hT.toFinset := Set.Finite.disjoint_toFinset.mpr d
  unfold degs
  rw [← Multiset.map_add]
  congr 1
  rw [← Finset.disjUnion_val _ _ d']
  congr 1
  ext; simp

lemma degs_const {S : Set (G → ℂ)} (hS : S.Finite) {d : ℂ} (h : ∀ f ∈ S, f 1 = d) :
    degs S hS = Multiset.replicate S.ncard d := by
  unfold degs
  rw [Multiset.map_congr rfl (g := fun _ => d) (fun f hf => h f (by simpa using hf)),
    Multiset.map_const', Set.ncard_eq_toFinset_card S hS]
  rfl

lemma irr_finite (G : Type*) [Group G] [Finite G] : (Irr ℂ G).Finite := by
  obtain ⟨T, hT, _⟩ := Table.sum_squares (G := G)
  rw [← hT]; exact T.finite_toSet

/-- The degrees of the irreducible characters of a finite group, with multiplicities. -/
def degrees (G : Type*) [Group G] [Finite G] : Multiset ℂ := degs (Irr ℂ G) (irr_finite G)

end Degrees

/-! ### Characters on which a central subgroup acts trivially -/

section Central
variable {G : Type*} [Group G] [Finite G]

/-- The elements of `K` act trivially. -/
def Triv (K : Subgroup G) (f : G → ℂ) : Prop := ∀ z ∈ K, ∀ g, f (z * g) = f g

omit [Finite G] in
/-- Schur's lemma: a central element acts by a scalar. -/
lemma schur {n : ℕ} (ρ : Representation ℂ G (Fin n → ℂ)) [IsIrreducible ρ] {z : G}
    (hz : z ∈ Subgroup.center G) : ∃ c : ℂ, ρ z = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (k := ℂ) (ρ := ρ)).2 ⟨ρ z, fun h => by
      change ρ z * ρ h = ρ h * ρ z
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz h]⟩
  exact ⟨c, (congrArg IntertwiningMap.toLinearMap hc).symm⟩

omit [Finite G] in
lemma scalar {χ : G → ℂ} (h : χ ∈ Irr ℂ G) {z : G} (hz : z ∈ Subgroup.center G) :
    ∃ c : ℂ, ∀ g, χ (z * g) = c * χ g := by
  obtain ⟨n, ρ, _, rfl⟩ := h
  obtain ⟨c, hc⟩ := schur ρ hz
  refine ⟨c, fun g => ?_⟩
  have e : ρ (z * g) = c • ρ g := by rw [map_mul, hc]; rfl
  rw [character, e, map_smul, smul_eq_mul]; rfl

omit [Finite G] in
lemma triv_iff {K : Subgroup G} (hK : K ≤ Subgroup.center G) {χ : G → ℂ} (h : χ ∈ Irr ℂ G) :
    Triv K χ ↔ ∀ z ∈ K, χ z = χ 1 := by
  refine ⟨fun t z hz => by simpa using t z hz 1, fun t z hz g => ?_⟩
  obtain ⟨c, hc⟩ := scalar h (hK hz)
  obtain ⟨n, hn, e⟩ := irr_one h
  have h1 := hc 1
  rw [mul_one, t z hz, e] at h1
  have : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have : c = 1 := by field_simp at h1; exact h1.symm
  rw [hc, this, one_mul]

/-- Two functions that are not orthogonal have the same scalar at a central element. -/
lemma same_scalar {f h : G → ℂ} (p : pr f h ≠ 0) {z : G} (hz : z ∈ Subgroup.center G) {c d : ℂ}
    (hc : ∀ g, f (z * g) = c * f g) (hd : ∀ g, h (z * g) = d * h g) : c = d := by
  apply mul_right_cancel₀ p
  have e : pr f h = (Nat.card G : ℂ)⁻¹ * ∑ g : G, f (z * g) * h (z * g)⁻¹ := by
    have t := (Equiv.sum_comp (Equiv.mulLeft z) (fun g => f g * h g⁻¹)).symm
    exact congrArg (fun x => (Nat.card G : ℂ)⁻¹ * x) t
  have k (g : G) : d * h (z * g)⁻¹ = h g⁻¹ := by
    rw [← hd, _root_.mul_inv_rev, ← Subgroup.mem_center_iff.mp hz, inv_mul_cancel_right]
  calc c * pr f h = (Nat.card G : ℂ)⁻¹ * ∑ g : G, d * (f (z * g) * h (z * g)⁻¹) := by
        unfold pr
        rw [mul_left_comm, Finset.mul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
        rw [← k g, hc]; ring
    _ = d * pr f h := by rw [← Finset.mul_sum, e]; ring

/-- The irreducible characters of a quotient by a central subgroup are the irreducible characters on
which the subgroup acts trivially. -/
lemma inflate {A C : Type*} [Group A] [Finite A] [Group C] [Finite C] (p : A →* C)
    (hp : Function.Surjective p) (hK : p.ker ≤ Subgroup.center A)
    (hf : {ψ | ψ ∈ Irr ℂ A ∧ Triv p.ker ψ}.Finite) :
    degrees C = degs {ψ | ψ ∈ Irr ℂ A ∧ Triv p.ker ψ} hf := by
  have inj : Function.Injective fun f : C → ℂ => fun a => f (p a) := fun f h e => by
    ext c; obtain ⟨a, rfl⟩ := hp c; exact congrFun e a
  have im : (fun f : C → ℂ => fun a => f (p a)) '' Irr ℂ C = {ψ | ψ ∈ Irr ℂ A ∧ Triv p.ker ψ} := by
    ext ψ
    constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨n, _, e⟩ := irr_one hf
      refine ⟨irr_of_norm (chars_virt (chars_comp p (irr_sub hf))) ?_ (n := n) (by simpa using e),
        fun z hz g => ?_⟩
      · have cK : (Nat.card p.ker : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
        have cC : (Nat.card C : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
        have cA : (Nat.card A : ℂ) = Nat.card p.ker * Nat.card C := by
          rw [← p.ker.card_mul_index, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hp,
            Subgroup.card_top]; push_cast; rfl
        have s := sum_quot p.ker (fun x : A ⧸ p.ker =>
          f (QuotientGroup.quotientKerEquivOfSurjective p hp x) *
            f (QuotientGroup.quotientKerEquivOfSurjective p hp x)⁻¹)
        have s2 := Equiv.sum_comp (QuotientGroup.quotientKerEquivOfSurjective p hp).toEquiv
          (fun c => f c * f c⁻¹)
        have s : ∑ a : A, f (p a) * f (p a)⁻¹ = Nat.card p.ker * ∑ c : C, f c * f c⁻¹ :=
          s.trans (congrArg (fun x => (Nat.card p.ker : ℂ) * x) s2)
        have o := pr_self hf
        unfold pr at o ⊢
        simp only [map_inv]
        rw [s, cA, ← o]
        field_simp
      · change f (p (z * g)) = f (p g)
        rw [map_mul, MonoidHom.mem_ker.mp hz, one_mul]
    · rintro ⟨hψ, t⟩
      obtain ⟨n, ρ, hρ, rfl⟩ := hψ
      obtain ⟨m, hm, e⟩ := irr_one (irr_mem ρ)
      -- the kernel acts trivially
      have k : p.ker ≤ MonoidHom.ker ρ := fun z hz => by
        obtain ⟨c, hc⟩ := schur ρ (hK hz)
        have h1 := t z hz 1
        rw [mul_one, character, hc, map_smul, LinearMap.trace_id, char_one, smul_eq_mul] at h1
        have h0 : (finrank ℂ (Fin n → ℂ) : ℂ) ≠ 0 := by
          rw [← char_one ρ, e]; exact_mod_cast (by omega : m ≠ 0)
        have : c = 1 := by field_simp at h1; exact h1
        rw [MonoidHom.mem_ker, hc, this, one_smul]; rfl
      have same {a a' : A} (h : p a = p a') : ρ a = ρ a' := by
        have := MonoidHom.mem_ker.mp (k (MonoidHom.mem_ker.mpr
          (show p (a * a'⁻¹) = 1 by rw [map_mul, map_inv, h, mul_inv_cancel])))
        rw [← inv_mul_cancel_right a a', map_mul, this, one_mul]
      let i := Function.surjInv hp
      have hi (c : C) : p (i c) = c := Function.surjInv_eq hp c
      let σ : Representation ℂ C (Fin n → ℂ) :=
        { toFun := fun c => ρ (i c)
          map_one' := (same (by rw [hi, map_one])).trans (map_one ρ)
          map_mul' := fun c d => (same (by rw [hi, map_mul, hi, hi])).trans (map_mul ρ _ _) }
      have hσ (a : A) : σ (p a) = ρ a := same (hi _)
      refine ⟨σ.character, ⟨n, σ, ?_, rfl⟩, ?_⟩
      · have nt : Nontrivial (Fin n → ℂ) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ A) ρ.asModule
        have : Nontrivial (Subrepresentation σ) := ⟨⊥, ⊤, fun h =>
          (bot_ne_top : (⊥ : Submodule ℂ (Fin n → ℂ)) ≠ ⊤)
            (congrArg Subrepresentation.toSubmodule h)⟩
        refine { eq_bot_or_eq_top := fun U => ?_ }
        let U' : Subrepresentation ρ := ⟨U.toSubmodule, fun a v hv => by
          rw [← hσ]; exact U.apply_mem_toSubmodule (p a) hv⟩
        rcases eq_bot_or_eq_top U' with h | h
        · exact Or.inl (Subrepresentation.toSubmodule_injective
            (congrArg (fun W : Subrepresentation ρ => W.toSubmodule) h))
        · exact Or.inr (Subrepresentation.toSubmodule_injective
            (congrArg (fun W : Subrepresentation ρ => W.toSubmodule) h))
      · ext a
        change LinearMap.trace ℂ _ (σ (p a)) = _
        rw [hσ]; rfl
  unfold degrees degs
  have : hf.toFinset = (irr_finite C).toFinset.image fun f a => f (p a) := by
    ext ψ; rw [Set.Finite.mem_toFinset, ← im]; simp
  rw [this, Finset.image_val_of_injOn inj.injOn, Multiset.map_map]
  refine Multiset.map_congr rfl fun f _ => ?_
  simp

end Central

/-! ### Step 5, for any subgroup of index two -/

section Pairs
variable {G : Type*} [Group G] [Finite G] {N : Subgroup G} {η : G →* ℤˣ}

/-- A set of irreducible characters that contains with `χ` also the partner `ηχ ≠ χ`. -/
structure Paired (η : G →* ℤˣ) (X : Set (G → ℂ)) : Prop where
  irr : X ⊆ Irr ℂ G
  tw : ∀ χ ∈ X, sgn η * χ ∈ X
  ne : ∀ χ ∈ X, sgn η * χ ≠ χ

lemma Paired.fin {X : Set (G → ℂ)} (h : Paired η X) : X.Finite := (irr_finite G).subset h.irr

omit [Finite G] in
lemma Paired.union {X Y : Set (G → ℂ)} (hX : Paired η X) (hY : Paired η Y) : Paired η (X ∪ Y) :=
  ⟨Set.union_subset hX.irr hY.irr, fun χ h => h.imp (hX.tw χ) (hY.tw χ),
    fun χ h => h.elim (hX.ne χ) (hY.ne χ)⟩

lemma occ_self {A : Type*} [Group A] (ψ : A → ℂ) : Occurs ψ ψ :=
  ⟨0, chars_zero, (add_zero ψ).symm⟩

/-- Partners have the same restriction, and no others. -/
lemma res_iff (hN : N.index = 2) (hη : η.ker = N) {X : Set (G → ℂ)} (hX : Paired η X)
    {χ χ' : G → ℂ} (h : χ ∈ X) (h' : χ' ∈ Irr ℂ G) :
    Res N χ = Res N χ' ↔ χ' = χ ∨ χ' = sgn η * χ := by
  constructor
  · intro e
    by_contra! q
    have i := IndexTwo.irreducible hN hη (hX.irr h) (hX.ne χ h)
    exact IndexTwo.no_common hN hη (hX.irr h) h' q.1 q.2 i ⟨occ_self _, e ▸ occ_self _⟩
  · rintro (rfl | rfl)
    · rfl
    · ext y; simp [Res, sgn_in hη y.2]

/-- So the number of the restrictions is one half. -/
lemma half (hN : N.index = 2) (hη : η.ker = N) {X : Set (G → ℂ)} (hX : Paired η X) :
    2 * (Res N '' X).ncard = X.ncard := by
  have : Finite X := hX.fin
  have := card_two_to_one (fun χ : X => (⟨sgn η * χ.1, hX.tw _ χ.2⟩ : X))
    (fun χ : X => Res N χ.1) (fun χ h => hX.ne _ χ.2 (congrArg Subtype.val h))
    (fun χ χ' => by
      rw [res_iff hN hη hX χ.2 (hX.irr χ'.2), Subtype.ext_iff, Subtype.ext_iff])
  rwa [Set.image_eq_range]

/-- The degrees of the restrictions of paired characters of the same degree. -/
lemma half_degs (hN : N.index = 2) (hη : η.ker = N) {X : Set (G → ℂ)} (hX : Paired η X) {d : ℂ}
    (hd : ∀ χ ∈ X, χ 1 = d) {n : ℕ} (hn : X.ncard = 2 * n) :
    degs (Res N '' X) (hX.fin.image _) = Multiset.replicate n d := by
  rw [degs_const (d := d) _ (by rintro _ ⟨χ, h, rfl⟩; exact hd χ h)]
  congr 1
  have := half hN hη hX
  omega

lemma union_degs (hN : N.index = 2) (hη : η.ker = N) {X Y : Set (G → ℂ)} (hX : Paired η X)
    (hY : Paired η Y) (d : Disjoint X Y) :
    degs (Res N '' (X ∪ Y)) ((hX.union hY).fin.image _) =
      degs (Res N '' X) (hX.fin.image _) + degs (Res N '' Y) (hY.fin.image _) := by
  rw [degs_congr (Set.image_union _ _ _), degs_union]
  rw [Set.disjoint_left]
  rintro _ ⟨χ, h, rfl⟩ ⟨χ', h', e⟩
  rcases (res_iff hN hη hX h (hY.irr h')).mp e.symm with rfl | rfl
  · exact Set.disjoint_left.mp d h h'
  · exact Set.disjoint_left.mp d (hX.tw _ h) h'

/-- The characters of `N` that occur in the restrictions, if one character is its own partner: it
gives two characters of half the degree. -/
lemma assemble (hN : N.index = 2) (hη : η.ker = N) {X : Set (G → ℂ)} (hX : Paired η X)
    {χ₀ : G → ℂ} (h₀ : χ₀ ∈ Irr ℂ G) (e₀ : sgn η * χ₀ = χ₀) {d : ℕ} (hd : χ₀ 1 = 2 * d)
    {R : Set (N → ℂ)} (hR : ∀ ψ, ψ ∈ R ↔ ψ ∈ Irr ℂ N ∧ ∃ χ, (χ = χ₀ ∨ χ ∈ X) ∧ Occurs ψ (Res N χ))
    (fR : R.Finite) :
    degs R fR = degs (Res N '' X) (hX.fin.image _) + Multiset.replicate 2 (d : ℂ) := by
  obtain ⟨ψ₁, h₁, ψ₂, h₂, ne, e⟩ := IndexTwo.two_parts hN hη h₀ e₀
  have deg := IndexTwo.same_degree hN h₀ h₁ h₂ ne e
  have sum : ψ₁ 1 + ψ₂ 1 = 2 * d := by rw [← hd]; exact (congrFun e 1).symm
  have d₂ : ψ₂ 1 = d := by rw [deg] at sum; linear_combination sum / 2
  have o₁ : Occurs ψ₁ (Res N χ₀) := ⟨ψ₂, irr_sub h₂, e⟩
  have o₂ : Occurs ψ₂ (Res N χ₀) := ⟨ψ₁, irr_sub h₁, by rw [e, add_comm]⟩
  have eq : R = Res N '' X ∪ {ψ₁, ψ₂} := by
    ext ψ
    rw [hR]
    constructor
    · rintro ⟨hψ, χ, rfl | h, o⟩
      · right
        rw [occurs_iff (res_chars N (irr_sub h₀)) hψ, e, pr_add, pr_irr_irr h₁ hψ,
          pr_irr_irr h₂ hψ] at o
        by_contra q
        rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at q
        rw [ite_eq_right (Ne.symm q.1), ite_eq_right (Ne.symm q.2), add_zero] at o
        exact o rfl
      · left
        have i := IndexTwo.irreducible hN hη (hX.irr h) (hX.ne χ h)
        rw [occurs_iff (irr_sub i) hψ, pr_irr_irr i hψ] at o
        exact ⟨χ, h, by by_contra q; exact o (ite_eq_right q)⟩
    · rintro (⟨χ, h, rfl⟩ | rfl | rfl)
      · exact ⟨IndexTwo.irreducible hN hη (hX.irr h) (hX.ne χ h), χ, Or.inr h, occ_self _⟩
      · exact ⟨h₁, χ₀, Or.inl rfl, o₁⟩
      · exact ⟨h₂, χ₀, Or.inl rfl, o₂⟩
  have dis : Disjoint (Res N '' X) {ψ₁, ψ₂} := by
    rw [Set.disjoint_left]
    rintro _ ⟨χ, h, rfl⟩ hψ
    have i := IndexTwo.irreducible hN hη (hX.irr h) (hX.ne χ h)
    have o : Occurs (Res N χ) (Res N χ₀) := by
      rcases hψ with q | q
      · rw [q]; exact o₁
      · rw [Set.mem_singleton_iff.mp q]; exact o₂
    refine IndexTwo.no_common hN hη (hX.irr h) h₀ ?_ ?_ i ⟨occ_self _, o⟩
    · rintro rfl; exact hX.ne _ h e₀
    · intro q
      have e : χ = χ₀ := by rw [← e₀, q, sgn_mul_sgn]
      exact hX.ne χ h (e ▸ e₀)
  rw [degs_congr eq, degs_union (hX.fin.image _) (Set.toFinite _) dis,
    degs_const (d := (d : ℂ)) (S := {ψ₁, ψ₂}) _ (by
      rintro f (rfl | hf)
      · rw [deg, d₂]
      · rw [Set.mem_singleton_iff.mp hf, d₂]), Set.ncard_pair ne]

end Pairs

/-! ### Steps 3 and 4: square roots of the character of order two -/

section Cyclic
variable {C : Type*} [CommGroup C] [Finite C] [IsCyclic C] {e : C}

lemma involution (he : e ≠ 1) (he2 : e ^ 2 = 1) {z : C} (hz : z ^ 2 = 1) : z = 1 ∨ z = e := by
  by_contra! q
  have h := IsCyclic.card_pow_eq_one_le (α := C) (n := 2) two_pos
  have sub : ({1, e, z} : Finset C) ⊆ Finset.univ.filter fun a => a ^ 2 = 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter]
    rcases hx with rfl | rfl | rfl
    · exact ⟨Finset.mem_univ _, one_pow 2⟩
    · exact ⟨Finset.mem_univ _, he2⟩
    · exact ⟨Finset.mem_univ _, hz⟩
  have c : ({1, e, z} : Finset C).card = 3 :=
    Finset.card_eq_three.mpr ⟨1, e, z, he.symm, q.1.symm, q.2.symm, rfl⟩
  have := Finset.card_le_card sub
  omega

/-- In a cyclic group whose order is divisible by `4` the element of order two is a square. -/
lemma has_root (h4 : 4 ∣ Nat.card C) (he2 : e ^ 2 = 1) : ∃ x : C, x ^ 2 = e := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := C)
  obtain ⟨k, rfl⟩ := hg e
  have o : orderOf g = Nat.card C := orderOf_eq_card_of_forall_mem_zpowers fun x => by
    obtain ⟨n, rfl⟩ := hg x; exact Subgroup.npow_mem_zpowers g n
  have d : 4 ∣ k * 2 := h4.trans (o ▸ orderOf_dvd_of_pow_eq_one (by
    dsimp only at he2; rwa [← pow_mul] at he2))
  obtain ⟨j, rfl⟩ : 2 ∣ k := by omega
  exact ⟨g ^ j, by dsimp only; rw [← pow_mul, mul_comm]⟩

omit [Finite C] [IsCyclic C] in
/-- Otherwise it is not. -/
lemma no_root (h4 : ¬ 4 ∣ Nat.card C) (he : e ≠ 1) (he2 : e ^ 2 = 1) (x : C) : x ^ 2 ≠ e := by
  rintro rfl
  have : orderOf x = 2 ^ (1 + 1) := orderOf_eq_prime_pow (by simpa using he)
    (by rw [pow_succ, pow_one, pow_mul]; exact he2)
  exact h4 (by have h := orderOf_dvd_natCard x; rwa [this] at h)

variable {G : Type*} [Group G] {η : G →* ℤˣ} {ch : C → G → ℂ}

/-- A family of characters, with one for every pair `x, x⁻¹` with `x ^ 2 ≠ 1`, such that the
multiplication by the character `η` of `G` corresponds to the multiplication by the element `e` of
order two. -/
lemma family (he : e ≠ 1) (he2 : e ^ 2 = 1)
    (hch : ∀ x y, x ^ 2 ≠ 1 → y ^ 2 ≠ 1 → (ch x = ch y ↔ y = x ∨ y = x⁻¹))
    (tw : ∀ x, sgn η * ch x = ch (x * e)) :
    (∀ χ ∈ ch '' {x | x ^ 2 ≠ 1}, sgn η * χ ∈ ch '' {x | x ^ 2 ≠ 1}) ∧
    2 * (ch '' {x | x ^ 2 ≠ 1}).ncard + 2 = Nat.card C ∧
    (4 ∣ Nat.card C → ∃ χ₀ ∈ ch '' {x | x ^ 2 ≠ 1}, sgn η * χ₀ = χ₀ ∧
      ∀ χ ∈ ch '' {x | x ^ 2 ≠ 1}, sgn η * χ = χ → χ = χ₀) ∧
    (¬ 4 ∣ Nat.card C → ∀ χ ∈ ch '' {x | x ^ 2 ≠ 1}, sgn η * χ ≠ χ) := by
  have mv {x : C} (hx : x ^ 2 ≠ 1) : (x * e) ^ 2 ≠ 1 := by rwa [mul_pow, he2, mul_one]
  -- the partner of `x` is equal to `x` exactly if `x ^ 2 = e`
  have fix {x : C} (hx : x ^ 2 ≠ 1) : sgn η * ch x = ch x ↔ x ^ 2 = e := by
    rw [tw, eq_comm, hch _ _ hx (mv hx)]
    have e1 : e⁻¹ = e := inv_eq_of_mul_eq_one_left (by rwa [← sq])
    constructor
    · rintro (h | h)
      · exact absurd (mul_eq_left.mp h) he
      · exact (mul_eq_one_iff_eq_inv.mp
          (show x ^ 2 * e = 1 by rw [sq, mul_assoc, h, mul_inv_cancel])).trans e1
    · intro h
      exact Or.inr (eq_inv_of_mul_eq_one_left (by rw [mul_right_comm, ← sq, h, ← sq, he2]))
  refine ⟨?_, ?_, fun h4 => ?_, fun h4 => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x * e, mv hx, (tw x).symm⟩
  · have h := card_two_to_one (fun x : {x : C // x ^ 2 ≠ 1} => (⟨x.1⁻¹, by
        rw [inv_pow]; exact inv_ne_one.mpr x.2⟩ : {x : C // x ^ 2 ≠ 1})) (fun x => ch x.1)
      (fun x q => x.2 (by
        have q : x.1⁻¹ = x.1 := congrArg Subtype.val q
        rw [sq]; nth_rewrite 1 [← q]; exact inv_mul_cancel _))
      (fun x y => by rw [hch _ _ x.2 y.2, Subtype.ext_iff, Subtype.ext_iff])
    have t : Nat.card {x : C // x ^ 2 = 1} = 2 := by
      have : {x : C | x ^ 2 = 1} = {1, e} := by
        ext x
        exact ⟨fun h => involution he he2 h, by rintro (rfl | rfl); exacts [one_pow 2, he2]⟩
      change Nat.card {x : C | x ^ 2 = 1} = 2
      rw [this]; exact Set.ncard_pair he.symm
    have c := Fintype.card_subtype_compl (fun x : C => x ^ 2 = 1)
    have l := Fintype.card_subtype_le (fun x : C => x ^ 2 = 1)
    simp only [← Nat.card_eq_fintype_card] at c l
    rw [t] at c l
    have i : ch '' {x | x ^ 2 ≠ 1} = Set.range fun x : {x : C // x ^ 2 ≠ 1} => ch x.1 :=
      Set.image_eq_range _ _
    rw [i, h]
    have c : Nat.card {x : C // x ^ 2 ≠ 1} = Nat.card C - 2 := c
    omega
  · obtain ⟨x, hx⟩ := has_root h4 he2
    have hx1 : x ^ 2 ≠ 1 := hx ▸ he
    refine ⟨ch x, ⟨x, hx1, rfl⟩, (fix hx1).mpr hx, ?_⟩
    -- there are two solutions, and they are inverse to each other
    rintro _ ⟨y, hy, rfl⟩ h
    have hy' := (fix hy).mp h
    rw [hch _ _ hy hx1]
    rcases involution he he2 (z := x * y⁻¹) (by rw [mul_pow, inv_pow, hx, hy', mul_inv_cancel])
      with k | k
    · exact Or.inl (mul_inv_eq_one.mp k)
    · right
      rw [← hy', mul_inv_eq_iff_eq_mul] at k
      rw [eq_inv_iff_mul_eq_one, k, ← pow_succ, ← pow_succ, show 2 + 1 + 1 = 2 * 2 from rfl,
        pow_mul, hy', he2]
  · rintro _ ⟨x, hx, rfl⟩ h
    exact no_root h4 he he2 x ((fix hx).mp h)

end Cyclic

/-! ### Step 1: a subgroup of index two -/

section Group
variable {F : Type*} [Field F] [Finite F]

lemma cyclic_dvd {q : ℕ} (hq : Odd q) (h : 1 < q) : 2 ∣ q - 1 := by
  obtain ⟨k, rfl⟩ := hq; exact ⟨k, by omega⟩

/-- For odd `q` there is a homomorphism `η` from `F ∖ {0}` to `{1, -1}` that is `1` exactly on the
squares, and the squares have the index two. -/
lemma exists_eta (hq : Odd (Nat.card F)) : (powMonoidHom 2 : Fˣ →* Fˣ).range.index = 2 ∧
    ∃ η : Fˣ →* ℤˣ, η.ker = (powMonoidHom 2 : Fˣ →* Fˣ).range := by
  have i : (powMonoidHom 2 : Fˣ →* Fˣ).range.index = 2 := by
    rw [IsCyclic.index_powMonoidHom_range, Nat.card_units]
    exact Nat.gcd_eq_right (cyclic_dvd hq Finite.one_lt_card)
  exact ⟨i, (IndexTwo.sign_exists _ i).exists⟩

variable (η : Fˣ →* ℤˣ)

/-- `η ∘ det`. -/
def ed : GL (Fin 2) F →* ℤˣ := η.comp GeneralLinearGroup.det

/-- `N`, the kernel of `η ∘ det`. -/
def NN : Subgroup (GL (Fin 2) F) := (ed η).ker

/-- `η` with complex values. -/
def et : Fˣ →* ℂˣ := (Units.map (Int.castRingHom ℂ).toMonoidHom).comp η

omit [Finite F] in
lemma sgn_ed (g : GL (Fin 2) F) : sgn (ed η) g = dt (et η) g := by
  simp [sgn, ed, dt, et]

omit [Finite F] in
lemma det_surj : Function.Surjective (GeneralLinearGroup.det : GL (Fin 2) F →* Fˣ) := fun a =>
  ⟨dg a 1, Units.ext (by simp [det_fin_two])⟩

variable {η}

lemma index_NN (hq : Odd (Nat.card F)) (h : η.ker = (powMonoidHom 2 : Fˣ →* Fˣ).range) :
    (NN η).index = 2 := by
  have : NN η = η.ker.comap GeneralLinearGroup.det := by ext; rfl
  rw [this, Subgroup.index_comap_of_surjective _ det_surj, h]
  exact (exists_eta hq).1

omit [Finite F] in
lemma mem_NN (h : η.ker = (powMonoidHom 2 : Fˣ →* Fˣ).range) {g : GL (Fin 2) F} :
    g ∈ NN η ↔ ∃ a : Fˣ, a ^ 2 = GeneralLinearGroup.det g := by
  change GeneralLinearGroup.det g ∈ η.ker ↔ _
  rw [h]; rfl

omit [Finite F] in
lemma det_sc (a : Fˣ) : GeneralLinearGroup.det (sc a) = a ^ 2 :=
  Units.ext (by simp [det_fin_two, sq])

omit [Finite F] in
lemma sc_NN (h : η.ker = (powMonoidHom 2 : Fˣ →* Fˣ).range) (a : Fˣ) : sc a ∈ NN η :=
  (mem_NN h).mpr ⟨a, (det_sc a).symm⟩

omit [Finite F] in
lemma Z_center : Z F ≤ Subgroup.center (GL (Fin 2) F) := by
  rintro _ ⟨a, rfl⟩
  refine Subgroup.mem_center_iff.mpr fun g => gl_ext ?_
  change g.val * (sc a).val = (sc a).val * g.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- `Z` as a subgroup of `N`. -/
abbrev ZN (η : Fˣ →* ℤˣ) : Subgroup (NN η) := (Z F).subgroupOf (NN η)

omit [Finite F] in
lemma ZN_center : ZN η ≤ Subgroup.center (NN η) := fun z hz => by
  refine Subgroup.mem_center_iff.mpr fun g => Subtype.ext ?_
  exact Subgroup.mem_center_iff.mp (Z_center (Subgroup.mem_subgroupOf.mp hz)) g.1

instance : (ZN η).Normal := ⟨fun z hz g => by
  rw [Subgroup.mem_center_iff.mp (ZN_center hz) g, mul_inv_cancel_right]; exact hz⟩

omit [Finite F] in
/-- The centre of `SL₂(F)` is `{1, -1}`. -/
lemma center_SL : (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) :
    Set (Matrix.SpecialLinearGroup (Fin 2) F)) =
    {1, -1} := by
  ext A
  rw [SetLike.mem_coe, Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, e⟩
    rw [Fintype.card_fin, sq, mul_self_eq_one_iff] at hr
    rcases hr with rfl | rfl
    · left; exact Subtype.ext (by rw [← e]; simp)
    · right; exact Subtype.ext (by rw [← e, map_neg, map_one]; rfl)
  · rintro (rfl | rfl)
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨-1, by simp, by rw [map_neg, map_one]; rfl⟩

omit [Finite F] in
/-- An element of `SL₂(F)` lies in the centre exactly if it is scalar: `Z ∩ SL₂(F) = {1, -1}`. -/
lemma toGL_Z (A : SpecialLinearGroup (Fin 2) F) :
    SpecialLinearGroup.toGL A ∈ Z F ↔ A ∈ Subgroup.center (SpecialLinearGroup (Fin 2) F) := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨a, h⟩
    have h : (sc a).val = A.1 := congrArg Units.val h
    refine ⟨a, ?_, ?_⟩
    · have := A.2
      rw [← h] at this
      simpa [det_fin_two, sq] using this
    · rw [← h]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · rintro ⟨r, hr, e⟩
    have r0 : r ≠ 0 := by rintro rfl; simp at hr
    refine ⟨Units.mk0 r r0, gl_ext ?_⟩
    change (sc _).val = A.1
    rw [← e]; ext i j; fin_cases i <;> fin_cases j <;> simp

variable (F) in
/-- `SL₂(F) → N`. -/
def slN (h : η.ker = (powMonoidHom 2 : Fˣ →* Fˣ).range) : SpecialLinearGroup (Fin 2) F →* NN η :=
  SpecialLinearGroup.toGL.codRestrict (NN η) fun A => (mem_NN h).mpr ⟨1, by
    rw [one_pow]; exact Units.ext A.2.symm⟩

omit [Finite F] in
/-- `N = Z · SL₂(F)`, so `SL₂(F) → N/Z` is surjective. -/
lemma sl_surj (h : η.ker = (powMonoidHom 2 : Fˣ →* Fˣ).range) :
    Function.Surjective ((QuotientGroup.mk' (ZN η)).comp (slN F h)) := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
  obtain ⟨a, ha⟩ := (mem_NN h).mp g.2
  let s : GL (Fin 2) F := (sc a)⁻¹ * g.1
  have ds : s.val.det = 1 := by
    have : GeneralLinearGroup.det s = 1 := by
      rw [map_mul, map_inv, det_sc, ha, inv_mul_cancel]
    exact congrArg Units.val this
  refine ⟨⟨s.val, ds⟩, ?_⟩
  refine (QuotientGroup.eq (s := ZN η)).mpr ?_
  rw [Subgroup.mem_subgroupOf]
  have e : (slN F h ⟨s.val, ds⟩ : GL (Fin 2) F) = s := gl_ext rfl
  rw [Subgroup.coe_mul, Subgroup.coe_inv, e]
  refine ⟨a, ?_⟩
  have c := Subgroup.mem_center_iff.mp (Z_center ⟨a, rfl⟩) g.1
  change sc a = s⁻¹ * g.1
  change g.1 * sc a = sc a * g.1 at c
  simp only [s, _root_.mul_inv_rev, inv_inv]
  rw [mul_assoc, ← c, inv_mul_cancel_left]

omit [Finite F] in
lemma sl_ker (h : η.ker = (powMonoidHom 2 : Fˣ →* Fˣ).range) :
    ((QuotientGroup.mk' (ZN η)).comp (slN F h)).ker =
      Subgroup.center (SpecialLinearGroup (Fin 2) F) := by
  ext A
  rw [← toGL_Z, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  rfl

/-- Step 1: `N/Z` is isomorphic to `PSL₂(F)`. -/
def psIso (h : η.ker = (powMonoidHom 2 : Fˣ →* Fˣ).range) :
    ProjectiveSpecialLinearGroup (Fin 2) F ≃* NN η ⧸ ZN η :=
  (QuotientGroup.quotientMulEquivOfEq (sl_ker h).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (sl_surj h))

/-- The irreducible characters of `PSL₂(F)` are those of `N` on which `Z` acts trivially. -/
lemma degrees_psl (h : η.ker = (powMonoidHom 2 : Fˣ →* Fˣ).range) :
    degrees (ProjectiveSpecialLinearGroup (Fin 2) F) =
      degs {ψ | ψ ∈ Irr ℂ (NN η) ∧ Triv (ZN η) ψ} ((irr_finite _).subset fun _ h => h.1) := by
  let p : NN η →* ProjectiveSpecialLinearGroup (Fin 2) F :=
    (psIso h).symm.toMonoidHom.comp (QuotientGroup.mk' (ZN η))
  have k : p.ker = ZN η := by
    ext z
    rw [MonoidHom.mem_ker]
    change (psIso h).symm (QuotientGroup.mk' (ZN η) z) = 1 ↔ _
    rw [MulEquiv.map_eq_one_iff, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  have hs : Function.Surjective p :=
    (psIso h).symm.surjective.comp (QuotientGroup.mk'_surjective _)
  have := inflate p hs (k ▸ ZN_center) ((irr_finite _).subset fun _ h => h.1)
  rw [this]
  exact degs_congr (by rw [k]) _

/-- Every such character occurs in the restriction of an irreducible character of `G` on which `Z`
acts trivially, and these restrictions contain no others. -/
lemma mem_iff (h : η.ker = (powMonoidHom 2 : Fˣ →* Fˣ).range) (ψ : NN η → ℂ) :
    ψ ∈ {ψ | ψ ∈ Irr ℂ (NN η) ∧ Triv (ZN η) ψ} ↔ ψ ∈ Irr ℂ (NN η) ∧
      ∃ χ, (χ ∈ Irr ℂ (GL (Fin 2) F) ∧ Triv (Z F) χ) ∧ Occurs ψ (Res (NN η) χ) := by
  constructor
  · rintro ⟨hψ, t⟩
    obtain ⟨χ, hχ, o⟩ := IndexTwo.every (NN η) hψ
    refine ⟨hψ, χ, ⟨hχ, ?_⟩, o⟩
    rintro _ ⟨a, rfl⟩ g
    have hz : sc a ∈ NN η := sc_NN h a
    have mz : (⟨sc a, hz⟩ : NN η) ∈ ZN η := Subgroup.mem_subgroupOf.mpr ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := scalar hχ (Z_center ⟨a, rfl⟩)
    have p := (occurs_iff (res_chars (NN η) (irr_sub hχ)) hψ).mp o
    have := same_scalar p (z := ⟨sc a, hz⟩) (ZN_center mz) (c := c) (d := 1) (fun g => hc g.1)
      (fun g => by rw [t _ mz, one_mul])
    exact (hc g).trans (by rw [this, one_mul])
  · rintro ⟨hψ, χ, ⟨hχ, t⟩, o⟩
    refine ⟨hψ, fun z hz g => ?_⟩
    obtain ⟨c, hc⟩ := scalar hψ (ZN_center hz)
    have p := (occurs_iff (res_chars (NN η) (irr_sub hχ)) hψ).mp o
    have := same_scalar p (z := z) (ZN_center hz) (c := 1) (d := c)
      (fun g => by rw [one_mul]; exact t _ (Subgroup.mem_subgroupOf.mp hz) g.1) hc
    rw [hc, ← this, one_mul]

/-! Rules for groups of characters. -/

lemma d_one {A : Type*} [Group A] (x : A →* ℂˣ) : 1 * x = x := one_mul x
lemma d_sq {A : Type*} [Group A] (x : A →* ℂˣ) : x * x = x ^ 2 := (sq x).symm
lemma d_inv {A : Type*} [Group A] {x y : A →* ℂˣ} : y = x⁻¹ ↔ x * y = 1 :=
  ⟨fun h => h ▸ mul_inv_cancel x, fun h => eq_inv_of_mul_eq_one_right (a := x) (b := y) h⟩
lemma d_self {A : Type*} [Group A] (x : A →* ℂˣ) : x = x⁻¹ ↔ x ^ 2 = 1 := by rw [d_inv, d_sq]
lemma d_mul {A : Type*} [Group A] (x y : A →* ℂˣ) : (x * y)⁻¹ = x⁻¹ * y⁻¹ := _root_.mul_inv x y

/-! ### Step 2: the characters of `G` on which `Z` acts trivially -/

omit [Finite F] in
lemma triv_Z {χ : GL (Fin 2) F → ℂ} (h : χ ∈ Irr ℂ (GL (Fin 2) F)) :
    Triv (Z F) χ ↔ ∀ a, χ (sc a) = χ 1 := by
  rw [triv_iff Z_center h]
  exact ⟨fun t a => t _ ⟨a, rfl⟩, fun t z ⟨a, e⟩ => e ▸ t a⟩

omit [Finite F] in
lemma et_sq (a : Fˣ) : et η a ^ 2 = 1 := by
  rcases Int.units_eq_one_or (η a) with h | h <;> ext <;> simp [et, h]

omit [Finite F] in
lemma et_two : et η ^ 2 = 1 := by ext a; rw [MonoidHom.pow_apply, et_sq]; rfl

omit [Finite F] in
lemma et_pow (a : Fˣ) : et η (a ^ 2) = 1 := by rw [map_pow, et_sq]

lemma et_ne (hq : Odd (Nat.card F)) (h : η.ker = (powMonoidHom 2 : Fˣ →* Fˣ).range) :
    et η ≠ 1 := by
  intro e
  have t : η.ker = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro a
    rw [MonoidHom.mem_ker]
    have := congrArg Units.val (congrArg (fun f : Fˣ →* ℂˣ => f a) e)
    rcases Int.units_eq_one_or (η a) with h | h
    · exact h
    · simp [et, h] at this; norm_num at this
  have := (exists_eta hq).1
  rw [← h, t, Subgroup.index_top] at this
  omega

/-- The first two families: `ch α` for `α ^ 2 = 1`, that is, for `α = 1` and `α = η`. -/
lemma two_family {ch : (Fˣ →* ℂˣ) → GL (Fin 2) F → ℂ} (hq : Odd (Nat.card F))
    (h : η.ker = (powMonoidHom 2 : Fˣ →* Fˣ).range) (irr : ∀ α, ch α ∈ Irr ℂ (GL (Fin 2) F))
    (inj : ∀ α β, ch α = ch β ↔ α = β) (tw : ∀ α, sgn (ed η) * ch α = ch (α * et η)) :
    Paired (ed η) {ch 1, ch (et η)} ∧ ({ch 1, ch (et η)} : Set _).ncard = 2 := by
  have t1 : sgn (ed η) * ch 1 = ch (et η) := by rw [tw, d_one]
  have t2 : sgn (ed η) * ch (et η) = ch 1 := by rw [tw, d_sq, et_two]
  have ne : ch 1 ≠ ch (et η) := fun e => et_ne hq h ((inj _ _).mp e).symm
  refine ⟨⟨?_, ?_, ?_⟩, Set.ncard_pair ne⟩
  · rintro _ (rfl | rfl) <;> exact irr _
  · rintro _ (rfl | rfl)
    · rw [t1]; exact Or.inr rfl
    · rw [t2]; exact Or.inl rfl
  · rintro _ (rfl | rfl)
    · rw [t1]; exact ne.symm
    · rw [t2]; exact ne

section Ext
variable {E : Type*} [Field E] [Algebra F E] (b : Basis (Fin 2) F E)

/-- `det m_z` takes all values in `F ∖ {0}`. -/
lemma det_mz_surj : Function.Surjective fun z : Eˣ => GeneralLinearGroup.det (mz b z) := by
  have := Classes.fin_E b
  intro a
  obtain ⟨z, hz⟩ := FiniteField.unitsMap_norm_surjective F E a
  refine ⟨z, ?_⟩
  rw [← hz]
  exact Units.ext (Algebra.norm_eq_matrix_det b (z : E)).symm

/-- `z ^ (q + 1)` is the element `det m_z` of `F`. -/
lemma inc_det (z : Eˣ) : inc F E (GeneralLinearGroup.det (mz b z)) = z ^ (Nat.card F + 1) :=
  Units.ext (Classes.mz_det b z)

/-- The characters of `E ∖ {0}` that are trivial on `F ∖ {0}` are those with `θ ^ (q + 1) = 1`. -/
abbrev Tf (F E : Type*) [Field F] [Field E] [Algebra F E] : Subgroup (Eˣ →* ℂˣ) :=
  (powMonoidHom (Nat.card F + 1) : (Eˣ →* ℂˣ) →* (Eˣ →* ℂˣ)).ker

include b in
lemma mem_Tf (θ : Eˣ →* ℂˣ) : θ ∈ Tf F E ↔ ∀ a, θ (inc F E a) = 1 := by
  rw [MonoidHom.mem_ker]
  change θ ^ (Nat.card F + 1) = 1 ↔ _
  constructor
  · intro h a
    obtain ⟨z, rfl⟩ := det_mz_surj b a
    dsimp only
    rw [inc_det, map_pow, ← MonoidHom.pow_apply, h]; rfl
  · intro h
    ext z
    rw [MonoidHom.pow_apply, ← map_pow, ← inc_det b, h]; rfl

include b in
lemma card_Tf : Nat.card (Tf F E) = Nat.card F + 1 := by
  have := Classes.fin_E b
  have := Cuspidal.dual_cyclic Eˣ
  refine (IsCyclic.card_powMonoidHom_ker (G := Eˣ →* ℂˣ) (Nat.card F + 1)).trans ?_
  rw [card_dual, Nat.card_units, Classes.card_E b]
  refine Nat.gcd_eq_right ⟨Nat.card F - 1, ?_⟩
  rw [← Nat.sq_sub_sq, one_pow]

/-- `η_E(z) = η(z ^ (q + 1))`. -/
def etE (η : Fˣ →* ℤˣ) : Eˣ →* ℂˣ := (dt (et η)).comp (mz b)

omit [Finite F] in
lemma etE_two : etE b η ^ 2 = 1 := by
  ext z; exact congrArg Units.val (et_sq (η := η) (GeneralLinearGroup.det (mz b z)))

lemma etE_ne (hq : Odd (Nat.card F)) (h : η.ker = (powMonoidHom 2 : Fˣ →* Fˣ).range) :
    etE b η ≠ 1 := by
  intro e
  apply et_ne hq h
  ext a
  obtain ⟨z, rfl⟩ := det_mz_surj b a
  exact congrArg Units.val (congrArg (fun f : Eˣ →* ℂˣ => f z) e)

omit [Finite F] in
lemma etE_inc (a : Fˣ) : etE b η (inc F E a) = 1 := by
  change et η (GeneralLinearGroup.det (mz b (inc F E a))) = 1
  rw [Cuspidal.mz_inc, det_sc, et_pow]

omit [Finite F] in
lemma etE_pow (hq : Odd (Nat.card F)) (z : Eˣ) : etE b η (z ^ Nat.card F) = etE b η z := by
  obtain ⟨k, hk⟩ := hq
  have : etE b η z ^ 2 = 1 := et_sq _
  rw [map_pow, hk, pow_succ, pow_mul, this, one_pow, one_mul]

/-! The four families and the multiplication by `η ∘ det`. -/

/-- `I(α, α⁻¹)`. -/
def ch2 (α : Fˣ →* ℂˣ) : GL (Fin 2) F → ℂ := (I α α⁻¹).character

/-- `π_θ` for `θ` trivial on `F ∖ {0}`. -/
def ch3 [Finite E] (θ : Tf F E) : GL (Fin 2) F → ℂ := cus b θ.1

omit [Finite F] in
lemma cls_mul {f : GL (Fin 2) F → ℂ} (hf : ∀ g x, f (g * x * g⁻¹) = f x) (g x : GL (Fin 2) F) :
    (sgn (ed η) * f) (g * x * g⁻¹) = (sgn (ed η) * f) x := by
  simp only [Pi.mul_apply, hf, sgn, map_mul, map_inv, mul_inv_cancel_comm]

omit [Finite F] in
lemma tw0 (α : Fˣ →* ℂˣ) : sgn (ed η) * (lin (dt α)).character = (lin (dt (α * et η))).character := by
  ext g
  rw [Pi.mul_apply, sgn_ed, lin_char, lin_char, mul_comm]
  rfl

lemma tw1 (α : Fˣ →* ℂˣ) : sgn (ed η) * (Steinberg.StT α).character =
    (Steinberg.StT (α * et η)).character := by
  ext g
  rw [Pi.mul_apply, sgn_ed, Steinberg.StT_char, Steinberg.StT_char, ← mul_assoc,
    mul_comm (dt (et η) g : ℂ)]
  rfl

include b in
lemma tw2 (α : Fˣ →* ℂˣ) : sgn (ed η) * ch2 α = ch2 (α * et η) := by
  have inv : (et η)⁻¹ = et η := ((d_self _).mpr et_two).symm
  have e1 (a : Fˣ) : (et η a : ℂ) * et η a = 1 := by
    rw [← sq, ← Units.val_pow_eq_pow_val, et_sq]; rfl
  unfold ch2
  rw [d_mul, inv]
  refine Principal.ext_class b (cls_mul fun g x => char_conj _ x g) (fun g x => char_conj _ x g)
    (fun a => ?_) (fun a => ?_) (fun a c h => ?_) fun z hz => ?_
  · rw [Pi.mul_apply, sgn_ed, Steinberg.dt_sc, et_pow, Principal.value_sc, Principal.value_sc]
    simp only [MonoidHom.mul_apply, Units.val_mul, Units.val_one]
    linear_combination (-(Nat.card F + 1) * (α a : ℂ) * (α⁻¹ a : ℂˣ)) * e1 a
  · rw [Pi.mul_apply, sgn_ed, Steinberg.dt_uu, et_pow, Principal.value_uu, Principal.value_uu]
    simp only [MonoidHom.mul_apply, Units.val_mul, Units.val_one]
    linear_combination (-(α a : ℂ) * (α⁻¹ a : ℂˣ)) * e1 a
  · rw [Pi.mul_apply, sgn_ed, Steinberg.dt_dg, Principal.value_dg _ _ h, Principal.value_dg _ _ h,
      map_mul]
    simp only [MonoidHom.mul_apply, Units.val_mul]
    ring
  · rw [Pi.mul_apply, Principal.value_mz b _ _ hz, Principal.value_mz b _ _ hz, mul_zero]

lemma tw3 [Finite E] (hq : Odd (Nat.card F)) (θ : Eˣ →* ℂˣ) :
    sgn (ed η) * cus b θ = cus b (θ * etE b η) := by
  have t := cus_tab b θ
  have t' := cus_tab b (θ * etE b η)
  refine Principal.ext_class b (cls_mul t.cls) t'.cls
    (fun a => ?_) (fun a => ?_) (fun a c h => ?_) fun z hz => ?_
  · rw [Pi.mul_apply, sgn_ed, Steinberg.dt_sc, et_pow, t.sc, t'.sc, MonoidHom.mul_apply, etE_inc]
    simp
  · rw [Pi.mul_apply, sgn_ed, Steinberg.dt_uu, et_pow, t.uu, t'.uu, MonoidHom.mul_apply, etE_inc]
    simp
  · rw [Pi.mul_apply, t.dg a c h, t'.dg a c h, mul_zero]
  · rw [Pi.mul_apply, sgn_ed, t.mz z hz, t'.mz z hz, MonoidHom.mul_apply, MonoidHom.mul_apply,
      etE_pow b hq]
    change (etE b η z : ℂ) * _ = _
    push_cast; ring

omit [Finite F] in
/-- For `θ` trivial on `F ∖ {0}` we have `θ ^ q = θ⁻¹`. -/
lemma Tf_pow (θ : Tf F E) : θ.1 ^ Nat.card F = θ.1⁻¹ :=
  d_inv.mpr ((pow_succ' θ.1 _).symm.trans (MonoidHom.mem_ker.mp θ.2))

omit [Finite F] in
lemma Tf_reg (θ : Tf F E) : θ.1 ^ Nat.card F ≠ θ.1 ↔ θ ^ 2 ≠ 1 := by
  rw [Tf_pow, not_iff_not, eq_comm, d_self, ← Subtype.val_inj]; rfl

include b in
/-- Step 2. -/
lemma step2 [Finite E] (hq : Odd (Nat.card F)) (h : η.ker = (powMonoidHom 2 : Fˣ →* Fˣ).range)
    (χ : GL (Fin 2) F → ℂ) : χ ∈ Irr ℂ (GL (Fin 2) F) ∧ Triv (Z F) χ ↔
      χ ∈ ({(lin (dt 1)).character, (lin (dt (et η))).character} : Set (GL (Fin 2) F → ℂ)) ∨
      χ ∈ ({(Steinberg.StT 1).character, (Steinberg.StT (et η)).character} :
        Set (GL (Fin 2) F → ℂ)) ∨
      χ ∈ ch2 '' {α : Fˣ →* ℂˣ | α ^ 2 ≠ 1} ∨ χ ∈ ch3 b '' {θ : Tf F E | θ ^ 2 ≠ 1} := by
  have q0 := Cuspidal.q_ne (F := F)
  have T := Table.table b
  have all := T.1 χ
  have sq1 {α : Fˣ →* ℂˣ} (ha : ∀ a, (α (a ^ 2) : ℂ) = 1) : α = 1 ∨ α = et η := by
    have := Cuspidal.dual_cyclic Fˣ
    refine involution (et_ne hq h) et_two (MonoidHom.ext fun a => ?_)
    rw [MonoidHom.pow_apply, ← map_pow]; exact Units.ext (ha a)
  constructor
  · rintro ⟨hχ, t⟩
    rw [triv_Z hχ] at t
    obtain ⟨i, hi⟩ := all.mp hχ
    have d := Table.row_deg b hi
    fin_cases i <;> obtain ⟨p, rfl⟩ := hi
    · left
      rcases sq1 (α := p) fun a => by
        have := t a
        simpa [Steinberg.dt_sc] using this with e | e
      · left; simp only [e]
      · right; simp only [e]; rfl
    · right; left
      rcases sq1 (α := p) fun a => by
        have := t a
        dsimp only at this
        rw [← sc_one, Steinberg.StT_sc, Steinberg.StT_sc, one_pow, map_one] at this
        exact mul_left_cancel₀ q0.1 this with e | e
      · left; simp only [e]
      · right; simp only [e]; rfl
    · right; right; left
      have e : p.1.2 = p.1.1⁻¹ := by
        refine d_inv.mpr (MonoidHom.ext fun a => Units.ext ?_)
        have := t a
        dsimp only at this
        rw [← sc_one, Principal.value_sc, Principal.value_sc] at this
        have := mul_left_cancel₀ q0.2.2 this
        simpa using this
      refine ⟨p.1.1, fun s => p.2 ?_, by unfold ch2; rw [← e]⟩
      rw [e]; exact (d_self _).mpr s
    · right; right; right
      have m : p.1 ∈ Tf F E := (mem_Tf b _).mpr fun a => Units.ext (by
        have := t a
        dsimp only at this
        rw [← sc_one, (cus_tab b p.1).sc, (cus_tab b p.1).sc] at this
        have := mul_left_cancel₀ q0.2.1 this
        simpa using this)
      exact ⟨⟨p.1, m⟩, (Tf_reg ⟨p.1, m⟩).mp p.2, rfl⟩
  · have fin (i : Fin 4) (hi : χ ∈ Table.Row b i) (t : ∀ a, χ (sc a) = χ 1) :
        χ ∈ Irr ℂ (GL (Fin 2) F) ∧ Triv (Z F) χ :=
      ⟨all.mpr ⟨i, hi⟩, (triv_Z (all.mpr ⟨i, hi⟩)).mpr t⟩
    rintro ((rfl | rfl) | (rfl | rfl) | ⟨α, ha, rfl⟩ | ⟨θ, ht, rfl⟩)
    · exact fin 0 ⟨_, rfl⟩ fun a => by simp [dt]
    · exact fin 0 ⟨_, rfl⟩ fun a => by simp [Steinberg.dt_sc, et_pow]
    · exact fin 1 ⟨_, rfl⟩ fun a => by rw [← sc_one, Steinberg.StT_sc, Steinberg.StT_sc]; simp
    · exact fin 1 ⟨_, rfl⟩ fun a => by
        rw [← sc_one, Steinberg.StT_sc, Steinberg.StT_sc, et_pow, et_pow]
    · refine fin 2 ⟨⟨(α, α⁻¹), fun e => ha ?_⟩, rfl⟩ fun a => ?_
      · exact (d_self _).mp e
      · unfold ch2; rw [← sc_one, Principal.value_sc, Principal.value_sc]; simp
    · refine fin 3 ⟨⟨θ.1, (Tf_reg θ).mpr ht⟩, rfl⟩ fun a => ?_
      unfold ch3
      rw [← sc_one, (cus_tab b θ.1).sc, (cus_tab b θ.1).sc, (mem_Tf b θ.1).mp θ.2, map_one, map_one]

/-! ### Step 5 -/

include b in
/-- Step 5, when the characters of Step 2 are written as the one that is its own partner and four
paired families, one in each row of the table. -/
lemma lists (hq : Odd (Nat.card F)) (h : η.ker = (powMonoidHom 2 : Fˣ →* Fˣ).range)
    {X₀ X₁ X₂ X₃ : Set (GL (Fin 2) F → ℂ)} (P₀ : Paired (ed η) X₀) (P₁ : Paired (ed η) X₁)
    (P₂ : Paired (ed η) X₂) (P₃ : Paired (ed η) X₃) (r₀ : X₀ ⊆ Table.Row b 0)
    (r₁ : X₁ ⊆ Table.Row b 1) (r₂ : X₂ ⊆ Table.Row b 2) (r₃ : X₃ ⊆ Table.Row b 3) {m n : ℕ}
    (n₀ : X₀.ncard = 2 * 1) (n₁ : X₁.ncard = 2 * 1) (n₂ : X₂.ncard = 2 * m) (n₃ : X₃.ncard = 2 * n)
    {χ₀ : GL (Fin 2) F → ℂ} (h₀ : χ₀ ∈ Irr ℂ (GL (Fin 2) F)) (e₀ : sgn (ed η) * χ₀ = χ₀) {d : ℕ}
    (hd : χ₀ 1 = 2 * d)
    (S : ∀ χ, χ ∈ Irr ℂ (GL (Fin 2) F) ∧ Triv (Z F) χ ↔
      χ = χ₀ ∨ χ ∈ X₀ ∨ χ ∈ X₁ ∨ χ ∈ X₂ ∨ χ ∈ X₃) :
    degrees (ProjectiveSpecialLinearGroup (Fin 2) F) =
      Multiset.replicate 1 (Table.deg F 0 : ℂ) + Multiset.replicate 1 (Table.deg F 1 : ℂ) +
      Multiset.replicate m (Table.deg F 2 : ℂ) + Multiset.replicate n (Table.deg F 3 : ℂ) +
      Multiset.replicate 2 (d : ℂ) := by
  have hN := index_NN hq h
  have D {i j : Fin 4} (ij : i ≠ j) {X Y : Set (GL (Fin 2) F → ℂ)} (hX : X ⊆ Table.Row b i)
      (hY : Y ⊆ Table.Row b j) : Disjoint X Y :=
    Set.disjoint_left.mpr fun χ hi hj => ij (Table.row_unique b (hX hi) (hY hj))
  rw [degrees_psl h, assemble hN rfl (((P₀.union P₁).union P₂).union P₃) h₀ e₀ hd
      (fun ψ => by rw [mem_iff h]; simp only [S, Set.mem_union, or_assoc]),
    union_degs hN rfl ((P₀.union P₁).union P₂) P₃
      (((D (by decide) r₀ r₃).union_left (D (by decide) r₁ r₃)).union_left (D (by decide) r₂ r₃)),
    union_degs hN rfl (P₀.union P₁) P₂ ((D (by decide) r₀ r₂).union_left (D (by decide) r₁ r₂)),
    union_degs hN rfl P₀ P₁ (D (by decide) r₀ r₁),
    half_degs hN rfl P₀ (fun χ hχ => Table.row_deg b (r₀ hχ)) n₀,
    half_degs hN rfl P₁ (fun χ hχ => Table.row_deg b (r₁ hχ)) n₁,
    half_degs hN rfl P₂ (fun χ hχ => Table.row_deg b (r₂ hχ)) n₂,
    half_degs hN rfl P₃ (fun χ hχ => Table.row_deg b (r₃ hχ)) n₃]

include b in
/-- Steps 3, 4 and 5 together. -/
lemma cases_mod (hq : Odd (Nat.card F)) :
    (Nat.card F % 4 = 1 → degrees (ProjectiveSpecialLinearGroup (Fin 2) F) =
      Multiset.replicate 1 (Table.deg F 0 : ℂ) + Multiset.replicate 1 (Table.deg F 1 : ℂ) +
      Multiset.replicate ((Nat.card F - 5) / 4) (Table.deg F 2 : ℂ) +
      Multiset.replicate ((Nat.card F - 1) / 4) (Table.deg F 3 : ℂ) +
      Multiset.replicate 2 (((Nat.card F + 1) / 2 : ℕ) : ℂ)) ∧
    (Nat.card F % 4 = 3 → degrees (ProjectiveSpecialLinearGroup (Fin 2) F) =
      Multiset.replicate 1 (Table.deg F 0 : ℂ) + Multiset.replicate 1 (Table.deg F 1 : ℂ) +
      Multiset.replicate ((Nat.card F - 3) / 4) (Table.deg F 2 : ℂ) +
      Multiset.replicate ((Nat.card F - 3) / 4) (Table.deg F 3 : ℂ) +
      Multiset.replicate 2 (((Nat.card F - 1) / 2 : ℕ) : ℂ)) := by
  have := Classes.fin_E b
  obtain ⟨η, h⟩ := (exists_eta hq).2
  have T := Table.table b
  have S2 := step2 (η := η) b hq h
  obtain ⟨P0, n0⟩ := two_family (ch := fun α => (lin (dt α)).character) hq h
    (fun α => Table.row_irr b (i := 0) ⟨α, rfl⟩)
    T.2.2.2.2.2.2.1 tw0
  obtain ⟨P1, n1⟩ := two_family (ch := fun α => (Steinberg.StT α).character) hq h
    (fun α => Table.row_irr b (i := 1) ⟨α, rfl⟩)
    T.2.2.2.2.2.2.2.1 tw1
  -- Step 3
  have := Cuspidal.dual_cyclic Fˣ
  obtain ⟨t2, c2, y2, z2⟩ := family (C := Fˣ →* ℂˣ) (η := ed η) (ch := ch2) (et_ne hq h) et_two
    (fun x y hx hy => by
      unfold ch2
      rw [Principal.char_iff b, Prod.mk.injEq, Prod.mk.injEq]
      constructor
      · rintro (⟨e, _⟩ | ⟨e, _⟩)
        · exact Or.inl e
        · exact Or.inr e
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, inv_inv x⟩) (tw2 b)
  rw [card_dual, Nat.card_units] at c2 y2 z2
  -- Step 4
  have := Cuspidal.dual_cyclic Eˣ
  have mE : etE b η ∈ Tf F E := (mem_Tf b _).mpr (etE_inc b)
  obtain ⟨t3, c3, y3, z3⟩ := family (C := Tf F E) (e := ⟨etE b η, mE⟩) (η := ed η) (ch := ch3 b)
    (fun e => etE_ne b hq h (congrArg Subtype.val e)) (Subtype.ext (etE_two b))
    (fun x y hx hy => by
      unfold ch3
      rw [cus_eq b ((Tf_reg x).mpr hx) ((Tf_reg y).mpr hy), Tf_pow, Subtype.ext_iff,
        Subtype.ext_iff]; rfl) (fun x => tw3 b hq x.1)
  rw [card_Tf b] at c3 y3 z3
  have r2 : ch2 '' {α : Fˣ →* ℂˣ | α ^ 2 ≠ 1} ⊆ Table.Row b 2 := by
    rintro _ ⟨α, ha, rfl⟩
    exact ⟨⟨(α, α⁻¹), fun e => ha ((d_self _).mp e)⟩, rfl⟩
  have r3 : ch3 b '' {θ : Tf F E | θ ^ 2 ≠ 1} ⊆ Table.Row b 3 := by
    rintro _ ⟨θ, ht, rfl⟩
    exact ⟨⟨θ.1, (Tf_reg θ).mpr ht⟩, rfl⟩
  have r0 : ({(lin (dt 1)).character, (lin (dt (et η))).character} : Set (GL (Fin 2) F → ℂ)) ⊆
      Table.Row b 0 := by rintro _ (rfl | rfl) <;> exact ⟨_, rfl⟩
  have r1 : ({(Steinberg.StT 1).character, (Steinberg.StT (et η)).character} :
      Set (GL (Fin 2) F → ℂ)) ⊆ Table.Row b 1 := by rintro _ (rfl | rfl) <;> exact ⟨_, rfl⟩
  -- the partner of a character that is not `χ₀` is not `χ₀`
  have del {X : Set (GL (Fin 2) F → ℂ)} {χ₀} (t : ∀ χ ∈ X, sgn (ed η) * χ ∈ X)
      (e₀ : sgn (ed η) * χ₀ = χ₀) (u : ∀ χ ∈ X, sgn (ed η) * χ = χ → χ = χ₀) (i : Fin 4)
      (r : X ⊆ Table.Row b i) : Paired (ed η) (X \ {χ₀}) := by
    refine ⟨fun χ hχ => Table.row_irr b (r hχ.1), fun χ hχ => ⟨t χ hχ.1, fun e => hχ.2 ?_⟩,
      fun χ hχ e => hχ.2 (u χ hχ.1 e)⟩
    have e : sgn (ed η) * χ = χ₀ := e
    change χ = χ₀
    rw [← e₀, ← e, sgn_mul_sgn]
  -- from here on only these properties of the four families are used
  generalize ({(lin (dt 1)).character, (lin (dt (et η))).character} :
    Set (GL (Fin 2) F → ℂ)) = X₀ at S2 P0 n0 r0
  generalize ({(Steinberg.StT 1).character, (Steinberg.StT (et η)).character} :
    Set (GL (Fin 2) F → ℂ)) = X₁ at S2 P1 n1 r1
  generalize ch2 '' {α : Fˣ →* ℂˣ | α ^ 2 ≠ 1} = X₂ at S2 t2 c2 y2 z2 r2
  generalize ch3 b '' {θ : Tf F E | θ ^ 2 ≠ 1} = X₃ at S2 t3 c3 y3 z3 r3
  clear T
  constructor
  · intro m
    obtain ⟨χ₀, hχ, e₀, u⟩ := y2 (by omega)
    have d0 : χ₀ 1 = 2 * (((Nat.card F + 1) / 2 : ℕ) : ℂ) := by
      rw [Table.row_deg b (r2 hχ)]
      have : Table.deg F 2 = 2 * ((Nat.card F + 1) / 2) := by
        change Nat.card F + 1 = _; omega
      exact_mod_cast this
    have k := Set.ncard_sdiff_singleton_of_mem hχ
    refine lists b hq h P0 P1 (del t2 e₀ u 2 r2)
      ⟨fun χ hχ => Table.row_irr b (r3 hχ), t3, z3 (by omega)⟩ r0 r1 (Set.sdiff_subset.trans r2) r3
      n0 n1 (by omega) (by omega) (Table.row_irr b (r2 hχ)) e₀ d0 fun χ => ?_
    rw [S2 χ, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases c : χ = χ₀
    · rw [c]; exact ⟨fun _ => Or.inl rfl, fun _ => Or.inr (Or.inr (Or.inl hχ))⟩
    · simp only [c, false_or, not_false_eq_true, and_true]
  · intro m
    obtain ⟨χ₀, hχ, e₀, u⟩ := y3 (by omega)
    have d0 : χ₀ 1 = 2 * (((Nat.card F - 1) / 2 : ℕ) : ℂ) := by
      rw [Table.row_deg b (r3 hχ)]
      have : Table.deg F 3 = 2 * ((Nat.card F - 1) / 2) := by
        change Nat.card F - 1 = _; omega
      exact_mod_cast this
    have k := Set.ncard_sdiff_singleton_of_mem hχ
    refine lists b hq h P0 P1 ⟨fun χ hχ => Table.row_irr b (r2 hχ), t2, z2 (by omega)⟩
      (del t3 e₀ u 3 r3) r0 r1 r2 (Set.sdiff_subset.trans r3)
      n0 n1 (by omega) (by omega) (Table.row_irr b (r3 hχ)) e₀ d0 fun χ => ?_
    rw [S2 χ, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases c : χ = χ₀
    · rw [c]; exact ⟨fun _ => Or.inl rfl, fun _ => Or.inr (Or.inr (Or.inr hχ))⟩
    · simp only [c, false_or, not_false_eq_true, and_true]

end Ext

end Group

lemma card_degrees (G : Type*) [Group G] [Finite G] :
    (degrees G).card = (Irr ℂ G).ncard := by
  rw [degrees, degs, Multiset.card_map, Set.ncard_eq_toFinset_card _ (irr_finite G)]; rfl

/-- `grp.finite-linear.psl.proof`. Let `F` be a finite field with `q` elements, `q` odd. The centre
of `SL₂(F)` is `{1, -1}`, so `PSL₂(F) = SL₂(F)/{1, -1}`. The degrees of the irreducible complex
characters of `PSL₂(F)`, each counted as often as it occurs, are

* (a) if `q` leaves the remainder `1` on division by `4`: once `1`, once `q`, twice `(q + 1)/2`,
  `(q - 5)/4` times `q + 1` and `(q - 1)/4` times `q - 1`;
* (b) if `q` leaves the remainder `3`: once `1`, once `q`, twice `(q - 1)/2`, `(q - 3)/4` times
  `q + 1` and `(q - 3)/4` times `q - 1`.

In both cases there are `(q + 5)/2` irreducible characters. For `q = 3` the list is `1, 3, 1, 1`, for
`q = 5` it is `1, 5, 3, 3, 4`, and for `q = 7` it is `1, 7, 3, 3, 8, 6`. -/
theorem psl (F : Type*) [Field F] [Finite F] (hq : Odd (Nat.card F)) :
    (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) :
      Set (Matrix.SpecialLinearGroup (Fin 2) F)) = {1, -1} ∧
    (Nat.card F % 4 = 1 → degrees (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      (Multiset.replicate 1 1 + Multiset.replicate 1 (Nat.card F) +
        Multiset.replicate 2 ((Nat.card F + 1) / 2) +
        Multiset.replicate ((Nat.card F - 5) / 4) (Nat.card F + 1) +
        Multiset.replicate ((Nat.card F - 1) / 4) (Nat.card F - 1)).map (Nat.cast : ℕ → ℂ)) ∧
    (Nat.card F % 4 = 3 → degrees (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      (Multiset.replicate 1 1 + Multiset.replicate 1 (Nat.card F) +
        Multiset.replicate 2 ((Nat.card F - 1) / 2) +
        Multiset.replicate ((Nat.card F - 3) / 4) (Nat.card F + 1) +
        Multiset.replicate ((Nat.card F - 3) / 4) (Nat.card F - 1)).map (Nat.cast : ℕ → ℂ)) ∧
    (Irr ℂ (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)).ncard = (Nat.card F + 5) / 2 ∧
    (Nat.card F = 3 → degrees (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = {1, 3, 1, 1}) ∧
    (Nat.card F = 5 → degrees (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = {1, 5, 3, 3, 4}) ∧
    (Nat.card F = 7 → degrees (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      {1, 7, 3, 3, 8, 6}) := by
  obtain ⟨E, _, _, ⟨b⟩⟩ := FalseOneDimensional.exists_E F
  obtain ⟨A, B⟩ := cases_mod b hq
  have g0 : Table.deg F 0 = 1 := rfl
  have g1 : Table.deg F 1 = Nat.card F := rfl
  have g2 : Table.deg F 2 = Nat.card F + 1 := rfl
  have g3 : Table.deg F 3 = Nat.card F - 1 := rfl
  rw [g0, g1, g2, g3] at A B
  have A' : Nat.card F % 4 = 1 → degrees (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      (Multiset.replicate 1 1 + Multiset.replicate 1 (Nat.card F) +
        Multiset.replicate 2 ((Nat.card F + 1) / 2) +
        Multiset.replicate ((Nat.card F - 5) / 4) (Nat.card F + 1) +
        Multiset.replicate ((Nat.card F - 1) / 4) (Nat.card F - 1)).map (Nat.cast : ℕ → ℂ) :=
    fun m => by rw [A m]; simp only [Multiset.map_add, Multiset.map_replicate]; abel
  have B' : Nat.card F % 4 = 3 → degrees (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      (Multiset.replicate 1 1 + Multiset.replicate 1 (Nat.card F) +
        Multiset.replicate 2 ((Nat.card F - 1) / 2) +
        Multiset.replicate ((Nat.card F - 3) / 4) (Nat.card F + 1) +
        Multiset.replicate ((Nat.card F - 3) / 4) (Nat.card F - 1)).map (Nat.cast : ℕ → ℂ) :=
    fun m => by rw [B m]; simp only [Multiset.map_add, Multiset.map_replicate]; abel
  have big : 1 < Nat.card F := Finite.one_lt_card
  refine ⟨center_SL, A', B', ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [← card_degrees]
    obtain ⟨k, hk⟩ := hq
    rcases (by omega : Nat.card F % 4 = 1 ∨ Nat.card F % 4 = 3) with m | m
    · rw [A' m]
      simp only [Multiset.card_map, Multiset.card_add, Multiset.card_replicate]
      omega
    · rw [B' m]
      simp only [Multiset.card_map, Multiset.card_add, Multiset.card_replicate]
      omega
  · rw [B' (by omega), e]
    simp [Multiset.replicate_succ, Multiset.cons_swap]
  · rw [A' (by omega), e]
    simp [Multiset.replicate_succ, Multiset.cons_swap]
  · rw [B' (by omega), e]
    simp [Multiset.replicate_succ, Multiset.cons_swap]

end Arche.Lessons.FiniteLinear.Psl
