import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Arche.Lessons.InfiniteGalois.HilbertNinety
import Arche.Lessons.InfiniteGalois.Kummer
import Arche.Lessons.InfiniteGalois.SharedCharacters

/-!
Abelian extensions of exponent `p` and of any degree in characteristic `p`. The group `𝔽_p` is
`ZMod p`; as a target of homomorphisms it is written `Multiplicative (ZMod p)`.
-/

namespace Arche.Lessons.InfiniteGalois.ArtinSchreier

open IntermediateField Polynomial SharedCharacters Kummer

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [CharP K p]

variable (K p) in
/-- The additive map `℘(x) = x ^ p - x` on `K`. -/
def wp : K →+ K :=
  AddMonoidHom.mk' (fun x => x ^ p - x) fun x y => by rw [add_pow_char]; ring

variable (K p) in
/-- The inclusion of `𝔽_p` in `K`. -/
def prime : ZMod p →+* K := ZMod.castHom (dvd_refl p) K

variable {Ω : Type*} [Field Ω] [Algebra K Ω]

variable (Ω p) in
/-- The field `L_Δ`, generated over `K` by all `α` with `℘(α) ∈ Δ`. -/
def rootField (Δ : AddSubgroup K) : IntermediateField K Ω :=
  adjoin K {α | ∃ a ∈ Δ, α ^ p - α = algebraMap K Ω a}

variable (p) in
/-- The additive group `Δ(L) = K ∩ ℘(L)`. -/
def constants (L : IntermediateField K Ω) : AddSubgroup K where
  carrier := {a | ∃ β : L, β ^ p - β = algebraMap K L a}
  add_mem' := by
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    rintro a b ⟨β, hβ⟩ ⟨γ, hγ⟩
    exact ⟨β + γ, by rw [add_pow_char, map_add, ← hβ, ← hγ]; ring⟩
  zero_mem' := ⟨0, by simp [hp.out.ne_zero]⟩
  neg_mem' := by
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    rintro a ⟨β, hβ⟩
    refine ⟨-β, ?_⟩
    have := sub_pow_char (0 : L) β (p := p)
    rw [zero_sub, zero_pow hp.out.ne_zero, zero_sub] at this
    rw [this, map_neg, ← hβ]; ring

section character
variable {L : Type*} [Field L] [Algebra K L]

/-- `χ` is the additive character `σ ↦ σ(α) - α` of the root `α`. -/
def Shifts (χ : Gal(L/K) →* Multiplicative (ZMod p)) (α : L) : Prop :=
  ∀ s, s α = α + algebraMap K L (prime p K (χ s).toAdd)

/-- Step 1. The map `℘` is `0` on `𝔽_p` and nowhere else, since `x ^ p - x` has at most `p` roots. -/
theorem kernel (y : L) (h : y ^ p = y) : ∃ c : ZMod p, y = algebraMap K L (prime p K c) := by
  classical
  let r : ZMod p → L := fun c => algebraMap K L (prime p K c)
  have inj : Function.Injective r := (algebraMap K L).injective.comp (prime p K).injective
  have ne : (X ^ p - X : L[X]) ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hp.out.one_lt
  have sub : Finset.univ.image r ⊆ (X ^ p - X : L[X]).roots.toFinset := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots ne]
    simp [r, ← map_pow, ZMod.pow_card]
  have all := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, ZMod.card]
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    rw [natDegree_X_pow_sub_X hp.out.one_lt])
  have mem : y ∈ (X ^ p - X : L[X]).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots ne]
    simp [h]
  rw [← all] at mem
  obtain ⟨c, -, hc⟩ := Finset.mem_image.mp mem
  exact ⟨c, hc.symm⟩

/-- Step 1. The other roots of `℘(x) = ℘(α)` are `α + c` with `c ∈ 𝔽_p`. -/
theorem other_root {x α : L} (h : x ^ p - x = α ^ p - α) :
    ∃ c : ZMod p, x = α + algebraMap K L (prime p K c) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨c, hc⟩ := kernel (K := K) (p := p) (x - α) (by
    rw [sub_pow_char]; linear_combination h)
  exact ⟨c, by rw [← hc]; ring⟩

theorem shift_injective {α : L} {c d : ZMod p}
    (h : α + algebraMap K L (prime p K c) = α + algebraMap K L (prime p K d)) : c = d :=
  (prime p K).injective ((algebraMap K L).injective (add_left_cancel h))

theorem Shifts.unique {χ ψ : Gal(L/K) →* Multiplicative (ZMod p)} {α : L}
    (h : Shifts χ α) (k : Shifts ψ α) : χ = ψ :=
  MonoidHom.ext fun s => Multiplicative.toAdd.injective
    (shift_injective ((h s).symm.trans (k s)))

/-- Step 1. The difference `σ(α) - α` defines a homomorphism to `𝔽_p`. -/
theorem exists_character {α : L} {a : K} (h : α ^ p - α = algebraMap K L a) :
    ∃ χ : Gal(L/K) →* Multiplicative (ZMod p), Shifts χ α := by
  have ex (s : Gal(L/K)) := other_root (K := K) (show s α ^ p - s α = α ^ p - α by
    rw [← map_pow, ← map_sub, h, s.commutes])
  choose c hc using ex
  refine ⟨MonoidHom.mk' (fun s => .ofAdd (c s)) fun s t => ?_, hc⟩
  rw [← ofAdd_add]
  refine congrArg _ (shift_injective (K := K) (α := α) ?_)
  rw [← hc, AlgEquiv.mul_apply, hc t, map_add, s.commutes, hc s, map_add, map_add]
  ring

/-- Step 1. The character does not depend on the chosen root of `a`. -/
theorem Shifts.other {α β : L} {χ : Gal(L/K) →* Multiplicative (ZMod p)} (h : Shifts χ α)
    (e : β ^ p - β = α ^ p - α) : Shifts χ β := by
  obtain ⟨c, rfl⟩ := other_root (K := K) e
  intro s
  rw [map_add, s.commutes, h s]; ring

/-- Step 1. The character is continuous, since it depends only on the image of `α`. -/
theorem Shifts.continuous [Algebra.IsIntegral K L] {χ : Gal(L/K) →* Multiplicative (ZMod p)}
    {α : L} (h : Shifts χ α) : χ ∈ characters K L (Multiplicative (ZMod p)) :=
  (mem_characters χ).mpr (locallyConstant_of_orbit _ α fun s t e =>
    Multiplicative.toAdd.injective (shift_injective (by rw [← h s, ← h t, e])))

theorem Shifts.add {χ ψ : Gal(L/K) →* Multiplicative (ZMod p)} {α β : L}
    (h : Shifts χ α) (k : Shifts ψ β) : Shifts (χ * ψ) (α + β) := by
  intro s
  rw [map_add, h s, k s, MonoidHom.mul_apply, toAdd_mul, map_add, map_add]; ring

theorem Shifts.neg {χ : Gal(L/K) →* Multiplicative (ZMod p)} {α : L}
    (h : Shifts χ α) : Shifts χ⁻¹ (-α) := by
  intro s
  rw [map_neg, h s, MonoidHom.inv_apply, toAdd_inv, map_neg, map_neg]; ring

theorem shifts_zero : Shifts (1 : Gal(L/K) →* Multiplicative (ZMod p)) (0 : L) :=
  fun s => by simp

/-- Step 1. The character is `0` only if `α ∈ K`, and then `a ∈ ℘(K)`. -/
theorem Shifts.base [IsGalois K L] {α : L} {a : K} (h : α ^ p - α = algebraMap K L a)
    (k : Shifts (1 : Gal(L/K) →* Multiplicative (ZMod p)) α) : a ∈ (wp p K).range := by
  obtain ⟨c, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed α).mpr fun s => by
    simpa using k s
  exact ⟨c, (algebraMap K L).injective (by rw [← h]; simp [wp])⟩

/-- Step 2. Every continuous homomorphism to `𝔽_p` belongs to a root, by the additive form of
Hilbert's theorem 90. -/
theorem every_character [IsGalois K L] (χ : Gal(L/K) →* Multiplicative (ZMod p))
    (hχ : χ ∈ characters K L (Multiplicative (ZMod p))) :
    ∃ (α : L) (a : K), α ^ p - α = algebraMap K L a ∧ Shifts χ α := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  let c : Gal(L/K) → L := fun s => algebraMap K L (prime p K (χ s).toAdd)
  obtain ⟨b, h⟩ := HilbertNinety.additive c
    (((mem_characters χ).mp hχ).comp fun x => algebraMap K L (prime p K x.toAdd))
    (fun s t => by simp [c])
  have bel : Shifts χ (-b) := by
    intro s
    change _ = _ + c s
    rw [map_neg, h s]; ring
  have fixed (s : Gal(L/K)) : s ((-b) ^ p - -b) = (-b) ^ p - -b := by
    have zero : c s ^ p = c s := by
      simp only [c, ← map_pow, ZMod.pow_card]
    rw [map_sub, map_pow, bel s]
    change (-b + c s) ^ p - (-b + c s) = _
    rw [add_pow_char, zero]; ring
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fixed
  exact ⟨-b, a, ha.symm, bel⟩

end character

omit hp in
theorem card_target : Nat.card (Multiplicative (ZMod p)) = p := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

variable [IsAlgClosure K Ω]

omit [IsAlgClosure K Ω] [CharP K p] in
theorem exists_root [IsAlgClosed Ω] (a : K) : ∃ α : Ω, α ^ p - α = algebraMap K Ω a := by
  have deg : (X ^ p - X - C (algebraMap K Ω a) : Polynomial Ω).natDegree = p := by
    rw [natDegree_sub_C, natDegree_X_pow_sub_X hp.out.one_lt]
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (X ^ p - X - C (algebraMap K Ω a)) (by
    intro h
    exact hp.out.ne_zero (deg.symm.trans (natDegree_eq_of_degree_eq_some h)))
  exact ⟨α, sub_eq_zero.mp (by simpa using hα)⟩

/-- Step 1. A field generated by roots of polynomials `x ^ p - x - a` is Galois of exponent `p`. -/
theorem adjoin_roots (S : Set Ω) (hS : ∀ α ∈ S, ∃ a : K, α ^ p - α = algebraMap K Ω a) :
    HasExponent p (adjoin K S) := by
  have gal : IsGalois K (adjoin K S) := by
    apply galois_adjoin
    · intro α hα
      obtain ⟨a, ha⟩ := hS α hα
      have sep : (X ^ p - X - C a : K[X]).Separable :=
        ⟨0, -1, by simp [derivative_X_pow]⟩
      exact sep.of_dvd (minpoly.dvd K α (by simp [ha]))
    · intro α hα s
      obtain ⟨a, ha⟩ := hS α hα
      obtain ⟨c, hc⟩ := other_root (K := K)
        (show s α ^ p - s α = α ^ p - α by rw [← map_pow, ← map_sub, ha, s.commutes])
      rw [hc]
      exact add_mem (subset_adjoin K S hα) (IntermediateField.algebraMap_mem _ _)
  have value (α : Ω) (hα : α ∈ S) : ∃ χ : Gal(adjoin K S/K) →* Multiplicative (ZMod p),
      Shifts χ (⟨α, subset_adjoin K S hα⟩ : adjoin K S) := by
    obtain ⟨a, ha⟩ := hS α hα
    exact exists_character (a := a) (Subtype.val_injective ha)
  refine ⟨gal, fun s t => ext_adjoin fun α hα => ?_, fun s => ext_adjoin fun α hα => ?_⟩
  · obtain ⟨χ, h⟩ := value α hα
    rw [h, h, map_mul χ, map_mul χ, mul_comm (χ s)]
  · obtain ⟨χ, h⟩ := value α hα
    have : χ s ^ p = 1 := by
      have := pow_card_eq_one' (x := χ s)
      rwa [card_target] at this
    rw [h, map_pow, this, AlgEquiv.one_apply]
    simp

/-- Step 1, assertion (a). -/
theorem rootField_hasExponent (Δ : AddSubgroup K) : HasExponent p (rootField p Ω Δ) :=
  adjoin_roots _ fun _ ⟨a, _, h⟩ => ⟨a, h⟩

omit [IsAlgClosure K Ω] in
/-- Step 3. An extension of exponent `p` is generated by its roots. -/
theorem rootField_constants (L : IntermediateField K Ω) (hL : HasExponent p L) :
    rootField p Ω (constants p L) = L := by
  obtain ⟨gal, comm, exp⟩ := hL
  apply le_antisymm
  · refine adjoin_le_iff.mpr ?_
    rintro α ⟨a, ⟨β, hβ⟩, hα⟩
    have hβ' : (β : Ω) ^ p - β = algebraMap K Ω a := congrArg Subtype.val hβ
    obtain ⟨c, rfl⟩ := other_root (K := K) (hα.trans hβ'.symm)
    exact add_mem β.2 (IntermediateField.algebraMap_mem L _)
  · intro x hx
    refine all_mem_of_fixing ((rootField p Ω (constants p L)).comap L.val) ?_ ⟨x, hx⟩
    intro s hs
    refine trivial_of_killed hp.out.one_le card_target comm exp s fun χ hχ => ?_
    obtain ⟨α, a, ha, bel⟩ := every_character χ hχ
    have mem : α ∈ (rootField p Ω (constants p L)).comap L.val :=
      subset_adjoin K _ ⟨a, ⟨α, ha⟩, congrArg Subtype.val ha⟩
    refine Multiplicative.toAdd.injective (shift_injective (K := K) (α := α) ?_)
    rw [← bel s, hs α mem]
    simp

/-- Step 4. The group is recovered from the field. -/
theorem constants_rootField (Δ : AddSubgroup K) (hΔ : (wp p K).range ≤ Δ) :
    constants p (rootField p Ω Δ) = Δ := by
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  apply le_antisymm
  · rintro b ⟨⟨β, hβ⟩, h⟩
    replace h : β ^ p - β = algebraMap K Ω b := congrArg Subtype.val h
    -- `β` is in a field generated by finitely many roots
    obtain ⟨T, hT, hβT⟩ := exists_finset_of_mem_adjoin hβ
    let E := adjoin K (T : Set Ω)
    obtain ⟨gal, comm, exp⟩ : HasExponent p E :=
      adjoin_roots _ fun α hα => let ⟨a, _, h⟩ := hT hα; ⟨a, h⟩
    have fin : FiniteDimensional K E := finiteDimensional_adjoin fun x _ =>
      ((IsAlgClosure.isAlgebraic (R := K)).isAlgebraic x).isIntegral
    let _ : CommGroup Gal(E/K) := { mul_comm := comm }
    -- the group generated by the characters of these roots is everything
    let B : Subgroup (Gal(E/K) →* Multiplicative (ZMod p)) :=
      Subgroup.closure {χ | ∃ α : E, (α : Ω) ∈ T ∧ Shifts χ α}
    have full : B = ⊤ := by
      refine (Duality.duality p hp.out.one_le (Multiplicative (ZMod p)) Gal(E/K) card_target
        exp).2 B fun s hs => ?_
      refine ext_adjoin fun α hα => ?_
      obtain ⟨a, _, ha⟩ := hT hα
      obtain ⟨χ, hχ⟩ := exists_character (K := K) (L := E) (α := ⟨α, subset_adjoin K _ hα⟩)
        (a := a) (Subtype.val_injective ha)
      rw [hχ s, hs χ (Subgroup.subset_closure ⟨_, hα, hχ⟩)]
      simp
    have chE : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
    -- so `χ_b` is `χ_a` with `a` in the group generated by the `a_i`
    have sums (χ) (hχ : χ ∈ B) : ∃ a ∈ Δ, ∃ α : E, α ^ p - α = algebraMap K E a ∧
        Shifts χ α := by
      refine Subgroup.closure_induction (p := fun χ _ => ∃ a ∈ Δ, ∃ α : E,
        α ^ p - α = algebraMap K E a ∧ Shifts χ α) ?_ ?_ ?_ ?_ hχ
      · rintro χ ⟨α, hα, bel⟩
        obtain ⟨a, haΔ, ha⟩ := hT hα
        exact ⟨a, haΔ, α, Subtype.val_injective ha, bel⟩
      · exact ⟨0, zero_mem _, 0, by simp [hp.out.ne_zero], shifts_zero⟩
      · rintro χ ψ - - ⟨a, ha, α, h, k⟩ ⟨a', ha', α', h', k'⟩
        exact ⟨a + a', add_mem ha ha', α + α', by
          rw [add_pow_char, map_add, ← h, ← h']; ring, k.add k'⟩
      · rintro χ - ⟨a, ha, α, h, k⟩
        refine ⟨-a, neg_mem ha, -α, ?_, k.neg⟩
        rw [map_neg, ← h, ← zero_sub α, sub_pow_char, zero_pow hp.out.ne_zero]; ring
    have hb : (⟨β, hβT⟩ : E) ^ p - ⟨β, hβT⟩ = algebraMap K E b := Subtype.val_injective h
    obtain ⟨χ, hχ⟩ := exists_character hb
    obtain ⟨a, haΔ, α, ha, k⟩ := sums χ (full ▸ Subgroup.mem_top χ)
    -- and `b - a ∈ ℘(K)`
    have diff : b - a ∈ (wp p K).range := by
      refine Shifts.base (L := E) (α := ⟨β, hβT⟩ - α) ?_ ?_
      · rw [sub_pow_char, map_sub, ← hb, ← ha]; ring
      · simpa [sub_eq_add_neg] using hχ.add k.neg
    simpa using add_mem (hΔ diff) haΔ
  · intro a ha
    obtain ⟨α, hα⟩ := exists_root (p := p) (Ω := Ω) a
    exact ⟨⟨α, subset_adjoin K _ ⟨a, ha, hα⟩⟩, Subtype.val_injective hα⟩

/-- Step 5, assertion (c). -/
theorem characterIso (Δ : AddSubgroup K) (hΔ : (wp p K).range ≤ Δ) :
    ∃ Φ : Δ ⧸ (wp p K).range.addSubgroupOf Δ ≃+
        Additive (characters K (rootField p Ω Δ) (Multiplicative (ZMod p))),
      ∀ (a : Δ) (α : rootField p Ω Δ), α ^ p - α = algebraMap K (rootField p Ω Δ) a →
        ∀ s, algebraMap K (rootField p Ω Δ) (prime p K ((Φ a).toMul.1 s).toAdd) = s α - α := by
  have gal := (rootField_hasExponent (Ω := Ω) (p := p) Δ).1
  have same := constants_rootField (Ω := Ω) Δ hΔ
  have chL : CharP (rootField p Ω Δ) p :=
    charP_of_injective_algebraMap (algebraMap K (rootField p Ω Δ)).injective p
  have root (a : Δ) : ∃ α : rootField p Ω Δ,
      α ^ p - α = algebraMap K (rootField p Ω Δ) a := by
    have : (a : K) ∈ constants p (rootField p Ω Δ) := same.symm ▸ a.2
    exact this
  -- the character `χ_a`, for all roots of `a` at once
  have ex (a : Δ) : ∃ χ : characters K (rootField p Ω Δ) (Multiplicative (ZMod p)),
      ∀ α : rootField p Ω Δ, α ^ p - α = algebraMap K (rootField p Ω Δ) a → Shifts χ.1 α := by
    obtain ⟨α, hα⟩ := root a
    obtain ⟨χ, h⟩ := exists_character hα
    exact ⟨⟨χ, h.continuous⟩, fun β hβ => h.other (hβ.trans hα.symm)⟩
  choose c hc using ex
  let φ : Δ →+ Additive (characters K (rootField p Ω Δ) (Multiplicative (ZMod p))) :=
    AddMonoidHom.mk' (fun a => .ofMul (c a)) fun a a' => by
      obtain ⟨α, hα⟩ := root a
      obtain ⟨α', hα'⟩ := root a'
      have h : (α + α') ^ p - (α + α') = algebraMap K (rootField p Ω Δ) (a + a' : Δ) := by
        rw [add_pow_char, AddSubgroup.coe_add, map_add, ← hα, ← hα']; ring
      exact congrArg Additive.ofMul (Subtype.val_injective
        ((hc _ _ h).unique ((hc _ _ hα).add (hc _ _ hα'))))
  have ker : (wp p K).range.addSubgroupOf Δ = φ.ker := by
    ext a
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
    obtain ⟨α, hα⟩ := root a
    constructor
    · rintro ⟨k, hk⟩
      have hk' : algebraMap K (rootField p Ω Δ) k ^ p - algebraMap K (rootField p Ω Δ) k =
          algebraMap K (rootField p Ω Δ) a := by
        rw [← map_pow, ← map_sub, ← hk]; rfl
      refine congrArg Additive.ofMul (Subtype.val_injective
        ((hc a _ hk').unique (ψ := 1) fun s => ?_))
      simp
    · intro h
      refine Shifts.base hα ?_
      have := hc a α hα
      rwa [show c a = 1 from h] at this
  have surj : Function.Surjective φ := by
    intro χ
    obtain ⟨α, a, ha, bel⟩ := every_character χ.toMul.1 χ.toMul.2
    have mem : a ∈ Δ := same ▸ (⟨α, ha⟩ : a ∈ constants p (rootField p Ω Δ))
    exact ⟨⟨a, mem⟩, congrArg Additive.ofMul (Subtype.val_injective ((hc _ α ha).unique bel))⟩
  refine ⟨QuotientAddGroup.liftEquiv _ surj ker, fun a α hα s => ?_⟩
  rw [eq_sub_iff_add_eq']
  exact (hc a α hα s).symm

/-- Step 5, assertion (d). -/
theorem degree (Δ : AddSubgroup K) (hΔ : (wp p K).range ≤ Δ)
    (fin : Finite (Δ ⧸ (wp p K).range.addSubgroupOf Δ)) :
    Module.finrank K (rootField p Ω Δ) = Nat.card (Δ ⧸ (wp p K).range.addSubgroupOf Δ) := by
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have chΩ : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨gal, comm, exp⟩ := rootField_hasExponent (Ω := Ω) (p := p) Δ
  -- finitely many roots generate the field
  have ex (q : Δ ⧸ (wp p K).range.addSubgroupOf Δ) := exists_root (p := p) (Ω := Ω) (q.out : K)
  choose r hr using ex
  have gen : rootField p Ω Δ = adjoin K (Set.range r) := by
    apply le_antisymm
    · refine adjoin_le_iff.mpr ?_
      rintro α ⟨a, ha, hα⟩
      let q : Δ ⧸ (wp p K).range.addSubgroupOf Δ := ((⟨a, ha⟩ : Δ) : _)
      obtain ⟨k, hk⟩ : (-q.out + ⟨a, ha⟩ : Δ) ∈ (wp p K).range.addSubgroupOf Δ :=
        QuotientAddGroup.eq.mp (Quotient.out_eq' q)
      have hk' : a = q.out + (k ^ p - k) := by
        rw [show k ^ p - k = _ from hk]; simp
      obtain ⟨c, rfl⟩ := other_root (K := K) (p := p) (α := r q + algebraMap K Ω k) (x := α) (by
        rw [hα, hk', map_add, ← hr q, map_sub, map_pow, add_pow_char]; ring)
      exact add_mem (add_mem (subset_adjoin K _ ⟨q, rfl⟩) (IntermediateField.algebraMap_mem _ _))
        (IntermediateField.algebraMap_mem _ _)
    · refine adjoin_le_iff.mpr ?_
      rintro _ ⟨q, rfl⟩
      exact subset_adjoin K _ ⟨_, q.out.2, hr q⟩
  have : FiniteDimensional K (rootField p Ω Δ) := by
    rw [gen]
    exact finiteDimensional_adjoin fun x _ =>
      ((IsAlgClosure.isAlgebraic (R := K)).isAlgebraic x).isIntegral
  obtain ⟨Φ, -⟩ := characterIso (Ω := Ω) Δ hΔ
  rw [Nat.card_congr (Φ.toEquiv.trans Additive.toMul),
    card_characters hp.out.one_le card_target comm exp]

/-- fld.infinite-galois.artin-schreier.proof. All four assertions, for `Δ` finite or infinite over
`℘(K)`. In (c) continuity is meant for the Krull topology and the discrete topology. -/
theorem artinSchreier (p : ℕ) [Fact p.Prime] (K Ω : Type*) [Field K] [CharP K p] [Field Ω]
    [Algebra K Ω] [IsAlgClosure K Ω] :
    (∀ Δ : AddSubgroup K, (wp p K).range ≤ Δ → HasExponent p (rootField p Ω Δ)) ∧
    (∃ e : {Δ : AddSubgroup K // (wp p K).range ≤ Δ} ≃
        {L : IntermediateField K Ω // HasExponent p L},
      (∀ Δ, (e Δ).1 = rootField p Ω Δ.1) ∧ ∀ L, (e.symm L).1 = constants p L.1) ∧
    (∀ Δ : AddSubgroup K, (wp p K).range ≤ Δ →
      (∀ a ∈ Δ, ∃ α : rootField p Ω Δ, α ^ p - α = algebraMap K (rootField p Ω Δ) a) ∧
      ∃ Φ : Δ ⧸ (wp p K).range.addSubgroupOf Δ ≃+
          Additive (characters K (rootField p Ω Δ) (Multiplicative (ZMod p))),
        ∀ (a : Δ) (α : rootField p Ω Δ), α ^ p - α = algebraMap K (rootField p Ω Δ) a →
          ∀ s, algebraMap K (rootField p Ω Δ) (prime p K ((Φ a).toMul.1 s).toAdd) = s α - α) ∧
    (∀ Δ : AddSubgroup K, (wp p K).range ≤ Δ → Finite (Δ ⧸ (wp p K).range.addSubgroupOf Δ) →
      Module.finrank K (rootField p Ω Δ) =
        Nat.card (Δ ⧸ (wp p K).range.addSubgroupOf Δ)) := by
  refine ⟨fun Δ _ => rootField_hasExponent Δ, ?_, fun Δ hΔ => ⟨fun a ha => ?_,
    characterIso Δ hΔ⟩, degree⟩
  · have low (L : IntermediateField K Ω) : (wp p K).range ≤ constants p L := by
      rintro _ ⟨k, rfl⟩
      exact ⟨algebraMap K L k, by simp [wp]⟩
    exact ⟨{ toFun := fun Δ => ⟨rootField p Ω Δ.1, rootField_hasExponent Δ.1⟩
             invFun := fun L => ⟨constants p L.1, low L.1⟩
             left_inv := fun Δ => Subtype.ext (constants_rootField Δ.1 Δ.2)
             right_inv := fun L => Subtype.ext (rootField_constants L.1 L.2) },
      fun _ => rfl, fun _ => rfl⟩
  · have : a ∈ constants p (rootField p Ω Δ) := (constants_rootField (Ω := Ω) Δ hΔ).symm ▸ ha
    exact this

end Arche.Lessons.InfiniteGalois.ArtinSchreier
