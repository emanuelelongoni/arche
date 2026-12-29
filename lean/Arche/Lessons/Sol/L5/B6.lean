import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterDetermines
import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterValues
import Arche.Lessons.GroupProofs.ExtensionsCharacters1.OrthogonalityAverage
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.PermutationCharacter
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.LinearCharacters
import Mathlib

/-!
Worked solutions of exercises 03 to 10 on characters of finite groups.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Sol.L5.B6
open Module Representation Finset
open scoped ComplexConjugate Classical commutatorElement
open Arche.Lessons.GroupProofs
open Arche.Lessons.GroupProofs.ExtensionsCharacters1
open Arche.Lessons.GroupProofs.ExtensionsCharacters2
open Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared (perm)

universe u

/-- The irreducible characters of `G`: the characters of the irreducible representations on the
spaces `ℂ^d`. -/
def Irr (G : Type u) [Group G] : Set (G → ℂ) :=
  {χ | ∃ (d : ℕ) (τ : Representation ℂ G (Fin d → ℂ)), IsIrreducible τ ∧ τ.character = χ}

section
variable {G : Type u} [Group G] [Fintype G]

omit [Fintype G] in
lemma mem_Irr {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (h : IsIrreducible ρ) : ρ.character ∈ Irr G := by
  obtain ⟨⟨d, τ, hτ⟩, ⟨e⟩⟩ := CharacterDetermines.coordinates ρ h
  exact ⟨d, τ, hτ, (Representation.char_iso e).symm⟩

omit [Fintype G] in
lemma deg {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) : ρ.character 1 = finrank ℂ V := by
  rw [character, map_one, LinearMap.trace_one]

omit [Fintype G] in
lemma pos_dim {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [IsIrreducible ρ] : 0 < finrank ℂ V := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  exact finrank_pos

lemma complete_list : ∃ (r : ℕ) (d : Fin r → ℕ) (τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)),
    (∀ j, IsIrreducible (τ j)) ∧ (∀ i j, Nonempty ((τ i).Equiv (τ j)) → i = j) ∧
    (∀ (e : ℕ) (σ : Representation ℂ G (Fin e → ℂ)), IsIrreducible σ →
      ∃ j, Nonempty (σ.Equiv (τ j))) ∧ ∑ j, d j ^ 2 = Fintype.card G ∧
    ∀ g : G, g ≠ 1 → ∑ j, (d j : ℂ) * (τ j).character g = 0 := by
  obtain ⟨r, d, τ, irr, sep, all⟩ := (PermutationCharacter.permutation_character.{u, 0, 0, 0} G).2.2.2.2
  have h := (PermutationCharacter.permutation_character.{u, 0, 0, 0} G).2.2.2.1 (fun j => Fin (d j) → ℂ) τ irr sep all
  refine ⟨r, d, τ, irr, sep, all, ?_, fun g hg => ?_⟩
  · simpa using h.1
  · simpa using h.2 g hg

/-- A list of irreducible characters, without repetition, containing all of them. -/
lemma Irr_list : ∃ (r : ℕ) (χ : Fin r → G → ℂ), Function.Injective χ ∧ Set.range χ = Irr G ∧
    (∑ j, χ j 1 ^ 2 = (Fintype.card G : ℂ)) ∧ ∀ g : G, g ≠ 1 → ∑ j, χ j 1 * χ j g = 0 := by
  obtain ⟨r, d, τ, irr, sep, all, sq, off⟩ := complete_list (G := G)
  have d1 (j) : (τ j).character 1 = d j := by rw [deg, finrank_fin_fun]
  refine ⟨r, fun j => (τ j).character, fun i j h => sep i j (CharacterDetermines.equal_characters h),
    ?_, ?_, fun g hg => ?_⟩
  · ext χ
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨d j, τ j, irr j, rfl⟩
    · rintro ⟨e, σ, hσ, rfl⟩
      obtain ⟨j, ⟨f⟩⟩ := all e σ hσ
      exact ⟨j, (CharacterProperties.iso f).symm⟩
  · simp_rw [d1]; exact_mod_cast sq
  · simp_rw [d1]; exact off g hg

/-- Irreducible characters that are distinct and whose squared degrees already add up to `|G|`
are all the irreducible characters. -/
lemma Irr_eq {ι : Type*} [Fintype ι] (ψ : ι → G → ℂ) (inj : Function.Injective ψ)
    (mem : ∀ i, ψ i ∈ Irr G) (d : ι → ℕ) (hd : ∀ i, ψ i 1 = d i)
    (sum : ∑ i, d i ^ 2 = Fintype.card G) : Irr G = Set.range ψ := by
  obtain ⟨r, χ, cinj, range, sq, -⟩ := Irr_list (G := G)
  have pick (i) : ∃ j, χ j = ψ i := by
    have := mem i; rwa [← range] at this
  choose a ha using pick
  have ainj : Function.Injective a := fun i k h => inj (by rw [← ha, ← ha, h])
  have asur : Function.Surjective a := by
    intro j
    by_contra hj
    push Not at hj
    have hj' : j ∉ univ.image a := by simpa using hj
    have lt : ∑ i, ‖χ (a i) 1‖ ^ 2 < ∑ k, ‖χ k 1‖ ^ 2 := by
      rw [← sum_image (f := fun k => ‖χ k 1‖ ^ 2) (s := univ) (g := a) ainj.injOn]
      refine sum_lt_sum_of_subset (i := j) (subset_univ _) (mem_univ _) hj' ?_ (fun _ _ _ => sq_nonneg _)
      have : χ j ∈ Irr G := range ▸ ⟨j, rfl⟩
      obtain ⟨e, σ, hσ, h⟩ := this
      have := pos_dim σ
      rw [← h, deg, Complex.norm_natCast]
      positivity
    have nat (k : Fin r) : χ k 1 = (‖χ k 1‖ : ℂ) := by
      have : χ k ∈ Irr G := range ▸ ⟨k, rfl⟩
      obtain ⟨e, σ, -, h⟩ := this
      rw [← h, deg, Complex.norm_natCast]; simp
    have total : ∑ k, ‖χ k 1‖ ^ 2 = (Fintype.card G : ℝ) := by
      have : ((∑ k, ‖χ k 1‖ ^ 2 : ℝ) : ℂ) = (Fintype.card G : ℂ) := by
        rw [← sq]; push_cast
        exact sum_congr rfl fun k _ => by rw [← nat]
      exact_mod_cast this
    have part : ∑ i, ‖χ (a i) 1‖ ^ 2 = (Fintype.card G : ℝ) := by
      rw [← sum]; push_cast
      exact sum_congr rfl fun i _ => by rw [ha, hd, Complex.norm_natCast]
    rw [total, part] at lt
    exact lt_irrefl _ lt
  rw [← range]
  ext f
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := asur j
    exact ⟨i, (ha i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨a i, ha i⟩

lemma ip_one_iff {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) : IsIrreducible ρ ↔ Shared.ip ρ.character ρ.character = 1 :=
  CharacterDetermines.test

lemma scalar_irr (l : G →* ℂˣ) : (fun g => (l g : ℂ)) ∈ Irr G := by
  have : IsIrreducible (LinearCharacters.scalar l) :=
    ExtensionsCharacters2.Shared.irreducible_of_line (by simp) _
  have h := mem_Irr _ this
  rwa [funext (LinearCharacters.scalar_character l)] at h

end

/-! ### Exercise 06 -/

/-- `x.grp.extensions.characters.06.solution`: a finite group has exactly two irreducible characters
if and only if it has order `2`. -/
theorem two_irreducible_characters (G : Type u) [Group G] [Fintype G] :
    Nat.card (Irr G) = 2 ↔ Nat.card G = 2 := by
  constructor
  · intro h
    obtain ⟨r, χ, inj, range, sq, off⟩ := Irr_list (G := G)
    have hr : r = 2 := by
      rw [← range, Nat.card_range_of_injective inj, Nat.card_eq_fintype_card, Fintype.card_fin] at h
      exact h
    subst hr
    have triv : (fun _ : G => (1 : ℂ)) ∈ Set.range χ := by
      rw [range]
      simpa using scalar_irr (1 : G →* ℂˣ)
    obtain ⟨i, hi⟩ := triv
    obtain ⟨k, hk, all⟩ : ∃ k, k ≠ i ∧ ∀ f : Fin 2 → ℂ, ∑ j, f j = f i + f k := by
      fin_cases i
      · exact ⟨1, by decide, fun f => by rw [Fin.sum_univ_two]; rfl⟩
      · exact ⟨0, by decide, fun f => by rw [Fin.sum_univ_two, add_comm]; rfl⟩
    have mem : χ k ∈ Irr G := range ▸ ⟨k, rfl⟩
    obtain ⟨d, σ, hσ, hχ⟩ := mem
    have dpos := pos_dim σ
    rw [finrank_fin_fun] at dpos
    have dk : χ k 1 = d := by rw [← hχ, deg, finrank_fin_fun]
    rw [all, hi, dk] at sq
    have n : Fintype.card G = 1 + d ^ 2 := by
      have : (Fintype.card G : ℂ) = ((1 + d ^ 2 : ℕ) : ℂ) := by rw [← sq]; push_cast; ring
      exact_mod_cast this
    have nontriv : Nontrivial G := by
      rw [← Fintype.one_lt_card_iff_nontrivial, n]
      have := Nat.one_le_pow 2 d dpos
      omega
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have o := off g hg
    rw [all, hi, dk] at o
    simp only [one_mul] at o
    have d0 : (d : ℂ) ≠ 0 := by exact_mod_cast dpos.ne'
    have val : χ k g = algebraMap ℚ ℂ (-1 / d) := by
      simp only [map_div₀, map_neg, map_one, map_natCast]
      rw [eq_div_iff d0]
      linear_combination o
    have int : IsIntegral ℤ (χ k g) := by
      rw [← hχ]; exact Representation.isIntegral_character σ g
    rw [val, isIntegral_algebraMap_iff] at int
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
    simp at hz
    have dq : (d : ℚ) ≠ 0 := by exact_mod_cast dpos.ne'
    have zd : z * (d : ℤ) = -1 := by
      have : (z : ℚ) * d = -1 := by rw [hz]; field_simp
      exact_mod_cast this
    have : d = 1 := by
      have h1 : (d : ℤ) ∣ 1 := ⟨-z, by linear_combination zd⟩
      exact Nat.dvd_one.mp (by exact_mod_cast h1)
    rw [Nat.card_eq_fintype_card, n, this]
    norm_num
  · intro h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have cyc : IsCyclic G := isCyclic_of_prime_card h
    have comm : ∀ a b : G, a * b = b * a := fun a b =>
      (IsCyclic.commGroup (α := G)).mul_comm a b
    have bot : commutator G = ⊥ := by
      rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro a _
      rw [Subgroup.mem_centralizer_iff]
      exact fun b _ => comm b a
    have e : Irr G = {χ | LinearCharacters.DegreeOne χ} := by
      ext χ
      constructor
      · rintro ⟨d, τ, hτ, rfl⟩
        have h1 := (AbelianScalars.part_one comm τ hτ).2
        exact ⟨Fin d → ℂ, _, _, inferInstance, τ, rfl, (LinearCharacters.degree τ).mpr h1⟩
      · intro hχ
        obtain ⟨l, rfl⟩ := (LinearCharacters.degreeOne_iff χ).mp hχ
        exact scalar_irr l
    rw [e]
    change Nat.card {χ : G → ℂ // LinearCharacters.DegreeOne χ} = 2
    rw [LinearCharacters.count, bot, Subgroup.index_bot, h]

/-! ### Exercise 07 -/

section
variable {G : Type u} [Group G] [Fintype G]

/-- The action on `G × Fin m` by left multiplication on the first factor: `m` copies of the regular
action. -/
@[reducible] def copies (G : Type u) [Group G] (m : ℕ) : MulAction G (G × Fin m) where
  smul g x := (g * x.1, x.2)
  one_smul x := Prod.ext (one_mul _) rfl
  mul_smul g h x := Prod.ext (mul_assoc _ _ _) rfl

/-- `x.grp.extensions.characters.07.solution`: a character vanishing off `1` has degree divisible by
`|G|`, and the representation is isomorphic to `χ(1)/|G|` copies of the regular one. -/
theorem vanishing_off_identity {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (h : ∀ g : G, g ≠ 1 → ρ.character g = 0) :
    ∃ m : ℕ, ρ.character 1 = m * Fintype.card G ∧
      (letI := copies G m; Nonempty (ρ.Equiv (perm ℂ G (G × Fin m)))) := by
  have key := (FixedSpace.fixed_space_dimension ρ).1
  rw [sum_eq_single 1 (fun g _ hg => h g hg) (fun hh => absurd (mem_univ _) hh)] at key
  have n0 : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : ρ.character 1 = finrank ℂ ρ.invariants * Fintype.card G := by
    rw [key]; field_simp
  refine ⟨_, e, ?_⟩
  letI := copies G (finrank ℂ ρ.invariants)
  refine CharacterDetermines.equal_characters (funext fun g => ?_)
  rw [PermutationCharacter.fixed_points]
  by_cases hg : g = 1
  · subst hg
    rw [e, Nat.card_congr (Equiv.subtypeUnivEquiv (fun x : G × Fin (finrank ℂ ρ.invariants) =>
      one_smul G x)), Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card]
    push_cast; ring
  · rw [h g hg]
    have : IsEmpty {x : G × Fin (finrank ℂ ρ.invariants) // g • x = x} :=
      ⟨fun ⟨x, hx⟩ => hg (mul_eq_right.mp (congrArg Prod.fst hx))⟩
    simp
end

/-! ### Exercise 08 -/

section
variable {G : Type u} [Group G] [Fintype G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)

omit [Fintype G] in
/-- Schur: an operator commuting with the action of an irreducible representation is a scalar. -/
lemma scalar_of_commute [IsIrreducible ρ] (z : G) (hz : ∀ g, ρ z ∘ₗ ρ g = ρ g ∘ₗ ρ z) :
    ∃ c : ℂ, ρ z = c • LinearMap.id := by
  let T : IntertwiningMap ρ ρ := ⟨ρ z, hz⟩
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 T
  exact ⟨c, (congrArg IntertwiningMap.toLinearMap hc).symm⟩

lemma sum_norm_sq [IsIrreducible ρ] : ∑ g, ‖ρ.character g‖ ^ 2 = (Fintype.card G : ℝ) := by
  have h := (ip_one_iff ρ).mp inferInstance
  have n0 : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Shared.ip, inv_mul_eq_one₀ n0] at h
  have : ((∑ g, ‖ρ.character g‖ ^ 2 : ℝ) : ℂ) = (Fintype.card G : ℂ) := by
    rw [h]; push_cast
    exact sum_congr rfl fun g _ => (Complex.mul_conj' _).symm
  exact_mod_cast this

lemma centre_bound [IsIrreducible ρ] :
    ‖ρ.character 1‖ ^ 2 ≤ ((Subgroup.center G).index : ℝ) ∧
    (‖ρ.character 1‖ ^ 2 = ((Subgroup.center G).index : ℝ) ↔
      ∀ g, g ∉ Subgroup.center G → ρ.character g = 0) := by
  have central (z : G) (hz : z ∈ Subgroup.center G) : ‖ρ.character z‖ = ‖ρ.character 1‖ := by
    obtain ⟨c, hc⟩ := scalar_of_commute ρ z fun g => by
      rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul,
        Subgroup.mem_center_iff.mp hz g]
    have d0 := pos_dim ρ
    have : Nontrivial V := finrank_pos_iff.mp d0
    have cpow : c ^ orderOf z = 1 := by
      have h1 : (ρ z) ^ orderOf z = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
      have h2 : (c • LinearMap.id : V →ₗ[ℂ] V) = algebraMap ℂ (Module.End ℂ V) c := by
        ext; simp [Module.algebraMap_end_apply]
      rw [hc, h2, ← map_pow, ← map_one (algebraMap ℂ (Module.End ℂ V))] at h1
      exact (algebraMap ℂ (Module.End ℂ V)).injective h1
    have norm : ‖c‖ = 1 := Complex.norm_eq_one_of_pow_eq_one cpow (orderOf_pos z).ne'
    rw [deg, character, hc, map_smul, LinearMap.trace_id, smul_eq_mul, norm_mul, norm, one_mul]
  have total := sum_norm_sq ρ
  rw [← sum_filter_add_sum_filter_not univ (fun g => g ∈ Subgroup.center G)] at total
  have first : ∑ g ∈ univ.filter (fun g => g ∈ Subgroup.center G), ‖ρ.character g‖ ^ 2
      = (Nat.card (Subgroup.center G) : ℝ) * ‖ρ.character 1‖ ^ 2 := by
    rw [sum_congr rfl fun g hg => by rw [central g (mem_filter.mp hg).2], sum_const, nsmul_eq_mul,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [first] at total
  have lag : (Fintype.card G : ℝ) = (Nat.card (Subgroup.center G) : ℝ) * (Subgroup.center G).index := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.card_mul_index (Subgroup.center G), Nat.cast_mul]
  have zpos : (0 : ℝ) < Nat.card (Subgroup.center G) := by exact_mod_cast Nat.card_pos
  have rest : 0 ≤ ∑ g ∈ univ.filter (fun g => g ∉ Subgroup.center G), ‖ρ.character g‖ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨le_of_mul_le_mul_left (by rw [← lag]; linarith) zpos, fun eq g hg => ?_, fun van => ?_⟩
  · have z : ∑ g ∈ univ.filter (fun g => g ∉ Subgroup.center G), ‖ρ.character g‖ ^ 2 = 0 := by
      rw [eq, ← lag] at total; linarith
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp z g (by simpa using hg)
    simpa using this
  · have z : ∑ g ∈ univ.filter (fun g => g ∉ Subgroup.center G), ‖ρ.character g‖ ^ 2 = 0 :=
      sum_eq_zero fun g hg => by rw [van g (mem_filter.mp hg).2]; simp
    rw [z, add_zero, lag] at total
    exact mul_left_cancel₀ zpos.ne' total
end

/-- The quarter turn and a reflection, over `ℤ`. -/
def Rm : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
def Sm : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

def d4fun : DihedralGroup 4 → Matrix (Fin 2) (Fin 2) ℤ
  | .r i => Rm ^ i.val
  | .sr i => Sm * Rm ^ i.val

def d4hom : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := d4fun
  map_one' := by decide
  map_mul' := by decide

/-- A representation from a homomorphism into matrices. -/
def matRep {G R : Type*} [Group G] [CommRing R] {n : ℕ} (f : G →* Matrix (Fin n) (Fin n) R)
    (e : R →+* ℂ) : Representation ℂ G (Fin n → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toAlgHom.toRingHom.toMonoidHom.comp
    ((e.mapMatrix.toMonoidHom).comp f)

lemma matRep_character {G R : Type*} [Group G] [CommRing R] {n : ℕ} (f : G →* Matrix (Fin n) (Fin n) R)
    (e : R →+* ℂ) (g : G) : (matRep f e).character g = e (f g).trace := by
  change LinearMap.trace ℂ (Fin n → ℂ) (Matrix.toLin' ((f g).map e)) = _
  rw [Matrix.trace_toLin'_eq]
  simp [Matrix.trace, Matrix.diag]

def qI : Matrix (Fin 2) (Fin 2) GaussianInt := !![⟨0, 1⟩, 0; 0, ⟨0, -1⟩]
def qJ : Matrix (Fin 2) (Fin 2) GaussianInt := !![0, -1; 1, 0]

def q8fun : QuaternionGroup 2 → Matrix (Fin 2) (Fin 2) GaussianInt
  | .a i => qI ^ i.val
  | .xa i => qJ * qI ^ i.val

def q8hom : QuaternionGroup 2 →* Matrix (Fin 2) (Fin 2) GaussianInt where
  toFun := q8fun
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

/-- An irreducible character of degree `2` with values `±2` on a centre of index `4` and `0` outside. -/
lemma equality_case {G : Type} [Group G] [Fintype G] [DecidableEq G] {R : Type*} [CommRing R]
    (f : G →* Matrix (Fin 2) (Fin 2) R) (e : R →+* ℂ) (c : G) (hc : c ≠ 1)
    (Z : ∀ g, g ∈ Subgroup.center G ↔ g = 1 ∨ g = c)
    (t1 : (f 1).trace = 2) (tc : (f c).trace = -2) (off : ∀ g, g ≠ 1 → g ≠ c → (f g).trace = 0)
    (card : Fintype.card G = 8) :
    IsIrreducible (matRep f e) ∧ (matRep f e).character 1 = 2 ∧
      (matRep f e).character c = -2 ∧ (∀ g, g ∉ Subgroup.center G → (matRep f e).character g = 0) ∧
      (Subgroup.center G).index = 4 := by
  have v1 : (matRep f e).character 1 = 2 := by rw [matRep_character, t1, map_ofNat]
  have vc : (matRep f e).character c = -2 := by rw [matRep_character, tc, map_neg, map_ofNat]
  have v0 (g : G) (h1 : g ≠ 1) (h2 : g ≠ c) : (matRep f e).character g = 0 := by
    rw [matRep_character, off g h1 h2, map_zero]
  refine ⟨?_, v1, vc, fun g hg => ?_, ?_⟩
  · rw [ip_one_iff, Shared.ip, card]
    have : ∑ g, (matRep f e).character g * conj ((matRep f e).character g) = 8 := by
      rw [← sum_subset (subset_univ {1, c}) (fun g _ hg => by
        simp only [mem_insert, mem_singleton, not_or] at hg
        rw [v0 g hg.1 hg.2, zero_mul]), sum_pair hc.symm, v1, vc]
      simp only [map_neg, map_ofNat]; norm_num
    rw [this]; norm_num
  · rw [Z, not_or] at hg
    exact v0 g hg.1 hg.2
  · have h := Subgroup.card_mul_index (Subgroup.center G)
    have two : Nat.card (Subgroup.center G) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have : univ.filter (fun g => g ∈ Subgroup.center G) = {1, c} := by
        ext g; simp [Z]
      rw [this, card_pair hc.symm]
    rw [two, Nat.card_eq_fintype_card, card] at h
    omega

lemma centre_S3 : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_center_iff] at hg
  rw [Subgroup.mem_bot]
  revert g
  decide

/-- `x.grp.extensions.characters.08.solution`. (a) for every finite group and irreducible character;
(b) equality for `D₄` and `Q₈` in degree `2`, and strictness for every irreducible character of the
non-abelian group `S₃`. -/
theorem centre_index_bound :
    (∀ (G : Type u) [Group G] [Fintype G], ∀ χ ∈ Irr G, ∃ d : ℕ, χ 1 = d ∧
      d ^ 2 ≤ (Subgroup.center G).index ∧
      (d ^ 2 = (Subgroup.center G).index ↔ ∀ g, g ∉ Subgroup.center G → χ g = 0)) ∧
    (∃ χ ∈ Irr (DihedralGroup 4), χ 1 = 2 ∧ (Subgroup.center (DihedralGroup 4)).index = 4 ∧
      χ (.r 2) = -2 ∧ ∀ g, g ∉ Subgroup.center (DihedralGroup 4) → χ g = 0) ∧
    (∃ χ ∈ Irr (QuaternionGroup 2), χ 1 = 2 ∧ (Subgroup.center (QuaternionGroup 2)).index = 4 ∧
      χ (.a 2) = -2 ∧ ∀ g, g ∉ Subgroup.center (QuaternionGroup 2) → χ g = 0) ∧
    ((∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a) ∧
      (Subgroup.center (Equiv.Perm (Fin 3))).index = 6 ∧
      ∀ χ ∈ Irr (Equiv.Perm (Fin 3)), ∃ d : ℕ, χ 1 = d ∧ d ^ 2 < 6) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro G _ _ χ ⟨d, τ, hτ, rfl⟩
    have h := centre_bound τ
    rw [deg, finrank_fin_fun, Complex.norm_natCast] at h
    refine ⟨d, by rw [deg, finrank_fin_fun], by exact_mod_cast h.1, ?_⟩
    rw [← h.2]
    exact_mod_cast Iff.rfl
  · have Z (g : DihedralGroup 4) : g ∈ Subgroup.center (DihedralGroup 4) ↔ g = 1 ∨ g = .r 2 := by
      rw [Subgroup.mem_center_iff]
      revert g; decide
    obtain ⟨irr, v1, vc, van, ind⟩ := equality_case d4hom (Int.castRingHom ℂ) (.r 2) (by decide) Z
      (by decide) (by decide) (by decide) (by decide)
    exact ⟨_, mem_Irr _ irr, v1, ind, vc, van⟩
  · have Z (g : QuaternionGroup 2) : g ∈ Subgroup.center (QuaternionGroup 2) ↔ g = 1 ∨ g = .a 2 := by
      rw [Subgroup.mem_center_iff]
      revert g; decide
    obtain ⟨irr, v1, vc, van, ind⟩ := equality_case q8hom GaussianInt.toComplex (.a 2) (by decide) Z
      (by decide) (by decide) (by decide) (by decide)
    exact ⟨_, mem_Irr _ irr, v1, ind, vc, van⟩
  · refine ⟨⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩, ?_, ?_⟩
    · rw [centre_S3, Subgroup.index_bot, Nat.card_eq_fintype_card]
      decide
    · intro χ hχ
      obtain ⟨r, d, τ, irr, sep, all, sq, -⟩ := complete_list (G := Equiv.Perm (Fin 3))
      obtain ⟨e, σ, hσ, rfl⟩ := hχ
      obtain ⟨j, ⟨f⟩⟩ := all e σ hσ
      refine ⟨d j, by rw [CharacterProperties.iso f, deg, finrank_fin_fun], ?_⟩
      have le : d j ^ 2 ≤ 6 := by
        have := single_le_sum (f := fun j => d j ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ j)
        rw [sq] at this
        exact this
      have : d j ≤ 2 := by
        by_contra h
        have := Nat.pow_le_pow_left (show 3 ≤ d j by omega) 2
        omega
      have := Nat.pow_le_pow_left this 2
      omega

/-! ### Exercise 09 -/

/-- `χ(g) = χ(1)` exactly when `g` acts as the identity. -/
lemma value_eq_degree {G : Type u} [Group G] [Fintype G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g : G) :
    ρ.character g = ρ.character 1 ↔ ρ g = 1 := by
  rw [deg]
  exact (CharacterValues.character_values ρ g).2.2.2.2

universe v in
/-- `x.grp.extensions.characters.09.solution`, parts (a) and (b). -/
theorem kernels_of_characters (G : Type u) [Group G] [Fintype G] :
    (∀ χ ∈ Irr G, ∃ K : Subgroup G, K.Normal ∧ ∀ g, g ∈ K ↔ χ g = χ 1) ∧
    (∀ {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V),
      ∃ K : Subgroup G, K.Normal ∧ ∀ g, g ∈ K ↔ ρ.character g = ρ.character 1) ∧
    (∀ (N : Subgroup G), N.Normal → ∀ g : G,
      (∀ χ ∈ Irr G, (∀ n ∈ N, χ n = χ 1) → χ g = χ 1) ↔ g ∈ N) := by
  have part_a {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V) :
      ∃ K : Subgroup G, K.Normal ∧ ∀ g, g ∈ K ↔ ρ.character g = ρ.character 1 :=
    ⟨MonoidHom.ker ρ, inferInstance, fun g => by rw [MonoidHom.mem_ker, value_eq_degree]⟩
  refine ⟨?_, fun ρ => part_a ρ, fun N hN g => ⟨fun h => ?_, fun hg χ _ hχ => hχ g hg⟩⟩
  · rintro χ ⟨d, τ, -, rfl⟩
    exact ⟨MonoidHom.ker τ, inferInstance, fun g => by rw [MonoidHom.mem_ker, value_eq_degree]⟩
  · have : Fintype (G ⧸ N) := Fintype.ofFinite _
    let R := perm ℂ G (G ⧸ N)
    have ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    obtain ⟨k, U, dec⟩ := CompleteReducibility.complete_reducibility ne R
    have trivN (n : G) (hn : n ∈ N) : R n = 1 := by
      refine LinearMap.ext fun a => funext fun x => ?_
      change R n a x = a x
      rw [ExtensionsCharacters2.Shared.perm_apply]
      congr 1
      induction x using QuotientGroup.induction_on with
      | H y =>
        change ((n⁻¹ * y : G) : G ⧸ N) = y
        rw [QuotientGroup.eq]
        have := hN.conj_mem n hn y⁻¹
        simpa [mul_assoc] using this
    have on (i : Fin k) : (U i).toRepresentation g = 1 := by
      have := dec.irreducible i
      refine (value_eq_degree _ g).mp (h _ (mem_Irr _ this) fun n hn => ?_)
      refine (value_eq_degree _ n).mpr (LinearMap.ext fun a => Subtype.ext ?_)
      change R n a.1 = a.1
      rw [trivN n hn]; rfl
    have one : R g = 1 := by
      refine LinearMap.ext fun v => ?_
      have hv : v ∈ ⨆ i, (U i).toSubmodule := dec.internal.submodule_iSup_eq_top ▸ Submodule.mem_top
      change R g v = v
      induction hv using Submodule.iSup_induction' with
      | mem i x hx => exact congrArg Subtype.val (LinearMap.congr_fun (on i) ⟨x, hx⟩)
      | zero => simp
      | add x y _ _ hx hy => simp only [map_add, hx, hy]
    have fix := LinearMap.congr_fun one (Pi.single ((1 : G) : G ⧸ N) 1)
    have e : R g (Pi.single ((1 : G) : G ⧸ N) 1) = Pi.single (g • ((1 : G) : G ⧸ N)) 1 :=
      ExtensionsCharacters2.Shared.perm_single g _ 1
    rw [e] at fix
    have q : g • ((1 : G) : G ⧸ N) = ((1 : G) : G ⧸ N) := by
      by_contra hne
      have := congrFun fix (g • ((1 : G) : G ⧸ N))
      simp only [Module.End.one_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
      exact one_ne_zero this
    change ((g * 1 : G) : G ⧸ N) = ((1 : G) : G ⧸ N) at q
    rw [mul_one, QuotientGroup.eq] at q
    simpa using q

/-! ### The character `π - 1` of a permutation action -/

/-- Number of fixed points. -/
def fx {n : ℕ} (s : Equiv.Perm (Fin n)) : ℕ := (univ.filter fun x => s x = x).card

section
variable {G : Type} [Group G] [Fintype G] {n : ℕ} (φ : G →* Equiv.Perm (Fin n)) (hn : 0 < n)

include hn in
/-- The sum-zero subspace of the permutation representation on `Fin n` has character `fix - 1`. -/
lemma sum_zero_rep : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ G V), ∀ g, ρ.character g = (fx (φ g) : ℂ) - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI : MulAction G (Fin n) := MulAction.compHom (Fin n) φ
  refine ⟨(PermutationCharacter.S G (Fin n)).toSubmodule, _, _, inferInstance,
    (PermutationCharacter.S G (Fin n)).toRepresentation, fun g => ?_⟩
  rw [(PermutationCharacter.char_S G (Fin n) g).2.2, PermutationCharacter.fixed_points,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

include hn in
lemma sum_zero_irr (h : ∑ g, ((fx (φ g) : ℤ) - 1) ^ 2 = (Fintype.card G : ℤ)) :
    (fun g => (fx (φ g) : ℂ) - 1) ∈ Irr G := by
  obtain ⟨V, _, _, _, ρ, hρ⟩ := sum_zero_rep φ hn
  have irr : IsIrreducible ρ := by
    rw [ip_one_iff, Shared.ip, inv_mul_eq_one₀ (by exact_mod_cast Fintype.card_ne_zero)]
    have := congrArg (Int.cast : ℤ → ℂ) h
    push_cast at this
    rw [← this]
    refine sum_congr rfl fun g _ => ?_
    rw [hρ, map_sub, map_natCast, map_one, sq]
  have := mem_Irr ρ irr
  rwa [funext hρ] at this
end

/-! ### Exercise 03 -/

abbrev A4 := alternatingGroup (Fin 4)

/-- `(1 2)(3 4)`, `(1 2 3)` and `(1 3 2)`. -/
def va : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def vc : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def vd : A4 := vc * vc

def A4fix (g : A4) : ℕ := fx (g : Equiv.Perm (Fin 4))

/-- The image of `g` in `A₄/V ≅ ℤ/3`. -/
def l3 (g : A4) : ZMod 3 :=
  if g * g = 1 then 0 else if ∃ h : A4, h * vc * h⁻¹ = g then 1 else 2

lemma l3_mul : ∀ g h : A4, l3 (g * h) = l3 g + l3 h := by decide

def om : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

lemma om_prim : IsPrimitiveRoot om 3 := by
  have := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  simpa [om] using this

lemma om_mod (n : ℕ) : om ^ (n % 3) = om ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, om_prim.pow_eq_one, one_pow, mul_one]

def lam : A4 →* ℂˣ := MonoidHom.toHomUnits
  { toFun := fun g => om ^ (l3 g).val
    map_one' := by
      have : l3 1 = 0 := by decide
      rw [this, ZMod.val_zero, pow_zero]
    map_mul' := fun g h => by rw [l3_mul, ZMod.val_add, om_mod, pow_add] }

lemma lam_val (g : A4) : (lam g : ℂ) = om ^ (l3 g).val := rfl

/-- `x.grp.extensions.characters.03.solution`: the classes of `A₄` with their sizes, and the four
rows of the table, which are all the irreducible characters. -/
theorem character_table_A4 :
    ((∀ g : A4, (∃ h, h * 1 * h⁻¹ = g) ∨ (∃ h, h * va * h⁻¹ = g) ∨ (∃ h, h * vc * h⁻¹ = g) ∨
        (∃ h, h * vd * h⁻¹ = g)) ∧
      ((univ.filter fun g : A4 => ∃ h, h * 1 * h⁻¹ = g).card = 1 ∧
        (univ.filter fun g : A4 => ∃ h, h * va * h⁻¹ = g).card = 3 ∧
        (univ.filter fun g : A4 => ∃ h, h * vc * h⁻¹ = g).card = 4 ∧
        (univ.filter fun g : A4 => ∃ h, h * vd * h⁻¹ = g).card = 4)) ∧
    om = Complex.exp (2 * Real.pi * Complex.I / 3) ∧
    ∃ one l l2 χ : A4 → ℂ,
      Irr A4 = {one, l, l2, χ} ∧ [one, l, l2, χ].Nodup ∧
      (∀ f ∈ Irr A4, ∀ g h : A4, f (h * g * h⁻¹) = f g) ∧
      [one 1, one va, one vc, one vd] = [1, 1, 1, 1] ∧
      [l 1, l va, l vc, l vd] = [1, 1, om, om ^ 2] ∧
      [l2 1, l2 va, l2 vc, l2 vd] = [1, 1, om ^ 2, om] ∧
      [χ 1, χ va, χ vc, χ vd] = [3, -1, 0, 0] := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, rfl, ?_⟩
  let one : A4 → ℂ := fun _ => 1
  let l : A4 → ℂ := fun g => lam g
  let l2 : A4 → ℂ := fun g => ((lam ^ 2) g : ℂˣ)
  let χ : A4 → ℂ := fun g => (A4fix g : ℂ) - 1
  have e1 : l3 1 = 0 := by decide
  have ea : l3 va = 0 := by decide
  have ec : l3 vc = 1 := by decide
  have ed : l3 vd = 2 := by decide
  have l2_val (g : A4) : l2 g = (om ^ (l3 g).val) ^ 2 := by
    simp [l2, lam_val, MonoidHom.pow_apply]
  have o4 : (om ^ 2) ^ 2 = om := by
    rw [← pow_mul, pow_succ om 3, om_prim.pow_eq_one, one_mul]
  have rl : [l 1, l va, l vc, l vd] = [1, 1, om, om ^ 2] := by
    simp only [l, lam_val, e1, ea, ec, ed]
    simp [ZMod.val_one, show (2 : ZMod 3).val = 2 from rfl]
  have rl2 : [l2 1, l2 va, l2 vc, l2 vd] = [1, 1, om ^ 2, om] := by
    simp only [l2_val, e1, ea, ec, ed]
    simp [ZMod.val_one, show (2 : ZMod 3).val = 2 from rfl, o4]
  have rχ : [χ 1, χ va, χ vc, χ vd] = [3, -1, 0, 0] := by
    have h1 : A4fix 1 = 4 := by decide
    have ha : A4fix va = 0 := by decide
    have hc : A4fix vc = 1 := by decide
    have hd : A4fix vd = 1 := by decide
    simp only [χ, h1, ha, hc, hd]; norm_num
  have om1 : om ≠ 1 := om_prim.ne_one (by norm_num)
  have om21 : om ^ 2 ≠ 1 := om_prim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have om2 : om ^ 2 ≠ om := by
    intro h
    exact om1 (mul_left_cancel₀ (om_prim.ne_zero (by norm_num)) (by rw [← sq, h, mul_one]))
  simp only [List.cons.injEq, and_true] at rl rl2 rχ
  obtain ⟨l1, -, lc, -⟩ := rl
  obtain ⟨m1, -, mc, -⟩ := rl2
  have χ1 := rχ.1
  have d31 : (3 : ℂ) ≠ 1 := by norm_num
  have nd : [one, l, l2, χ].Nodup := by
    have a : one ≠ l := fun h => om1 (lc.symm.trans (congrFun h vc).symm)
    have b : one ≠ l2 := fun h => om21 (mc.symm.trans (congrFun h vc).symm)
    have c : l ≠ l2 := fun h => om2 (mc.symm.trans ((congrFun h vc).symm.trans lc))
    have d : one ≠ χ := fun h => d31 (χ1.symm.trans (congrFun h 1).symm)
    have e : l ≠ χ := fun h => d31 (χ1.symm.trans ((congrFun h 1).symm.trans l1))
    have f : l2 ≠ χ := fun h => d31 (χ1.symm.trans ((congrFun h 1).symm.trans m1))
    simp [a, b, c, d, e, f]
  have χmem : χ ∈ Irr A4 :=
    sum_zero_irr (alternatingGroup (Fin 4)).subtype (by norm_num : 0 < 4) (by decide)
  have mem : ∀ i, ![one, l, l2, χ] i ∈ Irr A4 := by
    intro i; fin_cases i
    · simpa [one] using scalar_irr (1 : A4 →* ℂˣ)
    · exact scalar_irr lam
    · exact scalar_irr (lam ^ 2)
    · exact χmem
  have inj : Function.Injective ![one, l, l2, χ] := by
    rw [← List.nodup_ofFn]
    simpa [List.ofFn_succ] using nd
  have all := Irr_eq ![one, l, l2, χ] inj mem ![1, 1, 1, 3]
    (by intro i; fin_cases i <;> simp [one, l1, m1, χ1])
    (by
      have : Fintype.card A4 = 12 := by decide
      rw [this]; simp [Fin.sum_univ_four])
  refine ⟨one, l, l2, χ, ?_, nd, ?_, rfl, ?_, ?_, ?_⟩
  · rw [all]
    ext f
    simp [Fin.exists_fin_succ, eq_comm]
    try tauto
  · rintro f ⟨d, τ, -, rfl⟩ g h
    exact CharacterProperties.class_function τ g h
  · simp only [l, lam_val, e1, ea, ec, ed]
    simp [ZMod.val_one, show (2 : ZMod 3).val = 2 from rfl]
  · simp only [l2_val, e1, ea, ec, ed]
    simp [ZMod.val_one, show (2 : ZMod 3).val = 2 from rfl, o4]
  · simp only [List.cons.injEq, and_true]; exact rχ

/-! ### Exercise 04 -/

abbrev S4 := Equiv.Perm (Fin 4)

def t2 : S4 := Equiv.swap 0 1
def t22 : S4 := Equiv.swap 0 1 * Equiv.swap 2 3
def t3 : S4 := Equiv.swap 0 1 * Equiv.swap 1 2
def t4 : S4 := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

/-- `x.grp.extensions.characters.04.solution`. -/
theorem permutation_character_S4 :
    let π : S4 → ℂ := (perm ℂ S4 (Fin 4)).character
    let triv : S4 → ℂ := fun _ => 1
    (∀ g : S4, π g = Nat.card {x : Fin 4 // g x = x}) ∧
    ((univ.filter fun g : S4 => IsConj 1 g).card = 1 ∧ (univ.filter fun g : S4 => IsConj t2 g).card = 6 ∧
      (univ.filter fun g : S4 => IsConj t22 g).card = 3 ∧ (univ.filter fun g : S4 => IsConj t3 g).card = 8 ∧
      (univ.filter fun g : S4 => IsConj t4 g).card = 6) ∧
    [π 1, π t2, π t22, π t3, π t4] = [4, 2, 0, 1, 0] ∧
    Shared.ip π triv = 1 ∧ Shared.ip π π = 2 ∧
    Shared.ip π triv = Nat.card (MulAction.orbitRel.Quotient S4 (Fin 4)) ∧
    Shared.ip π π = Nat.card (MulAction.orbitRel.Quotient S4 (Fin 4 × Fin 4)) ∧
    (fun g => π g - 1) ∈ Irr S4 := by
  intro π triv
  have vals (g : S4) : π g = fx g := by
    change (perm ℂ S4 (Fin 4)).character g = _
    rw [PermutationCharacter.fixed_points, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have c24 : Fintype.card S4 = 24 := by decide
  have i1 : Shared.ip π triv = 1 := by
    have h : ∑ g : S4, fx g = 24 := by decide
    have : ∑ g : S4, (fx g : ℂ) = 24 := by exact_mod_cast h
    simp only [Shared.ip, triv, map_one, mul_one, vals, this, c24]
    norm_num
  have i2 : Shared.ip π π = 2 := by
    have h : ∑ g : S4, fx g * fx g = 48 := by decide
    have : ∑ g : S4, (fx g : ℂ) * (fx g : ℂ) = 48 := by exact_mod_cast h
    simp only [Shared.ip, vals, map_natCast, this, c24]
    norm_num
  have orb (X : Type) [Fintype X] [MulAction S4 X] :
      Shared.ip (perm ℂ S4 X).character (fun _ => 1) = Nat.card (MulAction.orbitRel.Quotient S4 X) := by
    have h := ((PermutationCharacter.permutation_character.{0, 0, 0, 0} S4).1 X).2.2.1
    exact h.2.2.1.trans h.2.2.2
  refine ⟨fun g => ?_, by decide, ?_, i1, i2, orb (Fin 4), ?_, ?_⟩
  · change (perm ℂ S4 (Fin 4)).character g = _
    rw [PermutationCharacter.fixed_points]
    rfl
  · have h : [fx (1 : S4), fx t2, fx t22, fx t3, fx t4] = [4, 2, 0, 1, 0] := by decide
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨a, b, c, d, e⟩ := h
    simp [vals, a, b, c, d, e]
  · rw [← orb (Fin 4 × Fin 4)]
    have sq (g : S4) : (perm ℂ S4 (Fin 4 × Fin 4)).character g = π g * π g := by
      have : Nat.card {x : Fin 4 × Fin 4 // g • x = x} = fx g * fx g := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        unfold fx
        rw [← card_product]
        congr 1
        ext ⟨a, b⟩
        simp [Prod.ext_iff]
      rw [PermutationCharacter.fixed_points, this, vals, Nat.cast_mul]
    unfold Shared.ip
    congr 1
    refine sum_congr rfl fun g _ => ?_
    rw [sq, vals]; simp
  · have h := sum_zero_irr (MonoidHom.id S4) (by norm_num : 0 < 4) (by decide)
    have e : (fun g => π g - 1) = fun g => (fx (MonoidHom.id S4 g) : ℂ) - 1 := by
      funext g; rw [vals]; rfl
    rw [e]; exact h

/-! ### Exercise 09 (c) -/

/-- The action of `S₄` on the three pairings `{0, i+1}, {rest}`. -/
def pr (g : S4) (i : Fin 3) : Fin 3 :=
  let a := (g 0).val
  let b := (g i.succ).val
  if a = 0 then ⟨(b - 1) % 3, Nat.mod_lt _ (by norm_num)⟩
  else if b = 0 then ⟨(a - 1) % 3, Nat.mod_lt _ (by norm_num)⟩
  else ⟨(6 - a - b - 1) % 3, Nat.mod_lt _ (by norm_num)⟩

lemma pr_mul : ∀ g h : S4, ∀ i, pr (g * h) i = pr g (pr h i) := by decide
lemma pr_one : ∀ i, pr 1 i = i := by decide

def phi : S4 →* Equiv.Perm (Fin 3) where
  toFun g := ⟨pr g, pr g⁻¹, fun i => by rw [← pr_mul, inv_mul_cancel, pr_one],
    fun i => by rw [← pr_mul, mul_inv_cancel, pr_one]⟩
  map_one' := Equiv.ext pr_one
  map_mul' g h := Equiv.ext (pr_mul g h)

def sg (g : S4) : ℤ := (Equiv.Perm.sign g : ℤ)

def sgnHom : S4 →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp Equiv.Perm.sign

lemma sgn_val (g : S4) : (sgnHom g : ℂ) = (sg g : ℂ) := rfl

/-- The Klein four-group: the identity and the three double transpositions. -/
def V4 : Subgroup S4 where
  carrier := {g | g = 1 ∨ g = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ g = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
    g = Equiv.swap 0 3 * Equiv.swap 1 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rcases ha with rfl | rfl | rfl | rfl <;> decide

instance : DecidablePred (· ∈ V4) := fun g => by
  change Decidable (g = 1 ∨ _)
  infer_instance

instance : V4.Normal := ⟨fun n hn g => by
  revert n g
  decide⟩

lemma conj_all {N : Subgroup S4} (hN : N.Normal) {c x : S4} (hc : c ∈ N) (h : ∃ k : S4, k * c * k⁻¹ = x) :
    x ∈ N := by
  obtain ⟨k, rfl⟩ := h
  exact hN.conj_mem c hc k

lemma top_of_swaps {N : Subgroup S4} (h : ∀ x : S4, x.IsSwap → x ∈ N) : N = ⊤ := by
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap]
  exact (Subgroup.closure_le _).mpr h

lemma normal_S4 (N : Subgroup S4) : N.Normal ↔ N = ⊥ ∨ N = V4 ∨ N = alternatingGroup (Fin 4) ∨ N = ⊤ := by
  constructor
  swap
  · rintro (rfl | rfl | rfl | rfl) <;> infer_instance
  intro hN
  have sw : ∀ x : S4, x.IsSwap → ∃ k : S4, k * t2 * k⁻¹ = x := by
    intro x hx
    exact isConj_iff.mp (Equiv.Perm.isConj_swap (by decide : (0 : Fin 4) ≠ 1)
      (Classical.choose_spec (Classical.choose_spec hx)).1 |>.trans
      (by rw [← (Classical.choose_spec (Classical.choose_spec hx)).2]))
  have class_of : ∀ g : S4, g = 1 ∨ (∃ k, k * g * k⁻¹ = t2) ∨ (∃ k, k * g * k⁻¹ = t22) ∨
      (∃ k, k * g * k⁻¹ = t3) ∨ (∃ k, k * g * k⁻¹ = t4) := by decide
  have into (g c : S4) (hg : g ∈ N) (h : ∃ k, k * g * k⁻¹ = c) : c ∈ N := conj_all hN hg h
  by_cases h2 : t2 ∈ N
  · exact Or.inr (Or.inr (Or.inr (top_of_swaps fun x hx => conj_all hN h2 (sw x hx))))
  by_cases h4 : t4 ∈ N
  · have : ∃ k l : S4, t2 = t4 * (k * t4 * k⁻¹) * (l * t4 * l⁻¹) := by decide
    obtain ⟨k, l, e⟩ := this
    have m := N.mul_mem (N.mul_mem h4 (hN.conj_mem _ h4 k)) (hN.conj_mem _ h4 l)
    rw [← e] at m
    exact absurd m h2
  by_cases h3 : t3 ∈ N
  · have alt : alternatingGroup (Fin 4) ≤ N := by
      rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
      intro x hx
      have : ∀ x : S4, x.cycleType = {3} → ∃ k : S4, k * t3 * k⁻¹ = x := by
        intro x hx
        have h3' : t3.cycleType = {3} := by decide
        exact isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr (h3'.trans hx.symm))
      exact conj_all hN h3 (this x hx)
    by_cases odd : ∃ g ∈ N, sg g = -1
    · obtain ⟨g, hg, hs⟩ := odd
      have : sg t2 = -1 := by decide
      have mem : t2 * g⁻¹ ∈ alternatingGroup (Fin 4) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv]
        have a : Equiv.Perm.sign t2 = -1 := Units.ext this
        have b : Equiv.Perm.sign g = -1 := Units.ext hs
        rw [a, b]; simp
      have := N.mul_mem (alt mem) hg
      rw [inv_mul_cancel_right] at this
      exact absurd this h2
    · refine Or.inr (Or.inr (Or.inl (le_antisymm (fun g hg => ?_) alt)))
      rw [Equiv.Perm.mem_alternatingGroup]
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
      · exact h
      · exact absurd ⟨g, hg, by simp [sg, h]⟩ odd
  have sub : N ≤ V4 := by
    intro g hg
    have key : ∀ g : S4, (∃ k, k * g * k⁻¹ = t22) → g ∈ V4 := by decide
    rcases class_of g with rfl | h | h | h | h
    · exact V4.one_mem
    · exact absurd (into g _ hg h) h2
    · exact key g h
    · exact absurd (into g _ hg h) h3
    · exact absurd (into g _ hg h) h4
  by_cases hb : N = ⊥
  · exact Or.inl hb
  obtain ⟨g, hg, g1⟩ := N.ne_bot_iff_exists_ne_one.mp hb |>.imp fun g h => And.intro g.2 (And.intro h trivial)
  refine Or.inr (Or.inl (le_antisymm sub fun x hx => ?_))
  have key : ∀ g x : S4, g ∈ V4 → x ∈ V4 → g ≠ 1 → x ≠ 1 → ∃ k : S4, k * g * k⁻¹ = x := by decide
  by_cases x1 : x = 1
  · exact x1 ▸ N.one_mem
  refine conj_all hN hg (key g x (sub hg) hx (fun e => ?_) x1)
  exact g1.1 (Subtype.ext e)

/-- `x.grp.extensions.characters.09.solution`, part (c): the irreducible characters of `S₄`, the
subgroup `K_χ` of each, and the normal subgroups. -/
theorem normal_subgroups_S4 :
    (∃ χ1 χs χ2 χ3 χ3' : S4 → ℂ, Irr S4 = {χ1, χs, χ2, χ3, χ3'} ∧
      (∀ g, χ1 g = χ1 1) ∧ (∀ g, χs g = χs 1 ↔ g ∈ alternatingGroup (Fin 4)) ∧
      (∀ g, χ2 g = χ2 1 ↔ g ∈ V4) ∧ (∀ g, χ3 g = χ3 1 ↔ g = 1) ∧ (∀ g, χ3' g = χ3' 1 ↔ g = 1) ∧
      [χ1 1, χs 1, χ2 1, χ3 1, χ3' 1] = [1, 1, 2, 3, 3]) ∧
    (Nat.card V4 = 4 ∧ Nat.card (alternatingGroup (Fin 4)) = 12) ∧
    ∀ N : Subgroup S4, N.Normal ↔ N = ⊥ ∨ N = V4 ∨ N = alternatingGroup (Fin 4) ∨ N = ⊤ := by
  refine ⟨?_, ⟨by rw [Nat.card_eq_fintype_card]; decide, by rw [Nat.card_eq_fintype_card]; decide⟩,
    normal_S4⟩
  let χ1 : S4 → ℂ := fun _ => 1
  let χs : S4 → ℂ := fun g => (sg g : ℂ)
  let χ2 : S4 → ℂ := fun g => (fx (phi g) : ℂ) - 1
  let χ3 : S4 → ℂ := fun g => (fx g : ℂ) - 1
  let χ3' : S4 → ℂ := fun g => (sg g : ℂ) * ((fx g : ℂ) - 1)
  have m1 : χ1 ∈ Irr S4 := by simpa [χ1] using scalar_irr (1 : S4 →* ℂˣ)
  have ms : χs ∈ Irr S4 := scalar_irr sgnHom
  have m2 : χ2 ∈ Irr S4 := sum_zero_irr phi (by norm_num : 0 < 3) (by decide)
  have m3 : χ3 ∈ Irr S4 := sum_zero_irr (MonoidHom.id S4) (by norm_num : 0 < 4) (by decide)
  have m3' : χ3' ∈ Irr S4 := by
    obtain ⟨V, _, _, _, ρ, hρ⟩ := sum_zero_rep (MonoidHom.id S4) (by norm_num : 0 < 4)
    let σ : Representation ℂ S4 V :=
      { toFun := fun g => (sg g : ℂ) • ρ g
        map_one' := by simp [sg]
        map_mul' := fun a b => by
          rw [map_mul]
          have : (sg (a * b) : ℂ) = sg a * sg b := by simp [sg]
          rw [this, smul_mul_smul_comm] }
    have hσ (g : S4) : σ.character g = χ3' g := by
      change LinearMap.trace ℂ V ((sg g : ℂ) • ρ g) = _
      rw [map_smul, smul_eq_mul]
      exact congrArg _ (hρ g)
    have irr : IsIrreducible σ := by
      rw [ip_one_iff, Shared.ip, inv_mul_eq_one₀ (by exact_mod_cast Fintype.card_ne_zero)]
      have h : ∑ g : S4, (sg g * ((fx g : ℤ) - 1)) ^ 2 = (Fintype.card S4 : ℤ) := by decide
      have := congrArg (Int.cast : ℤ → ℂ) h
      push_cast at this
      rw [← this]
      refine sum_congr rfl fun g _ => ?_
      rw [hσ]
      simp only [χ3', map_mul, map_sub, map_natCast, map_one, map_intCast, sq]
    have := mem_Irr σ irr
    rwa [funext hσ] at this
  have cast (n : ℕ) (m : ℕ) : ((n : ℂ) - 1 = (m : ℂ) - 1) ↔ n = m := by simp
  have f21 : fx (phi 1) = 3 := by decide
  have f31 : fx (1 : S4) = 4 := by decide
  have s1 : sg 1 = 1 := by decide
  have v1 : χ1 1 = 1 := rfl
  have vs : χs 1 = 1 := by simp [χs, s1]
  have v2 : χ2 1 = 2 := by simp only [χ2, f21]; norm_num
  have v3 : χ3 1 = 3 := by simp only [χ3, f31]; norm_num
  have v3' : χ3' 1 = 3 := by simp only [χ3', f31, s1]; norm_num
  have d1 : χ1 ≠ χs := fun h => by
    have := congrFun h t2
    have s : sg t2 = -1 := by decide
    simp only [χ1, χs, s] at this; norm_num at this
  have d2 : χ3 ≠ χ3' := fun h => by
    have := congrFun h t2
    have s : sg t2 = -1 := by decide
    have f : fx t2 = 2 := by decide
    simp only [χ3, χ3', s, f] at this; norm_num at this
  have mem : ∀ i, ![χ1, χs, χ2, χ3, χ3'] i ∈ Irr S4 := by
    intro i; fin_cases i <;> assumption
  have degs : ∀ i, ![χ1, χs, χ2, χ3, χ3'] i 1 = (![1, 1, 2, 3, 3] : Fin 5 → ℕ) i := by
    intro i; fin_cases i <;> simp [v1, vs, v2, v3, v3']
  have inj : Function.Injective ![χ1, χs, χ2, χ3, χ3'] := by
    rw [← List.nodup_ofFn]
    have ne (a b : S4 → ℂ) (h : a 1 ≠ b 1) : a ≠ b := fun e => h (congrFun e 1)
    have n12 : χ1 ≠ χ2 := ne _ _ (by rw [v1, v2]; norm_num)
    have n13 : χ1 ≠ χ3 := ne _ _ (by rw [v1, v3]; norm_num)
    have n13' : χ1 ≠ χ3' := ne _ _ (by rw [v1, v3']; norm_num)
    have ns2 : χs ≠ χ2 := ne _ _ (by rw [vs, v2]; norm_num)
    have ns3 : χs ≠ χ3 := ne _ _ (by rw [vs, v3]; norm_num)
    have ns3' : χs ≠ χ3' := ne _ _ (by rw [vs, v3']; norm_num)
    have n23 : χ2 ≠ χ3 := ne _ _ (by rw [v2, v3]; norm_num)
    have n23' : χ2 ≠ χ3' := ne _ _ (by rw [v2, v3']; norm_num)
    simp [List.ofFn_succ, d1, d2, n12, n13, n13', ns2, ns3, ns3', n23, n23']
  have all := Irr_eq ![χ1, χs, χ2, χ3, χ3'] inj mem ![1, 1, 2, 3, 3] degs (by
    have : Fintype.card S4 = 24 := by decide
    rw [this]; simp [Fin.sum_univ_five])
  refine ⟨χ1, χs, χ2, χ3, χ3', ?_, fun _ => rfl, fun g => ?_, fun g => ?_, fun g => ?_, fun g => ?_, ?_⟩
  · rw [all]
    ext f
    simp [Fin.exists_fin_succ, eq_comm]
    try tauto
  · rw [vs, Equiv.Perm.mem_alternatingGroup]
    simp only [χs, sg, Int.cast_eq_one, Units.val_eq_one]
  · have key : ∀ g : S4, fx (phi g) = 3 ↔ g ∈ V4 := by decide
    have : χ2 1 = ((3 : ℕ) : ℂ) - 1 := by rw [v2]; norm_num
    rw [this, ← key]; exact cast _ _
  · have key : ∀ g : S4, fx g = 4 ↔ g = 1 := by decide
    have : χ3 1 = ((4 : ℕ) : ℂ) - 1 := by rw [v3]; norm_num
    rw [this, ← key]; exact cast _ _
  · have key : ∀ g : S4, sg g * ((fx g : ℤ) - 1) = 3 ↔ g = 1 := by decide
    rw [v3', ← key]
    have : χ3' g = ((sg g * ((fx g : ℤ) - 1) : ℤ) : ℂ) := by simp [χ3']
    rw [this]; exact_mod_cast Iff.rfl
  · simp [v1, vs, v2, v3, v3']

/-! ### Exercise 05 -/

/-- `x.grp.extensions.characters.05.solution`: a non-abelian group of order `p³` has `p²`
irreducible characters of degree `1`, `p - 1` of degree `p`, and no others. -/
theorem characters_order_p_cubed (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Fintype G]
    (card : Nat.card G = p ^ 3) (nab : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card {χ : G → ℂ // χ ∈ Irr G ∧ χ 1 = 1} = p ^ 2 ∧
    Nat.card {χ : G → ℂ // χ ∈ Irr G ∧ χ 1 = p} = p - 1 ∧
    ∀ χ ∈ Irr G, χ 1 = 1 ∨ χ 1 = p := by
  have hp : p.Prime := Fact.out
  have pg : IsPGroup p G := IsPGroup.of_card card
  have nontriv : Nontrivial G := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact nab fun a b => Subsingleton.elim _ _
  set Z := Subgroup.center G with hZ
  have Zcard : Nat.card Z = p := by
    have := pg.center_nontrivial
    obtain ⟨k, kpos, hk⟩ := (pg.to_subgroup Z).nontrivial_iff_card.mp this
    have dvd : p ^ k ∣ p ^ 3 := by
      rw [← hk, ← card]; exact Subgroup.card_subgroup_dvd_card _
    have k3 : k ≤ 3 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp dvd
    have idx := Subgroup.card_mul_index Z
    rw [hk, card] at idx
    interval_cases k
    · simpa using hk
    · exfalso
      have i : Z.index = p := by
        have : p ^ 2 * Z.index = p ^ 2 * p := by rw [idx]; ring
        exact Nat.eq_of_mul_eq_mul_left (by positivity [hp.pos]) this
      have : IsCyclic (G ⧸ Z) := isCyclic_of_prime_card (p := p) (by rw [← Subgroup.index_eq_card, i])
      exact nab fun a b =>
        (isMulCommutative_of_isCyclic_quotient_center_self (G := G)).is_comm.comm a b
    · exfalso
      have : Z = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [hk, card])
      exact nab fun a b => by
        have : b ∈ Subgroup.center G := by rw [← hZ, this]; exact Subgroup.mem_top _
        exact Subgroup.mem_center_iff.mp this a
  have Zidx : Z.index = p ^ 2 := by
    have idx := Subgroup.card_mul_index Z
    rw [Zcard, card] at idx
    have : p * Z.index = p * p ^ 2 := by rw [idx]; ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have quot : ∀ a b : G ⧸ Z, a * b = b * a := fun a b => by
    have hc : Nat.card (G ⧸ Z) = p ^ 2 := by rw [← Subgroup.index_eq_card, Zidx]
    exact (IsPGroup.commGroupOfCardEqPrimeSq hc).mul_comm a b
  have comm_le : commutator G ≤ Z := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [← QuotientGroup.eq_one_iff (N := Z)]
    change QuotientGroup.mk' Z ⁅a, b⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact quot _ _
  have comm_eq : commutator G = Z := by
    have ne : commutator G ≠ ⊥ := by
      intro h
      refine nab fun a b => ?_
      rw [← commutatorElement_eq_one_iff_mul_comm, ← Subgroup.mem_bot, ← h, commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    refine Subgroup.eq_of_le_of_card_ge comm_le ?_
    rw [Zcard]
    have dvd : Nat.card (commutator G) ∣ p := by
      rw [← Zcard]; exact Subgroup.card_dvd_of_le comm_le
    rcases (Nat.dvd_prime hp).mp dvd with h | h
    · exact absurd (Subgroup.card_eq_one.mp h) ne
    · exact h.ge
  have degrees : ∀ χ ∈ Irr G, χ 1 = 1 ∨ χ 1 = p := by
    rintro χ ⟨d, τ, hτ, rfl⟩
    have d1 : τ.character 1 = d := by rw [deg, finrank_fin_fun]
    by_cases hd : d = 1
    · left; rw [d1, hd, Nat.cast_one]
    right
    have vanish (g : G) (hg : g ∉ Z) : τ.character g = 0 := by
      obtain ⟨h, hh⟩ : ∃ h : G, h * g ≠ g * h := by
        by_contra c
        push Not at c
        exact hg (Subgroup.mem_center_iff.mpr c)
      set z := h * g * h⁻¹ * g⁻¹ with hz
      have zZ : z ∈ Z := by
        rw [← comm_eq, commutator_def]
        exact Subgroup.commutator_mem_commutator (g₁ := h) (g₂ := g) (Subgroup.mem_top _) (Subgroup.mem_top _)
      have z1 : z ≠ 1 := by
        intro e
        apply hh
        have := congrArg (fun x => x * g * h) e
        simpa [z, mul_assoc] using this
      have central (w : G) (hw : w ∈ Z) : ∃ c : ℂ, τ w = c • LinearMap.id :=
        scalar_of_commute τ w fun k => by
          rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul,
            Subgroup.mem_center_iff.mp hw k]
      obtain ⟨c, hc⟩ := central z zZ
      have c1 : c ≠ 1 := by
        intro e
        rw [e, one_smul] at hc
        have triv : ∀ w ∈ Z, τ w = 1 := by
          intro w hw
          have : (⟨w, hw⟩ : Z) ∈ Subgroup.zpowers (⟨z, zZ⟩ : Z) :=
            mem_zpowers_of_prime_card Zcard (by simpa using z1)
          obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp this
          have hn' : z ^ n = w := by simpa using congrArg Subtype.val hn
          have zk : z ∈ MonoidHom.ker τ.asGroupHom := by
            rw [MonoidHom.mem_ker]; exact Units.ext hc
          have := zpow_mem zk n
          rw [hn', MonoidHom.mem_ker] at this
          exact congrArg Units.val this
        have commutes (a b : G) : τ a * τ b = τ b * τ a := by
          have : ⁅a, b⁆ ∈ Z := by
            rw [← comm_eq, commutator_def]
            exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
          have e : a * b = ⁅a, b⁆ * (b * a) := by rw [commutatorElement_def]; group
          rw [← map_mul, ← map_mul, e, map_mul, triv _ this, one_mul]
        have scal (a : G) : ∃ c : ℂ, τ a = c • LinearMap.id :=
          scalar_of_commute τ a fun b => commutes a b
        have pos := pos_dim τ
        have : Nontrivial (Fin d → ℂ) := finrank_pos_iff.mp pos
        obtain ⟨v, hv⟩ := exists_ne (0 : Fin d → ℂ)
        have := (ExtensionsCharacters2.Shared.line hτ v hv fun a => (scal a).imp fun c h => by
          rw [h]; rfl).2
        rw [finrank_fin_fun] at this
        exact hd this
      have e : τ.character g = c * τ.character g := by
        have cl : τ.character (h * g * h⁻¹) = τ.character g :=
          CharacterProperties.class_function τ g h
        have zg : h * g * h⁻¹ = z * g := by rw [hz]; group
        conv_lhs => rw [← cl, zg]
        rw [character, map_mul, hc, smul_mul_assoc, map_smul, smul_eq_mul]
        rfl
      have : (1 - c) * τ.character g = 0 := by linear_combination e
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm c1))
    have h := (centre_bound τ).2.mpr vanish
    rw [d1, Complex.norm_natCast, ← hZ, Zidx] at h
    have : d ^ 2 = p ^ 2 := by exact_mod_cast h
    have : d = p := Nat.pow_left_injective two_ne_zero this
    rw [d1, this]
  have one : Nat.card {χ : G → ℂ // χ ∈ Irr G ∧ χ 1 = 1} = p ^ 2 := by
    have e : ∀ χ : G → ℂ, χ ∈ Irr G ∧ χ 1 = 1 ↔ LinearCharacters.DegreeOne χ := by
      intro χ
      constructor
      · rintro ⟨⟨d, τ, -, rfl⟩, h⟩
        exact ⟨Fin d → ℂ, _, _, inferInstance, τ, rfl, h⟩
      · intro h
        obtain ⟨l, rfl⟩ := (LinearCharacters.degreeOne_iff χ).mp h
        exact ⟨scalar_irr l, by simp⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), LinearCharacters.count, comm_eq, Zidx]
  refine ⟨one, ?_, degrees⟩
  obtain ⟨r, χ, inj, range, sq, -⟩ := Irr_list (G := G)
  have count (c : ℂ) : Nat.card {f : G → ℂ // f ∈ Irr G ∧ f 1 = c} =
      (univ.filter fun j => χ j 1 = c).card := by
    have e : {f : G → ℂ // f ∈ Irr G ∧ f 1 = c} ≃ {j // χ j 1 = c} := by
      symm
      refine Equiv.ofBijective (fun j => ⟨χ j.1, range ▸ ⟨j.1, rfl⟩, j.2⟩) ⟨?_, ?_⟩
      · intro a b h
        exact Subtype.ext (inj (congrArg Subtype.val h))
      · rintro ⟨f, hf, h⟩
        rw [← range] at hf
        obtain ⟨j, rfl⟩ := hf
        exact ⟨⟨j, h⟩, rfl⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have p1 : (p : ℂ) ≠ 1 := by exact_mod_cast hp.one_lt.ne'
  have notone : univ.filter (fun j => ¬ χ j 1 = 1) = univ.filter fun j => χ j 1 = (p : ℂ) := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    rcases degrees (χ j) (range ▸ ⟨j, rfl⟩) with h | h
    · rw [h]; simp [Ne.symm p1]
    · rw [h]; simp [p1]
  rw [← sum_filter_add_sum_filter_not univ (fun j => χ j 1 = 1), notone,
    sum_congr rfl (fun j hj => by rw [(mem_filter.mp hj).2]),
    sum_congr (s₁ := univ.filter fun j => χ j 1 = (p : ℂ)) rfl
      (fun j hj => by rw [(mem_filter.mp hj).2]),
    sum_const, sum_const, ← count, ← count, one] at sq
  rw [count] at sq ⊢
  set m := (univ.filter fun j => χ j 1 = (p : ℂ)).card
  have eq : p ^ 2 + m * p ^ 2 = p ^ 3 := by
    rw [← card, Nat.card_eq_fintype_card]
    have : ((p ^ 2 + m * p ^ 2 : ℕ) : ℂ) = (Fintype.card G : ℂ) := by
      rw [← sq]; push_cast; simp [nsmul_eq_mul]
    exact_mod_cast this
  have : (m + 1) * p ^ 2 = p * p ^ 2 := by
    rw [add_mul, one_mul, add_comm, eq]; ring
  have := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) this
  omega

/-! ### Exercise 10 -/

abbrev S3 := Equiv.Perm (Fin 3)

/-- `⟨χ, χ⟩` is a natural number for every character `χ`. -/
lemma ip_nat {G : Type u} [Group G] [Fintype G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ∃ n : ℕ, Shared.ip ρ.character ρ.character = n := by
  have ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  obtain ⟨k, A, dA⟩ := CompleteReducibility.complete_reducibility ne ρ
  obtain ⟨r, d, τ, -, irr, sep, all⟩ := CharacterDetermines.list_exists (G := G)
  have cover (i) : ∃ j, Nonempty ((A i).toRepresentation.Equiv (τ j)) := by
    obtain ⟨x, ⟨e⟩⟩ := CharacterDetermines.coordinates _ (dA.irreducible i)
    exact (all x).imp fun j ⟨f⟩ => ⟨e.trans f⟩
  exact ⟨∑ j, CharacterDetermines.mult A (τ j) ^ 2, by
    rw [(CharacterDetermines.expansions dA irr sep cover).2]; push_cast; rfl⟩

/-- `x.grp.extensions.characters.10.solution`: the plane `S` of sum-zero vectors in `ℂ³` under
`S₃`. -/
theorem find_the_flaw :
    let ρ := (PermutationCharacter.S S3 (Fin 3)).toRepresentation
    let t : S3 := Equiv.swap 0 1
    let c : S3 := Equiv.swap 0 1 * Equiv.swap 1 2
    -- step (1)
    (finrank ℂ (PermutationCharacter.S S3 (Fin 3)).toSubmodule = 2 ∧
      [ρ.character 1, ρ.character t, ρ.character c] = [2, 0, -1]) ∧
    -- step (2) is wrong: the classes have sizes 1, 3, 2
    ((univ.filter fun g : S3 => IsConj 1 g).card = 1 ∧ (univ.filter fun g : S3 => IsConj t g).card = 3 ∧
      (univ.filter fun g : S3 => IsConj c g).card = 2 ∧
      Shared.ip ρ.character ρ.character = (1 * 4 + 3 * 0 + 2 * 1) / 6 ∧
      Shared.ip ρ.character ρ.character = 1 ∧ Shared.ip ρ.character ρ.character ≠ 5 / 3) ∧
    -- step (3)
    (∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V] (σ : Representation ℂ G V),
      Shared.ip σ.character σ.character ≠ 1 → ¬ IsIrreducible σ) ∧
    -- step (4)
    (∀ (G : Type) [Group G] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (σ : Representation ℂ G V), finrank ℂ V = 2 → ¬ IsIrreducible σ →
      ∃ L : Subrepresentation σ, finrank ℂ L.toSubmodule = 1) ∧
    -- the true conclusion
    (IsIrreducible ρ ∧ ¬ ∃ L : Subrepresentation ρ, finrank ℂ L.toSubmodule = 1) ∧
    -- the warning sign
    ((∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V] (σ : Representation ℂ G V),
      ∃ n : ℕ, Shared.ip σ.character σ.character = n) ∧ ¬ ∃ n : ℕ, (n : ℂ) = 5 / 3) := by
  intro ρ t c
  have vals (g : S3) : ρ.character g = (fx g : ℂ) - 1 := by
    change (PermutationCharacter.S S3 (Fin 3)).toRepresentation.character g = _
    rw [(PermutationCharacter.char_S S3 (Fin 3) g).2.2, PermutationCharacter.fixed_points,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have dim : finrank ℂ (PermutationCharacter.S S3 (Fin 3)).toSubmodule = 2 := by
    have h := deg ρ
    rw [vals, show fx (1 : S3) = 3 from by decide] at h
    have : ((2 : ℕ) : ℂ) = finrank ℂ (PermutationCharacter.S S3 (Fin 3)).toSubmodule := by
      rw [← h]; norm_num
    exact_mod_cast this.symm
  have c6 : Fintype.card S3 = 6 := by decide
  have ipv : Shared.ip ρ.character ρ.character = 1 := by
    have h : ∑ g : S3, ((fx g : ℤ) - 1) ^ 2 = 6 := by decide
    have := congrArg (Int.cast : ℤ → ℂ) h
    push_cast at this
    have e : ∑ g : S3, ρ.character g * conj (ρ.character g) = 6 := by
      rw [← this]
      refine sum_congr rfl fun g _ => ?_
      rw [vals, map_sub, map_natCast, map_one, sq]
    rw [Shared.ip, e, c6]; norm_num
  have irr : IsIrreducible ρ := (ip_one_iff ρ).mpr ipv
  have no : ¬ ∃ L : Subrepresentation ρ, finrank ℂ L.toSubmodule = 1 := by
    rintro ⟨L, hL⟩
    rcases irr.eq_bot_or_eq_top L with h | h
    · rw [h] at hL
      have : finrank ℂ (⊥ : Subrepresentation ρ).toSubmodule = 0 := finrank_bot _ _
      omega
    · rw [h] at hL
      have : finrank ℂ (⊤ : Subrepresentation ρ).toSubmodule = 2 := (finrank_top _ _).trans dim
      omega
  refine ⟨⟨dim, ?_⟩, ⟨by decide, by decide, by decide, by rw [ipv]; norm_num, ipv,
      by rw [ipv]; norm_num⟩, ?_, ?_, ⟨irr, no⟩, ⟨?_, ?_⟩⟩
  · have h : [fx (1 : S3), fx t, fx c] = [3, 1, 0] := by decide
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨a, b, d⟩ := h
    simp only [vals, a, b, d]; norm_num
  · intro G _ _ V _ _ _ σ h hσ
    exact h ((ip_one_iff σ).mp hσ)
  · intro G _ V _ _ _ σ h2 red
    have nt : Nontrivial V := finrank_pos_iff.mp (h2 ▸ two_pos)
    have bt : (⊥ : Subrepresentation σ) ≠ ⊤ := fun e => by
      have e' : (⊥ : Submodule ℂ V) = ⊤ := congrArg Subrepresentation.toSubmodule e
      exact bot_ne_top e'
    have : Nontrivial (Subrepresentation σ) := ⟨_, _, bt⟩
    obtain ⟨L, hb, ht⟩ : ∃ L : Subrepresentation σ, L ≠ ⊥ ∧ L ≠ ⊤ := by
      by_contra no'
      push Not at no'
      exact red ⟨fun L => or_iff_not_imp_left.mpr (no' L)⟩
    refine ⟨L, ?_⟩
    have b' : L.toSubmodule ≠ ⊥ := fun e => hb (Subrepresentation.toSubmodule_injective e)
    have t' : L.toSubmodule ≠ ⊤ := fun e => ht (Subrepresentation.toSubmodule_injective e)
    have lt := Submodule.finrank_lt t'
    have pos := Submodule.one_le_finrank_iff.mpr b'
    omega
  · intro G _ _ V _ _ _ σ
    exact ip_nat σ
  · rintro ⟨n, hn⟩
    have : (3 * n : ℂ) = 5 := by rw [hn]; ring
    have : 3 * n = 5 := by exact_mod_cast this
    omega

universe v in
/-- x.grp.extensions.characters.09.solution: both parts together. -/
theorem kernels_and_S4 :
    (∀ (G : Type u) [Group G] [Fintype G],
    (∀ χ ∈ Irr G, ∃ K : Subgroup G, K.Normal ∧ ∀ g, g ∈ K ↔ χ g = χ 1) ∧
    (∀ {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V),
      ∃ K : Subgroup G, K.Normal ∧ ∀ g, g ∈ K ↔ ρ.character g = ρ.character 1) ∧
    (∀ (N : Subgroup G), N.Normal → ∀ g : G,
      (∀ χ ∈ Irr G, (∀ n ∈ N, χ n = χ 1) → χ g = χ 1) ↔ g ∈ N)) ∧
    (
    (∃ χ1 χs χ2 χ3 χ3' : S4 → ℂ, Irr S4 = {χ1, χs, χ2, χ3, χ3'} ∧
      (∀ g, χ1 g = χ1 1) ∧ (∀ g, χs g = χs 1 ↔ g ∈ alternatingGroup (Fin 4)) ∧
      (∀ g, χ2 g = χ2 1 ↔ g ∈ V4) ∧ (∀ g, χ3 g = χ3 1 ↔ g = 1) ∧ (∀ g, χ3' g = χ3' 1 ↔ g = 1) ∧
      [χ1 1, χs 1, χ2 1, χ3 1, χ3' 1] = [1, 1, 2, 3, 3]) ∧
    (Nat.card V4 = 4 ∧ Nat.card (alternatingGroup (Fin 4)) = 12) ∧
    ∀ N : Subgroup S4, N.Normal ↔ N = ⊥ ∨ N = V4 ∨ N = alternatingGroup (Fin 4) ∨ N = ⊤) :=
  ⟨@kernels_of_characters, @normal_subgroups_S4⟩

end Arche.Lessons.Sol.L5.B6
