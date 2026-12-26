import Arche.Lessons.GroupProofs.ExtensionsCharacters2.LinearCharacters
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.PermutationCharacter

/-!
# The characters of degree 1, counted by the squares of the degrees

The second proof of grp.extensions.linear-characters: the rows of the commutative quotient `G/G'` are
counted with the formula for the sum of the squares of the degrees.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.SquaresOfTheAbelianisation
open Module Representation Finset
open scoped commutatorElement
open Arche.Lessons.GroupProofs.ExtensionsCharacters1
open Arche.Lessons.GroupProofs.ExtensionsCharacters2
open Arche.Lessons.GroupProofs.ExtensionsCharacters2.LinearCharacters (DegreeOne scalar scalar_character)

variable {G : Type*} [Group G]

/-! ## Step 1 -/

/-- `ρ` is given by the homomorphism `l`: each `g` acts as multiplication by `l(g)`. -/
def GivenBy {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (l : G →* ℂˣ) : Prop :=
  ∀ g v, ρ g v = (l g : ℂ) • v

/-- On a line `g` acts as multiplication by `χ(g)`, and `χ` is a homomorphism. -/
lemma given {V : Type*} [AddCommGroup V] [Module ℂ V] (h : finrank ℂ V = 1) (ρ : Representation ℂ G V) :
    ∃ l : G →* ℂˣ, (∀ g, ρ.character g = l g) ∧ GivenBy ρ l := by
  have : FiniteDimensional ℂ V := .of_finrank_pos (h ▸ one_pos)
  obtain ⟨act, l, hl⟩ := (CharacterProperties.five_properties.{_, _, 0, 0} ρ).2.2.2.2 h
  exact ⟨l, fun g => (hl g).symm, fun g v => by rw [act g, hl g]; rfl⟩

/-- The character of a representation on a line that is given by `l` is `l`. -/
lemma character_of {V : Type*} [AddCommGroup V] [Module ℂ V] (h : finrank ℂ V = 1)
    {ρ : Representation ℂ G V} {l : G →* ℂˣ} (hl : GivenBy ρ l) (g : G) : ρ.character g = l g := by
  have : FiniteDimensional ℂ V := .of_finrank_pos (h ▸ one_pos)
  have : ρ g = (l g : ℂ) • LinearMap.id := LinearMap.ext (hl g)
  rw [character, this, map_smul, LinearMap.trace_id, h]; simp

/-- A line has no subspaces except `0` and itself, so its representations are irreducible. -/
lemma line_irreducible {V : Type*} [AddCommGroup V] [Module ℂ V] (h : finrank ℂ V = 1)
    (ρ : Representation ℂ G V) : IsIrreducible ρ := Shared.irreducible_of_line h ρ

/-- Representations on lines are isomorphic exactly when they are given by the same homomorphism. -/
lemma same_homomorphism {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (hV : finrank ℂ V = 1) (hW : finrank ℂ W = 1) {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {l m : G →* ℂˣ} (hl : GivenBy ρ l) (hm : GivenBy σ m) : Nonempty (ρ.Equiv σ) ↔ l = m := by
  constructor
  · rintro ⟨e⟩
    ext g
    rw [← character_of hV hl, ← character_of hW hm, CharacterProperties.iso e]
  · rintro rfl
    have : FiniteDimensional ℂ V := .of_finrank_pos (hV ▸ one_pos)
    have : FiniteDimensional ℂ W := .of_finrank_pos (hW ▸ one_pos)
    let T : V ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq V W (hV.trans hW.symm)
    refine ⟨.mk T fun g => LinearMap.ext fun v => ?_⟩
    change T (ρ g v) = σ g (T v)
    rw [hl, hm, map_smul]

/-- The characters of degree `1` are the homomorphisms to `ℂˣ`. -/
lemma degree_one_iff (χ : G → ℂ) : DegreeOne χ ↔ ∃ l : G →* ℂˣ, χ = fun g => (l g : ℂ) := by
  constructor
  · rintro ⟨V, _, _, _, ρ, rfl, h⟩
    rw [char_one] at h
    obtain ⟨l, hl, -⟩ := given (by exact_mod_cast h) ρ
    exact ⟨l, funext hl⟩
  · rintro ⟨l, rfl⟩
    exact ⟨ℂ, _, _, inferInstance, scalar l, funext (scalar_character l), by simp⟩

/-- So there are as many characters of degree `1` as homomorphisms. -/
lemma card_degree_one : Nat.card {χ : G → ℂ // DegreeOne χ} = Nat.card (G →* ℂˣ) := by
  refine (Nat.card_congr (Equiv.ofBijective (fun l : G →* ℂˣ =>
    (⟨fun g => l g, (degree_one_iff _).mpr ⟨l, rfl⟩⟩ : {χ : G → ℂ // DegreeOne χ})) ⟨?_, ?_⟩)).symm
  · intro l m h
    ext g
    exact congrFun (congrArg Subtype.val h) g
  · rintro ⟨χ, h⟩
    obtain ⟨l, rfl⟩ := (degree_one_iff χ).mp h
    exact ⟨l, rfl⟩

/-! ## Step 2 -/

/-- If all irreducible representations of a finite group have dimension `1`, they correspond to the
homomorphisms to `ℂˣ`. The squares of the dimensions add up to the order, so there are `|H|` of them. -/
lemma count_by_squares {H : Type*} [Group H] [Finite H]
    (lines : ∀ (d : ℕ) (τ : Representation ℂ H (Fin d → ℂ)), IsIrreducible τ → d = 1) :
    Nat.card (H →* ℂˣ) = Nat.card H := by
  have := Fintype.ofFinite H
  obtain ⟨-, -, -, squares, r, d, τ, irr, sep, all⟩ :=
    PermutationCharacter.permutation_character.{_, 0, 0, 0} H
  have one (j) : d j = 1 := lines _ _ (irr j)
  have dim (j) : finrank ℂ (Fin (d j) → ℂ) = 1 := by rw [finrank_fin_fun, one]
  -- the correspondence of Step 1
  choose f hf given_by using fun j => given (dim j) (τ j)
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      exact sep i j ((same_homomorphism (dim i) (dim j) (given_by i) (given_by j)).mpr e)
    · intro l
      have line : finrank ℂ ℂ = 1 := finrank_self ℂ
      obtain ⟨⟨k, σ, hσ⟩, ⟨e⟩⟩ :=
        CharacterDetermines.coordinates (scalar l) (line_irreducible line _)
      obtain ⟨j, ⟨e'⟩⟩ := all k σ hσ
      exact ⟨j, ((same_homomorphism line (dim j) (ρ := scalar l) (fun _ _ => rfl) (given_by j)).mp
        ⟨e.trans e'⟩).symm⟩
  have sum := (squares _ τ irr sep all).1
  simp only [dim, one_pow, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at sum
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_fin, sum, Nat.card_eq_fintype_card]

/-- A homomorphism to `ℂˣ` sends every commutator to `1`, because the numbers commute. So it is trivial
on `G'`. -/
lemma trivial_on_derived (l : G →* ℂˣ) : commutator G ≤ l.ker := by
  rw [commutator_def, Subgroup.commutator_le]
  intro g _ h _
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def, mul_comm (l g), mul_assoc (l h)]
  simp

/-- The homomorphisms `G → ℂˣ` correspond to the homomorphisms `G/G' → ℂˣ`. -/
def through : (G →* ℂˣ) ≃ (G ⧸ commutator G →* ℂˣ) where
  toFun l := QuotientGroup.lift _ l (trivial_on_derived l)
  invFun m := m.comp (QuotientGroup.mk' _)
  left_inv _ := rfl
  right_inv m := by ext g; rfl

/-- The group `Q = G/G'` is commutative. -/
lemma quotient_commutative (x y : G ⧸ commutator G) : x * y = y * x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective _ y
  rw [← map_mul, ← map_mul]
  refine QuotientGroup.eq.mpr ?_
  have : (g * h)⁻¹ * (h * g) = ⁅h⁻¹, g⁻¹⁆ := by rw [commutatorElement_def]; group
  rw [this]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- There are `[G : G']` homomorphisms `G → ℂˣ`. -/
lemma count [Finite G] : Nat.card (G →* ℂˣ) = (commutator G).index := by
  rw [Nat.card_congr through, Subgroup.index_eq_card]
  exact count_by_squares fun d τ hτ => by
    simpa using (AbelianScalars.part_one quotient_commutative τ hτ).2

/-! ## Step 3 -/

/-- If all degrees are `1`, there are `|G|` irreducible characters and `[G : G']` of them, so `G'` is
trivial and `G` is commutative. -/
lemma commutative_of_lines [Finite G]
    (lines : ∀ (d : ℕ) (τ : Representation ℂ G (Fin d → ℂ)), IsIrreducible τ → d = 1) (g h : G) :
    g * h = h * g := by
  have order : (commutator G).index = Nat.card G := count.symm.trans (count_by_squares lines)
  have trivial : commutator G = ⊥ := by
    refine Subgroup.eq_bot_of_card_eq _ ?_
    have := (commutator G).index_mul_card
    rw [order] at this
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (this.trans (mul_one _).symm)
  have mem : ⁅g, h⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [trivial, Subgroup.mem_bot] at mem
  exact commutatorElement_eq_one_iff_mul_comm.mp mem

/-- Certifies grp.extensions.linear-characters.proof-squares-of-the-abelianisation. The clauses are part 1
(the characters of degree `1` are the homomorphisms to `ℂˣ`; a representation on a line is irreducible and
given by its character; two of them are isomorphic exactly when they are given by the same homomorphism),
part 2 (their number, and that they are constant on the cosets of `G'`), and the closing sentence. -/
theorem linearCharacters [Finite G] :
    ((∀ χ : G → ℂ, DegreeOne χ ↔ ∃ l : G →* ℂˣ, χ = fun g => (l g : ℂ)) ∧
      (∀ {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V), finrank ℂ V = 1 →
        IsIrreducible ρ ∧ ∃ l : G →* ℂˣ, (∀ g, ρ.character g = l g) ∧ GivenBy ρ l) ∧
      (∀ {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
        (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (l m : G →* ℂˣ), finrank ℂ V = 1 →
          finrank ℂ W = 1 → GivenBy ρ l → GivenBy σ m → (Nonempty (ρ.Equiv σ) ↔ l = m))) ∧
    (Nat.card {χ : G → ℂ // DegreeOne χ} = (commutator G).index ∧
      ∀ χ : G → ℂ, DegreeOne χ → ∀ g, ∀ x ∈ commutator G, χ (g * x) = χ g) ∧
    ((commutator G).index ∣ Nat.card G ∧
      ((∀ g h : G, g * h = h * g) → ∀ {V : Type*} [AddCommGroup V] [Module ℂ V]
        (ρ : Representation ℂ G V), IsIrreducible ρ → ρ.character 1 = 1) ∧
      ((∀ (d : ℕ) (τ : Representation ℂ G (Fin d → ℂ)), IsIrreducible τ → τ.character 1 = 1) →
        ∀ g h : G, g * h = h * g)) := by
  refine ⟨⟨degree_one_iff, fun ρ h => ⟨line_irreducible h ρ, given h ρ⟩,
      fun ρ σ l m hV hW hl hm => same_homomorphism hV hW hl hm⟩,
    ⟨card_degree_one.trans count, fun χ h g x hx => ?_⟩, Subgroup.index_dvd_card _,
    fun comm _ _ _ ρ irr => ?_, fun all => commutative_of_lines fun d τ hτ => ?_⟩
  · obtain ⟨l, rfl⟩ := (degree_one_iff χ).mp h
    have : l x = 1 := trivial_on_derived l hx
    change ((l (g * x) : ℂˣ) : ℂ) = l g
    rw [map_mul, this, mul_one]
  · have := (Shared.finite_dimensional irr).1
    rw [char_one, (AbelianScalars.part_one comm ρ irr).2, Nat.cast_one]
  · have := all d τ hτ
    rw [char_one, finrank_fin_fun] at this
    exact_mod_cast this

end Arche.Lessons.Next.N11Rows.SquaresOfTheAbelianisation
