import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CompleteReducibility

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterValues
open Module Representation Finset
open scoped ComplexConjugate

variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V)

/-- Part 1: under the cyclic group `⟨g⟩` the space splits into invariant lines, and `g` acts on each of
them by a root of unity. -/
lemma eigenbasis (g : G) : ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (c : Fin (finrank ℂ V) → ℂ),
    (∀ i, ρ g (b i) = c i • b i) ∧ ∀ i, c i ^ orderOf g = 1 := by
  let H := Subgroup.zpowers g
  let τ : Representation ℂ H V := ρ.comp H.subtype
  have : IsMulCommutative H := inferInstance
  obtain ⟨k, L, dec⟩ := CompleteReducibility.complete_reducibility
    (by exact_mod_cast Nat.card_pos.ne' : (Nat.card H : ℂ) ≠ 0) τ
  have one (i : Fin k) : finrank ℂ (L i).toSubmodule = 1 := by
    have := dec.irreducible i
    exact IsIrreducible.finrank_eq_one_of_isMulCommutative (L i).toRepresentation
  let b := dec.internal.collectedBasis fun i => finBasisOfFinrankEq ℂ _ (one i)
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  have line (i : Fin k) (v : V) (hv : v ∈ (L i).toSubmodule) (ne : v ≠ 0) :
      ∃ c : ℂ, ρ g v = c • v := by
    have stable : ρ g v ∈ (L i).toSubmodule :=
      (L i).apply_mem_toSubmodule ⟨g, Subgroup.mem_zpowers g⟩ hv
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨v, hv⟩ : (L i).toSubmodule)
      (fun h => ne (congrArg Subtype.val h))).mp (one i) ⟨_, stable⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  have all (x) : ∃ c : ℂ, ρ g (b x) = c • b x :=
    line x.1 _ (dec.internal.collectedBasis_mem _ x) (b.ne_zero x)
  choose c hc using all
  refine ⟨b.reindex e, c ∘ e.symm, fun i => by simpa using hc (e.symm i), fun i => ?_⟩
  have pow (n : ℕ) : ρ (g ^ n) (b (e.symm i)) = c (e.symm i) ^ n • b (e.symm i) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_smul, hc, smul_smul, pow_succ]
  apply smul_left_injective ℂ (b.ne_zero (e.symm i))
  simpa [pow_orderOf_eq_one] using (pow (orderOf g)).symm

/-- A root of unity has inverse equal to its conjugate. -/
lemma inv_eq_conj {c : ℂ} {n : ℕ} (hn : n ≠ 0) (h : c ^ n = 1) : c⁻¹ = conj c :=
  Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h hn)

/-- Expanding the square: `|∑ cᵢ|² = ∑ᵢⱼ Re(cᵢ conj cⱼ)`. -/
lemma square {d : ℕ} (c : Fin d → ℂ) : ‖∑ i, c i‖ ^ 2 = ∑ x : Fin d × Fin d, (c x.1 * conj (c x.2)).re := by
  have h : ((‖∑ i, c i‖ ^ 2 : ℝ) : ℂ) = ∑ x : Fin d × Fin d, c x.1 * conj (c x.2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum, Fintype.sum_prod_type]
  rw [← Complex.ofReal_re (‖∑ i, c i‖ ^ 2), h, Complex.re_sum]

/-- A sum of `d` numbers of absolute value `1` has absolute value at most `d`, and equality forces the
numbers to be equal. -/
lemma bound {d : ℕ} (c : Fin d → ℂ) (h : ∀ i, ‖c i‖ = 1) :
    ‖∑ i, c i‖ ≤ d ∧ (‖∑ i, c i‖ = d → ∀ i j, c i = c j) := by
  have norm (x : Fin d × Fin d) : ‖c x.1 * conj (c x.2)‖ = 1 := by simp [h]
  have le (x : Fin d × Fin d) : (c x.1 * conj (c x.2)).re ≤ 1 := (Complex.re_le_norm _).trans_eq (norm x)
  have total : ∑ _x : Fin d × Fin d, (1 : ℝ) = (d : ℝ) ^ 2 := by simp [sq]
  constructor
  · apply le_of_sq_le_sq _ (Nat.cast_nonneg d)
    rw [square, ← total]
    exact sum_le_sum fun x _ => le x
  · intro eq i j
    have := (sum_eq_sum_iff_of_le fun x _ => le x).mp
      ((square c).symm.trans (by rw [eq, total])) (i, j) (mem_univ _)
    have im := Complex.sq_norm (c i * conj (c j))
    rw [norm (i, j), Complex.normSq_apply, this] at im
    have one : c i * conj (c j) = 1 := Complex.ext this (by simp only [Complex.one_im]; nlinarith)
    have jj : c j * conj (c j) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp
    have ne : conj (c j) ≠ 0 := right_ne_zero_of_mul_eq_one jj
    exact mul_right_cancel₀ ne (one.trans jj.symm)

/-- Part 2, `χ(g⁻¹) = conj χ(g)`. -/
lemma inverse (g : G) : ρ.character g⁻¹ = conj (ρ.character g) := by
  obtain ⟨b, c, hc, root⟩ := eigenbasis ρ g
  have hinv (i) : ρ g⁻¹ (b i) = conj (c i) • b i := by
    have ne : c i ≠ 0 := by
      intro h; have := root i; rw [h, zero_pow (orderOf_pos g).ne'] at this; exact zero_ne_one this
    rw [← inv_eq_conj (orderOf_pos g).ne' (root i), Representation.inv_apply_eq_iff, map_smul, hc,
      smul_smul, inv_mul_cancel₀ ne, one_smul]
  rw [character, character, Shared.trace_diagonal b _ _ hinv, Shared.trace_diagonal b _ _ hc, map_sum]

/-- Certifies `grp.extensions.character-values.proof-restrict-to-a-cyclic-subgroup`; the degree
`d = χ(1)` is the dimension of `V`. -/
theorem character_values (g : G) :
    ρ.character 1 = finrank ℂ V ∧
    ((∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (c : Fin (finrank ℂ V) → ℂ),
        (∀ i, ρ g (b i) = c i • b i) ∧ (∀ i, c i ^ orderOf g = 1) ∧ ρ.character g = ∑ i, c i) ∧
      ∀ c : ℂ, End.HasEigenvalue (ρ g) c → c ^ orderOf g = 1) ∧
    ρ.character g⁻¹ = conj (ρ.character g) ∧
    (‖ρ.character g‖ ≤ finrank ℂ V ∧
      (‖ρ.character g‖ = finrank ℂ V ↔ ∃ c : ℂ, ρ g = c • LinearMap.id)) ∧
    (ρ.character g = finrank ℂ V ↔ ρ g = LinearMap.id) := by
  obtain ⟨b, c, hc, root⟩ := eigenbasis ρ g
  have sum : ρ.character g = ∑ i, c i := Shared.trace_diagonal b _ _ hc
  have norm (i) : ‖c i‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (root i) (orderOf_pos g).ne'
  have three : ‖ρ.character g‖ = finrank ℂ V ↔ ∃ c : ℂ, ρ g = c • LinearMap.id := by
    constructor
    · intro h
      rw [sum] at h
      have eq := (bound c norm).2 h
      rcases isEmpty_or_nonempty (Fin (finrank ℂ V)) with _ | ⟨⟨i⟩⟩
      · exact ⟨1, b.ext fun i => isEmptyElim i⟩
      · exact ⟨c i, b.ext fun j => by rw [hc, eq j i]; simp⟩
    · rintro ⟨a, ha⟩
      have eq (i) : c i = a := by
        apply smul_left_injective ℂ (b.ne_zero i)
        change c i • b i = a • b i
        rw [← hc, ha]; simp
      rw [sum, sum_congr rfl fun i _ => eq i]
      rcases Nat.eq_zero_or_pos (finrank ℂ V) with z | p
      · simp [z]
      · have : ‖a‖ = 1 := eq ⟨0, p⟩ ▸ norm ⟨0, p⟩
        simp [this]
  refine ⟨ρ.char_one, ⟨⟨b, c, hc, root, sum⟩, fun a ha => ?_⟩, inverse ρ g,
    ⟨sum ▸ (bound c norm).1, three⟩, fun h => ?_, fun h => ?_⟩
  · -- the eigenvalues are the diagonal entries of `ρ g` in the basis `b`
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
      by_contra! z
      exact hv.2 (b.repr.map_eq_zero_iff.mp (Finsupp.ext z))
    have coord : b.repr (ρ g v) i = c i * b.repr v i := by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, hc, FunLike.coe_sum, Finset.sum_apply]
      simp [Finsupp.single_apply, mul_comm]
    rw [hv.apply_eq_smul, map_smul, smul_apply, smul_eq_mul] at coord
    rw [mul_right_cancel₀ hi coord, root]
  · obtain ⟨a, ha⟩ := three.mp (by rw [h]; simp)
    rcases Nat.eq_zero_or_pos (finrank ℂ V) with z | p
    · have := finrank_zero_iff.mp z
      exact LinearMap.ext fun v => Subsingleton.elim _ _
    · have e : (finrank ℂ V : ℂ) = a * finrank ℂ V := by
        refine h.symm.trans ?_
        rw [character, ha, map_smul, LinearMap.trace_id, smul_eq_mul]
      have : a = 1 := by
        have ne : (finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast p.ne'
        exact (mul_right_cancel₀ ne ((one_mul _).trans e)).symm
      rw [ha, this, one_smul]
  · rw [character, h, LinearMap.trace_id]

end Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterValues
