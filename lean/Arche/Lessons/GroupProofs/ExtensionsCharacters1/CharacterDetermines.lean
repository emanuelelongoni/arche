import Arche.Lessons.GroupProofs.ExtensionsCharacters1.OrthogonalityHom

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterDetermines
open Module Representation Finset
open scoped ComplexConjugate Classical

universe u v w

variable {G : Type u} [Group G] [Fintype G]

/-- The multiplicity of `τ` in a family of invariant subspaces: the number of members isomorphic to it. -/
def mult {V X ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    {ρ : Representation ℂ G V} (U : ι → Subrepresentation ρ) (τ : Representation ℂ G X) : ℕ :=
  Nat.card {i // Nonempty ((U i).toRepresentation.Equiv τ)}

section
variable {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}
  {k : ℕ} {U : Fin k → Subrepresentation ρ}

/-- Orthogonality for two irreducible representations, in one formula. -/
lemma orth {X Y : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ Y] (σ : Representation ℂ G X) (τ : Representation ℂ G Y)
    (hσ : IsIrreducible σ) (hτ : IsIrreducible τ) :
    Shared.ip σ.character τ.character = if Nonempty (σ.Equiv τ) then 1 else 0 := by
  have h := (OrthogonalityHom.orthogonality_by_dimension τ σ).2.1 hτ hσ
  split_ifs with e
  · exact h.1 (e.map .symm)
  · exact h.2 fun e' => e (e'.map .symm)

/-- Part 1, first formula. -/
lemma mult_eq (dec : Shared.IsDecomposition ρ U) {X : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (τ : Representation ℂ G X) (hτ : IsIrreducible τ) :
    (mult U τ : ℂ) = Shared.ip ρ.character τ.character := by
  have : ρ.character = fun g => ∑ i, (U i).toRepresentation.character g :=
    funext (CharacterProperties.internal_sum ρ U dec.internal)
  rw [this, Shared.ip_sum, sum_congr rfl fun i _ => orth _ τ (dec.irreducible i) hτ, sum_boole,
    mult, Nat.card_eq_fintype_card, Fintype.card_subtype]
end

section
variable {ι : Type*} {X : ι → Type*} [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)]
  [∀ j, FiniteDimensional ℂ (X j)] (τ : ∀ j, Representation ℂ G (X j))

/-- Part 4: characters of pairwise non-isomorphic irreducible representations are independent. -/
lemma independent (irr : ∀ j, IsIrreducible (τ j)) (sep : ∀ i j, Nonempty ((τ i).Equiv (τ j)) → i = j) :
    LinearIndependent ℂ fun j => (τ j).character := by
  rw [linearIndependent_iff']
  intro s c h l hl
  have e : (fun g => ∑ j ∈ s, c j * (τ j).character g) = 0 := by
    rw [← h]; funext g; simp
  have : Shared.ip (fun g => ∑ j ∈ s, c j * (τ j).character g) (τ l).character = c l := by
    rw [Shared.ip_smul_sum, sum_eq_single l]
    · rw [orth _ _ (irr l) (irr l), ite_eq_left ⟨.refl _⟩, mul_one]
    · intro j _ hj
      rw [orth _ _ (irr j) (irr l), ite_eq_right fun e => hj (sep j l e), mul_zero]
    · exact fun h => absurd hl h
  rw [← this, e]
  simp [Shared.ip]

/-- Part 4: there are at most as many of them as conjugacy classes, because the class functions are the
functions on the set of classes. -/
lemma count (irr : ∀ j, IsIrreducible (τ j)) (sep : ∀ i j, Nonempty ((τ i).Equiv (τ j)) → i = j) :
    Finite ι ∧ Nat.card ι ≤ Nat.card (ConjClasses G) := by
  have : Finite (ConjClasses G) := .of_surjective _ ConjClasses.mk_surjective
  have := Fintype.ofFinite (ConjClasses G)
  let L : (ConjClasses G → ℂ) →ₗ[ℂ] (G → ℂ) := LinearMap.funLeft ℂ ℂ ConjClasses.mk
  let f (j : ι) : ConjClasses G → ℂ := fun C => (τ j).character C.out
  have hf : (L ∘ f) = fun j => (τ j).character := by
    funext j g
    change (τ j).character (ConjClasses.mk g).out = _
    have e : ConjClasses.mk (ConjClasses.mk g).out = ConjClasses.mk g := Quotient.out_eq _
    obtain ⟨x, hx⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp e)
    conv_rhs => rw [← hx, CharacterProperties.class_function]
  have ind : LinearIndependent ℂ f := .of_comp L (hf ▸ independent τ irr sep)
  have fin : Finite ι := ind.finite
  have := Fintype.ofFinite ι
  refine ⟨fin, ?_⟩
  have h := ind.fintype_card_le_finrank
  rwa [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h
end

/-- An irreducible representation on a coordinate space `ℂ^d`. -/
abbrev Coord (G : Type u) [Group G] := Σ d : ℕ, {τ : Representation ℂ G (Fin d → ℂ) // IsIrreducible τ}

/-- Isomorphism of irreducible representations on coordinate spaces. -/
def isoSetoid (G : Type u) [Group G] : Setoid (Coord G) where
  r a b := Nonempty (a.2.1.Equiv b.2.1)
  iseqv := ⟨fun _ => ⟨.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Part 4: a list with one irreducible representation from each isomorphism class exists. -/
lemma list_exists : ∃ (r : ℕ) (d : Fin r → ℕ) (τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)),
    r ≤ Nat.card (ConjClasses G) ∧ (∀ j, IsIrreducible (τ j)) ∧
    (∀ i j, Nonempty ((τ i).Equiv (τ j)) → i = j) ∧
    ∀ a : Coord G, ∃ j, Nonempty (a.2.1.Equiv (τ j)) := by
  let Q := Quotient (isoSetoid G)
  have sep (p q : Q) (h : Nonempty (p.out.2.1.Equiv q.out.2.1)) : p = q := by
    rw [← p.out_eq, ← q.out_eq]; exact Quotient.sound h
  obtain ⟨fin, le⟩ := count (fun q : Q => q.out.2.1) (fun q => q.out.2.2) sep
  let e : Fin (Nat.card Q) ≃ Q := (Finite.equivFin Q).symm
  refine ⟨Nat.card Q, fun j => (e j).out.1, fun j => (e j).out.2.1, le, fun j => (e j).out.2.2,
    fun i j h => e.injective (sep _ _ h), fun a => ⟨e.symm (Quotient.mk _ a), ?_⟩⟩
  change Nonempty (a.2.1.Equiv (e (e.symm (Quotient.mk _ a))).out.2.1)
  rw [e.apply_symm_apply]
  exact (isoSetoid G).symm (Quotient.mk_out (s := isoSetoid G) a)

omit [Fintype G] in
/-- After a choice of basis every representation is one on a coordinate space. -/
lemma coordinates {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsIrreducible ρ) : ∃ a : Coord G, Nonempty (ρ.Equiv a.2.1) := by
  let c := (finBasis ℂ V).equivFun
  let τ : Representation ℂ G (Fin (finrank ℂ V) → ℂ) :=
    { toFun := fun g => c.conj (ρ g)
      map_one' := by rw [map_one]; exact c.conj_id
      map_mul' := fun g h => by rw [map_mul]; exact c.conj_comp _ _ }
  let φ : ρ.Equiv τ := .mk c fun g => LinearMap.ext fun v => by
    change c (ρ g v) = c (ρ g (c.symm (c v)))
    rw [c.symm_apply_apply]
  exact ⟨⟨finrank ℂ V, τ, Shared.irreducible_of_equiv φ⟩, ⟨φ⟩⟩

section
variable {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}
  {W : Type w} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {σ : Representation ℂ G W}

omit [Fintype G] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- Part 2, the gluing: isomorphisms of the summands, matched by a bijection `β`, add up to an isomorphism. -/
lemma glue {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : ι → Subrepresentation ρ) (B : κ → Subrepresentation σ)
    (hA : DirectSum.IsInternal fun i => (A i).toSubmodule)
    (hB : DirectSum.IsInternal fun i => (B i).toSubmodule) (β : ι ≃ κ)
    (S : ∀ i, (A i).toRepresentation.Equiv (B (β i)).toRepresentation) : Nonempty (ρ.Equiv σ) := by
  have hB' : DirectSum.IsInternal fun i => (B (β i)).toSubmodule := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (hB.submodule_iSupIndep.comp β.injective) ?_
    rw [β.iSup_comp (g := fun k => (B k).toSubmodule)]
    exact hB.submodule_iSup_eq_top
  let a := LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i => (A i).toSubmodule) hA
  let b := LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i => (B (β i)).toSubmodule) hB'
  let m := DFinsupp.mapRange.linearEquiv fun i => (S i).toLinearEquiv
  let T : V ≃ₗ[ℂ] W := a.symm ≪≫ₗ m ≪≫ₗ b
  have value (i : ι) (u : (A i).toSubmodule) : T u = (S i u : W) := by
    have ha : a (DirectSum.lof ℂ ι (fun i => (A i).toSubmodule) i u) = u :=
      DirectSum.coeLinearMap_lof (fun i => (A i).toSubmodule) i u
    have hm : m (DirectSum.lof ℂ ι (fun i => (A i).toSubmodule) i u) =
        DirectSum.lof ℂ ι (fun i => (B (β i)).toSubmodule) i (S i u) :=
      DFinsupp.mapRange_single (hf := fun i => (S i).toLinearEquiv.map_zero)
    change b (m (a.symm u)) = _
    rw [← ha, a.symm_apply_apply, hm]
    exact DirectSum.coeLinearMap_lof (fun i => (B (β i)).toSubmodule) i _
  refine ⟨.mk T fun g => LinearMap.ext fun v => ?_⟩
  change T (ρ g v) = σ g (T v)
  have hv : v ∈ ⨆ i, (A i).toSubmodule := hA.submodule_iSup_eq_top ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem i x hx =>
    rw [value i ⟨x, hx⟩, value i ⟨ρ g x, (A i).apply_mem_toSubmodule g hx⟩]
    exact congrArg Subtype.val (IntertwiningMap.isIntertwining _ _ (S i).toIntertwiningMap g ⟨x, hx⟩)
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]

end

section
variable {V : Type v} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
  {k : ℕ} {U : Fin k → Subrepresentation ρ}
  {ι : Type*} {X : ι → Type*} [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)]
  {τ : ∀ j, Representation ℂ G (X j)}

omit [Fintype G] in
/-- Every summand is isomorphic to exactly one member of the list; the multiplicities count the fibres. -/
lemma fibres (sep : ∀ i j, Nonempty ((τ i).Equiv (τ j)) → i = j)
    (cover : ∀ i, ∃ j, Nonempty ((U i).toRepresentation.Equiv (τ j))) :
    ∃ a : Fin k → ι, (∀ i, Nonempty ((U i).toRepresentation.Equiv (τ (a i)))) ∧
      ∀ j, mult U (τ j) = Nat.card {i // a i = j} := by
  choose a ha using cover
  refine ⟨a, ha, fun j => Nat.card_congr (Equiv.subtypeEquivRight fun i => ⟨?_, ?_⟩)⟩
  · rintro ⟨e⟩
    obtain ⟨f⟩ := ha i
    exact sep _ _ ⟨f.symm.trans e⟩
  · rintro rfl
    exact ha i

variable [FiniteDimensional ℂ V] [∀ j, FiniteDimensional ℂ (X j)]

/-- Part 1, the remaining formulas. -/
lemma expansions [Fintype ι] (dec : Shared.IsDecomposition ρ U) (irr : ∀ j, IsIrreducible (τ j))
    (sep : ∀ i j, Nonempty ((τ i).Equiv (τ j)) → i = j)
    (cover : ∀ i, ∃ j, Nonempty ((U i).toRepresentation.Equiv (τ j))) :
    (∀ g, ρ.character g = ∑ j, (mult U (τ j) : ℂ) * (τ j).character g) ∧
    Shared.ip ρ.character ρ.character = ∑ j, (mult U (τ j) : ℂ) ^ 2 := by
  obtain ⟨a, ha, count⟩ := fibres sep cover
  have first (g : G) : ρ.character g = ∑ j, (mult U (τ j) : ℂ) * (τ j).character g := by
    rw [CharacterProperties.internal_sum ρ U dec.internal g, ← sum_fiberwise univ a]
    refine sum_congr rfl fun j _ => ?_
    have same (i) (hi : i ∈ univ.filter fun i => a i = j) :
        (U i).toRepresentation.character g = (τ j).character g := by
      obtain ⟨e⟩ := ha i
      rw [CharacterProperties.iso e, (mem_filter.mp hi).2]
    rw [sum_congr rfl same, sum_const, nsmul_eq_mul, count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨first, ?_⟩
  have e : Shared.ip ρ.character ρ.character =
      Shared.ip (fun g => ∑ j, (mult U (τ j) : ℂ) * (τ j).character g) ρ.character :=
    congrArg (Shared.ip · ρ.character) (funext first)
  rw [e, Shared.ip_smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Shared.ip_conj, ← mult_eq dec (τ j) (irr j), Complex.conj_natCast, sq]
end

section
variable {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}

/-- Part 2: a representation is determined by its character. -/
lemma equal_characters {W : Type w} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {σ : Representation ℂ G W} (h : ρ.character = σ.character) : Nonempty (ρ.Equiv σ) := by
  have ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  obtain ⟨k, A, dA⟩ := CompleteReducibility.complete_reducibility ne ρ
  obtain ⟨l, B, dB⟩ := CompleteReducibility.complete_reducibility ne σ
  obtain ⟨r, d, τ, -, irr, sep, all⟩ := list_exists (G := G)
  obtain ⟨a, ha, ca⟩ := fibres (U := A) sep fun i => by
    obtain ⟨x, ⟨e⟩⟩ := coordinates _ (dA.irreducible i)
    exact (all x).imp fun j ⟨f⟩ => ⟨e.trans f⟩
  obtain ⟨b, hb, cb⟩ := fibres (U := B) sep fun i => by
    obtain ⟨x, ⟨e⟩⟩ := coordinates _ (dB.irreducible i)
    exact (all x).imp fun j ⟨f⟩ => ⟨e.trans f⟩
  have eq (j) : Nat.card {i // a i = j} = Nat.card {i // b i = j} := by
    have : (mult A (τ j) : ℂ) = mult B (τ j) := by
      rw [mult_eq dA _ (irr j), mult_eq dB _ (irr j), h]
    rw [← ca, ← cb]
    exact_mod_cast this
  let β : Fin k ≃ Fin l := Equiv.ofFiberEquiv fun j => (Finite.card_eq.mp (eq j)).some
  have hβ (i) : b (β i) = a i := Equiv.ofFiberEquiv_map _ i
  refine glue A B dA.internal dB.internal β fun i => Classical.choice ?_
  obtain ⟨e⟩ := ha i
  obtain ⟨f⟩ := hb (β i)
  rw [hβ] at f
  exact ⟨e.trans f.symm⟩

/-- Part 3: the test for irreducibility. -/
lemma test : IsIrreducible ρ ↔ Shared.ip ρ.character ρ.character = 1 := by
  refine ⟨fun h => by rw [orth ρ ρ h h, ite_eq_left ⟨.refl _⟩], fun h => ?_⟩
  have ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  obtain ⟨k, A, dA⟩ := CompleteReducibility.complete_reducibility ne ρ
  obtain ⟨r, d, τ, -, irr, sep, all⟩ := list_exists (G := G)
  have cover (i) : ∃ j, Nonempty ((A i).toRepresentation.Equiv (τ j)) := by
    obtain ⟨x, ⟨e⟩⟩ := coordinates _ (dA.irreducible i)
    exact (all x).imp fun j ⟨f⟩ => ⟨e.trans f⟩
  obtain ⟨a, -, ca⟩ := fibres sep cover
  have squares : ∑ j, mult A (τ j) ^ 2 = 1 := by
    have := (expansions dA irr sep cover).2.symm.trans h
    exact_mod_cast this
  have total : ∑ j, mult A (τ j) = k := by
    simp_rw [ca, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← card_eq_sum_card_fiberwise (f := a) (s := univ) (t := univ) (by simp), card_univ,
      Fintype.card_fin]
  have le : k ≤ 1 := by
    rw [← total, ← squares]
    exact sum_le_sum fun j _ => Nat.le_self_pow two_ne_zero _
  have pos : k ≠ 0 := by
    rintro rfl
    have zero (j) : mult A (τ j) = 0 := by simp [mult]
    simp [zero] at squares
  obtain rfl : k = 1 := by omega
  have top : (A 0).toSubmodule = ⊤ := by
    rw [← dA.internal.submodule_iSup_eq_top]
    simp
  have := dA.irreducible 0
  exact Shared.irreducible_of_equiv (ρ := (A 0).toRepresentation)
    (.mk (LinearEquiv.ofTop _ top) fun g => LinearMap.ext fun v => rfl)

/-- Certifies `grp.extensions.character-determines-representation.proof-multiplicities-are-inner-products`.
`mult U τ` is the number of summands `U i` isomorphic to `τ`. The clauses are: part 1 (the multiplicity is an
inner product; it is the same for every decomposition; the two formulas for a list of representatives, which
only has to contain the types of the summands), part 2, part 3, part 4 (independence, the bound by the number
of conjugacy classes, and the existence of a complete list). -/
theorem character_determines :
    (∀ {k : ℕ} {U : Fin k → Subrepresentation ρ}, Shared.IsDecomposition ρ U →
      (∀ (X : Type w) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] (τ : Representation ℂ G X),
        IsIrreducible τ → (mult U τ : ℂ) = Shared.ip ρ.character τ.character ∧
          ∀ {l : ℕ} {U' : Fin l → Subrepresentation ρ}, Shared.IsDecomposition ρ U' →
            mult U' τ = mult U τ) ∧
      ∀ {r : ℕ} (X : Fin r → Type w) [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)]
        [∀ j, FiniteDimensional ℂ (X j)] (τ : ∀ j, Representation ℂ G (X j)),
        (∀ j, IsIrreducible (τ j)) → (∀ i j, Nonempty ((τ i).Equiv (τ j)) → i = j) →
        (∀ i, ∃ j, Nonempty ((U i).toRepresentation.Equiv (τ j))) →
        (∀ g, ρ.character g = ∑ j, (mult U (τ j) : ℂ) * (τ j).character g) ∧
        Shared.ip ρ.character ρ.character = ∑ j, (mult U (τ j) : ℂ) ^ 2) ∧
    (∀ (W : Type w) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (σ : Representation ℂ G W),
      Nonempty (ρ.Equiv σ) ↔ ρ.character = σ.character) ∧
    (IsIrreducible ρ ↔ Shared.ip ρ.character ρ.character = 1) ∧
    ((∀ (ι : Type w) (X : ι → Type w) [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)]
        [∀ j, FiniteDimensional ℂ (X j)] (τ : ∀ j, Representation ℂ G (X j)),
        (∀ j, IsIrreducible (τ j)) → (∀ i j, Nonempty ((τ i).Equiv (τ j)) → i = j) →
        (∀ j g h, (τ j).character (h * g * h⁻¹) = (τ j).character g) ∧
        LinearIndependent ℂ (fun j => (τ j).character) ∧
        Finite ι ∧ Nat.card ι ≤ Nat.card (ConjClasses G)) ∧
      ∃ (r : ℕ) (d : Fin r → ℕ) (τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)),
        r ≤ Nat.card (ConjClasses G) ∧ (∀ j, IsIrreducible (τ j)) ∧
        (∀ i j, Nonempty ((τ i).Equiv (τ j)) → i = j) ∧
        ∀ (W : Type w) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (σ : Representation ℂ G W),
          IsIrreducible σ → ∃ j, Nonempty (σ.Equiv (τ j))) := by
  refine ⟨fun {k U} dec => ⟨fun X _ _ _ τ hτ => ⟨mult_eq dec τ hτ, fun {l U'} dec' => ?_⟩,
      fun X _ _ _ τ irr sep cover => expansions dec irr sep cover⟩,
    fun W _ _ _ σ => ⟨fun ⟨e⟩ => CharacterProperties.iso e, equal_characters⟩, test,
    fun ι X _ _ _ τ irr sep => ⟨fun j => CharacterProperties.class_function (τ j),
      independent τ irr sep, count τ irr sep⟩, ?_⟩
  · have : (mult U' τ : ℂ) = mult U τ := (mult_eq dec' τ hτ).trans (mult_eq dec τ hτ).symm
    exact_mod_cast this
  · obtain ⟨r, d, τ, le, irr, sep, all⟩ := list_exists (G := G)
    refine ⟨r, d, τ, le, irr, sep, fun W _ _ _ σ hσ => ?_⟩
    obtain ⟨x, ⟨e⟩⟩ := coordinates σ hσ
    exact (all x).imp fun j ⟨f⟩ => ⟨e.trans f⟩

end

end Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterDetermines
