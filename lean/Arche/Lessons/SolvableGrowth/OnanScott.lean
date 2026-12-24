import Arche.Lessons.SolvableGrowth.OnanScottDescriptions

/-!
Step 3 of the proof of `grp.permutation-groups.onan-scott`, and the theorem. The other steps are in
the files `OnanScottNormal` (1, 2 and 4), `OnanScottDiagonal` (the first half of 6),
`OnanScottFactors` (5) and `OnanScottDescriptions` (6 and 7).
-/

noncomputable section

namespace Arche.Lessons.SolvableGrowth.OnanScott

open MulAction Subgroup OnanScottNormal OnanScottFactors OnanScottDescriptions
open Arche.Lessons.PermutationGroups.SharedB (Regular)

universe u v
variable {G : Type u} {X : Type v} [Group G] [MulAction G X]

/-- The socle is a minimal normal subgroup, and it is the only one. -/
def OneMinimal (G : Type u) [Group G] : Prop :=
  (socle G).IsMinimalNormal ∧ ∀ M : Subgroup G, M.IsMinimalNormal → M = socle G

/-- `M₁` and `M₂` are different, they are the minimal normal subgroups, and both are regular. -/
def TwoMinimal (X : Type v) [MulAction G X] (M₁ M₂ : Subgroup G) : Prop :=
  M₁ ≠ M₂ ∧ M₁.IsMinimalNormal ∧ M₂.IsMinimalNormal ∧
    (∀ M : Subgroup G, M.IsMinimalNormal → M = M₁ ∨ M = M₂) ∧ Regular M₁ X ∧ Regular M₂ X

/-- Case 2: `N` is simple. -/
def AlmostSimpleType (k : ℕ) : Prop := k = 1

/-- Case 3: `N_x = 1` and there are at least two factors. -/
def RegularType {T : Type u} [Group T] {N : Subgroup G} {k : ℕ} (_e : (Fin k → T) ≃* N) (x : X) :
    Prop :=
  2 ≤ k ∧ N ⊓ stabilizer G x = ⊥ ∧ Nat.card X = Nat.card T ^ k

/-- Exactly one of four statements holds. -/
def ExactlyOne (a b c d : Prop) : Prop :=
  (a ∧ ¬ b ∧ ¬ c ∧ ¬ d) ∨ (¬ a ∧ b ∧ ¬ c ∧ ¬ d) ∨ (¬ a ∧ ¬ b ∧ c ∧ ¬ d) ∨ (¬ a ∧ ¬ b ∧ ¬ c ∧ d)

section Step3

variable [FaithfulSMul G X] [IsPreprimitive G X]

/-- Step 3, the number of minimal normal subgroups, if they are not abelian. -/
lemma one_or_two [Finite G] [Nontrivial G] :
    OneMinimal G ∨ ∃ M₁ M₂ : Subgroup G, TwoMinimal X M₁ M₂ := by
  obtain ⟨M₁, h1, -⟩ := exists_isMinimalNormal_le (M := (⊤ : Subgroup G)) top_ne_bot
  by_cases hall : ∀ M : Subgroup G, M.IsMinimalNormal → M = M₁
  · left
    have := h1.socle_eq_of_forall_eq hall
    exact ⟨this ▸ h1, this ▸ hall⟩
  right
  push Not at hall
  obtain ⟨M₂, h2, hne⟩ := hall
  have := h1.normal
  have := h2.normal
  have t1 : Trans X M₁ := step1 M₁ h1.ne_bot
  have t2 : Trans X M₂ := step1 M₂ h2.ne_bot
  -- they commute, so both act without fixed points
  have comm {A B : Subgroup G} (hA : A.IsMinimalNormal) (hB : B.IsMinimalNormal) (h : A ≠ B) :
      ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := fun a ha b hb => hA.commute_of_ne hB h ha hb
  have r1 : Regular M₁ X := regular_of t1 fun m hm y hy =>
    remark t2 (fun n hn => comm h2 h1 hne n hn m hm) hy
  have r2 : Regular M₂ X := regular_of t2 fun m hm y hy =>
    remark t1 (fun n hn => comm h1 h2 (Ne.symm hne) n hn m hm) hy
  -- `C_G(M₁) = M₂`
  have hC : ∀ c, (∀ m ∈ M₁, m * c = c * m) → c ∈ M₂ := by
    intro c hc
    obtain ⟨y⟩ : Nonempty X := by
      by_contra hX
      rw [not_nonempty_iff] at hX
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      exact hg (FaithfulSMul.eq_of_smul_eq_smul (α := X) fun y => isEmptyElim y)
    obtain ⟨n, hn, h⟩ := t2 y (c • y)
    have : n⁻¹ * c = 1 := by
      refine remark t1 (y := y) (fun m hm => ?_) (by rw [mul_smul, ← h, inv_smul_smul])
      have h3 := comm h1 h2 (Ne.symm hne) m hm n⁻¹ (inv_mem hn)
      rw [← mul_assoc, h3, mul_assoc, hc m hm, mul_assoc]
    rw [← inv_mul_eq_one.1 this]; exact hn
  refine ⟨M₁, M₂, Ne.symm hne, h1, h2, fun M hM => ?_, r1, r2⟩
  by_contra! h
  have hle : M ≤ M₂ := fun c hc => hC c fun m hm => comm h1 hM (Ne.symm h.1) m hm c hc
  exact (h2.eq_bot_or_eq hM.normal hle).elim hM.ne_bot h.2

omit [FaithfulSMul G X] [IsPreprimitive G X] in
/-- Step 3: `μ : M₁ → M₂` with `μ(a) x = a⁻¹ x` is an isomorphism. -/
lemma exists_mu {M₁ M₂ : Subgroup G} (h1 : M₁.IsMinimalNormal) (h2 : M₂.IsMinimalNormal)
    (hne : M₁ ≠ M₂) (r1 : Regular M₁ X) (r2 : Regular M₂ X) (x : X) : Nonempty (M₁ ≃* M₂) := by
  choose μ hμ hμu using fun a : M₁ => r2 x ((a : G)⁻¹ • x)
  replace hμ : ∀ a : M₁, (μ a : G) • x = (a : G)⁻¹ • x := hμ
  have hmul (a b : M₁) : μ (a * b) = μ a * μ b := by
    refine (hμu (a * b) _ ?_).symm
    change ((μ a : G) * μ b) • x = ((a : G) * b)⁻¹ • x
    have hc : (μ a : G) * (b : G)⁻¹ = (b : G)⁻¹ * μ a :=
      (h1.commute_of_ne h2 hne (inv_mem b.2) (μ a).2).eq.symm
    rw [mul_smul, hμ, smul_smul, hc, mul_smul, hμ, smul_smul, mul_inv_rev]
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' μ hmul) ⟨fun a b hab => ?_, fun n => ?_⟩⟩
  · have hab' : μ a = μ b := hab
    have h3 : (a : G)⁻¹ • x = (b : G)⁻¹ • x := by rw [← hμ, ← hμ, hab']
    exact inv_injective ((r1 x ((b : G)⁻¹ • x)).unique (y₁ := a⁻¹) (y₂ := b⁻¹) h3 rfl)
  · obtain ⟨a, ha, h⟩ := OnanScottNormal.Regular.trans r1 x ((n : G) • x)
    refine ⟨⟨a, ha⟩⁻¹, (hμu _ n ?_).symm⟩
    change (n : G) • x = (a⁻¹)⁻¹ • x
    rw [inv_inv, h]

/-- Step 3: the socle is a power of a nonabelian simple group. -/
lemma exists_decomposition [Finite G] [Nontrivial G] (x : X)
    (hna : ∀ M : Subgroup G, M.IsMinimalNormal → ¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a) :
    ∃ (k : ℕ) (T : Type u) (_ : Group T), 1 ≤ k ∧ IsSimpleGroup T ∧ ¬ IsMulCommutative T ∧
      Nonempty ((Fin k → T) ≃* socle G) := by
  -- each minimal normal subgroup is a power of a nonabelian simple group
  have power (M : Subgroup G) (hM : M.IsMinimalNormal) : ∃ (k : ℕ) (T : Type u) (_ : Group T),
      1 ≤ k ∧ IsSimpleGroup T ∧ ¬ IsMulCommutative T ∧ Nonempty ((Fin k → T) ≃* M) := by
    obtain ⟨S, -, hS, k, ⟨e⟩⟩ := hM.exists_mulEquiv_pi
    have hcomm : ¬ ∀ f f' : Fin k → S, f * f' = f' * f := fun h => hna M hM fun a ha b hb => by
      have := e.injective (a₁ := ⟨a, ha⟩ * ⟨b, hb⟩) (a₂ := ⟨b, hb⟩ * ⟨a, ha⟩) (by
        rw [map_mul, map_mul, h])
      exact congrArg Subtype.val this
    refine ⟨k, S, inferInstance, ?_, hS, fun h => hcomm fun f f' => ?_, ⟨e.symm⟩⟩
    · by_contra hk
      obtain rfl : k = 0 := by omega
      exact hcomm fun f f' => Subsingleton.elim _ _
    · exact funext fun i => h.is_comm.comm _ _
  rcases one_or_two (G := G) (X := X) with h | ⟨M₁, M₂, hne, h1, h2, hall, r1, r2⟩
  · exact power _ h.1
  have hsoc : socle G = M₁ ⊔ M₂ := h1.socle_eq_sup_of_forall_eq_or_eq h2 hall
  obtain ⟨k, T, _, hk, hT, hTc, ⟨e₁⟩⟩ := power M₁ h1
  obtain ⟨μ⟩ := exists_mu h1 h2 hne r1 r2 x
  let e₂ := e₁.trans μ
  have := h1.normal
  refine ⟨k + k, T, inferInstance, by omega, hT, hTc, ?_⟩
  rw [hsoc]
  -- `N = M₁ × M₂`
  have hc (a : M₁) (b : M₂) : (a : G) * b = b * a := (h1.commute_of_ne h2 hne a.2 b.2).eq
  let H : (Fin (k + k) → T) →* (M₁ ⊔ M₂ : Subgroup G) := MonoidHom.mk'
    (fun f => ⟨e₁ (fun i => f (Fin.castAdd k i)) * e₂ (fun i => f (Fin.natAdd k i)),
      mul_mem (Subgroup.mem_sup_left (e₁ _).2) (Subgroup.mem_sup_right (e₂ _).2)⟩) (by
      intro f f'
      refine Subtype.ext ?_
      change (e₁ ((fun i => f (Fin.castAdd k i)) * fun i => f' (Fin.castAdd k i)) : G)
        * e₂ ((fun i => f (Fin.natAdd k i)) * fun i => f' (Fin.natAdd k i)) = _
      rw [map_mul, map_mul]
      change _ = (e₁ (fun i => f (Fin.castAdd k i)) : G) * e₂ (fun i => f (Fin.natAdd k i))
        * (e₁ (fun i => f' (Fin.castAdd k i)) * e₂ (fun i => f' (Fin.natAdd k i)))
      have := hc (e₁ fun i => f' (Fin.castAdd k i)) (e₂ fun i => f (Fin.natAdd k i))
      rw [Subgroup.coe_mul, Subgroup.coe_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (e₂ _ : G) (e₁ _ : G), ← this, mul_assoc])
  refine ⟨MulEquiv.ofBijective H ⟨(injective_iff_map_eq_one H).2 fun f hf => ?_, ?_⟩⟩
  · have h3 : (e₁ (fun i => f (Fin.castAdd k i)) : G) * e₂ (fun i => f (Fin.natAdd k i)) = 1 :=
      congrArg Subtype.val hf
    have h4 : (e₁ (fun i => f (Fin.castAdd k i)) : G) = 1 := by
      refine disjoint_def.1 (h1.disjoint_of_ne h2 hne) (e₁ _).2 ?_
      rw [eq_inv_of_mul_eq_one_left h3]; exact inv_mem (e₂ _).2
    rw [h4, one_mul] at h3
    have h5 : (fun i => f (Fin.castAdd k i)) = 1 :=
      e₁.injective (Subtype.ext (by rw [h4, map_one]; rfl))
    have h6 : (fun i => f (Fin.natAdd k i)) = 1 :=
      e₂.injective (Subtype.ext (by rw [h3, map_one]; rfl))
    exact funext fun i => Fin.addCases (fun i => congrFun h5 i) (fun i => congrFun h6 i) i
  · rintro ⟨n, hn⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_left.1 hn
    obtain ⟨f, hf⟩ := e₁.surjective ⟨a, ha⟩
    obtain ⟨f', hf'⟩ := e₂.surjective ⟨b, hb⟩
    refine ⟨Fin.append f f', Subtype.ext ?_⟩
    change (e₁ (fun i => Fin.append f f' (Fin.castAdd k i)) : G)
      * e₂ (fun i => Fin.append f f' (Fin.natAdd k i)) = a * b
    simp only [Fin.append_left, Fin.append_right]
    rw [hf, hf']

omit [FaithfulSMul G X] [IsPreprimitive G X] [MulAction G X] in
/-- Step 3: `C_G(N) = 1`. -/
lemma centralizer_socle [Finite G]
    (hna : ∀ M : Subgroup G, M.IsMinimalNormal → ¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a) :
    centralizer (socle G : Set G) = ⊥ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := exists_isMinimalNormal_le h
  exact hna M hM fun a ha b hb => mem_centralizer_iff.1 (hle hb) a (le_socle hM ha)

end Step3

section Cases

variable {T : Type u} [Group T] [IsSimpleGroup T] {k : ℕ}

omit [IsSimpleGroup T] in
lemma stab_eq_bot_iff {N : Subgroup G} (e : (Fin k → T) ≃* N) (x : X) :
    stab e x = ⊥ ↔ N ⊓ stabilizer G x = ⊥ := by
  rw [eq_bot_iff_forall, eq_bot_iff_forall]
  constructor
  · rintro h n ⟨hn, hx⟩
    obtain ⟨f, hf⟩ := e.surjective ⟨n, hn⟩
    have h1 := h f (by change (e f : G) • x = x; rw [hf]; exact hx)
    rw [h1, map_one] at hf
    exact (congrArg Subtype.val hf).symm
  · intro h f hf
    have h1 := h (e f) ⟨(e f).2, hf⟩
    exact e.injective (Subtype.ext (by rw [h1, map_one]; rfl))

/-- With two minimal normal subgroups there are at least two factors. -/
lemma two_le_of_two {M₁ M₂ : Subgroup G} (hT : ¬ IsMulCommutative T)
    (h : TwoMinimal X M₁ M₂) (e : (Fin k → T) ≃* socle G) : 2 ≤ k := by
  obtain ⟨hne, h1, h2, hall, -, -⟩ := h
  have hsoc : socle G = M₁ ⊔ M₂ := h1.socle_eq_sup_of_forall_eq_or_eq h2 hall
  obtain ⟨A, hA, hB⟩ := two_split hT e h1 h2 hne hsoc
  have pos (C : Finset (Fin k)) (M : Subgroup G) (hM : M.IsMinimalNormal)
      (hC : ∀ f, (e f : G) ∈ M ↔ OnanScottDiagonal.Supp C f) : 0 < C.card := by
    rw [Finset.card_pos, ← Finset.ne_empty_iff_nonempty]
    rintro rfl
    refine hM.ne_bot ((eq_bot_iff_forall M).2 fun m hm => ?_)
    obtain ⟨f, hf⟩ := e.surjective ⟨m, le_socle hM hm⟩
    have h3 : f = 1 := funext fun i => (hC f).1 (by rw [hf]; exact hm) i (Finset.notMem_empty i)
    rw [h3, map_one] at hf
    exact (congrArg Subtype.val hf).symm
  have p1 := pos A M₁ h1 hA
  have p2 := pos Aᶜ M₂ h2 hB
  have := Finset.card_add_card_compl A
  rw [Fintype.card_fin] at this
  omega

variable [FaithfulSMul G X] [IsPreprimitive G X] [Finite X] [Nontrivial X] [Finite T]

omit [FaithfulSMul G X] in
/-- Two minimal normal subgroups: case 4 with `l = 2`. -/
lemma diagonal_of_two {M₁ M₂ : Subgroup G} (hT : ¬ IsMulCommutative T)
    (h : TwoMinimal X M₁ M₂) (e : (Fin k → T) ≃* socle G) (htr : Trans X (socle G)) (x : X) :
    DiagonalType e x 2 := by
  have hk := two_le_of_two hT h e
  obtain ⟨hne, h1, h2, hall, r1, r2⟩ := h
  have hsoc : socle G = M₁ ⊔ M₂ := h1.socle_eq_sup_of_forall_eq_or_eq h2 hall
  have hp := (step5 hT e x).resolve_right (two_not_product hT e x h1 h2 hne hsoc r1 r2)
  exact step6_two hT e x hk htr hp h1 h2 hne hsoc r1 r2

/-- Step 5: exactly one of the cases 2 to 5 holds. -/
lemma cases [Finite G] [Nontrivial G] (hT : ¬ IsMulCommutative T) (e : (Fin k → T) ≃* socle G)
    (htr : Trans X (socle G)) (x : X) (hk : 1 ≤ k) :
    ExactlyOne (AlmostSimpleType k) (RegularType e x) (∃ l, DiagonalType e x l)
      (ProductType G e x) := by
  rcases hk.eq_or_lt with rfl | hk2
  · -- one factor
    exact Or.inl ⟨rfl, fun h => absurd h.1 (by omega), fun ⟨_, h⟩ => absurd h.1 (by omega),
      fun h => absurd h.1 (by omega)⟩
  have hk1 : ¬ AlmostSimpleType k := fun h => by unfold AlmostSimpleType at h; omega
  let i₀ : Fin k := ⟨0, by omega⟩
  -- the three conditions exclude each other
  have regR (h : RegularType e x) (i : Fin k) : proj e x i = ⊥ := by
    have h1 := (stab_eq_bot_iff e x).2 h.2.1
    unfold proj
    rw [h1, Subgroup.map_bot]
  have hTn : (⊥ : Subgroup T) ≠ ⊤ := bot_ne_top
  rcases step5 hT e x with hp | hP
  · -- all projections are the full factors
    refine Or.inr (Or.inr (Or.inl ⟨hk1, fun h => hTn (by rw [← regR h i₀, hp]), ?_,
      fun h => (h.2.1 i₀).2 (hp i₀)⟩))
    rcases one_or_two (G := G) (X := X) with h | ⟨M₁, M₂, h⟩
    · exact step6_one hT e x hk2 h.1 htr hp
    · exact ⟨2, diagonal_of_two hT h e htr x⟩
  -- `N_x` is the product of its projections; then `N` is the only minimal normal subgroup
  have hone : OneMinimal G := by
    rcases one_or_two (G := G) (X := X) with h | ⟨M₁, M₂, hne, h1, h2, hall, r1, r2⟩
    · exact h
    · exact absurd hP (two_not_product hT e x h1 h2 hne
        (h1.socle_eq_sup_of_forall_eq_or_eq h2 hall) r1 r2)
  -- `G_x` permutes the factors transitively, so the `R_i` are of the same kind
  have trans (i j : Fin k) : ∃ b : MulAut T, ∀ t, b t ∈ proj e x j ↔ t ∈ proj e x i := by
    obtain ⟨g, hg, σ, a, h, rfl⟩ := transitive_factors_stab hT e hone.1 htr x i j
    exact ⟨a (σ i), fun t => by rw [h.mem_proj hg, Equiv.symm_apply_apply]⟩
  have tbot (i j : Fin k) (h : proj e x i = ⊥) : proj e x j = ⊥ := by
    obtain ⟨b, hb⟩ := trans i j
    refine (eq_bot_iff_forall _).2 fun t ht => ?_
    have h1 : b.symm t ∈ proj e x i := (hb _).1 (by rwa [MulEquiv.apply_symm_apply])
    rw [h, mem_bot] at h1
    rw [← b.apply_symm_apply t, h1, map_one]
  have ttop (i j : Fin k) (h : proj e x i = ⊤) : proj e x j = ⊤ := by
    obtain ⟨b, hb⟩ := trans i j
    refine eq_top_iff.2 fun t _ => ?_
    rw [← b.apply_symm_apply t, hb, h]; trivial
  -- not all of them are the full factors, because `N_x ≠ N`
  have hnt (i : Fin k) : proj e x i ≠ ⊤ := by
    intro h
    have h1 : stab e x = ⊤ := eq_top_iff.2 fun f _ => (hP f).2 fun j => by
      rw [ttop i j h]; trivial
    have h2 := card_mul e htr x
    rw [h1, Subgroup.card_top, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin k)] at h2
    have h3 : 0 < Nat.card T ^ Fintype.card (Fin k) := pow_pos Nat.card_pos _
    have h4 : 1 < Nat.card X := Finite.one_lt_card
    nlinarith
  have hnd : ¬ ∃ l, DiagonalType e x l := fun ⟨_, h⟩ => hnt i₀ (h.2.1 i₀)
  by_cases hbot : proj e x i₀ = ⊥
  · -- all are trivial: `N` is regular
    have h1 : stab e x = ⊥ := (eq_bot_iff_forall _).2 fun f hf => funext fun i => by
      have := (hP f).1 hf i
      rwa [tbot i₀ i hbot, mem_bot] at this
    have h2 := card_mul e htr x
    rw [h1, Subgroup.card_bot, mul_one, Fintype.card_fin] at h2
    exact Or.inr (Or.inl ⟨hk1, ⟨hk2, (stab_eq_bot_iff e x).1 h1, h2⟩, hnd,
      fun h => (h.2.1 i₀).1 hbot⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hk1, fun h => hbot (regR h i₀), hnd, hk2,
      fun i => ⟨fun h => hbot (tbot i i₀ h), hnt i⟩, hP, step7 hT e x hone.1 htr hP⟩))

end Cases

/-- grp.permutation-groups.onan-scott.proof, for a primitive group `G` of permutations of a finite
set `X` with at least two points and the socle `N`.

`N` is transitive, and either case 1 holds, and then `N` is the only minimal normal subgroup, or
case 1 does not hold and the following is true. The centraliser of `N` is trivial, so `G` is
isomorphic to a subgroup of `Aut N` that contains the inner automorphisms. `N` is isomorphic to a
power `T^k` of a nonabelian simple group, `k ≥ 1`. For each such isomorphism `e` exactly one of the
cases 2 to 5 holds. There is exactly one minimal normal subgroup, or there are exactly two, they are
regular, and case 4 holds with `l = 2`. -/
theorem onanScott [FaithfulSMul G X] [IsPreprimitive G X] [Finite X] [Nontrivial X] (x : X) :
    IsPretransitive (socle G) X ∧
    ((AffineType G x ∧ OneMinimal G) ∨
     (¬ AffineType G x ∧
      centralizer (socle G : Set G) = ⊥ ∧
      (∃ φ : G →* MulAut (socle G), Function.Injective φ ∧
        (∀ g n, (φ g n : G) = g * n * g⁻¹) ∧ (MulAut.conj (G := socle G)).range ≤ φ.range) ∧
      (∃ (k : ℕ) (T : Type u) (_ : Group T), 1 ≤ k ∧ IsSimpleGroup T ∧ ¬ IsMulCommutative T ∧
        Nonempty ((Fin k → T) ≃* socle G)) ∧
      (∀ (k : ℕ) (T : Type u) [Group T] [IsSimpleGroup T], ¬ IsMulCommutative T →
        ∀ e : (Fin k → T) ≃* socle G,
          ExactlyOne (AlmostSimpleType k) (RegularType e x) (∃ l, DiagonalType e x l)
            (ProductType G e x)) ∧
      (OneMinimal G ∨ ((∃ M₁ M₂ : Subgroup G, TwoMinimal X M₁ M₂) ∧
        ∀ (k : ℕ) (T : Type u) [Group T] [IsSimpleGroup T], ¬ IsMulCommutative T →
          ∀ e : (Fin k → T) ≃* socle G, DiagonalType e x 2)))) := by
  have hGf : Finite G := Finite.of_injective (toPermHom G X) toPerm_injective
  have hGn : Nontrivial G := by
    obtain ⟨y, z, hyz⟩ := exists_pair_ne X
    obtain ⟨g, hg⟩ := exists_smul_eq G y z
    exact ⟨g, 1, fun h => hyz (by rw [← hg, h, one_smul])⟩
  have hsocne : socle G ≠ ⊥ := fun h => not_subsingleton G (socle_eq_bot_iff.1 h)
  have htr : Trans X (socle G) := step1 _ hsocne
  refine ⟨⟨fun y z => by
    obtain ⟨n, hn, h⟩ := htr y z
    exact ⟨⟨n, hn⟩, h⟩⟩, ?_⟩
  by_cases hab : ∃ M : Subgroup G, M.IsMinimalNormal ∧ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a
  · -- step 2
    obtain ⟨M, hM, hc⟩ := hab
    have := hM.normal
    obtain ⟨h1, h2, h3⟩ := step2 x M hM.ne_bot hc
    exact Or.inl ⟨h1, h2, h3⟩
  push Not at hab
  have hna : ∀ M : Subgroup G, M.IsMinimalNormal → ¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a :=
    fun M hM h => by
      obtain ⟨a, ha, b, hb, h'⟩ := hab M hM
      exact h' (h a ha b hb)
  have hC := centralizer_socle hna
  -- an isomorphism `e` of `T^k` with `N` gives `k ≥ 1` and the finiteness of `T`
  have hk (k : ℕ) (T : Type u) [Group T] (e : (Fin k → T) ≃* socle G) : 1 ≤ k := by
    by_contra h
    obtain rfl : k = 0 := by omega
    refine hsocne ((eq_bot_iff_forall _).2 fun n hn => ?_)
    obtain ⟨f, hf⟩ := e.surjective ⟨n, hn⟩
    rw [Subsingleton.elim f 1, map_one] at hf
    exact (congrArg Subtype.val hf).symm
  have hfin (k : ℕ) (T : Type u) [Group T] (e : (Fin k → T) ≃* socle G) : Finite T :=
    Finite.of_injective (fun t : T => e (fun _ => t)) fun t t' h =>
      congrFun (e.injective h) ⟨0, hk k T e⟩
  refine Or.inr ⟨not_affine hna, hC, ?_, exists_decomposition x hna, ?_, ?_⟩
  · refine ⟨MulAut.conjNormal, (injective_iff_map_eq_one _).2 fun g hg => ?_,
      fun g n => MulAut.conjNormal_apply g n, ?_⟩
    · have : g ∈ centralizer (socle G : Set G) := mem_centralizer_iff.2 fun n hn => by
        have h1 := congrArg (fun θ : MulAut (socle G) => (θ ⟨n, hn⟩ : G)) hg
        change ((MulAut.conjNormal g : MulAut (socle G)) ⟨n, hn⟩ : G) = n at h1
        rw [MulAut.conjNormal_apply] at h1
        exact (mul_inv_eq_iff_eq_mul.1 h1).symm
      rwa [hC, mem_bot] at this
    · rintro _ ⟨n, rfl⟩
      exact ⟨n, MulEquiv.ext fun m => Subtype.ext (MulAut.conjNormal_apply (n : G) m)⟩
  · intro k T _ _ hT e
    have := hfin k T e
    exact cases hT e htr x (hk k T e)
  · rcases one_or_two (G := G) (X := X) with h | ⟨M₁, M₂, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨⟨M₁, M₂, h⟩, fun k T _ _ hT e => ?_⟩
      have := hfin k T e
      exact diagonal_of_two hT h e htr x

end Arche.Lessons.SolvableGrowth.OnanScott
