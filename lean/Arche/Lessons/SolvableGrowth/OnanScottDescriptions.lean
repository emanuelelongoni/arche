import Arche.Lessons.SolvableGrowth.OnanScottFactors

/-!
The descriptions of the diagonal type (step 6) and of the product type (step 7) in the proof of
`grp.permutation-groups.onan-scott`.
-/

noncomputable section

namespace Arche.Lessons.SolvableGrowth.OnanScottDescriptions

open MulAction Subgroup OnanScottNormal OnanScottDiagonal OnanScottFactors
open Arche.Lessons.PermutationGroups.SharedB (Regular Wreath Choices)

universe u v w
variable {G : Type u} {X : Type v} [Group G] [MulAction G X]
variable {T : Type w} [Group T] {N : Subgroup G} {k : ℕ}

/-- Case 4 with parts of `l` elements. The parts are the fibres of `part`, and `N_x` consists of the
families `(α_i(t_J))_i`, where `J` is the part of `i`: it is the product of the groups `D_J`. -/
def DiagonalType (e : (Fin k → T) ≃* N) (x : X) (l : ℕ) : Prop :=
  2 ≤ k ∧ (∀ i, proj e x i = ⊤) ∧ 2 ≤ l ∧
    ∃ (m : ℕ) (part : Fin k → Fin m) (α : Fin k → MulAut T),
      (∀ J, Nat.card {i // part i = J} = l) ∧
      (∀ f, f ∈ stab e x ↔ ∃ t : Fin m → T, ∀ i, f i = α i (t (part i))) ∧
      Nat.card X = Nat.card T ^ (m * (l - 1))

/-- Case 5. The group `N_x` is the product of the `R_i`, and for `Y = T/R_i` the set `X` is
identified with `Y^k` such that each element of `G` acts as an element of `Sym(Y)^k ⋊ S_k` in the
product action. -/
def ProductType (G : Type u) {X : Type v} [Group G] [MulAction G X] {N : Subgroup G}
    (e : (Fin k → T) ≃* N) (x : X) : Prop :=
  2 ≤ k ∧ (∀ i, proj e x i ≠ ⊥ ∧ proj e x i ≠ ⊤) ∧
    (∀ f, f ∈ stab e x ↔ ∀ i, f i ∈ proj e x i) ∧
    ∀ i₀, (∃ φ : X ≃ Choices (Fin k) (T ⧸ proj e x i₀), ∀ g : G,
        ∃ w : Wreath (Equiv.Perm (T ⧸ proj e x i₀)) (Equiv.Perm (Fin k)) (Fin k),
          ∀ y, φ (g • y) = w • φ y) ∧
      Nat.card X = Nat.card (T ⧸ proj e x i₀) ^ k

/-! ### Step 6 -/

/-- `N_x` as a product of diagonal groups, with the parts numbered. -/
def Parts (e : (Fin k → T) ≃* N) (x : X) (m : ℕ) (part : Fin k → Fin m) (α : Fin k → MulAut T) :
    Prop :=
  Function.Surjective part ∧ ∀ f, f ∈ stab e x ↔ ∃ t : Fin m → T, ∀ i, f i = α i (t (part i))

lemma exists_parts [IsSimpleGroup T] (hT : ¬ IsMulCommutative T) (e : (Fin k → T) ≃* N) (x : X)
    (h : ∀ i, proj e x i = ⊤) : ∃ m part α, Parts e x m part α := by
  classical
  obtain ⟨c, α, hc⟩ := parts (center_trivial hT) (stab e x) fun i t => by
    have : t ∈ proj e x i := h i ▸ mem_top t
    exact this
  let r := Fintype.equivFin (Set.range c)
  refine ⟨_, fun i => r ⟨c i, Set.mem_range_self i⟩, α, fun J => ?_, fun f => (hc f).trans ⟨?_, ?_⟩⟩
  · obtain ⟨⟨_, i, rfl⟩, h⟩ := r.surjective J
    exact ⟨i, h⟩
  · rintro ⟨t, ht⟩
    refine ⟨fun J => t (r.symm J), fun i => ?_⟩
    change f i = α i (t (r.symm (r ⟨c i, Set.mem_range_self i⟩) : Set.range c))
    rw [Equiv.symm_apply_apply]; exact ht i
  · rintro ⟨t, ht⟩
    exact ⟨fun j => if h : j ∈ Set.range c then t (r ⟨j, h⟩) else 1, fun i => by
      refine (ht i).trans ?_
      change _ = α i (if h : c i ∈ Set.range c then t (r ⟨c i, h⟩) else 1)
      rw [dite_eq_left (Set.mem_range_self i)]⟩

variable {e : (Fin k → T) ≃* N} {x : X} {m : ℕ} {part : Fin k → Fin m} {α : Fin k → MulAut T}

lemma Parts.card (h : Parts e x m part α) : Nat.card (stab e x) = Nat.card T ^ m := by
  have h1 : Nat.card (Fin m → T) = Nat.card (stab e x) := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun t => (⟨fun i => α i (t (part i)), (h.2 _).2 ⟨t, fun _ => rfl⟩⟩ : stab e x)) ⟨?_, ?_⟩)
    · intro t t' htt
      funext J
      obtain ⟨i, rfl⟩ := h.1 J
      exact (α i).injective (congrFun (congrArg Subtype.val htt) i)
    · rintro ⟨f, hf⟩
      obtain ⟨t, ht⟩ := (h.2 f).1 hf
      exact ⟨t, Subtype.ext (funext fun i => (ht i).symm)⟩
  rw [← h1, Nat.card_fun, Nat.card_fin]

/-- The parts are determined by `N_x`. -/
lemma Parts.same_iff [Nontrivial T] (h : Parts e x m part α) (i j : Fin k) :
    part i = part j ↔ ∀ f ∈ stab e x, f i = 1 → f j = 1 := by
  constructor
  · intro hij f hf h1
    obtain ⟨t, ht⟩ := (h.2 f).1 hf
    rw [ht i, map_eq_one_iff _ (α i).injective] at h1
    rw [ht j, ← hij, h1, map_one]
  · intro hf
    by_contra hij
    obtain ⟨u, hu⟩ := exists_ne (1 : T)
    have h1 := hf (fun i => α i (Function.update (1 : Fin m → T) (part j) u (part i)))
      ((h.2 _).2 ⟨_, fun _ => rfl⟩) (by rw [Function.update_of_ne hij]; exact map_one _)
    rw [Function.update_self, map_eq_one_iff _ (α j).injective] at h1
    exact hu h1

/-- So `G_x` permutes the parts. -/
lemma Parts.permute [Nontrivial T] (h : Parts e x m part α) {g : G} (hg : g ∈ stabilizer G x)
    {σ a} (hσ : Acts e g σ a) (i j : Fin k) : part (σ i) = part (σ j) ↔ part i = part j := by
  rw [h.same_iff, h.same_iff]
  constructor
  · intro h1 f hf hi
    have := h1 _ ((hσ.mem_stab hg f).2 hf) (by simp [hi])
    simpa using this
  · intro h1 f hf hi
    have hf' : f = fun j => a j ((fun j => (a (σ j)).symm (f (σ j))) (σ.symm j)) := by
      funext j; simp
    rw [hf'] at hf
    have := h1 _ ((hσ.mem_stab hg (fun j => (a (σ j)).symm (f (σ j)))).1 hf) (by simp [hi])
    simpa using this

/-- If the parts have the same size `l`, case 4 holds. -/
lemma Parts.diagonal [Finite T] [Nontrivial T] [Nontrivial X] [Finite X] (h : Parts e x m part α)
    (hk : 2 ≤ k) (hp : ∀ i, proj e x i = ⊤) (htr : Trans X N) (l : ℕ)
    (hl : ∀ J, Nat.card {i // part i = J} = l) : DiagonalType e x l := by
  classical
  have hkl : k = m * l := by
    have h1 := Nat.card_congr (Equiv.sigmaFiberEquiv part)
    rw [Nat.card_sigma, Nat.card_fin] at h1
    simp only [hl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    exact h1.symm
  have hT1 : 1 < Nat.card T := Finite.one_lt_card
  have hX : 1 < Nat.card X := Finite.one_lt_card
  have hc := card_mul e htr x
  rw [h.card, Fintype.card_fin] at hc
  have hl2 : 2 ≤ l := by
    by_contra hlt
    -- otherwise `|N_x| ≥ |N|`
    have hle : k ≤ m := by rw [hkl]; nlinarith [Nat.zero_le m]
    have h1 := Nat.pow_le_pow_right hT1.le hle
    have h2 : 0 < Nat.card T ^ m := pow_pos (by omega) _
    nlinarith
  refine ⟨hk, hp, hl2, m, part, α, hl, h.2, ?_⟩
  have h2 : 0 < Nat.card T ^ m := pow_pos (by omega) _
  refine Nat.eq_of_mul_eq_mul_right h2 ?_
  rw [hc, ← pow_add, hkl]
  congr 1
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ l)
  rw [Nat.add_sub_cancel]; ring

/-- Step 6, if `N` is the only minimal normal subgroup. -/
lemma step6_one [Finite T] [IsSimpleGroup T] (hT : ¬ IsMulCommutative T) [Nontrivial X] [Finite X]
    (e : (Fin k → T) ≃* N) (x : X) (hk : 2 ≤ k) (hN : N.IsMinimalNormal) (htr : Trans X N)
    (hp : ∀ i, proj e x i = ⊤) : ∃ l, DiagonalType e x l := by
  obtain ⟨m, part, α, h⟩ := exists_parts hT e x hp
  refine ⟨Nat.card {i // part i = part ⟨0, by omega⟩}, h.diagonal hk hp htr _ fun J => ?_⟩
  obtain ⟨j, rfl⟩ := h.1 J
  obtain ⟨g, hg, σ, a, hσ, hj⟩ := transitive_factors_stab hT e hN htr x j ⟨0, by omega⟩
  refine Nat.card_congr (σ.subtypeEquiv fun i => ?_)
  rw [← hj, h.permute hg hσ]

/-- Step 6, if there are two minimal normal subgroups: then `l = 2`. -/
lemma step6_two [Finite T] [IsSimpleGroup T] (hT : ¬ IsMulCommutative T) [Nontrivial X] [Finite X]
    (e : (Fin k → T) ≃* N) (x : X) (hk : 2 ≤ k) (htr : Trans X N)
    (hp : ∀ i, proj e x i = ⊤) {M₁ M₂ : Subgroup G} (h1 : M₁.IsMinimalNormal)
    (h2 : M₂.IsMinimalNormal) (hne : M₁ ≠ M₂) (hN : N = M₁ ⊔ M₂) (r1 : Regular M₁ X)
    (r2 : Regular M₂ X) : DiagonalType e x 2 := by
  classical
  obtain ⟨m, part, α, h⟩ := exists_parts hT e x hp
  obtain ⟨A, hA, hB⟩ := two_split hT e h1 h2 hne hN
  have hT1 : 1 < Nat.card T := Finite.one_lt_card
  -- every part meets the complement of a set `C` with `N_x ∩ T_C = 1`
  have meets (C : Finset (Fin k)) (M : Subgroup G) (hM : ∀ f, (e f : G) ∈ M ↔ Supp C f)
      (r : Regular M X) (J : Fin m) : ∃ i, i ∉ C ∧ part i = J := by
    by_contra! hJ
    obtain ⟨u, hu⟩ := exists_ne (1 : T)
    let f : Fin k → T := fun i => α i (Function.update (1 : Fin m → T) J u (part i))
    have hf : f ∈ stab e x := (h.2 _).2 ⟨_, fun _ => rfl⟩
    have hfC : Supp C f := fun i hi => by
      simp only [f]; rw [Function.update_of_ne (hJ i hi)]; exact map_one _
    have h3 : (e f : G) = 1 := OnanScottNormal.Regular.eq_one r ((hM f).2 hfC) hf
    have h4 : f = 1 := e.injective (Subtype.ext (by rw [h3, map_one]; rfl))
    obtain ⟨i, hi⟩ := h.1 J
    have h5 : f i = 1 := by rw [h4]; rfl
    simp only [f] at h5
    rw [hi, Function.update_self, map_eq_one_iff _ (α i).injective] at h5
    exact hu h5
  -- the orders of `M₁` and `M₂`
  have order (C : Finset (Fin k)) (M : Subgroup G) (hM : ∀ f, (e f : G) ∈ M ↔ Supp C f)
      (hMN : M ≤ N) (r : Regular M X) : Nat.card X = Nat.card T ^ C.card := by
    have h3 : Nat.card (C → T) = Nat.card M := by
      refine Nat.card_congr (Equiv.ofBijective (fun f => (⟨e (fun i => if h : i ∈ C then f ⟨i, h⟩
        else 1), (hM _).2 fun i hi => by simp [hi]⟩ : M)) ⟨?_, ?_⟩)
      · intro f f' hff
        have h4 := e.injective (Subtype.ext (congrArg (Subtype.val : M → G) hff))
        funext ⟨i, hi⟩
        have := congrFun h4 i
        simpa [hi] using this
      · rintro ⟨n, hn⟩
        obtain ⟨f, hf⟩ := e.surjective ⟨n, hMN hn⟩
        have hfC : Supp C f := (hM f).1 (by rw [hf]; exact hn)
        refine ⟨fun i => f i, Subtype.ext ?_⟩
        have : (fun i => if h : i ∈ C then f i else 1) = f := funext fun i => by
          by_cases hi : i ∈ C
          · simp [hi]
          · simp [hi, hfC i hi]
        change (e (fun i => if h : i ∈ C then f i else 1) : G) = n
        rw [this, hf]
    rw [← OnanScottNormal.Regular.card r x, ← h3, Nat.card_fun, Nat.card_eq_fintype_card (α := C),
      Fintype.card_coe]
  have oA := order A M₁ hA (hN ▸ le_sup_left) r1
  have oB := order Aᶜ M₂ hB (hN ▸ le_sup_right) r2
  -- the number of parts is the number of factors of `M₁`, and also that of `M₂`
  have hAB : A.card = Aᶜ.card := Nat.pow_right_injective hT1 (oA.symm.trans oB)
  have hsum : A.card + Aᶜ.card = k := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hm : A.card = m := by
    have hc := card_mul e htr x
    rw [h.card, Fintype.card_fin, oA, ← pow_add] at hc
    have := Nat.pow_right_injective hT1 hc
    omega
  -- each part has exactly one index from each
  have one (C : Finset (Fin k)) (hC : C.card = m) (hs : ∀ J, ∃ i, i ∈ C ∧ part i = J) (J : Fin m) :
      (C.filter fun i => part i = J).card = 1 := by
    have hinj : Set.InjOn part C := by
      refine Finset.injOn_of_card_image_eq ?_
      have : C.image part = Finset.univ := Finset.eq_univ_of_forall fun J => by
        obtain ⟨i, hi, hiJ⟩ := hs J
        exact Finset.mem_image.2 ⟨i, hi, hiJ⟩
      rw [this, Finset.card_univ, Fintype.card_fin, hC]
    obtain ⟨i, hi, hiJ⟩ := hs J
    refine Finset.card_eq_one.2 ⟨i, ?_⟩
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hj, hjJ⟩ => hinj hj hi (hjJ.trans hiJ.symm), fun h => h ▸ ⟨hi, hiJ⟩⟩
  refine h.diagonal hk hp htr 2 fun J => ?_
  have c1 := one A hm (fun J => by
    obtain ⟨i, hi, hJ⟩ := meets Aᶜ M₂ hB r2 J
    exact ⟨i, by simpa using hi, hJ⟩) J
  have c2 := one Aᶜ (hAB ▸ hm) (fun J => by
    obtain ⟨i, hi, hJ⟩ := meets A M₁ hA r1 J
    exact ⟨i, Finset.mem_compl.2 hi, hJ⟩) J
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← Finset.union_compl A, Finset.filter_union, Finset.card_union_of_disjoint, c1, c2]
  exact Finset.disjoint_filter_filter disjoint_compl_right

/-! ### Step 7 -/

/-- Step 7. If `N_x` is the product of the `R_i`, the set `X` is `Y^k`, and `G` acts on it by
elements of the wreath product. -/
lemma step7 [N.Normal] [IsSimpleGroup T] (hT : ¬ IsMulCommutative T) (e : (Fin k → T) ≃* N) (x : X)
    (hN : N.IsMinimalNormal) (htr : Trans X N)
    (hP : ∀ f, f ∈ stab e x ↔ ∀ i, f i ∈ proj e x i) (i₀ : Fin k) :
    (∃ φ : X ≃ Choices (Fin k) (T ⧸ proj e x i₀), ∀ g : G,
        ∃ w : Wreath (Equiv.Perm (T ⧸ proj e x i₀)) (Equiv.Perm (Fin k)) (Fin k),
          ∀ y, φ (g • y) = w • φ y) ∧
      Nat.card X = Nat.card (T ⧸ proj e x i₀) ^ k := by
  classical
  set R := proj e x i₀ with hR
  -- the isomorphisms of the factor `i₀` with the factor `i`, given by elements of `G_x`
  have hb (i : Fin k) : ∃ b : MulAut T, ∀ t, b t ∈ proj e x i ↔ t ∈ R := by
    obtain ⟨g, hg, σ, a, h, rfl⟩ := transitive_factors_stab hT e hN htr x i₀ i
    exact ⟨a (σ i₀), fun t => by rw [h.mem_proj hg, Equiv.symm_apply_apply]⟩
  choose b hb using hb
  let ψ (f : Fin k → T) : X := (e (fun i => b i (f i)) : G) • x
  have hψ (f f' : Fin k → T) : ψ f = ψ f' ↔ ∀ i, (f i)⁻¹ * f' i ∈ R := by
    have h1 : ψ f = ψ f' ↔ (fun i => b i ((f i)⁻¹ * f' i)) ∈ stab e x := by
      have h2 : (fun i => b i ((f i)⁻¹ * f' i)) = (fun i => b i (f i))⁻¹ * fun i => b i (f' i) := by
        funext i; simp
      rw [h2, OnanScottFactors.mem_stab, map_mul, map_inv]
      change _ ↔ (((e fun i => b i (f i)) : G)⁻¹ * (e fun i => b i (f' i) : G)) • x = x
      rw [mul_smul, inv_smul_eq_iff]
      exact eq_comm
    rw [h1, hP]
    exact forall_congr' fun i => hb i _
  have hψs : Function.Surjective ψ := by
    intro y
    obtain ⟨n, hn, rfl⟩ := htr x y
    obtain ⟨f, hf⟩ := e.surjective ⟨n, hn⟩
    refine ⟨fun i => (b i).symm (f i), ?_⟩
    simp only [ψ, MulEquiv.apply_symm_apply, hf]
  let Φ (y : Choices (Fin k) (T ⧸ R)) : X := ψ fun i => (y i).out
  have hΦ (f : Fin k → T) : Φ (fun i => (f i : T ⧸ R)) = ψ f :=
    (hψ _ _).2 fun i => QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have hrep (y : Choices (Fin k) (T ⧸ R)) : ∃ f : Fin k → T, y = fun i => (f i : T ⧸ R) :=
    ⟨fun i => (y i).out, funext fun i => (QuotientGroup.out_eq' _).symm⟩
  have hΦb : Function.Bijective Φ := by
    constructor
    · intro y y' h
      obtain ⟨f, rfl⟩ := hrep y
      obtain ⟨f', rfl⟩ := hrep y'
      rw [hΦ, hΦ, hψ] at h
      exact funext fun i => QuotientGroup.eq.2 (h i)
    · intro z
      obtain ⟨f, rfl⟩ := hψs z
      exact ⟨_, hΦ f⟩
  let φ : Choices (Fin k) (T ⧸ R) ≃ X := Equiv.ofBijective Φ hΦb
  refine ⟨⟨φ.symm, fun g => ?_⟩, ?_⟩
  · -- `g = n h` with `n ∈ N` and `h ∈ G_x`
    obtain ⟨n, hn, hx⟩ := htr x (g • x)
    obtain ⟨u, hu⟩ := e.surjective ⟨n, hn⟩
    obtain rfl : (e u : G) = n := by rw [hu]
    set h := (e u : G)⁻¹ * g with hh
    have hs : h ∈ stabilizer G x := by
      change ((e u : G)⁻¹ * g) • x = x
      rw [mul_smul, ← hx, inv_smul_smul]
    have hsi : h⁻¹ • x = x := inv_mem hs
    obtain ⟨σ, a, hσ⟩ := exists_acts hT e h
    let γ (i : Fin k) : MulAut T := (b i)⁻¹ * a i * b (σ.symm i)
    have hγ (i : Fin k) (t : T) : γ i t ∈ R ↔ t ∈ R := by
      rw [← hb i, ← hb (σ.symm i) t, ← hσ.mem_proj hs]
      change b i ((b i).symm (a i (b (σ.symm i) t))) ∈ _ ↔ _
      rw [MulEquiv.apply_symm_apply]
    let p (i : Fin k) : Equiv.Perm (T ⧸ R) :=
      Quotient.congr ((γ i).toEquiv.trans (Equiv.mulLeft ((b i).symm (u i)))) fun t t' => by
        rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, ← hγ i]
        change _ ↔ ((b i).symm (u i) * γ i t)⁻¹ * ((b i).symm (u i) * γ i t') ∈ R
        rw [map_mul, map_inv]
        simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    refine ⟨⟨p, σ⟩, fun z => ?_⟩
    obtain ⟨y, rfl⟩ := φ.surjective z
    rw [Equiv.symm_apply_eq, show φ.symm (φ y) = y from φ.symm_apply_apply y]
    obtain ⟨f, rfl⟩ := hrep y
    change g • Φ (fun i => (f i : T ⧸ R))
      = Φ (fun i => (((b i).symm (u i) * γ i (f (σ.symm i)) : T) : T ⧸ R))
    rw [hΦ, hΦ]
    have hg : g = e u * h := by rw [hh, mul_inv_cancel_left]
    calc g • ψ f = (e u : G) • (h * (e fun i => b i (f i) : G) * h⁻¹) • x := by
          rw [mul_smul _ h⁻¹, hsi, mul_smul h, hg, mul_smul]
      _ = (e (u * fun i => a i (b (σ.symm i) (f (σ.symm i)))) : G) • x := by
          rw [hσ, map_mul, smul_smul]; rfl
      _ = _ := by
          have : (u * fun i => a i (b (σ.symm i) (f (σ.symm i))))
              = fun i => b i ((b i).symm (u i) * γ i (f (σ.symm i))) := by
            funext i
            change u i * a i _ = b i ((b i).symm (u i) * (b i).symm (a i (b (σ.symm i) _)))
            rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
          rw [this]
  · rw [← Nat.card_congr φ]
    exact (Nat.card_fun).trans (by rw [Nat.card_fin])

end Arche.Lessons.SolvableGrowth.OnanScottDescriptions
