import Arche.Lessons.Quivers.Shared
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Decomposition of quiver representations into indecomposable ones: the powers of an
endomorphism, existence by the total dimension, uniqueness by the exchange of one summand. -/

namespace Arche.Lessons.Quivers.KrullSchmidt

open Rep

universe u
variable {K : Type u} [Field K] {I A : Type} {Q : Quiv I A} {U V W : Rep K Q}

lemma IsHom.comp {f : ∀ i, U.obj i →ₗ[K] V.obj i} {g : ∀ i, V.obj i →ₗ[K] W.obj i}
    (hg : IsHom V W g) (hf : IsHom U V f) : IsHom U W fun i => g i ∘ₗ f i := fun a x => by
  simp only [LinearMap.comp_apply, hg a, hf a]

lemma IsHom.sum {κ : Type} (s : Finset κ) {f : κ → ∀ i, V.obj i →ₗ[K] W.obj i}
    (hf : ∀ k ∈ s, IsHom V W (f k)) : IsHom V W fun i => ∑ k ∈ s, f k i := fun a x => by
  simp only [LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun k hk => hf k hk a x

lemma IsHom.pow {f : ∀ i, Module.End K (V.obj i)} (hf : IsHom V V f) (m : ℕ) :
    IsHom V V fun i => f i ^ m := by
  induction m with
  | zero => intro a x; rfl
  | succ m ih =>
    intro a x
    simp only [pow_succ', mul_apply_eq_comp]
    rw [hf a, ih a]

/-! ### Step 1: endomorphisms -/

/-- `ring.quivers.krull-schmidt.proof`, step 1, first half: an endomorphism of an indecomposable
representation is an isomorphism or nilpotent. -/
theorem iso_or_nilpotent [Finite I] (hV : V.Indec) {f : ∀ i, Module.End K (V.obj i)}
    (hf : IsHom V V f) : (∀ i, Function.Bijective (f i)) ∨ ∃ m, ∀ i, f i ^ m = 0 := by
  -- for large `m` each space is the sum of the kernel and the image of the `m`-th power
  have h : ∀ᶠ m in Filter.atTop, 1 ≤ m ∧
      ∀ i, IsCompl (LinearMap.ker (f i ^ m)) (LinearMap.range (f i ^ m)) :=
    (Filter.eventually_ge_atTop 1).and
      (Filter.eventually_all.2 fun i => (f i).eventually_isCompl_ker_pow_range_pow)
  obtain ⟨m, hm, hc⟩ := h.exists
  have hp := IsHom.pow hf m
  -- the kernels and the images form representations
  have hker : ∀ a, ∀ x ∈ LinearMap.ker (f (Q.src a) ^ m),
      V.map a x ∈ LinearMap.ker (f (Q.tgt a) ^ m) := by
    intro a x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← hp a, hx, map_zero]
  have hran : ∀ a, ∀ x ∈ LinearMap.range (f (Q.src a) ^ m),
      V.map a x ∈ LinearMap.range (f (Q.tgt a) ^ m) := by
    rintro a _ ⟨x, rfl⟩
    exact ⟨V.map a x, (hp a x).symm⟩
  rcases hV.sub_eq_bot _ _ hker hran hc with z | z
  · left
    intro i
    have inj : Function.Injective (f i) := by
      have h1 : Function.Injective ((f i ^ (m - 1)) * f i) := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
        exact LinearMap.ker_eq_bot.1 (z i)
      exact Function.Injective.of_comp (f := f i ^ (m - 1)) h1
    exact ⟨inj, LinearMap.injective_iff_surjective.1 inj⟩
  · exact .inr ⟨m, fun i => LinearMap.range_eq_bot.1 (z i)⟩

/-- `ring.quivers.krull-schmidt.proof`, step 1, second half: the sum of two endomorphisms that are
no isomorphisms is none. -/
theorem add_not_iso [Finite I] (hV : V.Indec) {f g : ∀ i, Module.End K (V.obj i)}
    (hf : IsHom V V f) (hg : IsHom V V g) (nf : ¬ ∀ i, Function.Bijective (f i))
    (ng : ¬ ∀ i, Function.Bijective (g i)) : ¬ ∀ i, Function.Bijective ((f i + g i : _)) := by
  intro hh
  apply ng
  let e i : V.obj i ≃ₗ[K] V.obj i := LinearEquiv.ofBijective (f i + g i) (hh i)
  have he i x : e i x = f i x + g i x := rfl
  -- the inverse of `h = f + g` is a homomorphism, so `n = h⁻¹ f` is one
  have hn : IsHom V V fun i => ((e i).symm.toLinearMap ∘ₗ f i : Module.End K (V.obj i)) := by
    intro a x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.eq_symm_apply, he, ← hf a, ← hf a, ← hg a, ← map_add, ← he,
      LinearEquiv.apply_symm_apply]
  rcases iso_or_nilpotent hV hn with h | ⟨m, h⟩
  · refine absurd (fun i => ?_) nf
    have := (e i).bijective.comp (h i)
    convert this using 1
    funext x
    simp
  · intro i
    -- `1 - n` has the inverse `1 + n + ⋯ + n ^ (m - 1)`, and `g = h (1 - n)`
    set n : Module.End K (V.obj i) := (e i).symm.toLinearMap ∘ₗ f i with hn'
    have h0 : n ^ m = 0 := h i
    have h1 : (1 - n) * ∑ k ∈ Finset.range m, n ^ k = 1 := by rw [mul_neg_geom_sum, h0, sub_zero]
    have h2 : (∑ k ∈ Finset.range m, n ^ k) * (1 - n) = 1 := by rw [geom_sum_mul_neg, h0, sub_zero]
    have hb : Function.Bijective (1 - n : Module.End K (V.obj i)) :=
      Function.bijective_iff_has_inverse.2 ⟨(∑ k ∈ Finset.range m, n ^ k : Module.End K _),
        fun x => LinearMap.congr_fun h2 x, fun x => LinearMap.congr_fun h1 x⟩
    have := (e i).bijective.comp hb
    convert this using 1
    funext x
    have : (1 - n : Module.End K (V.obj i)) x = x - (e i).symm (f i x) := rfl
    rw [Function.comp_apply, this, map_sub, LinearEquiv.apply_symm_apply, he, add_sub_cancel_left]

/-! ### Step 2: existence -/

/-- `ring.quivers.krull-schmidt.proof`, step 2. -/
theorem exists_decomposition [Fintype I] (V : Rep K Q) :
    ∃ (r : ℕ) (F : Fin r → Rep K Q), (∀ k, (F k).Indec) ∧ V.Iso (dsum F) := by
  suffices H : ∀ (n : ℕ) (V : Rep K Q), ∑ i, Module.finrank K (V.obj i) = n →
      ∃ (ι : Type) (_ : Fintype ι) (F : ι → Rep K Q), (∀ k, (F k).Indec) ∧ V.Iso (dsum F) by
    obtain ⟨ι, _, F, hF, h⟩ := H _ V rfl
    exact ⟨_, _, fun k => hF _, h.trans (dsum_reindex (Fintype.equivFin ι).symm F)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V hn
    by_cases h0 : V.IsZero
    · refine ⟨Empty, inferInstance, Empty.elim, fun k => k.elim,
        Iso.of_bijective (f := fun i => 0) (fun a x => map_zero _) fun i => ?_⟩
      have := h0 i
      exact ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, funext fun k => k.elim⟩⟩
    by_cases h1 : V.Indec
    · refine ⟨Unit, inferInstance, fun _ => V, fun _ => h1,
        Iso.of_bijective (f := fun i => LinearMap.pi fun _ => LinearMap.id) (fun a x => rfl)
          fun i => ?_⟩
      exact ⟨fun x y h => congrFun h (), fun y => ⟨y (), rfl⟩⟩
    -- `V` is a sum of two representations of smaller total dimension
    simp only [Indec, h0, not_false_eq_true, true_and] at h1
    push Not at h1
    obtain ⟨X, Y, hXY, hX, hY⟩ := h1
    have pos {Z : Rep K Q} (hZ : ¬ Z.IsZero) : 0 < ∑ i, Module.finrank K (Z.obj i) := by
      by_contra h
      refine hZ fun i => (Module.finrank_zero_iff (R := K)).1 ?_
      have := Finset.single_le_sum (f := fun i => Module.finrank K (Z.obj i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hsum : ∑ i, Module.finrank K (X.obj i) + ∑ i, Module.finrank K (Y.obj i) = n := by
      rw [← hn, ← Finset.sum_add_distrib]
      obtain ⟨e, -⟩ := hXY
      exact Finset.sum_congr rfl fun i _ => by
        rw [(e i).finrank_eq, Module.finrank_prod]
    have := pos hX
    have := pos hY
    obtain ⟨ι, _, F, hF, h⟩ := ih _ (by omega) X rfl
    obtain ⟨κ, _, G, hG, g⟩ := ih _ (by omega) Y rfl
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim F G, ?_, hXY.trans ((h.prod g).trans (dsum_sum F G))⟩
    rintro (k | k)
    exacts [hF k, hG k]

/-! ### Step 3: uniqueness -/

/-- If a sum of endomorphisms is an isomorphism, one of them is. -/
lemma exists_iso_of_sum [Finite I] (hV : V.Indec) {κ : Type} (s : Finset κ)
    {f : κ → ∀ i, Module.End K (V.obj i)} (hf : ∀ k, IsHom V V (f k))
    (h : ∀ i, Function.Bijective (∑ k ∈ s, f k i : Module.End K (V.obj i))) :
    ∃ k ∈ s, ∀ i, Function.Bijective (f k i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine absurd (fun i => ⟨fun x y => (h i).1 ?_⟩) hV.1
    simp
  | insert k s hk ih =>
    by_contra hc
    push Not at hc
    refine add_not_iso hV (f := f k) (g := fun i => ∑ k ∈ s, f k i) (hf k)
      (IsHom.sum s fun k _ => hf k) ?_ ?_ fun i => ?_
    · intro hb
      obtain ⟨i, hi⟩ := hc k (Finset.mem_insert_self _ _)
      exact hi (hb i)
    · intro hb
      obtain ⟨l, hl, hb⟩ := ih hb
      obtain ⟨i, hi⟩ := hc l (Finset.mem_insert_of_mem hl)
      exact hi (hb i)
    · have := h i
      rwa [Finset.sum_insert hk] at this

/-- If `β α` is an isomorphism of indecomposable representations, so is `α`. -/
lemma iso_of_comp [Finite I] (hV : V.Indec) (hW : W.Indec) {α : ∀ i, V.obj i →ₗ[K] W.obj i}
    {β : ∀ i, W.obj i →ₗ[K] V.obj i} (hα : IsHom V W α) (hβ : IsHom W V β)
    (h : ∀ i, Function.Bijective (β i ∘ₗ α i)) : ∀ i, Function.Bijective (α i) := by
  have key : ∀ i, Function.Bijective (α i ∘ₗ β i) := by
    rcases iso_or_nilpotent hW (IsHom.comp hα hβ) with h' | ⟨m, h'⟩
    · exact h'
    · -- `α β` nilpotent would make `β α` nilpotent
      refine absurd (fun i => ⟨fun x y => ?_⟩) hV.1
      have e : ∀ m, (β i ∘ₗ α i : Module.End K _) ^ (m + 1) =
          β i ∘ₗ ((α i ∘ₗ β i : Module.End K _) ^ m) ∘ₗ α i := by
        intro m
        induction m with
        | zero => rw [zero_add, pow_one, pow_zero]; rfl
        | succ m ih => rw [pow_succ, ih, pow_succ]; rfl
      have z : (β i ∘ₗ α i : Module.End K _) ^ (m + 1) = 0 := by
        rw [e, h' i, LinearMap.zero_comp, LinearMap.comp_zero]
      have inj : Function.Injective ⇑((β i ∘ₗ α i : Module.End K _) ^ (m + 1)) := by
        rw [FunLike.coe_pow_eq_iterate]
        exact (h i).1.iterate _
      apply inj
      rw [z]; rfl
  exact fun i => ⟨Function.Injective.of_comp (h i).1, Function.Surjective.of_comp (key i).2⟩

/-- The exchange: if the summand `V i₀` is mapped isomorphically to the summand `W j₀`, the
remaining sums are isomorphic. Both are the quotient of the whole representation by `V i₀`; the
map is `x ↦ x - α⁻¹ (π' x)`, followed by the projection to the other summands. -/
lemma exchange {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {V : ι → Rep K Q} {W : κ → Rep K Q} {e : ∀ i, (dsum V).obj i ≃ₗ[K] (dsum W).obj i}
    (he : IsHom (dsum V) (dsum W) fun i => (e i).toLinearMap) (i₀ : ι) (j₀ : κ)
    (hα : ∀ i, Function.Bijective (fun x : (V i₀).obj i => e i (Pi.single i₀ x) j₀)) :
    (dsum fun k : {k // k ≠ i₀} => V k).Iso (dsum fun k : {k // k ≠ j₀} => W k) := by
  -- the inclusion of `V i₀` and of the sum of the other summands
  let inc i : (∀ k : {k // k ≠ i₀}, (V k).obj i) →ₗ[K] ∀ k, (V k).obj i := LinearMap.pi fun k =>
    if h : k ≠ i₀ then LinearMap.proj (⟨k, h⟩ : {k // k ≠ i₀}) else 0
  have inc_ne i x k (h : k ≠ i₀) : inc i x k = x ⟨k, h⟩ := by simp [inc, h]
  have inc_eq i x : inc i x i₀ = 0 := by simp [inc]
  let α i : (V i₀).obj i ≃ₗ[K] (W j₀).obj i := LinearEquiv.ofBijective
    (LinearMap.proj j₀ ∘ₗ (e i).toLinearMap ∘ₗ LinearMap.single K (fun k => (V k).obj i) i₀) (hα i)
  have hαe i x : α i x = e i (Pi.single i₀ x) j₀ := rfl
  have single_map a (x : (V i₀).obj (Q.src a)) :
      (dsum V).map a (Pi.single i₀ x) = Pi.single i₀ ((V i₀).map a x) := by
    funext k
    by_cases h : k = i₀
    · subst h; simp
    · simp [h]
  have he' a (x : ∀ k, (V k).obj (Q.src a)) (k : κ) :
      (W k).map a (e _ x k) = e _ ((dsum V).map a x) k := congrFun (he a x) k
  have hαm a x : (W j₀).map a (α _ x) = α _ ((V i₀).map a x) := by
    rw [hαe, hαe, he', single_map]
  -- the correction term
  let c i : (∀ k, (V k).obj i) →ₗ[K] (V i₀).obj i :=
    (α i).symm.toLinearMap ∘ₗ LinearMap.proj j₀ ∘ₗ (e i).toLinearMap
  have hc i x : α i (c i x) = e i x j₀ := (α i).apply_symm_apply _
  have hcm a x : (V i₀).map a (c _ x) = c _ ((dsum V).map a x) := by
    apply (α _).injective
    rw [← hαm, hc, hc, he']
  let φ i : (∀ k, (V k).obj i) →ₗ[K] ∀ k : {k // k ≠ j₀}, (W k).obj i :=
    LinearMap.pi fun k => LinearMap.proj (k : κ) ∘ₗ (e i).toLinearMap ∘ₗ
      (LinearMap.id - LinearMap.single K (fun k => (V k).obj i) i₀ ∘ₗ c i)
  have hφ i x (k : {k // k ≠ j₀}) : φ i x k = e i (x - Pi.single i₀ (c i x)) k := rfl
  refine Iso.of_bijective (f := fun i => φ i ∘ₗ inc i) ?_ fun i => ⟨?_, ?_⟩
  · intro a x
    funext k
    change (W k).map a (φ _ (inc _ x) k) = φ _ (inc _ _) k
    rw [hφ, hφ, he', map_sub, single_map, hcm]
    have : (dsum V).map a (inc _ x) = inc _ ((dsum fun k : {k // k ≠ i₀} => V k).map a x) := by
      funext k
      by_cases h : k = i₀
      · subst h; rw [inc_eq, dsum_map, inc_eq, map_zero]
      · rw [inc_ne _ _ _ h, dsum_map, inc_ne _ _ _ h]; rfl
    rw [this]
  · rw [injective_iff_map_eq_zero]
    intro x hx
    -- all components of `e (x - ι (c x))` vanish
    have h1 : e i (inc i x - Pi.single i₀ (c i (inc i x))) = 0 := by
      funext k
      by_cases h : k = j₀
      · subst h
        rw [map_sub, Pi.sub_apply, ← hαe, hc, sub_self]; rfl
      · exact congrFun hx ⟨k, h⟩
    have h2 := (LinearEquiv.map_eq_zero_iff _).1 h1
    funext k
    have := congrFun h2 k
    rw [Pi.sub_apply, Pi.single_eq_of_ne k.2, inc_ne _ _ _ k.2, sub_zero] at this
    exact this
  · intro w
    -- lift `w` with the component `0` at `j₀`, and remove the component at `i₀`
    let w' : ∀ k, (W k).obj i := fun k => if h : k = j₀ then 0 else w ⟨k, h⟩
    let x := (e i).symm w'
    have hx : e i x = w' := (e i).apply_symm_apply _
    have cx : c i x = 0 := by
      apply (α i).injective
      rw [hc, hx, map_zero]; simp [w']
    have cs (v : (V i₀).obj i) : c i (Pi.single i₀ v) = v := by
      apply (α i).injective
      rw [hc, hαe]
    have hinc : inc i (fun k => x k) = x - Pi.single i₀ (x i₀) := by
      funext k
      by_cases h : k = i₀
      · subst h; rw [inc_eq]; simp
      · rw [inc_ne _ _ _ h]; simp [h]
    refine ⟨fun k => x k, funext fun k => ?_⟩
    change φ i (inc i _) k = _
    have h1 : c i (x - Pi.single i₀ (x i₀)) = -x i₀ := by rw [map_sub, cx, cs, zero_sub]
    rw [hφ, hinc, h1, Pi.single_neg, sub_neg_eq_add, sub_add_cancel, hx]
    simp [w', k.2]

/-- Uniqueness for families with arbitrary finite sets of indices. -/
theorem unique_family [Finite I] {ι κ : Type} [Fintype ι] [Fintype κ] (V : ι → Rep K Q)
    (W : κ → Rep K Q) (hV : ∀ k, (V k).Indec) (hW : ∀ k, (W k).Indec)
    (h : (dsum V).Iso (dsum W)) : ∃ σ : ι ≃ κ, ∀ k, (V k).Iso (W (σ k)) := by
  classical
  induction hn : Fintype.card ι generalizing ι κ with
  | zero =>
    have := Fintype.card_eq_zero_iff.1 hn
    have hz : (dsum V).IsZero := fun i => ⟨fun x y => funext fun k => isEmptyElim k⟩
    have : IsEmpty κ := ⟨fun k => (hW k).1 fun i => ⟨fun x y => by
      have := (hz.iso h) i
      have h2 := congrFun (Subsingleton.elim (Pi.single k x : (dsum W).obj i) (Pi.single k y)) k
      simpa using h2⟩⟩
    exact ⟨Equiv.equivOfIsEmpty _ _, fun k => isEmptyElim k⟩
  | succ n ih =>
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨e, he⟩ := h
    -- the identity of `V i₀` is a sum of maps through the `W j`
    let α j i : (V i₀).obj i →ₗ[K] (W j).obj i :=
      LinearMap.proj j ∘ₗ (e i).toLinearMap ∘ₗ LinearMap.single K (fun k => (V k).obj i) i₀
    let β j i : (W j).obj i →ₗ[K] (V i₀).obj i :=
      LinearMap.proj i₀ ∘ₗ (e i).symm.toLinearMap ∘ₗ LinearMap.single K (fun k => (W k).obj i) j
    have single_map {μ : Type} [Fintype μ] [DecidableEq μ] (F : μ → Rep K Q) (l : μ) a
        (x : (F l).obj (Q.src a)) :
        (dsum F).map a (Pi.single l x) = Pi.single l ((F l).map a x) := by
      funext k
      by_cases h : k = l
      · subst h; simp
      · simp [h]
    have hα j : IsHom (V i₀) (W j) (α j) := fun a x => by
      change (W j).map a (e _ (Pi.single i₀ x) j) = e _ (Pi.single i₀ _) j
      rw [← single_map V, ← dsum_map W]
      exact congrFun (he a _) j
    have he' : IsHom (dsum W) (dsum V) fun i => (e i).symm.toLinearMap := by
      intro a x
      have := he a ((e _).symm x)
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at this ⊢
      rw [this, LinearEquiv.symm_apply_apply]
    have hβ j : IsHom (W j) (V i₀) (β j) := fun a x => by
      change (V i₀).map a ((e _).symm (Pi.single j x) i₀) = (e _).symm (Pi.single j _) i₀
      rw [← single_map W, ← dsum_map V]
      exact congrFun (he' a _) i₀
    have hsum i : (∑ j, (β j i ∘ₗ α j i) : Module.End K ((V i₀).obj i)) = LinearMap.id := by
      ext x
      rw [LinearMap.sum_apply]
      change ∑ j, (e i).symm (Pi.single j (e i (Pi.single i₀ x) j)) i₀ = x
      have h1 : ∑ j, (Pi.single j (e i (Pi.single i₀ x) j) : ∀ k, (W k).obj i) =
          e i (Pi.single i₀ x) := Finset.univ_sum_single _
      have h2 := congrArg (fun y => (e i).symm y i₀) h1
      simp only [map_sum, Finset.sum_apply, LinearEquiv.symm_apply_apply, Pi.single_eq_same] at h2
      exact h2
    obtain ⟨j₀, -, hj⟩ := exists_iso_of_sum (hV i₀) Finset.univ
      (f := fun j i => β j i ∘ₗ α j i) (fun j => IsHom.comp (hβ j) (hα j))
      (fun i => by rw [hsum i]; exact Function.bijective_id)
    have hbij := iso_of_comp (hV i₀) (hW j₀) (hα j₀) (hβ j₀) hj
    -- exchange the summand and use the induction hypothesis
    obtain ⟨σ, hσ⟩ := ih (fun k : {k // k ≠ i₀} => V k) (fun k : {k // k ≠ j₀} => W k)
      (fun k => hV k) (fun k => hW k) (exchange he i₀ j₀ hbij)
      (by rw [Fintype.card_subtype_compl, hn, Fintype.card_subtype_eq]; rfl)
    refine ⟨(Equiv.optionSubtypeNe i₀).symm.trans
      (σ.optionCongr.trans (Equiv.optionSubtypeNe j₀)), fun k => ?_⟩
    by_cases h : k = i₀
    · subst h
      simpa using Iso.of_bijective (hα j₀) hbij
    · have := hσ ⟨k, h⟩
      simpa [Equiv.optionSubtypeNe_symm_of_ne h] using this

/-- Certifies `ring.quivers.krull-schmidt.proof`: part (a) with both assertions, and part (b) with
existence and uniqueness. -/
theorem krull_schmidt [Fintype I] :
    (∀ V : Rep K Q, V.Indec →
      (∀ f : ∀ i, Module.End K (V.obj i), IsHom V V f →
        (∀ i, Function.Bijective (f i)) ∨ ∃ m, ∀ i, f i ^ m = 0) ∧
      ∀ f g : ∀ i, Module.End K (V.obj i), IsHom V V f → IsHom V V g →
        (¬ ∀ i, Function.Bijective (f i)) → (¬ ∀ i, Function.Bijective (g i)) →
          ¬ ∀ i, Function.Bijective (f i + g i : Module.End K (V.obj i))) ∧
    (∀ V : Rep K Q, ∃ (r : ℕ) (F : Fin r → Rep K Q), (∀ k, (F k).Indec) ∧ V.Iso (dsum F)) ∧
    ∀ (r s : ℕ) (V : Fin r → Rep K Q) (W : Fin s → Rep K Q), (∀ k, (V k).Indec) →
      (∀ k, (W k).Indec) → (dsum V).Iso (dsum W) →
        r = s ∧ ∃ σ : Fin r ≃ Fin s, ∀ k, (V k).Iso (W (σ k)) := by
  refine ⟨fun V hV => ⟨fun f hf => iso_or_nilpotent hV hf,
    fun f g hf hg => add_not_iso hV hf hg⟩, exists_decomposition, ?_⟩
  intro r s V W hV hW h
  obtain ⟨σ, hσ⟩ := unique_family V W hV hW h
  exact ⟨by simpa using Fintype.card_congr σ, σ, hσ⟩

end Arche.Lessons.Quivers.KrullSchmidt
