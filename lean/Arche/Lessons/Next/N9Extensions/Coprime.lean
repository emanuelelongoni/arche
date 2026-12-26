import Arche.Lessons.Next.N9Extensions.Move

/-! `mod.glue.coprime.proof`: if one ideal kills `A`, another one kills `C`, and the two ideals
together give the whole ring, every extension of `C` by `A` splits. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.Coprime

open Function Move
open Arche.Lessons.ExactSequences.Extensions (restrictions represents)

section Killers

variable {R : Type*} [Ring R]
variable {A : Type*} [AddCommGroup A] [Module R A] {E : Type*} [AddCommGroup E] [Module R E]
variable {C : Type*} [AddCommGroup C] [Module R C]
variable {K : Type*} [AddCommGroup K] [Module R K] {P : Type*} [AddCommGroup P] [Module R P]
variable {i : A →ₗ[R] E} {p : E →ₗ[R] C} {j : K →ₗ[R] P} {π : P →ₗ[R] C} {u : K →ₗ[R] A}

/-- If `r` kills `A`, then `r` times the class of `E` is `0`: it is the class of `rE`, formed with
the map `0` on `A`, which extends to `E` by `0`. -/
theorem killed_bottom (hi : Injective i) (ex : Exact i p) (sp : Surjective p)
    (ej : Exact j π) (sπ : Surjective π) (hu : represents j π i p u) (r : R)
    (hr : ∀ s, r * s = s * r) (hA : ∀ a : A, r • a = 0) :
    scale r hr j A ((restrictions j A).mkQ u) = 0 := by
  obtain ⟨inj, exa, -⟩ := push_extension hi ex sp (mul r hr A)
  have splits := (push_split hi ex sp (mul r hr A)).mpr ⟨0, fun a => (hA a).symm⟩
  exact (ExactSequences.Extensions.split j π ej sπ _ _ inj exa (scalar_bottom ex r hr hu)).mp splits

/-- If `r` kills `C`, then `r` times the class of `E` is `0`: it is the class of `Er`, formed with
the map `0` on `C`, which lifts to `E` by `0`. -/
theorem killed_top (hi : Injective i) (ex : Exact i p) (sp : Surjective p)
    (ej : Exact j π) (sπ : Surjective π) (hu : represents j π i p u) (r : R)
    (hr : ∀ s, r * s = s * r) (hC : ∀ c : C, r • c = 0) :
    scale r hr j A ((restrictions j A).mkQ u) = 0 := by
  obtain ⟨inj, exa, -⟩ := pull_extension hi ex sp (mul r hr C)
  have splits := (pull_split p (mul r hr C)).mpr ⟨0, fun c => (map_zero p).trans (hC c).symm⟩
  exact (ExactSequences.Extensions.split j π ej sπ _ _ inj exa (scalar_top ex r hr ej hu)).mp splits

end Killers

/-- The argument with the class of `E` for a sequence `0 → K → P → C → 0`. -/
theorem splits_of_class {R : Type*} [CommRing R] (I J : Ideal R) (hIJ : I ⊔ J = ⊤)
    {A E C K P : Type*} [AddCommGroup A] [Module R A] [AddCommGroup E] [Module R E]
    [AddCommGroup C] [Module R C] [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P]
    [Module.Projective R P] {j : K →ₗ[R] P} {π : P →ₗ[R] C} (ej : Exact j π) (sπ : Surjective π)
    (hA : ∀ r ∈ I, ∀ a : A, r • a = 0)
    (hC : ∀ r ∈ J, ∀ c : C, r • c = 0) (i : A →ₗ[R] E) (p : E →ₗ[R] C)
    (hi : Injective i) (ex : Exact i p) (sp : Surjective p) :
    ∃ s : C →ₗ[R] E, ∀ c, p (s c) = c := by
  obtain ⟨u, hu⟩ := ExactSequences.Extensions.lift j π ej i p hi ex sp
  refine (ExactSequences.Extensions.split j π ej sπ i p hi ex hu).mpr ?_
  -- `1 = a + b` with `a ∈ I` and `b ∈ J`
  obtain ⟨a, ha, b, hb, one⟩ := Submodule.mem_sup.mp (hIJ ▸ Submodule.mem_top : (1 : R) ∈ I ⊔ J)
  have h₁ := killed_bottom hi ex sp ej sπ hu a (mul_comm a) (hA a ha)
  have h₂ := killed_top hi ex sp ej sπ hu b (mul_comm b) (hC b hb)
  -- the class is `a` times itself plus `b` times itself
  have sum : (restrictions j A).mkQ u = scale a (mul_comm a) j A ((restrictions j A).mkQ u) +
      scale b (mul_comm b) j A ((restrictions j A).mkQ u) := by
    rw [scale_mk, scale_mk, ← map_add]
    refine congrArg _ (LinearMap.ext fun x => ?_)
    change u x = a • u x + b • u x
    rw [← add_smul, one, one_smul]
  rw [sum, h₁, h₂, add_zero]

/-- The general statement. The class is formed with the free module on the elements of `C`. -/
theorem splits {R : Type*} [CommRing R] (I J : Ideal R) (hIJ : I ⊔ J = ⊤)
    {A E C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup E] [Module R E]
    [AddCommGroup C] [Module R C] (hA : ∀ r ∈ I, ∀ a : A, r • a = 0)
    (hC : ∀ r ∈ J, ∀ c : C, r • c = 0) (i : A →ₗ[R] E) (p : E →ₗ[R] C)
    (hi : Injective i) (ex : Exact i p) (sp : Surjective p) :
    ∃ s : C →ₗ[R] E, ∀ c, p (s c) = c :=
  splits_of_class I J hIJ (K := LinearMap.ker (Finsupp.linearCombination R (id : C → C)))
    (j := Submodule.subtype _)
    (LinearMap.exact_subtype_ker_map (Finsupp.linearCombination R (id : C → C)))
    (Finsupp.linearCombination_id_surjective R C) hA hC i p hi ex sp

/-- The number of elements of a finite group kills it. -/
theorem kill (X : Type*) [AddCommGroup X] (r : ℤ) (hr : r ∈ Ideal.span {(Nat.card X : ℤ)})
    (x : X) : r • x = 0 := by
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  rw [mul_smul, natCast_zsmul, card_nsmul_eq_zero', smul_zero]

/-- `mod.glue.coprime.proof`. Let `R` be a commutative ring with ideals `I + J = R`, and let
`IA = 0` and `JC = 0`. Then every extension of `C` by `A` splits. For example every extension of an
abelian group with `n` elements by one with `m` elements splits, if `m` and `n` are coprime. -/
theorem coprime :
    (∀ {R : Type*} [CommRing R] (I J : Ideal R), I ⊔ J = ⊤ →
      ∀ {A E C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup E] [Module R E]
        [AddCommGroup C] [Module R C], (∀ r ∈ I, ∀ a : A, r • a = 0) →
        (∀ r ∈ J, ∀ c : C, r • c = 0) → ∀ (i : A →ₗ[R] E) (p : E →ₗ[R] C),
        Injective i → Exact i p → Surjective p → ∃ s : C →ₗ[R] E, ∀ c, p (s c) = c) ∧
    ∀ {A E C : Type*} [AddCommGroup A] [AddCommGroup E] [AddCommGroup C] [Finite A] [Finite C],
      (Nat.card A).Coprime (Nat.card C) → ∀ (i : A →+ E) (p : E →+ C),
      Injective i → Exact i p → Surjective p → ∃ s : C →+ E, ∀ c, p (s c) = c := by
  refine ⟨fun {_} _ I J hIJ {_ _ _} _ _ _ _ _ _ hA hC => splits I J hIJ hA hC,
    fun {A _ C} _ _ _ _ _ hmn i p hi ex sp => ?_⟩
  -- `I = (m)` and `J = (n)`
  obtain ⟨s, hs⟩ := splits (Ideal.span {(Nat.card A : ℤ)}) (Ideal.span {(Nat.card C : ℤ)})
    ((Ideal.isCoprime_span_singleton_iff _ _).mpr hmn.isCoprime).sup_eq
    (kill A) (kill C) i.toIntLinearMap p.toIntLinearMap hi ex sp
  exact ⟨s.toAddMonoidHom, hs⟩

end Arche.Lessons.Next.N9Extensions.Coprime
