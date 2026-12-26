import Arche.Lessons.Next.N9Extensions.Common

/-! `mod.glue.six-left.proof`: the sequence of tensor products is continued to the left by `Tor_1`. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.SixLeft

open Function TensorProduct
open Arche.Lessons.Homological.SharedA
open Arche.Lessons.Homological.Long (torCoeff)
open Arche.Lessons.Homological.Balance (square)

universe u v v' w

variable {R : Type u} [CommRing R]

section Relations

variable {M : Type*} [AddCommGroup M] [Module R M] (PM : Resolution R M)

/-- The map of the first module `P₁` of a resolution of `M` onto the relations `K` of `M`. -/
def onto : PM.X 1 →ₗ[R] PM.ε.ker :=
  (PM.d 0).codRestrict PM.ε.ker fun x => PM.exact₀.apply_apply_eq_zero x

/-- `Tor_1(M,N)` is the kernel of `K ⊗ N → P ⊗ N`, where `P = P₀` and `K` is the kernel of `P → M`.
This is Step 1 of `mod.glue.common`; the rule for classes shows that it is natural in `N`. -/
theorem lost (N : Type*) [AddCommGroup N] [Module R N] :
    ∃ φ : Tor N PM 1 ≃ₗ[R] (PM.ε.ker.subtype.rTensor N).ker,
      ∀ x hx, (φ (cls _ _ x hx) : PM.ε.ker ⊗[R] N) = (onto PM).rTensor N x := by
  refine Common.middle N (e := onto PM) (d₂ := PM.d 1) (d₁ := PM.d 0) (fun x => ?_)
    (fun ⟨x, hx⟩ => ((PM.exact₀ x).mp hx).imp fun _ h => Subtype.ext h) rfl
  rw [← PM.exact 0 x]
  exact Subtype.ext_iff

/-- The kernel of `K ⊗ N → P ⊗ N` as an injective map from `Tor_1(M,N)`. -/
theorem kernel (N : Type*) [AddCommGroup N] [Module R N] :
    ∃ i : Tor N PM 1 →ₗ[R] PM.ε.ker ⊗[R] N, Injective i ∧ Exact i (PM.ε.ker.subtype.rTensor N) ∧
      ∀ x hx, i (cls _ _ x hx) = (onto PM).rTensor N x := by
  obtain ⟨φ, hφ⟩ := lost PM N
  exact ⟨Submodule.subtype _ ∘ₗ φ.toLinearMap, Subtype.val_injective.comp φ.injective, fun y =>
    ⟨fun hy => ⟨φ.symm ⟨y, hy⟩, congrArg Subtype.val (φ.apply_symm_apply _)⟩,
      fun ⟨z, hz⟩ => hz ▸ (φ z).2⟩, hφ⟩

/-- These maps are natural in `N`. -/
theorem natural {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) {i : Tor A PM 1 →ₗ[R] PM.ε.ker ⊗[R] A} {j : Tor B PM 1 →ₗ[R] PM.ε.ker ⊗[R] B}
    (hi : ∀ x hx, i (cls _ _ x hx) = (onto PM).rTensor A x)
    (hj : ∀ x hx, j (cls _ _ x hx) = (onto PM).rTensor B x) (z : Tor A PM 1) :
    j (torCoeff f PM 1 z) = f.lTensor PM.ε.ker (i z) := by
  obtain ⟨x, hx, rfl⟩ := exists_cls _ _ z
  rw [hi x hx, ← square (onto PM) f x]
  exact hj _ _

end Relations

/-- The snake lemma for the two rows of the prose, with maps `S → T → U` between the kernels. -/
theorem rows {K P M A B C S T U : Type*} [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P]
    [Module.Projective R P] [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup S] [Module R S]
    [AddCommGroup T] [Module R T] [AddCommGroup U] [Module R U]
    {k : K →ₗ[R] P} {p : P →ₗ[R] M} (kp : Exact k p) (hp : Surjective p)
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hf : Injective f) (fg : Exact f g) (hg : Surjective g)
    {i : S →ₗ[R] K ⊗[R] A} {j : T →ₗ[R] K ⊗[R] B} {l : U →ₗ[R] K ⊗[R] C}
    (hi : Injective i) (hj : Injective j) (hl : Injective l)
    (ei : Exact i (k.rTensor A)) (ej : Exact j (k.rTensor B)) (el : Exact l (k.rTensor C))
    {s : S →ₗ[R] T} {t : T →ₗ[R] U} (hs : ∀ x, j (s x) = f.lTensor K (i x))
    (ht : ∀ x, l (t x) = g.lTensor K (j x)) :
    ∃ δ : U →ₗ[R] M ⊗[R] A, Exact s t ∧ Exact t δ ∧ Exact δ (f.lTensor M) ∧
      Exact (f.lTensor M) (g.lTensor M) ∧ Surjective (g.lTensor M) := by
  obtain ⟨δ, -, h₁, h₂, h₃, h₄, -, h₅⟩ := ExactSequences.Snake.snake
    (f.lTensor K) (g.lTensor K) (f.lTensor P) (g.lTensor P)
    (k.rTensor A) (k.rTensor B) (k.rTensor C)
    (lTensor_exact K fg hg) (LinearMap.lTensor_surjective K hg)
    (Module.Flat.lTensor_preserves_injective_linearMap f hf) (lTensor_exact P fg hg)
    (square k f) (square k g) i j l hi hj hl ei ej el
    (p.rTensor A) (p.rTensor B) (p.rTensor C)
    (LinearMap.rTensor_surjective A hp) (LinearMap.rTensor_surjective B hp)
    (LinearMap.rTensor_surjective C hp)
    (rTensor_exact A kp hp) (rTensor_exact B kp hp) (rTensor_exact C kp hp)
    s t (f.lTensor M) (g.lTensor M) hs ht
    (fun x => (square p f x).symm) (fun x => (square p g x).symm)
  exact ⟨δ, h₁, h₂, h₃, h₄, h₅ (LinearMap.lTensor_surjective P hg)⟩

/-- Step 1, part (a). The rows are `K ⊗ A → K ⊗ B → K ⊗ C → 0` and
`0 → P ⊗ A → P ⊗ B → P ⊗ C → 0`, and the vertical maps come from `K → P`. -/
theorem step1 {M A B C : Type*} [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Injective f) (fg : Exact f g) (hg : Surjective g) (PM : Resolution R M) :
    ∃ δ : Tor C PM 1 →ₗ[R] M ⊗[R] A,
      Exact (torCoeff f PM 1) (torCoeff g PM 1) ∧ Exact (torCoeff g PM 1) δ ∧
      Exact δ (f.lTensor M) ∧ Exact (f.lTensor M) (g.lTensor M) ∧ Surjective (g.lTensor M) := by
  obtain ⟨i, hi, ei, ri⟩ := kernel PM A
  obtain ⟨j, hj, ej, rj⟩ := kernel PM B
  obtain ⟨l, hl, el, rl⟩ := kernel PM C
  exact rows (LinearMap.exact_subtype_ker_map PM.ε) PM.surj hf fg hg hi hj hl ei ej el
    (natural PM f ri rj) (natural PM g rj rl)

/-- Step 2, first half: if `Tor_1(M,C) = 0` for all `C`, then `M` is flat. -/
theorem flat_of_zero {M : Type v} [AddCommGroup M] [Module R M] (PM : Resolution R M)
    (h : ∀ (C : Type (max u v')) [AddCommGroup C] [Module R C], Subsingleton (Tor C PM 1)) :
    Module.Flat R M := by
  have key : ∀ ⦃A B : Type (max u v')⦄ [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
      (f : A →ₗ[R] B), Injective f → Injective (f.lTensor M) := by
    intro A B _ _ _ _ f hf
    obtain ⟨δ, -, -, ex, -⟩ :=
      step1 hf (LinearMap.exact_map_mkQ_range f) f.range.mkQ_surjective PM
    have := h (B ⧸ f.range)
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨z, rfl⟩ := (ex x).mp hx
    rw [Subsingleton.elim z 0, map_zero]
  exact Module.Flat.iff_lTensor_preserves_injective_linearMap'.mpr key

/-- Step 2, second half: `Tor_1(M,C)` is the kernel of the injective map `M ⊗ L → M ⊗ Q`. -/
theorem zero_of_flat {M : Type v} [AddCommGroup M] [Module R M] [Module.Flat R M]
    (PM : Resolution R M) (C : Type v') [AddCommGroup C] [Module R C] :
    Subsingleton (Tor C PM 1) := by
  have main {P : Type (max u v)} [AddCommGroup P] [Module R P] [Module.Projective R P]
      {Q : Type (max u v')} [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
      (p : P →ₗ[R] M) (hp : Surjective p) (q : Q →ₗ[R] C) (hq : Surjective q) :
      Subsingleton (Tor C PM 1) := by
    obtain ⟨-, a, ⟨-, ⟨b⟩, -⟩, -⟩ := Common.common.{u, v, v'}
      p.ker.injective_subtype (LinearMap.exact_subtype_ker_map p) hp
      q.ker.injective_subtype (LinearMap.exact_subtype_ker_map q) hq
    obtain ⟨a⟩ := a PM
    have inj : Injective (q.ker.subtype.lTensor M) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ q.ker.injective_subtype
    have : Subsingleton (q.ker.subtype.lTensor M).ker :=
      ⟨fun x y => Subtype.ext (inj (x.2.trans y.2.symm))⟩
    exact (a.trans b).toEquiv.subsingleton
  exact main _ (Finsupp.linearCombination_id_surjective R M) _
    (Finsupp.linearCombination_id_surjective R C)

/-- `mod.glue.six-left.proof`. (a) The exact sequence of six terms, whose maps between the `Tor_1`
are the induced ones. (b) `M` is flat if and only if `Tor_1(M,C) = 0` for every module `C`. `Tor` is
computed by an arbitrary projective resolution of `M`. -/
theorem six_left {M : Type v} [AddCommGroup M] [Module R M] (PM : Resolution.{u, v, w} R M) :
    (∀ {A B C : Type v'} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C),
      Injective f → Exact f g → Surjective g →
      ∃ δ : Tor C PM 1 →ₗ[R] M ⊗[R] A,
        Exact (torCoeff f PM 1) (torCoeff g PM 1) ∧ Exact (torCoeff g PM 1) δ ∧
        Exact δ (f.lTensor M) ∧ Exact (f.lTensor M) (g.lTensor M) ∧ Surjective (g.lTensor M)) ∧
    (Module.Flat R M ↔
      ∀ (C : Type (max u v')) [AddCommGroup C] [Module R C], Subsingleton (Tor C PM 1)) :=
  ⟨fun _ _ hf fg hg => step1 hf fg hg PM,
    fun _ C _ _ => zero_of_flat PM C, fun h => flat_of_zero.{u, v, v'} PM h⟩

end Arche.Lessons.Next.N9Extensions.SixLeft
