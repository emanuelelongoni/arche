import Arche.Lessons.ExactSequences.EnoughInjectives
import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic

/-! # The injective hull of a simple module (`ring.primary.injective-hull.proof`) -/

namespace Arche.Lessons.MissingAlgebra.Primary.InjectiveHull

universe u v

variable {R : Type u} [CommRing R]

section Inside

variable {J : Type*} [AddCommGroup J] [Module R J]

/-- `N ⊇ S` is essential over `S` if every nonzero submodule of `N` meets `S` in a nonzero module. -/
def Essential (S N : Submodule R J) : Prop :=
  S ≤ N ∧ ∀ T ≤ N, T ≠ ⊥ → T ⊓ S ≠ ⊥

/-- Step 1. There is a submodule that is essential over `S` and as large as possible: the union of
a chain of essential submodules is essential. -/
theorem exists_maximal (S : Submodule R J) : ∃ E, Maximal (Essential S) E := by
  obtain ⟨E, -, hE⟩ := zorn_le_nonempty₀ {N | Essential S N} (fun c hc hchain N₀ hN₀ => by
    refine ⟨sSup c, ⟨(hc hN₀).1.trans (le_sSup hN₀), fun T hT hT0 => ?_⟩, fun _ => le_sSup⟩
    obtain ⟨t, ht, ht0⟩ := (Submodule.ne_bot_iff T).1 hT0
    obtain ⟨N, hN, htN⟩ := (Submodule.mem_sSup_of_directed ⟨N₀, hN₀⟩ hchain.directedOn).1 (hT ht)
    have h := (hc hN).2 (T ⊓ N) inf_le_right ((Submodule.ne_bot_iff _).2 ⟨t, ⟨ht, htN⟩, ht0⟩)
    exact fun h' => h (le_bot_iff.1 ((inf_le_inf_right S inf_le_left).trans h'.le)))
    S ⟨le_rfl, fun T hT hT0 => by rwa [inf_eq_left.2 hT]⟩
  exact ⟨E, hE⟩

/-- There is a submodule `C` as large as possible with `C ∩ E = 0`. -/
theorem exists_disjoint (E : Submodule R J) :
    ∃ C, Maximal (fun C : Submodule R J => C ⊓ E = ⊥) C := by
  obtain ⟨C, -, hC⟩ := zorn_le_nonempty₀ {C : Submodule R J | C ⊓ E = ⊥}
    (fun c hc hchain N₀ hN₀ => by
      refine ⟨sSup c, ?_, fun _ => le_sSup⟩
      refine (Submodule.eq_bot_iff _).2 fun t ⟨ht, htE⟩ => ?_
      obtain ⟨N, hN, htN⟩ := (Submodule.mem_sSup_of_directed ⟨N₀, hN₀⟩ hchain.directedOn).1 ht
      exact (Submodule.eq_bot_iff _).1 (hc hN) t ⟨htN, htE⟩)
    ⊥ (bot_inf_eq E)
  exact ⟨C, hC⟩

/-- Every nonzero submodule of `J/C` meets the image of `E`. -/
theorem meets_image {E C : Submodule R J} (hC : Maximal (fun C : Submodule R J => C ⊓ E = ⊥) C)
    {T : Submodule R (J ⧸ C)} (hT : T ≠ ⊥) : ∃ e ∈ E, e ≠ 0 ∧ C.mkQ e ∈ T := by
  by_contra! h
  -- the preimage `C'` of `T` would still satisfy `C' ∩ E = 0`
  have h1 : T.comap C.mkQ ⊓ E = ⊥ := (Submodule.eq_bot_iff _).2 fun e ⟨he, heE⟩ => by
    by_contra he0
    exact h e heE he0 he
  have h2 : C ≤ T.comap C.mkQ := fun x hx => by
    rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero C).2 hx]
    exact T.zero_mem
  have h3 := hC.2 h1 h2
  refine hT ((Submodule.eq_bot_iff _).2 fun t ht => ?_)
  obtain ⟨x, rfl⟩ := C.mkQ_surjective t
  exact (Submodule.Quotient.mk_eq_zero C).2 (h3 ht)

/-- Step 2. In an injective module `J` a maximal essential extension `E` of `S` is a direct
summand: the inverse of `E → J/C` extends to an injective map `J/C → J` with the image `E`. -/
theorem exists_complement (hJ : Module.Baer R J) {S E : Submodule R J}
    (hE : Maximal (Essential S) E) : ∃ C, IsCompl E C := by
  obtain ⟨C, hC⟩ := exists_disjoint E
  have hCE : ∀ x ∈ C, x ∈ E → x = 0 := fun x h1 h2 =>
    (Submodule.eq_bot_iff _).1 hC.1 x ⟨h1, h2⟩
  let φ : E →ₗ[R] J ⧸ C := C.mkQ.comp E.subtype
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun e he => Subtype.ext ?_
    exact hCE e ((Submodule.Quotient.mk_eq_zero C).1 he) e.2
  obtain ⟨g, hg⟩ := hJ.extension_property φ hφ E.subtype
  have hge : ∀ e ∈ E, g (C.mkQ e) = e := fun e he => DFunLike.congr_fun hg ⟨e, he⟩
  -- the kernel of `g` meets the image of `E` only in `0`
  have hginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    obtain ⟨e, he, he0, hek⟩ := meets_image hC hne
    exact he0 ((hge e he).symm.trans hek)
  -- the image of `g` contains `E` and is essential over `S`
  have hEW : E ≤ LinearMap.range g := fun e he => ⟨_, hge e he⟩
  have hW : Essential S (LinearMap.range g) := by
    refine ⟨hE.1.1.trans hEW, fun T hT hT0 => ?_⟩
    obtain ⟨t, ht, ht0⟩ := (Submodule.ne_bot_iff T).1 hT0
    obtain ⟨u, rfl⟩ := hT ht
    have hu : T.comap g ≠ ⊥ :=
      (Submodule.ne_bot_iff _).2 ⟨u, ht, fun h => ht0 (by rw [h, map_zero])⟩
    obtain ⟨e, he, he0, heT⟩ := meets_image hC hu
    rw [Submodule.mem_comap, hge e he] at heT
    have h := hE.1.2 (T ⊓ E) inf_le_right ((Submodule.ne_bot_iff _).2 ⟨e, ⟨heT, he⟩, he0⟩)
    exact fun h' => h (le_bot_iff.1 ((inf_le_inf_right S inf_le_left).trans h'.le))
  have hWE : LinearMap.range g ≤ E := hE.2 hW hEW
  refine ⟨C, disjoint_iff.2 (by rw [inf_comm]; exact hC.1), codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
  intro j _
  have he : g (C.mkQ j) ∈ E := hWE ⟨_, rfl⟩
  have h : C.mkQ j = C.mkQ (g (C.mkQ j)) := hginj (hge _ he).symm
  refine Submodule.mem_sup.2 ⟨g (C.mkQ j), he, j - g (C.mkQ j), ?_, by abel⟩
  exact (Submodule.Quotient.eq C).1 h

/-- Step 2. A direct summand of an injective module is injective: extend with values in `J` and
project to `E`. -/
theorem summand_injective (hJ : Module.Baer R J) {E C : Submodule R J} (h : IsCompl E C) :
    Module.Injective R E := by
  refine ⟨fun A B _ _ _ _ f hf g => ?_⟩
  obtain ⟨k, hk⟩ := hJ.extension_property f hf (E.subtype.comp g)
  refine ⟨(E.projectionOnto C h).comp k, fun a => ?_⟩
  have : k (f a) = (g a : J) := DFunLike.congr_fun hk a
  rw [LinearMap.comp_apply, this, Submodule.projectionOnto_apply_left]

end Inside

/-- The properties of the hull: `E` is injective, contains `S` by `i`, and every nonzero submodule
of `E` meets `S`. -/
structure IsHull {S : Type*} [AddCommGroup S] [Module R S] {E : Type*} [AddCommGroup E] [Module R E]
    (i : S →ₗ[R] E) : Prop where
  injective : Module.Injective R E
  embedding : Function.Injective i
  meets : ∀ N : Submodule R E, N ≠ ⊥ → N ⊓ LinearMap.range i ≠ ⊥

/-- Steps 1 and 2. A hull exists. -/
theorem exists_hull (S : Type v) [AddCommGroup S] [Module R S] :
    ∃ (E : Type (max u v)) (_ : AddCommGroup E) (_ : Module R E) (i : S →ₗ[R] E), IsHull i := by
  obtain ⟨J, _, _, i, hi, hext⟩ := ExactSequences.EnoughInjectives.certificate R S
  have hJ : Module.Baer R J := Module.Baer.of_injective ⟨fun A B _ _ _ _ f hf g => by
    let e := LinearEquiv.ofInjective f hf
    obtain ⟨k, hk⟩ := hext B (LinearMap.range f) (g.comp e.symm.toLinearMap)
    refine ⟨k, fun a => ?_⟩
    have := DFunLike.congr_fun hk (e a)
    simpa [e] using this⟩
  obtain ⟨E, hE⟩ := exists_maximal (LinearMap.range i)
  obtain ⟨C, hC⟩ := exists_complement hJ hE
  have hiE : ∀ s, i s ∈ E := fun s => hE.1.1 ⟨s, rfl⟩
  refine ⟨E, inferInstance, inferInstance, i.codRestrict E hiE, summand_injective hJ hC,
    fun s t h => hi (congrArg Subtype.val h), fun N hN => ?_⟩
  have h1 : N.map E.subtype ≠ ⊥ := fun h => hN <| (Submodule.eq_bot_iff N).2
    fun n hn => Subtype.ext ((Submodule.eq_bot_iff _).1 h n ⟨n, hn, rfl⟩)
  obtain ⟨t, ⟨⟨n, hn, rfl⟩, s, hs⟩, ht0⟩ :=
    (Submodule.ne_bot_iff _).1 (hE.1.2 _ (Submodule.map_subtype_le E N) h1)
  exact (Submodule.ne_bot_iff _).2 ⟨n, ⟨hn, s, Subtype.ext hs⟩, fun h => ht0 (by simp [h])⟩

/-- Step 3. Two hulls are isomorphic by a map that is the identity on `S`. -/
theorem unique_hull {S : Type*} [AddCommGroup S] [Module R S]
    {E E' : Type (max u v)} [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
    {i : S →ₗ[R] E} {i' : S →ₗ[R] E'} (hi : IsHull i) (hi' : IsHull i') :
    ∃ e : E ≃ₗ[R] E', ∀ s, e (i s) = i' s := by
  have hB : Module.Baer R E := Module.Baer.of_injective hi.injective
  have hB' : Module.Baer R E' := Module.Baer.of_injective hi'.injective
  obtain ⟨h, hh⟩ := hB'.extension_property i hi.embedding i'
  have hhi : ∀ s, h (i s) = i' s := DFunLike.congr_fun hh
  -- the kernel of `h` does not meet `S`
  have hinj : Function.Injective h := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    refine hi.meets _ hne ((Submodule.eq_bot_iff _).2 ?_)
    rintro _ ⟨hk, s, rfl⟩
    have : i' s = 0 := (hhi s).symm.trans hk
    rw [(injective_iff_map_eq_zero i').1 hi'.embedding s this, map_zero]
  -- the identity of `h(E) ≅ E` extends to `E'`, with the kernel `C`
  obtain ⟨r, hr⟩ := hB.extension_property h hinj LinearMap.id
  have hrh : ∀ x, r (h x) = x := DFunLike.congr_fun hr
  have hker : LinearMap.ker r = ⊥ := by
    by_contra hne
    refine hi'.meets _ hne ((Submodule.eq_bot_iff _).2 ?_)
    rintro _ ⟨hk, s, rfl⟩
    have h0 : i s = 0 := by
      rw [← hrh (i s), hhi]
      exact hk
    rw [← hhi, h0, map_zero]
  have hsurj : Function.Surjective h := fun y =>
    ⟨r y, LinearMap.ker_eq_bot.1 hker (hrh (r y))⟩
  exact ⟨LinearEquiv.ofBijective h ⟨hinj, hsurj⟩, hhi⟩

/-- If `S` is simple, every nonzero submodule of a hull contains `S`. -/
theorem contains_simple {S : Type*} [AddCommGroup S] [Module R S] [IsSimpleModule R S]
    {E : Type*} [AddCommGroup E] [Module R E] {i : S →ₗ[R] E} (hi : IsHull i)
    {N : Submodule R E} (hN : N ≠ ⊥) : LinearMap.range i ≤ N := by
  obtain ⟨_, ⟨hn, s, rfl⟩, h0⟩ := (Submodule.ne_bot_iff _).1 (hi.meets N hN)
  have hs : N.comap i = ⊤ := (eq_bot_or_eq_top (N.comap i)).resolve_left fun h => by
    have : s ∈ (⊥ : Submodule R S) := h ▸ hn
    rw [(Submodule.mem_bot R).1 this, map_zero] at h0
    exact h0 rfl
  rintro _ ⟨t, rfl⟩
  exact (hs ▸ Submodule.mem_top : t ∈ N.comap i)

/-- `ring.primary.injective-hull.proof`. A simple module `S` lies in an injective module `E` in
which every nonzero submodule meets, and so contains, `S`; and `E` is unique up to an isomorphism
that is the identity on `S`. -/
theorem injectiveHull (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    (∃ (E : Type (max u v)) (_ : AddCommGroup E) (_ : Module R E) (i : S →ₗ[R] E),
      Module.Injective R E ∧ Function.Injective i ∧
      (∀ N : Submodule R E, N ≠ ⊥ → N ⊓ LinearMap.range i ≠ ⊥) ∧
      ∀ N : Submodule R E, N ≠ ⊥ → LinearMap.range i ≤ N) ∧
    ∀ (E E' : Type (max u v)) [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
      (i : S →ₗ[R] E) (i' : S →ₗ[R] E'), IsHull i → IsHull i' →
      ∃ e : E ≃ₗ[R] E', ∀ s, e (i s) = i' s := by
  refine ⟨?_, fun E E' _ _ _ _ i i' h h' => unique_hull.{u, v} h h'⟩
  obtain ⟨E, _, _, i, hi⟩ := exists_hull (R := R) S
  exact ⟨E, _, _, i, hi.injective, hi.embedding, hi.meets, fun N => contains_simple hi⟩

end Arche.Lessons.MissingAlgebra.Primary.InjectiveHull
