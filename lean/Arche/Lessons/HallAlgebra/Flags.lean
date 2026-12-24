import TauCeti.LinearAlgebra.Submodule.CardFinrank
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Counting the subspaces with given intersections with a flag

The number of the subspaces `N` with `dim (N ∩ S_i) = d_i` for a flag `S₀ ≥ S₁ ≥ ⋯` over `𝔽_p` is a
polynomial in `p`.
-/

namespace Arche.Lessons.HallAlgebra.Flags

open Module Polynomial TauCeti
open scoped Classical

attribute [local instance 2000] Fintype.ofFinite

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module (ZMod p) E] [Module (ZMod p) F]

theorem finrank_graph (I : Submodule (ZMod p) E) (f : I →ₗ[ZMod p] F) :
    finrank (ZMod p) (LinearPMap.mk I f).graph = finrank (ZMod p) I := by
  let g : I →ₗ[ZMod p] E × F := I.subtype.prod f
  have hg : Function.Injective g := fun x y h => Subtype.ext (congrArg Prod.fst h)
  have hr : LinearMap.range g = (LinearPMap.mk I f).graph := by
    ext x
    rw [LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, rfl, rfl⟩
    · rintro ⟨y, h1, h2⟩; exact ⟨y, Prod.ext h1 h2⟩
  rw [← hr, LinearMap.finrank_range_of_inj hg]

/-- The subspaces of `E × F` that meet `F` only in `0` are the graphs of the linear maps `I → F` for
the subspaces `I` of `E`. -/
theorem card_graphs [Finite E] [Finite F] (k : ℕ) :
    Nat.card {N : Submodule (ZMod p) (E × F) //
      (∀ x ∈ N, x.1 = 0 → x.2 = 0) ∧ finrank (ZMod p) N = k} =
    gaussianBinomial p (finrank (ZMod p) E) k * p ^ (k * finrank (ZMod p) F) := by
  let Ψ : (Σ I : {I : Submodule (ZMod p) E // finrank (ZMod p) I = k}, I.1 →ₗ[ZMod p] F) →
      {N : Submodule (ZMod p) (E × F) //
        (∀ x ∈ N, x.1 = 0 → x.2 = 0) ∧ finrank (ZMod p) N = k} := fun I =>
    ⟨(LinearPMap.mk I.1.1 I.2).graph, fun x hx h => LinearPMap.graph_fst_eq_zero_snd _ hx h,
      (finrank_graph _ _).trans I.1.2⟩
  have hΨ : Function.Bijective Ψ := by
    constructor
    · rintro ⟨⟨I, hI⟩, f⟩ ⟨⟨J, hJ⟩, g⟩ h
      have h1 := LinearPMap.eq_of_eq_graph (congrArg Subtype.val h)
      cases h1
      rfl
    · rintro ⟨N, hN, hk⟩
      have h1 : N.toLinearPMap.graph = N := Submodule.toLinearPMap_graph_eq N hN
      refine ⟨⟨⟨N.toLinearPMap.domain, ?_⟩, N.toLinearPMap.toFun⟩, Subtype.ext h1⟩
      rw [← hk, ← finrank_graph _ N.toLinearPMap.toFun]
      exact congrArg (fun N : Submodule (ZMod p) (E × F) => finrank (ZMod p) N) h1
  have hc (I : {I : Submodule (ZMod p) E // finrank (ZMod p) I = k}) :
      Nat.card (I.1 →ₗ[ZMod p] F) = p ^ (k * finrank (ZMod p) F) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, finrank_linearMap, I.2]
  have (I : {I : Submodule (ZMod p) E // finrank (ZMod p) I = k}) :
      Finite (I.1 →ₗ[ZMod p] F) :=
    Finite.of_injective (fun f => (f : I.1 → F)) DFunLike.coe_injective
  rw [← Nat.card_congr (Equiv.ofBijective Ψ hΨ), Nat.card_sigma, Finset.sum_congr rfl fun I _ => hc I,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    card_submodule_finrank_eq_gaussianBinomial, ZMod.card]

end

section
variable {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]

/-- The subspaces of dimension `k` that meet `T` only in `0`: choose a complement of `T`. -/
theorem card_disjoint (T : Submodule (ZMod p) V) (k : ℕ) :
    Nat.card {N : Submodule (ZMod p) V // N ⊓ T = ⊥ ∧ finrank (ZMod p) N = k} =
      gaussianBinomial p (finrank (ZMod p) V - finrank (ZMod p) T) k *
        p ^ (k * finrank (ZMod p) T) := by
  obtain ⟨C, hC⟩ := T.exists_isCompl
  have hdim : finrank (ZMod p) C = finrank (ZMod p) V - finrank (ZMod p) T := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    omega
  let e := Submodule.prodEquivOfIsCompl C T hC.symm
  rw [← hdim, ← card_graphs]
  refine (Nat.card_congr (Equiv.subtypeEquiv (Submodule.orderIsoMapComap e).toEquiv fun N => ?_)).symm
  change _ ↔ N.map (e : (C × T) →ₗ[ZMod p] V) ⊓ T = ⊥ ∧ finrank (ZMod p) (N.map (e : _ →ₗ[ZMod p] V)) = k
  rw [LinearEquiv.finrank_map_eq]
  refine and_congr_left fun _ => ?_
  have he (x : C × T) : e x = x.1 + x.2 := Submodule.coe_prodEquivOfIsCompl' C T hC.symm x
  rw [Submodule.eq_bot_iff]
  constructor
  · rintro h _ ⟨⟨x, hx, rfl⟩, hT⟩
    have hT' : e x ∈ T := hT
    have h1 : x.1 = 0 := by
      rw [he] at hT'
      have h2 : (x.1 : V) ∈ T := by simpa using T.sub_mem hT' x.2.2
      exact Subtype.ext ((Submodule.disjoint_def.1 hC.symm.disjoint) _ x.1.2 h2)
    change e x = 0
    rw [show x = 0 from Prod.ext h1 (h x hx h1), map_zero]
  · intro h x hx h1
    have h2 : e x = 0 := h _ ⟨⟨x, hx, rfl⟩, by
      change e x ∈ T
      rw [he, h1, ZeroMemClass.coe_zero, zero_add]; exact x.2.2⟩
    rw [(e.map_eq_zero_iff).1 h2]; rfl

/-- The subspaces `N` with a given intersection `N'` with `T`, whose image in `V / T` has the
dimension `k`. -/
theorem card_extend (T N' : Submodule (ZMod p) V) (h : N' ≤ T) (k : ℕ) :
    Nat.card {N : Submodule (ZMod p) V // N ⊓ T = N' ∧
      finrank (ZMod p) N = finrank (ZMod p) N' + k} =
      gaussianBinomial p (finrank (ZMod p) V - finrank (ZMod p) T) k *
        p ^ (k * (finrank (ZMod p) T - finrank (ZMod p) N')) := by
  have hmap (N : Submodule (ZMod p) V) (hN : N' ≤ N) :
      finrank (ZMod p) (N.map N'.mkQ) + finrank (ZMod p) N' = finrank (ZMod p) N := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (N'.mkQ.comp N.subtype)
    rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, Submodule.ker_mkQ] at h1
    rwa [(Submodule.comapSubtypeEquivOfLe hN).finrank_eq] at h1
  have hT := hmap T h
  have hV := N'.finrank_quotient_add_finrank
  have hle := Submodule.finrank_le T
  have h1 := card_disjoint (T.map N'.mkQ) k
  rw [show finrank (ZMod p) (V ⧸ N') - finrank (ZMod p) (T.map N'.mkQ) =
      finrank (ZMod p) V - finrank (ZMod p) T by omega,
    show finrank (ZMod p) (T.map N'.mkQ) = finrank (ZMod p) T - finrank (ZMod p) N' by omega] at h1
  rw [← h1]
  have hcm (L : Submodule (ZMod p) (V ⧸ N')) : (L.comap N'.mkQ).map N'.mkQ = L :=
    Submodule.map_comap_eq_of_surjective N'.mkQ_surjective L
  have hN'c (L : Submodule (ZMod p) (V ⧸ N')) : N' ≤ L.comap N'.mkQ := fun x hx => by
    rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N').2 hx]
    exact L.zero_mem
  have hmc (N : Submodule (ZMod p) V) (hN : N' ≤ N) : (N.map N'.mkQ).comap N'.mkQ = N := by
    rw [Submodule.comap_map_mkQ, sup_eq_right.2 hN]
  have hinf (L : Submodule (ZMod p) (V ⧸ N')) :
      L ⊓ T.map N'.mkQ = ⊥ ↔ L.comap N'.mkQ ⊓ T = N' := by
    have h2 : (L ⊓ T.map N'.mkQ).comap N'.mkQ = L.comap N'.mkQ ⊓ T := by
      rw [Submodule.comap_inf, hmc T h]
    rw [← h2]
    constructor
    · intro h3; rw [h3, Submodule.comap_bot, Submodule.ker_mkQ]
    · intro h3
      rw [← hcm (L ⊓ _), h3, LinearMap.le_ker_iff_map.1 (by rw [Submodule.ker_mkQ])]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun L => ⟨L.1.comap N'.mkQ, (hinf _).1 L.2.1, ?_⟩)
    ⟨fun L L' h2 => ?_, fun N => ?_⟩)
  · have := hmap _ (hN'c L.1)
    rw [hcm, L.2.2] at this
    omega
  · have h3 := congrArg (Submodule.map N'.mkQ) (congrArg Subtype.val h2)
    exact Subtype.ext (by rwa [hcm, hcm] at h3)
  · have hN : N' ≤ N.1 := N.2.1.symm.le.trans inf_le_left
    refine ⟨⟨N.1.map N'.mkQ, (hinf _).2 (by rw [hmc _ hN]; exact N.2.1), ?_⟩, Subtype.ext (hmc _ hN)⟩
    have h3 := hmap N.1 hN
    have h4 := N.2.2
    omega

end

/-- The polynomial for the flag: `N ∩ S_i` is chosen step by step, beginning with large `i`. -/
theorem flag_polynomial (n : ℕ) : ∀ s d : ℕ → ℕ, ∃ f : ℤ[X], ∀ (p : ℕ) [Fact p.Prime] (V : Type)
    [AddCommGroup V] [Module (ZMod p) V] [Finite V] (T : ℕ → Submodule (ZMod p) V), T 0 = ⊤ →
    Antitone T → T n = ⊥ → (∀ i, finrank (ZMod p) (T i) = s i) →
    (Nat.card {N : Submodule (ZMod p) V // ∀ i, finrank (ZMod p) ↥(N ⊓ T i) = d i} : ℤ) =
      f.eval (p : ℤ) := by
  induction n with
  | zero =>
    intro s d
    refine ⟨if ∀ i, d i = 0 then 1 else 0, fun p _ V _ _ _ T h0 hT hn _ => ?_⟩
    have hb (N : Submodule (ZMod p) V) (i : ℕ) : finrank (ZMod p) ↥(N ⊓ T i) = 0 := by
      have : N ⊓ T i = ⊥ := le_bot_iff.1 (inf_le_right.trans ((hT (Nat.zero_le i)).trans_eq hn))
      rw [this, finrank_bot]
    simp only [hb]
    have hV : Subsingleton (Submodule (ZMod p) V) := subsingleton_of_bot_eq_top (hn.symm.trans h0)
    split_ifs with h
    · have : Unique {N : Submodule (ZMod p) V // ∀ i, 0 = d i} :=
        { default := ⟨⊥, fun i => (h i).symm⟩, uniq := fun N => Subsingleton.elim _ _ }
      rw [Nat.card_unique]; simp
    · have : IsEmpty {N : Submodule (ZMod p) V // ∀ i, 0 = d i} :=
        ⟨fun N => h fun i => (N.2 i).symm⟩
      rw [Nat.card_of_isEmpty]; simp
  | succ n ih =>
    intro s d
    obtain ⟨f, hf⟩ := ih (fun i => s (i + 1)) fun i => d (i + 1)
    by_cases hd : d 1 ≤ d 0
    swap
    · refine ⟨0, fun p _ V _ _ _ T h0 hT _ _ => ?_⟩
      have : IsEmpty {N : Submodule (ZMod p) V // ∀ i, finrank (ZMod p) ↥(N ⊓ T i) = d i} :=
        ⟨fun N => hd (by
          rw [← N.2 0, ← N.2 1]
          exact Submodule.finrank_mono (inf_le_inf_left _ (hT (Nat.zero_le 1))))⟩
      rw [Nat.card_of_isEmpty]; simp
    refine ⟨f * ((gaussianPoly (s 0 - s 1) (d 0 - d 1)).map (Nat.castRingHom ℤ) *
      X ^ ((d 0 - d 1) * (s 1 - d 1))), fun p _ V _ _ _ T h0 hT hn hs => ?_⟩
    let W := T 1
    let T' : ℕ → Submodule (ZMod p) W := fun i => (T (i + 1)).comap W.subtype
    have hle (i : ℕ) : T (i + 1) ≤ W := hT (by omega)
    have hmT (i : ℕ) : (T' i).map W.subtype = T (i + 1) := by
      rw [Submodule.map_comap_subtype, inf_eq_right.2 (hle i)]
    have hfr (L : Submodule (ZMod p) W) : finrank (ZMod p) (L.map W.subtype) = finrank (ZMod p) L :=
      (Submodule.equivMapOfInjective _ W.subtype_injective L).finrank_eq.symm
    have hY := hf p W T' (Submodule.comap_subtype_self _)
      (fun i j h => Submodule.comap_mono (hT (by omega)))
      (by change (T (n + 1)).comap W.subtype = ⊥
          rw [hn, Submodule.comap_bot, Submodule.ker_subtype])
      (fun i => by rw [← hfr, hmT, hs])
    -- the intersections with `S_i` for `i ≥ 1` only depend on `N ∩ S₁`
    have hfr' (L : Submodule (ZMod p) W) (i : ℕ) :
        finrank (ZMod p) ↥(L ⊓ T' i) = finrank (ZMod p) ↥(L.map W.subtype ⊓ T (i + 1)) := by
      rw [← hfr, Submodule.map_inf _ W.subtype_injective, hmT]
    have hcomap (N : Submodule (ZMod p) V) : (N.comap W.subtype).map W.subtype = N ⊓ W := by
      rw [Submodule.map_comap_subtype, inf_comm]
    let g : {N : Submodule (ZMod p) V // ∀ i, finrank (ZMod p) ↥(N ⊓ T i) = d i} →
        {L : Submodule (ZMod p) W // ∀ i, finrank (ZMod p) ↥(L ⊓ T' i) = d (i + 1)} := fun N =>
      ⟨N.1.comap W.subtype, fun i => by
        rw [hfr', hcomap, inf_assoc, inf_eq_right.2 (hle i), N.2]⟩
    have hfib (L : {L : Submodule (ZMod p) W // ∀ i, finrank (ZMod p) ↥(L ⊓ T' i) = d (i + 1)}) :
        Nat.card {N // g N = L} =
          gaussianBinomial p (s 0 - s 1) (d 0 - d 1) * p ^ ((d 0 - d 1) * (s 1 - d 1)) := by
      have hL : finrank (ZMod p) (L.1.map W.subtype) = d 1 := by
        rw [← L.2 0, hfr', inf_eq_left.2 (Submodule.map_subtype_le W L.1)]
      have hV : finrank (ZMod p) V = s 0 := by rw [← hs, h0, finrank_top]
      have h := card_extend W (L.1.map W.subtype) (Submodule.map_subtype_le W L.1) (d 0 - d 1)
      rw [hL, hV, show finrank (ZMod p) W = s 1 from hs 1, Nat.add_sub_cancel' hd] at h
      rw [← h]
      refine Nat.card_congr
        { toFun := fun N => ⟨N.1.1, ?_, ?_⟩
          invFun := fun N => ⟨⟨N.1, fun i => ?_⟩, ?_⟩
          left_inv := fun N => rfl
          right_inv := fun N => rfl }
      · rw [← hcomap]
        exact congrArg (fun L => L.1.map W.subtype) N.2
      · have := N.1.2 0
        rwa [h0, inf_top_eq] at this
      · rcases i with - | i
        · rw [h0, inf_top_eq]; exact N.2.2
        · rw [← inf_eq_right.2 (hle i), ← inf_assoc, N.2.1, ← hfr', L.2]
      · refine Subtype.ext (Submodule.map_injective_of_injective W.subtype_injective ?_)
        change (N.1.comap W.subtype).map W.subtype = _
        rw [hcomap, N.2.1]
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma,
      Finset.sum_congr rfl fun L _ => hfib L, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, Nat.cast_mul, hY, eval_mul, eval_mul, eval_pow, eval_X]
    congr 1
    push_cast
    congr 1
    rw [gaussianBinomial_def, eval_map, eval₂_at_natCast, coe_aeval_eq_eval]
    rfl

end Arche.Lessons.HallAlgebra.Flags
