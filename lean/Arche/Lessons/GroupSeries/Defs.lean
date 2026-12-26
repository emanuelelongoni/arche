import Mathlib.GroupTheory.IsSubnormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
Definitions for the certificates on series of groups (atoms `grp.series.*`, and the parts of
`grp.solvable.*` and `grp.nilpotent.*` that speak of series). Nothing is proved here except
that the definitions unfold as the atoms say.

A series descends, `G = G₀ ≥ G₁ ≥ ⋯ ≥ Gₙ = 1`, and its terms may repeat.
-/

namespace Arche.Lessons.GroupSeries.Defs

universe u v w

/-- grp.series.subnormal-subgroup: a series `G = G₀ ≥ ⋯ ≥ Gₙ = 1` of length `n`. -/
structure Series (G : Type u) [Group G] where
  length : ℕ
  term : Fin (length + 1) → Subgroup G
  first : term 0 = ⊤
  last : term (Fin.last length) = ⊥
  step : ∀ i : Fin length, term i.succ ≤ term i.castSucc

/-- The factor `H / K` for subgroups `K ⊴ H` of `G`. -/
abbrev Factor {G : Type u} [Group G] (H K : Subgroup G) [(K.subgroupOf H).Normal] : Type u :=
  H ⧸ K.subgroupOf H

/-- `K` is normal in `H`, and the factor `H / K` has the property `P`. -/
def FactorHas {G : Type u} [Group G] (P : ∀ (Q : Type u) [Group Q], Prop) (H K : Subgroup G) :
    Prop :=
  ∃ _ : (K.subgroupOf H).Normal, P (Factor H K)

/-- `K` is normal in `H`, `K'` in `H'`, and the factors `H / K` and `H' / K'` are isomorphic. The
subgroups may lie in two different groups. -/
def FactorIso {G : Type u} {G' : Type v} [Group G] [Group G'] (H K : Subgroup G)
    (H' K' : Subgroup G') : Prop :=
  ∃ (_ : (K.subgroupOf H).Normal) (_ : (K'.subgroupOf H').Normal),
    Nonempty (Factor H K ≃* Factor H' K')

namespace Series

variable {G : Type u} [Group G]

/-- grp.series.subnormal-subgroup: each term is normal in the one before. -/
def IsSubnormal (S : Series G) : Prop :=
  ∀ i : Fin S.length, ((S.term i.succ).subgroupOf (S.term i.castSucc)).Normal

/-- grp.series.subnormal-subgroup: each term is normal in `G`. -/
def IsNormal (S : Series G) : Prop := ∀ i, (S.term i).Normal

/-- No term is repeated. -/
def Strict (S : Series G) : Prop := ∀ i : Fin S.length, S.term i.succ ≠ S.term i.castSucc

/-- The series is subnormal and each of its factors has the property `P`. -/
def FactorsHave (P : ∀ (Q : Type u) [Group Q], Prop) (S : Series G) : Prop :=
  ∀ i : Fin S.length, FactorHas P (S.term i.castSucc) (S.term i.succ)

/-- grp.series.composition-series: a subnormal series with simple factors. -/
def IsComposition (S : Series G) : Prop := S.FactorsHave fun Q _ => IsSimpleGroup Q

/-- grp.series.refinement: `T` refines `S`, term by term and with multiplicity. -/
def Refines (T S : Series G) : Prop :=
  ∃ j : Fin (S.length + 1) → Fin (T.length + 1), StrictMono j ∧ j 0 = 0 ∧
    j (Fin.last _) = Fin.last _ ∧ ∀ i, S.term i = T.term (j i)

/-- grp.series.refinement: some term of the refinement `T` is not a term of `S`. -/
def ProperlyRefines (T S : Series G) : Prop := T.Refines S ∧ ∃ j, ∀ i, T.term j ≠ S.term i

/-- grp.series.refinement: equivalent series, whose factors correspond under a bijection. The two
series may belong to two groups. -/
def Equivalent {G' : Type v} [Group G'] (S : Series G) (T : Series G') : Prop :=
  ∃ σ : Fin S.length ≃ Fin T.length, ∀ i,
    FactorIso (S.term i.castSucc) (S.term i.succ) (T.term (σ i).castSucc) (T.term (σ i).succ)

/-- grp.series.chief-series: a normal series without repetition and without a proper refinement
that is a normal series. -/
def IsChief (S : Series G) : Prop :=
  S.IsNormal ∧ S.Strict ∧ ∀ T : Series G, T.IsNormal → ¬ T.ProperlyRefines S

end Series

section Subgroups

variable {G : Type u} [Group G]

/-- grp.series.chief-series: the pair `K < H` of normal subgroups is a chief factor of `G`. -/
def IsChiefFactor (H K : Subgroup G) : Prop :=
  H.Normal ∧ K.Normal ∧ K < H ∧ ∀ X : Subgroup G, X.Normal → ¬ (K < X ∧ X < H)

/-- grp.series.chief-series: a `G`-isomorphism `H / K ≅ H' / K'`, that is an isomorphism that
commutes with conjugation by every element of `G`. -/
def ChiefIso (H K H' K' : Subgroup G) [H.Normal] [K.Normal] [H'.Normal] [K'.Normal] : Prop :=
  ∃ φ : Factor H K ≃* Factor H' K', ∀ (g : G) (h : H) (h' : H'),
    φ (QuotientGroup.mk h) = QuotientGroup.mk h' →
    φ (QuotientGroup.mk ⟨g * h * g⁻¹, ‹H.Normal›.conj_mem h h.2 g⟩) =
      QuotientGroup.mk ⟨g * h' * g⁻¹, ‹H'.Normal›.conj_mem h' h'.2 g⟩

/-- grp.series.centraliser-of-a-chief-factor: `C_G(H/K)`, as a set. -/
def factorCentraliser (H K : Subgroup G) : Set G := {g | ∀ h ∈ H, g * h * g⁻¹ * h⁻¹ ∈ K}

/-- A minimal normal subgroup of `G`. -/
def MinimalNormal (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N

/-- A maximal normal subgroup of `G`. -/
def MaximalNormal (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊤ ∧ ∀ M : Subgroup G, M.Normal → N ≤ M → M = N ∨ M = ⊤

/-- `G` is the internal direct product of `H` and `K`. -/
def IsDirectProduct (H K : Subgroup G) : Prop := H.Normal ∧ K.Normal ∧ H ⊔ K = ⊤ ∧ H ⊓ K = ⊥

end Subgroups

/-- `H` is a direct factor of `G`. -/
def IsDirectFactor {G : Type u} [Group G] (H : Subgroup G) : Prop := ∃ K, IsDirectProduct H K

/-- grp.solvable.supersolvable-group: a normal series with cyclic factors. -/
def IsSupersolvable (G : Type u) [Group G] : Prop :=
  ∃ S : Series G, S.IsNormal ∧ S.FactorsHave fun Q _ => IsCyclic Q

/-- grp.series.indecomposable-group. -/
def Indecomposable (G : Type u) [Group G] : Prop :=
  Nontrivial G ∧ ¬ ∃ H K : Subgroup G, H ≠ ⊥ ∧ K ≠ ⊥ ∧ IsDirectProduct H K

/-- grp.series.normal-endomorphism: `f` commutes with every inner automorphism. -/
def NormalEnd {G : Type u} [Group G] (f : G →* G) : Prop := ∀ g x, f (g * x * g⁻¹) = g * f x * g⁻¹

/-- grp.series.normal-endomorphism: some power of `f` with `m ≥ 1` is trivial. -/
def NilpotentEnd {G : Type u} [Group G] (f : G →* G) : Prop := ∃ m ≥ 1, ∀ x, f^[m] x = 1

section ChainConditions

variable (G : Type u) [Group G]

/-- grp.series.chain-conditions: ascending sequences of subgroups with the property `P` become
constant. `P` is `True`, `Normal` or `IsSubnormal` for Max, Max-n and Max-sn. -/
def MaxOn (P : Subgroup G → Prop) : Prop :=
  ∀ H : ℕ → Subgroup G, (∀ i, P (H i)) → Monotone H → ∃ n, ∀ i ≥ n, H i = H n

/-- grp.series.chain-conditions: descending sequences of subgroups with the property `P` become
constant. -/
def MinOn (P : Subgroup G → Prop) : Prop :=
  ∀ H : ℕ → Subgroup G, (∀ i, P (H i)) → Antitone H → ∃ n, ∀ i ≥ n, H i = H n

end ChainConditions

section Operators

variable {W : Type w} {G : Type u} [Group G]

/-- grp.series.operator-group: `H` is a `W`-subgroup, where `op w` is the endomorphism of `w`. -/
def Admissible (op : W → G →* G) (H : Subgroup G) : Prop := ∀ w, ∀ h ∈ H, op w h ∈ H

/-- grp.series.operator-composition-series: a subnormal series of `W`-subgroups. -/
def IsOpSeries (op : W → G →* G) (S : Series G) : Prop :=
  S.IsSubnormal ∧ ∀ i, Admissible op (S.term i)

/-- grp.series.operator-composition-series: the factor `H / K` is `W`-simple, in terms of the
subgroups `X` of `G` between `K` and `H`. -/
def OpSimpleFactor (op : W → G →* G) (H K : Subgroup G) : Prop :=
  (K.subgroupOf H).Normal ∧ K < H ∧ ∀ X : Subgroup G, K ≤ X → X ≤ H → (X.subgroupOf H).Normal →
    Admissible op X → X = K ∨ X = H

/-- grp.series.operator-composition-series: a `W`-series with `W`-simple factors. -/
def IsOpComposition (op : W → G →* G) (S : Series G) : Prop :=
  IsOpSeries op S ∧ ∀ i : Fin S.length, OpSimpleFactor op (S.term i.castSucc) (S.term i.succ)

/-- grp.series.operator-group: `H / K` and `H' / K'` are isomorphic by a map that commutes with
the operators. The subgroups may lie in two `W`-groups. -/
def OpFactorIso {G' : Type v} [Group G'] (op : W → G →* G) (op' : W → G' →* G')
    (H K : Subgroup G) (H' K' : Subgroup G') : Prop :=
  ∃ (_ : (K.subgroupOf H).Normal) (_ : (K'.subgroupOf H').Normal) (_ : Admissible op H)
    (_ : Admissible op' H') (φ : Factor H K ≃* Factor H' K'),
    ∀ (w : W) (h : H) (h' : H'), φ (QuotientGroup.mk h) = QuotientGroup.mk h' →
      φ (QuotientGroup.mk ⟨op w h, ‹Admissible op H› w h h.2⟩) =
        QuotientGroup.mk ⟨op' w h', ‹Admissible op' H'› w h' h'.2⟩

end Operators

end Arche.Lessons.GroupSeries.Defs
