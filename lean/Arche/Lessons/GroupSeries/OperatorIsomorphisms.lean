import Arche.Lessons.GroupSeries.FactorTools
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
The isomorphism theorems for groups with operators. A `W`-group is a group `G` with a map
`op : W → G →* G`; `Admissible op H` says that `H` is a `W`-subgroup.
-/

namespace Arche.Lessons.GroupSeries.OperatorIsomorphisms

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open scoped Pointwise

universe u v w x

section Definitions

variable {W : Type w} {G : Type u} [Group G] {H : Type v} [Group H]

/-- grp.series.operator-group: the operators restricted to a `W`-subgroup. -/
def subOp (op : W → G →* G) (A : Subgroup G) (hA : Admissible op A) : W → A →* A := fun w =>
  ((op w).comp A.subtype).codRestrict A fun a => hA w a a.2

@[simp] theorem subOp_coe (op : W → G →* G) (A : Subgroup G) (hA : Admissible op A) (w : W)
    (a : A) : (subOp op A hA w a : G) = op w a := rfl

/-- Part 2: `w(xN) = w(x)N` is a well-defined endomorphism of `G / N`, because `x⁻¹y ∈ N` gives
`w(x)⁻¹w(y) = w(x⁻¹y) ∈ N`. -/
def quotOp (op : W → G →* G) (N : Subgroup G) [N.Normal] (hN : Admissible op N) :
    W → G ⧸ N →* G ⧸ N := fun w =>
  MonoidHom.mk' (Quotient.map' (op w) fun x y h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    rw [← map_inv, ← map_mul]
    exact hN w _ h) (by
    intro a b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    exact congrArg (QuotientGroup.mk (s := N)) (map_mul (op w) x y))

@[simp] theorem quotOp_mk (op : W → G →* G) (N : Subgroup G) [N.Normal] (hN : Admissible op N)
    (w : W) (g : G) : quotOp op N hN w (QuotientGroup.mk g) = QuotientGroup.mk (op w g) := rfl

/-- grp.series.operator-group: `f` is a `W`-homomorphism. -/
def IsOpHom (op : W → G →* G) (op' : W → H →* H) (f : G →* H) : Prop :=
  ∀ w x, f (op w x) = op' w (f x)

/-- grp.series.operator-composition-series: `G` is `W`-simple. -/
def IsOpSimple (op : W → G →* G) : Prop :=
  Nontrivial G ∧ ∀ N : Subgroup G, N.Normal → Admissible op N → N = ⊥ ∨ N = ⊤

/-- grp.series.operator-composition-series: `M` is a maximal normal `W`-subgroup. -/
def IsMaximalNormalOp (op : W → G →* G) (M : Subgroup G) : Prop :=
  M.Normal ∧ Admissible op M ∧ M ≠ ⊤ ∧
    ∀ K : Subgroup G, K.Normal → Admissible op K → ¬ (M < K ∧ K < ⊤)

/-- `xD ↦ xP`, for `x ∈ C`, is a well-defined `W`-isomorphism `C / D → A / P`, for `W`-subgroups
`D ⊴ C` and `P ⊴ A` of `G` with `C ≤ A`. -/
def InclusionIso (op : W → G →* G) (C D A P : Subgroup G) : Prop :=
  D ≤ C ∧ P ≤ A ∧ Admissible op D ∧ Admissible op P ∧ ∃ hCA : C ≤ A,
  ∃ (_ : (D.subgroupOf C).Normal) (_ : (P.subgroupOf A).Normal) (_ : Admissible op C)
    (_ : Admissible op A) (φ : Factor C D ≃* Factor A P),
    (∀ x : C, φ (QuotientGroup.mk x) = QuotientGroup.mk ⟨x, hCA x.2⟩) ∧
    ∀ (w : W) (h : C) (h' : A), φ (QuotientGroup.mk h) = QuotientGroup.mk h' →
      φ (QuotientGroup.mk ⟨op w h, ‹Admissible op C› w h h.2⟩) =
        QuotientGroup.mk ⟨op w h', ‹Admissible op A› w h' h'.2⟩

end Definitions

section Factors

variable {W : Type w} {G : Type u} [Group G] {G' : Type v} [Group G'] {G'' : Type x} [Group G'']
  {op : W → G →* G} {op' : W → G' →* G'} {op'' : W → G'' →* G''}

theorem admissible_top : Admissible op ⊤ := fun _ _ _ => trivial

theorem admissible_bot : Admissible op ⊥ := fun w h hh => by
  rw [Subgroup.mem_bot.1 hh, map_one]; exact one_mem _

theorem admissible_inf {A B : Subgroup G} (hA : Admissible op A) (hB : Admissible op B) :
    Admissible op (A ⊓ B) := fun w h hh => ⟨hA w h hh.1, hB w h hh.2⟩

theorem admissible_iff_le_comap {A : Subgroup G} :
    Admissible op A ↔ ∀ w, A ≤ A.comap (op w) := Iff.rfl

theorem admissible_sSup {F : Set (Subgroup G)} (h : ∀ A ∈ F, Admissible op A) :
    Admissible op (sSup F) := fun w => by
  change sSup F ≤ (sSup F).comap (op w)
  exact sSup_le fun A hA a ha => le_sSup hA (h A hA w a ha)

theorem admissible_sup {A B : Subgroup G} (hA : Admissible op A) (hB : Admissible op B) :
    Admissible op (A ⊔ B) := by
  rw [← sSup_pair]
  exact admissible_sSup (by rintro C (rfl | rfl) <;> assumption)

theorem admissible_map {f : G →* G'} (hf : IsOpHom op op' f) {A : Subgroup G}
    (hA : Admissible op A) : Admissible op' (A.map f) := by
  rintro w _ ⟨a, ha, rfl⟩
  exact ⟨op w a, hA w a ha, hf w a⟩

theorem admissible_comap {f : G →* G'} (hf : IsOpHom op op' f) {B : Subgroup G'}
    (hB : Admissible op' B) : Admissible op (B.comap f) := fun w g hg => by
  rw [Subgroup.mem_comap, hf]; exact hB w _ hg

theorem admissible_ker {f : G →* G'} (hf : IsOpHom op op' f) : Admissible op f.ker :=
  admissible_comap hf admissible_bot

theorem admissible_range {f : G →* G'} (hf : IsOpHom op op' f) : Admissible op' f.range := by
  rw [MonoidHom.range_eq_map]; exact admissible_map hf admissible_top

theorem subtype_isOpHom {A : Subgroup G} (hA : Admissible op A) :
    IsOpHom (subOp op A hA) op A.subtype := fun _ _ => rfl

theorem mk'_isOpHom {N : Subgroup G} [N.Normal] (hN : Admissible op N) :
    IsOpHom op (quotOp op N hN) (QuotientGroup.mk' N) := fun _ _ => rfl

/-- The first isomorphism theorem for factors: a homomorphism `φ : H → H'` that commutes with the
operators, is onto modulo `K'` and has `K` as preimage of `K'`. -/
theorem exists_iso_of_hom {H K : Subgroup G} {H' K' : Subgroup G'}
    (hn : (K'.subgroupOf H').Normal) (hH : Admissible op H) (hH' : Admissible op' H')
    (hK' : Admissible op' K') (φ : H →* H')
    (hφ : ∀ (w : W) (x : H), φ ⟨op w x, hH w x x.2⟩ = ⟨op' w (φ x), hH' w _ (φ x).2⟩)
    (hs : ∀ y : H', ∃ x : H, y⁻¹ * φ x ∈ K'.subgroupOf H')
    (hk : ∀ x : H, (x : G) ∈ K ↔ (φ x : G') ∈ K') :
    ∃ (_ : (K.subgroupOf H).Normal) (e : Factor H K ≃* Factor H' K'),
      (∀ x, e (QuotientGroup.mk x) = QuotientGroup.mk (φ x)) ∧
      ∀ (w : W) (h : H) (h' : H'), e (QuotientGroup.mk h) = QuotientGroup.mk h' →
        e (QuotientGroup.mk ⟨op w h, hH w h h.2⟩) = QuotientGroup.mk ⟨op' w h', hH' w h' h'.2⟩ := by
  let ψ : H →* H' ⧸ K'.subgroupOf H' := (QuotientGroup.mk' _).comp φ
  have hψ : ψ.ker = K.subgroupOf H := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, hk]
    exact QuotientGroup.eq_one_iff _
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x, hx⟩ := hs y
    exact ⟨x, (QuotientGroup.eq.2 hx).symm⟩
  have hK : (K.subgroupOf H).Normal := hψ ▸ ψ.normal_ker
  have he : ∀ x : H, ((QuotientGroup.quotientMulEquivOfEq hψ.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj)) (QuotientGroup.mk x) =
        QuotientGroup.mk (φ x) := fun _ => rfl
  refine ⟨hK, _, he, fun w h h' e => ?_⟩
  rw [he] at e ⊢
  rw [hφ]
  have := hK' w _ (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e))
  refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
  simpa using this

theorem opFactorIso_of_hom {H K : Subgroup G} {H' K' : Subgroup G'}
    (hn : (K'.subgroupOf H').Normal) (hH : Admissible op H) (hH' : Admissible op' H')
    (hK' : Admissible op' K') (φ : H →* H')
    (hφ : ∀ (w : W) (x : H), φ ⟨op w x, hH w x x.2⟩ = ⟨op' w (φ x), hH' w _ (φ x).2⟩)
    (hs : ∀ y : H', ∃ x : H, y⁻¹ * φ x ∈ K'.subgroupOf H')
    (hk : ∀ x : H, (x : G) ∈ K ↔ (φ x : G') ∈ K') : OpFactorIso op op' H K H' K' :=
  let ⟨a, e, _, h⟩ := exists_iso_of_hom hn hH hH' hK' φ hφ hs hk
  ⟨a, hn, hH, hH', e, h⟩

theorem factorIso_of_op {H K : Subgroup G} {H' K' : Subgroup G'}
    (h : OpFactorIso op op' H K H' K') : FactorIso H K H' K' :=
  let ⟨a, b, _, _, e, _⟩ := h; ⟨a, b, ⟨e⟩⟩

theorem opFactorIso_refl {H K : Subgroup G} (h : (K.subgroupOf H).Normal) (hH : Admissible op H)
    (hK : Admissible op K) : OpFactorIso op op H K H K :=
  opFactorIso_of_hom h hH hH hK (MonoidHom.id H) (fun _ _ => rfl)
    (fun y => ⟨y, by rw [MonoidHom.id_apply, inv_mul_cancel]; exact one_mem _⟩) fun _ => Iff.rfl

theorem opFactorIso_symm {H K : Subgroup G} {H' K' : Subgroup G'}
    (h : OpFactorIso op op' H K H' K') : OpFactorIso op' op H' K' H K :=
  let ⟨a, b, c, d, e, h⟩ := h
  ⟨b, a, d, c, e.symm, fun w x y hxy => by
    rw [MulEquiv.symm_apply_eq] at hxy ⊢
    exact (h w y x hxy.symm).symm⟩

theorem opFactorIso_trans {H K : Subgroup G} {H' K' : Subgroup G'} {H'' K'' : Subgroup G''}
    (h : OpFactorIso op op' H K H' K') (h' : OpFactorIso op' op'' H' K' H'' K'') :
    OpFactorIso op op'' H K H'' K'' :=
  let ⟨a, _, c, _, e, h⟩ := h
  let ⟨_, b', _, d', e', h'⟩ := h'
  ⟨a, b', c, d', e.trans e', fun w x z hxz => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (e (QuotientGroup.mk x))
    rw [MulEquiv.trans_apply, ← hy] at hxz
    rw [MulEquiv.trans_apply, h w x y hy.symm]
    exact h' w y z hxz⟩

theorem opFactorIso_congr {H K L M : Subgroup G} {H' K' L' M' : Subgroup G'}
    (h : OpFactorIso op op' H K H' K') (h₁ : H = L) (h₂ : K = M) (h₃ : H' = L') (h₄ : K' = M') :
    OpFactorIso op op' L M L' M' := by subst h₁ h₂ h₃ h₄; exact h

theorem opFactorIso_of_inclusion {C D A P : Subgroup G} (h : InclusionIso op C D A P) :
    OpFactorIso op op C D A P :=
  let ⟨_, _, _, _, _, a, b, c, d, φ, _, h⟩ := h; ⟨a, b, c, d, φ, h⟩

/-- Part 4 in the form used for factors: `L / (L ⊓ K) ≅ H / K` when `H = KL`. -/
theorem inclusionIso_second {H K L : Subgroup G} (hn : (K.subgroupOf H).Normal) (hK : K ≤ H)
    (hL : L ≤ H) (hs : H ≤ K ⊔ L) (aK : Admissible op K) (aL : Admissible op L)
    (aH : Admissible op H) : InclusionIso op L (L ⊓ K) H K := by
  obtain ⟨a, e, h, h'⟩ := exists_iso_of_hom (K := L ⊓ K) hn aL aH aK (Subgroup.inclusion hL)
    (fun _ _ => rfl) (by
      rintro ⟨y, hy⟩
      obtain ⟨k, hk, l, hl, rfl⟩ := (mem_sup_of_normal hn hK hL).1 (hs hy)
      refine ⟨⟨l, hl⟩, Subgroup.mem_subgroupOf.2 ?_⟩
      have := normal_iff.1 hn l⁻¹ (inv_mem (hL hl)) k⁻¹ (inv_mem hk) (inv_mem (hK hk))
      simpa [mul_assoc] using this) (fun x => by simp)
  exact ⟨inf_le_left, hK, admissible_inf aL aK, aK, hL, a, hn, aL, aH, e, h, h'⟩

/-- Dedekind's law and the normality part of the butterfly lemma: `A*(A ∩ B*) ⊴ A*(A ∩ B)`, and
`A*(A ∩ B*) ∩ (A ∩ B) = (A* ∩ B)(A ∩ B*)`. -/
theorem wing {A A' B B' : Subgroup G} (hA' : A' ≤ A) (hB' : B' ≤ B)
    (hA : (A'.subgroupOf A).Normal) (hB : (B'.subgroupOf B).Normal) :
    ((A' ⊔ A ⊓ B').subgroupOf (A' ⊔ A ⊓ B)).Normal ∧
      A ⊓ B ⊓ (A' ⊔ A ⊓ B') = A' ⊓ B ⊔ A ⊓ B' := by
  have hle : A ⊓ B' ≤ A ⊓ B := inf_le_inf_left _ hB'
  have key : ∀ g ∈ A ⊓ B, ∀ x ∈ A' ⊔ A ⊓ B', g * x * g⁻¹ ∈ A' ⊔ A ⊓ B' := by
    intro g hg x hx
    obtain ⟨y, hy, l, hl, rfl⟩ := (mem_sup_of_normal hA hA' inf_le_left).1 hx
    have e : g * (y * l) * g⁻¹ = (g * y * g⁻¹) * (g * l * g⁻¹) := by group
    rw [e]
    exact mul_mem (Subgroup.mem_sup_left (normalIn_iff.1 hA g hg.1 y hy (hA' hy)))
      (Subgroup.mem_sup_right ⟨A.mul_mem (A.mul_mem hg.1 hl.1) (A.inv_mem hg.1),
        normalIn_iff.1 hB g hg.2 l hl.2 (hB' hl.2)⟩)
  refine ⟨?_, le_antisymm ?_ (sup_le (le_inf (inf_le_inf_right _ hA')
    (inf_le_left.trans le_sup_left)) (le_inf hle le_sup_right))⟩
  · rw [Subgroup.normal_subgroupOf_iff_le_normalizer (sup_le_sup_left hle A')]
    refine sup_le (le_sup_left.trans Subgroup.le_normalizer) fun g hg => ?_
    refine Subgroup.mem_normalizer_iff.2 fun x => ⟨key g hg x, fun hx => ?_⟩
    simpa [mul_assoc] using key g⁻¹ (inv_mem hg) _ hx
  · rintro x ⟨hx, hx'⟩
    obtain ⟨y, hy, l, hl, rfl⟩ := (mem_sup_of_normal hA hA' inf_le_left).1 hx'
    exact mul_mem (Subgroup.mem_sup_left ⟨hy, (B.mul_mem_cancel_right (hB' hl.2)).1 hx.2⟩)
      (Subgroup.mem_sup_right hl)

/-- One half of part 7: `C / D ≅ A*(A ∩ B) / A*(A ∩ B*)` with `C = A ∩ B` and
`D = (A* ∩ B)(A ∩ B*)`, by part 4. -/
theorem wingIso {A A' B B' : Subgroup G} (hA' : A' ≤ A) (hB' : B' ≤ B)
    (hA : (A'.subgroupOf A).Normal) (hB : (B'.subgroupOf B).Normal) (aA : Admissible op A)
    (aA' : Admissible op A') (aB : Admissible op B) (aB' : Admissible op B') :
    InclusionIso op (A ⊓ B) (A' ⊓ B ⊔ A ⊓ B') (A' ⊔ A ⊓ B) (A' ⊔ A ⊓ B') := by
  obtain ⟨hn, e⟩ := wing hA' hB' hA hB
  rw [← e]
  exact inclusionIso_second hn (sup_le_sup_left (inf_le_inf_left _ hB') _) le_sup_right
    (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
    (admissible_sup aA' (admissible_inf aA aB')) (admissible_inf aA aB)
    (admissible_sup aA' (admissible_inf aA aB))

end Factors

section Theorem

variable {W : Type w} {G : Type u} [Group G] {H : Type v} [Group H]

/-- grp.series.operator-isomorphism-theorems: the claim, for `W`-groups `G` and `H`. The subgroup
generated by a family is `sSup`, and `K / N` is the image of `K` in `G ⧸ N`. -/
structure Claim (op : W → G →* G) (op' : W → H →* H) : Prop where
  /-- Part 1. -/
  intersection : ∀ F : Set (Subgroup G), (∀ A ∈ F, Admissible op A) → Admissible op (sInf F)
  product : ∀ A B P : Subgroup G, Admissible op A → Admissible op B →
    (P : Set G) = (A : Set G) * (B : Set G) → Admissible op P
  generated : ∀ F : Set (Subgroup G), (∀ A ∈ F, Admissible op A) → Admissible op (sSup F)
  image : ∀ f : G →* H, IsOpHom op op' f → ∀ A, Admissible op A → Admissible op' (A.map f)
  preimage : ∀ f : G →* H, IsOpHom op op' f → ∀ B, Admissible op' B → Admissible op (B.comap f)
  kernel : ∀ f : G →* H, IsOpHom op op' f → f.ker.Normal ∧ Admissible op f.ker
  /-- Part 2. -/
  quotient : ∀ (N : Subgroup G) [N.Normal] (hN : Admissible op N),
    (∀ w (g : G), quotOp op N hN w (QuotientGroup.mk g) = QuotientGroup.mk (op w g)) ∧
    IsOpHom op (quotOp op N hN) (QuotientGroup.mk' N)
  /-- Part 3. -/
  first : ∀ (f : G →* H) (_ : IsOpHom op op' f) (hk : Admissible op f.ker)
    (hr : Admissible op' f.range), ∃ φ : G ⧸ f.ker ≃* f.range,
      (∀ g : G, (φ (QuotientGroup.mk g) : H) = f g) ∧
      IsOpHom (quotOp op f.ker hk) (subOp op' f.range hr) φ.toMonoidHom
  /-- Part 4. -/
  second : ∀ A B : Subgroup G, Admissible op A → Admissible op B →
    (∀ a ∈ A, a ∈ Subgroup.normalizer (B : Set G)) →
    ((A ⊔ B : Subgroup G) : Set G) = (A : Set G) * (B : Set G) ∧ Admissible op (A ⊔ B) ∧
    (B.subgroupOf (A ⊔ B)).Normal ∧ ((A ⊓ B).subgroupOf A).Normal ∧ Admissible op (A ⊓ B) ∧
    InclusionIso op A (A ⊓ B) (A ⊔ B) B
  /-- Part 5. -/
  third : ∀ (N K : Subgroup G) [N.Normal] [K.Normal] (hN : Admissible op N)
    (hK : Admissible op K), N ≤ K →
    ∃ (_ : (K.map (QuotientGroup.mk' N)).Normal)
      (h : Admissible (quotOp op N hN) (K.map (QuotientGroup.mk' N)))
      (φ : (G ⧸ N) ⧸ K.map (QuotientGroup.mk' N) ≃* G ⧸ K),
      (∀ g : G, φ (QuotientGroup.mk (QuotientGroup.mk g : G ⧸ N)) = QuotientGroup.mk g) ∧
      IsOpHom (quotOp (quotOp op N hN) _ h) (quotOp op K hK) φ.toMonoidHom
  /-- Part 6. -/
  correspondence : ∀ (N : Subgroup G) [N.Normal] (hN : Admissible op N),
    Set.BijOn (fun K => K.map (QuotientGroup.mk' N)) {K | N ≤ K ∧ Admissible op K}
      {L | Admissible (quotOp op N hN) L} ∧
    (∀ K K' : Subgroup G, N ≤ K → N ≤ K' →
      (K ≤ K' ↔ K.map (QuotientGroup.mk' N) ≤ K'.map (QuotientGroup.mk' N))) ∧
    ∀ K : Subgroup G, N ≤ K → (K.Normal ↔ (K.map (QuotientGroup.mk' N)).Normal)
  maximal : ∀ (M : Subgroup G) [M.Normal] (hM : Admissible op M),
    IsMaximalNormalOp op M ↔ IsOpSimple (quotOp op M hM)
  /-- Part 7. That the six subgroups are `W`-subgroups, the normality in each pair and the rule
  `xD ↦ xP` of each isomorphism are part of `InclusionIso`. -/
  butterfly : ∀ A A' B B' : Subgroup G, A' ≤ A → B' ≤ B → (A'.subgroupOf A).Normal →
    (B'.subgroupOf B).Normal → Admissible op A → Admissible op A' → Admissible op B →
    Admissible op B' →
    ((A' ⊔ A ⊓ B : Subgroup G) : Set G) = (A' : Set G) * ((A ⊓ B : Subgroup G) : Set G) ∧
    ((A' ⊔ A ⊓ B' : Subgroup G) : Set G) = (A' : Set G) * ((A ⊓ B' : Subgroup G) : Set G) ∧
    ((B' ⊔ A ⊓ B : Subgroup G) : Set G) = (B' : Set G) * ((A ⊓ B : Subgroup G) : Set G) ∧
    ((B' ⊔ A' ⊓ B : Subgroup G) : Set G) = (B' : Set G) * ((A' ⊓ B : Subgroup G) : Set G) ∧
    ((A' ⊓ B ⊔ A ⊓ B' : Subgroup G) : Set G) =
      ((A' ⊓ B : Subgroup G) : Set G) * ((A ⊓ B' : Subgroup G) : Set G) ∧
    InclusionIso op (A ⊓ B) (A' ⊓ B ⊔ A ⊓ B') (A' ⊔ A ⊓ B) (A' ⊔ A ⊓ B') ∧
    InclusionIso op (A ⊓ B) (A' ⊓ B ⊔ A ⊓ B') (B' ⊔ A ⊓ B) (B' ⊔ A' ⊓ B) ∧
    OpFactorIso op op (A' ⊔ A ⊓ B) (A' ⊔ A ⊓ B') (A ⊓ B) (A' ⊓ B ⊔ A ⊓ B') ∧
    OpFactorIso op op (A ⊓ B) (A' ⊓ B ⊔ A ⊓ B') (B' ⊔ A ⊓ B) (B' ⊔ A' ⊓ B)

theorem coe_sup {A K L : Subgroup G} (hn : (K.subgroupOf A).Normal) (hK : K ≤ A) (hL : L ≤ A) :
    ((K ⊔ L : Subgroup G) : Set G) = (K : Set G) * (L : Set G) :=
  Subgroup.coe_mul_of_right_le_normalizer_left K L
    (hL.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer hK).1 hn))

variable {op : W → G →* G} {op' : W → H →* H}

theorem comap_map_mk {N K : Subgroup G} [N.Normal] (h : N ≤ K) :
    (K.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = K := by
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 h]

/-- Part 3: the ordinary isomorphism commutes with the operators. -/
theorem first_iso (f : G →* H) (hf : IsOpHom op op' f) (hk : Admissible op f.ker)
    (hr : Admissible op' f.range) : ∃ φ : G ⧸ f.ker ≃* f.range,
      (∀ g : G, (φ (QuotientGroup.mk g) : H) = f g) ∧
      IsOpHom (quotOp op f.ker hk) (subOp op' f.range hr) φ.toMonoidHom := by
  refine ⟨QuotientGroup.quotientKerEquivRange f, fun g => rfl, fun w a => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  exact Subtype.ext (hf w g)

/-- Part 5: part 3 for the map `xN ↦ xK`, whose kernel is `K / N`. -/
theorem third_iso (N K : Subgroup G) [N.Normal] [K.Normal] (hN : Admissible op N)
    (hK : Admissible op K) (hNK : N ≤ K) :
    ∃ (_ : (K.map (QuotientGroup.mk' N)).Normal)
      (h : Admissible (quotOp op N hN) (K.map (QuotientGroup.mk' N)))
      (φ : (G ⧸ N) ⧸ K.map (QuotientGroup.mk' N) ≃* G ⧸ K),
      (∀ g : G, φ (QuotientGroup.mk (QuotientGroup.mk g : G ⧸ N)) = QuotientGroup.mk g) ∧
      IsOpHom (quotOp (quotOp op N hN) _ h) (quotOp op K hK) φ.toMonoidHom := by
  let q : G ⧸ N →* G ⧸ K := QuotientGroup.map N K (MonoidHom.id G) hNK
  have hq : IsOpHom (quotOp op N hN) (quotOp op K hK) q := fun w a => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a; rfl
  have hker : q.ker = K.map (QuotientGroup.mk' N) := by
    ext a
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    refine (QuotientGroup.eq_one_iff (N := K) g).trans ⟨fun h => ⟨g, h, rfl⟩, ?_⟩
    rintro ⟨k, hk, e⟩
    have := K.mul_mem hk (hNK (QuotientGroup.eq.1 e))
    simpa using this
  have hsurj : Function.Surjective q := fun a => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a; exact ⟨QuotientGroup.mk g, rfl⟩
  have hk := admissible_ker hq
  obtain ⟨φ, h1, h2⟩ := first_iso q hq hk (admissible_range hq)
  have hrg : ∀ a, (φ a : G ⧸ K) ∈ (⊤ : Subgroup (G ⧸ K)) := fun _ => trivial
  let ψ : (G ⧸ N) ⧸ q.ker ≃* G ⧸ K :=
    (φ.trans (MulEquiv.subgroupCongr (MonoidHom.range_eq_top.2 hsurj))).trans Subgroup.topEquiv
  have hψ : ∀ a, ψ a = (φ a : G ⧸ K) := fun _ => rfl
  have hc : ∀ w a, ψ (quotOp (quotOp op N hN) q.ker hk w a) = quotOp op K hK w (ψ a) :=
    fun w a => by rw [hψ, hψ]; exact congrArg Subtype.val (h2 w a)
  have h1' : ∀ g : G, ψ (QuotientGroup.mk (QuotientGroup.mk g : G ⧸ N)) = QuotientGroup.mk g :=
    fun g => h1 _
  clear_value ψ
  have aux : ∀ (L : Subgroup (G ⧸ N)) (_ : q.ker = L), ∃ (_ : L.Normal)
      (h : Admissible (quotOp op N hN) L) (φ : (G ⧸ N) ⧸ L ≃* G ⧸ K),
      (∀ g : G, φ (QuotientGroup.mk (QuotientGroup.mk g : G ⧸ N)) = QuotientGroup.mk g) ∧
      IsOpHom (quotOp (quotOp op N hN) _ h) (quotOp op K hK) φ.toMonoidHom := by
    rintro L rfl
    exact ⟨inferInstance, hk, ψ, h1', hc⟩
  exact aux _ hker

/-- Part 6: the ordinary correspondence restricts to `W`-subgroups. -/
theorem correspondence (N : Subgroup G) [N.Normal] (hN : Admissible op N) :
    Set.BijOn (fun K => K.map (QuotientGroup.mk' N)) {K | N ≤ K ∧ Admissible op K}
      {L | Admissible (quotOp op N hN) L} ∧
    (∀ K K' : Subgroup G, N ≤ K → N ≤ K' →
      (K ≤ K' ↔ K.map (QuotientGroup.mk' N) ≤ K'.map (QuotientGroup.mk' N))) ∧
    ∀ K : Subgroup G, N ≤ K → (K.Normal ↔ (K.map (QuotientGroup.mk' N)).Normal) := by
  refine ⟨⟨fun K hK => admissible_map (mk'_isOpHom hN) hK.2, fun K hK K' hK' e => ?_,
    fun L hL => ⟨L.comap (QuotientGroup.mk' N), ⟨?_, admissible_comap (mk'_isOpHom hN) hL⟩,
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) L⟩⟩,
    fun K K' hK hK' => ⟨fun h => Subgroup.map_mono h, fun h => ?_⟩, fun K hK =>
      ⟨fun h => h.map _ (QuotientGroup.mk'_surjective N), fun h => ?_⟩⟩
  · rw [← comap_map_mk hK.1, ← comap_map_mk hK'.1]; exact congrArg _ e
  · intro n hn
    have e : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).2 hn
    rw [Subgroup.mem_comap, e]; exact one_mem _
  · rw [← comap_map_mk hK, ← comap_map_mk hK']; exact Subgroup.comap_mono h
  · rw [← comap_map_mk hK]; exact h.comap _

/-- Part 6, last sentence. -/
theorem maximal_iff (M : Subgroup G) [hn : M.Normal] (hM : Admissible op M) :
    IsMaximalNormalOp op M ↔ IsOpSimple (quotOp op M hM) := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := correspondence M hM
  have hbot : M.map (QuotientGroup.mk' M) = ⊥ := QuotientGroup.map_mk'_self M
  have htop : (⊤ : Subgroup G).map (QuotientGroup.mk' M) = ⊤ :=
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)
  constructor
  · rintro ⟨-, -, hne, h⟩
    refine ⟨?_, fun L hL aL => ?_⟩
    · rw [← not_subsingleton_iff_nontrivial, QuotientGroup.subsingleton_iff]; exact hne
    · obtain ⟨K, ⟨hMK, aK⟩, rfl⟩ := h3 aL
      dsimp only at hL ⊢
      by_contra hc
      rw [not_or] at hc
      exact h K ((h5 K hMK).2 hL) aK ⟨lt_of_le_of_ne hMK fun e => hc.1 (by rw [← e, hbot]),
        lt_top_iff_ne_top.2 fun e => hc.2 (by rw [e, htop])⟩
  · rintro ⟨hnt, h⟩
    refine ⟨hn, hM, fun e => ?_, fun K hK aK hlt => ?_⟩
    · rw [← not_subsingleton_iff_nontrivial, QuotientGroup.subsingleton_iff] at hnt
      exact hnt e
    · rcases h _ ((h5 K hlt.1.le).1 hK) (h1 ⟨hlt.1.le, aK⟩) with e | e
      · exact hlt.1.not_ge ((h4 K M hlt.1.le le_rfl).2 (by rw [e]; exact bot_le))
      · exact hlt.2.not_ge ((h4 ⊤ K le_top hlt.1.le).2 (by rw [e]; exact le_top))

/-- grp.series.operator-isomorphism-theorems.proof-check-each-map-commutes-with-operators -/
theorem isomorphism_theorems (op : W → G →* G) (op' : W → H →* H) : Claim op op' where
  intersection F h w a ha := Subgroup.mem_sInf.2 fun A hA =>
    h A hA w a (Subgroup.mem_sInf.1 ha A hA)
  product A B P hA hB hP w p hp := by
    rw [← SetLike.mem_coe, hP] at hp ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    exact ⟨op w a, hA w a ha, op w b, hB w b hb, (map_mul _ _ _).symm⟩
  generated _ h := admissible_sSup h
  image _ hf _ hA := admissible_map hf hA
  preimage _ hf _ hB := admissible_comap hf hB
  kernel f hf := ⟨f.normal_ker, admissible_ker hf⟩
  quotient _ _ hN := ⟨fun _ _ => rfl, mk'_isOpHom hN⟩
  first := first_iso
  second A B hA hB h := by
    have hle : B ≤ A ⊔ B := le_sup_right
    have hn : (B.subgroupOf (A ⊔ B)).Normal :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hle).2 (sup_le h Subgroup.le_normalizer)
    have i := inclusionIso_second hn hle le_sup_left (by rw [sup_comm]) hB hA
      (admissible_sup hA hB)
    exact ⟨Subgroup.coe_mul_of_left_le_normalizer_right A B h, admissible_sup hA hB, hn,
      i.2.2.2.2.2.1, admissible_inf hA hB, i⟩
  third N K _ _ := third_iso N K
  correspondence N _ hN := correspondence N hN
  maximal M _ hM := maximal_iff M hM
  butterfly A A' B B' hA' hB' nA nB aA aA' aB aB' := by
    have i := wingIso hA' hB' nA nB aA aA' aB aB'
    have j := wingIso hB' hA' nB nA aB aB' aA aA'
    rw [inf_comm B A, inf_comm B A', inf_comm B' A, sup_comm (A ⊓ B')] at j
    have nD : ((A' ⊓ B).subgroupOf (A ⊓ B)).Normal := normalIn_iff.2 fun g hg k hk _ =>
      ⟨normalIn_iff.1 nA g hg.1 k hk.1 (hA' hk.1),
        B.mul_mem (B.mul_mem hg.2 hk.2) (B.inv_mem hg.2)⟩
    exact ⟨coe_sup nA hA' inf_le_left, coe_sup nA hA' inf_le_left, coe_sup nB hB' inf_le_right,
      coe_sup nB hB' inf_le_right,
      coe_sup nD (inf_le_inf_right _ hA') (inf_le_inf_left _ hB'), i, j,
      opFactorIso_symm (opFactorIso_of_inclusion i), opFactorIso_of_inclusion j⟩

/-- The example after the theorem: on `C₂ × C₂` with the operators `p(x, y) = (x, 0)` and
`τ(x, y) = (y, x)`, the kernel of `p` is not a `W`-subgroup. -/
theorem kernel_of_an_operator :
    let A := Multiplicative (ZMod 2 × ZMod 2)
    let op : Bool → A →* A := fun b => cond b
      (AddMonoidHom.toMultiplicative ((AddMonoidHom.inl _ _).comp (AddMonoidHom.fst _ _)))
      (AddMonoidHom.toMultiplicative ((AddMonoidHom.snd _ _).prod (AddMonoidHom.fst _ _)))
    ¬ Admissible op (op true).ker := fun h => by
  have := h false (Multiplicative.ofAdd (0, 1)) (by rw [MonoidHom.mem_ker]; decide)
  rw [MonoidHom.mem_ker] at this
  revert this
  decide

end Theorem

section Simple

variable {W : Type w} {G : Type u} [Group G] {op : W → G →* G}

/-- The factor `H / K` is `W`-simple in the sense of `Defs.OpSimpleFactor` exactly when the group
`H / K`, with the induced operators, is `W`-simple. This is part 6, applied in `H`. -/
theorem opSimpleFactor_iff {H K : Subgroup G} [hn : (K.subgroupOf H).Normal] (hK : K ≤ H)
    (aH : Admissible op H) (aK : Admissible (subOp op H aH) (K.subgroupOf H)) :
    OpSimpleFactor op H K ↔ IsOpSimple (quotOp (subOp op H aH) (K.subgroupOf H) aK) := by
  have hsub : ∀ {X Y : Subgroup G}, X ≤ H → (X.subgroupOf H ≤ Y.subgroupOf H ↔ X ≤ Y) :=
    fun hX => ⟨fun h x hx => h (show (⟨x, hX hx⟩ : H) ∈ _ from hx), fun h _ hx => h hx⟩
  rw [← maximal_iff]
  constructor
  · rintro ⟨-, hlt, h⟩
    refine ⟨hn, aK, fun e => hlt.not_ge (Subgroup.subgroupOf_eq_top.1 e), fun X nX aX hX => ?_⟩
    have e : (X.map H.subtype).subgroupOf H = X :=
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective X
    have hXH : X.map H.subtype ≤ H := Subgroup.map_subtype_le X
    rcases h (X.map H.subtype) ((hsub hK).1 (e.symm ▸ hX.1.le)) hXH (e.symm ▸ nX)
      (admissible_map (subtype_isOpHom aH) aX) with h' | h'
    · rw [h'] at e; exact hX.1.ne e
    · rw [h', Subgroup.subgroupOf_self] at e; exact hX.2.ne e.symm
  · rintro ⟨-, -, hne, h⟩
    refine ⟨hn, lt_of_le_of_ne hK fun e => hne (by rw [e, Subgroup.subgroupOf_self]),
      fun X hKX hXH nX aX => ?_⟩
    by_contra hc
    rw [not_or] at hc
    refine h (X.subgroupOf H) nX (admissible_comap (subtype_isOpHom aH) aX)
      ⟨lt_of_le_not_ge ((hsub hK).2 hKX) fun h' => hc.1 (le_antisymm ((hsub hXH).1 h') hKX),
        lt_top_iff_ne_top.2 fun e => hc.2 (le_antisymm hXH (Subgroup.subgroupOf_eq_top.1 e))⟩

end Simple

end Arche.Lessons.GroupSeries.OperatorIsomorphisms
