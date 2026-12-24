import Arche.Lessons.Examples.SharedTrees

/-!
# Equations between species (`comb.species.eg-equations`)

Species, their operations and the theorems on exponential series are in `Shared`, the decomposition
of rooted trees is in `SharedTrees`. Each isomorphism is given from right to left: structures on the
parts are put together, and this is natural and bijective.
-/

namespace Arche.Lessons.Examples.Equations
open Shared Shared.Species SharedTrees
open scoped Classical Nat
noncomputable section
variable {U V : Type} [Finite U] [Finite V]

/-! ### Permutations -/

/-- `S`: the permutations of `U`, with the transport `σ π σ⁻¹`. -/
def S : Species where
  S U _ := Equiv.Perm U
  fin U _ := inferInstance
  map σ π := σ.permCongr π
  map_id π := by ext; simp
  map_comp σ τ π := by ext; simp

/-- A part of `S`, given by a property that does not depend on names. -/
def part (P : ∀ (U : Type), Equiv.Perm U → Prop)
    (hP : ∀ {U V : Type} (σ : U ≃ V) (π : Equiv.Perm U), P U π → P V (σ.permCongr π)) : Species where
  S U _ := {π : Equiv.Perm U // P U π}
  fin U _ := inferInstance
  map σ π := ⟨σ.permCongr π.1, hP σ π.1 π.2⟩
  map_id π := by ext; simp
  map_comp σ τ π := by ext; simp

lemma sameCycle_congr {U V : Type} (σ : U ≃ V) (π : Equiv.Perm U) {u v : U} (h : π.SameCycle u v) :
    (σ.permCongr π).SameCycle (σ u) (σ v) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨n, ?_⟩
  have : σ.permCongr π ^ n = σ.permCongr (π ^ n) := (map_zpow σ.permCongrHom π n).symm
  rw [this]; simp

/-- `C`: the cyclic permutations of `U ≠ ∅`, those with a single cycle. -/
def C : Species := part (fun U π => Nonempty U ∧ ∀ u v, π.SameCycle u v) fun σ π h =>
  ⟨h.1.map σ, fun u v => by
    simpa using sameCycle_congr σ π (h.2 (σ.symm u) (σ.symm v))⟩

/-- `D`: the permutations without fixed points. -/
def D : Species := part (fun _ π => ∀ u, π u ≠ u) fun σ π h v => by
  simpa [Equiv.eq_symm_apply, ← Equiv.symm_apply_eq] using h (σ.symm v)

/-- A set of disjoint cycles is a permutation. -/
def glue (x : CompS E C U) : Equiv.Perm U :=
  (Equiv.sigmaFiberEquiv (Quotient.mk x.r)).permCongr (Equiv.sigmaCongrRight fun c => (x.b c).1)

lemma glue_apply (x : CompS E C U) (u : U) :
    glue x u = ((x.b (Quotient.mk x.r u)).1 ⟨u, rfl⟩).1 := rfl

lemma glue_block (x : CompS E C U) (c : Quotient x.r) (u : {u // Quotient.mk x.r u = c}) :
    glue x u.1 = ((x.b c).1 u).1 := by
  obtain ⟨u, rfl⟩ := u; rfl

/-- The blocks are the cycles. -/
lemma glue_cycle (x : CompS E C U) (u v : U) : x.r u v ↔ (glue x).SameCycle u v := by
  have pow (c : Quotient x.r) (n : ℤ) (u : {u // Quotient.mk x.r u = c}) :
      (glue x ^ n) u.1 = (((x.b c).1 ^ n) u).1 := by
    have h : glue x ^ n = (Equiv.sigmaFiberEquiv (Quotient.mk x.r)).permCongr
        (Equiv.sigmaCongrRight fun c => (x.b c).1 ^ n) := by
      let H := (Equiv.sigmaFiberEquiv (Quotient.mk x.r)).permCongrHom.toMonoidHom.comp
        (Equiv.Perm.sigmaCongrRightHom fun c => {u // Quotient.mk x.r u = c})
      exact (map_zpow H (fun c => (x.b c).1) n).symm
    obtain ⟨u, rfl⟩ := u; rw [h]; rfl
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (x.b (Quotient.mk x.r v)).2.2 ⟨u, Quotient.sound h⟩ ⟨v, rfl⟩
    exact ⟨n, (pow _ n _).trans (congrArg Subtype.val hn)⟩
  · rintro ⟨n, rfl⟩
    have := (((x.b (Quotient.mk x.r u)).1 ^ n) ⟨u, rfl⟩).2
    rw [← pow] at this
    exact Quotient.exact this.symm

/-- `S ≅ E ∘ C`. -/
def permutations : Iso S (comp E C) := Iso.symm <| Iso.ofBijective (fun _ _ => glue)
  (by
    intro U V _ _ σ x
    apply Equiv.ext
    intro v
    obtain ⟨u, rfl⟩ := σ.surjective v
    change glue (x.map σ) (σ u) = σ (glue x (σ.symm (σ u)))
    rw [Equiv.symm_apply_apply, glue_apply x, glue_apply]
    have h := x.map_b σ (Quotient.mk x.r u)
    change _ = (x.map σ).b (Quotient.mk _ (σ u)) at h
    rw [← h]
    change σ ((x.b (Quotient.mk x.r u)).1 ⟨σ.symm (σ u), _⟩).1 = _
    congr 3
    simp)
  (by
    intro U _ (x : CompS E C U) (y : CompS E C U) h
    change glue x = glue y at h
    have hr : x.r = y.r := by ext u v; rw [glue_cycle, glue_cycle, h]
    have hb := fun c u => (glue_block x c u).symm.trans ((DFunLike.congr_fun h u.1))
    obtain ⟨r, a, b⟩ := x
    obtain ⟨r', a', b'⟩ := y
    obtain rfl : r = r' := hr
    congr 1
    · exact Subsingleton.elim (α := (one _).S _) _ _
    funext c
    apply Subtype.ext
    ext u
    exact (hb c u).trans (glue_block ⟨r, a', b'⟩ c u))
  (by
    intro U _ π
    change Equiv.Perm U at π
    let r : Setoid U := Equiv.Perm.SameCycle.setoid π
    refine ⟨⟨r, ⟨(), trivial⟩, fun c => ⟨π.subtypePerm fun u => ?_, ?_, ?_⟩⟩, Equiv.ext fun u => rfl⟩
    · have : Quotient.mk r (π u) = Quotient.mk r u :=
        Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))
      rw [this]
    · obtain ⟨u, rfl⟩ := Quotient.mk_surjective c
      exact ⟨u, rfl⟩
    · intro u v
      have h : π.SameCycle u.1 v.1 := Quotient.exact (u.2.trans v.2.symm)
      exact h.subtypePerm)

/-! ### Fixed points -/

/-- A set of fixed points and a permutation without fixed points on the other points. -/
def fixGlue (x : ProdS E D U) : Equiv.Perm U :=
  (Equiv.sumCompl (· ∈ x.s)).permCongr (Equiv.sumCongr (Equiv.refl _) x.b.1)

lemma fixGlue_mem (x : ProdS E D U) {u : U} (h : u ∈ x.s) : fixGlue x u = u := by
  simp [fixGlue, Equiv.permCongr_apply, Equiv.sumCompl_symm_apply_of_pos h]

lemma fixGlue_not (x : ProdS E D U) (u : {u // u ∉ x.s}) : fixGlue x u.1 = (x.b.1 u).1 := by
  simp [fixGlue, Equiv.permCongr_apply, Equiv.sumCompl_symm_apply_of_neg u.2]

lemma fixGlue_iff (x : ProdS E D U) (u : U) : u ∈ x.s ↔ fixGlue x u = u := by
  refine ⟨fixGlue_mem x, fun h => ?_⟩
  by_contra m
  rw [fixGlue_not x ⟨u, m⟩] at h
  exact x.b.2 ⟨u, m⟩ (Subtype.ext h)

/-- `S ≅ E · D`. -/
def fixedPoints : Iso S (prod E D) := Iso.symm <| Iso.ofBijective (fun _ _ => fixGlue)
  (by
    intro U V _ _ σ x
    apply Equiv.ext
    intro v
    obtain ⟨u, rfl⟩ := σ.surjective v
    change fixGlue (x.map σ) (σ u) = σ (fixGlue x (σ.symm (σ u)))
    rw [Equiv.symm_apply_apply]
    by_cases m : u ∈ x.s
    · rw [fixGlue_mem x m, fixGlue_mem]; simpa [ProdS.map] using m
    · have m' : σ u ∉ (x.map σ).s := by simpa [ProdS.map] using m
      rw [fixGlue_not x ⟨u, m⟩, fixGlue_not (x.map σ) ⟨σ u, m'⟩]
      change σ (x.b.1 ⟨σ.symm (σ u), _⟩).1 = _
      congr 3
      simp)
  (by
    intro U _ (x : ProdS E D U) (y : ProdS E D U) h
    change fixGlue x = fixGlue y at h
    have hs : x.s = y.s := by ext u; rw [fixGlue_iff, fixGlue_iff, h]
    have hb := fun u => (fixGlue_not x u).symm.trans (DFunLike.congr_fun h u.1)
    obtain ⟨s, a, b⟩ := x
    obtain ⟨s', a', b'⟩ := y
    obtain rfl : s = s' := hs
    congr 1
    · exact Subsingleton.elim (α := (one _).S _) _ _
    apply Subtype.ext
    ext u
    exact (hb u).trans (fixGlue_not ⟨s, a', b'⟩ u))
  (by
    intro U _ π
    change Equiv.Perm U at π
    let x : ProdS E D U := ⟨{u | π u = u}, ⟨(), trivial⟩,
      ⟨π.subtypePerm fun u => by simp, fun u h => u.2 (congrArg Subtype.val h)⟩⟩
    refine ⟨x, Equiv.ext fun u => ?_⟩
    by_cases m : u ∈ x.s
    · exact (fixGlue_mem x m).trans (show π u = u from m).symm
    · exact fixGlue_not x ⟨u, m⟩)

/-! ### Partitions -/

/-- The partitions of `U` as sets of nonempty subsets. -/
def Par : Species where
  S U _ := {P : Set (Set U) // Setoid.IsPartition P}
  fin U _ := inferInstance
  map σ P := ⟨{B | σ ⁻¹' B ∈ P.1}, P.2.1, fun v => by
    obtain ⟨B, ⟨h1, h2⟩, h3⟩ := P.2.2 (σ.symm v)
    refine ⟨σ.symm ⁻¹' B, ⟨by simpa [← Set.preimage_comp] using h1, h2⟩, fun A ⟨k1, k2⟩ => ?_⟩
    rw [← h3 (σ ⁻¹' A) ⟨k1, by simpa using k2⟩]
    simp [← Set.preimage_comp]⟩
  map_id P := rfl
  map_comp σ τ P := rfl

/-- `Par ≅ E ∘ E₊`. -/
def partitions : Iso Par (comp E Ep) := Iso.symm <| Iso.ofBijective
  (fun U _ (x : CompS E Ep U) => ⟨x.r.classes, x.r.isPartition_classes⟩)
  (by
    intro U V _ _ σ x
    apply Subtype.ext
    change (x.r.comap σ.symm).classes = {B | σ ⁻¹' B ∈ x.r.classes}
    ext B
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨σ.symm v, by ext u; simp [Setoid.comap_rel]⟩
    · rintro ⟨u, h⟩
      refine ⟨σ u, ?_⟩
      ext v
      have := Set.ext_iff.mp h (σ.symm v)
      simpa [Setoid.comap_rel] using this)
  (by
    intro U _ x y h
    obtain ⟨r, a, b⟩ := x
    obtain ⟨r', a', b'⟩ := y
    obtain rfl : r = r' := Setoid.classes_inj.mpr (congrArg Subtype.val h)
    congr 1
    · exact Subsingleton.elim (α := (one _).S _) _ _
    funext c
    exact Subsingleton.elim (α := (one _).S _) _ _)
  (by
    intro U _ P
    let r := Setoid.mkClasses P.1 P.2.2
    refine ⟨⟨r, ⟨(), trivial⟩, fun c => ⟨(), ?_⟩⟩, Subtype.ext (Setoid.classes_mkClasses P.1 P.2)⟩
    obtain ⟨u, rfl⟩ := Quotient.mk_surjective c
    have : Nonempty {v // Quotient.mk r v = Quotient.mk r u} := ⟨u, rfl⟩
    exact Nat.card_pos.ne')

/-! ### Linear orders -/

/-- `L`: the linear orders of `U`, given by the relation `≤`. -/
def L : Species where
  S U _ := {r : U → U → Prop // IsLinearOrder U r}
  fin U _ := inferInstance
  map σ r := ⟨fun u v => r.1 (σ.symm u) (σ.symm v), by
    have := r.2
    exact { refl := fun _ => refl_of r.1 _
            trans := fun _ _ _ => trans_of r.1
            antisymm := fun _ _ h k => σ.symm.injective (antisymm_of r.1 h k)
            total := fun _ _ => total_of r.1 _ _ }⟩
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- `1` and `X · L` give the linear orders: the empty one, and a first element followed by an order
of the other elements. -/
def firstGlue : (sum I (prod X L)).S U → L.S U
  | .inl h => ⟨fun _ _ => True, by
      have : IsEmpty U := Finite.card_eq_zero_iff.mp h.2
      exact { refl := isEmptyElim, trans := isEmptyElim, antisymm := isEmptyElim,
              total := isEmptyElim }⟩
  | .inr x => ⟨fun u v => u ∈ x.s ∨ ∃ (h : u ∉ x.s) (k : v ∉ x.s), x.b.1 ⟨u, h⟩ ⟨v, k⟩, by
      have := x.b.2
      have one (u v : U) (h : u ∈ x.s) (k : v ∈ x.s) : u = v := by
        have := (Nat.card_eq_one_iff_unique.mp x.a.2).1
        exact congrArg Subtype.val (Subsingleton.elim (⟨u, h⟩ : {u // u ∈ x.s}) ⟨v, k⟩)
      refine { refl := fun u => ?_, trans := fun u v w => ?_, antisymm := fun u v => ?_,
               total := fun u v => ?_ }
      · by_cases h : u ∈ x.s
        · exact .inl h
        · exact .inr ⟨h, h, refl_of x.b.1 _⟩
      · rintro (h | ⟨h, k, r⟩) (h' | ⟨h', k', r'⟩)
        · exact .inl h
        · exact .inl h
        · exact absurd h' k
        · exact .inr ⟨h, k', trans_of x.b.1 r r'⟩
      · rintro (h | ⟨h, k, r⟩) (h' | ⟨h', k', r'⟩)
        · exact one _ _ h h'
        · exact absurd h k'
        · exact absurd h' k
        · exact congrArg Subtype.val (antisymm_of x.b.1 r r')
      · by_cases h : u ∈ x.s
        · exact .inl (.inl h)
        by_cases k : v ∈ x.s
        · exact .inr (.inl k)
        exact (total_of x.b.1 ⟨u, h⟩ ⟨v, k⟩).imp (fun r => .inr ⟨h, k, r⟩) (fun r => .inr ⟨k, h, r⟩)⟩

lemma first_iff (x : ProdS X L U) (u : U) :
    u ∈ x.s ↔ ∀ v, (firstGlue (.inr x)).1 u v := by
  refine ⟨fun h v => .inl h, fun h => ?_⟩
  obtain ⟨⟨w, hw⟩⟩ := (Nat.card_eq_one_iff_unique.mp x.a.2).2
  rcases h w with h | ⟨_, k, _⟩
  · exact h
  · exact absurd hw k

/-- `L ≅ 1 + X · L`. -/
def orders : Iso L (sum I (prod X L)) := Iso.symm <| Iso.ofBijective (fun _ _ => firstGlue)
  (by
    rintro U V _ _ σ (h | x)
    · rfl
    · apply Subtype.ext
      funext u v
      apply propext
      change (u ∈ (x.map σ).s ∨ ∃ (h : u ∉ (x.map σ).s) (k : v ∉ (x.map σ).s), _) ↔ _
      rfl)
  (by
    rintro U _ (h | x) (k | y) e
    · exact congrArg Sum.inl (Subsingleton.elim (α := (one _).S _) h k)
    · have : IsEmpty U := Finite.card_eq_zero_iff.mp h.2
      obtain ⟨⟨w, _⟩⟩ := (Nat.card_eq_one_iff_unique.mp y.a.2).2
      exact isEmptyElim w
    · have : IsEmpty U := Finite.card_eq_zero_iff.mp k.2
      obtain ⟨⟨w, _⟩⟩ := (Nat.card_eq_one_iff_unique.mp x.a.2).2
      exact isEmptyElim w
    · have hr (u v : U) : (firstGlue (.inr x)).1 u v ↔ (firstGlue (.inr y)).1 u v := by rw [e]
      have hs : x.s = y.s := by
        ext u; exact (first_iff x u).trans ((forall_congr' (hr u)).trans (first_iff y u).symm)
      obtain ⟨s, a, b⟩ := x
      obtain ⟨s', a', b'⟩ := y
      obtain rfl : s = s' := hs
      congr 2
      · exact Subsingleton.elim (α := (one _).S _) _ _
      apply Subtype.ext
      funext u v
      have := hr u.1 v.1
      simp only [firstGlue, u.2, v.2, false_or, not_false_eq_true, exists_true_left] at this
      exact propext this)
  (by
    intro U _ r
    have lin := r.2
    rcases isEmpty_or_nonempty U with h | h
    · exact ⟨.inl ⟨(), Nat.card_of_isEmpty⟩, Subtype.ext (funext fun u => isEmptyElim u)⟩
    · -- the first element
      obtain ⟨m, hm⟩ : ∃ m, ∀ v, r.1 m v := by
        let := Fintype.ofFinite U
        have key : ∀ s : Finset U, s.Nonempty → ∃ m ∈ s, ∀ v ∈ s, r.1 m v := by
          intro s hs
          induction hs using Finset.Nonempty.cons_induction with
          | singleton a => exact ⟨a, by simp, by simp [refl_of r.1 a]⟩
          | cons a s ha hs ih =>
            obtain ⟨m, hm, h⟩ := ih
            rcases total_of r.1 a m with k | k
            · refine ⟨a, by simp, fun v hv => ?_⟩
              rcases Finset.mem_cons.mp hv with rfl | hv
              · exact refl_of r.1 _
              · exact trans_of r.1 k (h v hv)
            · refine ⟨m, by simp [hm], fun v hv => ?_⟩
              rcases Finset.mem_cons.mp hv with rfl | hv
              · exact k
              · exact h v hv
        obtain ⟨m, _, h⟩ := key Finset.univ Finset.univ_nonempty
        exact ⟨m, fun v => h v (Finset.mem_univ v)⟩
      refine ⟨.inr ⟨{m}, ⟨(), by simp⟩, ⟨fun u v => r.1 u.1 v.1, ?_⟩⟩, ?_⟩
      · exact { refl := fun _ => refl_of r.1 _
                trans := fun _ _ _ => trans_of r.1
                antisymm := fun _ _ h k => Subtype.ext (antisymm_of r.1 h k)
                total := fun _ _ => total_of r.1 _ _ }
      · apply Subtype.ext
        funext u v
        apply propext
        change (u ∈ ({m} : Set U) ∨ ∃ (h : u ∉ ({m} : Set U)) (k : v ∉ ({m} : Set U)), r.1 u v) ↔ _
        constructor
        · rintro (rfl | ⟨_, _, h⟩)
          · exact hm v
          · exact h
        · intro h
          by_cases e : u = m
          · exact .inl e
          · refine .inr ⟨e, fun k => e ?_, h⟩
            obtain rfl : v = m := k
            exact antisymm_of r.1 h (hm u))

/-- Two orders on complementary sets and a point `*` between them. -/
def between (x : ProdS L L U) : Option U → Option U → Prop
  | some u, some v => (∃ (h : u ∈ x.s) (k : v ∈ x.s), x.a.1 ⟨u, h⟩ ⟨v, k⟩) ∨ (u ∈ x.s ∧ v ∉ x.s) ∨
      ∃ (h : u ∉ x.s) (k : v ∉ x.s), x.b.1 ⟨u, h⟩ ⟨v, k⟩
  | some u, none => u ∈ x.s
  | none, some v => v ∉ x.s
  | none, none => True

lemma between_order (x : ProdS L L U) : IsLinearOrder (Option U) (between x) := by
  have := x.a.2
  have := x.b.2
  refine { refl := ?_, trans := ?_, antisymm := ?_, total := ?_ }
  · rintro (_ | u)
    · trivial
    · by_cases h : u ∈ x.s
      · exact .inl ⟨h, h, refl_of x.a.1 _⟩
      · exact .inr (.inr ⟨h, h, refl_of x.b.1 _⟩)
  · rintro (_ | u) (_ | v) (_ | w) h k
    · trivial
    · exact k
    · trivial
    · rcases k with ⟨a, -, -⟩ | ⟨a, -⟩ | ⟨-, b, -⟩
      · exact absurd a h
      · exact absurd a h
      · exact b
    · exact h
    · exact .inr (.inl ⟨h, k⟩)
    · rcases h with ⟨a, -, -⟩ | ⟨a, -⟩ | ⟨-, b, -⟩
      · exact a
      · exact a
      · exact absurd k b
    · rcases h with ⟨a, b, r⟩ | ⟨a, b⟩ | ⟨a, b, r⟩ <;> rcases k with ⟨a', b', r'⟩ | ⟨a', b'⟩ | ⟨a', b', r'⟩
      · exact .inl ⟨a, b', trans_of x.a.1 r r'⟩
      · exact .inr (.inl ⟨a, b'⟩)
      · exact absurd b a'
      · exact absurd a' b
      · exact absurd a' b
      · exact .inr (.inl ⟨a, b'⟩)
      · exact absurd a' b
      · exact absurd a' b
      · exact .inr (.inr ⟨a, b', trans_of x.b.1 r r'⟩)
  · rintro (_ | u) (_ | v) h k
    · rfl
    · exact absurd k h
    · exact absurd h k
    · rcases h with ⟨a, b, r⟩ | ⟨a, b⟩ | ⟨a, b, r⟩ <;> rcases k with ⟨a', b', r'⟩ | ⟨a', b'⟩ | ⟨a', b', r'⟩
      · exact congrArg (some ∘ Subtype.val) (antisymm_of x.a.1 r r')
      · exact absurd a b'
      · exact absurd b a'
      · exact absurd a' b
      · exact absurd a' b
      · exact absurd a b'
      · exact absurd a' b
      · exact absurd a' b
      · exact congrArg (some ∘ Subtype.val) (antisymm_of x.b.1 r r')
  · rintro (_ | u) (_ | v)
    · exact .inl trivial
    · exact (em (v ∈ x.s)).symm
    · exact em (u ∈ x.s)
    · by_cases h : u ∈ x.s <;> by_cases k : v ∈ x.s
      · exact (total_of x.a.1 ⟨u, h⟩ ⟨v, k⟩).imp (fun r => .inl ⟨h, k, r⟩) (fun r => .inl ⟨k, h, r⟩)
      · exact .inl (.inr (.inl ⟨h, k⟩))
      · exact .inr (.inr (.inl ⟨k, h⟩))
      · exact (total_of x.b.1 ⟨u, h⟩ ⟨v, k⟩).imp (fun r => .inr (.inr ⟨h, k, r⟩))
          (fun r => .inr (.inr ⟨k, h, r⟩))

/-- `L' ≅ L · L`. -/
def removePoint : Iso (deriv L) (prod L L) := Iso.symm <| Iso.ofBijective
  (fun U _ x => ⟨between x, between_order x⟩)
  (by
    intro U V _ _ σ x
    apply Subtype.ext
    funext u v
    rcases u with _ | u <;> rcases v with _ | v <;> rfl)
  (by
    intro U _ (x : ProdS L L U) (y : ProdS L L U) e
    have e (u v : Option U) : between x u v ↔ between y u v := by
      rw [show between x = between y from congrArg Subtype.val e]
    have hs : x.s = y.s := by ext u; exact e (some u) none
    obtain ⟨s, a, b⟩ := x
    obtain ⟨s', a', b'⟩ := y
    obtain rfl : s = s' := hs
    congr 1
    · apply Subtype.ext
      funext u v
      have := e (some u.1) (some v.1)
      simp only [between, u.2, v.2, not_true_eq_false, and_false, or_false,
        IsEmpty.exists_iff, exists_true_left] at this
      exact propext this
    · apply Subtype.ext
      funext u v
      have := e (some u.1) (some v.1)
      simp only [between, u.2, v.2, false_and, false_or, not_false_eq_true,
        IsEmpty.exists_iff, exists_true_left] at this
      exact propext this)
  (by
    intro U _ r
    have lin := r.2
    change {r : Option U → Option U → Prop // IsLinearOrder (Option U) r} at r
    have res (p : U → Prop) : IsLinearOrder {u // p u} fun u v => r.1 (some u.1) (some v.1) :=
      { refl := fun _ => refl_of r.1 _
        trans := fun _ _ _ => trans_of r.1
        antisymm := fun _ _ h k => Subtype.ext (Option.some_injective _ (antisymm_of r.1 h k))
        total := fun _ _ => total_of r.1 _ _ }
    refine ⟨⟨{u | r.1 (some u) none}, ⟨_, res _⟩, ⟨_, res _⟩⟩, Subtype.ext ?_⟩
    funext u v
    apply propext
    have flip (u : U) : ¬ r.1 (some u) none ↔ r.1 none (some u) :=
      ⟨fun h => (total_of r.1 _ _).resolve_left h, fun h k => by
        simpa using antisymm_of r.1 h k⟩
    rcases u with _ | u <;> rcases v with _ | v
    · exact ⟨fun _ => refl_of r.1 _, fun _ => trivial⟩
    · exact flip v
    · exact Iff.rfl
    · constructor
      · rintro (⟨_, _, h⟩ | ⟨h, k⟩ | ⟨_, _, h⟩)
        · exact h
        · exact trans_of r.1 h ((flip v).mp k)
        · exact h
      · intro h
        by_cases a : r.1 (some u) none <;> by_cases b : r.1 (some v) none
        · exact .inl ⟨a, b, h⟩
        · exact .inr (.inl ⟨a, b⟩)
        · exact absurd (trans_of r.1 h b) a
        · exact .inr (.inr ⟨a, b, h⟩))

/-! ### The series -/

lemma egs_S : S.egs = (1 - PowerSeries.X)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  have : S.egs = PowerSeries.mk 1 := by
    ext n
    have : S.num n = n ! := by
      change Nat.card (Equiv.Perm (Fin n)) = _
      rw [Nat.card_perm, Nat.card_fin]
    rw [egs, PowerSeries.coeff_mk, PowerSeries.coeff_mk, this]
    exact div_self (by positivity)
  rw [this, PowerSeries.mk_one_mul_one_sub_eq_one]

lemma const_zero {F : Species} (h : F.num 0 = 0) : PowerSeries.constantCoeff F.egs = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [egs, h]

lemma num_C : C.num 0 = 0 := by
  have : IsEmpty (C.S (Fin 0)) := ⟨fun π => π.2.1.some.elim0⟩
  exact Nat.card_of_isEmpty

lemma egs_C : C.egs = PowerSeries.logOf (1 - PowerSeries.X)⁻¹ := by
  have h := permutations.egs_eq
  rw [egs_comp num_C, egs_E, egs_S] at h
  rw [h]
  exact (Partitions.ExpLog.inverse (const_zero num_C)
    (show PowerSeries.constantCoeff (1 : PowerSeries ℚ) = 1 by simp)).2.2.1.symm

lemma egs_D : D.egs = PowerSeries.evalNegHom (PowerSeries.exp ℚ) * (1 - PowerSeries.X)⁻¹ := by
  have h := fixedPoints.egs_eq
  rw [egs_prod, egs_E, egs_S] at h
  rw [h, ← mul_assoc, mul_comm (PowerSeries.evalNegHom _), PowerSeries.exp_mul_exp_neg_eq_one,
    one_mul]

lemma egs_Par : Par.egs = (PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) := by
  rw [partitions.egs_eq, egs_comp (by rw [num_one]; simp), egs_E, egs_Ep]

/-- `comb.species.eg-equations`. The natural isomorphisms between the species of the example, and
the equations between their exponential series. -/
theorem equations :
    -- permutations: `S ≅ E ∘ C`, `S(x) = 1/(1-x)`, `C(x) = log (1/(1-x))`
    (Nonempty (Iso S (comp E C)) ∧ S.egs = (1 - PowerSeries.X)⁻¹ ∧
      C.egs = PowerSeries.logOf (1 - PowerSeries.X)⁻¹) ∧
    -- fixed points: `S ≅ E · D`, `D(x) = e^{-x}/(1-x)`
    (Nonempty (Iso S (prod E D)) ∧
      D.egs = PowerSeries.evalNegHom (PowerSeries.exp ℚ) * (1 - PowerSeries.X)⁻¹) ∧
    -- partitions: `E ∘ E₊`, with the series `e^{e^x - 1}`
    (Nonempty (Iso Par (comp E Ep)) ∧ Ep.egs = PowerSeries.exp ℚ - 1 ∧
      Par.egs = (PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1)) ∧
    -- rooted trees: `A ≅ X · (E ∘ A)`, `A(x) = x e^{A(x)}`
    (Nonempty (Iso A (prod X (comp E A))) ∧
      A.egs = PowerSeries.X * (PowerSeries.exp ℚ).subst A.egs) ∧
    -- orders: `L ≅ 1 + X · L` and `L' ≅ L · L`, with the equations of the series
    (Nonempty (Iso L (sum I (prod X L))) ∧ L.egs = 1 + PowerSeries.X * L.egs ∧
      Nonempty (Iso (deriv L) (prod L L)) ∧ PowerSeries.derivative L.egs = L.egs * L.egs) := by
  refine ⟨⟨⟨permutations⟩, egs_S, egs_C⟩, ⟨⟨fixedPoints⟩, egs_D⟩,
    ⟨⟨partitions⟩, egs_Ep, egs_Par⟩, ⟨⟨rootedTrees⟩, egs_A⟩, ⟨orders⟩, ?_, ⟨removePoint⟩, ?_⟩
  · conv_lhs => rw [orders.egs_eq, egs_sum, egs_prod, egs_I, egs_X]
  · rw [← egs_deriv, removePoint.egs_eq, egs_prod]

end
end Arche.Lessons.Examples.Equations
