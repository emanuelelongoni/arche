import Arche.Lessons.SolvableGrowth.OnanScottNormal
import Arche.Lessons.SolvableGrowth.OnanScottDiagonal
import Arche.Lessons.Products.ProductHomomorphisms

/-!
Steps 5 to 7 of the proof of `grp.permutation-groups.onan-scott`. Here `N` is a transitive normal
subgroup with an isomorphism `e : T^ι → N`, where `T` is a nonabelian simple group.
-/

noncomputable section

namespace Arche.Lessons.SolvableGrowth.OnanScottFactors

open MulAction Subgroup OnanScottNormal OnanScottDiagonal
open Arche.Lessons.PermutationGroups.SharedB (Regular Wreath Choices)
open Arche.Lessons.Products.ProductHomomorphisms

universe u v w
variable {G : Type u} {X : Type v} [Group G] [MulAction G X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Type w} [Group T]
variable {N : Subgroup G}

/-- The stabiliser `N_x`, as a subgroup of `T^ι`. -/
def stab (e : (ι → T) ≃* N) (x : X) : Subgroup (ι → T) :=
  (stabilizer G x).comap (N.subtype.comp e.toMonoidHom)

/-- `R_i`, the image of `N_x` under the projection to the factor `i`. -/
def proj (e : (ι → T) ≃* N) (x : X) (i : ι) : Subgroup T :=
  (stab e x).map (Pi.evalMonoidHom (fun _ => T) i)

omit [Fintype ι] [DecidableEq ι] in
lemma mem_stab {e : (ι → T) ≃* N} {x : X} {f : ι → T} : f ∈ stab e x ↔ (e f : G) • x = x := Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
lemma mem_proj {e : (ι → T) ≃* N} {x : X} {i : ι} {t : T} :
    t ∈ proj e x i ↔ ∃ f ∈ stab e x, f i = t := Iff.rfl

/-- The conjugation by `g` permutes the factors by `σ`, and `a` gives the isomorphisms. -/
def Acts (e : (ι → T) ≃* N) (g : G) (σ : Equiv.Perm ι) (a : ι → MulAut T) : Prop :=
  ∀ f : ι → T, g * e f * g⁻¹ = e (fun i => a i (f (σ.symm i)))

/-- `G` permutes the factors, by the theorem on the normal subgroups of `T^ι`. -/
lemma exists_acts [N.Normal] [IsSimpleGroup T] (hT : ¬ IsMulCommutative T) (e : (ι → T) ≃* N)
    (g : G) : ∃ σ a, Acts e g σ a := by
  obtain ⟨a, σ, h⟩ := simpleNonabelianPowerAutomorphisms hT
    ((e.trans (MulAut.conjNormal g : MulAut N)).trans e.symm)
  refine ⟨σ, a, fun f => ?_⟩
  have h1 := congrArg (fun θ : MulAut (ι → T) => (e (θ f) : G)) h
  change (e (e.symm ((MulAut.conjNormal g : MulAut N) (e f))) : G) = _ at h1
  rw [MulEquiv.apply_symm_apply, MulAut.conjNormal_apply] at h1
  exact h1

omit [Fintype ι] [DecidableEq ι] in
/-- An element of `N` normalises each factor. -/
lemma Acts.mul_left {e : (ι → T) ≃* N} {g : G} {σ a} (h : Acts e g σ a) (u : ι → T) :
    Acts e (e u * g) σ (fun i => MulAut.conj (u i) * a i) := by
  intro f
  calc (e u : G) * g * e f * (e u * g)⁻¹ = e u * (g * e f * g⁻¹) * (e u : G)⁻¹ := by group
    _ = ((e u * e (fun i => a i (f (σ.symm i))) * (e u)⁻¹ : N) : G) := by rw [h f]; rfl
    _ = _ := by rw [← map_mul, ← map_inv, ← map_mul]; rfl

omit [Fintype ι] [DecidableEq ι] in
lemma Acts.mem_stab {e : (ι → T) ≃* N} {x : X} {g : G} {σ a} (h : Acts e g σ a)
    (hg : g ∈ stabilizer G x) (f : ι → T) :
    (fun i => a i (f (σ.symm i))) ∈ stab e x ↔ f ∈ stab e x := by
  change (e _ : G) ∈ stabilizer G x ↔ (e f : G) ∈ stabilizer G x
  rw [← h f, mul_mem_cancel_right (inv_mem hg), mul_mem_cancel_left hg]

omit [Fintype ι] [DecidableEq ι] in
/-- `g R_i g⁻¹ = R_{σ i}` for `g ∈ G_x`. -/
lemma Acts.mem_proj {e : (ι → T) ≃* N} {x : X} {g : G} {σ a} (h : Acts e g σ a)
    (hg : g ∈ stabilizer G x) (i : ι) (t : T) :
    a i t ∈ proj e x i ↔ t ∈ proj e x (σ.symm i) := by
  constructor
  · rintro ⟨f, hf, hft⟩
    change f i = a i t at hft
    have h1 : f = fun j => a j ((fun j => (a (σ j)).symm (f (σ j))) (σ.symm j)) := by
      funext j; simp
    rw [h1] at hf
    exact ⟨fun j => (a (σ j)).symm (f (σ j)), (h.mem_stab hg _).1 hf, by
      change (a (σ (σ.symm i))).symm (f (σ (σ.symm i))) = t
      rw [Equiv.apply_symm_apply, hft, MulEquiv.symm_apply_apply]⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨_, (h.mem_stab hg f).2 hf, rfl⟩

lemma center_trivial [IsSimpleGroup T] (hT : ¬ IsMulCommutative T) (z : T)
    (hz : ∀ t, z * t = t * z) : z = 1 := by
  have h := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center T)).resolve_right
    (fun h => hT (center_eq_top_iff.1 h))
  exact mem_bot.1 (h ▸ mem_center_iff.2 fun t => (hz t).symm)

omit [Fintype ι] in
lemma single_supp {A : Finset ι} {i : ι} (hi : i ∈ A) (t : T) : Supp A (Pi.mulSingle i t) :=
  fun j hj => Pi.mulSingle_eq_of_ne (fun h => hj (by rw [h]; exact hi)) _

omit [Fintype ι] in
/-- A normal subgroup of `T^ι` contains each factor to which it has a nontrivial projection. So it
is the product of these factors. -/
lemma factor_le [IsSimpleGroup T] (hT : ¬ IsMulCommutative T) (L : Subgroup (ι → T)) [L.Normal]
    {f : ι → T} (hf : f ∈ L) {i : ι} (hi : f i ≠ 1) (t : T) : Pi.mulSingle i t ∈ L := by
  let A : Subgroup T := L.comap (MonoidHom.mulSingle (fun _ => T) i)
  have hA : A.Normal := inferInstance
  have ht : A = ⊤ := by
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal A).resolve_left fun hbot => hi ?_
    refine center_trivial hT _ fun s => ?_
    have h1 : f * Pi.mulSingle i s * f⁻¹ * (Pi.mulSingle i s)⁻¹ ∈ L := by
      have := mul_mem hf (‹L.Normal›.conj_mem _ (inv_mem hf) (Pi.mulSingle i s))
      simpa only [mul_assoc] using this
    have h2 : f * Pi.mulSingle i s * f⁻¹ * (Pi.mulSingle i s)⁻¹
        = Pi.mulSingle i (f i * s * (f i)⁻¹ * s⁻¹) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have h3 : f i * s * (f i)⁻¹ * s⁻¹ ∈ A := by rw [h2] at h1; exact h1
    rw [hbot, mem_bot] at h3
    calc f i * s = (f i * s * (f i)⁻¹ * s⁻¹) * (s * f i) := by group
      _ = _ := by rw [h3, one_mul]
  exact (ht ▸ mem_top t : t ∈ A)

/-- If `N` is a minimal normal subgroup, `G` permutes the factors transitively. -/
lemma transitive_factors [IsSimpleGroup T] (hT : ¬ IsMulCommutative T) (e : (ι → T) ≃* N)
    (hN : N.IsMinimalNormal) (i j : ι) : ∃ g σ a, Acts e g σ a ∧ σ i = j := by
  have := hN.normal
  by_contra! hj
  -- the product of the factors in the orbit of `i`
  let Q : Subgroup G :=
    { carrier := {m | ∃ f, m = e f ∧ ∀ k, (∀ g σ a, Acts e g σ a → σ i ≠ k) → f k = 1}
      one_mem' := ⟨1, by simp, fun _ _ => rfl⟩
      mul_mem' := by
        rintro _ _ ⟨f, rfl, hf⟩ ⟨f', rfl, hf'⟩
        exact ⟨f * f', by simp, fun k hk => by simp [hf k hk, hf' k hk]⟩
      inv_mem' := by
        rintro _ ⟨f, rfl, hf⟩
        exact ⟨f⁻¹, by simp, fun k hk => by simp [hf k hk]⟩ }
  have hQ : Q.Normal := by
    refine ⟨?_⟩
    rintro _ ⟨f, rfl, hf⟩ g
    obtain ⟨σ, a, h⟩ := exists_acts hT e g
    refine ⟨_, h f, fun k hk => ?_⟩
    rw [hf (σ.symm k), map_one]
    intro g' σ' a' h' hik
    refine hk (g * g') (σ * σ') (fun i => a i * a' (σ.symm i)) (fun f' => ?_)
      (by rw [Equiv.Perm.mul_apply, hik, Equiv.apply_symm_apply])
    calc g * g' * e f' * (g * g')⁻¹ = g * (g' * e f' * g'⁻¹) * g⁻¹ := by group
      _ = _ := by rw [h' f', h]; rfl
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  rcases hN.eq_bot_or_eq hQ (by rintro _ ⟨f, rfl, -⟩; exact (e f).2) with h | h
  · have h1 : (e (Pi.mulSingle i t) : G) ∈ Q := by
      refine ⟨_, rfl, fun k hk => Pi.mulSingle_eq_of_ne (fun hki => ?_) _⟩
      exact hk 1 1 (fun _ => 1) (fun f => by simp [Equiv.Perm.one_def]) hki.symm
    rw [h, mem_bot] at h1
    have h2 : Pi.mulSingle i t = (1 : ι → T) := e.injective (Subtype.ext (by rw [h1, map_one]; rfl))
    exact ht (by simpa using congrFun h2 i)
  · have h1 : (e (Pi.mulSingle j t) : G) ∈ Q := by rw [h]; exact (e _).2
    obtain ⟨f, hf, h2⟩ := h1
    have h3 := e.injective (Subtype.ext hf)
    have h4 := h2 j (fun g σ a h => hj g σ a h)
    rw [← h3, Pi.mulSingle_eq_same] at h4
    exact ht h4

/-- As `G = N G_x` and `N` normalises each factor, also `G_x` permutes them transitively. -/
lemma transitive_factors_stab [IsSimpleGroup T] (hT : ¬ IsMulCommutative T) (e : (ι → T) ≃* N)
    (hN : N.IsMinimalNormal) (htr : Trans X N) (x : X) (i j : ι) :
    ∃ g ∈ stabilizer G x, ∃ σ a, Acts e g σ a ∧ σ i = j := by
  obtain ⟨g, σ, a, h, hij⟩ := transitive_factors hT e hN i j
  obtain ⟨n, hn, hx⟩ := htr (g • x) x
  obtain ⟨u, hu⟩ := e.surjective ⟨n, hn⟩
  refine ⟨e u * g, ?_, σ, _, h.mul_left u, hij⟩
  change ((e u : G) * g) • x = x
  rw [hu, mul_smul]; exact hx

omit [Fintype ι] [DecidableEq ι] in
/-- Step 5, the first half: the product of the projections of `N_x` is `N` or `N_x`. -/
lemma step5 [IsPreprimitive G X] [Nontrivial X] [Finite ι] [N.Normal] [IsSimpleGroup T]
    (hT : ¬ IsMulCommutative T) (e : (ι → T) ≃* N) (x : X) :
    (∀ i, proj e x i = ⊤) ∨ ∀ f, f ∈ stab e x ↔ ∀ i, f i ∈ proj e x i := by
  classical
  have := Fintype.ofFinite ι
  let K : Subgroup G := (Subgroup.pi Set.univ (proj e x)).map (N.subtype.comp e.toMonoidHom)
  have hK (f : ι → T) : (e f : G) ∈ K ↔ ∀ i, f i ∈ proj e x i := by
    constructor
    · rintro ⟨f', hf', h⟩
      obtain rfl := e.injective (Subtype.ext h)
      exact fun i => hf' i trivial
    · exact fun h => ⟨f, fun i _ => h i, rfl⟩
  have hsub (f : ι → T) (hf : f ∈ stab e x) (i : ι) : f i ∈ proj e x i := ⟨f, hf, rfl⟩
  rcases step4 x N K (by
      rintro n ⟨hn, hnx⟩
      obtain ⟨f, hf⟩ := e.surjective ⟨n, hn⟩
      obtain rfl : (e f : G) = n := by rw [hf]
      exact (hK f).2 (hsub f hnx)) (by rintro _ ⟨f, -, rfl⟩; exact (e f).2) (by
      rintro g hg _ ⟨f, hf, rfl⟩
      obtain ⟨σ, a, h⟩ := exists_acts hT e g
      change g * (e f : G) * g⁻¹ ∈ K
      rw [h f, hK]
      exact fun i => (h.mem_proj hg i _).2 (hf _ trivial)) with h | h
  · right
    refine fun f => ⟨hsub f, fun hf => ?_⟩
    have := (hK f).2 hf
    rw [h] at this
    exact this.2
  · left
    intro i
    rw [eq_top_iff]
    intro t _
    exact (hK (fun _ => t)).1 (by rw [h]; exact (e _).2) i

omit [DecidableEq ι] in
/-- `|X| |N_x| = |N|`. -/
lemma card_mul (e : (ι → T) ≃* N) (htr : Trans X N) (x : X) :
    Nat.card X * Nat.card (stab e x) = Nat.card T ^ Fintype.card ι := by
  let act : MulAction (ι → T) X := MulAction.compHom X (N.subtype.comp e.toMonoidHom)
  have : IsPretransitive (ι → T) X := ⟨fun y z => by
    obtain ⟨n, hn, h⟩ := htr y z
    obtain ⟨f, hf⟩ := e.surjective ⟨n, hn⟩
    exact ⟨f, by change (e f : G) • y = z; rw [hf]; exact h⟩⟩
  have h1 := index_stabilizer_of_transitive (ι → T) x
  have h2 := Subgroup.card_mul_index (stabilizer (ι → T) x)
  rw [h1, Nat.card_fun, Nat.card_eq_fintype_card (α := ι)] at h2
  rw [mul_comm]; exact h2

/-- Two different minimal normal subgroups `M₁` and `M₂` that are regular and have the product `N`:
each is the product of some of the factors, and each factor lies in exactly one of them. -/
lemma two_split [IsSimpleGroup T] (hT : ¬ IsMulCommutative T) (e : (ι → T) ≃* N)
    {M₁ M₂ : Subgroup G} (h1 : M₁.IsMinimalNormal) (h2 : M₂.IsMinimalNormal) (hne : M₁ ≠ M₂)
    (hN : N = M₁ ⊔ M₂) :
    ∃ A : Finset ι, (∀ f, (e f : G) ∈ M₁ ↔ Supp A f) ∧ ∀ f, (e f : G) ∈ M₂ ↔ Supp Aᶜ f := by
  have := h1.normal
  have := h2.normal
  let L (M : Subgroup G) : Subgroup (ι → T) := M.comap (N.subtype.comp e.toMonoidHom)
  let A (M : Subgroup G) : Finset ι := by
    classical exact Finset.univ.filter fun i => ∃ f ∈ L M, f i ≠ 1
  have hA (M : Subgroup G) (i : ι) : i ∈ A M ↔ ∃ f ∈ L M, f i ≠ 1 := by simp [A]
  have hL (M : Subgroup G) [M.Normal] (f : ι → T) : f ∈ L M ↔ Supp (A M) f := by
    have : (L M).Normal := inferInstance
    constructor
    · intro hf i hi
      by_contra h
      exact hi ((hA M i).2 ⟨f, hf, h⟩)
    · intro hf
      refine Subgroup.pi_mem_of_mulSingle_mem f fun i => ?_
      by_cases hi : i ∈ A M
      · obtain ⟨f', hf', hi'⟩ := (hA M i).1 hi
        exact factor_le hT (L M) hf' hi' _
      · rw [hf i hi, Pi.mulSingle_one]; exact one_mem _
  have hcompl : A M₂ = (A M₁)ᶜ := by
    ext i
    rw [Finset.mem_compl]
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    constructor
    · intro hi hi'
      have a1 := (hL M₁ (Pi.mulSingle i t)).2 (single_supp hi' t)
      have a2 := (hL M₂ (Pi.mulSingle i t)).2 (single_supp hi t)
      have a3 : (e (Pi.mulSingle i t) : G) = 1 :=
        (disjoint_def.1 (h1.disjoint_of_ne h2 hne)) a1 a2
      have a4 : Pi.mulSingle i t = (1 : ι → T) :=
        e.injective (Subtype.ext (by rw [a3, map_one]; rfl))
      exact ht (by simpa using congrFun a4 i)
    · intro hi
      have hmem : (e (Pi.mulSingle i t) : G) ∈ M₁ ⊔ M₂ := hN ▸ (e _).2
      obtain ⟨m₁, hm₁, m₂, hm₂, hm⟩ := mem_sup_of_normal_left.1 hmem
      obtain ⟨f₁, hf₁⟩ := e.surjective ⟨m₁, hN ▸ Subgroup.mem_sup_left hm₁⟩
      obtain ⟨f₂, hf₂⟩ := e.surjective ⟨m₂, hN ▸ Subgroup.mem_sup_right hm₂⟩
      have b1 : f₁ ∈ L M₁ := by change (e f₁ : G) ∈ M₁; rw [hf₁]; exact hm₁
      have b2 : f₂ ∈ L M₂ := by change (e f₂ : G) ∈ M₂; rw [hf₂]; exact hm₂
      have b3 : f₁ * f₂ = Pi.mulSingle i t := e.injective (Subtype.ext (by
        rw [map_mul, hf₁, hf₂]; exact hm))
      refine (hA M₂ i).2 ⟨f₂, b2, fun h => ht ?_⟩
      have b4 := congrFun b3 i
      rw [Pi.mul_apply, h, (hL M₁ f₁).1 b1 i hi, Pi.mulSingle_eq_same, one_mul] at b4
      exact b4.symm
  exact ⟨A M₁, hL M₁, hcompl ▸ hL M₂⟩

/-- Step 5: with two regular minimal normal subgroups `N_x` is not the product of its projections. -/
lemma two_not_product [IsSimpleGroup T] (hT : ¬ IsMulCommutative T) (e : (ι → T) ≃* N) (x : X)
    {M₁ M₂ : Subgroup G} (h1 : M₁.IsMinimalNormal) (h2 : M₂.IsMinimalNormal) (hne : M₁ ≠ M₂)
    (hN : N = M₁ ⊔ M₂) (r1 : Regular M₁ X) (r2 : Regular M₂ X) :
    ¬ ∀ f, f ∈ stab e x ↔ ∀ i, f i ∈ proj e x i := by
  intro hP
  obtain ⟨A, hA, hB⟩ := two_split hT e h1 h2 hne hN
  -- `N_x = (N_x ∩ M₁) × (N_x ∩ M₂) = 1`
  have hR (i : ι) (t : T) (ht : t ∈ proj e x i) : t = 1 := by
    have hs : (e (Pi.mulSingle i t) : G) • x = x := (hP _).2 fun j => by
      by_cases hj : j = i
      · subst hj; rwa [Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne hj]; exact one_mem _
    have h3 : (e (Pi.mulSingle i t) : G) = 1 := by
      by_cases hi : i ∈ A
      · exact OnanScottNormal.Regular.eq_one r1 ((hA _).2 (single_supp hi t)) hs
      · exact OnanScottNormal.Regular.eq_one r2
          ((hB _).2 (single_supp (Finset.mem_compl.2 hi) t)) hs
    have h4 : Pi.mulSingle i t = (1 : ι → T) :=
      e.injective (Subtype.ext (by rw [h3, map_one]; rfl))
    simpa using congrFun h4 i
  -- so `N` is regular, but it is larger than `M₁`
  have hle : M₂ ≤ M₁ := by
    intro m hm
    obtain ⟨n, hn, hnx⟩ := OnanScottNormal.Regular.trans r1 x (m • x)
    have h3 : n⁻¹ * m ∈ N := hN ▸ mul_mem (inv_mem (Subgroup.mem_sup_left hn)) (Subgroup.mem_sup_right hm)
    obtain ⟨f, hf⟩ := e.surjective ⟨_, h3⟩
    have h4 : f ∈ stab e x := by
      change (e f : G) • x = x
      rw [hf]
      change (n⁻¹ * m) • x = x
      rw [mul_smul, ← hnx, inv_smul_smul]
    have h5 : f = 1 := funext fun i => hR i _ ⟨f, h4, rfl⟩
    rw [h5, map_one] at hf
    have h6 : n⁻¹ * m = 1 := (congrArg Subtype.val hf).symm
    rw [← inv_mul_eq_one.1 h6]; exact hn
  exact (h1.eq_bot_or_eq h2.normal hle).elim h2.ne_bot (Ne.symm hne)

end Arche.Lessons.SolvableGrowth.OnanScottFactors
