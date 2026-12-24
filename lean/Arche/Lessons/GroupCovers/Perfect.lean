import Arche.Lessons.GroupCovers.Hopf

/-!
Universal central extensions of perfect groups. The candidate is `[F,F] / [F,R]`.
-/

namespace Arche.Lessons.GroupCovers.Perfect

open Subgroup

universe u v w

open scoped commutatorElement

/-- Step 1. A group with a universal central extension is perfect: compare the two maps
`e ↦ (π(e), 1)` and `e ↦ (π(e), π(e)[G,G])` to `G × G/[G,G]`. -/
lemma perfect_of_universal {G : Type u} [Group G] {E : Type v} [Group E] {π : E →* G}
    (h : IsUniversal.{u} π) : commutator G = ⊤ := by
  let p : G × Group.Abelianization G →* G := MonoidHom.fst _ _
  have hp : IsCentralExt p := ⟨Prod.fst_surjective, fun x hx => by
    rw [mem_center_iff]
    intro y
    have hx : x.1 = 1 := hx
    exact Prod.ext (by simp [hx]) (mul_comm _ _)⟩
  obtain ⟨_, _, uniq⟩ := h.2 _ p hp
  have e := (uniq (π.prod 1) (by ext; rfl)).trans
    (uniq (π.prod (Group.Abelianization.of.comp π)) (by ext; rfl)).symm
  rw [eq_top_iff]
  intro g _
  obtain ⟨x, rfl⟩ := h.1.surj g
  have : (1 : Group.Abelianization G) = Group.Abelianization.of (π x) :=
    congrArg Prod.snd (DFunLike.congr_fun e x)
  rw [← Group.Abelianization.ker_of]
  exact this.symm

variable {F : Type v} {G : Type u} [Group F] [Group G]

/-- The candidate `[F,F] / [F,R]`. -/
abbrev Cov (π : F →* G) : Type v := commutator F ⧸ (FR π).subgroupOf (commutator F)

/-- The homomorphism to `G` induced by `π`. -/
def cov (π : F →* G) : Cov π →* G :=
  QuotientGroup.lift _ (π.comp (commutator F).subtype) fun _ h => ((FR_le π) h).1

lemma cov_mk (π : F →* G) (x : commutator F) : cov π (x : Cov π) = π x := rfl

/-- Since `G` is perfect, `π` maps `[F,F]` onto `G`. -/
lemma onto {π : F →* G} (hπ : Function.Surjective π) (perf : commutator G = ⊤) (g : G) :
    ∃ x ∈ commutator F, π x = g := by
  have : (commutator F).map π = ⊤ := by
    rw [commutator_def, map_commutator, map_top_of_surjective _ hπ]; exact perf
  exact mem_map.mp (this ▸ mem_top g : g ∈ (commutator F).map π)

/-- An element of `R` commutes with all elements of `F` modulo `[F,R]`. -/
lemma commutes_mod {π : F →* G} {r : F} (hr : r ∈ π.ker) (y : F) :
    (y : F ⧸ FR π) * r = r * y := by
  rw [← commutatorElement_eq_one_iff_mul_comm]
  exact (QuotientGroup.eq_one_iff _).mpr (commutator_mem_commutator (mem_top y) hr)

/-- Step 2. The candidate is a central extension. -/
lemma cov_central {π : F →* G} (hπ : Function.Surjective π) (perf : commutator G = ⊤) :
    IsCentralExt (cov π) := by
  refine ⟨fun g => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, e⟩ := onto hπ perf g
    exact ⟨((⟨x, hx⟩ : commutator F) : Cov π), e⟩
  · induction y using QuotientGroup.induction_on with | H r =>
    rw [mem_center_iff]
    intro z
    induction z using QuotientGroup.induction_on with | H x =>
    exact QuotientGroup.eq.mpr (QuotientGroup.eq.mp (commutes_mod (π := π) hy x.1) :
      (x.1 * r.1)⁻¹ * (r.1 * x.1) ∈ FR π)

/-- Step 3. The candidate is perfect. -/
lemma cov_perfect {π : F →* G} (hπ : Function.Surjective π) (perf : commutator G = ⊤) :
    commutator (Cov π) = ⊤ := by
  -- `F = [F,F] R`
  have split (a : F) : ∃ a' : commutator F, ∃ r ∈ π.ker, a = a' * r := by
    obtain ⟨x, hx, e⟩ := onto hπ perf (π a)
    exact ⟨⟨x, hx⟩, x⁻¹ * a, by rw [MonoidHom.mem_ker, map_mul, map_inv, e]; simp, by simp⟩
  let mk := QuotientGroup.mk' ((FR π).subgroupOf (commutator F))
  let K : Subgroup F := ((commutator (Cov π)).comap mk).map (commutator F).subtype
  have FRK : FR π ≤ K := fun x hx => ⟨⟨x, ((FR_le π) hx).2⟩, by
    show mk _ ∈ commutator (Cov π)
    rw [show mk ⟨x, ((FR_le π) hx).2⟩ = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
    exact one_mem _, rfl⟩
  have le : commutator F ≤ K := by
    rw [commutator_def, commutator_le]
    intro a _ b _
    obtain ⟨a', r, hr, rfl⟩ := split a
    obtain ⟨b', s, hs, rfl⟩ := split b
    have inK : ⁅(a' : F), (b' : F)⁆ ∈ K := ⟨⁅a', b'⁆, by
      show mk ⁅a', b'⁆ ∈ commutator (Cov π)
      rw [map_commutatorElement]
      exact commutator_mem_commutator (mem_top _) (mem_top _), rfl⟩
    -- the commutator does not see the central factors
    have same : ((⁅(a' : F), (b' : F)⁆ : F) : F ⧸ FR π) = (⁅(a' : F) * r, (b' : F) * s⁆ : F) := by
      have cr (y : F) := commutes_mod hr y
      have cs (y : F) := commutes_mod hs y
      have key {Y : Type v} [Group Y] (a b r s : Y) (ra : a * r = r * a) (rb : b * r = r * b)
          (sa : a * s = s * a) (sb : b * s = s * b) (rs : r * s = s * r) :
          ⁅a, b⁆ = ⁅a * r, b * s⁆ := by
        have c1 : Commute r (b * s) := (Commute.mul_right rb.symm rs)
        have c2 : Commute s a := sa.symm
        calc ⁅a, b⁆ = a * b * a⁻¹ * b⁻¹ := rfl
          _ = a * b * (s * a⁻¹) * s⁻¹ * b⁻¹ := by rw [(c2.inv_right).eq]; group
          _ = a * (b * s) * a⁻¹ * (b * s)⁻¹ := by group
          _ = a * ((r * (b * s)) * r⁻¹) * a⁻¹ * (b * s)⁻¹ := by rw [c1.eq]; group
          _ = (a * r) * (b * s) * (a * r)⁻¹ * (b * s)⁻¹ := by group
      exact key (a' : F ⧸ FR π) (b' : F) (r : F) (s : F) (cr _) (cr _) (cs _) (cs _) (cs _)
    have d := FRK (QuotientGroup.eq.mp same)
    have e := mul_mem inK d
    rwa [mul_inv_cancel_left] at e
  rw [eq_top_iff]
  rintro y -
  induction y using QuotientGroup.induction_on with | H x =>
  obtain ⟨z, hz, e⟩ := le x.2
  rw [← (Subtype.ext e : z = x)]
  exact hz

/-- Step 4. The candidate is universal. -/
lemma cov_universal [IsFreeGroup F] {π : F →* G} (hπ : Function.Surjective π)
    (perf : commutator G = ⊤) : IsUniversal.{w} (cov π) := by
  refine ⟨cov_central hπ perf, fun X _ p hp => ?_⟩
  obtain ⟨f, hf⟩ := lift_free π hp.surj
  have k : FR π ≤ f.ker := kills fun r hr => hp.central ((DFunLike.congr_fun hf r).trans hr)
  refine ⟨QuotientGroup.lift _ (f.comp (commutator F).subtype) fun x hx => k hx,
    QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x : commutator F => DFunLike.congr_fun hf x.1), ?_⟩
  intro f₁ h₁
  refine MonoidHom.ext fun e => agree hp.central (h₁.trans ?_) (cov_perfect hπ perf ▸ mem_top e)
  exact (QuotientGroup.monoidHom_ext _
    (MonoidHom.ext fun x : commutator F => DFunLike.congr_fun hf x.1)).symm

/-- The kernel of the candidate is `(R ∩ [F,F]) / [F,R]`. -/
lemma cov_kernel (π : F →* G) : Nonempty (Hopf π ≃* (cov π).ker) := by
  let q : ↥(π.ker ⊓ commutator F) →* (cov π).ker :=
    ((QuotientGroup.mk' ((FR π).subgroupOf (commutator F))).comp
      (Subgroup.inclusion inf_le_right)).codRestrict _ fun x => x.2.1
  have surj : Function.Surjective q := by
    rintro ⟨y, hy⟩
    induction y using QuotientGroup.induction_on with | H x =>
    exact ⟨⟨x.1, hy, x.2⟩, rfl⟩
  have ker : (FR π).subgroupOf (π.ker ⊓ commutator F) = q.ker := by
    ext x
    rw [mem_subgroupOf, MonoidHom.mem_ker, Subtype.ext_iff]
    exact (QuotientGroup.eq_one_iff (N := (FR π).subgroupOf (commutator F))
      (⟨x.1, x.2.2⟩ : commutator F)).symm
  exact ⟨(QuotientGroup.quotientMulEquivOfEq ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective q surj)⟩

/-- Universal central extensions are isomorphic over `G`, so their kernels are isomorphic. -/
lemma kernels {E E' : Type u} [Group E] [Group E'] {π : E →* G} {π' : E' →* G}
    (h : IsUniversal.{u} π) (h' : IsUniversal.{u} π') : Nonempty (π.ker ≃* π'.ker) := by
  obtain ⟨f, hf, -⟩ := h.2 E' π' h'.1
  obtain ⟨g, hg, -⟩ := h'.2 E π h.1
  have hf' (e) : π' (f e) = π e := DFunLike.congr_fun hf e
  have hg' (e) : π (g e) = π' e := DFunLike.congr_fun hg e
  have gf : g.comp f = MonoidHom.id E := (h.2 E π h.1).unique
    (by rw [← MonoidHom.comp_assoc, hg, hf]) (MonoidHom.comp_id _)
  have fg : f.comp g = MonoidHom.id E' := (h'.2 E' π' h'.1).unique
    (by rw [← MonoidHom.comp_assoc, hf, hg]) (MonoidHom.comp_id _)
  let f' : π.ker →* π'.ker := (f.comp π.ker.subtype).codRestrict _ fun x => (hf' x).trans x.2
  let g' : π'.ker →* π.ker := (g.comp π'.ker.subtype).codRestrict _ fun x => (hg' x).trans x.2
  exact ⟨f'.toMulEquiv g' (MonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun gf x.1))
    (MonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun fg x.1))⟩

/-- grp.covers.perfect.proof. Parts (a), (b) and (c), and the remark on the trivial group. -/
theorem perfect (G : Type u) [Group G] :
    ((∃ (E : Type u) (_ : Group E) (π : E →* G), IsUniversal.{u} π) ↔ commutator G = ⊤) ∧
    (commutator G = ⊤ → ∀ (F : Type v) [Group F] [IsFreeGroup F] (π : F →* G),
      Function.Surjective π → IsUniversal.{w} (cov π) ∧ commutator (Cov π) = ⊤) ∧
    (∀ (E : Type u) [Group E] (π : E →* G), IsUniversal.{u} π →
      Nonempty (Additive π.ker ≃+ H2 G)) ∧
    (Subsingleton G → commutator G = ⊤ ∧ IsUniversal.{w} (MonoidHom.id G)) := by
  have b (perf : commutator G = ⊤) : IsUniversal.{u} (cov (Hopf.pr G)) :=
    cov_universal Hopf.pr_surj perf
  refine ⟨⟨fun ⟨E, _, π, h⟩ => perfect_of_universal h, fun perf => ⟨_, _, _, b perf⟩⟩,
    fun perf F _ _ π hπ => ⟨cov_universal hπ perf, cov_perfect hπ perf⟩, ?_, ?_⟩
  · -- Step 5
    intro E _ π h
    obtain ⟨e₁⟩ := kernels h (b (perfect_of_universal h))
    obtain ⟨e₂⟩ := cov_kernel (Hopf.pr G)
    obtain ⟨e₃⟩ := Hopf.formula (Hopf.pr G) Hopf.pr_surj
    exact ⟨(MulEquiv.toAdditive (e₁.trans e₂.symm)).trans e₃.symm⟩
  · intro _
    refine ⟨Subsingleton.elim _ _, ⟨Function.surjective_id, fun x _ => ?_⟩, fun X _ p _ => ?_⟩
    · rw [Subsingleton.elim x 1]; exact one_mem _
    · exact ⟨1, MonoidHom.ext fun _ => Subsingleton.elim _ _,
        fun f _ => MonoidHom.ext fun x => by rw [Subsingleton.elim x 1, map_one, map_one]⟩

end Arche.Lessons.GroupCovers.Perfect
