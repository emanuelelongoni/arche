import Arche.Lessons.LieRings.VanishingShared
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-!
# Extensions of an abelian group whose automorphisms of `p`-power order are inner

The first two steps of the proof of Gaschütz's theorem, and two auxiliary facts on finite abelian
`p`-groups.
-/

namespace Arche.Lessons.OuterAutomorphisms.Shared

open groupCohomology LieRings.VanishingShared Multiplicative

/-- Each automorphism of `G` whose order is a power of `p` is inner. -/
def AllInner (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ α : MulAut G, (∃ k, α ^ p ^ k = 1) → ∃ g, ∀ h, α h = g * h * g⁻¹

theorem AllInner.transfer {p : ℕ} {G P : Type*} [Group G] [Group P] (h : AllInner p G)
    (e : G ≃* P) : AllInner p P := by
  rintro α ⟨k, hk⟩
  have hpow (n : ℕ) (x : G) : (((e.trans α).trans e.symm : MulAut G) ^ n) x =
      e.symm ((α ^ n) (e x)) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, MulAut.mul_apply, MulAut.mul_apply, ih]; simp
  obtain ⟨g, hg⟩ := h ((e.trans α).trans e.symm) ⟨k, by ext x; rw [hpow, hk]; simp⟩
  refine ⟨e g, fun y => ?_⟩
  have := congrArg e (hg (e.symm y))
  simpa using this

section Extension

variable {G Q A : Type*} [Group G] [Group Q] [AddCommGroup A] [DistribMulAction Q A]

/-- `G` is an extension of the module `A` by `Q`, and `Q` acts by conjugation. -/
structure Ext (ι : Multiplicative A →* G) (π : G →* Q) : Prop where
  inj : Function.Injective ι
  surj : Function.Surjective π
  ker : ∀ g, π g = 1 ↔ ∃ a, ι (ofAdd a) = g
  act : ∀ g a, g * ι (ofAdd a) * g⁻¹ = ι (ofAdd (π g • a))

variable {ι : Multiplicative A →* G} {π : G →* Q}

theorem Ext.comm (E : Ext ι π) (g : G) (a : A) : g * ι (ofAdd a) = ι (ofAdd (π g • a)) * g := by
  rw [← E.act, inv_mul_cancel_right]

theorem Ext.π_ι (E : Ext ι π) (a : A) : π (ι (ofAdd a)) = 1 := (E.ker _).2 ⟨a, rfl⟩

/-- `δ(g) = d(gA) g` for a derivation `d`. -/
def Ext.delta (E : Ext ι π) (d : Q → A) (hd : IsCocycle₁ d) : G →* G :=
  MonoidHom.mk' (fun g => ι (ofAdd (d (π g))) * g) fun g h => by
    have e := E.comm g (d (π h))
    rw [map_mul, hd, add_comm, ofAdd_add, map_mul, mul_assoc, ← mul_assoc _ g h, ← e]
    simp only [mul_assoc]

theorem Ext.delta_apply (E : Ext ι π) (d : Q → A) (hd : IsCocycle₁ d) (g : G) :
    E.delta d hd g = ι (ofAdd (d (π g))) * g := rfl

/-- The automorphism `δ`. -/
def Ext.deltaAut (E : Ext ι π) (d : Q → A) (hd : IsCocycle₁ d) : MulAut G :=
  have hd' : IsCocycle₁ fun q => - d q := fun q r => by
    change -d (q * r) = q • -d r + -d q
    rw [hd, smul_neg]; abel
  { E.delta d hd with
    invFun := E.delta _ hd'
    left_inv := fun g => by
      change E.delta _ hd' (E.delta d hd g) = g
      rw [E.delta_apply, E.delta_apply, map_mul, E.π_ι, one_mul, ← mul_assoc, ← map_mul,
        ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one, one_mul]
    right_inv := fun g => by
      change E.delta d hd (E.delta _ hd' g) = g
      rw [E.delta_apply, E.delta_apply, map_mul, E.π_ι, one_mul, ← mul_assoc, ← map_mul,
        ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one, one_mul] }

theorem Ext.deltaAut_pow (E : Ext ι π) (d : Q → A) (hd : IsCocycle₁ d) (k : ℕ) (g : G) :
    (E.deltaAut d hd ^ k) g = ι (ofAdd (k • d (π g))) * g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih]
    change ι (ofAdd (d (π _))) * _ = _
    rw [map_mul, E.π_ι, one_mul, ← mul_assoc, ← map_mul, ← ofAdd_add, succ_nsmul']

/-- Step 1. The automorphism `δ` is the conjugation by an element of `C_G(A) = A`, and so the
derivation is principal. -/
theorem Ext.step1 (E : Ext ι π) {p : ℕ} (hG : AllInner p G) (hf : ∀ q : Q, (∀ a : A, q • a = a) → q = 1)
    (hA : ∃ n, ∀ a : A, p ^ n • a = 0) : Van1 Q A := by
  intro d hd
  obtain ⟨n, hn⟩ := hA
  obtain ⟨u, hu⟩ := hG (E.deltaAut d hd) ⟨n, by ext g; rw [E.deltaAut_pow, hn]; simp⟩
  have hu' (g : G) : ι (ofAdd (d (π g))) * g = u * g * u⁻¹ := hu g
  -- `u` centralises `A`
  have h1 : π u = 1 := hf _ fun a => by
    have := hu' (ι (ofAdd a))
    rw [E.π_ι, map_one_of_isCocycle₁ hd, ofAdd_zero, map_one, one_mul, E.act] at this
    exact (ofAdd.injective (E.inj this)).symm
  obtain ⟨a, rfl⟩ := (E.ker u).1 h1
  refine ⟨-a, fun q => ?_⟩
  obtain ⟨g, rfl⟩ := E.surj q
  have h2 : ι (ofAdd (d (π g))) = ι (ofAdd (a - π g • a)) := by
    have := eq_mul_inv_of_mul_eq (hu' g)
    rw [this, sub_eq_add_neg, ofAdd_add, map_mul, ← smul_neg, ← E.act, ofAdd_neg, map_inv]
    group
  rw [ofAdd.injective (E.inj h2), smul_neg]; abel

/-- Step 2, the first claim: `H²(Q, A) = 0` gives a homomorphic section. -/
theorem Ext.splits (E : Ext ι π) (h : Van2 Q A) : ∃ s : Q →* G, ∀ q, π (s q) = q := by
  choose t ht using E.surj
  have hex (q r : Q) : ∃ a, ι (ofAdd a) = t q * t r * (t (q * r))⁻¹ :=
    (E.ker _).1 (by simp [ht])
  choose f hf using hex
  have hf' (q r : Q) : t q * t r = ι (ofAdd (f q r)) * t (q * r) := by rw [hf]; group
  obtain ⟨c, hc⟩ := h (fun z => f z.1 z.2) fun q r u => by
    refine ofAdd.injective (E.inj (mul_right_cancel (b := t (q * r * u)) ?_))
    change ι (ofAdd (f (q * r) u + f q r)) * _ = ι (ofAdd (q • f r u + f q (r * u))) * _
    rw [add_comm, ofAdd_add, map_mul, mul_assoc, ← hf', ← mul_assoc, ← hf', ofAdd_add, map_mul,
      mul_assoc _ _ (t (q * r * u)), mul_assoc q r u, ← hf', ← mul_assoc]
    have := E.comm (t q) (f r u)
    rw [ht] at this
    rw [← this, mul_assoc, mul_assoc, ← hf']
  refine ⟨MonoidHom.mk' (fun q => ι (ofAdd (-c q)) * t q) fun q r => ?_, fun q => ?_⟩
  · have e : -c (q * r) = -c q + q • -c r + f q r := by
      have : f q r = q • c r - c (q * r) + c q := (hc q r).symm
      rw [this, smul_neg]; abel
    have := E.comm (t q) (-c r)
    rw [ht] at this
    rw [e, ofAdd_add, map_mul, mul_assoc, ← hf', ofAdd_add, map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (t q) (ι _), this]
    simp only [mul_assoc]
  · change π (_ * _) = q
    rw [map_mul, E.π_ι, one_mul, ht]

end Extension

section Semidirect

variable (Q A : Type*) [Group Q] [AddCommGroup A] [DistribMulAction Q A]

/-- The action of `Q` on `A`, written multiplicatively. -/
def actHom : Q →* MulAut (Multiplicative A) where
  toFun q := AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv A q)
  map_one' := by ext a; exact congrArg ofAdd (one_smul Q (toAdd a))
  map_mul' q r := by ext a; exact congrArg ofAdd (mul_smul q r (toAdd a))

/-- The semidirect product `A ⋊ Q`. -/
abbrev Semi := Multiplicative A ⋊[actHom Q A] Q

variable {Q A}

@[simp] theorem actHom_apply (q : Q) (a : A) : actHom Q A q (ofAdd a) = ofAdd (q • a) := rfl

theorem Ext.semi {G : Type*} [Group G] {ι : Multiplicative A →* G} {π : G →* Q} (E : Ext ι π)
    (h : Van2 Q A) : Nonempty (G ≃* Semi Q A) := by
  obtain ⟨s, hs⟩ := E.splits h
  let F : Semi Q A →* G := SemidirectProduct.lift ι s fun q => by
    ext a
    have := E.act (s q) a
    rw [hs] at this
    exact this.symm
  have hF (x : Semi Q A) : F x = ι x.left * s x.right := rfl
  refine ⟨(MulEquiv.ofBijective F ⟨(injective_iff_map_eq_one F).2 fun x hx => ?_, fun g => ?_⟩).symm⟩
  · rw [hF] at hx
    have h1 : x.right = 1 := by
      have := congrArg π hx
      rwa [map_mul, hs, map_one, show π (ι x.left) = 1 from E.π_ι x.left.toAdd, one_mul] at this
    rw [h1, map_one, mul_one] at hx
    exact SemidirectProduct.ext (E.inj (hx.trans (map_one ι).symm)) h1
  · obtain ⟨a, ha⟩ := (E.ker (g * (s (π g))⁻¹)).1 (by rw [map_mul, map_inv, hs, mul_inv_cancel])
    exact ⟨⟨ofAdd a, π g⟩, by rw [hF]; change ι (ofAdd a) * s (π g) = g; rw [ha]; group⟩

/-- Step 2, the second claim: an automorphism of `p`-power order that commutes with `Q` is the
action of a central element of `Q`. -/
theorem step2 {p : ℕ} (hG : AllInner p (Semi Q A)) (β : A ≃+ A)
    (hβ : ∀ (q : Q) (a : A), β (q • a) = q • β a) (hp : ∃ k, ∀ a, β^[p ^ k] a = a) :
    ∃ x ∈ Subgroup.center Q, ∀ a : A, x • a = β a := by
  obtain ⟨k, hk⟩ := hp
  let B : MulAut (Semi Q A) :=
    { toFun := fun x => ⟨ofAdd (β x.left.toAdd), x.right⟩
      invFun := fun x => ⟨ofAdd (β.symm x.left.toAdd), x.right⟩
      left_inv := fun x => SemidirectProduct.ext (congrArg ofAdd (β.symm_apply_apply _)) rfl
      right_inv := fun x => SemidirectProduct.ext (congrArg ofAdd (β.apply_symm_apply _)) rfl
      map_mul' := fun x y => SemidirectProduct.ext (congrArg ofAdd (by
        change β (x.left.toAdd + x.right • y.left.toAdd) = _
        rw [map_add, hβ]; rfl)) rfl }
  have hB (n : ℕ) (x : Semi Q A) : (B ^ n) x = ⟨ofAdd (β^[n] x.left.toAdd), x.right⟩ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, Function.iterate_succ_apply']; rfl
  obtain ⟨g, hg⟩ := hG B ⟨k, by ext x : 1; rw [hB, hk]; rfl⟩
  refine ⟨g.right, Subgroup.mem_center_iff.2 fun q => ?_, fun a => ?_⟩
  · have := congrArg SemidirectProduct.right (hg (SemidirectProduct.inr q))
    change q = g.right * q * g.right⁻¹ at this
    exact eq_mul_inv_iff_mul_eq.1 this
  · have := congrArg SemidirectProduct.left ((hg (SemidirectProduct.inl (ofAdd a))))
    change ofAdd (β a) = _ at this
    have h2 := congrArg SemidirectProduct.left (eq_mul_inv_iff_mul_eq.1
      (hg (SemidirectProduct.inl (ofAdd a))))
    have h3 : β a + g.left.toAdd = g.left.toAdd + g.right • a := by
      have := congrArg toAdd h2
      change β a + (1 : Q) • g.left.toAdd = _ at this
      rw [one_smul] at this
      exact this
    rw [add_comm] at h3
    exact (add_left_cancel h3).symm

end Semidirect

section Abelian

variable {A : Type*} [AddCommGroup A] {p : ℕ}

/-- If `R ⊆ H + pR` in a group killed by a power of `p`, then `R ⊆ H`. -/
theorem nakayama (hA : ∃ n, ∀ a : A, p ^ n • a = 0) (H R : AddSubgroup A)
    (h : ∀ r ∈ R, ∃ a ∈ H, ∃ s ∈ R, r = a + p • s) : R ≤ H := by
  obtain ⟨n, hn⟩ := hA
  have key (k : ℕ) : ∀ r ∈ R, ∃ a ∈ H, ∃ s ∈ R, r = a + p ^ k • s := by
    induction k with
    | zero => exact fun r hr => ⟨0, H.zero_mem, r, hr, by simp⟩
    | succ k ih =>
      intro r hr
      obtain ⟨a, ha, s, hs, rfl⟩ := ih r hr
      obtain ⟨b, hb, t, ht, rfl⟩ := h s hs
      exact ⟨a + p ^ k • b, H.add_mem ha (H.nsmul_mem hb _), t, ht, by
        rw [smul_add, ← mul_smul, ← pow_succ, add_assoc]⟩
  intro r hr
  obtain ⟨a, ha, s, -, rfl⟩ := key n r hr
  rwa [hn, add_zero]

/-- Below a proper subgroup `R` with `pA ⊆ R` and an element `z` with `pz = 0` there is a
homomorphism `φ ≠ 0` that is trivial on `R` and has all its values in `ℤz`. -/
theorem exists_hom [Fact p.Prime] (R : AddSubgroup A) (hR : R ≠ ⊤) (hp : ∀ a : A, p • a ∈ R)
    {z : A} (hz : p • z = 0) (hz0 : z ≠ 0) :
    ∃ φ : A →+ A, φ ≠ 0 ∧ (∀ a ∈ R, φ a = 0) ∧ ∀ a, φ a ∈ AddSubgroup.zmultiples z := by
  obtain ⟨_⟩ : Nonempty (Module (ZMod p) (A ⧸ R)) := ⟨AddCommGroup.zmodModule fun x => by
    induction x using QuotientAddGroup.induction_on with
    | H a => exact (QuotientAddGroup.eq_zero_iff (p • a)).2 (hp a)⟩
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_lt hR.lt_top
  have ha' : (a : A ⧸ R) ≠ 0 := fun h => ha ((QuotientAddGroup.eq_zero_iff a).1 h)
  obtain ⟨f, hf⟩ : ∃ f : (A ⧸ R) →ₗ[ZMod p] ZMod p, f a ≠ 0 := by
    by_contra! h
    exact ha' ((Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 h)
  let l : ZMod p →+ A := ZMod.lift p ⟨zmultiplesHom A z, by simpa using hz⟩
  have hl (n : ℤ) : l n = n • z := by simp [l]
  refine ⟨(l.comp f.toAddMonoidHom).comp (QuotientAddGroup.mk' R), fun h => ?_, fun b hb => ?_,
    fun b => ?_⟩
  · have h1 : l (f a) = 0 := DFunLike.congr_fun h a
    refine hz0 ?_
    have h2 : ∀ c : ZMod p, l c = 0 → l 1 = 0 ∨ c = 0 := fun c hc => by
      by_cases h0 : c = 0
      · exact Or.inr h0
      · left
        obtain ⟨n, hn⟩ := ZMod.intCast_surjective c⁻¹
        have : (1 : ZMod p) = n • c := by rw [zsmul_eq_mul, hn, inv_mul_cancel₀ h0]
        rw [this, map_zsmul, hc, smul_zero]
    have := (h2 _ h1).resolve_right hf
    simpa using (hl 1).symm.trans (by simpa using this)
  · change l (f (b : A ⧸ R)) = 0
    rw [(QuotientAddGroup.eq_zero_iff b).2 hb, map_zero, map_zero]
  · change l (f (b : A ⧸ R)) ∈ _
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (f (b : A ⧸ R))
    rw [← hn, hl]
    exact ⟨n, rfl⟩

/-- `1 + φ` for `φ² = 0`. -/
def oneAdd (φ : A →+ A) (h : ∀ a, φ (φ a) = 0) : A ≃+ A where
  toFun a := a + φ a
  invFun a := a - φ a
  left_inv a := by simp [h]
  right_inv a := by simp [h]
  map_add' a b := by rw [map_add]; abel

theorem oneAdd_pow (φ : A →+ A) (h : ∀ a, φ (φ a) = 0) (n : ℕ) (a : A) :
    (oneAdd φ h)^[n] a = a + n • φ a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change a + n • φ a + φ (a + n • φ a) = _
    rw [map_add, map_nsmul, h, smul_zero, add_zero, succ_nsmul, add_assoc]

end Abelian

end Arche.Lessons.OuterAutomorphisms.Shared
