import Arche.Lessons.Ulm.Shared

/-!
# Extending an isomorphism of finite subgroups by one element

Steps 1 to 3 of the proof of Ulm's theorem. A height-preserving isomorphism `V : S → T` between
finite subgroups `S ≤ A` and `T ≤ B` is given by its graph, a finite subgroup of `A × B`.
-/

namespace Arche.Lessons.Ulm.Extension

open Shared

universe u

variable {p : ℕ} {A B : Type u} [AddCommGroup A] [AddCommGroup B]

section Step1

variable {Γ : Type u} [AddCommGroup Γ]

/-- `S_σ^* = {s ∈ S_σ : ps ∈ A_{σ+2}}`, where `S` is the image of `i : Γ → A`. -/
noncomputable def star (p : ℕ) (i : Γ →+ A) (σ : Ordinal.{u}) : AddSubgroup Γ :=
  (D p A σ ⊓ (D p A (σ + 1 + 1)).comap (nsmulAddMonoidHom p)).comap i

/-- `S_σ = S ∩ A_σ`. -/
noncomputable def below (p : ℕ) (i : Γ →+ A) (σ : Ordinal.{u}) : AddSubgroup Γ := (D p A σ).comap i

/-- `x` has the height `σ` and is proper with respect to the image of `i`. -/
def Proper (p : ℕ) (i : Γ →+ A) (σ : Ordinal.{u}) (x : A) : Prop :=
  x ∈ D p A σ ∧ ∀ s : Γ, x + i s ∉ D p A (σ + 1)

theorem Proper.not_mem {i : Γ →+ A} {σ : Ordinal.{u}} {x : A} (h : Proper p i σ x) :
    x ∉ D p A (σ + 1) := by simpa using h.2 0

/-- Adding an element of greater height to a proper element changes nothing. -/
theorem Proper.add {i : Γ →+ A} {σ : Ordinal.{u}} {x v : A} (h : Proper p i σ x)
    (hv : v ∈ D p A (σ + 1)) : Proper p i σ (x + v) :=
  ⟨add_mem h.1 (D_anti le_self_add hv), fun s hs => h.2 s (by
    have := sub_mem hs hv
    rwa [show x + v + i s - v = x + i s by abel] at this)⟩

/-- Step 1. The injective map `U` from `S_σ^* / S_{σ+1}` to `A_σ[p] / A_{σ+1}[p]`, with
`U(s) = s - y` for `ps = py` and `y ∈ A_{σ+1}`. It is not surjective if and only if `A_σ[p]`
contains an element of height `σ` that is proper with respect to `S`. -/
theorem step1 (i : Γ →+ A) (σ : Ordinal.{u}) :
    ∃ U : star p i σ ⧸ (below p i (σ + 1)).addSubgroupOf (star p i σ) →+ F p A σ,
      Function.Injective U ∧
        (¬ Function.Surjective U ↔ ∃ w : A, p • w = 0 ∧ Proper p i σ w) := by
  have hex (s : star p i σ) : ∃ y ∈ D p A (σ + 1), p • y = p • i s := mem_D_succ.1 s.2.2
  choose y hy hpy using hex
  let m (s : star p i σ) : T p A σ := ⟨i s - y s,
    show i s - y s ∈ D p A σ from sub_mem s.2.1 (D_anti le_self_add (hy s)), by
    change p • (i s - y s) = 0
    rw [smul_sub, hpy, sub_self]⟩
  have hmem (t : T p A σ) : ((t : F p A σ) = 0) ↔ (t : A) ∈ D p A (σ + 1) := by
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact ⟨fun h => h.1, fun h => ⟨h, t.2.2⟩⟩
  let U₀ : star p i σ →+ F p A σ := AddMonoidHom.mk' (fun s => (m s : F p A σ)) fun s t => by
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub, hmem]
    change i (s + t : Γ) - y (s + t) - (i s - y s + (i t - y t)) ∈ _
    rw [map_add, show i s + i t - y (s + t) - (i s - y s + (i t - y t)) = y s + y t - y (s + t) by
      abel]
    exact sub_mem (add_mem (hy s) (hy t)) (hy _)
  have hU₀ (s : star p i σ) : U₀ s = (m s : F p A σ) := rfl
  have hker (s : star p i σ) : U₀ s = 0 ↔ i s ∈ D p A (σ + 1) := by
    rw [hU₀, hmem]
    change i s - y s ∈ _ ↔ _
    exact ⟨fun h => by simpa using add_mem h (hy s), fun h => sub_mem h (hy s)⟩
  let U := QuotientAddGroup.lift ((below p i (σ + 1)).addSubgroupOf (star p i σ)) U₀
    fun s hs => (hker s).2 hs
  refine ⟨U, (injective_iff_map_eq_zero U).2 fun x hx => ?_, ?_⟩
  · induction x using QuotientAddGroup.induction_on with | H s => ?_
    exact (QuotientAddGroup.eq_zero_iff s).2 ((hker s).1 hx)
  -- `w` is not proper if and only if its class is in the image
  have key (w : T p A σ) :
      (∃ s : Γ, (w : A) + i s ∈ D p A (σ + 1)) ↔ ∃ x, U x = (w : F p A σ) := by
    constructor
    · rintro ⟨s, hs⟩
      have hs1 : i (-s) ∈ D p A σ := by
        have := sub_mem (show (w : A) ∈ D p A σ from w.2.1) (D_anti le_self_add hs)
        rwa [sub_add_cancel_left, ← map_neg] at this
      have hs2 : p • i (-s) ∈ D p A (σ + 1 + 1) := by
        have h1 := neg_mem (nsmul_mem_succ hs)
        have h2 : p • (w : A) = 0 := w.2.2
        rwa [smul_add, h2, zero_add, ← smul_neg, ← map_neg] at h1
      obtain ⟨s', hs'⟩ : ∃ s' : star p i σ, (s' : Γ) = -s := ⟨⟨-s, hs1, hs2⟩, rfl⟩
      refine ⟨(s' : _ ⧸ _), ?_⟩
      change U₀ _ = _
      rw [hU₀, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, hmem]
      change i s' - y s' - w ∈ _
      rw [hs', map_neg, show -i s - y s' - w = -(w + i s) - y s' by abel]
      exact sub_mem (neg_mem hs) (hy _)
    · rintro ⟨x, hx⟩
      induction x using QuotientAddGroup.induction_on with | H s => ?_
      have h1 : U₀ s = w := hx
      rw [hU₀, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, hmem] at h1
      change i s - y s - w ∈ _ at h1
      refine ⟨-s, ?_⟩
      have h2 := sub_mem (neg_mem h1) (hy s)
      rwa [show -(i s - y s - w) - y s = w + -i s by abel, ← map_neg] at h2
  constructor
  · intro h
    simp only [Function.Surjective, not_forall] at h
    obtain ⟨f, hf⟩ := h
    induction f using QuotientAddGroup.induction_on with | H w => ?_
    rw [← key] at hf
    push Not at hf
    exact ⟨w, w.2.2, w.2.1, hf⟩
  · rintro ⟨w, hw, hw1, hw2⟩ h
    obtain ⟨s, hs⟩ := (key ⟨w, hw1, hw⟩).2 (h _)
    exact hw2 s hs

/-- If the maps `i` and `j` from a finite group preserve heights, and `f_σ(A) = f_σ(B)`, then `B`
has a proper element of height `σ` that is killed by `p`, if `A` has one: the two finite spaces
`S_σ^* / S_{σ+1}` agree. -/
theorem partner [Fact p.Prime] [Finite Γ] (i : Γ →+ A) (j : Γ →+ B)
    (hij : ∀ (s : Γ) (σ : Ordinal.{u}), i s ∈ D p A σ ↔ j s ∈ D p B σ) {σ : Ordinal.{u}} (hf : ulm p A σ = ulm p B σ)
    (h : ∃ w : A, p • w = 0 ∧ Proper p i σ w) : ∃ w : B, p • w = 0 ∧ Proper p j σ w := by
  obtain ⟨U, hU, hU'⟩ := step1 (p := p) i σ
  obtain ⟨W, hW, hW'⟩ := step1 (p := p) j σ
  have e1 : star p i σ = star p j σ := by
    ext s
    refine and_congr (hij s σ) ?_
    change p • i s ∈ D p A (σ + 1 + 1) ↔ p • j s ∈ D p B (σ + 1 + 1)
    rw [← map_nsmul, ← map_nsmul]
    exact hij _ _
  have e2 : below p i (σ + 1) = below p j (σ + 1) := by ext s; exact hij s _
  have e3 : Nat.card (star p i σ ⧸ (below p i (σ + 1)).addSubgroupOf (star p i σ)) =
      Nat.card (star p j σ ⧸ (below p j (σ + 1)).addSubgroupOf (star p j σ)) := by rw [e1, e2]
  obtain ⟨E⟩ : Nonempty (F p A σ ≃ₗ[ZMod p] F p B σ) := nonempty_linearEquiv_of_rank_eq hf
  rw [← hW']
  intro hs
  refine hU'.2 h ?_
  have : Finite (F p B σ) := Finite.of_surjective W hs
  have : Finite (F p A σ) := Finite.of_equiv _ E.symm.toEquiv
  exact ((Nat.bijective_iff_injective_and_card U).2 ⟨hU, by
    rw [e3, Nat.card_congr (Equiv.ofBijective W ⟨hW, hs⟩), Nat.card_congr E.toEquiv]⟩).2

end Step1

/-- The finite subgroup `Γ` of `A × B` is the graph of a height-preserving isomorphism. For reduced
groups `0` is the only element in all `A_σ`, so `Γ` is indeed the graph of a bijection. -/
def Good (p : ℕ) (Γ : AddSubgroup (A × B)) : Prop :=
  ∀ γ ∈ Γ, ∀ σ : Ordinal.{u}, γ.1 ∈ D p A σ ↔ γ.2 ∈ D p B σ

/-- The projection of the graph onto `S`. -/
abbrev fst (Γ : AddSubgroup (A × B)) : Γ →+ A := (AddMonoidHom.fst A B).comp Γ.subtype

/-- The projection of the graph onto `T`. -/
abbrev snd (Γ : AddSubgroup (A × B)) : Γ →+ B := (AddMonoidHom.snd A B).comp Γ.subtype

/-- Step 2. If `x ∉ S` and `px ∈ S`, the coset `x + S` contains an element `x₀`, proper with respect
to `S` and of height `σ`, for which there is an element `w`, proper with respect to `T` and of
height `σ`, with `pw = V(px₀)`. -/
theorem step2 [Fact p.Prime] (hA : ∀ a : A, ∃ n, p ^ n • a = 0) (hr : Reduced A)
    (hf : ∀ σ, ulm p A σ = ulm p B σ) (Γ : AddSubgroup (A × B)) [Finite Γ] (hΓ : Good p Γ)
    {x : A} (hx : ∀ b, (x, b) ∉ Γ) (hpx : ∃ b, (p • x, b) ∈ Γ) :
    ∃ (γ : Γ) (σ : Ordinal.{u}) (w : B), Proper p (fst Γ) σ (x + fst Γ γ) ∧
      Proper p (snd Γ) σ w ∧ (p • (x + fst Γ γ), p • w) ∈ Γ := by
  -- the greatest height in the coset
  have hne (γ : Γ) : x + fst Γ γ ≠ 0 := fun h => by
    have h1 := Γ.neg_mem γ.2
    rw [show -(γ : A × B) = (x, -(γ : A × B).2) from
      Prod.ext (neg_eq_of_add_eq_zero_left h) rfl] at h1
    exact hx _ h1
  choose ht ht1 ht2 using fun γ : Γ => exists_height hA hr (hne γ)
  obtain ⟨γ₁, hmax⟩ := Finite.exists_max ht
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ht γ₁ := ⟨_, rfl⟩
  have hno (γ : Γ) : x + fst Γ γ ∉ D p A (σ + 1) := fun h =>
    ht2 γ (D_anti (add_le_add_left (hσ ▸ hmax γ) 1) h)
  have hprop {γ : Γ} (h : x + fst Γ γ ∈ D p A σ) : Proper p (fst Γ) σ (x + fst Γ γ) :=
    ⟨h, fun s => by rw [add_assoc, ← map_add]; exact hno _⟩
  have hV (γ : Γ) : ∃ z, (p • (x + fst Γ γ), z) ∈ Γ := by
    obtain ⟨b, hb⟩ := hpx
    refine ⟨b + p • snd Γ γ, ?_⟩
    have := Γ.add_mem hb (Γ.nsmul_mem γ.2 p)
    rwa [show (p • x, b) + p • (γ : A × B) = (p • (x + fst Γ γ), b + p • snd Γ γ) from
      Prod.ext (smul_add _ _ _).symm rfl] at this
  -- `x₀` has the height `σ`, and `h(px₀)` is as large as possible
  by_cases hcase : ∃ γ : Γ, x + fst Γ γ ∈ D p A σ ∧ p • (x + fst Γ γ) ∈ D p A (σ + 1 + 1)
  · -- the second case: `h(z) ≥ σ + 2`
    obtain ⟨γ, h1, h2⟩ := hcase
    obtain ⟨z, hz⟩ := hV γ
    obtain ⟨v, hv, hpv⟩ := mem_D_succ.1 h2
    obtain ⟨w₁, hw₁, hw₁'⟩ := partner (fst Γ) (snd Γ) (fun s σ => hΓ s s.2 σ) (hf σ)
      ⟨x + fst Γ γ + -v, by rw [smul_add, smul_neg, hpv, add_neg_cancel],
        (hprop h1).add (neg_mem hv)⟩
    obtain ⟨w₂, hw₂, hpw₂⟩ := mem_D_succ.1 ((hΓ _ hz _).1 h2)
    exact ⟨γ, σ, w₁ + w₂, hprop h1, hw₁'.add hw₂, by
      have h3 : p • (w₁ + w₂) = z := by rw [smul_add, hw₁, zero_add]; exact hpw₂
      rwa [h3]⟩
  · -- the first case: `h(z) = σ + 1`
    push Not at hcase
    have h1 : x + fst Γ γ₁ ∈ D p A σ := hσ ▸ ht1 γ₁
    obtain ⟨z, hz⟩ := hV γ₁
    obtain ⟨w, hw, rfl⟩ := mem_D_succ.1 ((hΓ _ hz _).1 (nsmul_mem_succ h1))
    refine ⟨γ₁, σ, w, hprop h1, ⟨hw, fun s hs => ?_⟩, hz⟩
    -- otherwise `x₀ + s` contradicts the choice of `x₀`
    have h3 : snd Γ s ∈ D p B σ := by
      have := sub_mem (D_anti le_self_add hs) hw
      rwa [add_sub_cancel_left] at this
    have h4 : x + fst Γ (γ₁ + s) ∈ D p A σ := by
      rw [map_add, ← add_assoc]
      exact add_mem h1 ((hΓ s s.2 σ).2 h3)
    refine hcase _ h4 ?_
    have h5 := Γ.add_mem hz (Γ.nsmul_mem s.2 p)
    rw [show (p • (x + fst Γ γ₁), p • w) + p • (s : A × B) =
      (p • (x + fst Γ (γ₁ + s)), p • (w + snd Γ s)) from
      Prod.ext (by rw [map_add, ← add_assoc, smul_add _ _ (fst Γ s)]; rfl) (smul_add _ _ _).symm] at h5
    exact (hΓ _ h5 _).2 (nsmul_mem_succ hs)

/-- Step 3. In the situation of the second step the graph can be enlarged by `(x₀, w)`. -/
theorem step3 [hp : Fact p.Prime] (hA : ∀ a : A, ∃ n, p ^ n • a = 0)
    (hB : ∀ b : B, ∃ n, p ^ n • b = 0) (Γ : AddSubgroup (A × B)) (hΓ : Good p Γ)
    {x : A} {w : B} {σ : Ordinal.{u}} (hx : Proper p (fst Γ) σ x) (hw : Proper p (snd Γ) σ w)
    (hpw : (p • x, p • w) ∈ Γ) : Good p (Γ ⊔ AddSubgroup.zmultiples (x, w)) := by
  intro γ hγ ρ
  obtain ⟨s, hs, _, ⟨k, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hγ
  have hmul (m : ℤ) : m • ((p : ℤ) • (x, w)) ∈ Γ := Γ.zsmul_mem (by
    rw [natCast_zsmul]; exact hpw) m
  by_cases hk : (p : ℤ) ∣ k
  · -- the element belongs to `S`
    obtain ⟨m, rfl⟩ := hk
    refine hΓ _ (Γ.add_mem hs ?_) ρ
    change ((p : ℤ) * m) • (x, w) ∈ Γ
    rw [mul_comm, mul_smul]
    exact hmul m
  · -- multiplication by an inverse `l` of `k` modulo `p` gives an element `s' + x₀`
    have hc : IsCoprime k p :=
      ((Nat.prime_iff_prime_int.1 hp.out).coprime_iff_not_dvd.2 hk).symm
    obtain ⟨l, m, hlm⟩ := id hc
    have hl : IsCoprime l p := ⟨k, m, by rw [mul_comm k]; exact hlm⟩
    obtain ⟨t, ht, hst⟩ : ∃ t ∈ Γ, l • (s + k • (x, w)) = t + (x, w) := by
      refine ⟨l • s - m • ((p : ℤ) • (x, w)), Γ.sub_mem (Γ.zsmul_mem hs l) (hmul m), ?_⟩
      have h1 : (l * k) • (x, w) + (m * p) • (x, w) = (x, w) := by
        rw [← add_smul, hlm, one_smul]
      rw [smul_add, ← mul_smul, ← mul_smul]
      nth_rw 3 [← h1]
      abel
    have e1 := congrArg Prod.fst hst
    have e2 := congrArg Prod.snd hst
    change (s + k • (x, w)).1 ∈ _ ↔ (s + k • (x, w)).2 ∈ _
    rw [← zsmul_mem_iff hA _ hl, ← zsmul_mem_iff hB _ hl]
    change l • (s + k • (x, w)).1 = t.1 + x at e1
    change l • (s + k • (x, w)).2 = t.2 + w at e2
    rw [e1, e2]
    -- both heights are the minimum of `σ` and the height in the subgroup
    rcases le_or_gt ρ σ with h | h
    · rw [add_mem_cancel_right (D_anti h hx.1), add_mem_cancel_right (D_anti h hw.1)]
      exact hΓ t ht ρ
    · have h' := Order.add_one_le_of_lt h
      refine iff_of_false (fun h1 => hx.2 ⟨t, ht⟩ ?_) fun h1 => hw.2 ⟨t, ht⟩ ?_
      · rw [add_comm]; exact D_anti h' h1
      · rw [add_comm]; exact D_anti h' h1

end Arche.Lessons.Ulm.Extension
