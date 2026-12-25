import Arche.Lessons.CertFour.LinEuclidean.RulesMatrices

namespace Arche.Lessons.CertFour.LinEuclidean.Decomposition
open Shared FollowBasis

/-- Translate `f(0)` back to `0`: what is left fixes `0`. -/
lemma back {f : Plane → Plane} (hf : f ∈ E2) : t (-f 0) ∘ f ∈ O2 :=
  ⟨comp_mem_E2 (t_mem_E2 _) hf, by simp [t]⟩

lemma forth (f : Plane → Plane) : t (f 0) ∘ (t (-f 0) ∘ f) = f := by
  rw [← Function.comp_assoc, t_comp, add_neg_cancel, t_zero, Function.id_comp]

lemma unique {a b : Plane} {s r : Plane → Plane} (hs : s 0 = 0) (hr : r 0 = 0)
    (h : t a ∘ s = t b ∘ r) : a = b ∧ s = r := by
  have ab : a = b := by simpa [t, hs, hr] using congrFun h 0
  subst ab
  exact ⟨rfl, funext fun x => add_right_cancel (congrFun h x)⟩

/-- `s⁻¹ t_{-a}` is an isometry and inverts `t_a s`. -/
lemma inverse {a : Plane} {s r : Plane → Plane} (hr : r ∈ O2) (h1 : r ∘ s = id) (h2 : s ∘ r = id) :
    r ∘ t (-a) ∈ E2 ∧ (r ∘ t (-a)) ∘ (t a ∘ s) = id ∧ (t a ∘ s) ∘ (r ∘ t (-a)) = id := by
  refine ⟨comp_mem_E2 hr.1 (t_mem_E2 _), ?_, ?_⟩
  · calc _ = r ∘ (t (-a) ∘ t a) ∘ s := rfl
      _ = id := by rw [t_comp, neg_add_cancel, t_zero, Function.id_comp, h1]
  · calc _ = t a ∘ (s ∘ r) ∘ t (-a) := rfl
      _ = id := by rw [h2, Function.id_comp, t_comp, add_neg_cancel, t_zero]

lemma bijective {f : Plane → Plane} (hf : f ∈ E2) : Function.Bijective f := by
  obtain ⟨r, hr, h1, h2⟩ := inverse_of (back hf)
  obtain ⟨-, i1, i2⟩ := inverse (a := f 0) hr h1 h2
  rw [forth] at i1 i2
  exact Function.bijective_iff_has_inverse.2 ⟨_, congrFun i1, congrFun i2⟩

lemma meet : transl ⊓ orth = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨h1, h2⟩
  obtain ⟨a, rfl⟩ := mem_transl.1 h1
  have : a = 0 := by simpa [coe_tp, t] using h2.2
  rw [this, tp_zero]; exact Subgroup.mem_bot.2 rfl

lemma product {g : Equiv.Perm Plane} (hg : g ∈ euclid) :
    ∃ s ∈ orth, g = tp (g 0) * s :=
  ⟨tp (-g 0) * g, back hg, by rw [← mul_assoc, tp_mul, add_neg_cancel, tp_zero, one_mul]⟩

/-- grp.linear.euclidean-group-decomposition.proof-translate-back-to-the-origin -/
theorem decomposition :
    -- exactly one pair `(a, s)`, namely `a = f(0)` and `s = t_{-a} f`
    (∀ f ∈ E2, (∃! p : Plane × (Plane → Plane), p.2 ∈ O2 ∧ f = t p.1 ∘ p.2) ∧
      ∀ a, ∀ s ∈ O2, f = t a ∘ s → a = f 0 ∧ s = t (-a) ∘ f) ∧
    -- 1
    (∀ f ∈ E2, Function.Bijective f ∧ ∀ a, ∀ s ∈ O2, f = t a ∘ s →
      ∃ r ∈ O2, r ∘ s = id ∧ s ∘ r = id ∧ r ∘ t (-a) ∈ E2 ∧
        (r ∘ t (-a)) ∘ f = id ∧ f ∘ (r ∘ t (-a)) = id) ∧
    -- 2: `E₂` is the underlying set of a group of permutations
    (∀ f, f ∈ E2 ↔ ∃ g ∈ euclid, ⇑g = f) ∧
    -- 3: so are `Trans₂` and `O₂`
    ((∀ f, f ∈ Trans2 ↔ ∃ g ∈ transl, ⇑g = f) ∧ (∀ f, f ∈ O2 ↔ ∃ g ∈ orth, ⇑g = f) ∧
      transl ≤ euclid ∧ orth ≤ euclid ∧ transl ⊓ orth = ⊥ ∧
      ∀ g ∈ euclid, ∃ n ∈ transl, ∃ s ∈ orth, g = n * s) ∧
    -- 4
    (∀ f ∈ E2, ∃ A a, ((∃ θ, A = Rot θ) ∨ ∃ φ, A = Ref φ) ∧ ∀ x, f x = act A x + a) := by
  refine ⟨fun f hf => ⟨⟨(f 0, t (-f 0) ∘ f), ⟨back hf, (forth f).symm⟩, ?_⟩, ?_⟩,
    fun f hf => ⟨bijective hf, ?_⟩, fun f => ⟨fun h => ⟨.ofBijective f (bijective h), h, rfl⟩, ?_⟩,
    ⟨fun f => ⟨?_, ?_⟩, fun f => ⟨fun h => ⟨.ofBijective f (bijective h.1), h, rfl⟩, ?_⟩,
      transl_le, orth_le, meet, ?_⟩, fun f hf => ?_⟩
  · rintro ⟨a, s⟩ ⟨hs, h⟩
    obtain ⟨e1, e2⟩ := unique hs.2 (back hf).2 (h.symm.trans (forth f).symm)
    exact Prod.ext e1 e2
  · intro a s hs h
    obtain ⟨e1, e2⟩ := unique hs.2 (back hf).2 (h.symm.trans (forth f).symm)
    exact ⟨e1, by rw [e1]; exact e2⟩
  · rintro a s hs rfl
    obtain ⟨r, hr, h1, h2⟩ := inverse_of hs
    exact ⟨r, hr, h1, h2, inverse hr h1 h2⟩
  · rintro ⟨g, hg, rfl⟩; exact hg
  · rintro ⟨a, rfl⟩; exact ⟨tp a, tp_mem a, rfl⟩
  · rintro ⟨g, hg, rfl⟩; exact hg
  · rintro ⟨g, hg, rfl⟩; exact hg
  · intro g hg
    obtain ⟨s, hs, h⟩ := product hg
    exact ⟨_, tp_mem _, s, hs, h⟩
  · have e (x : Plane) : f x = (t (-f 0) ∘ f) x + f 0 := (congrFun (forth f) x).symm
    rcases part1 (back hf) with ⟨θ, h⟩ | ⟨φ, h⟩
    · exact ⟨Rot θ, f 0, .inl ⟨θ, rfl⟩, fun x => by rw [← h]; exact e x⟩
    · exact ⟨Ref φ, f 0, .inr ⟨φ, rfl⟩, fun x => by rw [← h]; exact e x⟩

/-- The translations as a subgroup of `E₂`. -/
def T : Subgroup euclid := transl.subgroupOf euclid

/-- `O₂` as a subgroup of `E₂`. -/
def O : Subgroup euclid := orth.subgroupOf euclid

/-- The statement of grp.linear.translations-normal-in-euclidean-group. -/
def TranslationsNormal : Prop :=
  -- 1
  (∀ s ∈ orth, ∀ a, s * tp a * s⁻¹ = tp (s a)) ∧
  -- 2
  T.Normal ∧
  -- 3: the internal semidirect product
  (T.Normal ∧ T ⊓ O = ⊥ ∧ ∀ g : euclid, ∃ n ∈ T, ∃ s ∈ O, g = n * s) ∧
  -- 4
  (∃ L : euclid →* orth,
    (∀ (f : euclid) (a : Plane) (s : orth), f.1 = tp a * s.1 → L f = s) ∧
    Function.Surjective L ∧ L.ker = T) ∧
  (∃ _ : T.Normal, Nonempty (euclid ⧸ T ≃* orth)) ∧
  -- `a ↦ t_a` is an isomorphism
  ∃ e : Multiplicative Plane ≃* transl, ∀ a, (e (.ofAdd a)).1 = tp a

lemma T_inf_O : T ⊓ O = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨h1, h2⟩
  have : g.1 ∈ transl ⊓ orth := ⟨h1, h2⟩
  rw [meet] at this
  exact Subgroup.mem_bot.2 (Subtype.ext (Subgroup.mem_bot.1 this))

lemma T_mul_O (g : euclid) : ∃ n ∈ T, ∃ s ∈ O, g = n * s := by
  obtain ⟨s, hs, h⟩ := product g.2
  exact ⟨⟨_, transl_le (tp_mem _)⟩, tp_mem _, ⟨s, orth_le hs⟩, hs, Subtype.ext h⟩

lemma tp_injective : Function.Injective tp := fun a b h => by
  simpa [coe_tp, t] using congrArg (fun g : Equiv.Perm Plane => g 0) h

/-- `a ↦ t_a` as a homomorphism to the group of translations. -/
def translHom : Multiplicative Plane →* transl where
  toFun a := ⟨tp a.toAdd, tp_mem _⟩
  map_one' := Subtype.ext tp_zero
  map_mul' _ _ := Subtype.ext (tp_mul _ _).symm

noncomputable def translEquiv : Multiplicative Plane ≃* transl :=
  MulEquiv.ofBijective translHom
    ⟨fun _ _ h => tp_injective (congrArg Subtype.val h), fun ⟨g, hg⟩ => by
      obtain ⟨a, rfl⟩ := mem_transl.1 hg
      exact ⟨.ofAdd a, rfl⟩⟩

lemma quotient (L : euclid →* orth) (hs : Function.Surjective L) (hk : L.ker = T) :
    ∃ _ : T.Normal, Nonempty (euclid ⧸ T ≃* orth) := by
  rw [← hk]
  exact ⟨inferInstance, ⟨QuotientGroup.quotientKerEquivOfSurjective L hs⟩⟩

end Arche.Lessons.CertFour.LinEuclidean.Decomposition
