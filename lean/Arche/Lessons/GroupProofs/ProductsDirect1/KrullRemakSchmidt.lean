import Arche.Lessons.GroupProofs.ProductsDirect1.Shared
import Arche.Lessons.Products.ProductHomomorphisms

set_option autoImplicit false

/-!
# The Krull–Remak–Schmidt theorem for finite groups

A finite group is a direct product of indecomposable groups, and the factors are determined up to
isomorphism and order. The proof is the classical one: Fitting's lemma for endomorphisms that
commute with conjugation, and an exchange of one factor at a time.
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect1.KrullRemakSchmidt

open Shared
open Arche.Lessons.Products.ProductHomomorphisms (FactorListProduct factorListProductAppend
  factorListProductPermutation)

universe u

/-- Fitting's lemma: an endomorphism `f` that commutes with conjugation, of a finite group that is
not the internal direct product of two non-trivial normal subgroups, is injective or has a trivial
power. -/
theorem injective_or_nilpotent {G : Type*} [Group G] [Finite G] (split : NoSplitting G)
    (f : G →* G) (normal : ∀ g x, f (g * x * g⁻¹) = g * f x * g⁻¹) :
    Function.Injective f ∨ ∃ n : ℕ, ∀ x, f^[n] x = 1 := by
  -- the powers of `f`
  have iter : ∀ n : ℕ, ∃ F : G →* G, (∀ x, F x = f^[n] x) ∧
      ∀ g x, F (g * x * g⁻¹) = g * F x * g⁻¹ := by
    intro n
    induction n with
    | zero => exact ⟨MonoidHom.id G, fun _ => rfl, fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨F, hF, nF⟩ := ih
      refine ⟨f.comp F, fun x => ?_, fun g x => ?_⟩
      · rw [Function.iterate_succ_apply', MonoidHom.comp_apply, hF]
      · rw [MonoidHom.comp_apply, nF, normal, MonoidHom.comp_apply]
  -- two powers agree, so some power `n ≥ 1` is idempotent
  obtain ⟨n, pos, idem⟩ : ∃ n : ℕ, 0 < n ∧ ∀ x, f^[n] (f^[n] x) = f^[n] x := by
    obtain ⟨a, b, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => f^[n]
    wlog lt : a < b generalizing a b
    · exact this b a ne.symm e.symm (lt_of_le_of_ne (not_lt.mp lt) ne.symm)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
    have e : f^[a] = f^[a + (d + 1)] := e
    have shift : ∀ k m, a ≤ m → f^[m + k * (d + 1)] = f^[m] := by
      intro k
      induction k with
      | zero => intro m _; rw [Nat.zero_mul, Nat.add_zero]
      | succ k ih =>
        intro m hm
        have : m + (k + 1) * (d + 1) = (m + k * (d + 1) - a) + (a + (d + 1)) := by
          rw [Nat.succ_mul]; omega
        rw [this, Function.iterate_add, ← e, ← Function.iterate_add,
          Nat.sub_add_cancel (hm.trans (Nat.le_add_right _ _)), ih m hm]
    refine ⟨(a + 1) * (d + 1), by positivity, fun x => ?_⟩
    rw [← Function.iterate_add_apply, shift (a + 1) _ (by nlinarith)]
  obtain ⟨F, hF, nF⟩ := iter n
  have idem : ∀ x, F (F x) = F x := fun x => by rw [hF, hF, idem]
  -- then `G = ker F × im F`
  have int : Internal F.ker F.range := by
    refine ⟨inferInstance, ⟨?_⟩, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩ g
      exact ⟨g * x * g⁻¹, nF g x⟩
    · rw [eq_top_iff]
      intro g _
      have h₁ : g * (F g)⁻¹ ∈ F.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, idem, mul_inv_cancel]
      have := Subgroup.mul_mem_sup h₁ (show F g ∈ F.range from ⟨g, rfl⟩)
      rwa [inv_mul_cancel_right] at this
    · rw [eq_bot_iff]
      rintro _ ⟨hx, ⟨x, rfl⟩⟩
      have hx : F (F x) = 1 := hx
      exact Subgroup.mem_bot.mpr ((idem x).symm.trans hx)
  rcases split _ _ int with h | h
  · left
    have inj : Function.Injective F := (MonoidHom.ker_eq_bot_iff F).mp h
    intro x y e
    apply inj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [hF, hF, Function.iterate_succ_apply, Function.iterate_succ_apply, e]
  · right
    refine ⟨n, fun x => ?_⟩
    have : F x ∈ F.range := ⟨x, rfl⟩
    rw [h] at this
    rw [← hF]
    exact Subgroup.mem_bot.mp this

section exchange

variable {H M K N : Type*} [Group H] [Group M] [Group K] [Group N]

/-- The way of `h ∈ H` through the factor `K`: into `H × M ≅ K × N`, projected to `K`, taken back
and projected to `H`. -/
def through (θ : H × M ≃* K × N) : H →* H :=
  ((MonoidHom.fst H M).comp θ.symm.toMonoidHom).comp
    ((MonoidHom.inl K N).comp ((MonoidHom.fst K N).comp (θ.toMonoidHom.comp (MonoidHom.inl H M))))

theorem through_apply (θ : H × M ≃* K × N) (h : H) :
    through θ h = (θ.symm ((θ (h, 1)).1, 1)).1 := rfl

/-- If `H` goes through `K` bijectively, then `K ≅ H × K'` and `M ≅ K' × N`, where `K'` is the
kernel of the map `K → H`. -/
theorem exchange_of_injective [Finite H] [Finite M] [Finite K] [Finite N] (θ : H × M ≃* K × N)
    (inj : Function.Injective (through θ)) :
    ∃ K' : Subgroup K, Nonempty (K ≃* H × K') ∧ Nonempty (M ≃* K' × N) := by
  let a : H →* K := (MonoidHom.fst K N).comp (θ.toMonoidHom.comp (MonoidHom.inl H M))
  let q : K →* H := (MonoidHom.fst H M).comp (θ.symm.toMonoidHom.comp (MonoidHom.inl K N))
  have qa : ∀ h, q (a h) = through θ h := fun _ => rfl
  have surj : Function.Surjective (through θ) := Finite.surjective_of_injective inj
  have a_inj : Function.Injective a := fun x y e => inj (by rw [← qa, ← qa, e])
  have int : Internal a.range q.ker := by
    refine ⟨⟨?_⟩, inferInstance, ?_, ?_⟩
    · rintro _ ⟨h, rfl⟩ k
      obtain ⟨⟨g, m⟩, e⟩ := θ.surjective (k, 1)
      refine ⟨g * h * g⁻¹, ?_⟩
      have c : ((g * h * g⁻¹, 1) : H × M) = (g, m) * (h, 1) * (g, m)⁻¹ := by
        simp [Prod.mul_def]
      change (θ (g * h * g⁻¹, 1)).1 = k * (θ (h, 1)).1 * k⁻¹
      rw [c, map_mul, map_mul, map_inv, e]
      rfl
    · rw [eq_top_iff]
      intro k _
      obtain ⟨h, hh⟩ := surj (q k)
      have mem : (a h)⁻¹ * k ∈ q.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, qa, hh, inv_mul_cancel]
      have := Subgroup.mul_mem_sup (show a h ∈ a.range from ⟨h, rfl⟩) mem
      rwa [mul_inv_cancel_left] at this
    · rw [eq_bot_iff]
      rintro _ ⟨⟨h, rfl⟩, hk⟩
      have hk : through θ h = 1 := hk
      obtain rfl := inj (hk.trans (map_one _).symm)
      exact Subgroup.mem_bot.mpr (map_one a)
  have eK : K ≃* H × q.ker :=
    int.iso.symm.trans (MulEquiv.prodCongr (MonoidHom.ofInjective a_inj).symm (.refl _))
  let r : q.ker × N →* M := (MonoidHom.snd H M).comp
    (θ.symm.toMonoidHom.comp (MonoidHom.prodMap q.ker.subtype (MonoidHom.id N)))
  have r_inj : Function.Injective r := by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨k, hk⟩, n⟩ one
    have one : (θ.symm (k, n)).2 = 1 := one
    obtain ⟨⟨h, m⟩, e⟩ := θ.surjective (k, n)
    rw [← e, θ.symm_apply_apply] at one
    obtain rfl : m = 1 := one
    have ah : a h = k := congrArg Prod.fst e
    have h1 : through θ h = 1 := by rw [← qa, ah]; exact hk
    obtain rfl := inj (h1.trans (map_one _).symm)
    have e : (1 : K × N) = (k, n) := (map_one θ).symm.trans e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e).symm) (congrArg Prod.snd e).symm
  have card : Nat.card M = Nat.card (q.ker × N) := by
    have h₁ := Nat.card_congr θ.toEquiv
    have h₂ := Nat.card_congr eK.toEquiv
    rw [Nat.card_prod, Nat.card_prod, h₂, Nat.card_prod, mul_assoc] at h₁
    rw [Nat.card_prod]
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h₁
  have r_bij : Function.Bijective r :=
    (Nat.bijective_iff_injective_and_card r).mpr ⟨r_inj, card.symm⟩
  exact ⟨q.ker, ⟨eK⟩, ⟨(MulEquiv.ofBijective r r_bij).symm⟩⟩

/-- The exchange lemma: if `H` is indecomposable and `H × M ≅ K × N` (all finite), then `H` is a
direct factor of `K` or of `N`, and `M` is the product of the other factor with what remains. -/
theorem exchange [Finite H] [Finite M] [Finite K] [Finite N] (indec : Indecomposable H)
    (θ : H × M ≃* K × N) :
    (∃ K' : Subgroup K, Nonempty (K ≃* H × K') ∧ Nonempty (M ≃* K' × N)) ∨
      ∃ N' : Subgroup N, Nonempty (N ≃* H × N') ∧ Nonempty (M ≃* K × N') := by
  let θ' : H × M ≃* N × K := θ.trans MulEquiv.prodComm
  -- the two ways of `h` through `K` and through `N` have product `h`
  have sum : ∀ h, through θ h * through θ' h = h := by
    intro h
    have split : θ (h, 1) = ((θ (h, 1)).1, 1) * (1, (θ (h, 1)).2) := by simp
    have := congrArg (fun x => (θ.symm x).1) split
    simp only [map_mul, θ.symm_apply_apply, Prod.fst_mul] at this
    exact this.symm
  -- and their images commute, so both commute with conjugation
  have comm : ∀ g h, through θ h * through θ' g = through θ' g * through θ h := by
    intro g h
    have c : (((θ (h, 1)).1, 1) : K × N) * (1, (θ (g, 1)).2) =
        (1, (θ (g, 1)).2) * ((θ (h, 1)).1, 1) := by simp
    have := congrArg (fun x => (θ.symm x).1) c
    simp only [map_mul, Prod.fst_mul] at this
    exact this
  have normal : ∀ g x, through θ (g * x * g⁻¹) = g * through θ x * g⁻¹ := by
    intro g x
    rw [map_mul, map_mul, map_inv]
    conv_rhs => rw [← sum g]
    rw [mul_inv_rev, mul_assoc (through θ g) (through θ' g), ← comm]
    group
  rcases injective_or_nilpotent indec.2 (through θ) normal with inj | ⟨n, nil⟩
  · exact Or.inl (exchange_of_injective θ inj)
  · right
    have inj : Function.Injective (through θ') := by
      rw [injective_iff_map_eq_one]
      intro h h1
      have fixed : through θ h = h := by
        have := sum h
        rwa [h1, mul_one] at this
      have := nil h
      rwa [Function.iterate_fixed fixed] at this
    obtain ⟨N', eN, ⟨eM⟩⟩ := exchange_of_injective θ' inj
    exact ⟨N', eN, ⟨eM.trans MulEquiv.prodComm⟩⟩

end exchange

/-- An indecomposable finite group. -/
structure Factor : Type (u + 1) where
  carrier : Type u
  [group : Group carrier]
  [finite : Finite carrier]
  indecomposable : Indecomposable carrier

attribute [instance] Factor.group Factor.finite

/-- The isomorphism relation between indecomposable finite groups. -/
instance isoSetoid : Setoid Factor.{u} where
  r X Y := Nonempty (X.carrier ≃* Y.carrier)
  iseqv := ⟨fun _ => ⟨.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The direct product of a finite list of indecomposable groups; the empty product is trivial. -/
abbrev Product (l : List Factor.{u}) : Type u := FactorListProduct Factor.carrier l

/-- The multiset of the isomorphism types of the factors. -/
def types (l : List Factor.{u}) : Multiset (Quotient isoSetoid.{u}) :=
  (l.map fun X => (⟦X⟧ : Quotient isoSetoid) : List _)

theorem types_cons (X : Factor.{u}) (l : List Factor.{u}) : types (X :: l) = ⟦X⟧ ::ₘ types l := rfl

theorem types_append (l l' : List Factor.{u}) : types (l ++ l') = types l + types l' := by
  rw [types, List.map_append, ← Multiset.coe_add]; rfl

theorem types_of_perm {l l' : List Factor.{u}} (h : l.Perm l') : types l = types l' :=
  Multiset.coe_eq_coe.mpr (h.map _)

instance productFinite : ∀ l : List Factor.{u}, Finite (Product l)
  | [] => inferInstanceAs (Finite PUnit)
  | X :: l =>
    have := productFinite l
    inferInstanceAs (Finite (X.carrier × Product l))

/-- `X × (product of l)` is the product of `X :: l`. -/
def consIso (X : Factor.{u}) (l : List Factor.{u}) : Product (X :: l) ≃* X.carrier × Product l :=
  .refl _

/-- One indecomposable factor `H` is isomorphic to a member of any other list of indecomposable
factors, and the complements are isomorphic too. -/
theorem pick (H : Factor.{u}) : ∀ (l : List Factor.{u}) (M : Type u) [Group M] [Finite M],
    (H.carrier × M ≃* Product l) → ∃ (X : Factor.{u}) (r : List Factor.{u}), l.Perm (X :: r) ∧
      Nonempty (H.carrier ≃* X.carrier) ∧ Nonempty (M ≃* Product r)
  | [], M, _, _, θ => by
    have := H.indecomposable.1
    have : Subsingleton (H.carrier × M) := θ.toEquiv.subsingleton_congr.mpr
      (inferInstanceAs (Subsingleton PUnit))
    obtain ⟨g, hg⟩ := exists_ne (1 : H.carrier)
    exact absurd (congrArg Prod.fst (Subsingleton.elim ((g, 1) : H.carrier × M) 1)) hg
  | X :: l, M, _, _, θ => by
    rcases exchange H.indecomposable (θ.trans (consIso X l)) with
      ⟨K', ⟨eX⟩, ⟨eM⟩⟩ | ⟨N', ⟨eN⟩, ⟨eM⟩⟩
    · have : Subsingleton K' := (X.indecomposable.2.of_iso eX.symm).resolve_left fun h =>
        not_subsingleton_iff_nontrivial.mpr H.indecomposable.1 h
      let _ : Unique K' := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
      exact ⟨X, l, .refl _, ⟨(eX.trans MulEquiv.prodUnique).symm⟩,
        ⟨eM.trans MulEquiv.uniqueProd⟩⟩
    · obtain ⟨Y, r, perm, eY, ⟨eN'⟩⟩ := pick H l N' eN.symm
      exact ⟨Y, X :: r, (perm.cons X).trans (.swap Y X r), eY,
        ⟨eM.trans ((MulEquiv.prodCongr (.refl _) eN').trans (consIso X r).symm)⟩⟩

/-- The Krull–Remak–Schmidt theorem for finite groups: two lists of indecomposable groups with
isomorphic products have the same isomorphism types with the same multiplicities. -/
theorem types_eq_of_iso : ∀ l l' : List Factor.{u}, (Product l ≃* Product l') → types l = types l'
  | [], [], _ => rfl
  | [], X :: l', θ => by
    have := X.indecomposable.1
    have : Subsingleton (X.carrier × Product l') := θ.toEquiv.subsingleton_congr.mp
      (inferInstanceAs (Subsingleton PUnit))
    obtain ⟨g, hg⟩ := exists_ne (1 : X.carrier)
    exact absurd (congrArg Prod.fst (Subsingleton.elim ((g, 1) : X.carrier × Product l') 1)) hg
  | X :: l, l', θ => by
    obtain ⟨Y, r, perm, eY, ⟨e⟩⟩ := pick X l' (Product l) ((consIso X l).symm.trans θ)
    rw [types_of_perm perm, types_cons, types_cons, types_eq_of_iso l r e,
      show (⟦X⟧ : Quotient isoSetoid) = ⟦Y⟧ from Quotient.sound eY]

/-- Conversely, reorder the factors and replace them by isomorphic ones: lists with the same types
have isomorphic products. -/
theorem iso_of_types_eq : ∀ l l' : List Factor.{u}, types l = types l' →
    Nonempty (Product l ≃* Product l')
  | [], l', h => by
    have : l' = [] := by
      have := congrArg Multiset.card h
      simpa [types] using this.symm
    subst this
    exact ⟨.refl _⟩
  | X :: l, l', h => by
    have mem : (⟦X⟧ : Quotient isoSetoid) ∈ types l' := h ▸ types_cons X l ▸ Multiset.mem_cons_self _ _
    obtain ⟨Y, hY, e⟩ := List.mem_map.mp (Multiset.mem_coe.mp mem)
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hY
    have perm : (s ++ Y :: t).Perm (Y :: (s ++ t)) := List.perm_middle
    rw [types_of_perm perm, types_cons, types_cons, e, Multiset.cons_inj_right] at h
    obtain ⟨f⟩ := iso_of_types_eq l (s ++ t) h
    obtain ⟨g⟩ : Nonempty (Y.carrier ≃* X.carrier) := Quotient.exact e
    obtain ⟨p⟩ := factorListProductPermutation Factor.carrier perm
    exact ⟨(consIso X l).trans ((MulEquiv.prodCongr g.symm f).trans
      ((consIso Y (s ++ t)).symm.trans p.symm))⟩

/-- Every finite group is a direct product of indecomposable groups, by induction on the order. -/
theorem exists_factors (G : Type u) [Group G] [Finite G] :
    ∃ l : List Factor.{u}, Nonempty (G ≃* Product l) := by
  induction h : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ m ih =>
    subst h
    cases subsingleton_or_nontrivial G with
    | inl _ =>
      let _ : Unique G := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
      exact ⟨[], ⟨(MulEquiv.ofUnique : G ≃* PUnit.{u + 1})⟩⟩
    | inr nontrivial =>
      by_cases split : NoSplitting G
      · exact ⟨[⟨G, nontrivial, split⟩], ⟨(MulEquiv.prodUnique (N := PUnit.{u + 1})).symm⟩⟩
      · unfold NoSplitting at split
        push Not at split
        obtain ⟨A, K, int, hA, hK⟩ := split
        have card : Nat.card A * Nat.card K = Nat.card G := by
          rw [← Nat.card_prod, Nat.card_congr int.iso.toEquiv]
        have a1 : 1 < Nat.card A := (Subgroup.one_lt_card_iff_ne_bot A).mpr hA
        have k1 : 1 < Nat.card K := (Subgroup.one_lt_card_iff_ne_bot K).mpr hK
        obtain ⟨l, ⟨e⟩⟩ := ih (Nat.card A) (by nlinarith) A rfl
        obtain ⟨r, ⟨f⟩⟩ := ih (Nat.card K) (by nlinarith) K rfl
        exact ⟨l ++ r, ⟨int.iso.symm.trans ((MulEquiv.prodCongr e f).trans
          (factorListProductAppend Factor.carrier l r).symm)⟩⟩

end Arche.Lessons.GroupProofs.ProductsDirect1.KrullRemakSchmidt
