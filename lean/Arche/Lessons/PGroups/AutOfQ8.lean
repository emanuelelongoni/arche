import Arche.Lessons.PGroups.InnerAutomorphismsOfOrderFour
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic

/-! # The automorphism group of the quaternion group of order eight

`Q₈` is `QuaternionGroup 2`, with elements `a m = iᵐ` and `xa m = j iᵐ` for `m` modulo `4`; so
`-1 = a 2`. -/

namespace Arche.Lessons.PGroups.AutOfQ8

open Subgroup QuaternionGroup
open Arche.Lessons.PGroups.InnerAutomorphismsOfOrderFour

/-- The quaternion group of order eight. -/
abbrev Q := QuaternionGroup 2

/-- The three elements `i, j, k`. -/
def U : Fin 3 → Q := ![a 1, xa 0, a 1 * xa 0]

theorem card_Q : Nat.card Q = 8 := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

/-! ### Step 1: the 24 automorphisms -/

/-- The elements `u, v` have order `4` and `v ∉ ⟨u⟩`. -/
abbrev Good (w : Q × Q) : Prop := w.1 ^ 2 ≠ 1 ∧ w.2 ^ 2 ≠ 1 ∧ w.2 ≠ w.1 ∧ w.2 ≠ w.1⁻¹

/-- The homomorphism `iᵐ ↦ uᵐ`, `j iᵐ ↦ v uᵐ`, for elements with the relations of `i` and `j`. -/
def wordHom {G : Type*} [Group G] (u v : G) (h4 : u ^ 4 = 1) (h2 : v ^ 2 = u ^ 2)
    (hvu : v * u = u⁻¹ * v) : Q →* G where
  toFun
    | a m => u ^ m.val
    | xa m => v * u ^ m.val
  map_one' := pow_zero u
  map_mul' := by
    have ha (i j : ZMod (2 * 2)) : u ^ (i + j).val = u ^ i.val * u ^ j.val := by
      rw [ZMod.val_add, ← pow_add]; exact (pow_eq_pow_mod _ h4).symm
    have hn (i : ZMod (2 * 2)) : u ^ (-i).val = (u ^ i.val)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← ha, neg_add_cancel]; exact pow_zero u)
    have hv (n : ℕ) : u ^ n * v = v * (u ^ n)⁻¹ := by
      have : SemiconjBy v (u ^ n) (u⁻¹ ^ n) := SemiconjBy.pow_right hvu n
      rw [inv_pow] at this
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, this.eq, mul_inv_cancel_left]
    rintro (i | i) (j | j)
    · exact ha i j
    · change v * u ^ (j - i).val = u ^ i.val * (v * u ^ j.val)
      rw [← mul_assoc, hv, mul_assoc, ← hn, ← ha, neg_add_eq_sub]
    · change v * u ^ (i + j).val = v * u ^ i.val * u ^ j.val
      rw [ha, mul_assoc]
    · change u ^ ((2 : ℕ) + j - i : ZMod (2 * 2)).val = v * u ^ i.val * (v * u ^ j.val)
      rw [add_sub_assoc, sub_eq_neg_add, ha, ha, hn, mul_assoc v, ← mul_assoc _ v, hv, mul_assoc v,
        ← mul_assoc v v, ← pow_two v, h2]
      rfl

/-- Two elements of order `4` that are not in one cyclic subgroup are the images of `i` and `j`. -/
theorem exists_aut (w : Q × Q) (hw : Good w) : ∃ f : MulAut Q, f (a 1) = w.1 ∧ f (xa 0) = w.2 := by
  have rel : ∀ u v : Q, Good (u, v) → u ^ 4 = 1 ∧ v ^ 2 = u ^ 2 ∧ v * u = u⁻¹ * v := by decide
  have distinct : ∀ u v : Q, Good (u, v) → ∀ m : ZMod (2 * 2),
      (u ^ m.val = 1 → m = 0) ∧ v * u ^ m.val ≠ 1 := by decide
  obtain ⟨h4, h2, hvu⟩ := rel w.1 w.2 hw
  let F := wordHom w.1 w.2 h4 h2 hvu
  have hF : Function.Injective F := (injective_iff_map_eq_one F).2 fun g hg => by
    rcases g with m | m
    · exact congrArg a ((distinct _ _ hw m).1 hg)
    · exact absurd hg (distinct _ _ hw m).2
  refine ⟨MulEquiv.ofBijective F (Finite.injective_iff_bijective.1 hF), pow_one w.1, ?_⟩
  change w.2 * w.1 ^ 0 = w.2
  simp

theorem ext_Q {f g : MulAut Q} (hi : f (a 1) = g (a 1)) (hj : f (xa 0) = g (xa 0)) : f = g := by
  have h : ∀ x : Q, (∃ n < 4, x = a 1 ^ n) ∨ ∃ n < 4, x = xa 0 * a 1 ^ n := by decide
  ext1 x
  rcases h x with ⟨n, -, rfl⟩ | ⟨n, -, rfl⟩
  · rw [map_pow, map_pow, hi]
  · rw [map_mul, map_mul, map_pow, map_pow, hi, hj]

theorem sq_ne_one (f : MulAut Q) {x : Q} (hx : x ^ 2 ≠ 1) : f x ^ 2 ≠ 1 := by
  rw [← map_pow]; exact (map_ne_one_iff f f.injective).2 hx

/-- There are `6` choices for the image of `i` and then `4` for the image of `j`. -/
theorem card_aut : Nat.card (MulAut Q) = 24 := by
  let E : MulAut Q → {w : Q × Q // Good w} := fun f => ⟨(f (a 1), f (xa 0)),
    sq_ne_one f (by decide), sq_ne_one f (by decide), f.injective.ne (by decide), by
      rw [← map_inv]; exact f.injective.ne (by decide)⟩
  have hE : Function.Bijective E :=
    ⟨fun f g h => ext_Q (congrArg (fun w => w.1.1) h) (congrArg (fun w => w.1.2) h), fun w => by
      obtain ⟨f, h1, h2⟩ := exists_aut w.1 w.2
      exact ⟨f, Subtype.ext (Prod.ext h1 h2)⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective E hE), Nat.card_eq_fintype_card]
  decide

/-! ### Step 2: the three subgroups of order `4` -/

theorem mem_zpowers_Q {u g : Q} : g ∈ zpowers u ↔ ∃ n < 4, g = u ^ n := by
  constructor
  · rintro ⟨k, rfl⟩
    have h4 : ∀ u : Q, u ^ 4 = 1 := by decide
    refine ⟨(k % 4).toNat, by omega, ?_⟩
    change u ^ k = _
    rw [zpow_eq_zpow_emod' k (h4 u), ← zpow_natCast]
    congr 1
    push_cast
    omega
  · rintro ⟨n, -, rfl⟩
    exact pow_mem (mem_zpowers u) n

/-- The set `𝒮` of subgroups of order `4`. -/
abbrev S := {H : Subgroup Q // Nat.card H = 4}

/-- `𝒮 = {⟨i⟩, ⟨j⟩, ⟨k⟩}`, with three different elements. -/
theorem S_equiv : ∃ e : Fin 3 ≃ S, ∀ m, (e m).1 = zpowers (U m) := by
  have h4 (m) : Nat.card (zpowers (U m)) = 4 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by revert m; decide) (by revert m; decide)
  let F : Fin 3 → S := fun m => ⟨zpowers (U m), h4 m⟩
  refine ⟨Equiv.ofBijective F ⟨fun m n h => ?_, fun H => ?_⟩, fun m => rfl⟩
  · have h1 := mem_zpowers (U m)
    rw [show zpowers (U m) = zpowers (U n) from congrArg Subtype.val h] at h1
    have key : ∀ m n : Fin 3, (∃ k < 4, U m = U n ^ k) → m = n := by decide
    exact key m n (mem_zpowers_Q.1 h1)
  · -- `H` has an element of order `4`, because only two elements have square `1`
    obtain ⟨g, hg, h2⟩ : ∃ g ∈ H.1, g ^ 2 ≠ 1 := by
      by_contra! h
      have hle : (H.1 : Set Q) ⊆ ({1, a 2} : Finset Q) := fun g hg => by
        have : ∀ g : Q, g ^ 2 = 1 → g ∈ ({1, a 2} : Finset Q) := by decide
        exact this g (h g hg)
      have := Set.ncard_le_ncard hle (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset] at this
      have h5 : (H.1 : Set Q).ncard = 4 := H.2
      rw [h5] at this
      exact absurd this (by decide)
    have key : ∀ g : Q, g ^ 2 ≠ 1 → ∃ m, ∃ n < 4, U m = g ^ n := by decide
    obtain ⟨m, hm⟩ := key g h2
    refine ⟨m, Subtype.ext (Subgroup.eq_of_le_of_card_ge ?_ (H.2.trans (h4 m).symm).le)⟩
    exact (zpowers_le.2 (mem_zpowers_Q.2 hm)).trans (zpowers_le.2 hg)

/-- The homomorphism `η : Aut(Q₈) → Sym(𝒮)`. -/
def η : MulAut Q →* Equiv.Perm S := MonoidHom.toHomPerm
  { toFun := fun f H => ⟨H.1.map f.toMonoidHom, 
      (Nat.card_congr (H.1.equivMapOfInjective _ f.injective).toEquiv.symm).trans H.2⟩
    map_one' := funext fun H => Subtype.ext (Subgroup.map_id H.1)
    map_mul' := fun f g => funext fun H =>
      Subtype.ext (Subgroup.map_map H.1 f.toMonoidHom g.toMonoidHom).symm }

theorem mem_ker_η {f : MulAut Q} :
    f ∈ η.ker ↔ ∀ H : Subgroup Q, Nat.card H = 4 → H.map f.toMonoidHom = H := by
  rw [MonoidHom.mem_ker]
  exact ⟨fun h H hH => congrArg Subtype.val (Equiv.congr_fun h (⟨H, hH⟩ : S)),
    fun h => Equiv.ext fun H => Subtype.ext (h H.1 H.2)⟩

/-- An automorphism in `ker η` has two possible values at `i` and two at `j`. -/
theorem card_ker_le : Nat.card η.ker ≤ 4 := by
  obtain ⟨e, he⟩ := S_equiv
  have key : ∀ (m : Fin 3) (g : Q), g ^ 2 ≠ 1 → (∃ n < 4, g = U m ^ n) → g = U m ∨ g = (U m)⁻¹ := by
    decide
  have hU : ∀ m, U m ^ 2 ≠ 1 := by decide
  have val (f : η.ker) (m : Fin 3) : f.1 (U m) = U m ∨ f.1 (U m) = (U m)⁻¹ := by
    refine key m _ (sq_ne_one _ (hU m)) (mem_zpowers_Q.1 ?_)
    have h := mem_ker_η.1 f.2 _ (e m).2
    rw [he] at h
    have h1 : f.1 (U m) ∈ (zpowers (U m)).map f.1.toMonoidHom := ⟨_, mem_zpowers _, rfl⟩
    rwa [h] at h1
  let F : η.ker → {w : Q × Q // (w.1 = U 0 ∨ w.1 = (U 0)⁻¹) ∧ (w.2 = U 1 ∨ w.2 = (U 1)⁻¹)} :=
    fun f => ⟨(f.1 (U 0), f.1 (U 1)), val f 0, val f 1⟩
  have hF : Function.Injective F := fun f g h => Subtype.ext
    (ext_Q (congrArg (fun w => w.1.1) h) (congrArg (fun w => w.1.2) h))
  refine (Nat.card_le_card_of_injective F hF).trans_eq ?_
  rw [Nat.card_eq_fintype_card]
  decide

theorem index_center : (center Q).index = 4 := by
  have hz : Nat.card (center Q) = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have := (center Q).card_mul_index
  rw [hz, card_Q] at this
  omega

/-- `ker η = Inn(Q₈)`: subgroups of index two are normal, and both sides have four elements. -/
theorem inn_eq_ker : Inn Q = η.ker := by
  refine Subgroup.eq_of_le_of_card_ge ?_ (by rw [card_inn, index_center]; exact card_ker_le)
  rintro _ ⟨g, rfl⟩
  refine mem_ker_η.2 fun H hH => ?_
  have h2 : H.index = 2 := by
    have := H.card_mul_index
    rw [hH, card_Q] at this
    omega
  have := normal_of_index_eq_two h2
  exact Normal.map_conj_eq H g

/-- `η` is onto, because its image has `24/4 = 6` elements; so `Out(Q₈) ≅ S₃`. -/
theorem out_equiv : Nonempty (MulAut Q ⧸ Inn Q ≃* Equiv.Perm (Fin 3)) := by
  obtain ⟨e, -⟩ := S_equiv
  have : Finite S := Finite.of_equiv _ e
  have h6 : Nat.card (Equiv.Perm S) = 6 := by
    rw [Nat.card_congr (Equiv.permCongr e.symm), Nat.card_perm, Nat.card_fin]; rfl
  have hr : Nat.card η.range = 6 := by
    have h := η.ker.card_mul_index
    rw [index_ker, card_aut, ← inn_eq_ker, card_inn, index_center] at h
    omega
  have hs : Function.Surjective η := by
    rw [← MonoidHom.range_eq_top, ← card_eq_iff_eq_top, hr, h6]
  exact ⟨((QuotientGroup.quotientMulEquivOfEq inn_eq_ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective η hs)).trans e.symm.permCongrHom⟩

/-! ### Step 3: the four pairs of frames -/

/-- The set `-T`. -/
def neg (T : Finset Q) : Finset Q := T.image (a 2 * ·)

/-- A frame holds exactly one of the two generators `x, -x` of each subgroup of order `4`. -/
def IsFrame (T : Finset Q) : Prop :=
  ∀ x, (x ∈ T → x ^ 2 ≠ 1) ∧ (x ^ 2 ≠ 1 → (x ∈ T ↔ a 2 * x ∉ T))

/-- The frames `T₀ = {i, j, k}` and `T₁, T₂, T₃`, in which `i`, `j` or `k` is replaced by its
negative. -/
def T : Fin 4 → Finset Q :=
  ![{U 0, U 1, U 2}, {a 2 * U 0, U 1, U 2}, {U 0, a 2 * U 1, U 2}, {U 0, U 1, a 2 * U 2}]

/-- The frame `T` or `-T`. -/
def sg (c : Bool) (T : Finset Q) : Finset Q := if c then T else neg T

/-- The pair `{T, -T}`. -/
def pair (T : Finset Q) : Finset (Finset Q) := {T, neg T}

theorem mem_pair {T T' : Finset Q} : T' ∈ pair T ↔ ∃ c, T' = sg c T := by
  simp [pair, sg, or_comm]

theorem neg_neg (T : Finset Q) : neg (neg T) = T := by
  have h : ((a 2 * ·) ∘ (a 2 * ·) : Q → Q) = id := by decide
  rw [neg, neg, Finset.image_image, h, Finset.image_id]

theorem pair_neg (T : Finset Q) : pair (neg T) = pair T := by
  rw [pair, pair, neg_neg, Finset.pair_comm]

/-- A frame is determined by its behaviour at `i`, `j` and `k`. -/
theorem IsFrame.ext {T T' : Finset Q} (h : IsFrame T) (h' : IsFrame T')
    (e : ∀ m, U m ∈ T ↔ U m ∈ T') : T = T' := by
  have key : ∀ x : Q, x ^ 2 = 1 ∨ ∃ m, x = U m ∨ (x = a 2 * U m ∧ U m ^ 2 ≠ 1) := by decide
  ext x
  rcases key x with hx | ⟨m, rfl | ⟨rfl, h2⟩⟩
  · exact ⟨fun hT => absurd hx ((h x).1 hT), fun hT => absurd hx ((h' x).1 hT)⟩
  · exact e m
  · have h1 := (h (U m)).2 h2
    have h3 := (h' (U m)).2 h2
    have := e m
    tauto

theorem isFrame_sg : ∀ (c : Bool) (m : Fin 4), IsFrame (sg c (T m)) := by
  unfold IsFrame
  decide

/-- There are four pairs `{T, -T}`. -/
theorem frame_cover {T' : Finset Q} (h : IsFrame T') : ∃ m, pair T' = pair (T m) := by
  have key : ∀ d : Fin 3 → Bool, ∃ (c : Bool) (m : Fin 4), ∀ l, U l ∈ sg c (T m) ↔ d l = true := by
    decide
  classical
  obtain ⟨c, m, hc⟩ := key fun l => decide (U l ∈ T')
  have : T' = sg c (T m) := h.ext (isFrame_sg c m) fun l => by simp [hc l]
  refine ⟨m, ?_⟩
  rw [this]
  cases c
  · exact pair_neg _
  · rfl

theorem fixes_neg_one (f : MulAut Q) : f (a 2) = a 2 := by
  have h : ∀ x : Q, x ^ 2 = 1 → x ≠ 1 → x = a 2 := by decide
  refine h _ ?_ ((map_ne_one_iff f f.injective).2 (by decide))
  rw [← map_pow, show (a 2 : Q) ^ 2 = 1 by decide, map_one]

/-- `f(-T) = -f(T)`. -/
theorem image_neg (f : MulAut Q) (T : Finset Q) : (neg T).image f = neg (T.image f) := by
  rw [neg, neg, Finset.image_image, Finset.image_image]
  congr 1
  funext x
  change f (a 2 * x) = a 2 * f x
  rw [map_mul, fixes_neg_one]

theorem image_pair (f : MulAut Q) (T : Finset Q) :
    (pair T).image (Finset.image f) = pair (T.image f) := by
  rw [pair, pair, Finset.image_insert, Finset.image_singleton, image_neg]

/-- An automorphism maps frames to frames. -/
theorem IsFrame.image {T : Finset Q} (h : IsFrame T) (f : MulAut Q) : IsFrame (T.image f) := by
  intro x
  obtain ⟨x, rfl⟩ := f.surjective x
  have h1 (z : Q) : f z ∈ T.image f ↔ z ∈ T := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨_, hy, e⟩ => f.injective e ▸ hy, fun hz => ⟨z, hz, rfl⟩⟩
  have h2 : a 2 * f x = f (a 2 * x) := by rw [map_mul, fixes_neg_one]
  rw [h2, h1, h1, ← map_pow, map_ne_one_iff f f.injective]
  exact h x

/-! ### Step 4: the action on the four pairs is faithful -/

/-- An automorphism that fixes each of the four pairs is the identity. -/
theorem faithful (f : MulAut Q) (h : ∀ m, (pair (T m)).image (Finset.image f) = pair (T m)) :
    f = 1 := by
  have h1 (m) : ∃ c, (T m).image f = sg c (T m) := by
    rw [← mem_pair, ← h m, image_pair]
    exact Finset.mem_insert_self _ _
  obtain ⟨c, hc⟩ := h1 0
  -- `T₀ ∩ T_m` has two elements, and so has its image; this forces `c_m = c`
  have two : ∀ (c c' : Bool) (m : Fin 3), (sg c (T 0) ∩ sg c' (T m.succ)).card = 2 → c' = c := by
    decide
  have h2 (m : Fin 3) : (T 0 ∩ T m.succ).image f = sg c (T 0) ∩ sg c (T m.succ) := by
    obtain ⟨c', hc'⟩ := h1 m.succ
    have h3 : (T 0 ∩ T m.succ).image f = sg c (T 0) ∩ sg c' (T m.succ) := by
      rw [Finset.image_inter _ _ f.injective, hc, hc']
    have h4 : ∀ m : Fin 3, (T 0 ∩ T m.succ).card = 2 := by decide
    have h5 := two c c' m (by rw [← h3, Finset.card_image_of_injective _ f.injective, h4])
    rw [h3, h5]
  -- `u_l` lies in `T₀ ∩ T_m` for the two values `m ≠ l`
  have h6 (l : Fin 3) : f (U l) = if c then U l else a 2 * U l := by
    have mem : ∀ l m : Fin 3, m ≠ l → U l ∈ T 0 ∩ T m.succ := by decide
    have key : ∀ (c : Bool) (l : Fin 3) (g : Q),
        (∀ m : Fin 3, m ≠ l → g ∈ sg c (T 0) ∩ sg c (T m.succ)) →
          g = if c then U l else a 2 * U l := by decide
    exact key c l _ fun m hm => h2 m ▸ Finset.mem_image_of_mem f (mem l m hm)
  -- `ck = f(k) = f(i) f(j) = c² ij = k`
  have h7 : f (U 2) = f (U 0) * f (U 1) := map_mul f _ _
  rw [h6, h6, h6] at h7
  have key : ∀ c : Bool, (if c then U 2 else a 2 * U 2) =
      (if c then U 0 else a 2 * U 0) * (if c then U 1 else a 2 * U 1) → c = true := by decide
  obtain rfl := key c h7
  exact ext_Q (h6 0) (h6 1)

/-! ### Step 5 -/

/-- `Aut(Q₈) ≅ S₄`: the action on the four pairs is an injective homomorphism between groups with
`24` elements. -/
theorem aut_equiv : Nonempty (MulAut Q ≃* Equiv.Perm (Fin 4)) := by
  have hc : Function.Injective fun m => pair (T m) := by decide
  have hr (f : MulAut Q) (m : Fin 4) :
      ∃ m', (pair (T m)).image (Finset.image f) = pair (T m') := by
    rw [image_pair]
    exact frame_cover ((isFrame_sg true m).image f)
  choose F hF using hr
  have him (f g : MulAut Q) (P : Finset (Finset Q)) :
      P.image (Finset.image (f * g)) = (P.image (Finset.image g)).image (Finset.image f) := by
    rw [Finset.image_image]
    congr 1
    funext T
    change T.image (f * g) = (T.image g).image f
    rw [Finset.image_image]
    rfl
  let F₀ : MulAut Q →* Function.End (Fin 4) :=
    { toFun := F
      map_one' := funext fun m => hc (by
        change pair (T (F 1 m)) = pair (T m)
        rw [← hF, image_pair]
        exact congrArg pair Finset.image_id)
      map_mul' := fun f g => funext fun m => hc (by
        change pair (T (F (f * g) m)) = pair (T (F f (F g m)))
        rw [← hF, him, hF, hF]) }
  let A : MulAut Q →* Equiv.Perm (Fin 4) := F₀.toHomPerm
  have hA : Function.Injective A := (injective_iff_map_eq_one A).2 fun f hf => by
    refine faithful f fun m => ?_
    rw [hF]
    exact congrArg (fun m => pair (T m)) (Equiv.congr_fun hf m)
  exact ⟨MulEquiv.ofBijective A ((Nat.bijective_iff_injective_and_card A).2 ⟨hA, by
    rw [card_aut, Nat.card_perm, Nat.card_fin]; rfl⟩)⟩

/-- `grp.pgroups.aut-of-small-p-groups.proof-q8-action-on-three-cyclic-subgroups`: `Aut(Q₈) ≅ S₄`;
`Inn(Q₈)` is normal, isomorphic to `V₄`, and consists of the automorphisms that map each subgroup of
order `4` to itself; there are three such subgroups, all cyclic; and `Out(Q₈) ≅ S₃`. -/
theorem action_on_three_cyclic_subgroups :
    Nonempty (MulAut (QuaternionGroup 2) ≃* Equiv.Perm (Fin 4)) ∧
    (Inn (QuaternionGroup 2)).Normal ∧
    Nonempty (Inn (QuaternionGroup 2) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
    ({H : Subgroup (QuaternionGroup 2) | Nat.card H = 4}.ncard = 3 ∧
      ∀ H : Subgroup (QuaternionGroup 2), Nat.card H = 4 → IsCyclic H) ∧
    (∀ f : MulAut (QuaternionGroup 2), f ∈ Inn (QuaternionGroup 2) ↔
      ∀ H : Subgroup (QuaternionGroup 2), Nat.card H = 4 → H.map f.toMonoidHom = H) ∧
    Nonempty (MulAut (QuaternionGroup 2) ⧸ Inn (QuaternionGroup 2) ≃* Equiv.Perm (Fin 3)) := by
  obtain ⟨e, he⟩ := S_equiv
  refine ⟨aut_equiv, inferInstance, inn_klein_four (by simp only [mem_center_iff]; decide)
    index_center, ⟨?_, fun H hH => ?_⟩, fun f => ?_, out_equiv⟩
  · exact (Nat.card_congr e.symm).trans (Nat.card_fin 3)
  · obtain ⟨m, hm⟩ := e.surjective ⟨H, hH⟩
    have : H = zpowers (U m) := by rw [← he, hm]
    rw [this]
    infer_instance
  · rw [inn_eq_ker, mem_ker_η]

end Arche.Lessons.PGroups.AutOfQ8
