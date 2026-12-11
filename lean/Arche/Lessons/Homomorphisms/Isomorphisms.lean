import Mathlib
import Arche.Lessons.Cosets.NormalSubgroups
import Arche.Lessons.Cosets.QuotientByCentre

namespace Arche.Lessons.Homomorphisms.Isomorphisms

section General

universe u v w

variable {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K]

-- inverse-of-isomorphism.proof-pull-back-through-f
noncomputable def inverseByPullback (f : G →* H) (h : Function.Bijective f) : H →* G :=
  let e := Equiv.ofBijective f h
  { toFun := e.symm
    map_one' := h.1 (by
      change e (e.symm 1) = f 1
      rw [e.apply_symm_apply, map_one])
    map_mul' := fun x y => h.1 (by
      change e (e.symm (x * y)) = f (e.symm x * e.symm y)
      rw [e.apply_symm_apply, map_mul]
      change x * y = e (e.symm x) * e (e.symm y)
      rw [e.apply_symm_apply, e.apply_symm_apply]) }

theorem inverseByPullback_bijective (f : G →* H) (h : Function.Bijective f) :
    Function.Bijective (inverseByPullback f h) :=
  (Equiv.ofBijective f h).symm.bijective

noncomputable def embeddingOntoImage (f : G →* H) (h : Function.Injective f) : G ≃* f.range :=
  { toFun := fun x => ⟨f x, ⟨x, rfl⟩⟩
    invFun := fun x => x.property.choose
    left_inv := fun x => h (show f (⟨f x, ⟨x, rfl⟩⟩ : f.range).property.choose = f x
      from (⟨f x, ⟨x, rfl⟩⟩ : f.range).property.choose_spec)
    right_inv := fun x => Subtype.ext x.property.choose_spec
    map_mul' := fun x y => Subtype.ext (map_mul f x y) }

-- isomorphism-equivalence.proof-identity-inverse-composite
def identityIsomorphism : G ≃* G :=
  { Equiv.refl G with map_mul' := fun _ _ => rfl }

noncomputable def symmetryIsomorphism (f : G ≃* H) : H ≃* G :=
  { (Equiv.ofBijective f.toMonoidHom f.bijective).symm with
    map_mul' := (inverseByPullback f.toMonoidHom f.bijective).map_mul' }

def compositeIsomorphism (f : G ≃* H) (g : H ≃* K) : G ≃* K :=
  { f.toEquiv.trans g.toEquiv with
    map_mul' := fun a b => show g (f (a * b)) = g (f a) * g (f b) by rw [map_mul, map_mul] }

-- isomorphism-invariants.proof-transport-each-property
theorem transportCard (f : G ≃* H) : Cardinal.lift.{v} (Cardinal.mk G) = Cardinal.lift.{u} (Cardinal.mk H) :=
  Cardinal.lift_mk_eq'.mpr ⟨f.toEquiv⟩

theorem transportExponents (f : G →* H) (hf : Function.Injective f) (a : G) (k : ℤ) :
    a ^ k = 1 ↔ f a ^ k = 1 := by
  rw [← map_zpow]
  exact ⟨fun h => by rw [h, map_one], fun h => hf (h.trans (map_one f).symm)⟩

theorem transportOrder (f : G →* H) (hf : Function.Injective f) (a : G) :
    orderOf a = orderOf (f a) := by
  have same (k : ℕ) : a ^ k = 1 ↔ f a ^ k = 1 := by
    simpa only [zpow_natCast] using transportExponents f hf a (k : ℤ)
  exact Nat.dvd_antisymm
    (orderOf_dvd_iff_pow_eq_one.mpr ((same _).mpr (pow_orderOf_eq_one (f a))))
    (orderOf_dvd_iff_pow_eq_one.mpr ((same _).mp (pow_orderOf_eq_one a)))

def orderFibreEquiv (f : G ≃* H) (n : ℕ) :
    {a : G // orderOf a = n} ≃ {b : H // orderOf b = n} where
  toFun a := ⟨f a, (transportOrder f.toMonoidHom f.injective a).symm.trans a.property⟩
  invFun b := ⟨f.symm b, (transportOrder f.symm.toMonoidHom f.symm.injective b).symm.trans b.property⟩
  left_inv a := Subtype.ext (f.symm_apply_apply a)
  right_inv b := Subtype.ext (f.apply_symm_apply b)

private theorem commutativeForward (f : G ≃* H)
    (h : ∀ a b : G, a * b = b * a) (x y : H) : x * y = y * x := by
  obtain ⟨a, rfl⟩ := f.surjective x
  obtain ⟨b, rfl⟩ := f.surjective y
  simpa only [map_mul] using congrArg f (h a b)

theorem transportCommutative (f : G ≃* H) :
    (∀ a b : G, a * b = b * a) ↔ (∀ x y : H, x * y = y * x) :=
  ⟨commutativeForward f, commutativeForward f.symm⟩

theorem transportGenerator (f : G ≃* H) (a : G)
    (h : Subgroup.zpowers a = ⊤) : Subgroup.zpowers (f a) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro y
  obtain ⟨x, rfl⟩ := f.surjective y
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (by rw [h]; trivial : x ∈ Subgroup.zpowers a)
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, (map_zpow f a k).symm.trans (congrArg f hk)⟩

theorem transportCyclic (f : G ≃* H) :
    (∃ a : G, Subgroup.zpowers a = ⊤) ↔ (∃ b : H, Subgroup.zpowers b = ⊤) :=
  ⟨fun ⟨a, ha⟩ => ⟨f a, transportGenerator f a ha⟩,
   fun ⟨b, hb⟩ => ⟨f.symm b, transportGenerator f.symm b hb⟩⟩

private theorem imageCentreForward (f : G ≃* H) {a : G} (ha : a ∈ Subgroup.center G) :
    f a ∈ Subgroup.center H := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨b, rfl⟩ := f.surjective y
  simpa only [map_mul] using congrArg f (Subgroup.mem_center_iff.mp ha b)

theorem transportCentre (f : G ≃* H) :
    (Subgroup.center G).map f.toMonoidHom = Subgroup.center H := by
  ext y
  exact ⟨fun ⟨a, ha, e⟩ => e ▸ imageCentreForward f ha,
    fun hy => ⟨f.symm y, imageCentreForward f.symm hy, f.apply_symm_apply y⟩⟩

private theorem transportMembership (f : G ≃* H) (L : Subgroup G) (a : G) :
    f a ∈ L.map f.toMonoidHom ↔ a ∈ L :=
  ⟨fun ⟨_b, hb, h⟩ => f.injective h ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩

def transportSubgroupEquiv (f : G ≃* H) (L : Subgroup G) : L ≃ L.map f.toMonoidHom where
  toFun a := ⟨f a, (transportMembership f L a).mpr a.property⟩
  invFun b := ⟨f.symm b, (transportMembership f L _).mp (by simpa using b.property)⟩
  left_inv a := Subtype.ext (f.symm_apply_apply a)
  right_inv b := Subtype.ext (f.apply_symm_apply b)

private theorem imageThenInverse (f : G ≃* H) (L : Subgroup G) :
    (L.map f.toMonoidHom).map f.symm.toMonoidHom = L := by
  ext a
  have step := transportMembership f.symm (L.map f.toMonoidHom) (f a)
  rw [f.symm_apply_apply] at step
  exact step.trans (transportMembership f L a)

def transportSubgroups (f : G ≃* H) : Subgroup G ≃ Subgroup H where
  toFun L := L.map f.toMonoidHom
  invFun M := M.map f.symm.toMonoidHom
  left_inv L := imageThenInverse f L
  right_inv M := imageThenInverse f.symm M

def transportSubgroupsOfCard (f : G ≃* H) (n : ℕ) :
    {L : Subgroup G // Nat.card L = n} ≃ {M : Subgroup H // Nat.card M = n} where
  toFun L := ⟨L.val.map f.toMonoidHom, (Nat.card_congr (transportSubgroupEquiv f L.val)).symm.trans L.property⟩
  invFun M := ⟨M.val.map f.symm.toMonoidHom,
    (Nat.card_congr (transportSubgroupEquiv f.symm M.val)).symm.trans M.property⟩
  left_inv L := Subtype.ext (imageThenInverse f L.val)
  right_inv M := Subtype.ext (imageThenInverse f.symm M.val)

noncomputable def transportCosets (f : G ≃* H) (L : Subgroup G) :
    G ⧸ L ≃ H ⧸ L.map f.toMonoidHom := by
  let M := L.map f.toMonoidHom
  have relation {a b : G} : (a : G ⧸ L) = b ↔ (f a : H ⧸ M) = f b := by
    rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]
    exact (transportMembership f L (a⁻¹ * b)).symm
  let F : G ⧸ L → H ⧸ M := Quotient.lift (fun a => (f a : H ⧸ M)) fun _ _ h =>
    relation.mp (Quotient.sound h)
  exact Equiv.ofBijective F
    ⟨fun x y => Quotient.inductionOn₂ x y (fun _ _ h => relation.mpr h),
      fun y => Quotient.inductionOn y (fun b => ⟨(f.symm b : G ⧸ L), by
        change (f (f.symm b) : H ⧸ M) = b
        rw [f.apply_symm_apply]⟩)⟩

theorem transportIndex (f : G ≃* H) (L : Subgroup G) :
    (L.map f.toMonoidHom).index = L.index :=
  (Nat.card_congr (transportCosets f L)).symm

private theorem transportNormalForward (f : G ≃* H) (L : Subgroup G) (h : L.Normal) :
    (L.map f.toMonoidHom).Normal := by
  constructor
  intro x hx y
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := f.surjective y
  exact ⟨b * a * b⁻¹, h.conj_mem a ha b, by simp only [map_mul, map_inv]; rfl⟩

theorem transportNormal (f : G ≃* H) (L : Subgroup G) :
    L.Normal ↔ (L.map f.toMonoidHom).Normal := by
  refine ⟨transportNormalForward f L, fun h => ?_⟩
  simpa only [imageThenInverse f L] using transportNormalForward f.symm (L.map f.toMonoidHom) h

theorem transportSquares (f : G ≃* H) :
    f '' Set.range (fun a : G => a ^ 2) = Set.range (fun b : H => b ^ 2) := by
  ext y
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨f a, (map_pow f a 2).symm⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := f.surjective b
    exact ⟨a ^ 2, ⟨a, rfl⟩, map_pow f a 2⟩

-- isomorphism-invariants.proof-divisibility-both-ways
private theorem imageOrderDvd (f : G →* H) (a : G) : orderOf (f a) ∣ orderOf a := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  rw [← map_pow, pow_orderOf_eq_one, map_one]

theorem transportOrderBothDivisibilities (f : G ≃* H) (a : G) :
    orderOf a = orderOf (f a) := by
  have forward := imageOrderDvd f.toMonoidHom a
  have backward := imageOrderDvd f.symm.toMonoidHom (f a)
  change orderOf (f.symm (f a)) ∣ orderOf (f a) at backward
  rw [f.symm_apply_apply] at backward
  exact Nat.dvd_antisymm backward forward

end General

theorem integerAndRationalFiniteOrderCountsAgree (n : ℕ) (hn : n ≠ 0) :
    Nat.card {x : ℤ // addOrderOf x = n} = Nat.card {x : ℚ // addOrderOf x = n} := by
  have intIdentity (x : ℤ) (hx : addOrderOf x = n) : x = 0 := by
    have h := addOrderOf_nsmul_eq_zero x
    rw [hx, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn)
  have ratIdentity (x : ℚ) (hx : addOrderOf x = n) : x = 0 := by
    have h := addOrderOf_nsmul_eq_zero x
    rw [hx, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn)
  have eqI (x : ℤ) (hx : addOrderOf x = n) : n = 1 := by
    rw [intIdentity x hx, addOrderOf_zero] at hx
    exact hx.symm
  have eqQ (x : ℚ) (hx : addOrderOf x = n) : n = 1 := by
    rw [ratIdentity x hx, addOrderOf_zero] at hx
    exact hx.symm
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨0, by rw [eqI x x.property, addOrderOf_zero]⟩
    invFun := fun x => ⟨0, by rw [eqQ x x.property, addOrderOf_zero]⟩
    left_inv := fun x => Subtype.ext (intIdentity x x.property).symm
    right_inv := fun x => Subtype.ext (ratIdentity x x.property).symm }

section

open DihedralGroup

-- d3-is-s3.proof-normal-form-and-relation
private def slideCorners {n : ℕ} (a : ZMod n) : Equiv.Perm (ZMod n) where
  toFun j := j + a
  invFun j := j - a
  left_inv j := add_sub_cancel_right j a
  right_inv j := sub_add_cancel j a

private def flipCorners (n : ℕ) : Equiv.Perm (ZMod n) where
  toFun j := -j
  invFun j := -j
  left_inv j := neg_neg j
  right_inv j := neg_neg j

private theorem flip_slide_flip {n : ℕ} (a : ZMod n) :
    flipCorners n * slideCorners a * flipCorners n = slideCorners (-a) := by
  ext j
  change -(-j + a) = j + -a
  abel

private def dihedralNormalFormMap (n : ℕ) : DihedralGroup n →* Equiv.Perm (ZMod n) where
  toFun
    | r a => slideCorners a
    | sr a => flipCorners n * slideCorners a
  map_one' := by
    ext j
    change j + 0 = j
    exact add_zero j
  map_mul' := by
    have slideAdd (i j : ZMod n) : slideCorners (i+j) = slideCorners i * slideCorners j := by
      ext k
      change k + (i+j) = k + j + i
      abel
    have flipSq : flipCorners n * flipCorners n = 1 := by
      ext k
      exact neg_neg k
    have moveFlip (i : ZMod n) :
        slideCorners i * flipCorners n = flipCorners n * slideCorners (-i) := by
      rw [← flip_slide_flip, ← mul_assoc, ← mul_assoc, flipSq, one_mul]
    rintro (i | i) (j | j)
    · exact slideAdd i j
    · change flipCorners n * slideCorners (j-i) = slideCorners i * (flipCorners n * slideCorners j)
      rw [← mul_assoc, moveFlip, mul_assoc, ← slideAdd]
      congr 2
      abel
    · change flipCorners n * slideCorners (i+j) =
        (flipCorners n * slideCorners i) * slideCorners j
      rw [slideAdd, mul_assoc]
    · change slideCorners (j-i) =
        (flipCorners n * slideCorners i) * (flipCorners n * slideCorners j)
      rw [mul_assoc, ← mul_assoc (slideCorners i), moveFlip, ← mul_assoc (flipCorners n),
        ← mul_assoc (flipCorners n), flipSq, one_mul, ← slideAdd]
      congr 1
      abel

private theorem rotate_pow {n : ℕ} (k : ℕ) :
    (r (1 : ZMod n)) ^ k = r (k : ZMod n) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, r_mul_r, Nat.cast_succ]

private theorem slide_pow {n : ℕ} (k : ℕ) :
    (slideCorners (1 : ZMod n)) ^ k = slideCorners (k : ZMod n) := by
  have eq := congrArg (dihedralNormalFormMap n) (rotate_pow (n := n) k)
  rw [map_pow] at eq
  exact eq

theorem dihedralNormalForm_rotation (n k : ℕ) :
    dihedralNormalFormMap n (r (k : ZMod n)) = (slideCorners 1)^k :=
  (slide_pow k).symm

theorem dihedralNormalForm_reflection (n k : ℕ) :
    dihedralNormalFormMap n (sr (k : ZMod n)) = flipCorners n * (slideCorners 1)^k := by
  rw [slide_pow]
  rfl

theorem trianglePermutationLabels :
    let rho := slideCorners (1 : ZMod 3)
    let sigma := flipCorners 3
    rho 0 = 1 ∧ rho 1 = 2 ∧ rho 2 = 0 ∧
      sigma = Equiv.swap 1 2 ∧ sigma * rho = Equiv.swap 0 2 ∧
      sigma * rho ^ 2 = Equiv.swap 0 1 ∧
      (rho ^ 2) 0 = 2 ∧ (rho ^ 2) 1 = 0 ∧ (rho ^ 2) 2 = 1 := by decide

private theorem normalFormMap_injective (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    Function.Injective (dihedralNormalFormMap n) := by
  have notFlip : (2 : ZMod n) ≠ 0 := by
    intro h
    have eq := congrArg ZMod.val h
    change ((2 : ℕ) : ZMod n).val = (0 : ZMod n).val at eq
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : 2 < n)] at eq
    omega
  have cross (i j : ZMod n) (h : slideCorners i = flipCorners n * slideCorners j) : False := by
    have h0 := congrArg (fun p : Equiv.Perm (ZMod n) => p 0) h
    have h1 := congrArg (fun p : Equiv.Perm (ZMod n) => p 1) h
    change 0+i = -(0+j) at h0
    simp only [zero_add] at h0
    change 1+i = -(1+j) at h1
    apply notFlip
    calc
      (2 : ZMod n) = (1+i) + (1+j) := by rw [h0]; ring
      _ = 0 := by rw [h1, neg_add_cancel]
  rintro (i | i) (j | j) h
  · have eq := congrArg (fun p : Equiv.Perm (ZMod n) => p 0) h
    change 0+i = 0+j at eq
    simp only [zero_add] at eq
    rw [eq]
  · exact (cross i j h).elim
  · exact (cross j i h.symm).elim
  · have eq := congrArg (fun p : Equiv.Perm (ZMod n) => p 0) h
    change -(0+i) = -(0+j) at eq
    simp only [zero_add, neg_inj] at eq
    rw [eq]

noncomputable def triangleNormalFormIsomorphism : DihedralGroup 3 ≃* Equiv.Perm (ZMod 3) where
  toEquiv := Equiv.ofBijective (dihedralNormalFormMap 3) (by
    let h := normalFormMap_injective 3 (by decide)
    refine ⟨h, (Fintype.bijective_iff_injective_and_card _).mpr ⟨h, ?_⟩ |>.2⟩
    rw [DihedralGroup.card, Fintype.card_perm, ZMod.card]
    decide)
  map_mul' := map_mul (dihedralNormalFormMap 3)

theorem triangleCornerMapAgreement (corner : DihedralGroup 3 →* Equiv.Perm (ZMod 3))
    (hr : corner (r 1) = slideCorners 1) (hs : corner (sr 0) = flipCorners 3) :
    corner = dihedralNormalFormMap 3 := by
  ext g : 1
  cases g with
  | r a =>
    have form : r a = (r (1 : ZMod 3)) ^ a.val := by rw [rotate_pow, ZMod.natCast_zmod_val]
    rw [form, map_pow, map_pow, hr]
    rfl
  | sr a =>
    have form : sr a = sr (0 : ZMod 3) * (r (1 : ZMod 3)) ^ a.val := by
      rw [rotate_pow, sr_mul_r, zero_add, ZMod.natCast_zmod_val]
    rw [form, map_mul, map_mul, map_pow, map_pow, hs, hr]
    change flipCorners 3 * slideCorners 1^a.val =
      flipCorners 3 * slideCorners (0 : ZMod 3) * slideCorners 1^a.val
    suffices slideCorners (0 : ZMod 3) = 1 by rw [this, mul_one]
    apply Equiv.ext
    intro x
    exact add_zero x

-- d3-is-s3.proof-faithful-action-and-count
private abbrev Plane := ℝ × ℝ

private noncomputable def distanceSquared (x y : Plane) : ℝ :=
  (x.1 - y.1)^2 + (x.2 - y.2)^2

private noncomputable def cornerCrossProduct (a b c : Plane) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

private theorem pointDeterminedByThreeDistances {a b c x y : Plane}
    (hne : cornerCrossProduct a b c ≠ 0)
    (ha : distanceSquared x a = distanceSquared y a)
    (hb : distanceSquared x b = distanceSquared y b)
    (hc : distanceSquared x c = distanceSquared y c) : x = y := by
  dsimp [distanceSquared] at ha hb hc
  have h₁ : (x.1-y.1)*(b.1-a.1) + (x.2-y.2)*(b.2-a.2) = 0 := by
    linear_combination (ha-hb)/2
  have h₂ : (x.1-y.1)*(c.1-a.1) + (x.2-y.2)*(c.2-a.2) = 0 := by
    linear_combination (ha-hc)/2
  apply Prod.ext
  · have eq : (x.1-y.1)*cornerCrossProduct a b c = 0 := by
      dsimp [cornerCrossProduct]
      linear_combination (c.2-a.2)*h₁ - (b.2-a.2)*h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hne)
  · have eq : (x.2-y.2)*cornerCrossProduct a b c = 0 := by
      dsimp [cornerCrossProduct]
      linear_combination (b.1-a.1)*h₂ - (c.1-a.1)*h₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hne)

theorem polygonCornerActionFaithful {n : ℕ} {G : Type*} [Group G]
    (move : G →* Equiv.Perm Plane) (moveInj : Function.Injective move)
    (corner : Fin n → Plane) (cornerAction : G →* Equiv.Perm (Fin n))
    (actual : ∀ g j, move g (corner j) = corner (cornerAction g j))
    (isometry : ∀ g x y, distanceSquared (move g x) (move g y) = distanceSquared x y)
    (a b c : Fin n) (noncollinear : cornerCrossProduct (corner a) (corner b) (corner c) ≠ 0) :
    Function.Injective cornerAction := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [Subgroup.eq_bot_iff_forall]
  intro g h
  have permOne : cornerAction g = 1 := h
  have fixes (j : Fin n) : move g (corner j) = corner j := by rw [actual, permOne]; rfl
  have dist (p : Plane) (j : Fin n) :
      distanceSquared (move g p) (corner j) = distanceSquared p (corner j) := by
    convert isometry g p (corner j) using 1
    rw [fixes]
  have eq : move g = 1 := by
    apply Equiv.ext
    intro p
    exact pointDeterminedByThreeDistances noncollinear (dist p a) (dist p b) (dist p c)
  exact moveInj (eq.trans (map_one move).symm)

theorem triangleCornerActionSurjective {G : Type*} [Group G] [Fintype G]
    (cornerAction : G →* Equiv.Perm (Fin 3)) (inj : Function.Injective cornerAction)
    (size : Fintype.card G = 6) : Function.Surjective cornerAction := by
  refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, ?_⟩).2
  rw [size, Fintype.card_perm, Fintype.card_fin]
  decide

theorem factorialGreaterThanTwice {n : ℕ} (hn : 4 ≤ n) : 2*n < n.factorial := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk, Nat.add_comm 4 k]
  have h₁ : 6 ≤ (k+4-1)*(k+4-2) :=
    Nat.mul_le_mul (by omega : 3 ≤ k+4-1) (by omega : 2 ≤ k+4-2)
  have f : (k+4).factorial =
      (k+4) * ((k+4-1)*(k+4-2)) * (k+1).factorial := by
    rw [show k+4-1 = k+3 by omega, show k+4-2 = k+2 by omega]
    simp only [Nat.factorial_succ]
    ring
  calc
    2*(k+4) < (k+4)*6 := by omega
    _ ≤ (k+4)*((k+4-1)*(k+4-2)) := Nat.mul_le_mul_left _ h₁
    _ ≤ (k+4).factorial := by rw [f]; exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)

theorem largerPolygonCornerActionNotSurjective {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    (cornerAction : DihedralGroup n →* Equiv.Perm (Fin n)) :
    ¬ Function.Surjective cornerAction := by
  intro surj
  have le := Fintype.card_le_of_surjective cornerAction surj
  rw [DihedralGroup.card, Fintype.card_perm, Fintype.card_fin] at le
  exact (not_le_of_gt (factorialGreaterThanTwice hn)) le

theorem largerPolygonNotIsomorphic {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    ¬ Nonempty (DihedralGroup n ≃* Equiv.Perm (Fin n)) := by
  rintro ⟨e⟩
  have eq := Fintype.card_congr e.toEquiv
  rw [DihedralGroup.card, Fintype.card_perm, Fintype.card_fin] at eq
  exact (ne_of_lt (factorialGreaterThanTwice hn)) eq

end

section

private abbrev isoRealCircle := AddCircle (1 : ℝ)

private noncomputable def isoPhase : ℝ →+ Additive Circle where
  toFun x := Additive.ofMul (Circle.exp (2 * Real.pi * x))
  map_zero' := by
    change Circle.exp (2 * Real.pi * 0) = 1
    simp
  map_add' x y := by
    change Circle.exp (2 * Real.pi * (x+y)) =
      Circle.exp (2 * Real.pi * x) * Circle.exp (2 * Real.pi * y)
    rw [mul_add, Circle.exp_add]

private theorem isoPhaseZero (x : ℝ) :
    isoPhase x = 0 ↔ x ∈ AddSubgroup.zmultiples (1 : ℝ) := by
  change Circle.exp (2 * Real.pi * x) = 1 ↔ _
  rw [← Circle.exp_zero, Circle.exp_eq_exp, AddSubgroup.mem_zmultiples_iff]
  have period : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    apply mul_left_cancel₀ period
    simpa only [zero_add, mul_comm (m : ℝ) (2 * Real.pi)] using hm.symm
  · rintro ⟨m, rfl⟩
    exact ⟨m, by simp only [zero_add, zsmul_eq_mul, mul_one]; ring⟩

private noncomputable def isoRealPhase : isoRealCircle →+ Additive Circle :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℝ)) isoPhase
    (fun x mem => (isoPhaseZero x).mpr mem)

private theorem isoRealPhaseBijective : Function.Bijective isoRealPhase := by
  constructor
  · intro a b eq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) b
    change isoPhase x = isoPhase y at eq
    apply QuotientAddGroup.eq.mpr
    apply (isoPhaseZero _).mp
    rw [map_add, map_neg, eq, neg_add_cancel]
  · intro y
    have period : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    refine ⟨QuotientAddGroup.mk (Complex.arg y.toMul / (2 * Real.pi)), ?_⟩
    change Circle.exp (2 * Real.pi * (Complex.arg y.toMul / (2 * Real.pi))) = y.toMul
    rw [mul_div_cancel₀ _ period, Circle.exp_arg]

noncomputable def realQuotientIsCircle : isoRealCircle ≃+ Additive Circle :=
  AddEquiv.ofBijective isoRealPhase isoRealPhaseBijective

-- circle-models.proof-explicit-maps

theorem phaseRepresentativeIndependent {t t' : ℝ} (h : ∃ m : ℤ, t' = t + m) :
    Circle.exp (2 * Real.pi * t') = Circle.exp (2 * Real.pi * t) := by
  obtain ⟨m, hm⟩ := h
  have hz : isoPhase (m : ℝ) = 0 := (isoPhaseZero _).mpr
    (AddSubgroup.mem_zmultiples_iff.mpr ⟨m, by rw [zsmul_eq_mul, mul_one]⟩)
  change isoPhase t' = isoPhase t
  rw [hm, map_add, hz, add_zero]

theorem realQuotientIsCircle_inverse (t : ℝ) :
    realQuotientIsCircle.symm (Additive.ofMul (Circle.exp (2 * Real.pi * t))) =
      (t : isoRealCircle) :=
  realQuotientIsCircle.symm_apply_apply (t : isoRealCircle)

open Matrix
attribute [local instance] starRingOfComm

private abbrev planeRotationGroup := Matrix.specialOrthogonalGroup (Fin 2) ℝ

private noncomputable def circleMatrix (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x, -y; y, x]

private theorem circleMatrix_orthogonal (x y : ℝ) (h : x*x + y*y = 1) :
    (circleMatrix x y)ᵀ * circleMatrix x y = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circleMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private theorem circleMatrix_det (x y : ℝ) :
    (circleMatrix x y).det = x*x + y*y := by
  simp [circleMatrix, Matrix.det_fin_two]

private noncomputable def circleToRotation : Circle →* planeRotationGroup where
  toFun z := ⟨circleMatrix (z : ℂ).re (z : ℂ).im, by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    exact Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr (circleMatrix_orthogonal _ _ h),
        (circleMatrix_det _ _).trans h⟩⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circleMatrix]
  map_mul' z v := by
    apply Subtype.ext
    change circleMatrix ((z : ℂ) * (v : ℂ)).re ((z : ℂ) * (v : ℂ)).im =
      circleMatrix (z : ℂ).re (z : ℂ).im * circleMatrix (v : ℂ).re (v : ℂ).im
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circleMatrix, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

private theorem circleToRotation_bijective : Function.Bijective circleToRotation := by
  constructor
  · intro z w h
    have hm := congrArg Subtype.val h
    apply Subtype.ext
    apply Complex.ext
    · exact congr_fun (congr_fun hm 0) 0
    · exact congr_fun (congr_fun hm 1) 0
  · intro A
    let B : Matrix (Fin 2) (Fin 2) ℝ := A
    let a := B 0 0
    let b := B 1 0
    let c := B 0 1
    let d := B 1 1
    have form : B = !![a, c; b, d] := B.etaExpand_eq.symm
    obtain ⟨orth, det⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp A.property
    have orth' : Bᵀ * B = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp orth
    have proj (i j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) orth'
    have hnorm : a*a + b*b = 1 := by
      simpa [form, Matrix.mul_apply, Fin.sum_univ_two] using proj 0 0
    have hnorm' : c*c + d*d = 1 := by
      simpa [form, Matrix.mul_apply, Fin.sum_univ_two] using proj 1 1
    have hdot : a*c + b*d = 0 := by
      simpa [form, Matrix.mul_apply, Fin.sum_univ_two] using proj 0 1
    have hdet : a*d - b*c = 1 := by
      change B.det = 1 at det
      simpa [form, Matrix.det_fin_two, mul_comm c b] using det
    let t := a*d - b*c
    have hc : c = -b*t := by
      dsimp [t]
      linear_combination a*hdot - c*hnorm
    have hd : d = a*t := by
      dsimp [t]
      linear_combination b*hdot - d*hnorm
    have ht : t = 1 ∨ t = -1 := by
      have ht' : t*t = 1 := by
        rw [hc, hd] at hnorm'
        linear_combination hnorm' - (t*t)*hnorm
      have hz : (t-1)*(t+1) = 0 := by linarith only [show (t-1)*(t+1) = t*t-1 by ring, ht']
      rcases mul_eq_zero.mp hz with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have ht1 : t = 1 := ht.resolve_right (fun h => by change t = 1 at hdet; linarith)
    let z : ℂ := ⟨a,b⟩
    have hz : z ∈ Metric.sphere (0 : ℂ) 1 := by
      apply mem_sphere_zero_iff_norm.mpr
      rw [Complex.norm_def, Complex.normSq_apply]
      change Real.sqrt (a*a + b*b) = 1
      rw [hnorm, Real.sqrt_one]
    refine ⟨⟨z,hz⟩, Subtype.ext ?_⟩
    change circleMatrix a b = B
    rw [form, hc, hd, ht1, mul_one, mul_one]
    rfl

noncomputable def circleIsPlaneRotations : Circle ≃* planeRotationGroup :=
  MulEquiv.ofBijective circleToRotation circleToRotation_bijective

theorem circleIsPlaneRotations_exp (θ : ℝ) :
    (circleIsPlaneRotations (Circle.exp θ) : Matrix (Fin 2) (Fin 2) ℝ) =
      circleMatrix (Real.cos θ) (Real.sin θ) := by
  change circleMatrix ((Circle.exp θ : Circle) : ℂ).re ((Circle.exp θ : Circle) : ℂ).im = _
  rw [Circle.coe_exp, Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

noncomputable def realQuotientIsPlaneRotations : isoRealCircle ≃+ Additive planeRotationGroup :=
  realQuotientIsCircle.trans circleIsPlaneRotations.toAdditive

theorem realQuotientIsPlaneRotations_apply (t : ℝ) :
    ((realQuotientIsPlaneRotations (t : isoRealCircle)).toMul : Matrix (Fin 2) (Fin 2) ℝ) =
      circleMatrix (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t)) :=
  circleIsPlaneRotations_exp _

end

section

open ZFSet

private abbrev Members (S : ZFSet) := {x : ZFSet // x ∈ S}

private noncomputable def replacedCarrier (S e x : ZFSet) : ZFSet :=
  insert x (S.sep fun y => y ≠ e)

private noncomputable def replacementEquiv (S : ZFSet) (e : Members S)
    (x : ZFSet) (hx : x ∉ S) : Members S ≃ Members (replacedCarrier S e.val x) := by
  classical
  let forward : Members S → Members (replacedCarrier S e.val x) := fun y =>
    if h : y.val = e.val then ⟨x, mem_insert _ _⟩
    else ⟨y.val, mem_insert_of_mem _ (mem_sep.mpr ⟨y.property,h⟩)⟩
  let backward : Members (replacedCarrier S e.val x) → Members S := fun y =>
    if h : y.val = x then e
    else ⟨y.val, (mem_sep.mp ((mem_insert_iff.mp y.property).resolve_left h)).1⟩
  refine ⟨forward, backward, ?_, ?_⟩
  · intro y
    by_cases h : y.val = e.val
    · have eq : y = e := Subtype.ext h
      rw [eq]
      simp [backward, forward]
    · have ne : y.val ≠ x := fun eq => hx (eq ▸ y.property)
      simp only [forward, dite_eq_right h, backward, dite_eq_right ne]
  · intro y
    by_cases h : y.val = x
    · exact Subtype.ext (by simp [forward, backward, h])
    · have ne := (mem_sep.mp ((mem_insert_iff.mp y.property).resolve_left h)).2
      exact Subtype.ext (by simp only [backward, dite_eq_right h, forward, dite_eq_right ne])

-- isomorphic-groups, the carrier replacement and Russell argument
private theorem noUniversalZFSet (U : ZFSet) : ¬ (∀ x : ZFSet, x ∈ U) := by
  intro universal
  let R := U.sep fun x => x ∉ x
  have diag : R ∈ R ↔ R ∉ R :=
    mem_sep.trans ⟨And.right, fun h => ⟨universal R,h⟩⟩
  have hn : R ∉ R := fun h => (diag.mp h) h
  exact hn (diag.mpr hn)

universe u

theorem noSetContainsEveryIsomorphicCarrier (S : ZFSet.{u}) [Group (Members S)] :
    ¬ ∃ U : ZFSet.{u}, ∀ T : ZFSet.{u},
      (∃ h : Group (Members T), letI := h; Nonempty (Members S ≃* Members T)) → T ∈ U := by
  rintro ⟨U,hu⟩
  apply noUniversalZFSet (⋃₀ U)
  intro x
  by_cases hx : x ∈ S
  · exact mem_sUnion_of_mem hx (hu S ⟨inferInstance, ⟨MulEquiv.refl _⟩⟩)
  · let e : Members S := 1
    let T := replacedCarrier S e.val x
    let b := replacementEquiv S e x hx
    let groupT : Group (Members T) := b.symm.group
    have bIso : letI := groupT; Nonempty (Members S ≃* Members T) := by
      refine ⟨{ toEquiv := b, map_mul' := ?_ }⟩
      intro a c
      change b (a * c) = b (b.symm (b a) * b.symm (b c))
      rw [b.symm_apply_apply, b.symm_apply_apply]
    exact mem_sUnion_of_mem (mem_insert _ _) (hu T ⟨groupT,bIso⟩)

end

section

open Finset

private abbrev IsoD3 := DihedralGroup 3
private abbrev IsoS3 := Equiv.Perm (Fin 3)
private def isoTriangleR : IsoD3 := DihedralGroup.r 1
private def isoTriangleS : IsoD3 := DihedralGroup.sr 0
private def isoTriangleCycle : IsoS3 := Equiv.swap 0 1 * Equiv.swap 1 2
private def isoTriangleDLabel : Fin 6 → IsoD3 :=
  ![1, isoTriangleR, isoTriangleR ^ 2, isoTriangleS, isoTriangleS * isoTriangleR,
    isoTriangleS * isoTriangleR ^ 2]
private def isoTrianglePLabel : Fin 6 → IsoS3 :=
  ![1, isoTriangleCycle, isoTriangleCycle⁻¹, Equiv.swap 1 2, Equiv.swap 0 2, Equiv.swap 0 1]
private def isoTriangleTable : Fin 6 → Fin 6 → Fin 6 :=
  ![![0,1,2,3,4,5], ![1,2,0,5,3,4], ![2,0,1,4,5,3],
    ![3,4,5,0,1,2], ![4,5,3,2,0,1], ![5,3,4,1,2,0]]

theorem isomorphismsTriangleDisplayedTables :
    ((univ : Finset (Fin 6)).image isoTriangleDLabel) = univ ∧
    ((univ : Finset (Fin 6)).image isoTrianglePLabel) = univ ∧
    (∀ i j, isoTriangleDLabel i = isoTriangleDLabel j → i = j) ∧
    (∀ i j, isoTrianglePLabel i = isoTrianglePLabel j → i = j) ∧
    (∀ i j, isoTriangleDLabel i * isoTriangleDLabel j = isoTriangleDLabel (isoTriangleTable i j)) ∧
    (∀ i j, isoTrianglePLabel i * isoTrianglePLabel j = isoTrianglePLabel (isoTriangleTable i j)) ∧
    isoTriangleR * isoTriangleS = isoTriangleS * isoTriangleR ^ 2 ∧
    isoTriangleCycle * Equiv.swap 1 2 = Equiv.swap 0 1 ∧
    (Equiv.swap (1 : Fin 3) 2 * isoTriangleCycle) 0 = 2 ∧
    (Equiv.swap (1 : Fin 3) 2 * isoTriangleCycle) 2 = 0 ∧
    (Equiv.swap (1 : Fin 3) 2 * isoTriangleCycle) 1 = 1 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

section ModFive

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def isoTwoUnit : (ZMod 5)ˣ := Units.mk0 2 (by decide)
private def isoModFourLabel (x : ZMod 4) : (ZMod 5)ˣ := isoTwoUnit ^ x.val

private theorem isoTwoOrderFour : orderOf isoTwoUnit = 4 := by
  refine (orderOf_eq_iff (by decide : 0 < 4)).mpr ⟨by decide, ?_⟩
  intro k hk hk'
  have cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl <;> decide

private def isoModFourToFiveHom : Multiplicative (ZMod 4) →* (ZMod 5)ˣ where
  toFun x := isoModFourLabel x.toAdd
  map_one' := rfl
  map_mul' x y := by
    change isoTwoUnit ^ (x.toAdd + y.toAdd).val = isoTwoUnit ^ x.toAdd.val * isoTwoUnit ^ y.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    have period := pow_mod_orderOf isoTwoUnit (x.toAdd.val + y.toAdd.val)
    rw [isoTwoOrderFour] at period
    exact period

noncomputable def isomorphismsOpeningPowersOfTwo :
    Multiplicative (ZMod 4) ≃* (ZMod 5)ˣ := by
  refine MulEquiv.ofBijective isoModFourToFiveHom ⟨?_, ?_⟩
  · intro x y h
    exact (by decide : ∀ a b : ZMod 4, isoModFourLabel a = isoModFourLabel b → a = b)
      x.toAdd y.toAdd h
  · intro u
    have e : ∀ y : ZMod 5, y ≠ 0 → ∃ x : ZMod 4, (isoModFourLabel x : ZMod 5) = y := by decide
    obtain ⟨x, ex⟩ := e u.val u.ne_zero
    exact ⟨Multiplicative.ofAdd x, Units.ext ex⟩

private def isoOpeningAddTable : Fin 4 → Fin 4 → ZMod 4 :=
  ![![0,1,2,3], ![1,2,3,0], ![2,3,0,1], ![3,0,1,2]]
private def isoOpeningMulTable : Fin 4 → Fin 4 → ZMod 5 :=
  ![![1,2,4,3], ![2,4,3,1], ![4,3,1,2], ![3,1,2,4]]

theorem isomorphismsOpeningResidueTables :
    (isoModFourLabel 0 : ZMod 5) = 1 ∧ (isoModFourLabel 1 : ZMod 5) = 2 ∧
    (isoModFourLabel 2 : ZMod 5) = 4 ∧ (isoModFourLabel 3 : ZMod 5) = 3 ∧
    (∀ i j : Fin 4, (i.val : ZMod 4) + (j.val : ZMod 4) = isoOpeningAddTable i j) ∧
    (∀ i j : Fin 4, (isoModFourLabel (i.val : ZMod 4) : ZMod 5) * (isoModFourLabel (j.val : ZMod 4) : ZMod 5)
      = isoOpeningMulTable i j) ∧
    (∀ i j : Fin 4, (isoModFourLabel (isoOpeningAddTable i j) : ZMod 5) = isoOpeningMulTable i j) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end ModFive

end

section

open Finset Subgroup

private abbrev IsoC4 := Multiplicative (ZMod 4)
private abbrev IsoC6 := Multiplicative (ZMod 6)
private abbrev IsoV4 := Multiplicative (ZMod 2 × ZMod 2)
private abbrev IsoD4 := DihedralGroup 4
private abbrev IsoQ8Inv := QuaternionGroup 2
private abbrev IsoS3Inv := Equiv.Perm (Fin 3)

private def isoInvolutions (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Finset G :=
  univ.filter (fun x => x ≠ 1 ∧ x ^ 2 = 1)

private theorem isoInvolutionsOrder {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) :
    x ∈ isoInvolutions G ↔ orderOf x = 2 := by
  simp only [isoInvolutions, mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => orderOf_eq_prime (p := 2) h.2 h.1
  · intro h
    exact ⟨fun e => by simp [e] at h,
      orderOf_dvd_iff_pow_eq_one.mp (h.symm ▸ dvd_rfl)⟩

private theorem isoInvolutionCountPreserved {G K : Type*}
    [Group G] [Group K] [Fintype G] [Fintype K] [DecidableEq G] [DecidableEq K] (e : G ≃* K) :
    (isoInvolutions G).card = (isoInvolutions K).card := by
  have preserve (x : G) : e x ∈ isoInvolutions K ↔ x ∈ isoInvolutions G := by
    rw [isoInvolutionsOrder, isoInvolutionsOrder]
    have eq : orderOf (e x) = orderOf x := orderOf_injective e.toMonoidHom e.injective x
    rw [eq]
  apply Finset.card_bij (fun x _ => e x)
  · intro x hx
    exact (preserve x).mpr hx
  · intro x _ y _ eq
    exact e.injective eq
  · intro y hy
    refine ⟨e.symm y, (preserve _).mp ((e.apply_symm_apply y).symm ▸ hy), e.apply_symm_apply y⟩

private def isoInvR : IsoD4 := DihedralGroup.r 1
private def isoInvS : IsoD4 := DihedralGroup.sr 0
private def isoInvZ : IsoQ8Inv := QuaternionGroup.a 2
private def isoInvI : IsoQ8Inv := QuaternionGroup.a 1
private def isoInvJ : IsoQ8Inv := QuaternionGroup.xa 0

theorem isomorphismsInvolutionWitnessTables :
    isoInvolutions IsoC4 = {Multiplicative.ofAdd 2} ∧ (isoInvolutions IsoC4).card = 1 ∧
    isoInvolutions IsoV4 = {Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1),
      Multiplicative.ofAdd (1, 1)} ∧ (isoInvolutions IsoV4).card = 3 ∧
    isoInvolutions IsoD4 = {isoInvR ^ 2, isoInvS, isoInvR * isoInvS, isoInvR ^ 2 * isoInvS,
      isoInvR ^ 3 * isoInvS} ∧ (isoInvolutions IsoD4).card = 5 ∧
    isoInvolutions IsoQ8Inv = {isoInvZ} ∧ (isoInvolutions IsoQ8Inv).card = 1 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem isomorphismsFiniteGroupsApartByInvolutions :
    Nat.card IsoC4 = 4 ∧ Nat.card IsoV4 = 4 ∧ ¬ Nonempty (IsoC4 ≃* IsoV4) ∧
    Nat.card IsoD4 = 8 ∧ Nat.card IsoQ8Inv = 8 ∧ ¬ Nonempty (IsoD4 ≃* IsoQ8Inv) := by
  refine ⟨Nat.card_eq_fintype_card.trans (by decide), Nat.card_eq_fintype_card.trans (by decide), ?_,
    Nat.card_eq_fintype_card.trans (by decide), Nat.card_eq_fintype_card.trans (by decide), ?_⟩
  · rintro ⟨e⟩
    exact (by decide : (isoInvolutions IsoC4).card ≠ (isoInvolutions IsoV4).card) (isoInvolutionCountPreserved e)
  · rintro ⟨e⟩
    exact (by decide : (isoInvolutions IsoD4).card ≠ (isoInvolutions IsoQ8Inv).card) (isoInvolutionCountPreserved e)

private theorem isoCentreCount {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G)
    (test : ∀ x : G, (∀ y : G, y * x = x * y) ↔ x ∈ S) : Nat.card (center G) = S.card := by
  have eq : (center G : Set G) = S := by
    ext x
    exact Subgroup.mem_center_iff.trans (test x)
  change Nat.card ↥(center G : Set G) = _
  rw [eq]
  exact Nat.card_eq_finsetCard S

theorem isomorphismsDihedralQuaternionSameCoarseInvariants :
    ¬ IsMulCommutative IsoD4 ∧ ¬ IsMulCommutative IsoQ8Inv ∧
    Nat.card (center IsoD4) = 2 ∧ Nat.card (center IsoQ8Inv) = 2 := by
  refine ⟨?_, ?_, (isoCentreCount {1, isoInvR ^ 2} (by decide)).trans (by decide),
    (isoCentreCount {1, isoInvZ} (by decide)).trans (by decide)⟩
  · exact fun h => (by decide : isoInvR * isoInvS ≠ isoInvS * isoInvR) (h.is_comm.comm isoInvR isoInvS)
  · exact fun h => (by decide : isoInvI * isoInvJ ≠ isoInvJ * isoInvI) (h.is_comm.comm isoInvI isoInvJ)

theorem isomorphismsC6AndS3DifferByCommutativity :
    Nat.card IsoC6 = 6 ∧ Nat.card IsoS3Inv = 6 ∧ ¬ Nonempty (IsoC6 ≃* IsoS3Inv) := by
  refine ⟨Nat.card_eq_fintype_card.trans (by decide), Nat.card_eq_fintype_card.trans (by decide), ?_⟩
  rintro ⟨e⟩
  let t : IsoS3Inv := Equiv.swap 0 1
  let u : IsoS3Inv := Equiv.swap 0 2
  have comm : t * u = u * t := e.symm.injective (by rw [map_mul, map_mul, mul_comm])
  exact (by decide : t * u ≠ u * t) comm

theorem isomorphismsRationalsNotAddCyclic :
    ¬ IsAddCyclic ℚ := by
  intro cyl
  obtain ⟨q, hq⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp cyl
  have nonzero : q ≠ 0 := by
    intro hz
    have mem : (1 : ℚ) ∈ AddSubgroup.zmultiples q := hq.symm ▸ AddSubgroup.mem_top 1
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp mem
    rw [hz, zsmul_zero] at hk
    exact zero_ne_one hk
  have mem : q / 2 ∈ AddSubgroup.zmultiples q := hq.symm ▸ AddSubgroup.mem_top _
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp mem
  rw [zsmul_eq_mul] at hk
  have prod : (k : ℚ) * q = (1 / 2 : ℚ) * q := hk.trans (by ring)
  have impossible : (2 : ℚ) * k = 1 := by
    have e := (mul_right_cancel₀ nonzero prod : (k : ℚ) = 1 / 2)
    linarith
  have i : (2 : ℤ) * k = 1 := by exact_mod_cast impossible
  omega

theorem isomorphismsIntegersAndRationalsDifferByCyclicity :
    IsAddCyclic ℤ ∧ ¬ IsAddCyclic ℚ ∧ ¬ Nonempty (ℤ ≃+ ℚ) := by
  refine ⟨inferInstance, isomorphismsRationalsNotAddCyclic, ?_⟩
  rintro ⟨e⟩
  exact isomorphismsRationalsNotAddCyclic (e.isAddCyclic.mp inferInstance)

theorem isomorphismsSingletonOrPrimeCardinality {G K : Type*} [Group G] [Group K]
    (n : ℕ) (g : Nat.card G = n) (k : Nat.card K = n) (h : n = 1 ∨ Nat.Prime n) :
    Nonempty (G ≃* K) := by
  rcases h with rfl | prime
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp g).1
    have : Subsingleton K := (Nat.card_eq_one_iff_unique.mp k).1
    exact ⟨MulEquiv.ofBijective (1 : G →* K) ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun y => ⟨1, Subsingleton.elim _ y⟩⟩⟩
  · let : Fact n.Prime := ⟨prime⟩
    exact ⟨mulEquivOfPrimeCardEq g k⟩

theorem isomorphismsNoSameOrderCounterexampleBelowFour {G K : Type*}
    [Group G] [Group K] [Finite G] (small : Nat.card G < 4) (same : Nat.card G = Nat.card K) :
    Nonempty (G ≃* K) := by
  have pos : 0 < Nat.card G := Nat.card_pos
  have h : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
  apply isomorphismsSingletonOrPrimeCardinality (Nat.card G) rfl same.symm
  rcases h with e | e | e <;> rw [e] <;> decide

end

section

open Subgroup QuaternionGroup

variable {G : Type*} [Group G]

private theorem isoQ8Period (a : G) (ha : a ^ 4 = 1) (k : ℤ) :
    a ^ (k % 4) = a ^ k := by
  have ha' : a ^ (4 : ℤ) = 1 := by rw [zpow_ofNat, ha]
  conv_rhs => rw [← Int.mul_ediv_add_emod k 4]
  rw [zpow_add, zpow_mul, ha', one_zpow, one_mul]

private def isoQ8Powers (a : G) (k : ZMod 4) : G := a ^ k.val

private theorem isoQ8PowersInt (a : G) (ha : a ^ 4 = 1) (k : ℤ) :
    isoQ8Powers a (k : ZMod 4) = a ^ k := by
  rw [isoQ8Powers, ← zpow_natCast, ZMod.val_intCast]
  exact isoQ8Period a ha k

private theorem isoQ8PowersAdd (a : G) (ha : a ^ 4 = 1) (j k : ZMod 4) :
    isoQ8Powers a (j + k) = isoQ8Powers a j * isoQ8Powers a k := by
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective j
  obtain ⟨l, rfl⟩ := ZMod.intCast_surjective k
  rw [← Int.cast_add, isoQ8PowersInt _ ha, isoQ8PowersInt _ ha, isoQ8PowersInt _ ha, zpow_add]

private theorem isoQ8MovePowers (a b : G) (invert : b * a * b⁻¹ = a⁻¹) (k : ℤ) :
    b * a ^ k = a ^ (-k) * b := by
  have conjugate : b * a ^ k * b⁻¹ = (b * a * b⁻¹) ^ k :=
    map_zpow (MulAut.conj b) a k
  calc
    b * a ^ k = (b * a ^ k * b⁻¹) * b := by group
    _ = a ^ (-k) * b := by rw [conjugate, invert, inv_zpow']

theorem isomorphismsQuaternionNormalForms (a b : G) (ha : a ^ 4 = 1)
    (hb : b ^ 2 = a ^ 2) (invert : b * a * b⁻¹ = a⁻¹)
    (gen : closure ({a, b} : Set G) = ⊤) (x : G) :
    ∃ k : ZMod 4, x = isoQ8Powers a k ∨ x = isoQ8Powers a k * b := by
  let P (x : G) := ∃ k : ℤ, x = a ^ k ∨ x = a ^ k * b
  have pa (x : G) (hx : P x) : P (x * a) := by
    obtain ⟨k, rfl | rfl⟩ := hx
    · exact ⟨k + 1, Or.inl (by rw [zpow_add, zpow_one])⟩
    · refine ⟨k + (-1), Or.inr ?_⟩
      have ba : b * a = a ^ (-1 : ℤ) * b := by
        simpa only [zpow_one] using isoQ8MovePowers a b invert 1
      rw [mul_assoc, ba, ← mul_assoc, ← zpow_add]
  have pb (x : G) (hx : P x) : P (x * b) := by
    obtain ⟨k, rfl | rfl⟩ := hx
    · exact ⟨k, Or.inr rfl⟩
    · exact ⟨k + 2, Or.inl (by rw [mul_assoc, ← pow_two, hb, zpow_add, zpow_ofNat])⟩
  have ainv : a⁻¹ = a ^ 3 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ' a 3, ha])
  have bfour : b ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hb, ← pow_mul, ha]
  have binv : b⁻¹ = b ^ 3 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ' b 3, bfour])
  have each (z : G) (hz : z ∈ closure ({a, b} : Set G)) : P z := by
    induction hz using Subgroup.closure_induction_right with
    | one => exact ⟨0, Or.inl (by rw [zpow_zero])⟩
    | mul_right y hy z hz ih =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact pa y ih
      · exact pb y ih
    | mul_inv_cancel y hy z hz ih =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      have triple (t : G) : y * t ^ 3 = y * t * t * t := by
        rw [pow_succ t 2, pow_two]
        group
      rcases hz with hz | hz
      · rw [hz, ainv, triple]
        exact pa _ (pa _ (pa _ ih))
      · rw [hz, binv, triple]
        exact pb _ (pb _ (pb _ ih))
  obtain ⟨k, h | h⟩ := each x (gen.symm ▸ Subgroup.mem_top x)
  · exact ⟨(k : ZMod 4), Or.inl (h.trans (isoQ8PowersInt a ha k).symm)⟩
  · exact ⟨(k : ZMod 4), Or.inr (by rwa [isoQ8PowersInt a ha])⟩

theorem isomorphismsQuaternionForcedProducts (a b : G) (hb : b ^ 2 = a ^ 2)
    (invert : b * a * b⁻¹ = a⁻¹) (i k : ℤ) :
    (a ^ i * a ^ k = a ^ (i + k)) ∧
    (a ^ i * (a ^ k * b) = a ^ (i + k) * b) ∧
    ((a ^ i * b) * a ^ k = a ^ (i - k) * b) ∧
    ((a ^ i * b) * (a ^ k * b) = a ^ (i - k + 2)) := by
  have third : (a ^ i * b) * a ^ k = a ^ (i - k) * b := by
    rw [mul_assoc, isoQ8MovePowers _ _ invert, ← mul_assoc, ← zpow_add, sub_eq_add_neg]
  refine ⟨(zpow_add _ _ _).symm, ?_, third, ?_⟩
  · rw [← mul_assoc, ← zpow_add]
  · calc
      (a ^ i * b) * (a ^ k * b) = (a ^ i * b * a ^ k) * b := by group
      _ = (a ^ (i - k) * b) * b := by rw [third]
      _ = a ^ (i - k + 2) := by rw [mul_assoc, ← pow_two, hb, zpow_add, zpow_ofNat]

noncomputable def isomorphismsQuaternionFromConditions [Finite G] (a b : G)
    (size : Nat.card G = 8) (ha : a ^ 4 = 1) (hb : b ^ 2 = a ^ 2)
    (invert : b * a * b⁻¹ = a⁻¹) (gen : closure ({a, b} : Set G) = ⊤) :
    QuaternionGroup 2 ≃* G := by
  let p := isoQ8Powers a
  have add (i j : ZMod 4) : p (i + j) = p i * p j := isoQ8PowersAdd a ha i j
  have bdouble : p 2 = b * b := by
    change a ^ 2 = b * b
    rw [← pow_two, hb]
  have move (k : ZMod 4) : b * p k = p (-k) * b := by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
    change b * isoQ8Powers a (k : ZMod 4) = isoQ8Powers a (- (k : ZMod 4)) * b
    rw [← Int.cast_neg, isoQ8PowersInt _ ha, isoQ8PowersInt _ ha]
    exact isoQ8MovePowers a b invert k
  have reverseMove (k : ZMod 4) : p k * b = b * p (-k) := by
    rw [move, neg_neg]
  let f : QuaternionGroup 2 →* G :=
    { toFun := fun
        | .a i => p i
        | .xa i => b * p i
      map_one' := pow_zero a
      map_mul' := fun x y => by
        cases x with
        | a i =>
          cases y with
          | a j =>
            change p (i + j) = p i * p j
            exact add i j
          | xa j =>
            change b * p (j - i) = p i * (b * p j)
            calc
              b * p (j - i) = b * p (-i + j) := congrArg (fun z : ZMod 4 => b * p z) (by rw [sub_eq_add_neg, add_comm])
              _ = b * (p (-i) * p j) := by rw [add]
              _ = (b * p (-i)) * p j := by group
              _ = (p i * b) * p j := by rw [← reverseMove i]
              _ = p i * (b * p j) := by group
        | xa i =>
          cases y with
          | a j =>
            change b * p (i + j) = b * p i * p j
            rw [add, mul_assoc]
          | xa j =>
            change p (2 + j - i) = (b * p i) * (b * p j)
            calc
              p (2 + j - i) = p (-i + 2 + j) := congrArg p (by abel)
              _ = p (-i) * p 2 * p j := by rw [add, add]
              _ = p (-i) * (b * b) * p j := by rw [bdouble]
              _ = (p (-i) * b) * (b * p j) := by group
              _ = (b * p i) * (b * p j) := by rw [move i] }
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨k, e | e⟩ := isomorphismsQuaternionNormalForms a b ha hb invert gen x
    · exact ⟨QuaternionGroup.a k, e.symm⟩
    · exact ⟨QuaternionGroup.xa (-k), (reverseMove k).symm.trans e.symm⟩
  let eg := Finite.equivFinOfCardEq (α := G) size
  have qsize : Nat.card (QuaternionGroup 2) = 8 := Nat.card_eq_fintype_card.trans (by decide)
  let eq := Finite.equivFinOfCardEq (α := QuaternionGroup 2) qsize
  exact MulEquiv.ofBijective f ⟨(Finite.injective_iff_surjective_of_equiv (eq.trans eg.symm)).mpr onto, onto⟩

private abbrev IsoQ8 := QuaternionGroup 2
private def isoQi : IsoQ8 := QuaternionGroup.a 1
private def isoQj : IsoQ8 := QuaternionGroup.xa 0

theorem isomorphismsQuaternionNamedGenerators :
    isoQi ^ 4 = 1 ∧ isoQj ^ 2 = isoQi ^ 2 ∧ isoQj * isoQi * isoQj⁻¹ = isoQi⁻¹ ∧
    closure ({isoQi, isoQj} : Set IsoQ8) = ⊤ := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  let L := closure ({isoQi, isoQj} : Set IsoQ8)
  have i : isoQi ∈ L := subset_closure (by simp)
  have j : isoQj ∈ L := subset_closure (by simp)
  have forms : ∀ x : IsoQ8, ∃ k : Fin 4, x = isoQi ^ k.val ∨ x = isoQi ^ k.val * isoQj := by decide
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨k, rfl | rfl⟩ := forms x
  · exact L.pow_mem i _
  · exact L.mul_mem (L.pow_mem i _) j

private def isoQuaternionPowerLabels : (ZMod 4 × Bool) ≃ IsoQ8 where
  toFun x := if x.2 then QuaternionGroup.xa (-x.1) else QuaternionGroup.a (x.1)
  invFun x := match x with | .a i => (i, false) | .xa i => (-i, true)
  left_inv x := by rcases x with ⟨i, flag⟩; cases flag <;> simp
  right_inv x := by cases x <;> simp

theorem isomorphismsQuaternionEightNormalFormsDistinct [Finite G] (a b : G)
    (size : Nat.card G = 8) (ha : a ^ 4 = 1) (hb : b ^ 2 = a ^ 2)
    (invert : b * a * b⁻¹ = a⁻¹) (gen : closure ({a, b} : Set G) = ⊤) :
    Function.Bijective (fun x : ZMod 4 × Bool =>
      if x.2 then isoQ8Powers a x.1 * b else isoQ8Powers a x.1) := by
  let e := isomorphismsQuaternionFromConditions a b size ha hb invert gen
  have action (x : ZMod 4 × Bool) :
      e (isoQuaternionPowerLabels x) = if x.2 then isoQ8Powers a x.1 * b else isoQ8Powers a x.1 := by
    rcases x with ⟨i, flag⟩
    cases flag
    · rfl
    · change b * isoQ8Powers a (-i) = isoQ8Powers a i * b
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
      rw [← Int.cast_neg, isoQ8PowersInt _ ha, isoQ8PowersInt _ ha]
      simpa only [neg_neg] using isoQ8MovePowers a b invert (-k)
  have f : (fun x : ZMod 4 × Bool => if x.2 then isoQ8Powers a x.1 * b else isoQ8Powers a x.1) =
      fun x => e (isoQuaternionPowerLabels x) := funext fun x => (action x).symm
  rw [f]
  exact e.bijective.comp isoQuaternionPowerLabels.bijective

private abbrev IsoC2Q := Multiplicative (ZMod 2)
private def isoQc : IsoC2Q := Multiplicative.ofAdd 1

theorem isomorphismsQuaternionRequiresOrderEight :
    isoQc ^ 4 = 1 ∧ isoQc ^ 2 = isoQc ^ 2 ∧ isoQc * isoQc * isoQc⁻¹ = isoQc⁻¹ ∧
    Subgroup.closure ({isoQc, isoQc} : Set IsoC2Q) = ⊤ ∧ ¬ Nonempty (IsoC2Q ≃* IsoQ8) := by
  refine ⟨by decide, rfl, by decide, ?_, ?_⟩
  · apply eq_top_iff.mpr
    intro x _
    have choices : ∀ x : IsoC2Q, x = 1 ∨ x = isoQc := by decide
    rcases choices x with rfl | rfl
    · exact (Subgroup.closure ({isoQc, isoQc} : Set IsoC2Q)).one_mem
    · exact subset_closure (by simp)
  · rintro ⟨e⟩
    have size := Nat.card_congr e.toEquiv
    have two : Nat.card IsoC2Q = 2 := Nat.card_eq_fintype_card.trans (by decide)
    have eight : Nat.card IsoQ8 = 8 := Nat.card_eq_fintype_card.trans (by decide)
    omega

end

section

open Finset Subgroup

private abbrev IsoS3Embed := Equiv.Perm (Fin 3)
private abbrev IsoS4Embed := Equiv.Perm (Fin 4)
private abbrev IsoC2Embed := Multiplicative (ZMod 2)
private def isoTransposition : IsoS3Embed := Equiv.swap 0 1
private def isoAwayTransposition : IsoS3Embed := Equiv.swap 0 2

private def isoDouble : ℤ →+ ℤ where
  toFun n := 2 * n
  map_zero' := by simp
  map_add' x y := by ring

noncomputable def isomorphismsIntegersToProperEvenImage :
    ℤ ≃+ AddSubgroup.zmultiples (2 : ℤ) := by
  let f := isoDouble.codRestrict (AddSubgroup.zmultiples (2 : ℤ))
    (fun n => Int.mem_zmultiples_iff.mpr ⟨n, rfl⟩)
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b eq
    have h := congrArg Subtype.val eq
    change 2 * a = 2 * b at h
    omega
  · intro e
    obtain ⟨k, hk⟩ := Int.mem_zmultiples_iff.mp e.property
    exact ⟨k, Subtype.ext hk.symm⟩

theorem isomorphismsEvenImageProperAndFiniteContrast :
    AddSubgroup.zmultiples (2 : ℤ) ≠ ⊤ ∧
    ∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G), H ≠ ⊤ → ¬ Nonempty (G ≃* H) := by
  refine ⟨?_, ?_⟩
  · intro eq
    have h : (1 : ℤ) ∈ AddSubgroup.zmultiples 2 := eq.symm ▸ AddSubgroup.mem_top 1
    exact (by decide : ¬ (2 : ℤ) ∣ 1) (Int.mem_zmultiples_iff.mp h)
  · intro G inst1 inst2 H proper
    rintro ⟨e⟩
    have smaller : Nat.card H < Nat.card (⊤ : Subgroup G) :=
      Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr proper)
    rw [Subgroup.card_top] at smaller
    have same := Nat.card_congr e.toEquiv
    omega

private def isoC2ToS3 (x : IsoC2Embed) : IsoS3Embed := if x = 1 then 1 else isoTransposition
private def isoC2EmbedHom : IsoC2Embed →* IsoS3Embed where
  toFun := isoC2ToS3
  map_one' := by decide
  map_mul' x y :=
    (by decide : ∀ a b, isoC2ToS3 (a * b) = isoC2ToS3 a * isoC2ToS3 b) x y

theorem isomorphismsC2Embedding :
    Function.Injective isoC2EmbedHom ∧
    (isoC2EmbedHom.range : Set IsoS3Embed) = ({1, isoTransposition} : Set IsoS3Embed) ∧
    isoC2EmbedHom (Multiplicative.ofAdd 1) = isoTransposition := by
  refine ⟨?_, ?_, by decide⟩
  · intro x y eq
    exact (by decide : ∀ a b, isoC2ToS3 a = isoC2ToS3 b → a = b) x y eq
  · ext x
    change (∃ y, isoC2ToS3 y = x) ↔ x ∈ ({1, isoTransposition} : Set IsoS3Embed)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x, (∃ y, isoC2ToS3 y = x) ↔ x = 1 ∨ x = isoTransposition) x

noncomputable def isomorphismsC2OntoEmbeddedImage : IsoC2Embed ≃* isoC2EmbedHom.range :=
  MulEquiv.ofBijective isoC2EmbedHom.rangeRestrict
    ⟨fun _ _ h => isomorphismsC2Embedding.1 (congrArg Subtype.val h), isoC2EmbedHom.rangeRestrict_surjective⟩

private def isoS3Extend (σ : IsoS3Embed) : IsoS4Embed where
  toFun := Fin.lastCases (Fin.last 3) (fun i => (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last 3) (fun i => (σ.symm i).castSucc)
  left_inv x := by induction x using Fin.lastCases <;> first | rfl | simp
  right_inv x := by induction x using Fin.lastCases <;> first | rfl | simp

private def isoS3EmbedHom : IsoS3Embed →* IsoS4Embed where
  toFun := isoS3Extend
  map_one' := by
    ext i
    induction i using Fin.lastCases <;> first | rfl | simp [isoS3Extend]
  map_mul' x y := by
    ext i
    induction i using Fin.lastCases <;> first | rfl | simp [isoS3Extend, Equiv.Perm.mul_apply]

set_option maxHeartbeats 1500000 in
theorem isomorphismsFixFourthEmbedding :
    Function.Injective isoS3EmbedHom ∧
    (∀ σ : IsoS3Embed, isoS3EmbedHom σ 3 = 3 ∧ ∀ i : Fin 3, isoS3EmbedHom σ i.castSucc = (σ i).castSucc) ∧
    (isoS3EmbedHom.range : Set IsoS4Embed) = {σ | σ 3 = 3} ∧
    Nat.card isoS3EmbedHom.range = 6 := by
  have inj : Function.Injective isoS3EmbedHom := fun x y eq =>
    (by decide : ∀ a b, isoS3Extend a = isoS3Extend b → a = b) x y eq
  have equiv := Equiv.ofBijective isoS3EmbedHom.rangeRestrict
    ⟨fun _ _ h => inj (congrArg Subtype.val h), isoS3EmbedHom.rangeRestrict_surjective⟩
  refine ⟨inj, ?_, ?_, (Nat.card_congr equiv).symm.trans (Nat.card_eq_fintype_card.trans (by decide))⟩
  · intro σ
    refine ⟨?_, fun i => ?_⟩
    · exact rfl
    · change isoS3Extend σ i.castSucc = (σ i).castSucc
      simp [isoS3Extend]
  · ext x
    change (∃ y, isoS3Extend y = x) ↔ x 3 = 3
    exact (by decide : ∀ x, (∃ y, isoS3Extend y = x) ↔ x 3 = 3) x

noncomputable def isomorphismsS3OntoFixFourthSubgroup : IsoS3Embed ≃* isoS3EmbedHom.range :=
  MulEquiv.ofBijective isoS3EmbedHom.rangeRestrict
    ⟨fun _ _ h => isomorphismsFixFourthEmbedding.1 (congrArg Subtype.val h), isoS3EmbedHom.rangeRestrict_surjective⟩

theorem isomorphismsInclusionNeedNotCarryCentre :
    center isoC2EmbedHom.range = ⊤ ∧
    isoTransposition ∈ isoC2EmbedHom.range ∧
    isoAwayTransposition ∉ isoC2EmbedHom.range ∧
    isoTransposition * isoAwayTransposition ≠ isoAwayTransposition * isoTransposition ∧
    ¬ (center isoC2EmbedHom.range).map isoC2EmbedHom.range.subtype ≤ center IsoS3Embed := by
  have tMem : isoTransposition ∈ isoC2EmbedHom.range :=
    ⟨Multiplicative.ofAdd 1, by decide⟩
  have centre : center isoC2EmbedHom.range = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply Subtype.ext
    have mem (z : isoC2EmbedHom.range) : z.val = 1 ∨ z.val = isoTransposition := by
      have h := z.property
      change z.val ∈ (isoC2EmbedHom.range : Set IsoS3Embed) at h
      rw [isomorphismsC2Embedding.2.1] at h
      simpa using h
    rcases mem x with a | a <;> rcases mem y with b | b <;> change y.val * x.val = x.val * y.val <;> rw [a, b] <;> simp only [one_mul, mul_one]
  have no : isoTransposition * isoAwayTransposition ≠ isoAwayTransposition * isoTransposition := by decide
  refine ⟨centre, tMem, ?_, no, ?_⟩
  · change isoAwayTransposition ∉ (isoC2EmbedHom.range : Set IsoS3Embed)
    rw [isomorphismsC2Embedding.2.1]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  · intro inc
    have tC : (⟨isoTransposition, tMem⟩ : isoC2EmbedHom.range) ∈ center isoC2EmbedHom.range := by
      rw [centre]
      trivial
    exact no ((Subgroup.mem_center_iff.mp (inc ⟨_, tC, rfl⟩) isoAwayTransposition).symm)

private def isoC4Swap : Equiv.Perm (ZMod 4) := Equiv.swap 1 2

private def isoC4IdentityFixers : Finset (Equiv.Perm (ZMod 4)) := univ.filter (fun f => f 0 = 0)
private def isoC4IdentityFixersAdditive : Finset (Equiv.Perm (ZMod 4)) :=
  isoC4IdentityFixers.filter (fun f => ∀ x y, f (x + y) = f x + f y)

theorem isomorphismsC4BijectionNotHom :
    isoC4Swap 0 = 0 ∧ isoC4Swap (1 + 1) = 1 ∧ isoC4Swap 1 + isoC4Swap 1 = 0 ∧
    isoC4IdentityFixers.card = 6 ∧ isoC4IdentityFixersAdditive = {1, Equiv.swap 1 3} ∧
    isoC4IdentityFixersAdditive.card = 2 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem isomorphismsMonotoneBijectionNotOrderIso :
    (∀ x y : Fin 2, x = y → x ≤ y) ∧ Function.Bijective (id : Fin 2 → Fin 2) ∧
    ¬ (∀ x y : Fin 2, x ≤ y → x = y) := by
  refine ⟨fun _ _ h => le_of_eq h, Function.bijective_id, ?_⟩
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (h 0 1 (by decide))

end

section

private def IsoInterval : Type := Set.Ico (0 : ℝ) 1
private abbrev isoIntegerLattice := AddSubgroup.zmultiples (1 : ℝ)
private abbrev IsoRealQuotient := ℝ ⧸ isoIntegerLattice

private theorem isoIntegerLatticeMem (x : ℝ) :
    x ∈ isoIntegerLattice ↔ ∃ z : ℤ, x = (z : ℝ) := by
  rw [AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, mul_one]
  exact ⟨fun ⟨z, h⟩ => ⟨z, h.symm⟩, fun ⟨z, h⟩ => ⟨z, h.symm⟩⟩

private theorem isoCircleClassEqFract (x y : ℝ) :
    (x : IsoRealQuotient) = (y : IsoRealQuotient) ↔ Int.fract x = Int.fract y :=
  QuotientAddGroup.eq_iff_sub_mem.trans ((isoIntegerLatticeMem _).trans Int.fract_eq_fract.symm)

theorem isomorphismsIntervalRepresentativeUnique (x : ℝ) :
    ∃! y : ℝ, y ∈ Set.Ico (0 : ℝ) 1 ∧ (y : IsoRealQuotient) = x := by
  have fx : ((Int.fract x : ℝ) : IsoRealQuotient) = x :=
    (isoCircleClassEqFract _ _).mpr (Int.fract_fract _)
  refine ⟨Int.fract x, ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fx⟩, ?_⟩
  intro y ⟨hy, h⟩
  have same := h.trans fx.symm
  obtain ⟨z, hz⟩ := (isoIntegerLatticeMem _).mp (QuotientAddGroup.eq_iff_sub_mem.mp same)
  have low : (-1 : ℝ) < (z : ℝ) := by linarith [hy.1, Int.fract_lt_one x]
  have high : (z : ℝ) < 1 := by linarith [hy.2, Int.fract_nonneg x]
  have lo : (-1 : ℤ) < z := by exact_mod_cast low
  have hi : z < 1 := by exact_mod_cast high
  have zz : z = 0 := by omega
  rw [zz, Int.cast_zero] at hz
  exact sub_eq_zero.mp hz

private noncomputable def isoIntervalBeta : IsoInterval ≃ IsoRealQuotient where
  toFun x := ((x.val : ℝ) : IsoRealQuotient)
  invFun := Quotient.lift (fun x : ℝ => (⟨Int.fract x, Int.fract_nonneg _, Int.fract_lt_one _⟩ : IsoInterval))
    (fun x y h => Subtype.ext ((isoCircleClassEqFract x y).mp (Quotient.sound h)))
  left_inv x := Subtype.ext (Int.fract_eq_self.mpr x.property)
  right_inv x := by
    induction x using Quotient.inductionOn'
    exact (isoCircleClassEqFract _ _).mpr (Int.fract_fract _)

private noncomputable instance : AddCommGroup IsoInterval := isoIntervalBeta.addCommGroup

noncomputable def isomorphismsIntervalModuloOne : IsoInterval ≃+ IsoRealQuotient where
  toEquiv := isoIntervalBeta
  map_add' x y := by
    change isoIntervalBeta (isoIntervalBeta.symm (isoIntervalBeta x + isoIntervalBeta y)) = _
    exact isoIntervalBeta.apply_symm_apply _

theorem isomorphismsIntervalCarriedOperation (x y : IsoInterval) :
    (x + y).val = if x.val + y.val < 1 then x.val + y.val else x.val + y.val - 1 := by
  change Int.fract (x.val + y.val) = _
  rw [← Int.fract_eq_self.mpr x.property, ← Int.fract_eq_self.mpr y.property]
  simp only [Int.fract_fract_add_fract]
  split_ifs with h
  · exact Int.fract_add_eq_add_iff.mpr h
  · exact Int.fract_add_eq_add_sub_one_iff.mpr (le_of_not_gt h)

private noncomputable def isoINum (a : ℝ) (h : 0 ≤ a ∧ a < 1) : IsoInterval := ⟨a, h⟩

theorem isomorphismsIntervalNamedCalculations :
    (0 : IsoInterval).val = 0 ∧
    ((isoINum (7 / 10) (by norm_num)) + isoINum (6 / 10) (by norm_num)).val = 3 / 10 ∧
    (∀ x : IsoInterval, x ≠ 0 → (-x).val = 1 - x.val) ∧
    ∀ x : IsoInterval, addOrderOf x = 2 ↔ x.val = 1 / 2 := by
  have z : (0 : IsoInterval).val = 0 := by
    change Int.fract (0 : ℝ) = 0
    exact Int.fract_zero
  have nx (x : IsoInterval) (h : x ≠ 0) : 0 < x.val := by
    refine lt_of_le_of_ne x.property.1 ?_
    intro e
    exact h (Subtype.ext (e.symm.trans z.symm))
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [isomorphismsIntervalCarriedOperation]
    change (if (7 / 10 : ℝ) + 6 / 10 < 1 then 7 / 10 + 6 / 10 else 7 / 10 + 6 / 10 - 1) = _
    norm_num
  · intro x h
    change Int.fract (-x.val) = 1 - x.val
    have low : 0 ≤ 1 - x.val := by linarith [x.property.2]
    have high : 1 - x.val < 1 := by linarith [nx x h]
    have eq : Int.fract (-x.val) = Int.fract (1 - x.val) :=
      Int.fract_eq_fract.mpr ⟨-1, by push_cast; ring⟩
    exact eq.trans (Int.fract_eq_self.mpr ⟨low, high⟩)
  · intro x
    have square : (2 : ℕ) • x = 0 ↔
        (if x.val + x.val < 1 then x.val + x.val else x.val + x.val - 1) = 0 := by
      rw [two_nsmul]
      exact ⟨fun e => (isomorphismsIntervalCarriedOperation x x).symm.trans
        ((congrArg (fun y : IsoInterval => y.val) e).trans z),
        fun e => Subtype.ext ((isomorphismsIntervalCarriedOperation x x).trans (e.trans z.symm))⟩
    constructor
    · intro o
      have n : x ≠ 0 := fun h => by simp [h] at o
      have two := (square.mp (addOrderOf_dvd_iff_nsmul_eq_zero.mp (o.symm ▸ dvd_rfl)))
      split_ifs at two
      · linarith [nx x n]
      · linarith
    · intro h
      have n : x ≠ 0 := by
        intro e
        have xs := congrArg (fun y : IsoInterval => y.val) e
        linarith
      refine addOrderOf_eq_prime (p := 2) (square.mpr ?_) n
      rw [h]
      norm_num

end

section

open Arche.Lessons.Cosets.QuotientByCentre

-- In the order of the lesson's matrix parameters, these are a, c, b.
theorem isomorphismsUnitriangularPowerFormula {F : Type*} [Field F]
    (x : UnitriangularThree F) (n : ℕ) :
    x ^ n = ⟨(n : F) * x.a,
      (n : F) * x.b + ((n * (n - 1) / 2 : ℕ) : F) * x.a * x.c, (n : F) * x.c⟩ := by
  simp only [← Nat.choose_two_right]
  induction n with
  | zero =>
    rw [pow_zero]
    apply UnitriangularThree.ext <;> change (0 : F) = _ <;> simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.choose_succ_succ n 1, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
    simp only [Nat.cast_add, Nat.cast_zero, zero_add]
    refine UnitriangularThree.ext ?_ ?_ ?_
    · change (n : F) * x.a + x.a = ((n : F) + 1) * x.a
      ring
    · change (n : F) * x.b + (n.choose 2 : F) * x.a * x.c + x.b +
        (n : F) * x.a * x.c = ((n : F) + 1) * x.b + ((n : F) + (n.choose 2 : F)) * x.a * x.c
      ring
    · change (n : F) * x.c + x.c = ((n : F) + 1) * x.c
      ring

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev IsoElementary27 := Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)
private abbrev IsoUpper27 := UnitriangularThree (ZMod 3)

private def iso3Coords : IsoElementary27 ≃ IsoUpper27 where
  toFun x := ⟨x.toAdd.1, x.toAdd.2.2, x.toAdd.2.1⟩
  invFun x := Multiplicative.ofAdd (x.a, x.c, x.b)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem iso3ProfileElementary (x : IsoElementary27) :
    orderOf x = if x = 1 then 1 else 3 := by
  split_ifs with h
  · rw [h, orderOf_one]
  · have pow : ∀ x : IsoElementary27, x ^ 3 = 1 := by decide
    exact orderOf_eq_prime (p := 3) (pow x) h

private theorem iso3ProfileUpper (x : IsoUpper27) :
    orderOf x = if x = 1 then 1 else 3 := by
  split_ifs with h
  · rw [h, orderOf_one]
  · refine orderOf_eq_prime (p := 3) ?_ h
    rw [isomorphismsUnitriangularPowerFormula]
    have three : (↑(3 : ℕ) : ZMod 3) = 0 := by decide
    apply UnitriangularThree.ext
    · change (↑(3 : ℕ) : ZMod 3) * x.a = 0
      rw [three, zero_mul]
    · change (↑(3 : ℕ) : ZMod 3) * x.b + (↑(3 * (3 - 1) / 2 : ℕ) : ZMod 3) * x.a * x.c = 0
      simp only [three, zero_mul, add_zero]
    · change (↑(3 : ℕ) : ZMod 3) * x.c = 0
      rw [three, zero_mul]


theorem isomorphismsSameElementOrdersNotIsomorphic :
    Nat.card IsoElementary27 = 27 ∧ Nat.card IsoUpper27 = 27 ∧
    (∀ n : ℕ, Nat.card {x : IsoElementary27 // orderOf x = n} =
      Nat.card {x : IsoUpper27 // orderOf x = n}) ∧ ¬ Nonempty (IsoElementary27 ≃* IsoUpper27) := by
  have sameOrder (x : IsoElementary27) : orderOf (iso3Coords x) = orderOf x := by
    have sameOne : iso3Coords x = 1 ↔ x = 1 :=
      ⟨fun h => iso3Coords.injective (h.trans (show iso3Coords 1 = 1 from rfl).symm),
        fun h => h ▸ (show iso3Coords 1 = 1 from rfl)⟩
    rw [iso3ProfileUpper, iso3ProfileElementary]
    simp only [sameOne]
  refine ⟨Nat.card_eq_fintype_card.trans (by decide), (UnitriangularThree.cardinalities 3).1, ?_, ?_⟩
  · intro n
    exact Nat.card_congr (iso3Coords.subtypeEquiv (fun x => (by rw [sameOrder x])))
  · rintro ⟨e⟩
    let x : IsoUpper27 := ⟨1, 0, 0⟩
    let y : IsoUpper27 := ⟨0, 0, 1⟩
    have commute : x * y = y * x := e.symm.injective (by rw [map_mul, map_mul, mul_comm])
    have xy : x * y = ⟨1, 1, 1⟩ := by decide
    have yx : y * x = ⟨1, 0, 1⟩ := by decide
    rw [xy, yx] at commute
    exact (by decide : (1 : ZMod 3) ≠ 0) (congrArg UnitriangularThree.b commute)

end

section

private def isoSquareAction (g : DihedralGroup 4) : Equiv.Perm (ZMod 4) :=
  match g with
  | .r k =>
    { toFun := fun x => x + k
      invFun := fun x => x - k
      left_inv := fun x => by ring
      right_inv := fun x => by ring }
  | .sr k =>
    { toFun := fun x => -x - k
      invFun := fun x => -x - k
      left_inv := fun x => by ring
      right_inv := fun x => by ring }

private def isoSquareAdjacent (a b : ZMod 4) : Prop := b = a + 1 ∨ b = a - 1

theorem isomorphismsSquareTranspositionNotSymmetry :
    (∀ g : DihedralGroup 4, ∀ a b, isoSquareAdjacent a b ↔ isoSquareAdjacent (isoSquareAction g a) (isoSquareAction g b)) ∧
    isoSquareAdjacent 1 2 ∧ ¬ isoSquareAdjacent 0 2 ∧
    Equiv.swap (0 : ZMod 4) 1 1 = 0 ∧ Equiv.swap (0 : ZMod 4) 1 2 = 2 ∧
    ∀ g : DihedralGroup 4, isoSquareAction g ≠ Equiv.swap (0 : ZMod 4) 1 := by
  have preserve : ∀ g : DihedralGroup 4, ∀ a b,
      (b = a + 1 ∨ b = a - 1) ↔
      (isoSquareAction g b = isoSquareAction g a + 1 ∨ isoSquareAction g b = isoSquareAction g a - 1) := by decide
  have neighbour : isoSquareAdjacent 1 2 := Or.inl (by decide)
  have opposite : ¬ isoSquareAdjacent 0 2 := (by decide : ¬ ((2 : ZMod 4) = 0 + 1 ∨ (2 : ZMod 4) = 0 - 1))
  have p : ∀ g a b, isoSquareAdjacent a b ↔ isoSquareAdjacent (isoSquareAction g a) (isoSquareAction g b) := preserve
  refine ⟨p, neighbour, opposite, by decide, by decide, ?_⟩
  intro g h
  have same := (p g 1 2).mp neighbour
  rw [h, show Equiv.swap (0 : ZMod 4) 1 1 = 0 by decide, show Equiv.swap (0 : ZMod 4) 1 2 = 2 by decide] at same
  exact opposite same

theorem isomorphismsPolygonOrdersDisagree {n : ℕ} (hn : 4 ≤ n) :
    2 * n < n.factorial ∧
    Nat.card (DihedralGroup n) = 2 * n ∧ Nat.card (Equiv.Perm (Fin n)) = n.factorial ∧
    ¬ Nonempty (DihedralGroup n ≃* Equiv.Perm (Fin n)) := by
  have pos : 0 < n := by omega
  have fact : 6 ≤ (n - 1).factorial := by
    rcases lt_or_eq_of_le (by omega : 3 ≤ n - 1) with hb | hb
    · exact (Nat.factorial_lt_of_lt (by decide : 0 < 3) hb).le
    · rw [← hb]
      decide
  have mul := Nat.mul_lt_mul_of_pos_left (show 2 < (n - 1).factorial by omega) pos
  have factor : n.factorial = n * (n - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [Nat.factorial_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have strict : 2 * n < n.factorial := by rw [factor, mul_comm 2 n]; exact mul
  have sym : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  refine ⟨strict, DihedralGroup.nat_card, sym, ?_⟩
  rintro ⟨e⟩
  have eq := Nat.card_congr e.toEquiv
  rw [DihedralGroup.nat_card, sym] at eq
  omega

end

section

section GeneralIsomorphismExercises

variable {G H : Type*} [Group G] [Group H]

-- x.grp.homs.isomorphisms.02, first way, including the integer exponent sets.
theorem isoEx02SameIntegerReturnExponents (f : G →* H) (injective : Function.Injective f)
    (a : G) : {k : ℤ | a ^ k = 1} = {k : ℤ | f a ^ k = 1} := by
  ext k
  change a ^ k = 1 ↔ f a ^ k = 1
  rw [← map_zpow, ← f.map_one]
  exact ⟨congrArg f, fun h => injective h⟩

theorem isoEx02OrderBySameReturnExponents (f : G →* H) (injective : Function.Injective f)
    (a : G) : orderOf (f a) = orderOf a := by
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  have eq := Set.ext_iff.mp (isoEx02SameIntegerReturnExponents f injective a) (n : ℤ)
  change a ^ (n : ℤ) = 1 ↔ f a ^ (n : ℤ) = 1 at eq
  simpa only [zpow_natCast] using eq.symm

-- Second way, transport through the actual isomorphism to the image and compare powers there.
theorem isoEx02OrderByIsomorphismToImage (f : G →* H) (injective : Function.Injective f)
    (a : G) : orderOf (f a) = orderOf a := by
  let e : G ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun x y h => injective (congrArg Subtype.val h), fun y => by
      obtain ⟨x, h⟩ := y.property
      exact ⟨x, Subtype.ext h⟩⟩
  have transport : orderOf (e a) = orderOf a := e.orderOf_eq a
  have ambient : orderOf (f a) = orderOf (e a) := by
    apply orderOf_eq_orderOf_iff.mpr
    intro n
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  exact ambient.trans transport

-- The surjective reduction maps an infinite-order element to an involution.
theorem isoEx02SurjectiveReduction :
    let f := Int.castAddHom (ZMod 2)
    Function.Surjective f ∧ ¬ IsOfFinAddOrder (1 : ℤ) ∧ addOrderOf (f 1) = 2 := by
  refine ⟨ZMod.intCast_surjective, ?_, ?_⟩
  · intro h
    obtain ⟨n, pos, zero⟩ := h.exists_nsmul_eq_zero
    simp at zero
    omega
  · change addOrderOf (1 : ZMod 2) = 2
    exact ZMod.addOrderOf_one 2

-- x.grp.homs.isomorphisms.03, explicitly compare the images under the injective forward map.
theorem isoEx03InverseMissingStep (f : G ≃* H) (x y : H) :
    f (f.symm x * f.symm y) = x * y ∧
    f (f.symm (x * y)) = x * y ∧ f.symm (x * y) = f.symm x * f.symm y := by
  have left : f (f.symm x * f.symm y) = x * y := by
    rw [map_mul, f.apply_symm_apply, f.apply_symm_apply]
  have right : f (f.symm (x * y)) = x * y := f.apply_symm_apply _
  exact ⟨left, right, f.injective (right.trans left.symm)⟩

def isoEx03InverseConstructed (f : G ≃* H) : H ≃* G where
  toEquiv := f.toEquiv.symm
  map_mul' x y := (isoEx03InverseMissingStep f x y).2.2

end GeneralIsomorphismExercises
section ElementOrderInvariantsExercises

private noncomputable def isoExOrderCount (G : Type*) [Group G] (n : ℕ) :=
  Nat.card {x : G // orderOf x = n}

private theorem isoExOrderCountComputed {G : Type*} [Group G] [Fintype G]
    (o : G → ℕ) (compute : ∀ x : G, orderOf x = o x) (n : ℕ) :
    isoExOrderCount G n = (Finset.univ.filter fun x : G => o x = n).card := by
  exact Nat.subtype_card _ (fun x => by simp [compute x])

private theorem isoExOrderCountPreserved {G H : Type*} [Group G] [Group H] (e : G ≃* H) (n : ℕ) :
    isoExOrderCount G n = isoExOrderCount H n := by
  let d : {x : G // orderOf x = n} ≃ {x : H // orderOf x = n} :=
    { toFun := fun x => ⟨e x.val, (e.orderOf_eq x.val).trans x.property⟩
      invFun := fun y => ⟨e.symm y.val, (e.symm.orderOf_eq y.val).trans y.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  exact Nat.card_congr d

private abbrev IsoExC (n : ℕ) := Multiplicative (ZMod n)
private abbrev IsoExD4 := DihedralGroup 4
private abbrev IsoExQ8 := QuaternionGroup 2
private abbrev IsoExC4C2 := IsoExC 4 × IsoExC 2
private abbrev IsoExC2Cubed := IsoExC 2 × IsoExC 2 × IsoExC 2
private abbrev IsoExKlein := IsoExC 2 × IsoExC 2

private def isoExZModOrder (n : ℕ) (x : IsoExC n) : ℕ := n / n.gcd x.toAdd.val

private theorem isoExZModOrderComputed (n : ℕ) [NeZero n] (x : IsoExC n) :
    orderOf x = isoExZModOrder n x := by
  change addOrderOf x.toAdd = n / n.gcd x.toAdd.val
  conv_lhs => rw [← ZMod.natCast_zmod_val x.toAdd]
  exact ZMod.addOrderOf_coe _ (NeZero.ne n)

private def isoExC4C2Order (x : IsoExC4C2) :=
  Nat.lcm (isoExZModOrder 4 x.1) (isoExZModOrder 2 x.2)
private theorem isoExC4C2OrderComputed (x : IsoExC4C2) : orderOf x = isoExC4C2Order x := by
  rw [Prod.orderOf, isoExZModOrderComputed, isoExZModOrderComputed]
  rfl

private def isoExC2CubeOrder (x : IsoExC2Cubed) := if x = 1 then 1 else 2
private theorem isoExCubeOrderComputed (x : IsoExC2Cubed) : orderOf x = isoExC2CubeOrder x := by
  have square := (by decide : ∀ x : IsoExC2Cubed, x ^ 2 = 1) x
  by_cases id : x = 1
  · simp [isoExC2CubeOrder, id]
  · rw [isoExC2CubeOrder, ite_eq_right id]
    exact orderOf_eq_prime square id

private def isoExD4Order : IsoExD4 → ℕ
  | .r i => 4 / Nat.gcd 4 i.val
  | .sr _ => 2
private theorem isoExD4OrderComputed (x : IsoExD4) : orderOf x = isoExD4Order x := by
  cases x with
  | r i => exact DihedralGroup.orderOf_r i
  | sr i => exact DihedralGroup.orderOf_sr i

private abbrev isoExQ8MinusOne : IsoExQ8 := QuaternionGroup.a 2
private def isoExQ8Order (x : IsoExQ8) := if x = 1 then 1 else if x = isoExQ8MinusOne then 2 else 4

private theorem isoExQ8OrderComputed (x : IsoExQ8) : orderOf x = isoExQ8Order x := by
  have minusNe : isoExQ8MinusOne ≠ 1 := by decide
  have minusSquare : isoExQ8MinusOne ^ 2 = 1 := by decide
  by_cases id : x = 1
  · simp [isoExQ8Order, id]
  · by_cases minus : x = isoExQ8MinusOne
    · rw [isoExQ8Order, ite_eq_right id, ite_eq_left minus, minus]
      exact orderOf_eq_prime minusSquare minusNe
    · have quad : x ^ 2 = isoExQ8MinusOne :=
        (by decide : ∀ x : IsoExQ8, x ≠ 1 → x ≠ isoExQ8MinusOne → x ^ 2 = isoExQ8MinusOne) x id minus
      rw [isoExQ8Order, ite_eq_right id, ite_eq_right minus]
      have h : x ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, quad, minusSquare]
      have div := orderOf_dvd_iff_pow_eq_one.mpr h
      have options : orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 4 :=
        (by decide : ∀ n : Fin 5, n.val ∣ 4 → n.val = 1 ∨ n.val = 2 ∨ n.val = 4)
          ⟨orderOf x, by exact Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) div)⟩ div
      rcases options with one | two | four
      · exact (id (orderOf_eq_one_iff.mp one)).elim
      · exact (minusNe (quad.symm.trans (orderOf_dvd_iff_pow_eq_one.mp two.dvd))).elim
      · exact four

private noncomputable def isoExOrderProfile (G : Type*) [Group G] : List ℕ :=
  [isoExOrderCount G 1, isoExOrderCount G 2, isoExOrderCount G 4, isoExOrderCount G 8]

-- x.grp.homs.isomorphisms.01, each of the five order profiles.
theorem isoEx01OrderProfiles :
    isoExOrderProfile (IsoExC 8) = [1, 1, 2, 4] ∧
    isoExOrderProfile IsoExC4C2 = [1, 3, 4, 0] ∧
    isoExOrderProfile IsoExC2Cubed = [1, 7, 0, 0] ∧
    isoExOrderProfile IsoExD4 = [1, 5, 2, 0] ∧
    isoExOrderProfile IsoExQ8 = [1, 1, 6, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [isoExOrderProfile, isoExOrderCountComputed _ (isoExZModOrderComputed 8)]
    decide
  · simp only [isoExOrderProfile, isoExOrderCountComputed _ isoExC4C2OrderComputed]
    decide
  · simp only [isoExOrderProfile, isoExOrderCountComputed _ isoExCubeOrderComputed]
    decide
  · simp only [isoExOrderProfile, isoExOrderCountComputed _ isoExD4OrderComputed]
    decide
  · simp only [isoExOrderProfile, isoExOrderCountComputed _ isoExQ8OrderComputed]
    decide

private inductive IsoExEightKind
  | cyclic | product | cube | dihedral | quaternion
  deriving DecidableEq, Fintype
private def isoExEight : IsoExEightKind → Type
  | .cyclic => IsoExC 8
  | .product => IsoExC4C2
  | .cube => IsoExC2Cubed
  | .dihedral => IsoExD4
  | .quaternion => IsoExQ8

private instance (i : IsoExEightKind) : Group (isoExEight i) := by
  cases i <;> unfold isoExEight <;> infer_instance

private def isoExEightRows : IsoExEightKind → List ℕ
  | .cyclic => [1, 1, 2, 4]
  | .product => [1, 3, 4, 0]
  | .cube => [1, 7, 0, 0]
  | .dihedral => [1, 5, 2, 0]
  | .quaternion => [1, 1, 6, 0]

private theorem isoExEightRow (i : IsoExEightKind) :
    isoExOrderProfile (isoExEight i) = isoExEightRows i := by
  cases i
  · exact isoEx01OrderProfiles.1
  · exact isoEx01OrderProfiles.2.1
  · exact isoEx01OrderProfiles.2.2.1
  · exact isoEx01OrderProfiles.2.2.2.1
  · exact isoEx01OrderProfiles.2.2.2.2

theorem isoEx01DifferentRowsNoIsomorphism {i j : IsoExEightKind} (different : i ≠ j) :
    ¬ Nonempty (isoExEight i ≃* isoExEight j) := by
  rintro ⟨e⟩
  have same : isoExOrderProfile (isoExEight i) = isoExOrderProfile (isoExEight j) := by
    simp only [isoExOrderProfile, isoExOrderCountPreserved e]
  rw [isoExEightRow, isoExEightRow] at same
  exact different ((by decide : ∀ i j, isoExEightRows i = isoExEightRows j → i = j) i j same)

-- x.grp.homs.isomorphisms.05(a), choose a nonidentity generator by Lagrange.
private theorem isoEx05CyclicFive {G : Type*} [Group G] (size : Nat.card G = 5) : IsCyclic G := by
  let : Finite G := Nat.finite_of_card_ne_zero (size.trans_ne (by decide))
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, nonidentity⟩ := exists_ne (1 : G)
  have dvd := orderOf_dvd_natCard a
  rw [size] at dvd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp dvd with one | five
  · exact (nonidentity (orderOf_eq_one_iff.mp one)).elim
  · exact isCyclic_of_orderOf_eq_card a (five.trans size.symm)

noncomputable def isoEx05GroupsOfFiveIsomorphic {G H : Type*} [Group G] [Group H]
    (gsize : Nat.card G = 5) (hsize : Nat.card H = 5) : G ≃* H := by
  let : IsCyclic G := isoEx05CyclicFive gsize
  let : IsCyclic H := isoEx05CyclicFive hsize
  exact mulEquivOfCyclicCardEq (gsize.trans hsize.symm)

private abbrev IsoExS3 := Equiv.Perm (Fin 3)
private abbrev isoExT12 : IsoExS3 := Equiv.swap 0 1
private abbrev isoExT13 : IsoExS3 := Equiv.swap 0 2
private abbrev isoExT23 : IsoExS3 := Equiv.swap 1 2
private abbrev isoExCycle3 : IsoExS3 := isoExT12 * isoExT23

-- x.grp.homs.isomorphisms.05(b).
theorem isoEx05OrderSixCounterexample :
    Nat.card (IsoExC 6) = 6 ∧ Nat.card IsoExS3 = 6 ∧
    isoExT12 * isoExT13 = isoExCycle3⁻¹ ∧ isoExT13 * isoExT12 = isoExCycle3 ∧
    ¬ Nonempty (IsoExC 6 ≃* IsoExS3) := by
  refine ⟨Nat.card_zmod 6, by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide,
    by decide, by decide, ?_⟩
  rintro ⟨e⟩
  obtain ⟨a, ha⟩ := e.surjective isoExT12
  obtain ⟨b, hb⟩ := e.surjective isoExT13
  have eq := congrArg e (mul_comm a b)
  rw [map_mul, map_mul, ha, hb] at eq
  exact (by decide : isoExT12 * isoExT13 ≠ isoExT13 * isoExT12) eq

-- x.grp.homs.isomorphisms.05(c), both nonabelian and separated by their involution counts.
theorem isoEx05OrderEightCounterexample :
    Nat.card IsoExD4 = 8 ∧ Nat.card IsoExQ8 = 8 ∧
    (∃ x y : IsoExD4, x * y ≠ y * x) ∧ (∃ x y : IsoExQ8, x * y ≠ y * x) ∧
    ¬ Nonempty (IsoExD4 ≃* IsoExQ8) := by
  exact ⟨DihedralGroup.nat_card, (Nat.card_eq_fintype_card (α := IsoExQ8)).trans QuaternionGroup.card,
    ⟨DihedralGroup.r 1, DihedralGroup.sr 0, by decide⟩,
    ⟨QuaternionGroup.a 1, QuaternionGroup.xa 0, by decide⟩,
    isoEx01DifferentRowsNoIsomorphism (i := .dihedral) (j := .quaternion) (by decide)⟩

-- x.grp.homs.isomorphisms.05(d), abelian witnesses and order four.
theorem isoEx05AbelianOrderFourCounterexample :
    Nat.card (IsoExC 4) = 4 ∧ Nat.card IsoExKlein = 4 ∧
    (∀ x y : IsoExC 4, x * y = y * x) ∧ (∀ x y : IsoExKlein, x * y = y * x) ∧
    ¬ Nonempty (IsoExC 4 ≃* IsoExKlein) := by
  refine ⟨Nat.card_zmod 4, by rw [Nat.card_prod]; exact congrArg₂ Nat.mul (Nat.card_zmod 2) (Nat.card_zmod 2),
    mul_comm, mul_comm, ?_⟩
  rintro ⟨e⟩
  let a : IsoExC 4 := Multiplicative.ofAdd 1
  have order : orderOf a = 4 := ZMod.addOrderOf_one 4
  have h := e.orderOf_eq a
  have d := orderOf_dvd_iff_pow_eq_one.mpr ((by decide : ∀ x : IsoExKlein, x ^ 2 = 1) (e a))
  rw [h, order] at d
  exact (by decide : ¬ 4 ∣ 2) d

end ElementOrderInvariantsExercises
section UnitGroupsExercise

private abbrev isoExUnit {n : ℕ} (a : ℕ) (coprime : a.Coprime n) : (ZMod n)ˣ :=
  ZMod.unitOfCoprime a coprime
private def isoExUnit8a : (ZMod 8)ˣ := isoExUnit 3 (by decide)
private def isoExUnit8b : (ZMod 8)ˣ := isoExUnit 5 (by decide)
private def isoExUnit10 : (ZMod 10)ˣ := isoExUnit 3 (by decide)
private def isoExUnit12a : (ZMod 12)ˣ := isoExUnit 5 (by decide)
private def isoExUnit12b : (ZMod 12)ˣ := isoExUnit 7 (by decide)

-- x.grp.homs.isomorphisms.04, the residue lists and products appearing in the proof.
theorem isoEx04UnitsProductTables :
    (Finset.univ.image (fun u : (ZMod 8)ˣ => u.val)) = {1, 3, 5, 7} ∧
    (Finset.univ.image (fun u : (ZMod 10)ˣ => u.val)) = {1, 3, 7, 9} ∧
    (Finset.univ.image (fun u : (ZMod 12)ˣ => u.val)) = {1, 5, 7, 11} ∧
    (∀ u : (ZMod 8)ˣ, u ^ 2 = 1) ∧ (∀ u : (ZMod 12)ˣ, u ^ 2 = 1) ∧
    (isoExUnit8a * isoExUnit8b : (ZMod 8)ˣ).val = 7 ∧
    (isoExUnit8a * (isoExUnit8a * isoExUnit8b) : (ZMod 8)ˣ).val = 5 ∧
    (isoExUnit8b * (isoExUnit8a * isoExUnit8b) : (ZMod 8)ˣ).val = 3 ∧
    (isoExUnit12a * isoExUnit12b : (ZMod 12)ˣ).val = 11 ∧
    List.ofFn (fun k : Fin 4 => (isoExUnit10 ^ k.val).val) = [1, 3, 9, 7] := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

private def isoExIntegerPowers {U : Type*} [Group U] (u : U) : ℤ →+ Additive U where
  toFun k := Additive.ofMul (u ^ k)
  map_zero' := zpow_zero u
  map_add' a b := zpow_add u a b

private def isoExResiduePowers {U : Type*} [Group U] (n : ℕ) (u : U)
    (period : u ^ n = 1) : IsoExC n →* U :=
  (ZMod.lift n ⟨isoExIntegerPowers u, by
    change u ^ (n : ℤ) = 1
    rwa [zpow_natCast]⟩).toMultiplicativeLeft

private theorem isoExResiduePowersEvalInt {U : Type*} [Group U] {n : ℕ} (u : U)
    (period : u ^ n = 1) (k : ℤ) :
    isoExResiduePowers n u period (Multiplicative.ofAdd (k : ZMod n)) = u ^ k := by
  change (ZMod.lift n ⟨isoExIntegerPowers u, _⟩ (k : ZMod n)).toMul = u ^ k
  rw [ZMod.lift_coe]
  rfl

private theorem isoExResiduePowersEvalVal {U : Type*} [Group U] {n : ℕ} [NeZero n] (u : U)
    (period : u ^ n = 1) (k : IsoExC n) : isoExResiduePowers n u period k = u ^ k.toAdd.val := by
  have h := isoExResiduePowersEvalInt u period (k.toAdd.val : ℤ)
  rwa [Int.cast_natCast, ZMod.natCast_zmod_val, zpow_natCast] at h

private theorem isoExResiduePowersEvalOne {U : Type*} [Group U] {n : ℕ} (u : U)
    (period : u ^ n = 1) :
    isoExResiduePowers n u period (Multiplicative.ofAdd 1) = u := by
  simpa only [Int.cast_one, zpow_one] using isoExResiduePowersEvalInt u period 1

private def isoExKleinUnitMap {U : Type*} [CommGroup U] (a b : U) (aa : a ^ 2 = 1) (bb : b ^ 2 = 1) :
    IsoExKlein →* U where
  toFun x := isoExResiduePowers 2 a aa x.1 * isoExResiduePowers 2 b bb x.2
  map_one' := by
    change isoExResiduePowers 2 a aa 1 * isoExResiduePowers 2 b bb 1 = 1
    rw [map_one, map_one, mul_one]
  map_mul' x y := by
    change isoExResiduePowers 2 a aa (x.1 * y.1) * isoExResiduePowers 2 b bb (x.2 * y.2) = _
    rw [map_mul, map_mul]
    ac_rfl

private theorem isoExKleinUnitMapEval {U : Type*} [CommGroup U] (a b : U) (aa : a ^ 2 = 1)
    (bb : b ^ 2 = 1) (x : IsoExKlein) :
    isoExKleinUnitMap a b aa bb x = a ^ x.1.toAdd.val * b ^ x.2.toAdd.val := by
  change isoExResiduePowers 2 a aa x.1 * isoExResiduePowers 2 b bb x.2 = _
  rw [isoExResiduePowersEvalVal, isoExResiduePowersEvalVal]

private theorem isoExKleinUnitMapNamed {U : Type*} [CommGroup U] (a b : U) (aa : a ^ 2 = 1)
    (bb : b ^ 2 = 1) :
    isoExKleinUnitMap a b aa bb 1 = 1 ∧
      isoExKleinUnitMap a b aa bb (Multiplicative.ofAdd 1, 1) = a ∧
      isoExKleinUnitMap a b aa bb (1, Multiplicative.ofAdd 1) = b ∧
      isoExKleinUnitMap a b aa bb (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) = a * b := by
  refine ⟨map_one _, ?_, ?_, ?_⟩
  · change isoExResiduePowers 2 a aa (Multiplicative.ofAdd 1) * isoExResiduePowers 2 b bb 1 = a
    rw [isoExResiduePowersEvalOne, map_one, mul_one]
  · change isoExResiduePowers 2 a aa 1 * isoExResiduePowers 2 b bb (Multiplicative.ofAdd 1) = b
    rw [isoExResiduePowersEvalOne, map_one, one_mul]
  · change isoExResiduePowers 2 a aa (Multiplicative.ofAdd 1) *
      isoExResiduePowers 2 b bb (Multiplicative.ofAdd 1) = a * b
    rw [isoExResiduePowersEvalOne, isoExResiduePowersEvalOne]

private theorem isoExKleinCard : Nat.card IsoExKlein = 4 := by
  rw [Nat.card_prod]
  exact congrArg₂ Nat.mul (Nat.card_zmod 2) (Nat.card_zmod 2)

private theorem isoExUnits8Card : Nat.card (ZMod 8)ˣ = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem isoExUnits12Card : Nat.card (ZMod 12)ˣ = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem isoExUnitKlein8Injective :
    Function.Injective (isoExKleinUnitMap isoExUnit8a isoExUnit8b (by decide) (by decide)) := by
  intro x y he
  rw [isoExKleinUnitMapEval, isoExKleinUnitMapEval] at he
  exact (by decide : ∀ x y : IsoExKlein,
    isoExUnit8a ^ x.1.toAdd.val * isoExUnit8b ^ x.2.toAdd.val =
      isoExUnit8a ^ y.1.toAdd.val * isoExUnit8b ^ y.2.toAdd.val → x = y) x y he

private theorem isoExUnitKlein12Injective :
    Function.Injective (isoExKleinUnitMap isoExUnit12a isoExUnit12b (by decide) (by decide)) := by
  intro x y he
  rw [isoExKleinUnitMapEval, isoExKleinUnitMapEval] at he
  exact (by decide : ∀ x y : IsoExKlein,
    isoExUnit12a ^ x.1.toAdd.val * isoExUnit12b ^ x.2.toAdd.val =
      isoExUnit12a ^ y.1.toAdd.val * isoExUnit12b ^ y.2.toAdd.val → x = y) x y he

-- The two displayed maps from units to the Klein four-group.
noncomputable def isoEx04Units8Klein : (ZMod 8)ˣ ≃* IsoExKlein :=
  (MulEquiv.ofBijective _ ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨isoExUnitKlein8Injective, isoExKleinCard.trans isoExUnits8Card.symm⟩)).symm

noncomputable def isoEx04Units12Klein : (ZMod 12)ˣ ≃* IsoExKlein :=
  (MulEquiv.ofBijective _ ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨isoExUnitKlein12Injective, isoExKleinCard.trans isoExUnits12Card.symm⟩)).symm

theorem isoEx04UnitsKleinValues :
    isoEx04Units8Klein 1 = 1 ∧
    isoEx04Units8Klein isoExUnit8a = (Multiplicative.ofAdd 1, 1) ∧
    isoEx04Units8Klein isoExUnit8b = (1, Multiplicative.ofAdd 1) ∧
    isoEx04Units8Klein (isoExUnit8a * isoExUnit8b) = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) ∧
    isoEx04Units12Klein 1 = 1 ∧
    isoEx04Units12Klein isoExUnit12a = (Multiplicative.ofAdd 1, 1) ∧
    isoEx04Units12Klein isoExUnit12b = (1, Multiplicative.ofAdd 1) ∧
    isoEx04Units12Klein (isoExUnit12a * isoExUnit12b) = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) := by
  obtain ⟨e₈, a₈, b₈, m₈⟩ := isoExKleinUnitMapNamed isoExUnit8a isoExUnit8b (by decide) (by decide)
  obtain ⟨e₁₂, a₁₂, b₁₂, m₁₂⟩ := isoExKleinUnitMapNamed isoExUnit12a isoExUnit12b (by decide) (by decide)
  refine ⟨map_one _, ?_, ?_, ?_, map_one _, ?_, ?_, ?_⟩
  · apply isoEx04Units8Klein.symm.injective
    rw [MulEquiv.symm_apply_apply]
    exact a₈.symm
  · apply isoEx04Units8Klein.symm.injective
    rw [MulEquiv.symm_apply_apply]
    exact b₈.symm
  · apply isoEx04Units8Klein.symm.injective
    rw [MulEquiv.symm_apply_apply]
    exact m₈.symm
  · apply isoEx04Units12Klein.symm.injective
    rw [MulEquiv.symm_apply_apply]
    exact a₁₂.symm
  · apply isoEx04Units12Klein.symm.injective
    rw [MulEquiv.symm_apply_apply]
    exact b₁₂.symm
  · apply isoEx04Units12Klein.symm.injective
    rw [MulEquiv.symm_apply_apply]
    exact m₁₂.symm

private theorem isoExUnit10PowFour : isoExUnit10 ^ 4 = 1 := by decide
private def isoExUnit10Map : IsoExC 4 →* (ZMod 10)ˣ :=
  isoExResiduePowers 4 isoExUnit10 isoExUnit10PowFour

private theorem isoExUnit10MapInjective : Function.Injective isoExUnit10Map := by
  intro x y h
  change isoExResiduePowers 4 isoExUnit10 isoExUnit10PowFour x =
    isoExResiduePowers 4 isoExUnit10 isoExUnit10PowFour y at h
  rw [isoExResiduePowersEvalVal, isoExResiduePowersEvalVal] at h
  exact (by decide : ∀ x y : IsoExC 4, isoExUnit10 ^ x.toAdd.val = isoExUnit10 ^ y.toAdd.val → x = y)
    x y h

-- The displayed map k ↦ 3^k modulo ten.
noncomputable def isoEx04Units10Cyclic : IsoExC 4 ≃* (ZMod 10)ˣ :=
  MulEquiv.ofBijective isoExUnit10Map
    ((Nat.bijective_iff_injective_and_card _).mpr
      ⟨isoExUnit10MapInjective, by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide⟩)

theorem isoEx04Units10PowerFormula (k : IsoExC 4) :
    isoEx04Units10Cyclic k = isoExUnit10 ^ k.toAdd.val := by
  change isoExResiduePowers 4 isoExUnit10 isoExUnit10PowFour k = _
  exact isoExResiduePowersEvalVal _ _ _

private theorem isoEx04NoOrderFourAmongSquares {U : Type*} [Group U]
    (card : Nat.card U = 4) (squares : ∀ u : U, u ^ 2 = 1) : ¬ IsCyclic U := by
  rintro ⟨u, generate⟩
  have order := (orderOf_eq_card_of_forall_mem_zpowers generate).trans card
  have div := orderOf_dvd_iff_pow_eq_one.mpr (squares u)
  rw [order] at div
  exact (by decide : ¬ 4 ∣ 2) div

theorem isoEx04KleinUnitsAreNotCyclic : ¬ IsCyclic (ZMod 8)ˣ ∧ ¬ IsCyclic (ZMod 12)ˣ :=
  ⟨isoEx04NoOrderFourAmongSquares isoExUnits8Card isoEx04UnitsProductTables.2.2.2.1,
    isoEx04NoOrderFourAmongSquares isoExUnits12Card isoEx04UnitsProductTables.2.2.2.2.1⟩

theorem isoEx04UnitThreeHasOrderFour : orderOf isoExUnit10 = 4 := by
  apply (orderOf_eq_iff (by decide : 0 < 4)).mpr
  exact ⟨isoExUnit10PowFour, fun k lt pos =>
    (by decide : ∀ k : Fin 4, 0 < k.val → isoExUnit10 ^ k.val ≠ 1) ⟨k, lt⟩ pos⟩

end UnitGroupsExercise
section DihedralThreeExercises

private abbrev IsoExD3 := DihedralGroup 3
private abbrev isoExD3r : IsoExD3 := DihedralGroup.r 1
private abbrev isoExD3s : IsoExD3 := DihedralGroup.sr 0

private def isoExD3RotPower (ρ : IsoExS3) (three : ρ ^ 3 = 1) :
    Multiplicative (ZMod 3) →* IsoExS3 :=
  isoExResiduePowers 3 ρ three

private theorem isoExD3RotPowerInt (ρ : IsoExS3) (three : ρ ^ 3 = 1) (k : ℤ) :
    isoExD3RotPower ρ three (Multiplicative.ofAdd (k : ZMod 3)) = ρ ^ k :=
  isoExResiduePowersEvalInt ρ three k

private theorem isoExD3RotPowerOne (ρ : IsoExS3) (three : ρ ^ 3 = 1) :
    isoExD3RotPower ρ three (Multiplicative.ofAdd (1 : ZMod 3)) = ρ :=
  isoExResiduePowersEvalOne ρ three

private theorem isoExD3Move (ρ τ : IsoExS3) (three : ρ ^ 3 = 1) (two : τ ^ 2 = 1)
    (action : τ * ρ * τ⁻¹ = ρ⁻¹) (i : ZMod 3) :
    isoExD3RotPower ρ three (Multiplicative.ofAdd i) * τ =
      τ * isoExD3RotPower ρ three (Multiplicative.ofAdd (-i)) := by
  let p := isoExD3RotPower ρ three
  let w := p (Multiplicative.ofAdd i)
  have tinv : τ⁻¹ = τ := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using two)
  have tt : τ * τ = 1 := by simpa only [pow_two] using two
  have act : τ * w * τ⁻¹ = w⁻¹ := by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    change MulAut.conj τ (p (Multiplicative.ofAdd (k : ZMod 3))) =
      (p (Multiplicative.ofAdd (k : ZMod 3)))⁻¹
    rw [isoExD3RotPowerInt]
    calc
      (MulAut.conj τ) (ρ ^ k) = ((MulAut.conj τ) ρ) ^ k := map_zpow (MulAut.conj τ) ρ k
      _ = (ρ ^ k)⁻¹ := by
        change (τ * ρ * τ⁻¹) ^ k = (ρ ^ k)⁻¹
        rw [action, inv_zpow]
  have negative : p (Multiplicative.ofAdd (-i)) = w⁻¹ :=
    p.map_inv (Multiplicative.ofAdd i)
  change w * τ = τ * p (Multiplicative.ofAdd (-i))
  rw [negative, ← act, ← mul_assoc, ← mul_assoc, tt, one_mul, tinv]

private def isoExD3Hom (ρ τ : IsoExS3) (three : ρ ^ 3 = 1) (two : τ ^ 2 = 1)
    (action : τ * ρ * τ⁻¹ = ρ⁻¹) : IsoExD3 →* IsoExS3 where
  toFun g :=
    match g with
    | DihedralGroup.r i => isoExD3RotPower ρ three (Multiplicative.ofAdd i)
    | DihedralGroup.sr i => τ * isoExD3RotPower ρ three (Multiplicative.ofAdd i)
  map_one' := (isoExD3RotPower ρ three).map_one
  map_mul' := by
    let p (i : ZMod 3) := isoExD3RotPower ρ three (Multiplicative.ofAdd i)
    have add (i j : ZMod 3) : p (i + j) = p i * p j :=
      (isoExD3RotPower ρ three).map_mul (Multiplicative.ofAdd i) (Multiplicative.ofAdd j)
    have move (i : ZMod 3) : p i * τ = τ * p (-i) := isoExD3Move ρ τ three two action i
    have tt : τ * τ = 1 := by simpa only [pow_two] using two
    rintro (i | i) (j | j)
    · exact add i j
    · change τ * p (j - i) = p i * (τ * p j)
      rw [sub_eq_add_neg, add_comm j (-i), add, ← mul_assoc, ← move, mul_assoc]
    · change τ * p (i + j) = (τ * p i) * p j
      rw [add, mul_assoc]
    · change p (j - i) = (τ * p i) * (τ * p j)
      calc
        _ = p (-i) * p j := by rw [sub_eq_add_neg, add_comm j (-i), add]
        _ = τ * (τ * p (-i)) * p j := by rw [← mul_assoc, tt, one_mul]
        _ = _ := by rw [← move, ← mul_assoc, mul_assoc (τ * p i)]

private theorem isoExD3HomGenerators (ρ τ : IsoExS3) (three : ρ ^ 3 = 1) (two : τ ^ 2 = 1)
    (action : τ * ρ * τ⁻¹ = ρ⁻¹) :
    isoExD3Hom ρ τ three two action isoExD3r = ρ ∧
    isoExD3Hom ρ τ three two action isoExD3s = τ := by
  constructor
  · exact isoExD3RotPowerOne ρ three
  · change τ * isoExD3RotPower ρ three (Multiplicative.ofAdd 0) = τ
    exact (congrArg (fun z => τ * z) (isoExD3RotPower ρ three).map_one).trans (mul_one τ)

private def isoExD3CornerMap : IsoExD3 →* IsoExS3 :=
  isoExD3Hom isoExCycle3 isoExT23 (by decide) (by decide) (by decide)

-- x.grp.homs.isomorphisms.06: both permutation products, with their actual point actions.
theorem isoEx06CorrectRightToLeft :
    isoExD3r * isoExD3s = isoExD3s * isoExD3r ^ 2 ∧
    isoExD3CornerMap (isoExD3r * isoExD3s) = isoExT23 * isoExCycle3 ^ 2 ∧
    isoExT23 * isoExCycle3 ^ 2 = isoExT12 ∧ isoExCycle3 * isoExT23 = isoExT12 ∧
    isoExT23 * isoExCycle3 = isoExT13 ∧
    (isoExCycle3 * isoExT23) 0 = 1 ∧ (isoExCycle3 * isoExT23) 1 = 0 ∧
    (isoExCycle3 * isoExT23) 2 = 2 ∧
    isoExD3CornerMap (isoExD3s * isoExD3r) = isoExT13 := by
  have rs : isoExD3r * isoExD3s = isoExD3s * isoExD3r ^ 2 := by decide
  have ⟨r, s⟩ := isoExD3HomGenerators isoExCycle3 isoExT23 (by decide) (by decide) (by decide)
  change isoExD3CornerMap isoExD3r = isoExCycle3 at r
  change isoExD3CornerMap isoExD3s = isoExT23 at s
  refine ⟨rs, ?_, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · rw [rs, map_mul, map_pow, s, r]
  · rw [map_mul, s, r]
    decide

private def isoExD3RhoChoices : Fin 2 → IsoExS3 := ![isoExCycle3, isoExCycle3⁻¹]
private def isoExD3TauChoices : Fin 3 → IsoExS3 := ![isoExT23, isoExT13, isoExT12]

private theorem isoExS3RelabelSwap (τ : IsoExS3) (a b : Fin 3) :
    MulAut.conj τ (Equiv.swap a b) = Equiv.swap (τ a) (τ b) :=
  (by decide : ∀ (τ : IsoExS3) (a b : Fin 3),
    MulAut.conj τ (Equiv.swap a b) = Equiv.swap (τ a) (τ b)) τ a b

private theorem isoExD3ChoiceRelations (i : Fin 2) (j : Fin 3) :
    isoExD3RhoChoices i ^ 3 = 1 ∧ isoExD3TauChoices j ^ 2 = 1 ∧
      isoExD3TauChoices j * isoExD3RhoChoices i * (isoExD3TauChoices j)⁻¹ =
        (isoExD3RhoChoices i)⁻¹ := by
  let ρ := isoExD3RhoChoices i
  let τ := isoExD3TauChoices j
  have three : ρ ^ 3 = 1 := (by decide : ∀ i, isoExD3RhoChoices i ^ 3 = 1) i
  have two : τ ^ 2 = 1 := (by decide : ∀ j, isoExD3TauChoices j ^ 2 = 1) j
  obtain ⟨c, x, y, distinctCX, distinctCY, distinctXY, fixed, swapXY, swapYX, cycle⟩ :=
    (by decide : ∀ i j, ∃ c x y : Fin 3, c ≠ x ∧ c ≠ y ∧ x ≠ y ∧
      (isoExD3TauChoices j) c = c ∧ (isoExD3TauChoices j) x = y ∧
      (isoExD3TauChoices j) y = x ∧ isoExD3RhoChoices i = Equiv.swap c x * Equiv.swap x y) i j
  refine ⟨three, two, ?_⟩
  change MulAut.conj τ ρ = ρ⁻¹
  have reversed : Equiv.swap c y * Equiv.swap y x = (Equiv.swap c x * Equiv.swap x y)⁻¹ :=
    (by decide : ∀ c x y : Fin 3, c ≠ x → c ≠ y → x ≠ y →
      Equiv.swap c y * Equiv.swap y x = (Equiv.swap c x * Equiv.swap x y)⁻¹)
        c x y distinctCX distinctCY distinctXY
  change ρ = Equiv.swap c x * Equiv.swap x y at cycle
  change τ c = c at fixed
  change τ x = y at swapXY
  change τ y = x at swapYX
  calc
    _ = MulAut.conj τ (Equiv.swap c x * Equiv.swap x y) := congrArg _ cycle
    _ = Equiv.swap (τ c) (τ x) * Equiv.swap (τ x) (τ y) := by
      exact ((MulAut.conj τ).map_mul _ _).trans
        (congrArg₂ (· * ·) (isoExS3RelabelSwap τ c x) (isoExS3RelabelSwap τ x y))
    _ = (Equiv.swap c x * Equiv.swap x y)⁻¹ := by rw [fixed, swapXY, swapYX]; exact reversed
    _ = _ := congrArg Inv.inv cycle.symm

private theorem isoExD3GeneratorsDetermine (f g : IsoExD3 →* IsoExS3)
    (r : f isoExD3r = g isoExD3r) (s : f isoExD3s = g isoExD3s) : f = g := by
  ext x
  cases x with
  | r i =>
    have e : DihedralGroup.r i = isoExD3r ^ i.val := by rw [DihedralGroup.r_pow, one_mul, ZMod.natCast_zmod_val]
    rw [e, map_pow, map_pow, r]
  | sr i =>
    have e : DihedralGroup.sr i = isoExD3s * isoExD3r ^ i.val := by
      rw [DihedralGroup.r_pow, one_mul, ZMod.natCast_zmod_val, DihedralGroup.sr_mul_r, zero_add]
    rw [e, map_mul, map_mul, map_pow, map_pow, r, s]

private theorem isoExS3Card : Nat.card IsoExS3 = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide

private theorem isoExD3HomSurjectiveByImage (f : IsoExD3 →* IsoExS3)
    (i : Fin 2) (j : Fin 3) (r : f isoExD3r = isoExD3RhoChoices i)
    (s : f isoExD3s = isoExD3TauChoices j) : Function.Surjective f := by
  let four : Fin 4 → IsoExD3 := ![1, isoExD3r, isoExD3r ^ 2, isoExD3s]
  let e (k : Fin 4) : f.range := ⟨f (four k), four k, rfl⟩
  have repr (k : Fin 4) :
      f (four k) = (![1, isoExD3RhoChoices i, isoExD3RhoChoices i ^ 2, isoExD3TauChoices j] : Fin 4 → IsoExS3) k := by
    fin_cases k
    · exact f.map_one
    · exact r
    · change f (isoExD3r ^ 2) = isoExD3RhoChoices i ^ 2
      rw [map_pow, r]
    · exact s
  have inj : Function.Injective e := by
    intro x y he
    have eq : f (four x) = f (four y) := congrArg Subtype.val he
    rw [repr x, repr y] at eq
    exact (by decide : ∀ i j, Function.Injective
      (![1, isoExD3RhoChoices i, isoExD3RhoChoices i ^ 2, isoExD3TauChoices j] : Fin 4 → IsoExS3)) i j eq
  have lower := Nat.card_le_card_of_injective e inj
  rw [Nat.card_fin] at lower
  have div := f.range.card_subgroup_dvd_card
  have bound : Nat.card f.range ≤ 6 := Nat.le_of_dvd (by decide) (isoExS3Card ▸ div)
  rw [isoExS3Card] at div
  have all : Nat.card f.range = 6 :=
    (by decide : ∀ n : Fin 7, 4 ≤ n.val → n.val ∣ 6 → n.val = 6)
      ⟨Nat.card f.range, Nat.lt_succ_of_le bound⟩ lower div
  exact MonoidHom.range_eq_top.mp (Subgroup.eq_top_of_le_card f.range (by rw [all, isoExS3Card]))

private noncomputable def isoExD3Choice (p : Fin 2 × Fin 3) : IsoExD3 ≃* IsoExS3 := by
  let ρ := isoExD3RhoChoices p.1
  let τ := isoExD3TauChoices p.2
  obtain ⟨three, two, act⟩ := isoExD3ChoiceRelations p.1 p.2
  let f := isoExD3Hom ρ τ three two act
  have ⟨r, s⟩ := isoExD3HomGenerators ρ τ three two act
  have onto := isoExD3HomSurjectiveByImage f p.1 p.2 r s
  have card : Nat.card IsoExD3 = Nat.card IsoExS3 := DihedralGroup.nat_card.trans isoExS3Card.symm
  exact MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr ⟨onto, card⟩)

private theorem isoExD3ChoiceGenerators (p : Fin 2 × Fin 3) :
    isoExD3Choice p isoExD3r = isoExD3RhoChoices p.1 ∧
    isoExD3Choice p isoExD3s = isoExD3TauChoices p.2 := by
  unfold isoExD3Choice
  simp only
  have relations := isoExD3ChoiceRelations p.1 p.2
  exact isoExD3HomGenerators _ _ relations.1 relations.2.1 relations.2.2

-- x.grp.homs.isomorphisms.07, every choice exists and every isomorphism has exactly one choice.
theorem isoEx07ExactlySix :
    Function.Bijective isoExD3Choice ∧ Nat.card (IsoExD3 ≃* IsoExS3) = 6 := by
  have rhoInjective : Function.Injective isoExD3RhoChoices := by decide
  have tauInjective : Function.Injective isoExD3TauChoices := by decide
  have injective : Function.Injective isoExD3Choice := by
    intro p q eq
    apply Prod.ext
    · exact rhoInjective ((isoExD3ChoiceGenerators p).1.symm.trans
        ((congrArg (fun e : IsoExD3 ≃* IsoExS3 => e isoExD3r) eq).trans (isoExD3ChoiceGenerators q).1))
    · exact tauInjective ((isoExD3ChoiceGenerators p).2.symm.trans
        ((congrArg (fun e : IsoExD3 ≃* IsoExS3 => e isoExD3s) eq).trans (isoExD3ChoiceGenerators q).2))
  have onto : Function.Surjective isoExD3Choice := by
    intro f
    have rOrder : orderOf (f isoExD3r) = 3 :=
      (f.orderOf_eq _).trans DihedralGroup.orderOf_r_one
    have sOrder : orderOf (f isoExD3s) = 2 :=
      (f.orderOf_eq _).trans (DihedralGroup.orderOf_sr 0)
    have ⟨rPow, rNe⟩ := (orderOf_eq_prime_iff (p := 3)).mp rOrder
    have ⟨sPow, sNe⟩ := (orderOf_eq_prime_iff (p := 2)).mp sOrder
    obtain ⟨i, rflEq⟩ := (by decide : ∀ r : IsoExS3, r ^ 3 = 1 → r ≠ 1 →
      ∃ i : Fin 2, isoExD3RhoChoices i = r) _ rPow rNe
    obtain ⟨j, sflEq⟩ := (by decide : ∀ s : IsoExS3, s ^ 2 = 1 → s ≠ 1 →
      ∃ j : Fin 3, isoExD3TauChoices j = s) _ sPow sNe
    refine ⟨(i, j), ?_⟩
    have eq := isoExD3GeneratorsDetermine (isoExD3Choice (i,j)).toMonoidHom f.toMonoidHom
      ((isoExD3ChoiceGenerators (i,j)).1.trans rflEq)
      ((isoExD3ChoiceGenerators (i,j)).2.trans sflEq)
    apply MulEquiv.ext
    intro x
    exact congrArg (fun m : IsoExD3 →* IsoExS3 => m x) eq
  exact ⟨⟨injective, onto⟩, (Nat.card_congr (Equiv.ofBijective _ ⟨injective, onto⟩)).symm.trans
    (by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin])⟩

theorem isoEx07NamedGeneratorImages (i : Fin 2) (j : Fin 3) :
    isoExD3Choice (i,j) isoExD3r = (![isoExCycle3, isoExCycle3⁻¹] : Fin 2 → IsoExS3) i ∧
    isoExD3Choice (i,j) isoExD3s = (![isoExT23, isoExT13, isoExT12] : Fin 3 → IsoExS3) j :=
  isoExD3ChoiceGenerators (i, j)

end DihedralThreeExercises

end

section

open Subgroup

variable {G H : Type*} [Group G] [Group H]

theorem isomorphismsExercise08SurjectionCentreIntoCentre (f : G →* H) (onto : Function.Surjective f) :
    (center G).map f ≤ center H := by
  rintro h ⟨z,hz,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨g,rfl⟩ := onto y
  simpa only [map_mul] using congrArg f (Subgroup.mem_center_iff.mp hz g)

theorem isomorphismsExercise08InjectionCentreInImage (f : G →* H) (inj : Function.Injective f) :
    center H ⊓ f.range ≤ (center G).map f := by
  rintro h ⟨hz, g, rfl⟩
  refine ⟨g, ?_, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply inj
  simpa only [map_mul] using Subgroup.mem_center_iff.mp hz (f x)

theorem isomorphismsExercise08EquivalenceCentreOnto (e : G ≃* H) :
    (center G).map e.toMonoidHom = center H := by
  apply le_antisymm (isomorphismsExercise08SurjectionCentreIntoCentre _ e.surjective)
  have incl := isomorphismsExercise08InjectionCentreInImage e.toMonoidHom e.injective
  rw [MonoidHom.range_eq_top.mpr e.surjective, inf_top_eq] at incl
  exact incl

private abbrev Iso08S3 := Equiv.Perm (Fin 3)
private abbrev Iso08C2 := Multiplicative (ZMod 2)
private abbrev iso08Sign : Iso08S3 →* ℤˣ := Equiv.Perm.sign

theorem isomorphismsExercise08SignCentreStrict :
    Function.Surjective iso08Sign ∧ (center Iso08S3).map iso08Sign < center ℤˣ := by
  refine ⟨Equiv.Perm.sign_surjective _, ?_⟩
  have bot : center Iso08S3 = ⊥ := by
    ext x
    rw [Subgroup.mem_center_iff, Subgroup.mem_bot]
    exact (by decide : ∀ x : Iso08S3, (∀ y : Iso08S3, y*x = x*y) ↔ x=1) x
  rw [bot, Subgroup.map_bot]
  apply lt_of_le_of_ne bot_le
  intro eq
  have negIn : (-1 : ℤˣ) ∈ center ℤˣ := Subgroup.mem_center_iff.mpr (fun x => mul_comm x _)
  have bad := Subgroup.mem_bot.mp (eq.symm ▸ negIn)
  exact (by decide : (-1 : ℤˣ) ≠ 1) bad

private def iso08TranspositionEmbedding : Iso08C2 →* Iso08C2 × Iso08S3 where
  toFun x := if x = 1 then 1 else (1,Equiv.swap 0 1)
  map_one' := by decide
  map_mul' := by decide

theorem isomorphismsExercise08NeitherInclusion :
    Function.Injective iso08TranspositionEmbedding ∧
    ¬ ((center Iso08C2).map iso08TranspositionEmbedding ≤ center (Iso08C2 × Iso08S3)) ∧
    ¬ (center (Iso08C2 × Iso08S3) ≤ (center Iso08C2).map iso08TranspositionEmbedding) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro incl
    let x := Multiplicative.ofAdd (1 : ZMod 2)
    have central : x ∈ center Iso08C2 := Subgroup.mem_center_iff.mpr (fun a => mul_comm a x)
    have moved := incl ⟨x,central,rfl⟩
    exact (by decide : ((1 : Iso08C2), Equiv.swap (1 : Fin 3) 2)*iso08TranspositionEmbedding x ≠
      iso08TranspositionEmbedding x*((1 : Iso08C2), Equiv.swap (1 : Fin 3) 2))
      (Subgroup.mem_center_iff.mp moved _)
  · intro incl
    let x := Multiplicative.ofAdd (1 : ZMod 2)
    have central : (x,(1 : Iso08S3)) ∈ center (Iso08C2 × Iso08S3) := by
      apply Subgroup.mem_center_iff.mpr
      intro a
      exact Prod.ext (mul_comm a.1 x) (by simp)
    obtain ⟨y,_,hit⟩ := incl central
    exact (by decide : ∀ y : Iso08C2, iso08TranspositionEmbedding y ≠ (x,1)) y hit

noncomputable def isomorphismsExercise09Exponential :
    ℝ ≃+ Additive (Units.posSubgroup ℝ) where
  toFun x := Additive.ofMul ⟨Units.mk0 (Real.exp x) (Real.exp_ne_zero x), Real.exp_pos x⟩
  invFun y := Real.log (y.toMul.val : ℝ)
  left_inv := Real.log_exp
  right_inv y := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact Real.exp_log y.toMul.property
  map_add' x y := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact Real.exp_add x y

theorem isomorphismsExercise09RealAdditiveNotRealUnits : ¬ Nonempty (ℝ ≃+ Additive ℝˣ) := by
  rintro ⟨f⟩
  obtain ⟨x,e⟩ := f.surjective (Additive.ofMul (-1 : ℝˣ))
  have square : x+x = 0 := by
    apply f.injective
    rw [map_add,map_zero,e]
    exact congrArg Additive.ofMul (by norm_num : (-1 : ℝˣ)*(-1) = 1)
  have zero : x = 0 := by linarith
  rw [zero,map_zero] at e
  have wrong : (1 : ℝ) = -1 := congrArg (fun y : Additive ℝˣ => (y.toMul : ℝ)) e
  linarith

theorem isomorphismsExercise09TwoNotRationalSquare (x : ℚ) : x^2 ≠ 2 := by
  intro sq
  have nonzero : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have ratio := Rat.num_div_den x
  have integer : x.num^2 = (2 : ℤ)*(x.den : ℤ)^2 := by
    have rational : (x.num : ℚ) = x * x.den := (div_eq_iff nonzero).mp ratio
    have h : (x.num : ℚ)^2 = 2*(x.den : ℚ)^2 := by rw [rational, mul_pow, sq]
    exact_mod_cast h
  have abs := congrArg Int.natAbs integer
  simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] at abs
  have h : x.num.natAbs^2 = 2*x.den^2 := abs
  have twoN : 2 ∣ x.num.natAbs := Nat.prime_two.dvd_of_dvd_pow ⟨x.den^2,h⟩
  obtain ⟨u,eu⟩ := twoN
  have denomSquare : x.den^2 = 2*u^2 := by
    rw [eu, mul_pow] at h
    omega
  have twoD : 2 ∣ x.den := Nat.prime_two.dvd_of_dvd_pow ⟨u^2,denomSquare⟩
  have dvdOne : 2 ∣ 1 := x.reduced.gcd_eq_one ▸ Nat.dvd_gcd ⟨u,eu⟩ twoD
  exact (by decide : ¬ (2 : ℕ) ∣ 1) dvdOne

theorem isomorphismsExercise09RationalAdditiveNotPositiveUnits :
    ¬ Nonempty (ℚ ≃+ Additive (Units.posSubgroup ℚ)) := by
  rintro ⟨f⟩
  let two : Units.posSubgroup ℚ := ⟨Units.mk0 2 (by decide), show (0 : ℚ) < 2 by decide⟩
  obtain ⟨x,e⟩ := f.surjective (Additive.ofMul two)
  have sums : f (x/2) + f (x/2) = Additive.ofMul two := by
    rw [← map_add, show x/2+x/2=x by ring, e]
  have sq : ((f (x/2)).toMul.val : ℚ)^2 = 2 := by
    rw [pow_two]
    exact congrArg (fun v : Additive (Units.posSubgroup ℚ) => (v.toMul.val : ℚ)) sums
  exact isomorphismsExercise09TwoNotRationalSquare _ sq

private noncomputable def iso09i : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

theorem isomorphismsExercise09ComplexIOrderFour : orderOf iso09i = 4 := by
  have square : (iso09i : ℂ)^2 = -1 := Complex.I_sq
  apply (orderOf_eq_iff (by decide : 0 < 4)).mpr
  refine ⟨Units.ext ?_, ?_⟩
  · change (iso09i : ℂ)^4 = 1
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, square]
    norm_num
  · intro n upper lower eq
    have projected := congrArg (fun z : ℂˣ => (z : ℂ)) eq
    change (iso09i : ℂ)^n = 1 at projected
    interval_cases n
    · have h := congrArg Complex.re projected
      norm_num [iso09i] at h
    · rw [square] at projected
      have h := congrArg Complex.re projected
      norm_num at h
    · rw [pow_succ, square] at projected
      have h := congrArg Complex.re projected
      norm_num [iso09i] at h

theorem isomorphismsExercise09RealUnitsNoOrderFour (u : ℝˣ) : orderOf u ≠ 4 := by
  intro h
  have four := pow_orderOf_eq_one u
  rw [h] at four
  have r : ((u : ℝ)^2)^2 = 1 := by
    rw [← pow_mul]
    exact congrArg (fun x : ℝˣ => (x : ℝ)) four
  have square : (u : ℝ)^2 = 1 := (pow_eq_one_iff_of_nonneg (sq_nonneg _) (by decide)).mp r
  have d := orderOf_dvd_of_pow_eq_one (Units.ext square)
  rw [h] at d
  exact (by decide : ¬ (4 : ℕ) ∣ 2) d

theorem isomorphismsExercise09ComplexUnitsNotRealUnits : ¬ Nonempty (ℂˣ ≃* ℝˣ) := by
  rintro ⟨e⟩
  have h := orderOf_injective e.toMonoidHom e.injective iso09i
  exact isomorphismsExercise09RealUnitsNoOrderFour _ (h.trans isomorphismsExercise09ComplexIOrderFour)

end

section

noncomputable def isomorphismsExercise13KleinEquivFromTable {G : Type*} [Group G]
    (a b c : G) (aNe : a ≠ 1) (bNe : b ≠ 1) (abNe : a ≠ b)
    (cNe : c ≠ 1) (caNe : c ≠ a) (cbNe : c ≠ b)
    (exhaust : ∀ x : G, x = 1 ∨ x = a ∨ x = b ∨ x = c)
    (squares : ∀ x : G, x^2 = 1)
    (ab : a*b=c) (ba : b*a=c) (ac : a*c=b) (ca : c*a=b) (bc : b*c=a) (cb : c*b=a) :
    G ≃* Multiplicative (ZMod 2 × ZMod 2) := by
  classical
  let A : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1,0)
  let B : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0,1)
  let C : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1,1)
  let f (x : G) := if x=1 then 1 else if x=a then A else if x=b then B else C
  have f1 : f 1 = 1 := by simp [f]
  have fa : f a = A := by simp [f,aNe]
  have fb : f b = B := by simp [f,bNe,abNe.symm]
  have fc : f c = C := by simp [f,cNe,caNe,cbNe]
  let hom : G →* Multiplicative (ZMod 2 × ZMod 2) :=
    { toFun := f, map_one' := f1, map_mul' := ?_ }
  · apply MulEquiv.ofBijective hom
    constructor
    · intro x y he
      change f x = f y at he
      rcases exhaust x with rfl | rfl | rfl | rfl <;>
        rcases exhaust y with rfl | rfl | rfl | rfl <;>
        simp only [f1,fa,fb,fc] at he <;> first | rfl | (exfalso; revert he; decide)
    · intro y
      have all : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y = 1 ∨ y = A ∨ y = B ∨ y = C := by decide
      rcases all y with rfl | rfl | rfl | rfl
      · exact ⟨1,f1⟩
      · exact ⟨a,fa⟩
      · exact ⟨b,fb⟩
      · exact ⟨c,fc⟩
  · intro x y
    have mulSelf (z : G) : z*z=1 := by simpa only [pow_two] using squares z
    rcases exhaust x with rfl | rfl | rfl | rfl <;>
      rcases exhaust y with rfl | rfl | rfl | rfl <;>
      simp only [one_mul,mul_one,mulSelf,ab,ba,ac,ca,bc,cb,f1,fa,fb,fc] <;> decide

end

section

open Subgroup

abbrev IsoKlein := Multiplicative (ZMod 2 × ZMod 2)

private theorem isoKleinOfFourSquares {G : Type*} [Group G]
    (card : Nat.card G = 4) (squares : ∀ x : G, x^2 = 1) : IsKleinFour G := by
  refine ⟨card, ?_⟩
  have dvd := Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr squares
  obtain ⟨x, nx⟩ : ∃ x : G, x ≠ 1 := by
    by_contra! h
    let : Subsingleton G := ⟨fun a b => (h a).trans (h b).symm⟩
    rw [Nat.card_of_subsingleton (1 : G)] at card
    contradiction
  have ord : orderOf x = 2 := orderOf_eq_prime (p := 2) (squares x) nx
  have ex := Monoid.order_dvd_exponent (G := G) x
  rw [ord] at ex
  exact Nat.dvd_antisymm dvd ex

theorem isomorphismsExercise13KleinMultiplicationTable {G : Type*} [Group G] [Finite G]
    (size : Nat.card G = 4) (squares : ∀ x : G, x^2 = 1) :
    ∃ a b c : G, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b ∧ c ≠ 1 ∧ c ≠ a ∧ c ≠ b ∧
      (∀ x : G, x = 1 ∨ x = a ∨ x = b ∨ x = c) ∧
      a*b = c ∧ b*a = c ∧ a*c = b ∧ c*a = b ∧ b*c = a ∧ c*b = a := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have more : 1 < ((Finset.univ : Finset G).erase 1).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ, ← Nat.card_eq_fintype_card,size]
    decide
  obtain ⟨a,ma,b,mb,diff⟩ := Finset.one_lt_card.mp more
  have aNe := Finset.ne_of_mem_erase ma
  have bNe := Finset.ne_of_mem_erase mb
  let c := a*b
  have invol (x : G) : x⁻¹=x := mul_eq_one_iff_inv_eq.mp (by simpa only [pow_two] using squares x)
  have cNe : c ≠ 1 := fun e => diff ((invol a).symm.trans (mul_eq_one_iff_inv_eq.mp e))
  have cA : c ≠ a := fun e => bNe (mul_left_cancel (e.trans (mul_one a).symm))
  have cB : c ≠ b := fun e => aNe (mul_right_cancel (e.trans (one_mul b).symm))
  have commute (x y : G) : x*y=y*x := by
    calc
      x*y = (x*y)⁻¹ := (invol _).symm
      _ = y⁻¹*x⁻¹ := mul_inv_rev _ _
      _ = y*x := by rw [invol x,invol y]
  have exhaust (x : G) : x=1 ∨ x=a ∨ x=b ∨ x=c := by
    let s : Finset G := {1,a,b,c}
    have four : s.card = 4 := by
      dsimp [s]
      rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [cB.symm]
      · simp [diff,cA.symm]
      · simp [aNe.symm,bNe.symm,cNe.symm]
    have full : s = Finset.univ := Finset.eq_univ_of_card s (four.trans
      ((Nat.card_eq_fintype_card (α := G)).symm.trans size).symm)
    have mem : x ∈ s := full ▸ Finset.mem_univ x
    simpa [s] using mem
  have ac : a*c=b := by
    change a*(a*b)=b
    have eq := squares a
    rw [pow_two] at eq
    rw [← mul_assoc,eq,one_mul]
  have bc : b*c=a := by
    change b*(a*b)=a
    have eq := squares b
    rw [pow_two] at eq
    rw [commute a b,← mul_assoc,eq,one_mul]
  exact ⟨a,b,c,aNe,bNe,diff,cNe,cA,cB,exhaust,rfl,commute b a,ac,
    (commute c a).trans ac,bc,(commute c b).trans bc⟩

theorem isomorphismsExercise13OrderFourClassification {G : Type*} [Group G] [Finite G]
    (size : Nat.card G = 4) :
    Nonempty (G ≃* Multiplicative (ZMod 4)) ∨ Nonempty (G ≃* IsoKlein) := by
  by_cases has : ∃ g : G, orderOf g = 4
  · obtain ⟨g,ord⟩ := has
    have full : zpowers g = ⊤ := by
      apply Subgroup.eq_of_le_of_card_ge le_top
      rw [Nat.card_zpowers,ord,Subgroup.card_top,size]
    have cyc : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g,full⟩
    exact Or.inl ⟨size ▸ (zmodCyclicMulEquiv cyc).symm⟩
  · have square (x : G) : x^2 = 1 := by
      have d := _root_.orderOf_dvd_natCard x
      rw [size] at d
      have bound := Nat.le_of_dvd (by decide : 0 < 4) d
      have table : ∀ i : Fin 5, i.val ∣ 4 → i.val ≠ 4 → i.val ∣ 2 := by decide
      exact orderOf_dvd_iff_pow_eq_one.mp
        (table ⟨_,Nat.lt_succ_of_le bound⟩ d fun e => has ⟨x,e⟩)
    obtain ⟨a,b,c,ha,hb,hab,hc,hca,hcb,all,ab,ba,ac,ca,bc,cb⟩ :=
      isomorphismsExercise13KleinMultiplicationTable size square
    exact Or.inr ⟨isomorphismsExercise13KleinEquivFromTable a b c ha hb hab hc hca hcb all
      square ab ba ac ca bc cb⟩

theorem isomorphismsExercise13CyclicFourNotKlein : ¬ Nonempty (Multiplicative (ZMod 4) ≃* IsoKlein) := by
  rintro ⟨f⟩
  let e := Multiplicative.ofAdd (1 : ZMod 4)
  have sq : (f e)^2 = 1 := (by decide : ∀ x : IsoKlein, x^2=1) _
  have bad : e^2 = 1 := f.injective (by simpa only [map_pow,map_one] using sq)
  exact (by decide : e^2 ≠ 1) bad

private abbrev Iso10S4 := Equiv.Perm (Fin 4)
private def iso10a : Iso10S4 := Equiv.swap 0 1 * Equiv.swap 2 3
private def iso10b : Iso10S4 := Equiv.swap 0 2 * Equiv.swap 1 3
private def iso10c : Iso10S4 := Equiv.swap 0 3 * Equiv.swap 1 2
private def iso10Klein : Finset Iso10S4 := {1,iso10a,iso10b,iso10c}
private def iso10T : Fin 3 → Iso10S4 := ![Equiv.swap 0 1,Equiv.swap 0 2,Equiv.swap 0 3]
private def iso10T' : Fin 3 → Iso10S4 := ![Equiv.swap 2 3,Equiv.swap 1 3,Equiv.swap 1 2]
private def iso10WC (i : Fin 3) : Finset Iso10S4 := {1,iso10T i,iso10T' i,iso10T i*iso10T' i}

private def iso10V : Subgroup Iso10S4 := Subgroup.ofDiv iso10Klein ⟨1,by decide⟩ (by decide)
private def iso10W (i : Fin 3) : Subgroup Iso10S4 := Subgroup.ofDiv (iso10WC i)
  ⟨1,(by decide : ∀ i, 1 ∈ iso10WC i) i⟩
  ((by decide : ∀ i, ∀ x ∈ iso10WC i, ∀ y ∈ iso10WC i, x*y⁻¹ ∈ iso10WC i) i)

private theorem iso10VCard : Nat.card iso10V = 4 :=
  (Nat.card_eq_finsetCard iso10Klein).trans (by decide)

private theorem iso10WCard (i : Fin 3) : Nat.card (iso10W i) = 4 :=
  (Nat.card_eq_finsetCard (iso10WC i)).trans ((by decide : ∀ i, (iso10WC i).card = 4) i)

private theorem iso10VSquares (x : iso10V) : x^2 = 1 :=
  Subtype.ext ((by decide : ∀ x : Iso10S4, x ∈ iso10Klein → x^2=1) x.val x.property)

theorem isomorphismsExercise10AllThreeKleinPairs :
    iso10V.Normal ∧ ∀ i : Fin 3, ¬ (iso10W i).Normal ∧ Nonempty (iso10V ≃* iso10W i) := by
  refine ⟨?_, ?_⟩
  · constructor
    intro x hx g
    exact (by decide : ∀ x ∈ iso10Klein, ∀ g : Iso10S4, g*x*g⁻¹ ∈ iso10Klein) x hx g
  · intro i
    let g : Fin 3 → Iso10S4 := ![Equiv.swap 1 2,Equiv.swap 2 3,Equiv.swap 1 3]
    have bad : g i * iso10T i * (g i)⁻¹ ∉ iso10WC i :=
      (by decide : ∀ i, g i * iso10T i * (g i)⁻¹ ∉ iso10WC i) i
    have mem : iso10T i ∈ iso10W i := (by decide : ∀ i, iso10T i ∈ iso10WC i) i
    let : IsKleinFour iso10V := isoKleinOfFourSquares iso10VCard iso10VSquares
    let : IsKleinFour (iso10W i) := isoKleinOfFourSquares (iso10WCard i) (fun x => Subtype.ext
      ((by decide : ∀ i, ∀ x ∈ iso10WC i, x^2=1) i x.val x.property))
    exact ⟨fun normal => bad (normal.conj_mem _ mem _),IsKleinFour.nonempty_mulEquiv⟩

theorem isomorphismsExercise10EveryNormalNonnormalPairNamed (H K : Subgroup Iso10S4)
    (norm : H.Normal) (nonnorm : ¬ K.Normal) (equiv : H ≃* K) :
    H = iso10V ∧ ∃ i : Fin 3, K = iso10W i := by
  have candidates : H = ⊥ ∨ H = iso10V ∨ H = alternatingGroup (Fin 4) ∨ H = ⊤ :=
    (Arche.Lessons.Cosets.NormalSubgroups.symmetricFourNormalSubgroupsByClassSizes H).mp norm
  have same := Nat.card_congr equiv.toEquiv
  have hEq : H = iso10V := by
    rcases candidates with eq | eq | eq | eq
    · rw [eq,Subgroup.card_bot] at same
      exact (nonnorm (Subgroup.card_eq_one.mp same.symm ▸ (inferInstance : (⊥ : Subgroup Iso10S4).Normal))).elim
    · exact eq
    · have twelve : Nat.card (alternatingGroup (Fin 4)) = 12 := by rw [nat_card_alternatingGroup,Nat.card_fin]; decide
      have ambient : Nat.card Iso10S4 = 24 := by rw [Nat.card_perm,Nat.card_fin]; decide
      have c := K.index_mul_card
      rw [eq,twelve] at same
      rw [← same,ambient] at c
      exact (nonnorm (Subgroup.normal_of_index_eq_two (by omega))).elim
    · rw [eq,Subgroup.card_top] at same
      exact (nonnorm (Subgroup.eq_top_of_card_eq K same.symm ▸ (inferInstance : (⊤ : Subgroup Iso10S4).Normal))).elim
  have kCard : Nat.card K = 4 := same.symm.trans (hEq ▸ iso10VCard)
  have kSquare (x : K) : x^2=1 := by
    have allSquares : ∀ a : H, a^2=1 := by
      rw [hEq]
      exact iso10VSquares
    have e : (equiv.symm x)^2=1 := allSquares (equiv.symm x)
    exact equiv.symm.injective (by rw [map_pow,map_one,e])
  have KnotInsideV : ¬ K ≤ iso10V := by
    intro inc
    have e := Subgroup.eq_of_le_of_card_ge inc (iso10VCard.trans kCard.symm).le
    exact nonnorm (e.symm ▸ isomorphismsExercise10AllThreeKleinPairs.1)
  obtain ⟨x, kx, outside⟩ := (not_le_iff_exists_mem_notMem).mp KnotInsideV
  have square : x^2=1 := congrArg Subtype.val (kSquare ⟨x,kx⟩)
  have table : ∀ x : Iso10S4, x^2=1 → x ∉ iso10Klein →
      ∃ i : Fin 3, ∀ y : Iso10S4, y^2=1 → x*y=y*x → y ∈ iso10WC i := by decide
  obtain ⟨i, classify⟩ := table x square outside
  have commute (a b : K) : a*b=b*a := by
    let inv (y : K) : y⁻¹=y := mul_eq_one_iff_inv_eq.mp (by simpa only [pow_two] using kSquare y)
    calc
      a*b = (a*b)⁻¹ := (inv _).symm
      _ = b⁻¹*a⁻¹ := mul_inv_rev _ _
      _ = b*a := by rw [inv a,inv b]
  have inc : K ≤ iso10W i := by
    intro y ky
    exact classify y (congrArg Subtype.val (kSquare ⟨y,ky⟩)) (congrArg Subtype.val (commute ⟨x,kx⟩ ⟨y,ky⟩))
  exact ⟨hEq,i,Subgroup.eq_of_le_of_card_ge inc ((iso10WCard i).trans kCard.symm).le⟩

end

section

open scoped Pointwise

private abbrev Iso11D := DihedralGroup 4
private abbrev Iso11Q := QuaternionGroup 2
private abbrev iso11r : Iso11D := DihedralGroup.r 1
private abbrev iso11s : Iso11D := DihedralGroup.sr 0
private abbrev iso11qi : Iso11Q := QuaternionGroup.a 1
private abbrev iso11qj : Iso11Q := QuaternionGroup.xa 0
private abbrev iso11qk : Iso11Q := iso11qi*iso11qj
private abbrev iso11qz : Iso11Q := QuaternionGroup.a 2

private def iso11DFour : Finset (Finset Iso11D) :=
  {{1,iso11r,iso11r^2,iso11r^3}, {1,iso11r^2,iso11s,iso11r^2*iso11s},
    {1,iso11r^2,iso11r*iso11s,iso11r^3*iso11s}}

private def iso11DLists : Finset (Finset Iso11D) :=
  {{1}, {1,iso11r^2}, {1,iso11s}, {1,iso11r*iso11s},
    {1,iso11r^2*iso11s}, {1,iso11r^3*iso11s},Finset.univ} ∪ iso11DFour

private def iso11QLists : Finset (Finset Iso11Q) :=
  {{1}, {1,iso11qz}, {1,iso11qz,iso11qi,iso11qz*iso11qi},
    {1,iso11qz,iso11qj,iso11qz*iso11qj}, {1,iso11qz,iso11qk,iso11qz*iso11qk},
    Finset.univ}

private def iso11Subgroups (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Finset (Finset G) :=
  Finset.univ.powerset.filter fun S => 1 ∈ S ∧ S*S ⊆ S ∧ S⁻¹ ⊆ S

private theorem iso11Tests {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G) :
    S ∈ iso11Subgroups G ↔ 1 ∈ S ∧ S*S ⊆ S ∧ S⁻¹ ⊆ S := by
  simp [iso11Subgroups]

private noncomputable def iso11TableEquiv (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Subgroup G ≃ iso11Subgroups G := by
  classical
  let f (H : Subgroup G) : iso11Subgroups G := by
    let S := (Set.toFinite (H : Set G)).toFinset
    have rep : (H : Set G) = S := by simp [S]
    refine ⟨S, (iso11Tests S).mpr ⟨?_, ?_, ?_⟩⟩
    · exact Finset.mem_coe.mp (rep ▸ H.one_mem)
    · intro a ha
      rw [← Finset.mem_coe, Finset.coe_mul, ← rep] at ha
      obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp ha
      exact Finset.mem_coe.mp (rep ▸ H.mul_mem hx hy)
    · intro a ha
      rw [← Finset.mem_coe, Finset.coe_inv, ← rep] at ha
      exact Finset.mem_coe.mp (rep ▸ (inv_inv a ▸ H.inv_mem ha))
  apply Equiv.ofBijective f
  constructor
  · intro H K eq
    have vals := congrArg Subtype.val eq
    apply Subgroup.ext
    intro x
    have ha : (x ∈ H) ↔ x ∈ (f H).val := by simp [f]
    have hb : (x ∈ K) ↔ x ∈ (f K).val := by simp [f]
    exact ha.trans (vals ▸ hb.symm)
  · rintro ⟨S,hs⟩
    obtain ⟨unit,mul,inv⟩ := (iso11Tests S).mp hs
    let H : Subgroup G :=
      { carrier := S
        one_mem' := unit
        mul_mem' := fun hx hy => mul (Finset.mul_mem_mul hx hy)
        inv_mem' := fun hx => inv (Finset.mem_inv.mpr ⟨_, hx, rfl⟩) }
    refine ⟨H, Subtype.ext (Finset.ext fun x => ?_)⟩
    change x ∈ (Set.toFinite (H : Set G)).toFinset ↔ x ∈ S
    exact (Set.toFinite (H : Set G)).mem_toFinset

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 20000 in
private theorem iso11ExactDihedralCarriers : iso11Subgroups Iso11D = iso11DLists := by decide

private theorem iso11ExactQuaternionCarriers : iso11Subgroups Iso11Q = iso11QLists :=
  Arche.Lessons.Cosets.NormalSubgroups.exercise02QuaternionNormalLists.2.2.2.2.2.1

theorem isomorphismsExercise11ExactNamedSubgroupTables :
    iso11Subgroups Iso11D = iso11DLists ∧ iso11Subgroups Iso11Q = iso11QLists ∧
    (Finset.univ.filter fun x : Iso11D => x ≠ 1 ∧ x^2=1).card = 5 ∧
    (Finset.univ.filter fun x : Iso11Q => x ≠ 1 ∧ x^2=1).card = 1 ∧
    (∀ a b : Fin 4,
      (iso11r^a.val*iso11s)*(iso11r^b.val*iso11s) = DihedralGroup.r ((a.val : ZMod 4)-(b.val : ZMod 4))) ∧
    (∀ a b : Fin 4, a ≠ b →
      ((iso11r^a.val*iso11s)*(iso11r^b.val*iso11s))^2 = 1 → (a.val : ZMod 4)-(b.val : ZMod 4) = 2) := by
  exact ⟨iso11ExactDihedralCarriers,iso11ExactQuaternionCarriers,by decide,by decide,by decide,by decide⟩

private theorem iso11CentreCount {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    Nat.card (Subgroup.center G) =
      (Finset.univ.filter fun x : G => ∀ y : G, y*x = x*y).card := by
  have eq : (Subgroup.center G : Set G) = ↑(Finset.univ.filter fun x : G => ∀ y : G, y*x = x*y) := by
    ext x
    simp [Subgroup.mem_center_iff]
  exact (congrArg Set.ncard eq).trans (Set.ncard_coe_finset _)

theorem isomorphismsExercise11SubgroupCountsSeparate :
    Nat.card Iso11D = 8 ∧ Nat.card Iso11Q = 8 ∧
    Nat.card (Subgroup.center Iso11D) = 2 ∧ Nat.card (Subgroup.center Iso11Q) = 2 ∧
    ¬ (∀ x y : Iso11D, x*y = y*x) ∧ ¬ (∀ x y : Iso11Q, x*y = y*x) ∧
    Nat.card (Subgroup Iso11D) = 10 ∧ Nat.card (Subgroup Iso11Q) = 6 ∧
    ¬ Nonempty (Iso11D ≃* Iso11Q) := by
  have d := Nat.card_congr (iso11TableEquiv Iso11D)
  have q := Nat.card_congr (iso11TableEquiv Iso11Q)
  rw [iso11ExactDihedralCarriers,Nat.card_eq_finsetCard] at d
  rw [iso11ExactQuaternionCarriers,Nat.card_eq_finsetCard] at q
  have dcount : Nat.card (Subgroup Iso11D) = 10 := d.trans (by decide)
  have qcount : Nat.card (Subgroup Iso11Q) = 6 := q.trans (by decide)
  refine ⟨Nat.card_eq_fintype_card.trans (by decide),Nat.card_eq_fintype_card.trans (by decide),
    iso11CentreCount.trans (by decide),iso11CentreCount.trans (by decide),by decide,by decide,dcount,qcount,?_⟩
  rintro ⟨e⟩
  exact (by decide : (10 : ℕ) ≠ 6) (dcount.symm.trans ((Nat.card_congr e.mapSubgroup.toEquiv).trans qcount))

end

section

abbrev IsoRealCircle := AddCircle (1 : ℝ)
private abbrev isoCRep : ℝ →+ IsoRealCircle := QuotientAddGroup.mk' _

private theorem isoIntegerHalfImpossible : ¬ ∃ m : ℤ, (m : ℝ) = 1/2 := by
  rintro ⟨m,e⟩
  have int : 2*m = 1 := by exact_mod_cast (show (2 : ℝ)*(m : ℝ) = 1 by rw [e]; norm_num)
  omega

private theorem isoIntegerFiveThirdsImpossible : ¬ ∃ m : ℤ, (m : ℝ) = 5/3 := by
  rintro ⟨m,e⟩
  have int : 3*m = 5 := by exact_mod_cast (show (3 : ℝ)*(m : ℝ) = 5 by rw [e]; norm_num)
  omega

theorem isomorphismsExercise12HalfNotZero : isoCRep (1/2) ≠ 0 := by
  intro eq
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp eq
  exact isoIntegerHalfImpossible ⟨m, by simpa only [zsmul_eq_mul,mul_one] using hm⟩

def isomorphismsExercise12Doubling : IsoRealCircle →+ IsoRealCircle where
  toFun x := 2 • x
  map_zero' := by simp
  map_add' x y := nsmul_add x y 2

theorem isomorphismsExercise12DoublingRule (t : ℝ) :
    isomorphismsExercise12Doubling (isoCRep t) = isoCRep (2*t) := by
  change 2 • isoCRep t = isoCRep (2*t)
  rw [← map_nsmul, nsmul_eq_mul]
  norm_num

theorem isomorphismsExercise12DoublingSurjectiveNotInjective :
    Function.Surjective isomorphismsExercise12Doubling ∧ ¬ Function.Injective isomorphismsExercise12Doubling := by
  constructor
  · intro x
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) x
    refine ⟨isoCRep (t/2), ?_⟩
    rw [isomorphismsExercise12DoublingRule, show (2 : ℝ)*(t/2) = t by ring]
  · intro inject
    apply isomorphismsExercise12HalfNotZero
    apply inject
    rw [isomorphismsExercise12DoublingRule, map_zero,
      show (2 : ℝ)*(1/2) = 1 by norm_num]
    exact AddCircle.coe_period _

theorem isomorphismsExercise12HalvingNotWellDefined :
    isoCRep 0 = isoCRep 1 ∧ isoCRep (0/2) ≠ isoCRep (1/2) := by
  exact ⟨by rw [map_zero]; exact (AddCircle.coe_period (1 : ℝ)).symm,
    by rw [zero_div, map_zero]; exact isomorphismsExercise12HalfNotZero.symm⟩

def isomorphismsExercise12Negation : IsoRealCircle ≃+ IsoRealCircle where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := neg_add

theorem isomorphismsExercise12NegationRule (t : ℝ) :
    isomorphismsExercise12Negation (isoCRep t) = isoCRep (-t) :=
  (map_neg isoCRep t).symm

theorem isomorphismsExercise12SquaringNotWellDefined :
    isoCRep (1/3) = isoCRep (4/3) ∧ isoCRep ((1/3)^2) ≠ isoCRep ((4/3)^2) := by
  constructor
  · have e : (4/3 : ℝ) = 1/3+1 := by norm_num
    conv_rhs => rw [e, map_add]
    rw [show isoCRep 1 = 0 from AddCircle.coe_period _,add_zero]
  · intro e
    have d := QuotientAddGroup.eq.mp e
    change (-(1/3 : ℝ)^2 + (4/3)^2) ∈ AddSubgroup.zmultiples (1 : ℝ) at d
    obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp d
    apply isoIntegerFiveThirdsImpossible
    refine ⟨m, ?_⟩
    rw [zsmul_eq_mul, mul_one] at hm
    norm_num at hm ⊢
    exact hm

theorem isomorphismsExercise14FiniteOrderIffRational (t : ℝ) :
    IsOfFinAddOrder (isoCRep t) ↔ ∃ q : ℚ, (q : ℝ) = t := by
  change IsOfFinAddOrder (t : IsoRealCircle) ↔ _
  have h := AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div (p := (1 : ℝ)) (a := t)
  simpa only [div_one] using h

noncomputable def isomorphismsExercise14RootEnumeration {n : ℕ} (positive : 0 < n) :
    Fin n ≃ {x : IsoRealCircle // n • x = 0} := by
  let : NeZero n := ⟨positive.ne'⟩
  let f : Fin n → {x : IsoRealCircle // n • x = 0} := fun k =>
    ⟨isoCRep ((k.val : ℝ) / n), (AddCircle.nsmul_eq_zero_iff positive).mpr
      ⟨k.val,k.isLt,by rw [mul_one]; rfl⟩⟩
  have inject : Function.Injective f := by
    intro k l e
    have eq := congrArg (fun z : {x : IsoRealCircle // n • x = 0} => z.val) e
    change isoCRep ((k.val : ℝ)/n) = isoCRep ((l.val : ℝ)/n) at eq
    have same : (k.val : ZMod n) = (l.val : ZMod n) := (ZMod.toAddCircle_injective n) (by
      rw [ZMod.toAddCircle_natCast,ZMod.toAddCircle_natCast]
      exact eq)
    apply Fin.ext
    have q := congrArg ZMod.val same
    simpa only [ZMod.val_natCast_of_lt k.isLt, ZMod.val_natCast_of_lt l.isLt] using q
  have onto : Function.Surjective f := by
    rintro ⟨x,annihilated⟩
    obtain ⟨m, lt, e⟩ := (AddCircle.nsmul_eq_zero_iff positive).mp annihilated
    refine ⟨⟨m,lt⟩,Subtype.ext ?_⟩
    change isoCRep ((m : ℝ)/n) = x
    rwa [mul_one] at e
  exact Equiv.ofBijective f ⟨inject,onto⟩

theorem isomorphismsExercise14RootCount {n : ℕ} (positive : 0 < n) :
    Nat.card {x : IsoRealCircle // n • x = 0} = n :=
  (Nat.card_congr (isomorphismsExercise14RootEnumeration positive)).symm.trans (Nat.card_fin n)

theorem isomorphismsExercise14InfiniteTorsionPoints : Infinite {x : IsoRealCircle // IsOfFinAddOrder x} := by
  let f : ℕ → {x : IsoRealCircle // IsOfFinAddOrder x} := fun k =>
    ⟨isoCRep (1/(k.succ : ℝ)), addOrderOf_pos_iff.mp (by
      rw [show addOrderOf (isoCRep (1/(k.succ : ℝ))) = k.succ from
        AddCircle.addOrderOf_period_div (p := (1 : ℝ)) (Nat.succ_pos k)]
      exact Nat.succ_pos k)⟩
  apply Infinite.of_injective f
  intro a b eq
  have c := congrArg (fun x : {x : IsoRealCircle // IsOfFinAddOrder x} => addOrderOf x.val) eq
  change addOrderOf ((1 / (a.succ : ℝ) : ℝ) : IsoRealCircle) =
    addOrderOf ((1 / (b.succ : ℝ) : ℝ) : IsoRealCircle) at c
  rw [AddCircle.addOrderOf_period_div (p := (1 : ℝ)) (Nat.succ_pos a),
    AddCircle.addOrderOf_period_div (p := (1 : ℝ)) (Nat.succ_pos b)] at c
  exact Nat.succ_injective c

theorem isomorphismsExercise14RealTorsionZero (t : ℝ) (finite : IsOfFinAddOrder t) : t = 0 := by
  have nzero := addOrderOf_pos_iff.mpr finite
  have e := addOrderOf_nsmul_eq_zero t
  rw [nsmul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast nzero.ne')

theorem isomorphismsExercise14RealUnitsFiniteOrderExactlySigns (u : ℝˣ) :
    IsOfFinOrder u ↔ u = 1 ∨ u = -1 := by
  constructor
  · intro finite
    have nzero := (orderOf_pos_iff.mpr finite).ne'
    have one : (u : ℝ)^orderOf u = 1 :=
      congrArg (fun v : ℝˣ => (v : ℝ)) (pow_orderOf_eq_one u)
    have abs : |(u : ℝ)|^orderOf u = 1 := by rw [← abs_pow,one,abs_one]
    have absOne := (pow_eq_one_iff_of_nonneg (abs_nonneg _) nzero).mp abs
    by_cases nonnegative : 0 ≤ (u : ℝ)
    · exact Or.inl (Units.ext ((abs_of_nonneg nonnegative).symm.trans absOne))
    · refine Or.inr (Units.ext ?_)
      rw [abs_of_neg (lt_of_not_ge nonnegative)] at absOne
      change (u : ℝ) = -1
      linarith
  · rintro (rfl | rfl)
    · exact IsOfFinOrder.one
    · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,by norm_num⟩

noncomputable def isoSO2RotationGroup : Subgroup (ℂ ≃ₗᵢ[ℝ] ℂ) := rotation.range

private noncomputable def isoRealCircleToRotations : IsoRealCircle →+ Additive isoSO2RotationGroup where
  toFun x := Additive.ofMul ⟨rotation (AddCircle.toCircle x), _, rfl⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change rotation (AddCircle.toCircle (0 : IsoRealCircle)) = 1
    rw [AddCircle.toCircle_zero,map_one]
  map_add' x y := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change rotation (AddCircle.toCircle (x+y)) =
      rotation (AddCircle.toCircle x) * rotation (AddCircle.toCircle y)
    rw [AddCircle.toCircle_add,map_mul]

noncomputable def isomorphismsExercise14CircleRotationEquiv :
    IsoRealCircle ≃+ Additive isoSO2RotationGroup := by
  let f := isoRealCircleToRotations
  apply AddEquiv.ofBijective f
  constructor
  · intro x y he
    apply AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0)
    apply rotation_injective
    exact congrArg (fun z : Additive isoSO2RotationGroup => z.toMul.val) he
  · intro A
    obtain ⟨z,hz⟩ := A.toMul.property
    obtain ⟨x,hx⟩ := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).surjective z
    refine ⟨x, ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [AddCircle.homeomorphCircle_apply] at hx
    change rotation (AddCircle.toCircle x) = A.toMul.val
    rw [hx,hz]

theorem isomorphismsExercise14RotationTorsionCount {n : ℕ} (positive : 0 < n) :
    Nat.card {A : isoSO2RotationGroup // A^n = 1} = n := by
  let f := isomorphismsExercise14CircleRotationEquiv
  let e : {x : IsoRealCircle // n • x = 0} ≃ {A : isoSO2RotationGroup // A^n = 1} :=
    { toFun := fun x => ⟨(f x.val).toMul, by
        have h := congrArg f x.property
        rw [map_nsmul, map_zero] at h
        have h' := congrArg (fun w : Additive isoSO2RotationGroup => w.toMul) h
        exact h' ⟩
      invFun := fun A => ⟨f.symm (Additive.ofMul A.val), by
        apply f.injective
        rw [map_nsmul,f.apply_symm_apply,map_zero]
        exact congrArg Additive.ofMul A.property⟩
      left_inv := fun x => Subtype.ext (f.symm_apply_apply x.val)
      right_inv := fun A => Subtype.ext (congrArg Additive.toMul (f.apply_symm_apply (Additive.ofMul A.val))) }
  exact (Nat.card_congr e).symm.trans (isomorphismsExercise14RootCount positive)

end

section

theorem isomorphismsExercise14NeitherRealGroup :
    ¬ Nonempty (IsoRealCircle ≃+ ℝ) ∧ ¬ Nonempty (IsoRealCircle ≃+ Additive ℝˣ) := by
  have preserve {A B : Type} [AddGroup A] [AddGroup B] (e : A ≃+ B) {x : A}
      (h : IsOfFinAddOrder x) : IsOfFinAddOrder (e x) := by
    obtain ⟨n, pos, ann⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,pos,by rw [← map_nsmul,ann,map_zero]⟩
  constructor
  · rintro ⟨e⟩
    have order : addOrderOf ((1/2 : ℝ) : IsoRealCircle) = 2 :=
      AddCircle.addOrderOf_period_div (p := (1 : ℝ)) (by decide)
    have finite : IsOfFinAddOrder ((1/2 : ℝ) : IsoRealCircle) :=
      addOrderOf_pos_iff.mp (order.symm ▸ (by decide : 0 < 2))
    have equality := isomorphismsExercise14RealTorsionZero _ (preserve e finite)
    have halfZero := e.injective (equality.trans (map_zero e).symm)
    exact isomorphismsExercise12HalfNotZero halfZero
  · rintro ⟨e⟩
    let T := {x : IsoRealCircle // IsOfFinAddOrder x}
    let : Infinite T := isomorphismsExercise14InfiniteTorsionPoints
    have signs (x : T) : (e x.val).toMul = 1 ∨ (e x.val).toMul = -1 :=
      (isomorphismsExercise14RealUnitsFiniteOrderExactlySigns _).mp
        (isOfFinAddOrder_ofMul_iff.mp (preserve e x.property))
    let f (x : T) := decide ((e x.val).toMul = 1)
    have inject : Function.Injective f := by
      intro x y he
      apply Subtype.ext
      apply e.injective
      apply Additive.toMul.injective
      rcases signs x with hx | hx <;> rcases signs y with hy | hy
      · exact hx.trans hy.symm
      · change decide ((e x.val).toMul = 1) = decide ((e y.val).toMul = 1) at he
        rw [hx,hy] at he
        norm_num at he
      · change decide ((e x.val).toMul = 1) = decide ((e y.val).toMul = 1) at he
        rw [hx,hy] at he
        norm_num at he
      · exact hx.trans hy.symm
    let : Infinite Bool := Infinite.of_injective f inject
    exact not_finite Bool

theorem isomorphismsExercise14RotationAngle (t : ℝ) :
    (isomorphismsExercise14CircleRotationEquiv (t : IsoRealCircle)).toMul.val =
      rotation (Circle.exp (2 * Real.pi * t)) := by
  change rotation (AddCircle.toCircle (t : IsoRealCircle)) = _
  rw [AddCircle.toCircle_apply_mk,div_one]

end

section

variable {G H : Type*} [Group G] [Group H]

theorem isomorphismsExercise15IntegersNotRationals : ¬ Nonempty (ℤ ≃+ ℚ) := by
  rintro ⟨f⟩
  let q := f 1
  have multiples (x : ℚ) : ∃ k : ℤ, x = (k : ℚ)*q := by
    obtain ⟨k,rfl⟩ := f.surjective x
    refine ⟨k, ?_⟩
    have step := map_zsmul f k (1 : ℤ)
    rw [zsmul_eq_mul, Int.cast_id, mul_one, zsmul_eq_mul] at step
    exact step
  have notzero : q ≠ 0 := by
    intro eq
    obtain ⟨k,hk⟩ := multiples 1
    rw [eq,mul_zero] at hk
    exact one_ne_zero hk
  obtain ⟨m, hm⟩ := multiples (q/2)
  have noninteger : (m : ℚ) = 1/2 := by
    apply mul_right_cancel₀ notzero
    rw [← hm]
    ring
  have int : 2*m = 1 := by exact_mod_cast (show (2 : ℚ)*(m : ℚ) = 1 by rw [noninteger]; norm_num)
  omega

noncomputable def isomorphismsExercise17FiniteMutualEmbeddings [Finite G] [Finite H]
    (f : G →* H) (g : H →* G) (injF : Function.Injective f) (injG : Function.Injective g) : G ≃* H :=
  MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨injF, le_antisymm (Nat.card_le_card_of_injective f injF) (Nat.card_le_card_of_injective g injG)⟩)

abbrev Iso17H := ℕ →₀ ZMod 4
abbrev Iso17G := ZMod 2 × Iso17H

private def iso17DoubleHead : ZMod 2 →+ ZMod 4 where
  toFun x := if x = 0 then 0 else 2
  map_zero' := by decide
  map_add' := by decide

private def iso17Next : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩

def isomorphismsExercise17Shift : Iso17H →+ Iso17G where
  toFun y := (0,y)
  map_zero' := rfl
  map_add' _ _ := Prod.ext (zero_add _).symm rfl

noncomputable def isomorphismsExercise17EmbedHead : Iso17G →+ Iso17H where
  toFun x := Finsupp.single 0 (iso17DoubleHead x.1) + Finsupp.embDomain iso17Next x.2
  map_zero' := by simp
  map_add' x y := by
    change Finsupp.single 0 (iso17DoubleHead (x.1+y.1)) + Finsupp.embDomain iso17Next (x.2+y.2) =
      (Finsupp.single 0 (iso17DoubleHead x.1) + Finsupp.embDomain iso17Next x.2) +
      (Finsupp.single 0 (iso17DoubleHead y.1) + Finsupp.embDomain iso17Next y.2)
    rw [map_add, Finsupp.single_add, Finsupp.embDomain_add]
    abel

theorem isomorphismsExercise17MutualSequenceEmbeddings :
    Function.Injective isomorphismsExercise17Shift ∧ Function.Injective isomorphismsExercise17EmbedHead := by
  refine ⟨fun _ _ h => congrArg Prod.snd h, ?_⟩
  intro x y he
  have zeroNotInRange : (0 : ℕ) ∉ Set.range iso17Next := by
    rintro ⟨k,h⟩
    change k.succ = 0 at h
    omega
  apply Prod.ext
  · have h0 := congrArg (fun z : Iso17H => z 0) he
    change (_ + _ : Iso17H) 0 = (_ + _ : Iso17H) 0 at h0
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.embDomain_of_notMem_range _ _ _ zeroNotInRange, add_zero] at h0
    exact (by decide : Function.Injective iso17DoubleHead) h0
  · ext n
    have hs := congrArg (fun z : Iso17H => z (iso17Next n)) he
    change (_ + _ : Iso17H) (iso17Next n) = (_ + _ : Iso17H) (iso17Next n) at hs
    have nz : iso17Next n ≠ 0 := fun h => zeroNotInRange ⟨n,h⟩
    simpa only [Finsupp.add_apply, Finsupp.single_eq_of_ne nz, zero_add,
      Finsupp.embDomain_apply_self] using hs

private def iso17Half (a : ZMod 4) : ZMod 4 := if a = 2 then 1 else 0

theorem isomorphismsExercise17TwoTorsionSequenceIsDouble (y : Iso17H) (torsion : y + y = 0) :
    ∃ z : Iso17H, z+z=y := by
  refine ⟨Finsupp.mapRange iso17Half (by decide) y, ?_⟩
  ext n
  have e := congrArg (fun z : Iso17H => z n) torsion
  simp only [Finsupp.add_apply, Finsupp.zero_apply] at e
  simp only [Finsupp.add_apply, Finsupp.mapRange_apply]
  exact (by decide : ∀ a : ZMod 4, a+a=0 → iso17Half a+iso17Half a=a) _ e

theorem isomorphismsExercise17SequencesNotIsomorphic : ¬ Nonempty (Iso17G ≃+ Iso17H) := by
  rintro ⟨e⟩
  let x : Iso17G := (1,0)
  have square : x+x=0 := Prod.ext (by decide) (zero_add _)
  have notDouble (y : Iso17G) : y+y ≠ x := fun eq =>
    (by decide : ∀ a : ZMod 2, a+a ≠ 1) y.1 (congrArg Prod.fst eq)
  have sq : e x + e x = 0 := by rw [← map_add, square, map_zero]
  obtain ⟨y,hy⟩ := isomorphismsExercise17TwoTorsionSequenceIsDouble (e x) sq
  obtain ⟨g, rfl⟩ := e.surjective y
  rw [← map_add] at hy
  exact notDouble g (e.injective hy)

end

section

open Subgroup

abbrev Iso16G1 := Multiplicative (ZMod 4 × ZMod 4)
abbrev Iso16G2 := QuaternionGroup 2 × Multiplicative (ZMod 2)

@[ext] structure Iso16G3 where
  i : ZMod 4
  j : ZMod 4
  deriving DecidableEq

private def iso16G3Coords : Iso16G3 ≃ ZMod 4 × ZMod 4 :=
  ⟨fun x => (x.i,x.j), fun p => ⟨p.1,p.2⟩, fun _ => rfl, fun _ => rfl⟩
instance : Fintype Iso16G3 := Fintype.ofEquiv _ iso16G3Coords.symm

private def iso16Sign (j : ZMod 4) : ZMod 4 := if j.val%2=0 then 1 else -1

private theorem iso16SignAdd (i j : ZMod 4) : iso16Sign (i+j) = iso16Sign i*iso16Sign j :=
  (by decide : ∀ i j : ZMod 4, iso16Sign (i+j) = iso16Sign i*iso16Sign j) i j

private def iso16One : Iso16G3 := ⟨0,0⟩
private def iso16Mul (x y : Iso16G3) : Iso16G3 := ⟨x.i+iso16Sign x.j*y.i,x.j+y.j⟩
private def iso16Inv (x : Iso16G3) : Iso16G3 := ⟨-(iso16Sign (-x.j)*x.i),-x.j⟩

instance : Group Iso16G3 where
  one := iso16One
  mul := iso16Mul
  inv := iso16Inv
  mul_assoc x y z := by
    apply Iso16G3.ext
    · change x.i+iso16Sign x.j*y.i+iso16Sign (x.j+y.j)*z.i =
        x.i+iso16Sign x.j*(y.i+iso16Sign y.j*z.i)
      rw [iso16SignAdd]
      ring
    · exact add_assoc _ _ _
  one_mul x := by
    apply Iso16G3.ext
    · change 0+iso16Sign 0*x.i = x.i
      rw [show iso16Sign 0 = 1 by decide,one_mul,zero_add]
    · exact zero_add _
  mul_one x := by
    apply Iso16G3.ext
    · change x.i+iso16Sign x.j*0 = x.i
      rw [mul_zero,add_zero]
    · exact add_zero _
  inv_mul_cancel x := by
    apply Iso16G3.ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _

private def iso16SquareCount (U : Type*) [Group U] [Fintype U] [DecidableEq U] : ℕ :=
  (Finset.univ.image fun x : U => x^2).card

private noncomputable def iso16OrderProfile (U : Type*) [Group U] [Fintype U] (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : U => orderOf x = k)).card

private theorem iso16ProfileOfExponentFour {U : Type*} [Group U] [Fintype U] [DecidableEq U]
    (card : Fintype.card U = 16) (two : (Finset.univ.filter fun x : U => x^2 = 1).card = 4)
    (four : ∀ x : U, x^4 = 1) :
    iso16OrderProfile U 1 = 1 ∧ iso16OrderProfile U 2 = 3 ∧ iso16OrderProfile U 4 = 12 := by
  classical
  have twoIff (x : U) : orderOf x = 2 ↔ x^2 = 1 ∧ x ≠ 1 := by
    constructor
    · intro e
      refine ⟨?_,fun h => ?_⟩
      · have p := pow_orderOf_eq_one x
        rwa [e] at p
      · rw [h,orderOf_one] at e
        contradiction
    · exact fun ⟨a,b⟩ => orderOf_eq_prime (p := 2) a b
  have fourIff (x : U) : orderOf x = 4 ↔ x^2 ≠ 1 := by
    have d := orderOf_dvd_of_pow_eq_one (four x)
    have cases : orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 4 := by
      have le := Nat.le_of_dvd (by decide : 0 < 4) d
      have fin : ∀ n : Fin 5, n.val ∣ 4 → n.val = 1 ∨ n.val = 2 ∨ n.val = 4 := by decide
      exact fin ⟨_,Nat.lt_succ_of_le le⟩ d
    constructor
    · intro e sq
      have e' := orderOf_dvd_of_pow_eq_one sq
      rw [e] at e'
      exact (by decide : ¬ (4 : ℕ) ∣ 2) e'
    · intro sq
      rcases cases with a | b | c
      · exact (sq (by rw [orderOf_eq_one_iff.mp a,one_pow])).elim
      · exact (sq ((twoIff x).mp b).1).elim
      · exact c
  have oneSet : (Finset.univ.filter fun x : U => orderOf x = 1) = {1} := by
    ext x
    simp [orderOf_eq_one_iff]
  have twoSet : (Finset.univ.filter fun x : U => orderOf x = 2) =
      (Finset.univ.filter fun x : U => x^2 = 1).erase 1 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, twoIff, and_comm]
  have fourSet : (Finset.univ.filter fun x : U => orderOf x = 4) =
      Finset.univ.filter (fun x : U => ¬ x^2 = 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fourIff]
  have goalOne : iso16OrderProfile U 1 = 1 := by
    unfold iso16OrderProfile
    rw [oneSet,Finset.card_singleton]
  have goalTwo : iso16OrderProfile U 2 = 3 := by
    unfold iso16OrderProfile
    rw [twoSet, Finset.card_erase_of_mem (by simp), two]
  have goalFour : iso16OrderProfile U 4 = 12 := by
    unfold iso16OrderProfile
    rw [fourSet]
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset U)) (fun x => x^2 = 1)
    rw [Finset.card_univ, card, two] at h
    omega
  exact ⟨goalOne,goalTwo,goalFour⟩

theorem isomorphismsExercise16ThreeGroupsEqualOrderProfiles :
    (iso16OrderProfile Iso16G1 1 = 1 ∧ iso16OrderProfile Iso16G1 2 = 3 ∧ iso16OrderProfile Iso16G1 4 = 12) ∧
    (iso16OrderProfile Iso16G2 1 = 1 ∧ iso16OrderProfile Iso16G2 2 = 3 ∧ iso16OrderProfile Iso16G2 4 = 12) ∧
    (iso16OrderProfile Iso16G3 1 = 1 ∧ iso16OrderProfile Iso16G3 2 = 3 ∧ iso16OrderProfile Iso16G3 4 = 12) := by
  exact ⟨iso16ProfileOfExponentFour (by decide) (by decide) (by decide),
    iso16ProfileOfExponentFour (by decide) (by decide) (by decide),
    iso16ProfileOfExponentFour (by decide) (by decide) (by decide)⟩

theorem isomorphismsExercise16SemidirectSquareFormula (x : Iso16G3) :
    x^2 = if x.j.val%2=0 then ⟨2*x.i,0⟩ else ⟨0,2⟩ :=
  (by decide : ∀ x : Iso16G3, x^2 = if x.j.val%2=0 then ⟨2*x.i,0⟩ else ⟨0,2⟩) x

private theorem iso16SquareCountAsRange {U : Type*} [Group U] [Fintype U] [DecidableEq U] :
    iso16SquareCount U = Nat.card (Set.range fun x : U => x^2) := by
  have same : ↑(Finset.univ.image fun x : U => x^2) = Set.range (fun x : U => x^2) := by simp
  rw [← same]
  change iso16SquareCount U = Nat.card (Finset.univ.image fun x : U => x^2)
  rw [Nat.card_eq_finsetCard]
  rfl

private theorem iso16SquaresInvariant {A B : Type*} [Group A] [Group B]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (e : A ≃* B) :
    iso16SquareCount A = iso16SquareCount B := by
  rw [iso16SquareCountAsRange,iso16SquareCountAsRange]
  apply Nat.card_congr
  refine
    { toFun := fun x => ⟨e x.val, ?_⟩
      invFun := fun y => ⟨e.symm y.val, ?_⟩
      left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (e.apply_symm_apply _) }
  · obtain ⟨a, ha⟩ := x.property
    change a^2 = x.val at ha
    exact ⟨e a, (map_pow e a 2).symm.trans (congrArg e ha)⟩
  · obtain ⟨b, hb⟩ := y.property
    change b^2 = y.val at hb
    exact ⟨e.symm b, (map_pow e.symm b 2).symm.trans (congrArg e.symm hb)⟩

theorem isomorphismsExercise16NoneIsomorphic :
    ¬ Nonempty (Iso16G1 ≃* Iso16G2) ∧ ¬ Nonempty (Iso16G1 ≃* Iso16G3) ∧
    ¬ Nonempty (Iso16G2 ≃* Iso16G3) := by
  have not2 : ¬ ∀ x y : Iso16G2, x*y = y*x := by decide
  have not3 : ¬ ∀ x y : Iso16G3, x*y = y*x := by decide
  have ab (x y : Iso16G1) : x*y = y*x := mul_comm _ _
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e⟩
    exact not2 (fun x y => by simpa only [map_mul,e.apply_symm_apply] using congrArg e (ab (e.symm x) (e.symm y)))
  · rintro ⟨e⟩
    exact not3 (fun x y => by simpa only [map_mul,e.apply_symm_apply] using congrArg e (ab (e.symm x) (e.symm y)))
  · rintro ⟨e⟩
    exact (by decide : iso16SquareCount Iso16G2 ≠ iso16SquareCount Iso16G3) (iso16SquaresInvariant e)

private theorem iso16CentreCount {U : Type*} [Group U] [Fintype U] [DecidableEq U] :
    Nat.card (center U) = (Finset.univ.filter fun x : U => ∀ y : U, y * x = x * y).card := by
  have e : (center U : Set U) = ↑(Finset.univ.filter fun x : U => ∀ y : U, y*x = x*y) := by
    ext x
    simp [Subgroup.mem_center_iff]
  exact (congrArg Set.ncard e).trans (Set.ncard_coe_finset _)

theorem isomorphismsExercise16SquaresAndCentres :
    iso16SquareCount Iso16G2 = 2 ∧ iso16SquareCount Iso16G3 = 3 ∧
    Nat.card (center Iso16G2) = 4 ∧ Nat.card (center Iso16G3) = 4 := by
  rw [iso16CentreCount, iso16CentreCount]
  exact ⟨by decide,by decide,by decide,by decide⟩

end

section

structure Iso16SmallModel where
  carrier : Type
  group : Group carrier
  enumeration : Fintype carrier
  equality : DecidableEq carrier

private def iso16Model (U : Type) [Group U] [Fintype U] [DecidableEq U] : Iso16SmallModel :=
  ⟨U,inferInstance,inferInstance,inferInstance⟩

private abbrev Iso16C (n : ℕ) := Multiplicative (ZMod n)

def isomorphismsExercise16SmallOrderModels : ℕ → List Iso16SmallModel
  | 0 => []
  | 1 => [iso16Model (Iso16C 1)]
  | 2 => [iso16Model (Iso16C 2)]
  | 3 => [iso16Model (Iso16C 3)]
  | 4 => [iso16Model (Iso16C 4), iso16Model (Iso16C 2 × Iso16C 2)]
  | 5 => [iso16Model (Iso16C 5)]
  | 6 => [iso16Model (Iso16C 6), iso16Model (DihedralGroup 3)]
  | 7 => [iso16Model (Iso16C 7)]
  | 8 => [iso16Model (Iso16C 8), iso16Model (Iso16C 4 × Iso16C 2),
      iso16Model (Iso16C 2 × Iso16C 2 × Iso16C 2), iso16Model (DihedralGroup 4),
      iso16Model (QuaternionGroup 2)]
  | 9 => [iso16Model (Iso16C 9), iso16Model (Iso16C 3 × Iso16C 3)]
  | 10 => [iso16Model (Iso16C 10), iso16Model (DihedralGroup 5)]
  | 11 => [iso16Model (Iso16C 11)]
  | 12 => [iso16Model (Iso16C 12), iso16Model (Iso16C 6 × Iso16C 2),
      iso16Model (alternatingGroup (Fin 4)), iso16Model (DihedralGroup 6),
      iso16Model (QuaternionGroup 3)]
  | 13 => [iso16Model (Iso16C 13)]
  | 14 => [iso16Model (Iso16C 14), iso16Model (DihedralGroup 7)]
  | 15 => [iso16Model (Iso16C 15)]
  | _ => []

private def iso16OrderTest {U : Type} [Group U] (x : U) (n : ℕ) : Prop :=
  x^n = 1 ∧ ∀ k : Fin n, 0 < k.val → x^k.val ≠ 1

private instance {U : Type} [Group U] [DecidableEq U] (x : U) (n : ℕ) :
    Decidable (iso16OrderTest x n) := by
  unfold iso16OrderTest
  infer_instance

private theorem iso16OrderTestIff {U : Type} [Group U] (x : U) {n : ℕ} (pos : 0 < n) :
    iso16OrderTest x n ↔ orderOf x = n := by
  rw [orderOf_eq_iff pos]
  constructor
  · intro test
    exact ⟨test.1,fun m hlt hm => test.2 ⟨m,hlt⟩ hm⟩
  · intro test
    exact ⟨test.1,fun k hk => test.2 k.val k.isLt hk⟩

private def iso16ModelOrderCount (M : Iso16SmallModel) (n : ℕ) : ℕ := by
  let : Group M.carrier := M.group
  let : Fintype M.carrier := M.enumeration
  let : DecidableEq M.carrier := M.equality
  exact (Finset.univ.filter fun x : M.carrier => iso16OrderTest x n).card

private def iso16SmallSignature (M : Iso16SmallModel) : List ℕ :=
  [2,3,4,6,12].map (iso16ModelOrderCount M)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
theorem isomorphismsExercise16OrderTwelveSpecificDistinctions :
    (isomorphismsExercise16SmallOrderModels 12).map iso16SmallSignature =
      [[1,2,2,2,4],[3,2,0,6,0],[3,8,0,0,0],[7,2,0,2,0],[1,2,6,2,0]] := by
  decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private theorem iso16SmallSignatureNodup :
    ∀ n : Fin 16, ((isomorphismsExercise16SmallOrderModels n.val).map iso16SmallSignature).Nodup := by
  decide

private theorem iso16SmallModelCountExact (M : Iso16SmallModel) (n : ℕ) (pos : 0 < n) :
    iso16ModelOrderCount M n = Nat.card {x : M.carrier // @orderOf M.carrier M.group.toMonoid x = n} := by
  let : Group M.carrier := M.group
  let : Fintype M.carrier := M.enumeration
  let : DecidableEq M.carrier := M.equality
  let S := Finset.univ.filter fun x : M.carrier => iso16OrderTest x n
  have eq : (S : Set M.carrier) = {x | orderOf x = n} := by
    ext x
    simp [S,iso16OrderTestIff x pos]
  exact (Set.ncard_coe_finset S).symm.trans (congrArg Set.ncard eq)

private theorem iso16SmallOrderCountTransport {U : Type} [Group U] (M : Iso16SmallModel)
    (e : @MulEquiv U M.carrier _ M.group.toMul) (n : ℕ) (pos : 0 < n) :
    Nat.card {x : U // orderOf x = n} = iso16ModelOrderCount M n := by
  rw [iso16SmallModelCountExact M n pos]
  let : Group M.carrier := M.group
  exact Nat.card_congr (e.toEquiv.subtypeEquiv (fun x => by
    change orderOf x = n ↔ orderOf (e x) = n
    rw [MulEquiv.orderOf_eq]))

theorem isomorphismsExercise16MinimalGivenSmallOrderClassification
    (classification : ∀ (U : Type) [Group U] [Finite U], Nat.card U < 16 →
      ∃ M ∈ isomorphismsExercise16SmallOrderModels (Nat.card U),
        Nonempty (@MulEquiv U M.carrier _ M.group.toMul))
    {G H : Type} [Group G] [Group H] [Finite G] [Finite H] (small : Nat.card G < 16) (same : Nat.card G = Nat.card H)
    (sameProfile : ∀ n : ℕ, Nat.card {g : G // orderOf g = n} = Nat.card {h : H // orderOf h = n}) :
    Nonempty (G ≃* H) := by
  obtain ⟨A,hA,⟨ea⟩⟩ := classification G small
  obtain ⟨B,hB,⟨eb⟩⟩ := classification H (same ▸ small)
  rw [← same] at hB
  have eq : iso16SmallSignature A = iso16SmallSignature B := by
    unfold iso16SmallSignature
    apply List.map_congr_left
    intro n hn
    have positive : ∀ k ∈ ([2,3,4,6,12] : List ℕ), 0 < k := by simp
    have pos := positive n hn
    rw [← iso16SmallOrderCountTransport A ea n pos, ← iso16SmallOrderCountTransport B eb n pos]
    exact sameProfile n
  have modelsEq := List.inj_on_of_nodup_map (iso16SmallSignatureNodup ⟨Nat.card G,small⟩) hA hB eq
  subst B
  let : Group A.carrier := A.group
  exact ⟨ea.trans eb.symm⟩

end

end Arche.Lessons.Homomorphisms.Isomorphisms
