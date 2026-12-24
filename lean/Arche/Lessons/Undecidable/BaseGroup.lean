import Arche.Lessons.Undecidable.FreeSubgroups

/-! Steps 1 and 2 of grp.undecidable.novikov-boone.proof: the group `K = ⟨x, y, t | xy = yx⟩`, the
elements `t(r, s)`, and the subgroups `K(a, b; p, q)`. -/
namespace Arche.Lessons.Undecidable.BaseGroup
open Monoid CoprodI FreeSubgroups
open scoped Classical

/-- The factors of `K`: the group `ℤ²` for `false` and `⟨t⟩` for `true`. -/
abbrev Fac : Bool → Type
  | false => Multiplicative (ℤ × ℤ)
  | true => Multiplicative ℤ

instance : ∀ s, Group (Fac s)
  | false => inferInstanceAs (Group (Multiplicative (ℤ × ℤ)))
  | true => inferInstanceAs (Group (Multiplicative ℤ))

/-- The free product of `ℤ² = ⟨x, y⟩` and `⟨t⟩`. -/
abbrev K := CoprodI Fac

/-- The element `x^r y^s`. -/
def xy (r s : ℤ) : K := of (i := false) (Multiplicative.ofAdd (r, s))
def tt (k : ℤ) : K := of (i := true) (Multiplicative.ofAdd k)

lemma xy_mul (r s r' s' : ℤ) : xy r s * xy r' s' = xy (r + r') (s + s') := by
  simp only [xy, ← map_mul]; rfl
lemma xy_zero : xy 0 0 = 1 := map_one _
lemma xy_inv (r s : ℤ) : (xy r s)⁻¹ = xy (-r) (-s) := by simp only [xy, ← map_inv]; rfl
lemma xy_pow (r s : ℤ) (n : ℕ) : xy r s ^ n = xy (n * r) (n * s) := by
  induction n with
  | zero => simp [xy_zero]
  | succ n ih => rw [pow_succ, ih, xy_mul]; push_cast; ring_nf
lemma tt_zpow (k : ℤ) : tt 1 ^ k = tt k := by
  simp only [tt, ← map_zpow]
  congr 1
  have := (ofAdd_zsmul k (1 : ℤ)).symm
  rwa [smul_eq_mul, mul_one] at this

/-- `t(r, s) = x⁻ʳ y⁻ˢ t xʳ yˢ`. -/
def T (j : ℤ × ℤ) : K := (xy j.1 j.2)⁻¹ * tt 1 * xy j.1 j.2

/-- A homomorphism from `K` is given by two commuting elements and a third element. -/
def out {H : Type*} [Group H] (X Y Z : H) (h : Commute X Y) : K →* H :=
  CoprodI.lift fun
    | false => {
        toFun := fun p => X ^ p.toAdd.1 * Y ^ p.toAdd.2
        map_one' := by simp
        map_mul' := fun p q => by
          have := ((h.zpow_zpow q.toAdd.1 p.toAdd.2)).eq
          simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
          rw [mul_assoc, ← mul_assoc (X ^ q.toAdd.1), this]
          simp only [mul_assoc] }
    | true => zpowersHom H Z

section out
variable {H : Type*} [Group H] {X Y Z : H} (h : Commute X Y)
@[simp] lemma out_xy (r s : ℤ) : out X Y Z h (xy r s) = X ^ r * Y ^ s := CoprodI.lift_of _ _
@[simp] lemma out_tt (k : ℤ) : out X Y Z h (tt k) = Z ^ k := CoprodI.lift_of _ _
end out

lemma ext {H : Type*} [Group H] {f g : K →* H} (hx : f (xy 1 0) = g (xy 1 0))
    (hy : f (xy 0 1) = g (xy 0 1)) (ht : f (tt 1) = g (tt 1)) : f = g := by
  apply CoprodI.ext_hom
  rintro (_ | _)
  · refine MonoidHom.ext fun p => ?_
    change Multiplicative (ℤ × ℤ) at p
    have e : (of (i := false) p : K) = xy 1 0 ^ (p.toAdd.1) * xy 0 1 ^ (p.toAdd.2) := by
      have z (r s k : ℤ) : xy r s ^ k = xy (k * r) (k * s) := by
        obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
        · rw [zpow_natCast, xy_pow]
        · rw [zpow_neg, zpow_natCast, xy_pow, xy_inv]; ring_nf
      rw [z, z, xy_mul]; simp only [mul_one, mul_zero, add_zero, zero_add]; rfl
    simp only [MonoidHom.comp_apply, e, map_mul, map_zpow, hx, hy]
  · refine MonoidHom.ext_mint ?_
    exact ht

/-! ### Step 1 -/
/-- The elements `t(r, s)` are a basis of a free subgroup. -/
theorem free : Function.Injective (FreeGroup.lift T) := by
  refine test (z := fun _ : ℤ × ℤ => tt 1) (g := fun j => xy j.1 j.2) ?_
  intro j l hjl k k' hk hk'
  have ofAdd_ne {k : ℤ} (h : k ≠ 0) : Multiplicative.ofAdd k ≠ 1 :=
    fun e => h (Multiplicative.ofAdd.injective e)
  have e (k : ℤ) (hk : k ≠ 0) : red (tt 1 ^ k) = [⟨true, Multiplicative.ofAdd k⟩] := by
    rw [tt_zpow]; exact red_of (ofAdd_ne hk)
  have m : red (xy j.1 j.2 * (xy l.1 l.2)⁻¹) =
      [⟨false, Multiplicative.ofAdd (j.1 - l.1, j.2 - l.2)⟩] := by
    rw [xy_inv, xy_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]
    apply red_of
    intro h
    have := Prod.ext_iff.mp (Multiplicative.ofAdd.injective h)
    exact hjl (Prod.ext (sub_eq_zero.mp this.1) (sub_eq_zero.mp this.2))
  rw [e k hk, e k' hk', m]
  simp

section basis
variable {J : Type*} (S : Set J)

/-- The homomorphism that keeps the letters of `S` and sends the others to `1`. -/
noncomputable def keep : FreeGroup J →* FreeGroup J :=
  FreeGroup.lift fun j => if j ∈ S then FreeGroup.of j else 1

lemma keep_eq {g : FreeGroup J} (h : g ∈ Subgroup.closure (FreeGroup.of '' S)) :
    keep S g = g := by
  induction h using Subgroup.closure_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; simp [keep, hj]
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  | inv x _ hx => rw [map_inv, hx]

lemma keep_mem {S' : Set J} {g : FreeGroup J} (h : g ∈ Subgroup.closure (FreeGroup.of '' S')) :
    keep S g ∈ Subgroup.closure (FreeGroup.of '' (S ∩ S')) := by
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    by_cases h : j ∈ S
    · simp only [keep, FreeGroup.lift_apply_of, h, ite_true]
      exact Subgroup.subset_closure ⟨j, ⟨h, hj⟩, rfl⟩
    · simp [keep, h, one_mem]
  | one => simp [one_mem]
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  | inv x _ hx => rw [map_inv]; exact inv_mem hx
end basis

/-- The subgroup that is generated by the `t(r, s)` with `(r, s)` in a set. The free group `F` is
`Cl univ`. -/
def Cl (S : Set (ℤ × ℤ)) : Subgroup K := Subgroup.closure (T '' S)

lemma Cl_eq (S : Set (ℤ × ℤ)) :
    Cl S = (Subgroup.closure (FreeGroup.of '' S)).map (FreeGroup.lift T) := by
  rw [MonoidHom.map_closure, Set.image_image]; simp [Cl]

lemma T_mem (S : Set (ℤ × ℤ)) {j : ℤ × ℤ} (h : j ∈ S) : T j ∈ Cl S :=
  Subgroup.subset_closure ⟨j, h, rfl⟩

lemma T_mem_iff (S : Set (ℤ × ℤ)) (j : ℤ × ℤ) : T j ∈ Cl S ↔ j ∈ S := by
  refine ⟨fun h => ?_, T_mem S⟩
  rw [Cl_eq] at h
  obtain ⟨g, hg, e⟩ := h
  have : g = FreeGroup.of j := free (by rw [e, FreeGroup.lift_apply_of])
  by_contra hj
  have h1 := keep_eq S hg
  rw [this] at h1
  simp only [keep, FreeGroup.lift_apply_of, hj, ite_false] at h1
  have h2 := congrArg (FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ)) h1
  rw [map_one, FreeGroup.lift_apply_of] at h2
  exact absurd h2 (by decide)

/-- Subgroups that are generated by parts of a basis meet in the subgroup that is generated by the
common elements. -/
lemma Cl_inf (S S' : Set (ℤ × ℤ)) : Cl S ⊓ Cl S' ≤ Cl (S ∩ S') := by
  rintro k ⟨h, h'⟩
  rw [Cl_eq] at h h' ⊢
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', e⟩ := h'
  obtain rfl : g' = g := free e
  exact ⟨g', by rw [← keep_eq S hg]; exact keep_mem S hg', rfl⟩

lemma Cl_mono {S S' : Set (ℤ × ℤ)} (h : S ⊆ S') : Cl S ≤ Cl S' :=
  Subgroup.closure_mono (Set.image_mono h)

/-- The exponent sums of `x` and `y`. -/
def sums : K →* Multiplicative (ℤ × ℤ) :=
  out (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) 1 (Commute.all _ _)

lemma sums_xy (r s : ℤ) : sums (xy r s) = Multiplicative.ofAdd (r, s) := by
  rw [sums, out_xy, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]; simp

lemma sums_tt (k : ℤ) : sums (tt k) = 1 := by rw [sums, out_tt, one_zpow]

/-- An element of `K` is in `F` exactly if both exponent sums are `0`. -/
lemma mem_F (k : K) : k ∈ Cl Set.univ ↔ sums k = 1 := by
  constructor
  · intro h
    have : Cl Set.univ ≤ sums.ker := by
      rw [Cl, Subgroup.closure_le]
      rintro _ ⟨j, -, rfl⟩
      simp [T, MonoidHom.mem_ker, sums_tt]
    exact this h
  · have conj (r s : ℤ) (f : K) (hf : f ∈ Cl Set.univ) :
        xy r s * f * (xy r s)⁻¹ ∈ Cl Set.univ := by
      have : Cl Set.univ ≤ (Cl Set.univ).comap (MulAut.conj (xy r s)).toMonoidHom := by
        conv_lhs => rw [Cl]
        rw [Subgroup.closure_le]
        rintro _ ⟨j, -, rfl⟩
        have e : xy r s * T j * (xy r s)⁻¹ = T (j.1 - r, j.2 - s) := by
          have h1 : xy (j.1 - r) (j.2 - s) = xy j.1 j.2 * (xy r s)⁻¹ := by
            rw [xy_inv, xy_mul]; rfl
          simp only [T, h1, mul_inv_rev, inv_inv, mul_assoc]
        change xy r s * T j * (xy r s)⁻¹ ∈ Cl Set.univ
        rw [e]; exact T_mem _ trivial
      exact this hf
    have split : ∃ f ∈ Cl Set.univ, ∃ r s, k = f * xy r s := by
      induction k using CoprodI.induction_left with
      | one => exact ⟨1, one_mem _, 0, 0, by rw [xy_zero, mul_one]⟩
      | @mul i m k ih =>
        obtain ⟨f, hf, r, s, rfl⟩ := ih
        cases i
        · change Multiplicative (ℤ × ℤ) at m
          refine ⟨xy m.toAdd.1 m.toAdd.2 * f * (xy m.toAdd.1 m.toAdd.2)⁻¹, conj _ _ f hf,
            m.toAdd.1 + r, m.toAdd.2 + s, ?_⟩
          rw [← xy_mul]
          simp only [mul_assoc, inv_mul_cancel_left]
          rfl
        · change Multiplicative ℤ at m
          refine ⟨tt m.toAdd * f, mul_mem ?_ hf, r, s, by rw [mul_assoc]; rfl⟩
          rw [← tt_zpow]
          apply zpow_mem
          have := T_mem Set.univ (j := (0, 0)) trivial
          simpa [T, xy_zero] using this
    obtain ⟨f, hf, r, s, rfl⟩ := split
    intro h
    have hf' : sums f = 1 := by
      have : Cl Set.univ ≤ sums.ker := by
        rw [Cl, Subgroup.closure_le]
        rintro _ ⟨j, -, rfl⟩
        simp [T, MonoidHom.mem_ker, sums_tt]
      exact this hf
    rw [map_mul, hf', one_mul, sums_xy] at h
    have := Prod.ext_iff.mp (Multiplicative.ofAdd.injective h)
    have h1 : r = 0 := this.1
    have h2 : s = 0 := this.2
    rw [h1, h2, xy_zero, mul_one]
    exact hf

/-- Replace `x` and `y` by their powers. -/
def power (p q : ℕ) : K →* K := out (xy p 0) (xy 0 q) (tt 1) (by
  rw [Commute, SemiconjBy, xy_mul, xy_mul, add_comm, add_comm (0 : ℤ) (q : ℤ)])

lemma zpow_xy (r s k : ℤ) : xy r s ^ k = xy (k * r) (k * s) := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, xy_pow]
  · rw [zpow_neg, zpow_natCast, xy_pow, xy_inv]; ring_nf

lemma power_xy (p q : ℕ) (r s : ℤ) : power p q (xy r s) = xy (r * p) (s * q) := by
  rw [power, out_xy, zpow_xy, zpow_xy, xy_mul]; simp

lemma power_tt (p q : ℕ) (k : ℤ) : power p q (tt k) = tt k := by
  rw [power, out_tt, tt_zpow]

/-- `⟨t, x^p, y^q⟩` is the free product of `⟨x^p, y^q⟩` and `⟨t⟩`: reduced sequences are carried to
reduced sequences. -/
lemma power_injective {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) : Function.Injective (power p q) := by
  rw [injective_iff_map_eq_one]
  intro k hk
  let f : (Σ s, Fac s) → Σ s, Fac s
    | ⟨false, m⟩ => ⟨false, Multiplicative.ofAdd
        ((Multiplicative.toAdd (α := ℤ × ℤ) m).1 * p, (Multiplicative.toAdd (α := ℤ × ℤ) m).2 * q)⟩
    | ⟨true, m⟩ => ⟨true, m⟩
  have h1 (l) : (f l).1 = l.1 := by rcases l with ⟨_ | _, m⟩ <;> rfl
  have h2 (l) (h : l.2 ≠ 1) : (f l).2 ≠ 1 := by
    rcases l with ⟨_ | _, m⟩
    · intro e
      have := Prod.ext_iff.mp (Multiplicative.ofAdd.injective e)
      simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero, Nat.cast_eq_zero, hp, hq,
        or_false] at this
      exact h (Multiplicative.toAdd.injective (Prod.ext this.1 this.2))
    · exact h
  have h3 (l : Σ s, Fac s) : power p q (of l.2) = of (f l).2 := by
    rcases l with ⟨_ | _, m⟩
    · exact power_xy p q _ _
    · exact power_tt p q _
  have e : power p q k = (((red k).map f).map fun l => of l.2).prod := by
    conv_lhs => rw [← prod_red k]
    rw [map_list_prod, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun l _ => h3 l
  have := red_prod ((red k).map f) (by
    intro l hl
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
    exact h2 a (red_ne_one k a ha)) (by
    rw [Chain, List.isChain_map]
    simpa only [h1] using red_chain k)
  rw [← e, hk, red_one] at this
  by_contra hne
  exact red_ne_nil hne (List.map_eq_nil_iff.mp this.symm)

/-- The homomorphism `K → K` with the image `K(a, b; p, q)` that sends `t`, `x`, `y` to `t(a, b)`,
`x^p`, `y^q`. -/
def ψ (a b : ℤ) (p q : ℕ) : K →* K := (MulAut.conj (xy a b)⁻¹).toMonoidHom.comp (power p q)

section ψ
variable (a b : ℤ) (p q : ℕ)

lemma ψ_apply (k : K) : ψ a b p q k = (xy a b)⁻¹ * power p q k * xy a b := by simp [ψ]

lemma ψ_xy (r s : ℤ) : ψ a b p q (xy r s) = xy (r * p) (s * q) := by
  rw [ψ_apply, power_xy, xy_inv, xy_mul, xy_mul]; congr 1 <;> ring
lemma ψ_t : ψ a b p q (tt 1) = T (a, b) := by rw [ψ_apply, power_tt, T]

lemma ψ_T (u v : ℤ) : ψ a b p q (T (u, v)) = T (a + u * p, b + v * q) := by
  have : xy (a + u * p) (b + v * q) = xy a b * xy (u * p) (v * q) := (xy_mul _ _ _ _).symm
  rw [T, map_mul, map_mul, map_inv, ψ_xy, ψ_t, T, T, this]
  group

variable {p q} (hp : p ≠ 0) (hq : q ≠ 0)
include hp hq

lemma ψ_injective : Function.Injective (ψ a b p q) :=
  (MulAut.conj (xy a b)⁻¹).injective.comp (power_injective hp hq)

/-- `K(a, b; p, q) ∩ F` is generated by the elements `t(a + up, b + vq)`, and for a subgroup that is
generated by a part of the basis the same holds with the common elements. -/
theorem ψ_mem (S : Set (ℤ × ℤ)) (k : K) :
    ψ a b p q k ∈ Cl S ↔ k ∈ Cl {j : ℤ × ℤ | (a + j.1 * p, b + j.2 * q) ∈ S} := by
  have image (S' : Set (ℤ × ℤ)) : (Cl S').map (ψ a b p q) =
      Cl ((fun j => (a + j.1 * p, b + j.2 * q)) '' S') := by
    rw [Cl, MonoidHom.map_closure, Set.image_image, Cl, Set.image_image]
    congr 1
    exact Set.image_congr fun j _ => ψ_T a b p q j.1 j.2
  constructor
  · intro h
    have hs : sums (ψ a b p q k) = 1 := (mem_F _).mp (Cl_mono (Set.subset_univ _) h)
    have hk : k ∈ Cl Set.univ := by
      rw [mem_F]
      let M : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) :=
        AddMonoidHom.toMultiplicative
          ((AddMonoidHom.mulRight (p : ℤ)).prodMap (AddMonoidHom.mulRight (q : ℤ)))
      have e : sums.comp (ψ a b p q) = M.comp sums := by
        apply ext
        · simp only [MonoidHom.comp_apply, ψ_xy, sums_xy]; rfl
        · simp only [MonoidHom.comp_apply, ψ_xy, sums_xy]; rfl
        · simp [T, ψ_t, sums_tt]
      have h' : M (sums k) = 1 := (DFunLike.congr_fun e k).symm.trans hs
      have := Prod.ext_iff.mp (Multiplicative.ofAdd.injective h')
      have h1 : (sums k).toAdd.1 * (p : ℤ) = 0 := this.1
      have h2 : (sums k).toAdd.2 * (q : ℤ) = 0 := this.2
      simp only [mul_eq_zero, Nat.cast_eq_zero, hp, hq, or_false] at h1 h2
      exact Multiplicative.toAdd.injective (Prod.ext h1 h2)
    have h2 : ψ a b p q k ∈ Cl ((fun j : ℤ × ℤ => (a + j.1 * p, b + j.2 * q)) '' Set.univ) := by
      rw [← image]; exact ⟨k, hk, rfl⟩
    have h3 := Cl_inf _ _ ⟨h, h2⟩
    have h4 : S ∩ (fun j : ℤ × ℤ => (a + j.1 * p, b + j.2 * q)) '' Set.univ ⊆
        (fun j : ℤ × ℤ => (a + j.1 * p, b + j.2 * q)) ''
          {j : ℤ × ℤ | (a + j.1 * p, b + j.2 * q) ∈ S} := by
      rintro _ ⟨h, j, -, rfl⟩
      exact ⟨j, h, rfl⟩
    have h5 := Cl_mono h4 h3
    rw [← image] at h5
    obtain ⟨k', hk', e⟩ := h5
    rwa [← ψ_injective a b hp hq e]
  · intro h
    have : ψ a b p q k ∈ (Cl {j : ℤ × ℤ | (a + j.1 * p, b + j.2 * q) ∈ S}).map (ψ a b p q) := ⟨k, h, rfl⟩
    rw [image] at this
    exact Cl_mono (by rintro _ ⟨j, hj, rfl⟩; exact hj) this
end ψ

end Arche.Lessons.Undecidable.BaseGroup
