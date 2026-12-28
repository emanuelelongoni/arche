import Mathlib

/-!
Certificates for worked solutions of the exercises on the abelianisation technique
(`x.tech.abelianise.04` to `x.tech.abelianise.11`).
-/

namespace Arche.Lessons.Sol.L8.B43

open scoped commutatorElement

/-! ### Exercise 4 -/

/-- The relators `a^2 b^3` and `a^3 b^5`. -/
def rels4 : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 2 * FreeGroup.of 1 ^ 3, FreeGroup.of 0 ^ 3 * FreeGroup.of 1 ^ 5}

/-- x.tech.abelianise.04.solution -/
theorem presented_trivial : Subsingleton (PresentedGroup rels4) := by
  have key : ∀ x : PresentedGroup rels4, x = 1 := by
    set a : PresentedGroup rels4 := PresentedGroup.of 0 with ha
    set b : PresentedGroup rels4 := PresentedGroup.of 1 with hb
    have h1 : a ^ 2 * b ^ 3 = 1 := by
      have := PresentedGroup.one_of_mem (rels := rels4)
        (x := FreeGroup.of 0 ^ 2 * FreeGroup.of 1 ^ 3) (by simp [rels4])
      simp only [map_mul, map_pow] at this
      exact this
    have h2 : a ^ 3 * b ^ 5 = 1 := by
      have := PresentedGroup.one_of_mem (rels := rels4)
        (x := FreeGroup.of 0 ^ 3 * FreeGroup.of 1 ^ 5) (by simp [rels4])
      simp only [map_mul, map_pow] at this
      exact this
    have h3 : a ^ 2 = (b ^ 3)⁻¹ := eq_inv_of_mul_eq_one_left h1
    have h4 : a ^ 3 = (b ^ 5)⁻¹ := eq_inv_of_mul_eq_one_left h2
    have h5 : a = (b ^ 2)⁻¹ := by
      have : a = a ^ 3 * (a ^ 2)⁻¹ := by group
      rw [this, h3, h4]; group
    have h6 : b = 1 := by
      rw [h5] at h1
      have : ((b ^ 2)⁻¹) ^ 2 * b ^ 3 = b⁻¹ := by group
      rw [this] at h1
      exact inv_eq_one.mp h1
    have h7 : a = 1 := by rw [h5, h6]; simp
    intro x
    have : x ∈ (⊥ : Subgroup (PresentedGroup rels4)) := by
      have hle : Subgroup.closure (Set.range (PresentedGroup.of (rels := rels4))) ≤ ⊥ := by
        rw [Subgroup.closure_le]
        rintro y ⟨i, rfl⟩
        fin_cases i
        · exact Subgroup.mem_bot.mpr h7
        · exact Subgroup.mem_bot.mpr h6
      rw [PresentedGroup.closure_range_of] at hle
      exact hle (Subgroup.mem_top x)
    exact Subgroup.mem_bot.mp this
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-! ### Exercise 5 -/

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

abbrev G5 := GL (Fin 2) (ZMod 5)

def U (x : ZMod 5) : G5 :=
  ⟨!![1, x; 0, 1], !![1, -x; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

def L (x : ZMod 5) : G5 :=
  ⟨!![1, 0; x, 1], !![1, 0; -x, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

def D1 : G5 :=
  ⟨!![2, 0; 0, 1], !![3, 0; 0, 1], by decide, by decide⟩

def D2 : G5 :=
  ⟨!![1, 0; 0, 2], !![1, 0; 0, 3], by decide, by decide⟩

lemma detval (g : G5) : (Matrix.GeneralLinearGroup.det g : ZMod 5) = Matrix.det g.val := rfl

/-- A subgroup containing all the elementary matrices contains all of determinant one. -/
lemma sl_le (S : Subgroup G5) (hU : ∀ x, U x ∈ S) (hL : ∀ x, L x ∈ S) :
    (Matrix.GeneralLinearGroup.det : G5 →* (ZMod 5)ˣ).ker ≤ S := by
  have main : ∀ g : G5, Matrix.det g.val = 1 → g.val 1 0 ≠ 0 → g ∈ S := by
    intro g hd hc
    have : g = U ((g.val 0 0 - 1) / g.val 1 0) * L (g.val 1 0) *
        U ((g.val 1 1 - 1) / g.val 1 0) := by
      apply Units.ext
      rw [Matrix.det_fin_two] at hd
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, L, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
      · ring
      · linear_combination (-1 : ZMod 5) * hd
      · ring
    rw [this]
    exact mul_mem (mul_mem (hU _) (hL _)) (hU _)
  intro g hg
  have hd : Matrix.det g.val = 1 := by
    rw [← detval, MonoidHom.mem_ker.mp hg]; rfl
  by_cases hc : g.val 1 0 = 0
  · have h11 : g.val 1 1 ≠ 0 := by
      intro h
      rw [Matrix.det_fin_two, hc, h] at hd
      simp at hd
    have hdet : Matrix.det (g * L 1).val = 1 := by
      rw [Units.val_mul, Matrix.det_mul, hd]
      simp [L, Matrix.det_fin_two]
    have h10 : (g * L 1).val 1 0 ≠ 0 := by
      have : (g * L 1).val 1 0 = g.val 1 1 := by
        simp [L, Matrix.mul_apply, Fin.sum_univ_two, hc]
      rw [this]; exact h11
    have := main _ hdet h10
    exact (mul_mem_cancel_right (hL 1)).mp this
  · exact main g hd hc

/-- x.tech.abelianise.05.solution -/
theorem gl2_f5_index_two :
    ∃ S : Subgroup G5,
      (∀ H : Subgroup G5, H.index = 2 ↔ H = S) ∧
      (∀ g : G5, g ∈ S ↔ Matrix.det g.val = 1 ∨ Matrix.det g.val = 4) ∧
      Nat.card S = 240 ∧
      Nat.card G5 = 480 ∧
      Subgroup.closure (Set.range fun g : G5 => g ^ 2) = S ∧
      commutator G5 = (Matrix.GeneralLinearGroup.det : G5 →* (ZMod 5)ˣ).ker ∧
      Nonempty (Group.Abelianization G5 ≃* (ZMod 5)ˣ) ∧
      Nat.card (ZMod 5)ˣ = 4 ∧ (∃ u : (ZMod 5)ˣ, u.val = 2 ∧ orderOf u = 4) := by
  set d : G5 →* (ZMod 5)ˣ := Matrix.GeneralLinearGroup.det with hd
  set S := Subgroup.closure (Set.range fun g : G5 => g ^ 2) with hS
  have sq : ∀ g : G5, g ^ 2 ∈ S := fun g => Subgroup.subset_closure ⟨g, rfl⟩
  have hU : ∀ x, U x ∈ S := by
    intro x
    have h : U x = U (3 * x) ^ 2 := by
      apply Units.ext
      rw [pow_two, Units.val_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
      have h6 : (6 : ZMod 5) = 1 := by decide
      linear_combination (-x) * h6
    rw [h]; exact sq _
  have hL : ∀ x, L x ∈ S := by
    intro x
    have h : L x = L (3 * x) ^ 2 := by
      apply Units.ext
      rw [pow_two, Units.val_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
      have h6 : (6 : ZMod 5) = 1 := by decide
      linear_combination (-x) * h6
    rw [h]; exact sq _
  have hker : d.ker ≤ S := sl_le S hU hL
  have units_sq : ∀ u : (ZMod 5)ˣ, u ^ 2 = 1 ∨ u ^ 2 = d D1 ^ 2 := by
    have h : d D1 ^ 2 = -1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, detval]
      simp [D1, Matrix.det_fin_two]; decide
    rw [h]; decide
  have d4 : (d D1 ^ 2).val = 4 := by
    rw [Units.val_pow_eq_pow_val, detval]
    simp [D1, Matrix.det_fin_two]; decide
  have mem : ∀ g : G5, g ∈ S ↔ d g = 1 ∨ d g = d D1 ^ 2 := by
    intro g
    constructor
    · intro hg
      induction hg using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨z, rfl⟩ := hy
        simp only [map_pow]
        exact units_sq (d z)
      | one => simp
      | mul y z _ _ ihy ihz =>
        have h4 : (d D1 ^ 2) * (d D1 ^ 2) = 1 := by
          apply Units.ext; rw [Units.val_mul, d4]; decide
        rcases ihy with h | h <;> rcases ihz with h' | h' <;> simp [map_mul, h, h', h4]
      | inv y _ ih =>
        have h4 : (d D1 ^ 2)⁻¹ = d D1 ^ 2 := by
          apply inv_eq_of_mul_eq_one_left
          apply Units.ext; rw [Units.val_mul, d4]; decide
        rcases ih with h | h
        · left; rw [map_inv, h, inv_one]
        · right; rw [map_inv, h, h4]
    · rintro (h | h)
      · exact hker h
      · have : g * (D1 ^ 2)⁻¹ ∈ d.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, h, mul_inv_cancel]
        exact (mul_mem_cancel_right (inv_mem (sq D1))).mp (hker this)
  have mem' : ∀ g : G5, g ∈ S ↔ Matrix.det g.val = 1 ∨ Matrix.det g.val = 4 := by
    intro g
    rw [mem, Units.ext_iff, Units.ext_iff, d4]
    rfl
  have card480 : Nat.card G5 = 480 := by
    rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_two]
  have idx : S.index = 2 := by
    rw [Subgroup.index_eq_two_iff]
    refine ⟨D1, fun b => ?_⟩
    have key : ∀ u v : (ZMod 5)ˣ, v.val = 2 →
        Xor (u * v = 1 ∨ u * v = -1) (u = 1 ∨ u = -1) := by
      unfold Xor; decide
    have hm : d D1 ^ 2 = -1 := by
      apply Units.ext; rw [d4]; decide
    have h2 : (d D1).val = 2 := by
      rw [detval]; simp [D1, Matrix.det_fin_two]
    rw [mem, mem, map_mul, hm]
    exact key (d b) (d D1) h2
  have card240 : Nat.card S = 240 := by
    have := S.card_mul_index
    rw [idx, card480] at this
    omega
  have comm : commutator G5 = d.ker := by
    apply le_antisymm (Group.Abelianization.commutator_le_ker d)
    have c : ∀ a b : G5, ⁅a, b⁆ ∈ commutator G5 := fun a b =>
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    apply sl_le
    · intro x
      have h : ⁅D1, U x⁆ = U x := by
        rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
        apply Units.ext
        simp only [Units.val_mul]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [U, D1, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      have := c D1 (U x); rwa [h] at this
    · intro x
      have h : ⁅D2, L x⁆ = L x := by
        rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
        apply Units.ext
        simp only [Units.val_mul]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [L, D2, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      have := c D2 (L x); rwa [h] at this
  have surj : Function.Surjective d := by
    have two : (d D1).val = 2 := by
      rw [detval]; simp [D1, Matrix.det_fin_two]
    have gen : ∀ z : (ZMod 5)ˣ, z.val = 2 → ∀ u : (ZMod 5)ˣ, ∃ k : Fin 4, z ^ (k : ℕ) = u := by
      decide
    intro u
    obtain ⟨k, hk⟩ := gen _ two u
    exact ⟨D1 ^ (k : ℕ), by rw [map_pow, hk]⟩
  refine ⟨S, fun H => ⟨fun hH => ?_, fun h => h ▸ idx⟩, mem', card240, card480, rfl, comm,
    ⟨(QuotientGroup.quotientMulEquivOfEq comm).trans
      (QuotientGroup.quotientKerEquivOfSurjective d surj)⟩, ?_, ?_⟩
  · have le : S ≤ H := by
      rw [hS, Subgroup.closure_le]
      rintro y ⟨z, rfl⟩
      exact Subgroup.sq_mem_of_index_two hH z
    have hc : Nat.card H = 240 := by
      have := H.card_mul_index
      rw [hH, card480] at this
      omega
    exact (Subgroup.eq_of_le_of_card_ge le (by omega)).symm
  · rw [Nat.card_eq_fintype_card, ZMod.card_units]
  · refine ⟨ZMod.unitOfCoprime 2 (by norm_num), rfl, ?_⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)

/-! ### Exercise 6 -/

abbrev S4 := Equiv.Perm (Fin 4)
abbrev S3 := Equiv.Perm (Fin 3)

/-- The partner of `0` in the image under `g` of the pairing that joins `0` to `i + 1`. -/
def partner (g : S4) (i : Fin 3) : Fin 4 :=
  if g 0 = 0 then g i.succ else if g i.succ = 0 then g 0 else
    ((List.finRange 4).find? fun k => k ≠ 0 ∧ k ≠ g 0 ∧ k ≠ g i.succ).getD 0

def qf (g : S4) (i : Fin 3) : Fin 3 :=
  if h : partner g i = 0 then i else (partner g i).pred h

lemma qf_mul : ∀ g h : S4, ∀ i, qf (g * h) i = qf g (qf h i) := by decide +kernel

lemma qf_one : ∀ i, qf 1 i = i := by decide +kernel

def q : S4 →* S3 :=
  MonoidHom.mk' (fun g => ⟨qf g, qf g⁻¹,
      fun i => by rw [← qf_mul, inv_mul_cancel, qf_one],
      fun i => by rw [← qf_mul, mul_inv_cancel, qf_one]⟩)
    (fun g h => Equiv.ext fun i => qf_mul g h i)

def s1 : S4 := Equiv.swap 0 1
def s2 : S4 := Equiv.swap 1 2
def s3 : S4 := Equiv.swap 2 3

lemma gen4 : Subgroup.closure ({s1, s2, s3} : Set S4) = ⊤ := by
  have h := Equiv.Perm.mclosure_swap_castSucc_succ 3
  have hr : (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) = {s1, s2, s3} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [hr] at h
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Submonoid.closure ({s1, s2, s3} : Set S4) := h ▸ Submonoid.mem_top x
  exact (Submonoid.closure_le (S := (Subgroup.closure ({s1, s2, s3} : Set S4)).toSubmonoid)).mpr
    Subgroup.subset_closure hx

lemma ext4 (f g : S4 →* S3) (h1 : f s1 = g s1) (h2 : f s2 = g s2) (h3 : f s3 = g s3) : f = g := by
  apply MonoidHom.eq_of_eqOn_dense gen4
  rintro x (rfl | rfl | rfl)
  exacts [h1, h2, h3]

/-- The admissible pairs of images of `s1`, `s2`. -/
def T : Finset (S3 × S3) :=
  Finset.univ.filter fun p => p.1 * p.1 = 1 ∧ p.2 * p.2 = 1 ∧ (p.1 = 1 ↔ p.2 = 1)

lemma restrict (f : S4 →* S3) : (f s1, f s2) ∈ T ∧ f s3 = f s1 := by
  have sq : ∀ s : S4, s * s = 1 → f s * f s = 1 := fun s hs => by rw [← map_mul, hs, map_one]
  have conj : ∀ s t c : S4, t = c * s * c⁻¹ → (f s = 1 ↔ f t = 1) := by
    intro s t c h
    rw [h, map_mul, map_mul, map_inv, conj_eq_one_iff]
  have h12 : f s1 = 1 ↔ f s2 = 1 := conj s1 s2 (s1 * s2) (by decide)
  have h13 : f s1 = 1 ↔ f s3 = 1 := conj s1 s3 (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide)
  refine ⟨by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
             exact ⟨sq s1 (by decide), sq s2 (by decide), h12⟩, ?_⟩
  have comm : f s1 * f s3 = f s3 * f s1 := by
    rw [← map_mul, ← map_mul]; congr 1; decide
  have key : ∀ x z : S3, x * x = 1 → z * z = 1 → (x = 1 ↔ z = 1) → x * z = z * x → z = x := by
    decide
  exact key _ _ (sq s1 (by decide)) (sq s3 (by decide)) h13 comm

def signHom (x : S3) (hx : x * x = 1) : ℤˣ →* S3 :=
  MonoidHom.mk' (fun u => if u = 1 then 1 else x) (by
    intro a b
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> simp [hx])

lemma viaSign (x : S3) (hx : x * x = 1) (s : S4) (hs : Equiv.Perm.sign s = -1) :
    (signHom x hx).comp Equiv.Perm.sign s = x := by
  simp [signHom, hs]

set_option synthInstance.maxSize 1000 in
lemma viaQ : ∀ x y : S3, x * x = 1 → y * y = 1 → x ≠ 1 → y ≠ 1 → x ≠ y →
    ∃ c : S3, c * q s1 * c⁻¹ = x ∧ c * q s2 * c⁻¹ = y := by decide +kernel

lemma q_surj : Function.Surjective q := by
  unfold Function.Surjective; decide +kernel

lemma sgn1 : Equiv.Perm.sign s1 = -1 := by decide
lemma sgn2 : Equiv.Perm.sign s2 = -1 := by decide

lemma exists_hom (p : S3 × S3) (hp : p ∈ T) : ∃ f : S4 →* S3, (f s1, f s2) = p := by
  obtain ⟨x, y⟩ := p
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨hx, hy, h⟩ := hp
  by_cases h1 : x = 1
  · exact ⟨1, by rw [h1, h.mp h1]; rfl⟩
  have h2 : y ≠ 1 := fun e => h1 (h.mpr e)
  by_cases hxy : x = y
  · subst hxy
    exact ⟨(signHom x hx).comp Equiv.Perm.sign,
      Prod.ext (viaSign x hx s1 sgn1) (viaSign x hx s2 sgn2)⟩
  obtain ⟨c, c1, c2⟩ := viaQ x y hx hy h1 h2 hxy
  exact ⟨(MulAut.conj c).toMonoidHom.comp q, Prod.ext c1 c2⟩

noncomputable def homEquiv : (S4 →* S3) ≃ T :=
  Equiv.ofBijective (fun f => ⟨(f s1, f s2), (restrict f).1⟩) (by
    constructor
    · intro f g h
      have h' := Subtype.ext_iff.mp h
      have a := congrArg Prod.fst h'
      have b := congrArg Prod.snd h'
      simp only at a b
      exact ext4 f g a b (by rw [(restrict f).2, (restrict g).2, a])
    · rintro ⟨p, hp⟩
      obtain ⟨f, hf⟩ := exists_hom p hp
      exact ⟨f, Subtype.ext hf⟩)

lemma count_of (P : (S4 →* S3) → Prop) (Q : S3 × S3 → Prop) [DecidablePred Q]
    (h : ∀ f : S4 →* S3, P f ↔ Q (f s1, f s2)) :
    Nat.card {f // P f} = (T.filter Q).card := by
  have e : {f // P f} ≃ {t : T // Q t.val} :=
    homEquiv.subtypeEquiv (fun f => h f)
  rw [Nat.card_congr (e.trans (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ T) Q)),
    Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype _ (fun x => by simp)

lemma surj_iff (f : S4 →* S3) : Function.Surjective f ↔ f s1 ≠ f s2 := by
  obtain ⟨hT, h3⟩ := restrict f
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  obtain ⟨hx, hy, h⟩ := hT
  constructor
  · intro hf heq
    have hr : ∀ g : S4, f g = 1 ∨ f g = f s1 := by
      intro g
      have hg : g ∈ Subgroup.closure ({s1, s2, s3} : Set S4) := gen4 ▸ Subgroup.mem_top g
      induction hg using Subgroup.closure_induction with
      | mem z hz =>
        rcases hz with rfl | rfl | rfl
        · exact Or.inr rfl
        · exact Or.inr heq.symm
        · exact Or.inr h3
      | one => exact Or.inl (map_one f)
      | mul a b _ _ iha ihb =>
        rcases iha with a1 | a1 <;> rcases ihb with b1 | b1 <;> simp [map_mul, a1, b1, hx]
      | inv a _ ih =>
        rcases ih with a1 | a1
        · left; rw [map_inv, a1, inv_one]
        · right; rw [map_inv, a1]; exact inv_eq_of_mul_eq_one_left hx
    have no : ∀ x : S3, ¬ ∀ y : S3, y = 1 ∨ y = x := by decide
    refine no (f s1) (fun y => ?_)
    obtain ⟨g, rfl⟩ := hf y
    exact hr g
  · intro hne
    have h1 : f s1 ≠ 1 := fun e => hne (e.trans (h.mp e).symm)
    have h2 : f s2 ≠ 1 := fun e => h1 (h.mpr e)
    obtain ⟨c, c1, c2⟩ := viaQ _ _ hx hy h1 h2 hne
    have : f = (MulAut.conj c).toMonoidHom.comp q := by
      refine ext4 _ _ c1.symm c2.symm ?_
      rw [(restrict ((MulAut.conj c).toMonoidHom.comp q)).2, h3]; exact c1.symm
    rw [this]
    exact (MulAut.conj c).surjective.comp q_surj

/-- x.tech.abelianise.06.solution -/
theorem hom_s4_s3 :
    Nat.card (S4 →* S3) = 10 ∧
    Nat.card {f : S4 →* S3 // f.ker = ⊤} = 1 ∧
    Nat.card {f : S4 →* S3 // f.ker = alternatingGroup (Fin 4)} = 3 ∧
    Nat.card {f : S4 →* S3 // f.ker = q.ker} = 6 ∧
    Nat.card q.ker = 4 ∧
    Nat.card {f : S4 →* S3 // Function.Surjective f} = 6 ∧
    Nat.card {f : S4 →* S3 // ∀ a b, f a * f b = f b * f a} = 4 := by
  have ktop : ∀ f : S4 →* S3, f.ker = ⊤ ↔ (f s1 = 1 ∧ f s2 = 1) := by
    intro f
    rw [MonoidHom.ker_eq_top_iff]
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨a, b⟩
      exact ext4 f 1 a b (by rw [(restrict f).2, a]; rfl)
  have kq : ∀ f : S4 →* S3, Function.Surjective f → f.ker = q.ker := by
    intro f hf
    have hne := (surj_iff f).mp hf
    obtain ⟨hT, h3⟩ := restrict f
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨hx, hy, h⟩ := hT
    have h1 : f s1 ≠ 1 := fun e => hne (e.trans (h.mp e).symm)
    have h2 : f s2 ≠ 1 := fun e => h1 (h.mpr e)
    obtain ⟨c, c1, c2⟩ := viaQ _ _ hx hy h1 h2 hne
    have : f = (MulAut.conj c).toMonoidHom.comp q := by
      refine ext4 _ _ c1.symm c2.symm ?_
      rw [(restrict ((MulAut.conj c).toMonoidHom.comp q)).2, h3]; exact c1.symm
    ext g
    rw [this]
    simp [MonoidHom.mem_ker]
  have cardq : Nat.card q.ker = 4 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have qk : ∀ f : S4 →* S3, f.ker = q.ker ↔ f s1 ≠ f s2 := by
    intro f
    refine ⟨fun hk => (surj_iff f).mp ?_, fun h => kq f ((surj_iff f).mpr h)⟩
    have h1 := Subgroup.index_ker f
    have h2 := Subgroup.index_ker q
    rw [hk, h2, MonoidHom.range_eq_top.mpr q_surj] at h1
    rw [← MonoidHom.range_eq_top]
    apply Subgroup.eq_top_of_card_eq
    rw [← h1]; simp
  have kalt : ∀ f : S4 →* S3, f.ker = alternatingGroup (Fin 4) ↔ (f s1 = f s2 ∧ f s1 ≠ 1) := by
    intro f
    constructor
    · intro hk
      have m : s1 * s2 ∈ f.ker := by
        rw [hk, Equiv.Perm.mem_alternatingGroup]; decide
      have n1 : s1 ∉ f.ker := by
        rw [hk, Equiv.Perm.mem_alternatingGroup, sgn1]; decide
      rw [MonoidHom.mem_ker] at m n1
      have hy := (restrict f).1
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [map_mul] at m
      refine ⟨?_, n1⟩
      calc f s1 = f s1 * (f s2 * f s2) := by rw [hy.2.1, mul_one]
        _ = f s2 := by rw [← mul_assoc, m, one_mul]
    · rintro ⟨e, n1⟩
      have hx := (restrict f).1
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have : f = (signHom (f s1) hx.1).comp Equiv.Perm.sign := by
        have a := viaSign (f s1) hx.1 s1 sgn1
        have b := viaSign (f s1) hx.1 s2 sgn2
        refine ext4 _ _ a.symm (e.symm.trans b.symm) ?_
        rw [(restrict f).2, (restrict ((signHom (f s1) hx.1).comp Equiv.Perm.sign)).2]
        exact a.symm
      ext g
      rw [Equiv.Perm.mem_alternatingGroup, MonoidHom.mem_ker]
      conv_lhs => rw [this]
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [signHom, h, n1]
  have ab : ∀ f : S4 →* S3, (∀ a b, f a * f b = f b * f a) ↔ f s1 = f s2 := by
    intro f
    constructor
    · intro h
      by_contra hne
      have hf := (surj_iff f).mpr hne
      have no : ¬ ∀ a b : S3, a * b = b * a := by decide
      apply no
      intro a b
      obtain ⟨x, rfl⟩ := hf a
      obtain ⟨y, rfl⟩ := hf b
      exact h x y
    · intro e a b
      have hx := (restrict f).1
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have : f = (signHom (f s1) hx.1).comp Equiv.Perm.sign := by
        have a := viaSign (f s1) hx.1 s1 sgn1
        have b := viaSign (f s1) hx.1 s2 sgn2
        refine ext4 _ _ a.symm (e.symm.trans b.symm) ?_
        rw [(restrict f).2, (restrict ((signHom (f s1) hx.1).comp Equiv.Perm.sign)).2]
        exact a.symm
      have e' := fun z => DFunLike.congr_fun this z
      have comm : ∀ (g : ℤˣ →* S3) (u v : ℤˣ), g u * g v = g v * g u := fun g u v => by
        rw [← map_mul, ← map_mul, mul_comm]
      rw [e' a, e' b]
      exact comm (signHom (f s1) hx.1) (Equiv.Perm.sign a) (Equiv.Perm.sign b)
  refine ⟨?_, ?_, ?_, ?_, cardq, ?_, ?_⟩
  · rw [Nat.card_congr homEquiv, Nat.card_eq_fintype_card, Fintype.card_coe]
    decide +kernel
  · rw [count_of _ (fun p => p.1 = 1 ∧ p.2 = 1) ktop]; decide +kernel
  · rw [count_of _ (fun p => p.1 = p.2 ∧ p.1 ≠ 1) kalt]; decide +kernel
  · rw [count_of _ (fun p => p.1 ≠ p.2) qk]; decide +kernel
  · rw [count_of _ (fun p => p.1 ≠ p.2) surj_iff]; decide +kernel
  · rw [count_of _ (fun p => p.1 = p.2) ab]; decide +kernel

/-! ### Exercise 7 -/

def a7 : FreeGroup (Fin 3) := FreeGroup.of 0
def b7 : FreeGroup (Fin 3) := FreeGroup.of 1
def c7 : FreeGroup (Fin 3) := FreeGroup.of 2

def rels7 : Set (FreeGroup (Fin 3)) :=
  {a7 * b7 * a7⁻¹ * b7⁻¹ * c7, b7 * c7 * b7⁻¹ * c7⁻¹ * a7}

/-- x.tech.abelianise.07.solution -/
theorem infinite_group :
    Infinite (PresentedGroup rels7) ∧
    orderOf (PresentedGroup.of 1 : PresentedGroup rels7) = 0 ∧
    Nonempty (Group.Abelianization (PresentedGroup rels7) ≃* Multiplicative ℤ) := by
  set img : Fin 3 → Multiplicative ℤ := ![1, Multiplicative.ofAdd 1, 1] with himg
  have hr : ∀ r ∈ rels7, FreeGroup.lift img r = 1 := by
    rintro r (rfl | rfl) <;> simp [a7, b7, c7, himg]
  set φ : PresentedGroup rels7 →* Multiplicative ℤ := PresentedGroup.toGroup hr with hφ
  have φof : ∀ i, φ (PresentedGroup.of i) = img i := fun i => PresentedGroup.toGroup.of hr
  have ord : orderOf (PresentedGroup.of 1 : PresentedGroup rels7) = 0 := by
    rw [orderOf_eq_zero_iff']
    intro n hn h
    have := congrArg φ h
    rw [map_pow, map_one, φof] at this
    have e : img 1 = Multiplicative.ofAdd 1 := rfl
    rw [e, ← ofAdd_nsmul, ofAdd_eq_one] at this
    simp at this
    omega
  refine ⟨?_, ord, ?_⟩
  · exact Infinite.of_injective _
      (injective_pow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp ord))
  set A := Group.Abelianization (PresentedGroup rels7)
  set α : PresentedGroup rels7 →* A := Group.Abelianization.of with hα
  have rel : ∀ r ∈ rels7, α (PresentedGroup.mk rels7 r) = 1 := fun r hm => by
    rw [PresentedGroup.one_of_mem hm, map_one]
  set β : FreeGroup (Fin 3) →* A := α.comp (PresentedGroup.mk rels7) with hβ
  have hc : β c7 = 1 := by
    have h : β (a7 * b7 * a7⁻¹ * b7⁻¹ * c7) = 1 := rel _ (Or.inl rfl)
    simp only [map_mul, map_inv] at h
    rwa [mul_comm (β a7) (β b7), mul_inv_cancel_right, mul_inv_cancel, one_mul] at h
  have ha : β a7 = 1 := by
    have h : β (b7 * c7 * b7⁻¹ * c7⁻¹ * a7) = 1 := rel _ (Or.inr rfl)
    simp only [map_mul, map_inv, hc, mul_one, inv_one, mul_inv_cancel, one_mul] at h
    exact h
  set ψ : Multiplicative ℤ →* A := zpowersHom A (β b7) with hψ
  set Φ : A →* Multiplicative ℤ := Group.Abelianization.lift φ with hΦ
  have h1 : ψ.comp Φ = MonoidHom.id A := by
    apply Group.Abelianization.hom_ext
    apply PresentedGroup.ext
    intro i
    simp only [MonoidHom.comp_apply, hΦ, Group.Abelianization.lift_apply_of, φof]
    fin_cases i
    · show ψ 1 = α (PresentedGroup.of 0)
      rw [map_one]; exact ha.symm
    · show ψ (Multiplicative.ofAdd 1) = α (PresentedGroup.of 1)
      simp [hψ, zpowersHom_apply]; rfl
    · show ψ 1 = α (PresentedGroup.of 2)
      rw [map_one]; exact hc.symm
  have h2 : Φ.comp ψ = MonoidHom.id (Multiplicative ℤ) := by
    apply MonoidHom.ext_mint
    have : ψ (Multiplicative.ofAdd 1) = α (PresentedGroup.of 1) := by
      simp [hψ, zpowersHom_apply]; rfl
    rw [MonoidHom.comp_apply, this, hΦ, Group.Abelianization.lift_apply_of, φof]
    rfl
  exact ⟨MonoidHom.toMulEquiv Φ ψ h1 h2⟩

/-! ### Exercise 8 -/

abbrev A5 := alternatingGroup (Fin 5)

lemma three_cycle_word : ∀ p q r s t : Fin 5, [p, q, r, s, t].Nodup →
    ⁅Equiv.swap p q * Equiv.swap s t, Equiv.swap p r * Equiv.swap s t⁆ =
      Equiv.swap p r * Equiv.swap p q := by decide +kernel

lemma hom_of_perfect {G B : Type*} [Group G] [CommGroup B] (perf : commutator G = ⊤)
    (f : G →* B) : f = 1 := by
  have h := Group.Abelianization.commutator_le_ker f
  rw [perf, top_le_iff, MonoidHom.ker_eq_top_iff] at h
  exact h

/-- x.tech.abelianise.08.solution -/
theorem hom_a5_c60 :
    Nat.card (A5 →* Multiplicative (ZMod 60)) = 1 ∧
    (∀ p q r s t : Fin 5, [p, q, r, s, t].Nodup →
      ∃ x ∈ alternatingGroup (Fin 5), ∃ y ∈ alternatingGroup (Fin 5),
        ⁅x, y⁆ = Equiv.swap p r * Equiv.swap p q) ∧
    commutator A5 = ⊤ ∧
    (∀ (B : Type*) [CommGroup B] (f : A5 →* B), f = 1) := by
  have perf : commutator A5 = ⊤ :=
    commutator_alternatingGroup_eq_top (by simp)
  refine ⟨?_, ?_, perf, fun B _ f => hom_of_perfect perf f⟩
  · rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun f g => (hom_of_perfect perf f).trans (hom_of_perfect perf g).symm⟩, ⟨1⟩⟩
  · intro p q r s t h
    refine ⟨_, ?_, _, ?_, three_cycle_word p q r s t h⟩ <;>
      · rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap, Equiv.Perm.sign_swap]
        · decide
        all_goals
          intro e
          subst e
          simp at h

/-! ### Exercise 9 -/

lemma card_hom_c3_c21 :
    Nat.card (Multiplicative (ZMod 3) →* Multiplicative (ZMod 21)) = 3 := by
  let e2 : {f : ℤ →+ ZMod 21 // f (3 : ℕ) = 0} ≃ {x : ZMod 21 // (3 : ℕ) • x = 0} :=
    ((zmultiplesHom (ZMod 21)).symm).subtypeEquiv (fun f => by
      have : f (3 : ℕ) = (3 : ℕ) • f 1 := by
        rw [← map_nsmul]; simp
      rw [this]; rfl)
  rw [Nat.card_congr ((AddMonoidHom.toMultiplicative.symm).trans ((ZMod.lift 3).symm.trans e2)),
    Nat.card_eq_fintype_card]
  decide

/-- x.tech.abelianise.09.solution -/
theorem hom_order21 (G : Type*) [Group G] (hG : Nat.card G = 21)
    (hna : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (Sylow 7 G) = 1 ∧
    (∀ P : Sylow 7 G, commutator G = (P : Subgroup G)) ∧
    Nonempty (Group.Abelianization G ≃* Multiplicative (ZMod 3)) ∧
    Nat.card (G →* Multiplicative (ZMod 21)) = 3 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have cP : ∀ P : Sylow 7 G, Nat.card (P : Subgroup G) = 7 := by
    intro P
    rw [P.card_eq_multiplicity, hG]
    have : (21 : ℕ).factorization 7 = 1 := by
      rw [show (21 : ℕ) = 7 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
        add_apply, Nat.Prime.factorization_self (by norm_num),
        Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    rw [this, pow_one]
  have iP : ∀ P : Sylow 7 G, (P : Subgroup G).index = 3 := by
    intro P
    have := (P : Subgroup G).card_mul_index
    rw [cP P, hG] at this
    omega
  have n7 : Nat.card (Sylow 7 G) = 1 := by
    obtain ⟨P⟩ : Nonempty (Sylow 7 G) := inferInstance
    have hd := P.card_dvd_index
    rw [iP P] at hd
    have hm := card_sylow_modEq_one 7 G
    have hle : Nat.card (Sylow 7 G) ≤ 3 := Nat.le_of_dvd (by norm_num) hd
    unfold Nat.ModEq at hm
    rw [Nat.mod_eq_of_lt (by omega : Nat.card (Sylow 7 G) < 7)] at hm
    exact hm
  have main : ∀ P : Sylow 7 G, commutator G = (P : Subgroup G) ∧
      Nonempty (Group.Abelianization G ≃* Multiplicative (ZMod 3)) := by
    intro P
    have : Subsingleton (Sylow 7 G) := (Nat.card_eq_one_iff_unique.mp n7).1
    have hn : (P : Subgroup G).Normal := P.normal_of_subsingleton
    have cq : Nat.card (G ⧸ (P : Subgroup G)) = 3 := by
      rw [← Subgroup.index_eq_card]; exact iP P
    have cyc : IsCyclic (G ⧸ (P : Subgroup G)) := isCyclic_of_prime_card cq
    have le : commutator G ≤ (P : Subgroup G) := by
      let := IsCyclic.commGroup (α := G ⧸ (P : Subgroup G))
      have := Group.Abelianization.commutator_le_ker (QuotientGroup.mk' (P : Subgroup G))
      rwa [QuotientGroup.ker_mk'] at this
    have ne : commutator G ≠ ⊥ := by
      intro h
      apply hna
      intro a b
      have : ⁅a, b⁆ ∈ commutator G :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
      exact this
    have eq : commutator G = (P : Subgroup G) := by
      apply Subgroup.eq_of_le_of_card_ge le
      have hd := Subgroup.card_dvd_of_le le
      rw [cP P] at hd ⊢
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hd with h | h
      · exact absurd (Subgroup.card_eq_one.mp h) ne
      · omega
    refine ⟨eq, ?_⟩
    have c3 : Nat.card (Group.Abelianization G) = 3 := by
      show Nat.card (G ⧸ commutator G) = 3
      rw [← Subgroup.index_eq_card, eq]; exact iP P
    have : IsCyclic (Group.Abelianization G) := isCyclic_of_prime_card c3
    exact ⟨mulEquivOfCyclicCardEq (by rw [c3]; simp)⟩
  obtain ⟨P⟩ : Nonempty (Sylow 7 G) := inferInstance
  obtain ⟨e⟩ := (main P).2
  refine ⟨n7, fun P => (main P).1, ⟨e⟩, ?_⟩
  rw [Nat.card_congr (Group.Abelianization.lift.trans
    (MulEquiv.monoidHomCongrLeftEquiv e)), card_hom_c3_c21]

/-! ### Exercise 10 -/

lemma klein_abelianization {G : Type*} [Group G] [Fintype G] (z : G)
    (hG : Nat.card G = 8) (hz : orderOf z = 2)
    (hc : ∀ x y : G, ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = z) (hw : ∃ x y : G, ⁅x, y⁆ = z)
    (hsq : ∀ x : G, x ^ 2 = 1 ∨ x ^ 2 = z)
    (hnc : ∃ u v : G, u ≠ 1 ∧ u ≠ z ∧ v ≠ 1 ∧ v ≠ z ∧ v ≠ u ∧ v ≠ u * z) :
    IsKleinFour (Group.Abelianization G) := by
  have hcomm : commutator G = Subgroup.zpowers z := by
    apply le_antisymm
    · rw [commutator_def, Subgroup.commutator_le]
      intro x _ y _
      rcases hc x y with h | h <;> rw [h]
      exacts [one_mem _, Subgroup.mem_zpowers z]
    · rw [Subgroup.zpowers_le]
      obtain ⟨x, y, h⟩ := hw
      rw [← h]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  have c4 : Nat.card (Group.Abelianization G) = 4 := by
    show Nat.card (G ⧸ commutator G) = 4
    have := (Subgroup.zpowers z).card_mul_index
    rw [Nat.card_zpowers, hz, hG] at this
    rw [← Subgroup.index_eq_card, hcomm]; omega
  have mz : ∀ x : G, Group.Abelianization.of x = 1 ↔ x = 1 ∨ x = z := by
    intro x
    rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of, hcomm]
    constructor
    · intro h
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
      have h2 : z ^ (2 : ℤ) = 1 := by
        have := pow_orderOf_eq_one z
        rw [hz] at this
        exact_mod_cast this
      rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · left; rw [hk, ← two_mul, zpow_mul, h2, one_zpow]
      · right; rw [hk, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      exacts [one_mem _, Subgroup.mem_zpowers _]
  have sq : ∀ a : Group.Abelianization G, a ^ 2 = 1 := by
    intro a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    show Group.Abelianization.of x ^ 2 = 1
    rw [← map_pow]; exact (mz _).mpr (hsq x)
  have : Finite (Group.Abelianization G) := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial (Group.Abelianization G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨c4, ?_⟩
  exact (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr fun g hg => orderOf_eq_prime (sq g) hg

abbrev D4 := DihedralGroup 4
abbrev Q8 := QuaternionGroup 2

lemma klein_d4 : IsKleinFour (Group.Abelianization D4) := by
  apply klein_abelianization (DihedralGroup.r 2 : D4)
  · rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  · exact orderOf_eq_prime (by decide) (by decide)
  · decide
  · decide
  · decide
  · decide

lemma klein_q8 : IsKleinFour (Group.Abelianization Q8) := by
  apply klein_abelianization (QuaternionGroup.a 2 : Q8)
  · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · exact orderOf_eq_prime (by decide) (by decide)
  · decide
  · decide
  · decide
  · decide

lemma card_zmod_hom (n m : ℕ) [NeZero m] :
    Nat.card (ZMod n →+ ZMod m) =
      (Finset.univ.filter fun x : ZMod m => n • x = 0).card := by
  let e2 : {f : ℤ →+ ZMod m // f (n : ℕ) = 0} ≃ {x : ZMod m // n • x = 0} :=
    ((zmultiplesHom (ZMod m)).symm).subtypeEquiv (fun f => by
      have : f (n : ℕ) = n • f 1 := by
        rw [← map_nsmul]; simp
      rw [this]; rfl)
  rw [Nat.card_congr ((ZMod.lift n).symm.trans e2), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

lemma card_mult_hom (n m : ℕ) [NeZero m] :
    Nat.card (Multiplicative (ZMod n) →* Multiplicative (ZMod m)) =
      (Finset.univ.filter fun x : ZMod m => n • x = 0).card := by
  rw [Nat.card_congr (AddMonoidHom.toMultiplicative (α := ZMod n) (β := ZMod m)).symm,
    card_zmod_hom]

lemma sq_v4 : ∀ g : Multiplicative (ZMod 2 × ZMod 2), g ^ 2 = 1 := by decide

lemma card_hom_c2 (G : Type*) [Group G] [Finite G] (hG : Nat.card G = 4) :
    (IsCyclic G → Nat.card (G →* Multiplicative (ZMod 2)) = 2) ∧
    (¬ IsCyclic G → Nat.card (G →* Multiplicative (ZMod 2)) = 4) := by
  constructor
  · intro h
    have e : Multiplicative (ZMod 4) ≃* G := mulEquivOfCyclicCardEq (by rw [hG]; simp)
    rw [Nat.card_congr (MulEquiv.monoidHomCongrLeftEquiv e).symm, card_mult_hom]
    decide
  · intro h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have kG : IsKleinFour G := ⟨hG, (not_isCyclic_iff_exponent_eq_prime Nat.prime_two
      (by rw [hG]; norm_num)).mp h⟩
    have kV : IsKleinFour (Multiplicative (ZMod 2 × ZMod 2)) := by
      refine ⟨by simp, ?_⟩
      exact (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr fun g hg =>
        orderOf_eq_prime (sq_v4 g) hg
    obtain ⟨e⟩ : Nonempty (Multiplicative (ZMod 2 × ZMod 2) ≃* G) := IsKleinFour.nonempty_mulEquiv
    rw [Nat.card_congr (MulEquiv.monoidHomCongrLeftEquiv e).symm,
      Nat.card_congr (AddMonoidHom.toMultiplicative (α := ZMod 2 × ZMod 2) (β := ZMod 2)).symm,
      Nat.card_congr (show ((ZMod 2 × ZMod 2) →+ ZMod 2) ≃
          (ZMod 2 →+ ZMod 2) × (ZMod 2 →+ ZMod 2) from
        { toFun := fun f => (f.comp (AddMonoidHom.inl _ _), f.comp (AddMonoidHom.inr _ _))
          invFun := fun p => p.1.coprod p.2
          left_inv := fun f => by
            ext x; simp
          right_inv := fun p => by
            refine Prod.ext ?_ ?_ <;> ext <;> simp }), Nat.card_prod, card_zmod_hom]
    decide

lemma s3_of_noncyclic (G : Type*) [Group G] (hG : Nat.card G = 6)
    (hna : ¬ ∀ a b : G, a * b = b * a) : Nonempty (G ≃* Equiv.Perm (Fin 3)) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by omega)
  set K := Subgroup.zpowers x with hK
  have cK : Nat.card K = 2 := by rw [hK, Nat.card_zpowers, hx]
  have iK : K.index = 3 := by
    have := K.card_mul_index
    rw [cK, hG] at this
    omega
  have core : K.normalCore = ⊥ := by
    have hd := Subgroup.card_dvd_of_le K.normalCore_le
    rw [cK] at hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exact Subgroup.card_eq_one.mp h
    exfalso
    have eq : K.normalCore = K := Subgroup.eq_of_le_of_card_ge K.normalCore_le (by omega)
    have nK : K.Normal := eq ▸ K.normalCore_normal
    apply hna
    have central : K ≤ Subgroup.center G := by
      rw [hK, Subgroup.zpowers_le, Subgroup.mem_center_iff]
      intro g
      have m : g * x * g⁻¹ ∈ K := nK.conj_mem x (Subgroup.mem_zpowers x) g
      have ne : g * x * g⁻¹ ≠ 1 := by
        rw [Ne, conj_eq_one_iff]
        intro e; rw [e, orderOf_one] at hx; omega
      obtain ⟨⟨u, hu⟩, _, huniq⟩ := (Nat.card_eq_two_iff' (1 : K)).mp cK
      have a := huniq ⟨_, m⟩ (by simpa [Subtype.ext_iff] using ne)
      have b := huniq ⟨x, Subgroup.mem_zpowers x⟩ (by
        intro e
        have e' : x = 1 := Subtype.ext_iff.mp e
        rw [e', orderOf_one] at hx; omega)
      have c : g * x * g⁻¹ = x := Subtype.ext_iff.mp (a.trans b.symm)
      exact mul_inv_eq_iff_eq_mul.mp c
    have : IsCyclic (G ⧸ K) := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact isCyclic_of_prime_card (p := 3) (by rw [← Subgroup.index_eq_card]; exact iK)
    exact fun a b => (commGroupOfCyclicCenterQuotient (QuotientGroup.mk' K)
      (by rw [QuotientGroup.ker_mk']; exact central)).mul_comm a b
  have inj : Function.Injective (MulAction.toPermHom G (G ⧸ K)) := by
    rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker, core]
  have c3 : Nat.card (G ⧸ K) = 3 := by rw [← Subgroup.index_eq_card]; exact iK
  have : Finite (G ⧸ K) := Nat.finite_of_card_ne_zero (by omega)
  let e : G ⧸ K ≃ Fin 3 := Finite.equivFinOfCardEq c3
  let f : G →* Equiv.Perm (Fin 3) :=
    (e.permCongrHom.toMonoidHom).comp (MulAction.toPermHom G (G ⧸ K))
  have finj : Function.Injective f := e.permCongrHom.injective.comp inj
  have bij : Function.Bijective f := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨finj, ?_⟩
    rw [hG, Nat.card_perm]; simp [Nat.factorial]
  exact ⟨MulEquiv.ofBijective f bij⟩

lemma cyclic_of_abelian6 (K : Type*) [Group K] [Finite K] (cK : Nat.card K = 6)
    (hab : ∀ a b : K, a * b = b * a) : IsCyclic K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 (by omega)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 (by omega)
  have hxy : orderOf (x * y) = 6 := by
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (hab x y) (by rw [hx, hy]; decide),
      hx, hy]
  exact isCyclic_of_orderOf_eq_card (x * y) (by rw [hxy, cK])
lemma count_cyclic6 (K : Type*) [Group K] [Finite K] (cK : Nat.card K = 6) (_ : IsCyclic K) :
    Nat.card (K →* Multiplicative (ZMod 3)) = 3 := by
  have e : Multiplicative (ZMod 6) ≃* K := mulEquivOfCyclicCardEq (by rw [cK]; simp)
  rw [Nat.card_congr (MulEquiv.monoidHomCongrLeftEquiv e).symm, card_mult_hom]
  decide
lemma count_s3 (K : Type*) [Group K] (hK : Nonempty (K ≃* Equiv.Perm (Fin 3))) :
    Nat.card (K →* Multiplicative (ZMod 3)) = 1 := by
  obtain ⟨e⟩ := hK
  rw [Nat.card_congr (MulEquiv.monoidHomCongrLeftEquiv e)]
  have triv : ∀ f : Equiv.Perm (Fin 3) →* Multiplicative (ZMod 3), f = 1 := by
    intro f
    have key : ∀ z : Multiplicative (ZMod 3), z * z = 1 → z = 1 := by decide
    apply MonoidHom.eq_of_eqOn_dense (Equiv.Perm.closure_isSwap (α := Fin 3))
    intro s hs
    obtain ⟨a, b, _, rfl⟩ := hs
    exact key _ (by rw [← map_mul, Equiv.swap_mul_self, map_one])
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun f g => (triv f).trans (triv g).symm⟩, ⟨1⟩⟩

/-- x.tech.abelianise.10.solution -/
theorem smallest_pair :
    (Nat.card D4 = 8 ∧ Nat.card Q8 = 8 ∧ ¬ Nonempty (D4 ≃* Q8) ∧
      (∀ (A : Type*) [CommGroup A], Nonempty ((D4 →* A) ≃ (Q8 →* A)))) ∧
    (Finset.univ.filter fun g : D4 => g ≠ 1 ∧ g ^ 2 = 1).card = 5 ∧
    (Finset.univ.filter fun g : Q8 => g ≠ 1 ∧ g ^ 2 = 1).card = 1 ∧
    (∀ (G H : Type*) [Group G] [Group H], 0 < Nat.card G → Nat.card G < 8 →
      Nat.card H = Nat.card G →
      (∀ (A : Type) [CommGroup A], Nat.card (G →* A) = Nat.card (H →* A)) →
      Nonempty (G ≃* H)) := by
  refine ⟨⟨by rw [Nat.card_eq_fintype_card, DihedralGroup.card], by rw [Nat.card_eq_fintype_card, QuaternionGroup.card],
    ?_, ?_⟩, by decide, by decide, ?_⟩
  · rintro ⟨e⟩
    have h : ∀ g : D4, e g ^ 2 = 1 → g ^ 2 = 1 := fun g hg => by
      rw [← map_pow] at hg; exact e.injective (hg.trans (map_one e).symm)
    have key : ∀ a b : Q8, a ≠ 1 → a ^ 2 = 1 → b ≠ 1 → b ^ 2 = 1 → a = b := by decide
    have m : ∀ g : D4, g ≠ 1 → g ^ 2 = 1 → e g ≠ 1 ∧ e g ^ 2 = 1 := fun g g1 g2 =>
      ⟨fun c => g1 (e.injective (c.trans (map_one e).symm)), by rw [← map_pow, g2, map_one]⟩
    have a := m (DihedralGroup.r 2) (by decide) (by decide)
    have b := m (DihedralGroup.sr 0) (by decide) (by decide)
    have := e.injective (key _ _ a.1 a.2 b.1 b.2)
    exact absurd this (by decide)
  · intro A _
    have := klein_d4
    have := klein_q8
    obtain ⟨e⟩ : Nonempty (Group.Abelianization D4 ≃* Group.Abelianization Q8) := IsKleinFour.nonempty_mulEquiv
    exact ⟨Group.Abelianization.lift.trans
      ((MulEquiv.monoidHomCongrLeftEquiv e).trans Group.Abelianization.lift.symm)⟩
  · intro G H _ _ h0 h8 hH hcount
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Finite H := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨n, hn⟩ : ∃ n, Nat.card G = n := ⟨_, rfl⟩
    rw [hn] at h0 h8 hH
    have cyc : IsCyclic G → IsCyclic H → Nonempty (G ≃* H) := fun _ _ =>
      ⟨mulEquivOfCyclicCardEq (by omega)⟩
    have prime : ∀ p : ℕ, p.Prime → n = p → Nonempty (G ≃* H) := by
      intro p hp e
      have : Fact p.Prime := ⟨hp⟩
      exact cyc (isCyclic_of_prime_card (p := p) (by omega))
        (isCyclic_of_prime_card (p := p) (by omega))
    have h4 : n = 4 → Nonempty (G ≃* H) := by
      intro e
      have cG : Nat.card G = 4 := by omega
      have cH : Nat.card H = 4 := by omega
      have c2 := hcount (Multiplicative (ZMod 2))
      by_cases g : IsCyclic G <;> by_cases h : IsCyclic H
      · exact cyc g h
      · rw [(card_hom_c2 G cG).1 g, (card_hom_c2 H cH).2 h] at c2; omega
      · rw [(card_hom_c2 G cG).2 g, (card_hom_c2 H cH).1 h] at c2; omega
      · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have kG : IsKleinFour G := ⟨cG, (not_isCyclic_iff_exponent_eq_prime Nat.prime_two
          (by rw [cG]; norm_num)).mp g⟩
        have kH : IsKleinFour H := ⟨cH, (not_isCyclic_iff_exponent_eq_prime Nat.prime_two
          (by rw [cH]; norm_num)).mp h⟩
        exact IsKleinFour.nonempty_mulEquiv
    have h6 : n = 6 → Nonempty (G ≃* H) := by
      intro e
      have cG : Nat.card G = 6 := by omega
      have cH : Nat.card H = 6 := by omega
      have c3 := hcount (Multiplicative (ZMod 3))
      by_cases g : ∀ a b : G, a * b = b * a <;> by_cases h : ∀ a b : H, a * b = b * a
      · exact cyc (cyclic_of_abelian6 G cG g) (cyclic_of_abelian6 H cH h)
      · rw [count_cyclic6 G cG (cyclic_of_abelian6 G cG g), count_s3 H (s3_of_noncyclic H cH h)] at c3; omega
      · rw [count_s3 G (s3_of_noncyclic G cG g), count_cyclic6 H cH (cyclic_of_abelian6 H cH h)] at c3; omega
      · obtain ⟨a⟩ := s3_of_noncyclic G cG g
        obtain ⟨b⟩ := s3_of_noncyclic H cH h
        exact ⟨a.trans b.symm⟩
    have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases this with e | e | e | e | e | e | e
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (by omega)).1
      have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp (by omega)).1
      exact cyc inferInstance inferInstance
    · exact prime 2 Nat.prime_two e
    · exact prime 3 Nat.prime_three e
    · exact h4 e
    · exact prime 5 (by norm_num) e
    · exact h6 e
    · exact prime 7 (by norm_num) e

/-! ### Exercise 11 -/

def pD : D4 → ZMod 2 × ZMod 2
  | .r i => ((ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)) i, 0)
  | .sr i => ((ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)) i, 1)

def pQ : Q8 → ZMod 2 × ZMod 2
  | .a i => ((ZMod.castHom (by norm_num : 2 ∣ 2 * 2) (ZMod 2)) i, 0)
  | .xa i => ((ZMod.castHom (by norm_num : 2 ∣ 2 * 2) (ZMod 2)) i, 1)

abbrev V := Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2))

def φ11 : Q8 × D4 →* V :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (pQ g.1, pD g.2)) (by
    have hq : ∀ a b : Q8, pQ (a * b) = pQ a + pQ b := by decide
    have hd : ∀ a b : D4, pD (a * b) = pD a + pD b := by decide
    intro a b
    rw [← ofAdd_add, Prod.fst_mul, Prod.snd_mul, hq, hd, Prod.mk_add_mk]
    rfl)

lemma φ11_surj : Function.Surjective φ11 := by
  have hq : ∀ v, ∃ a : Q8, pQ a = v := by decide
  have hd : ∀ v, ∃ a : D4, pD a = v := by decide
  intro w
  obtain ⟨a, ha⟩ := hq w.toAdd.1
  obtain ⟨b, hb⟩ := hd w.toAdd.2
  refine ⟨(a, b), ?_⟩
  show Multiplicative.ofAdd (pQ a, pD b) = w
  rw [ha, hb]; rfl

lemma φ11_ker : φ11.ker = commutator (Q8 × D4) := by
  apply le_antisymm
  · rintro ⟨a, b⟩ h
    have h' : (pQ a, pD b) = 0 := h
    have ha := congrArg Prod.fst h'
    have hb := congrArg Prod.snd h'
    have hq : ∀ a : Q8, pQ a = 0 → ∃ x y : Q8, ⁅x, y⁆ = a := by decide
    have hd : ∀ a : D4, pD a = 0 → ∃ x y : D4, ⁅x, y⁆ = a := by decide
    obtain ⟨x, y, e1⟩ := hq a ha
    obtain ⟨u, v, e2⟩ := hd b hb
    have m : ∀ s t : Q8 × D4, ⁅s, t⁆ ∈ commutator (Q8 × D4) := fun s t =>
      Subgroup.commutator_mem_commutator (Subgroup.mem_top s) (Subgroup.mem_top t)
    have : ((a, b) : Q8 × D4) = ⁅((x, u) : Q8 × D4), (y, v)⁆ := by
      rw [← e1, ← e2]; rfl
    rw [this]; exact m _ _
  · exact Group.Abelianization.commutator_le_ker φ11

lemma lower11 (S : Finset (Q8 × D4)) (hS : Subgroup.closure (S : Set (Q8 × D4)) = ⊤) :
    4 ≤ S.card := by
  classical
  set T : Finset ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) :=
    S.image (fun g => (φ11 g).toAdd) with hT
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have top : Submodule.span (ZMod 2) (T : Set ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2))) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨g, hg⟩ := φ11_surj (Multiplicative.ofAdd w)
    have key : ∀ g : Q8 × D4, (φ11 g).toAdd ∈ Submodule.span (ZMod 2) (T : Set _) := by
      intro g
      have m : g ∈ Subgroup.closure (S : Set (Q8 × D4)) := hS ▸ Subgroup.mem_top g
      induction m using Subgroup.closure_induction with
      | mem z hz =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz))
      | one => rw [map_one]; exact zero_mem _
      | mul a b _ _ iha ihb => rw [map_mul]; exact add_mem iha ihb
      | inv a _ ih => rw [map_inv]; exact neg_mem ih
    have := key g
    rwa [hg] at this
  have h1 := finrank_span_finset_le_card (R := ZMod 2) T
  unfold Set.finrank at h1
  rw [top, finrank_top] at h1
  have h2 : Module.finrank (ZMod 2) ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) = 4 := by
    simp [Module.finrank_prod]
  have h3 : T.card ≤ S.card := Finset.card_image_le
  omega

/-- x.tech.abelianise.11.solution -/
theorem rank_q8_d4 :
    Group.rank (Q8 × D4) = 4 ∧
    Subgroup.closure ({(QuaternionGroup.a 1, 1), (QuaternionGroup.xa 0, 1),
      (1, DihedralGroup.r 1), (1, DihedralGroup.sr 0)} : Set (Q8 × D4)) = ⊤ ∧
    (∀ S : Finset (Q8 × D4), Subgroup.closure (S : Set (Q8 × D4)) = ⊤ → 4 ≤ S.card) ∧
    Nonempty (Group.Abelianization (Q8 × D4) ≃* V) := by
  set S : Finset (Q8 × D4) := {(QuaternionGroup.a 1, 1), (QuaternionGroup.xa 0, 1),
      (1, DihedralGroup.r 1), (1, DihedralGroup.sr 0)} with hS
  have gen : Subgroup.closure (S : Set (Q8 × D4)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    set C := Subgroup.closure (S : Set (Q8 × D4))
    have m : ∀ g ∈ S, g ∈ C := fun g hg => Subgroup.subset_closure hg
    have m1 : ((QuaternionGroup.a 1, 1) : Q8 × D4) ∈ C := m _ (by simp [hS])
    have m2 : ((QuaternionGroup.xa 0, 1) : Q8 × D4) ∈ C := m _ (by simp [hS])
    have m3 : ((1, DihedralGroup.r 1) : Q8 × D4) ∈ C := m _ (by simp [hS])
    have m4 : ((1, DihedralGroup.sr 0) : Q8 × D4) ∈ C := m _ (by simp [hS])
    have hq : ∀ a : Q8, ∃ i : Fin 4, ∃ j : Fin 2,
        a = QuaternionGroup.a 1 ^ (i : ℕ) * QuaternionGroup.xa 0 ^ (j : ℕ) := by decide
    have hd : ∀ b : D4, ∃ i : Fin 4, ∃ j : Fin 2,
        b = DihedralGroup.r 1 ^ (i : ℕ) * DihedralGroup.sr 0 ^ (j : ℕ) := by decide
    obtain ⟨i, j, rfl⟩ := hq a
    obtain ⟨k, l, rfl⟩ := hd b
    have e : ((QuaternionGroup.a 1 ^ (i : ℕ) * QuaternionGroup.xa 0 ^ (j : ℕ),
        DihedralGroup.r 1 ^ (k : ℕ) * DihedralGroup.sr 0 ^ (l : ℕ)) : Q8 × D4) =
        (QuaternionGroup.a 1, 1) ^ (i : ℕ) * (QuaternionGroup.xa 0, 1) ^ (j : ℕ) *
          ((1, DihedralGroup.r 1) ^ (k : ℕ) * (1, DihedralGroup.sr 0) ^ (l : ℕ)) := by
      ext <;> simp
    rw [e]
    exact mul_mem (mul_mem (pow_mem m1 _) (pow_mem m2 _))
      (mul_mem (pow_mem m3 _) (pow_mem m4 _))
  have cS : S.card = 4 := by rw [hS]; decide
  refine ⟨?_, ?_, lower11, ⟨(QuotientGroup.quotientMulEquivOfEq φ11_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ11 φ11_surj)⟩⟩
  · apply le_antisymm
    · exact (Group.rank_le gen).trans cS.le
    · obtain ⟨T, hT, hc⟩ := Group.rank_spec (Q8 × D4)
      exact hT ▸ lower11 T hc
  · rw [← gen]; congr 1; simp [hS]

end Arche.Lessons.Sol.L8.B43
