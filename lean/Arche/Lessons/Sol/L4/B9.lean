import Mathlib

/-! Witnesses of false claims about linear groups (Iwasawa criterion, reduction mod 2,
isometries, lifting, LU decomposition). -/

namespace Arche.Lessons.Sol.L4.B9

open Matrix MulAction
open scoped commutatorElement

set_option maxRecDepth 100000

/-! ### `A₅ × A₅` acting on `A₅` -/

abbrev S := alternatingGroup (Fin 5)

/-- The set on which `S × S` acts: a copy of `S`. -/
structure Pt where
  val : S

instance : MulAction (S × S) Pt where
  smul g x := ⟨g.1 * x.val * g.2⁻¹⟩
  mul_smul g h x := by
    show (⟨g.1 * h.1 * x.val * (g.2 * h.2)⁻¹⟩ : Pt) = ⟨g.1 * (h.1 * x.val * h.2⁻¹) * g.2⁻¹⟩
    exact congrArg Pt.mk (by group)
  one_smul x := by
    show (⟨1 * x.val * 1⁻¹⟩ : Pt) = x
    rw [one_mul, inv_one, mul_one]

def e : Pt := ⟨1⟩

lemma smul_def (g : S × S) (x : Pt) : g • x = ⟨g.1 * x.val * g.2⁻¹⟩ := rfl

def D : Subgroup (S × S) := stabilizer (S × S) e

lemma mem_D (g : S × S) : g ∈ D ↔ g.1 = g.2 := by
  unfold D
  rw [mem_stabilizer_iff, smul_def, e, Pt.mk.injEq, mul_one, mul_inv_eq_one]

instance : IsSimpleGroup S := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)

lemma S_noncomm : ∃ g s : S, g * s ≠ s * g := by
  refine ⟨⟨Equiv.swap 0 1 * Equiv.swap 1 2, ?_⟩, ⟨Equiv.swap 0 1 * Equiv.swap 1 3, ?_⟩, ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup]; decide
  · rw [Equiv.Perm.mem_alternatingGroup]; decide
  · intro h
    have := congrArg (fun x : S => (x : Equiv.Perm (Fin 5)) 0) h
    revert this
    decide

lemma S_center : Subgroup.center S = ⊥ := by
  rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center S) with h | h
  · exact h
  · obtain ⟨g, s, hgs⟩ := S_noncomm
    exact absurd (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top s) g) hgs

lemma S_perfect : commutator S = ⊤ := by
  rcases Subgroup.Normal.eq_bot_or_eq_top (commutator S) with h | h
  · obtain ⟨g, s, hgs⟩ := S_noncomm
    have : ⁅g, s⁆ ∈ commutator S :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [h, Subgroup.mem_bot] at this
    exact absurd (commutatorElement_eq_one_iff_mul_comm.1 this) hgs
  · exact h

lemma G_perfect : commutator (S × S) = ⊤ := by
  have h : commutator (S × S) = (commutator S).prod (commutator S) := by
    rw [commutator_def, commutator_def, ← Subgroup.top_prod_top,
      Subgroup.commutator_prod_prod]
  rw [h, S_perfect, Subgroup.top_prod_top]

instance : IsPretransitive (S × S) Pt := by
  refine ⟨fun x y => ⟨(y.val * x.val⁻¹, 1), ?_⟩⟩
  show (⟨y.val * x.val⁻¹ * x.val * 1⁻¹⟩ : Pt) = y
  rw [inv_mul_cancel_right, inv_one, mul_one]

instance : Nontrivial Pt := by
  obtain ⟨g, s, h⟩ := S_noncomm
  exact ⟨⟨g⟩, ⟨s⟩, fun hh => h (by rw [Pt.mk.inj hh])⟩

lemma G_faithful : FaithfulSMul (S × S) Pt := by
  refine ⟨fun {a b} h => ?_⟩
  have h1 : ∀ x : S, a.1 * x * a.2⁻¹ = b.1 * x * b.2⁻¹ := fun x => Pt.mk.inj (h ⟨x⟩)
  set g := b.1⁻¹ * a.1 with hg
  set k := b.2⁻¹ * a.2 with hk
  have h2 : ∀ x : S, g * x = x * k := fun x => by
    have := congrArg (fun t => b.1⁻¹ * t * a.2) (h1 x)
    simpa [hg, hk, mul_assoc] using this
  have hgk : g = k := by simpa using h2 1
  have : g ∈ Subgroup.center S := Subgroup.mem_center_iff.2 fun x => by
    have := h2 x
    rw [← hgk] at this
    exact this.symm
  rw [S_center, Subgroup.mem_bot] at this
  have hk1 : k = 1 := hgk ▸ this
  exact Prod.ext (inv_mul_eq_one.1 this).symm (inv_mul_eq_one.1 hk1).symm

lemma D_coatom : IsCoatom D := by
  obtain ⟨g0, s0, hgs⟩ := S_noncomm
  have hg0 : g0 ≠ 1 := by
    rintro rfl
    simp at hgs
  refine ⟨fun h => ?_, fun H hH => ?_⟩
  · have : ((g0, 1) : S × S) ∈ D := h ▸ Subgroup.mem_top _
    exact hg0 ((mem_D _).1 this)
  · let M : Subgroup S := H.comap (MonoidHom.inl S S)
    have hDH : ∀ s : S, ((s, s) : S × S) ∈ H := fun s => hH.le ((mem_D _).2 rfl)
    have hM : M.Normal := by
      refine ⟨fun g hg s => ?_⟩
      have := H.mul_mem (H.mul_mem (hDH s) (show ((g, 1) : S × S) ∈ H from hg))
        (H.inv_mem (hDH s))
      simpa [M, Subgroup.mem_comap] using this
    obtain ⟨x, hxH, hxD⟩ := SetLike.exists_of_lt hH
    have hx : x.1 * x.2⁻¹ ∈ M := by
      have := H.mul_mem hxH (H.inv_mem (hDH x.2))
      have e1 : x * (x.2, x.2)⁻¹ = (x.1 * x.2⁻¹, 1) := by ext <;> simp
      rw [e1] at this
      exact this
    have hMtop : M = ⊤ := by
      rcases Subgroup.Normal.eq_bot_or_eq_top M with h | h
      · rw [h, Subgroup.mem_bot, mul_inv_eq_one] at hx
        exact absurd ((mem_D _).2 hx) hxD
      · exact h
    rw [eq_top_iff]
    intro y _
    have h1 : ((y.1 * y.2⁻¹, 1) : S × S) ∈ H := by
      have : y.1 * y.2⁻¹ ∈ M := hMtop ▸ Subgroup.mem_top _
      exact this
    have := H.mul_mem h1 (hDH y.2)
    have e2 : ((y.1 * y.2⁻¹, 1) : S × S) * (y.2, y.2) = y := by ext <;> simp
    rwa [e2] at this

lemma G_primitive : IsPreprimitive (S × S) Pt :=
  (isCoatom_stabilizer_iff_preprimitive (S × S) e).1 D_coatom

lemma D_not_normal : ¬ D.Normal := by
  intro h
  obtain ⟨g, s, hgs⟩ := S_noncomm
  have := h.conj_mem (s, s) ((mem_D _).2 rfl) (g, 1)
  rw [mem_D] at this
  simp at this
  exact hgs (mul_inv_eq_iff_eq_mul.1 this)

lemma D_normalClosure : Subgroup.normalClosure (D : Set (S × S)) = ⊤ := by
  rcases D_coatom.le_iff.1 (Subgroup.le_normalClosure (H := D)) with h | h
  · exact h
  · exact absurd (h ▸ Subgroup.normalClosure_normal) D_not_normal

/-- The subgroup `N = S × {e}`. -/
def N : Subgroup (S × S) := (⊤ : Subgroup S).prod ⊥

instance N_normal : N.Normal := by unfold N; infer_instance

lemma mem_N (g : S × S) : g ∈ N ↔ g.2 = 1 := by
  simp [N, Subgroup.mem_prod]

lemma card_S : Nat.card S = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

lemma card_N : Nat.card N = 60 := by
  rw [← card_S]
  refine Nat.card_congr ⟨fun n => n.1.1, fun s => ⟨(s, 1), (mem_N _).2 rfl⟩, fun n => ?_,
    fun s => rfl⟩
  exact Subtype.ext (Prod.ext rfl ((mem_N _).1 n.2).symm)

lemma N_ne_bot : N ≠ ⊥ := fun h => by
  have := card_N
  rw [h, Subgroup.card_bot] at this
  exact absurd this (by norm_num)

lemma N_ne_top : N ≠ ⊤ := fun h => by
  obtain ⟨g, s, hgs⟩ := S_noncomm
  have : ((1, g) : S × S) ∈ N := h ▸ Subgroup.mem_top _
  rw [mem_N] at this
  simp at this
  subst this
  simp at hgs

lemma G_not_simple : ¬ IsSimpleGroup (S × S) := fun _ =>
  (Subgroup.Normal.eq_bot_or_eq_top N).elim N_ne_bot N_ne_top

lemma N_transitive : ∀ x y : Pt, ∃ n ∈ N, n • x = y := fun x y => by
  refine ⟨(y.val * x.val⁻¹, 1), (mem_N _).2 rfl, ?_⟩
  show (⟨y.val * x.val⁻¹ * x.val * 1⁻¹⟩ : Pt) = y
  rw [inv_mul_cancel_right, inv_one, mul_one]

/-- grp.linear.false-iwasawa-without-generation.witness -/
theorem iwasawaWithoutGeneration :
    commutator (S × S) = ⊤ ∧ FaithfulSMul (S × S) Pt ∧ IsPretransitive (S × S) Pt ∧
    IsPreprimitive (S × S) Pt ∧ (∀ g : S × S, g ∈ stabilizer (S × S) e ↔ g.1 = g.2) ∧
    IsCoatom (stabilizer (S × S) e) ∧
    ((⊥ : Subgroup (S × S)) ≤ stabilizer (S × S) e ∧
      ((⊥ : Subgroup (S × S)).subgroupOf (stabilizer (S × S) e)).Normal ∧
      IsMulCommutative (⊥ : Subgroup (S × S))) ∧
    (N.Normal ∧ Nat.card N = 60 ∧ Nat.card (S × S) = 3600 ∧ ¬ IsSimpleGroup (S × S)) ∧
    ((∀ x y : Pt, ∃ n ∈ N, n • x = y) ∧
      (∀ g : S × S, ∃ n ∈ N, ∃ d ∈ stabilizer (S × S) e, g = n * d) ∧
      (N ⊔ ⊥).Normal ∧ Subgroup.normalClosure ((⊥ : Subgroup (S × S)) : Set (S × S)) = ⊥ ∧
      N ⊔ ⊥ ≠ ⊤) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X] [Nontrivial X], commutator G = ⊤ →
      FaithfulSMul G X → IsPreprimitive G X → ∀ x : X, ∀ A : Subgroup G,
      A ≤ stabilizer G x → (A.subgroupOf (stabilizer G x)).Normal → IsMulCommutative A →
      IsSimpleGroup G) := by
  have hb : ((⊥ : Subgroup (S × S)).subgroupOf D).Normal := by
    rw [Subgroup.bot_subgroupOf]; infer_instance
  have hc : IsMulCommutative (⊥ : Subgroup (S × S)) :=
    ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  refine ⟨G_perfect, G_faithful, inferInstance, G_primitive, mem_D, D_coatom,
    ⟨bot_le, hb, hc⟩,
    ⟨N_normal, card_N, by rw [Nat.card_prod, card_S], G_not_simple⟩,
    ⟨N_transitive, fun g => ?_, ?_, ?_, ?_⟩, fun h => ?_⟩
  · refine ⟨(g.1 * g.2⁻¹, 1), (mem_N _).2 rfl, (g.2, g.2), (mem_D _).2 rfl, ?_⟩
    ext <;> simp
  · rw [sup_bot_eq]; exact N_normal
  · exact le_bot_iff.1 (Subgroup.normalClosure_le_normal (by simp))
  · rw [sup_bot_eq]; exact N_ne_top
  · exact G_not_simple (h (S × S) Pt G_perfect G_faithful G_primitive e ⊥ bot_le hb
      hc)

lemma S_not_solvable : ¬ Group.IsSolvable S := by
  intro h
  have := IsSimpleGroup.comm_iff_isSolvable.2 h
  obtain ⟨g, s, hgs⟩ := S_noncomm
  exact hgs (this g s)

def diagEquiv : S ≃* D where
  toFun s := ⟨(s, s), (mem_D _).2 rfl⟩
  invFun d := d.1.1
  left_inv _ := rfl
  right_inv d := Subtype.ext (Prod.ext rfl ((mem_D _).1 d.2))
  map_mul' _ _ := rfl

noncomputable def quotEquiv : (S × S) ⧸ N ≃* S :=
  (QuotientGroup.quotientMulEquivOfEq (show N = (MonoidHom.snd S S).ker by
      ext g; rw [mem_N, MonoidHom.mem_ker]; rfl)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd S S)
      (fun s => ⟨(1, s), rfl⟩))

/-- grp.linear.false-iwasawa-with-any-normal-subgroup.witness -/
theorem iwasawaAnyNormalSubgroup :
    commutator (S × S) = ⊤ ∧ FaithfulSMul (S × S) Pt ∧ IsPreprimitive (S × S) Pt ∧
    (D = stabilizer (S × S) e ∧ (D.subgroupOf (stabilizer (S × S) e)).Normal ∧
      IsCoatom D ∧ D ≤ Subgroup.normalClosure (D : Set (S × S)) ∧ ¬ D.Normal ∧
      (∀ g s : S, g * s ≠ s * g →
        ((g, 1) * (s, s) * (g, 1)⁻¹ : S × S) = (g * s * g⁻¹, s) ∧
        ((g * s * g⁻¹, s) : S × S) ∉ D) ∧
      Subgroup.normalClosure (D : Set (S × S)) = ⊤) ∧
    ¬ IsSimpleGroup (S × S) ∧
    (N.Normal ∧ (∀ g : S × S, ∃ n ∈ N, ∃ d ∈ D, g = n * d) ∧
      Nonempty ((S × S) ⧸ N ≃* S) ∧ Nonempty (D ⧸ N.subgroupOf D ≃* S) ∧
      (∃ a b : (S × S) ⧸ N, a * b ≠ b * a) ∧ ¬ commutator (S × S) ≤ N ∧
      Nonempty (D ≃* S) ∧ ¬ Group.IsSolvable D) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X] [Nontrivial X], commutator G = ⊤ →
      FaithfulSMul G X → IsPreprimitive G X → ∀ x : X, ∀ A : Subgroup G,
      A ≤ stabilizer G x → (A.subgroupOf (stabilizer G x)).Normal →
      Subgroup.normalClosure (A : Set G) = ⊤ → IsSimpleGroup G) := by
  have hn : (D.subgroupOf (stabilizer (S × S) e)).Normal := by
    change (D.subgroupOf D).Normal
    rw [Subgroup.subgroupOf_self]; infer_instance
  have hker : N.subgroupOf D = ⊥ := by
    rw [eq_bot_iff]
    intro d hd
    rw [Subgroup.mem_subgroupOf, mem_N] at hd
    rw [Subgroup.mem_bot]
    exact Subtype.ext (Prod.ext (((mem_D _).1 d.2).trans hd) hd)
  refine ⟨G_perfect, G_faithful, G_primitive,
    ⟨rfl, hn, D_coatom, Subgroup.le_normalClosure, D_not_normal, fun g s h => ⟨?_, ?_⟩,
      D_normalClosure⟩, G_not_simple,
    ⟨N_normal, fun g => ?_, ⟨quotEquiv⟩,
      ⟨((QuotientGroup.quotientMulEquivOfEq hker).trans
        (QuotientGroup.quotientBot (G := D))).trans diagEquiv.symm⟩,
      ?_, ?_, ⟨diagEquiv.symm⟩, ?_⟩, fun H => ?_⟩
  · ext <;> simp
  · rw [mem_D]
    exact fun hh => h (mul_inv_eq_iff_eq_mul.1 hh)
  · refine ⟨(g.1 * g.2⁻¹, 1), (mem_N _).2 rfl, (g.2, g.2), (mem_D _).2 rfl, ?_⟩
    ext <;> simp
  · obtain ⟨g, s, hgs⟩ := S_noncomm
    refine ⟨quotEquiv.symm g, quotEquiv.symm s, fun h => hgs ?_⟩
    simpa using congrArg quotEquiv h
  · rw [G_perfect, top_le_iff]; exact N_ne_top
  · intro h
    exact S_not_solvable (Group.isSolvable_of_surjective (f := diagEquiv.symm.toMonoidHom)
      diagEquiv.symm.surjective)
  · exact G_not_simple (H (S × S) Pt G_perfect G_faithful G_primitive e D le_rfl hn
      D_normalClosure)

/-! ### `-1` in the kernel of reduction modulo 2 -/

/-- grp.linear.false-kernel-modulo-two-torsion-free.witness -/
theorem kernelModTwoHasTorsion (n : ℕ) (hn : 1 ≤ n) :
    let f : GL (Fin n) ℤ →* GL (Fin n) (ZMod 2) :=
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 2))
    (-1 : GL (Fin n) ℤ) ∈ f.ker ∧ orderOf (-1 : GL (Fin n) ℤ) = 2 ∧
      (-1 : GL (Fin n) ℤ) ≠ 1 ∧
      ¬ ∀ g ∈ f.ker, IsOfFinOrder g → g = 1 := by
  intro f
  have i0 : Fin n := ⟨0, hn⟩
  have ne : (-1 : GL (Fin n) ℤ) ≠ 1 := fun h => by
    have := congrArg (fun g : GL (Fin n) ℤ => (g : Matrix (Fin n) (Fin n) ℤ) i0 i0) h
    simp at this
  have mem : (-1 : GL (Fin n) ℤ) ∈ f.ker := by
    rw [MonoidHom.mem_ker]
    ext i j
    have h2 : (-1 : ZMod 2) = 1 := by decide
    by_cases h : i = j
    · subst h; simp [f, Matrix.GeneralLinearGroup.map_apply, h2]
    · simp [f, Matrix.GeneralLinearGroup.map_apply, h]
  have ord : orderOf (-1 : GL (Fin n) ℤ) = 2 :=
    orderOf_eq_prime (by rw [neg_one_sq]) ne
  refine ⟨mem, ord, ne, fun h => ne (h _ mem ?_)⟩
  exact orderOf_pos_iff.1 (by rw [ord]; norm_num)

/-! ### The fold of the plane -/

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def fold (x : Plane) : Plane := !₂[x 0, |x 1|]

/-- grp.linear.false-length-preserving-map-is-orthogonal.witness -/
theorem foldPreservesLength :
    let e2 : Plane := !₂[0, 1]
    fold 0 = 0 ∧ (∀ x, ‖fold x‖ = ‖x‖) ∧ fold e2 = e2 ∧ fold (-e2) = e2 ∧
    ¬ Function.Injective fold ∧ ¬ Isometry fold ∧
    dist (fold e2) (fold (-e2)) = 0 ∧ dist e2 (-e2) = 2 ∧
    (∀ x y : Plane, inner ℝ x y = (‖x‖ ^ 2 + ‖y‖ ^ 2 - dist x y ^ 2) / 2) ∧
    (¬ ∃ A ∈ orthogonalGroup (Fin 2) ℝ, ∀ x, fold x = toEuclideanLin A x) ∧
    (¬ ∀ f : Plane → Plane, f 0 = 0 → (∀ x, ‖f x‖ = ‖x‖) →
      ∃ A ∈ orthogonalGroup (Fin 2) ℝ, ∀ x, f x = toEuclideanLin A x) := by
  intro e2
  have h0 : fold 0 = 0 := by
    ext i; fin_cases i <;> simp [fold]
  have hn : ∀ x, ‖fold x‖ = ‖x‖ := fun x => by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, fold]
  have h1 : fold e2 = e2 := by
    ext i; fin_cases i <;> simp [fold, e2]
  have h2 : fold (-e2) = e2 := by
    ext i; fin_cases i <;> simp [fold, e2]
  have ne : e2 ≠ -e2 := fun h => by
    have := congrArg (fun v : Plane => v 1) h
    simp [e2] at this
    norm_num at this
  have ni : ¬ Function.Injective fold := fun h => ne (h (h1.trans h2.symm))
  have d2 : dist e2 (-e2) = 2 := by
    have : ‖e2‖ = 1 := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, e2]
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, this]
    norm_num
  have no : ¬ ∃ A ∈ orthogonalGroup (Fin 2) ℝ, ∀ x, fold x = toEuclideanLin A x := by
    rintro ⟨A, -, hA⟩
    have a := hA (-e2)
    rw [h2, map_neg, ← hA e2, h1] at a
    exact ne a
  refine ⟨h0, hn, h1, h2, ni, fun h => ni h.injective, by rw [h1, h2, dist_self], d2,
    fun x y => ?_, no, fun h => no (h fold h0 hn)⟩
  rw [dist_eq_norm, norm_sub_sq_real]
  ring

/-! ### `SL₂(𝔽₅)` on the non-zero vectors -/

abbrev G5 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

def E12 (b : ZMod 5) : G5 := ⟨!![1, b; 0, 1], by simp [det_fin_two]⟩
def E21 (b : ZMod 5) : G5 := ⟨!![1, 0; b, 1], by simp [det_fin_two]⟩
def W : G5 := ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩
def Di (a b : ZMod 5) (h : a * b = 1) : G5 := ⟨!![a, 0; 0, b], by simp [det_fin_two, h]⟩

lemma conj_E12 (b : ZMod 5) : W * E12 (-b) * W⁻¹ = E21 b := by
  revert b; decide

lemma comm_E12 (b : ZMod 5) : ⁅Di 2 3 (by decide), E12 (2 * b)⁆ = E12 b := by
  revert b; decide

lemma comm_E21 (b : ZMod 5) : ⁅Di 3 2 (by decide), E21 (2 * b)⁆ = E21 b := by
  revert b; decide

lemma E12_zpow (b : ZMod 5) (n : ℕ) : E21 b ^ n = E21 (n * b) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    decide
  | succ n ih =>
    rw [pow_succ, ih]
    have : ∀ x y : ZMod 5, E21 x * E21 y = E21 (x + y) := by decide
    rw [this]
    push_cast
    ring_nf

lemma decomp (g : G5) (h : g 1 0 ≠ 0) :
    g = E12 ((g 0 0 - 1) / g 1 0) * E21 (g 1 0) * E12 ((g 1 1 - 1) / g 1 0) := by
  have hd := g.det_coe
  rw [det_fin_two] at hd
  apply Subtype.ext
  change (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) =
    !![1, (g 0 0 - 1) / g 1 0; 0, 1] * !![1, 0; g 1 0, 1] * !![1, (g 1 1 - 1) / g 1 0; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
    try ring
  linear_combination -hd

lemma gen (H : Subgroup G5) (h12 : ∀ b, E12 b ∈ H) (h21 : ∀ b, E21 b ∈ H) : H = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have key : ∀ g : G5, g 1 0 ≠ 0 → g ∈ H := fun g hg => by
    rw [decomp g hg]
    exact H.mul_mem (H.mul_mem (h12 _) (h21 _)) (h12 _)
  by_cases h : g 1 0 = 0
  · have : (g * E21 1) 1 0 ≠ 0 := by
      have hd := g.det_coe
      rw [det_fin_two, h, mul_zero, sub_zero] at hd
      have e1 : (g * E21 1) 1 0 = g 1 1 := by
        change ((g : Matrix (Fin 2) (Fin 2) (ZMod 5)) * (E21 1 : Matrix (Fin 2) (Fin 2) (ZMod 5))) 1 0 = _
        simp [E21, Matrix.mul_apply, Fin.sum_univ_two, h]
      rw [e1]
      intro h0
      rw [h0, mul_zero] at hd
      exact zero_ne_one hd
    have := H.mul_mem (key _ this) (H.inv_mem (h21 1))
    simpa using this
  · exact key g h

abbrev V := {v : Fin 2 → ZMod 5 // v ≠ 0}

instance : MulAction G5 V where
  smul g v := ⟨(g : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ v.1, fun h => v.2 (by
    have := congrArg (fun w => ((g⁻¹ : G5) : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ w) h
    simp only [mulVec_mulVec, mulVec_zero] at this
    rwa [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      one_mulVec] at this)⟩
  one_smul v := Subtype.ext (by
    change ((1 : G5) : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ v.1 = v.1
    rw [Matrix.SpecialLinearGroup.coe_one, one_mulVec])
  mul_smul g h v := Subtype.ext (by
    change ((g * h : G5) : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ v.1 = _
    rw [Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec]
    rfl)

def e1 : V := ⟨![1, 0], by decide⟩

def negI : G5 := ⟨!![-1, 0; 0, -1], by simp [det_fin_two]⟩

lemma stab_e1 (g : G5) : g ∈ stabilizer G5 e1 ↔ ∃ b, g = E12 b := by
  rw [mem_stabilizer_iff]
  revert g; decide

lemma e1_trans (v : V) : ∃ g : G5, g • e1 = v := by
  obtain ⟨v, hv⟩ := v
  have key : ∀ a c : ZMod 5, ![a, c] ≠ 0 → ∃ b d : ZMod 5, a * d - b * c = 1 := by decide
  have hv' : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  obtain ⟨b, d, h⟩ := key (v 0) (v 1) (hv' ▸ hv)
  refine ⟨⟨!![v 0, b; v 1, d], by rw [det_fin_two_of]; exact h⟩, Subtype.ext ?_⟩
  change !![v 0, b; v 1, d] *ᵥ ![1, 0] = v
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

instance : IsPretransitive G5 V := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨g, hg⟩ := e1_trans x
  obtain ⟨h, hh⟩ := e1_trans y
  exact ⟨h * g⁻¹, by rw [mul_smul, ← hg, inv_smul_smul, hh]⟩

lemma G5_faithful : FaithfulSMul G5 V := by
  refine ⟨fun {a b} h => ?_⟩
  have h1 := congrArg Subtype.val (h e1)
  have h2 := congrArg Subtype.val (h ⟨![0, 1], by decide⟩)
  change (a : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ ![1, 0] =
    (b : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ ![1, 0] at h1
  change (a : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ ![0, 1] =
    (b : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ ![0, 1] at h2
  apply Subtype.ext
  ext i j
  fin_cases j
  · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 i
  · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h2 i

lemma stab_closure : Subgroup.normalClosure (stabilizer G5 e1 : Set G5) = ⊤ := by
  have h12 : ∀ b, E12 b ∈ Subgroup.normalClosure (stabilizer G5 e1 : Set G5) := fun b =>
    Subgroup.le_normalClosure ((stab_e1 _).2 ⟨b, rfl⟩)
  refine gen _ h12 (fun b => ?_)
  rw [← conj_E12]
  exact Subgroup.normalClosure_normal.conj_mem _ (h12 _) W

lemma G5_perfect : commutator G5 = ⊤ := by
  refine gen _ (fun b => ?_) (fun b => ?_)
  · rw [← comm_E12]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · rw [← comm_E21]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- `{I, -I}`. -/
def Z2 : Subgroup G5 := Subgroup.zpowers negI

lemma mem_Z2 (g : G5) : g ∈ Z2 ↔ g = 1 ∨ g = negI := by
  have o : orderOf negI = 2 := orderOf_eq_prime (by decide) (by decide)
  constructor
  · rintro ⟨k, rfl⟩
    change negI ^ k = 1 ∨ negI ^ k = negI
    rw [← zpow_mod_orderOf, o]
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · left; rw [Nat.cast_ofNat, h, zpow_zero]
    · right; rw [Nat.cast_ofNat, h, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

instance Z2_normal : Z2.Normal := by
  refine ⟨fun n hn g => ?_⟩
  have c : g * negI * g⁻¹ = negI := by
    have : ∀ g : G5, g * negI = negI * g := by decide
    rw [this, mul_inv_cancel_right]
  rcases (mem_Z2 _).1 hn with rfl | rfl
  · simp [one_mem]
  · rw [c]; exact hn

lemma card_Z2 : Nat.card Z2 = 2 := by
  rw [Z2, Nat.card_zpowers]
  exact orderOf_eq_prime (by decide) (by decide)

lemma G5_not_simple : ¬ IsSimpleGroup G5 := by
  intro _
  rcases Subgroup.Normal.eq_bot_or_eq_top Z2 with h | h
  · have := card_Z2
    rw [h, Subgroup.card_bot] at this
    exact absurd this (by norm_num)
  · have : E12 1 ∈ Z2 := h ▸ Subgroup.mem_top _
    rw [mem_Z2] at this
    revert this; decide

lemma orbit_Z2 (v w : V) : w ∈ orbit Z2 v ↔ w.1 = v.1 ∨ w.1 = -v.1 := by
  have h1 : ((1 : G5) • v).1 = v.1 := by rw [one_smul]
  have h2 : (negI • v).1 = -v.1 := by
    change !![-1, 0; 0, -1] *ᵥ v.1 = -v.1
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    change (g • v).1 = _ ∨ (g • v).1 = _
    rcases (mem_Z2 g).1 hg with rfl | rfl
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h | h)
    · exact ⟨⟨1, one_mem _⟩, Subtype.ext (h1.trans h.symm)⟩
    · exact ⟨⟨negI, (mem_Z2 _).2 (Or.inr rfl)⟩, Subtype.ext (h2.trans h.symm)⟩

/-- The non-zero multiples of `v`. -/
def Line (v : V) : Set V := {w | ∃ c : ZMod 5, c ≠ 0 ∧ w.1 = c • v.1}

lemma line_block (v : V) : IsBlock G5 (Line v) := by
  rw [isBlock_iff_smul_eq_of_nonempty]
  rintro g ⟨x, ⟨y, ⟨c, hc, hy⟩, rfl⟩, ⟨d, hd, hx⟩⟩
  change (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ y.1 = d • v.1 at hx
  rw [hy, mulVec_smul] at hx
  have hg : (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ v.1 = (c⁻¹ * d) • v.1 := by
    rw [mul_smul, ← hx, inv_smul_smul₀ hc]
  have hk : c⁻¹ * d ≠ 0 := mul_ne_zero (inv_ne_zero hc) hd
  ext w
  constructor
  · rintro ⟨z, ⟨a, ha, hz⟩, rfl⟩
    refine ⟨a * (c⁻¹ * d), mul_ne_zero ha hk, ?_⟩
    change (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ z.1 = _
    rw [hz, mulVec_smul, hg, smul_smul]
  · rintro ⟨a, ha, hw⟩
    have hz : (a * (c⁻¹ * d)⁻¹) • v.1 ≠ 0 :=
      smul_ne_zero (mul_ne_zero ha (inv_ne_zero hk)) v.2
    refine ⟨⟨_, hz⟩, ⟨_, mul_ne_zero ha (inv_ne_zero hk), rfl⟩, Subtype.ext ?_⟩
    change (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ ((a * (c⁻¹ * d)⁻¹) • v.1) = w.1
    rw [mulVec_smul, hg, smul_smul, inv_mul_cancel_right₀ hk, hw]

/-- The stabiliser of the line through `e₁`: the upper triangular matrices. -/
def Bor : Subgroup G5 where
  carrier := {g | g 1 0 = 0}
  one_mem' := by change (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0 = 0; simp
  mul_mem' := fun {a b} ha hb => by
    change (a : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0 = 0 at ha
    change (b : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0 = 0 at hb
    change ((a : Matrix (Fin 2) (Fin 2) (ZMod 5)) * (b : Matrix (Fin 2) (Fin 2) (ZMod 5))) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  inv_mem' := fun {a} ha => by
    change (a : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0 = 0 at ha
    change ((a⁻¹ : G5) : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0 = 0
    rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
    simp [ha]

instance : DecidablePred (· ∈ Bor) := fun g => inferInstanceAs (Decidable (g 1 0 = 0))

lemma Bor_coatom : IsCoatom Bor := by
  refine ⟨fun h => ?_, fun H hH => ?_⟩
  · have : E21 1 ∈ Bor := h ▸ Subgroup.mem_top _
    change (1 : ZMod 5) = 0 at this
    exact one_ne_zero this
  · obtain ⟨g, hgH, hg⟩ := SetLike.exists_of_lt hH
    change g 1 0 ≠ 0 at hg
    have h12 : ∀ b, E12 b ∈ H := fun b => hH.le (show (0 : ZMod 5) = 0 from rfl)
    have hc : E21 (g 1 0) ∈ H := by
      have e : E21 (g 1 0) = (E12 ((g 0 0 - 1) / g 1 0))⁻¹ * g *
          (E12 ((g 1 1 - 1) / g 1 0))⁻¹ := by
        have := decomp g hg
        rw [eq_mul_inv_iff_mul_eq, eq_inv_mul_iff_mul_eq, ← mul_assoc]
        exact this.symm
      rw [e]
      exact H.mul_mem (H.mul_mem (H.inv_mem (h12 _)) hgH) (H.inv_mem (h12 _))
    refine gen H h12 (fun b => ?_)
    have key : ∀ c : ZMod 5, c ≠ 0 → ∀ b : ZMod 5, ∃ n : Fin 5, ((n : ℕ) : ZMod 5) * c = b := by
      decide
    obtain ⟨n, hn⟩ := key _ hg b
    have := H.pow_mem hc n
    rwa [E12_zpow, hn] at this

open scoped LinearAlgebra.Projectivization in
lemma P1_preprimitive : IsPreprimitive G5 (ℙ (ZMod 5) (Fin 2 → ZMod 5)) := by
  have he : (![1, 0] : Fin 2 → ZMod 5) ≠ 0 := by decide
  let p : ℙ (ZMod 5) (Fin 2 → ZMod 5) := Projectivization.mk _ ![1, 0] he
  have smul_mk' : ∀ (g : G5) (v : Fin 2 → ZMod 5) (hv : v ≠ 0),
      ∃ h : (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ v ≠ 0,
        g • Projectivization.mk (ZMod 5) v hv = Projectivization.mk _ _ h := by
    intro g v hv
    have h : (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ v ≠ 0 := (g • (⟨v, hv⟩ : V)).2
    refine ⟨h, ?_⟩
    rw [Projectivization.smul_mk]
    rfl
  have htr : IsPretransitive G5 (ℙ (ZMod 5) (Fin 2 → ZMod 5)) := by
    have from_p : ∀ q : ℙ (ZMod 5) (Fin 2 → ZMod 5), ∃ g : G5, g • p = q := by
      intro q
      induction q using Projectivization.ind with
      | _ v hv =>
        obtain ⟨g, hg⟩ := e1_trans ⟨v, hv⟩
        refine ⟨g, ?_⟩
        obtain ⟨h, hh⟩ := smul_mk' g ![1, 0] he
        rw [hh]
        congr 1
        exact congrArg Subtype.val hg
    refine ⟨fun a b => ?_⟩
    obtain ⟨g, hg⟩ := from_p a
    obtain ⟨h, hh⟩ := from_p b
    exact ⟨h * g⁻¹, by rw [mul_smul, ← hg, inv_smul_smul, hh]⟩
  have hnt : Nontrivial (ℙ (ZMod 5) (Fin 2 → ZMod 5)) := by
    refine ⟨p, Projectivization.mk _ ![0, 1] (by decide), fun h => ?_⟩
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ he (by decide)).1 h
    have := congrFun ha 0
    simp at this
  have hs : stabilizer G5 p = Bor := by
    ext g
    rw [mem_stabilizer_iff]
    obtain ⟨h, hh⟩ := smul_mk' g ![1, 0] he
    change g • Projectivization.mk (ZMod 5) ![1, 0] he = _ ↔ g 1 0 = 0
    rw [hh, Projectivization.mk_eq_mk_iff']
    have key : ∀ g : G5, (∃ a : ZMod 5, a • (![1, 0] : Fin 2 → ZMod 5) =
        (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ ![1, 0]) ↔ g 1 0 = 0 := by decide
    exact key g
  exact (isCoatom_stabilizer_iff_preprimitive G5 p).1 (hs ▸ Bor_coatom)

/-- grp.linear.false-iwasawa-without-primitive.witness -/
theorem iwasawaWithoutPrimitive :
    Nat.card V = 24 ∧ FaithfulSMul G5 V ∧ IsPretransitive G5 V ∧
    (∀ g : G5, g ∈ stabilizer G5 e1 ↔ ∃ b, g = E12 b) ∧
    IsMulCommutative (stabilizer G5 e1) ∧
    ((stabilizer G5 e1).subgroupOf (stabilizer G5 e1)).Normal ∧
    Subgroup.normalClosure (stabilizer G5 e1 : Set G5) = ⊤ ∧ commutator G5 = ⊤ ∧
    (Z2.Normal ∧ Nat.card Z2 = 2 ∧ (∀ g, g ∈ Z2 ↔ g = 1 ∨ g = negI) ∧ ¬ IsSimpleGroup G5) ∧
    (¬ Z2 ≤ ⊥ ∧ ¬ IsPretransitive Z2 V ∧
      (∀ v w : V, w ∈ orbit Z2 v ↔ w.1 = v.1 ∨ w.1 = -v.1) ∧
      (∀ v : V, Nat.card (orbit Z2 v) = 2) ∧ Nat.card (orbitRel.Quotient Z2 V) = 12 ∧
      (∀ v : V, IsBlock G5 (orbit Z2 v))) ∧
    (∀ v : V, IsBlock G5 (Line v) ∧ Nat.card (Line v) = 4 ∧ orbit Z2 v ⊂ Line v) ∧
    (Nat.card (stabilizer G5 e1) = 5 ∧ Nat.card Bor = 20 ∧ stabilizer G5 e1 < Bor ∧
      ¬ IsCoatom (stabilizer G5 e1) ∧ ¬ IsPreprimitive G5 V) ∧
    IsPreprimitive G5 (Projectivization (ZMod 5) (Fin 2 → ZMod 5)) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X] [Nontrivial X], commutator G = ⊤ →
      FaithfulSMul G X → IsPretransitive G X → ∀ x : X, ∀ A : Subgroup G,
      A ≤ stabilizer G x → (A.subgroupOf (stabilizer G x)).Normal → IsMulCommutative A →
      Subgroup.normalClosure (A : Set G) = ⊤ → IsSimpleGroup G) := by
  have hcomm : IsMulCommutative (stabilizer G5 e1) := by
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨x, hx⟩ := (stab_e1 _).1 a.2
    obtain ⟨y, hy⟩ := (stab_e1 _).1 b.2
    apply Subtype.ext
    change a.1 * b.1 = b.1 * a.1
    rw [hx, hy]
    have : ∀ x y : ZMod 5, E12 x * E12 y = E12 y * E12 x := by decide
    exact this x y
  have hnorm : ((stabilizer G5 e1).subgroupOf (stabilizer G5 e1)).Normal := by
    rw [Subgroup.subgroupOf_self]; infer_instance
  have hle : stabilizer G5 e1 < Bor := by
    refine SetLike.lt_iff_le_and_exists.2 ⟨fun g hg => ?_, Di 4 4 (by decide), ?_, ?_⟩
    · obtain ⟨b, rfl⟩ := (stab_e1 _).1 hg
      exact rfl
    · exact rfl
    · rw [stab_e1]
      decide
  have nc : ¬ IsCoatom (stabilizer G5 e1) := fun h =>
    Bor_coatom.1 (h.2 _ hle)
  have nt : ¬ IsPretransitive Z2 V := fun h => by
    obtain ⟨g, hg⟩ := exists_smul_eq Z2 e1 ⟨![0, 1], by decide⟩
    have := (orbit_Z2 e1 _).1 (hg ▸ mem_orbit e1 g)
    revert this; decide
  have horb : ∀ v : V, Nat.card (orbit Z2 v) = 2 := fun v => by
    classical
    rw [Nat.card_congr (Equiv.subtypeEquivRight (orbit_Z2 v)), Nat.card_eq_fintype_card]
    revert v; decide
  have hq : Nat.card (orbitRel.Quotient Z2 V) = 12 := by
    have h := Nat.card_congr (selfEquivSigmaOrbits Z2 V)
    have hV : Nat.card V = 24 := by rw [Nat.card_eq_fintype_card]; decide
    have : Finite (orbitRel.Quotient Z2 V) := Quotient.finite _
    have := Fintype.ofFinite (orbitRel.Quotient Z2 V)
    rw [Nat.card_sigma, hV] at h
    simp only [horb, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
    rw [Nat.card_eq_fintype_card]
    omega
  refine ⟨by rw [Nat.card_eq_fintype_card]; decide, G5_faithful, inferInstance, stab_e1, hcomm,
    hnorm, stab_closure, G5_perfect, ⟨Z2_normal, card_Z2, mem_Z2, G5_not_simple⟩,
    ⟨?_, nt, orbit_Z2, horb, hq, fun v => IsBlock.orbit_of_normal v⟩,
    fun v => ⟨line_block v, ?_, ?_⟩, ⟨?_, ?_, hle, nc, fun h => nc ?_⟩, P1_preprimitive, ?_⟩
  · intro h
    have := card_Z2
    rw [le_bot_iff.1 h, Subgroup.card_bot] at this
    exact absurd this (by norm_num)
  · classical
    have e : ∀ w : V, w ∈ Line v ↔ ∃ c : ZMod 5, c ≠ 0 ∧ w.1 = c • v.1 := fun w => Iff.rfl
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
    clear e
    revert v; decide
  · constructor
    · intro w hw
      rcases (orbit_Z2 v w).1 hw with h | h
      · exact ⟨1, one_ne_zero, by rw [one_smul]; exact h⟩
      · exact ⟨-1, by decide, by rw [neg_one_smul]; exact h⟩
    · intro h
      have key : ∀ v : V, ∃ w : V, w.1 = (2 : ZMod 5) • v.1 ∧ ¬ (w.1 = v.1 ∨ w.1 = -v.1) := by
        decide
      obtain ⟨w, hw, hn⟩ := key v
      exact hn ((orbit_Z2 v w).1 (h ⟨2, by decide, hw⟩))
  · classical
    rw [Nat.card_congr (Equiv.subtypeEquivRight stab_e1), Nat.card_eq_fintype_card]
    decide
  · rw [Nat.card_eq_fintype_card]; decide
  · have : Nontrivial V := ⟨e1, ⟨![0, 1], by decide⟩, by decide⟩
    exact (isCoatom_stabilizer_iff_preprimitive G5 e1).2 h
  · intro h
    have : Nontrivial V := ⟨e1, ⟨![0, 1], by decide⟩, by decide⟩
    exact G5_not_simple (h G5 V G5_perfect G5_faithful inferInstance e1 _ le_rfl hnorm hcomm
      stab_closure)

/-! ### `GL₂(𝔽₄)` and `A₅ × C₂` -/

/-- grp.linear.false-lifting-without-perfect.witness -/
theorem liftingWithoutPerfect :
    (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], Fintype.card K = 4 →
      let Z := Subgroup.center (GL (Fin 2) K)
      let N : Subgroup (GL (Fin 2) K) :=
        (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin 2) K →* GL (Fin 2) K).range
      Nat.card (GL (Fin 2) K) = 180 ∧ Nat.card Z = 3 ∧ IsSimpleGroup (GL (Fin 2) K ⧸ Z) ∧
        N.Normal ∧ Nat.card N = 60 ∧ ¬ N ≤ Z ∧ N ≠ ⊤ ∧ N ⊔ Z = ⊤ ∧ N ⊓ Z = ⊥ ∧
        Nonempty (N × Z ≃* GL (Fin 2) K) ∧ commutator (GL (Fin 2) K) = ⁅N, N⁆ ∧
        commutator (GL (Fin 2) K) = N ∧ commutator (GL (Fin 2) K) ≠ ⊤) ∧
    (let H := S × Multiplicative (ZMod 2)
     let Z : Subgroup H := (⊥ : Subgroup S).prod ⊤
     let M : Subgroup H := (⊤ : Subgroup S).prod ⊥
     Z ≤ Subgroup.center H ∧ (∃ _ : Z.Normal, IsSimpleGroup (H ⧸ Z)) ∧ M.Normal ∧
       ¬ M ≤ Z ∧ M ≠ ⊤) ∧
    (¬ ∀ (G : Type) [Group G] (Z : Subgroup G) [Z.Normal], Z ≤ Subgroup.center G →
      IsSimpleGroup (G ⧸ Z) → ∀ N : Subgroup G, N.Normal → N ≤ Z ∨ N = ⊤) := by
  have second : (let H := S × Multiplicative (ZMod 2)
     let Z : Subgroup H := (⊥ : Subgroup S).prod ⊤
     let M : Subgroup H := (⊤ : Subgroup S).prod ⊥
     Z ≤ Subgroup.center H ∧ (∃ _ : Z.Normal, IsSimpleGroup (H ⧸ Z)) ∧ M.Normal ∧
       ¬ M ≤ Z ∧ M ≠ ⊤) := by
    intro H Z M
    have hZ : Z.Normal := by dsimp only [Z]; infer_instance
    have hk : Z = (MonoidHom.fst S (Multiplicative (ZMod 2))).ker := by
      ext x; simp [Z, Subgroup.mem_prod, MonoidHom.mem_ker]
    have q : H ⧸ Z ≃* S := (QuotientGroup.quotientMulEquivOfEq hk).trans
      (QuotientGroup.quotientKerEquivOfSurjective
        (MonoidHom.fst S (Multiplicative (ZMod 2))) (fun s => ⟨(s, 1), rfl⟩))
    have : Nontrivial (H ⧸ Z) := q.toEquiv.nontrivial
    refine ⟨?_, ⟨hZ, IsSimpleGroup.isSimpleGroup_of_surjective q.symm.toMonoidHom
      q.symm.surjective⟩, by dsimp only [M]; infer_instance, ?_, ?_⟩
    · intro x hx
      rw [Subgroup.mem_center_iff]
      intro y
      have h1 : x.1 = 1 := Subgroup.mem_bot.1 (Subgroup.mem_prod.1 hx).1
      refine Prod.ext ?_ (mul_comm _ _)
      change y.1 * x.1 = x.1 * y.1
      rw [h1, mul_one, one_mul]
    · intro h
      obtain ⟨g, s, hgs⟩ := S_noncomm
      have : ((g, 1) : H) ∈ Z := h (Subgroup.mem_prod.2 ⟨Subgroup.mem_top _, Subgroup.mem_bot.2 rfl⟩)
      have h1 : g = 1 := Subgroup.mem_bot.1 (Subgroup.mem_prod.1 this).1
      subst h1
      simp at hgs
    · intro h
      have : ((1, Multiplicative.ofAdd 1) : H) ∈ M := h ▸ Subgroup.mem_top _
      have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
        Subgroup.mem_bot.1 (Subgroup.mem_prod.1 this).2
      revert h1; decide
  refine ⟨?_, second, fun h => ?_⟩
  swap
  · obtain ⟨_, ⟨hZn, hs⟩, hM, h1, h2⟩ := second
    exact (h _ _ (by assumption) hs _ hM).elim h1 h2
  intro K _ _ _ hK Z N
  have hchar : ringChar K = 2 := FiniteField.even_card_iff_char_two.2 (by rw [hK])
  have : CharP K 2 := ringChar.of_eq hchar
  have sq1 : ∀ c : K, c ^ 2 = 1 → c = 1 := fun c hc =>
    CharTwo.sq_injective (R := K) (by simpa using hc)
  have hZ : Z = (GeneralLinearGroup.scalar (Fin 2)).range :=
    GeneralLinearGroup.center_eq_range_scalar
  have scal : ∀ c : Kˣ, ((GeneralLinearGroup.scalar (Fin 2) c : GL (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) = Matrix.scalar (Fin 2) (c : K) := fun c => rfl
  have dscal : ∀ c : K, (Matrix.scalar (Fin 2) c).det = c ^ 2 := fun c => by
    rw [Matrix.scalar_apply, det_diagonal]; simp
  have hNZ : N ⊓ Z = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨s, rfl⟩, hx⟩
    rw [hZ] at hx
    obtain ⟨c, hc⟩ := hx
    have h1 := congrArg (fun g : GL (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K).det) hc
    simp only [scal, dscal] at h1
    have h2 : (c : K) = 1 := sq1 _ (h1.trans s.det_coe)
    have h3 : c = 1 := Units.ext h2
    rw [Subgroup.mem_bot, ← hc, h3, map_one]
  have hsup : ∀ g : GL (Fin 2) K, ∃ n ∈ N, ∃ z ∈ Z, n * z = g := by
    intro g
    obtain ⟨c, hc⟩ := FiniteField.isSquare_of_char_two hchar
      ((GeneralLinearGroup.det g : Kˣ) : K)
    have hc0 : c ≠ 0 := fun h => (GeneralLinearGroup.det g).ne_zero (by rw [hc, h, mul_zero])
    let u : Kˣ := Units.mk0 c hc0
    let z : GL (Fin 2) K := GeneralLinearGroup.scalar (Fin 2) u
    have hz : z ∈ Z := by rw [hZ]; exact ⟨u, rfl⟩
    have dz : GeneralLinearGroup.det z = GeneralLinearGroup.det g := by
      apply Units.ext
      change (Matrix.scalar (Fin 2) c).det = _
      rw [dscal, sq, ← hc]
    have d1 : GeneralLinearGroup.det (g * z⁻¹) = 1 := by
      rw [map_mul, map_inv, dz, mul_inv_cancel]
    have d2 : ((g * z⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det = 1 :=
      congrArg Units.val d1
    refine ⟨g * z⁻¹, ⟨⟨_, d2⟩, Units.ext rfl⟩, z, hz, inv_mul_cancel_right g z⟩
  have comm : ∀ (n : N) (z : Z), Commute (N.subtype n) (Z.subtype z) := fun n z =>
    Subgroup.mem_center_iff.1 z.2 n.1
  let φ : N × Z →* GL (Fin 2) K := MonoidHom.noncommCoprod N.subtype Z.subtype comm
  have φinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨n, z⟩ h
    have h' : (n : GL (Fin 2) K) * z = 1 := h
    have hn : (n : GL (Fin 2) K) ∈ N ⊓ Z :=
      ⟨n.2, by rw [eq_inv_of_mul_eq_one_left h']; exact Z.inv_mem z.2⟩
    rw [hNZ, Subgroup.mem_bot] at hn
    rw [hn, one_mul] at h'
    exact Subgroup.mem_bot.2 (Prod.ext (Subtype.ext hn) (Subtype.ext h'))
  have φsurj : Function.Surjective φ := fun g => by
    obtain ⟨n, hn, z, hz, h⟩ := hsup g
    exact ⟨(⟨n, hn⟩, ⟨z, hz⟩), h⟩
  let e : N × Z ≃* GL (Fin 2) K := MulEquiv.ofBijective φ ⟨φinj, φsurj⟩
  have cG : Nat.card (GL (Fin 2) K) = 180 := by
    rw [card_GL_field, hK]; simp [Fin.prod_univ_two]
  have cZ : Nat.card Z = 3 := by
    have inj : Function.Injective (GeneralLinearGroup.scalar (R := K) (Fin 2)) := fun a b h => by
      apply Units.ext
      have := congrArg (fun g : GL (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K) 0 0) h
      simpa [scal] using this
    rw [hZ, ← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, Nat.card_units,
      Nat.card_eq_fintype_card, hK]
  have cN : Nat.card N = 60 := by
    have := Nat.card_congr e.toEquiv
    rw [Nat.card_prod, cZ, cG] at this
    omega
  have Nker : N = (GeneralLinearGroup.det : GL (Fin 2) K →* Kˣ).ker := by
    ext g
    constructor
    · rintro ⟨s, rfl⟩
      exact Units.ext s.det_coe
    · intro h
      have d2 : (g : Matrix (Fin 2) (Fin 2) K).det = 1 := congrArg Units.val h
      exact ⟨⟨_, d2⟩, Units.ext rfl⟩
  have Nn : N.Normal := by rw [Nker]; infer_instance
  have N1 : N ≠ ⊤ := fun h => by
    have := cN
    rw [h, Subgroup.card_top, cG] at this
    exact absurd this (by norm_num)
  have N2 : ¬ N ≤ Z := fun h => by
    rw [inf_eq_left.2 h] at hNZ
    have := cN
    rw [hNZ, Subgroup.card_bot] at this
    exact absurd this (by norm_num)
  have Ztop : N ⊔ Z = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨n, hn, z, hz, h⟩ := hsup g
    exact h ▸ Subgroup.mul_mem_sup hn hz
  obtain ⟨a, ha, ha2⟩ : ∃ a : K, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
    by_contra h
    push Not at h
    have : ∀ a : K, a = 0 ∨ a = 1 := fun a => by
      by_cases ha : a = 0
      · exact Or.inl ha
      · exact Or.inr (sq1 _ (h a ha))
    have hsub : (Finset.univ : Finset K) ⊆ {0, 1} := fun a _ => by simpa using this a
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Finset.card_univ, hK] at this
    omega
  have perf : commutator (Matrix.SpecialLinearGroup (Fin 2) K) = ⊤ := SL2.commutator_eq_top ha ha2
  have NN : ⁅N, N⁆ = N := by
    change ⁅(Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin 2) K →* GL (Fin 2) K).range,
      (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin 2) K →* GL (Fin 2) K).range⁆ = _
    rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, ← commutator_def, perf]
    exact (MonoidHom.range_eq_map _).symm
  have G' : commutator (GL (Fin 2) K) = N := by
    apply le_antisymm
    · rw [Nker]
      exact Group.Abelianization.commutator_le_ker _
    · rw [← NN, commutator_def]
      exact Subgroup.commutator_mono le_top le_top
  have cSL : Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨r, hr, h⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hx
    have r1 : r = 1 := sq1 r (by simpa using hr)
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    rw [← h, r1, map_one, Matrix.SpecialLinearGroup.coe_one]
  have simpleSL : IsSimpleGroup (Matrix.SpecialLinearGroup (Fin 2) K) := by
    have hp : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) :=
      Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [Nat.card_eq_fintype_card, hK])
    have q : Matrix.SpecialLinearGroup (Fin 2) K ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) K :=
      (QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq cSL.symm)
    have : Nontrivial (Matrix.SpecialLinearGroup (Fin 2) K) := q.toEquiv.nontrivial
    exact IsSimpleGroup.isSimpleGroup_of_surjective q.symm.toMonoidHom q.symm.surjective
  have Zn : Z.Normal := inferInstanceAs (Subgroup.center (GL (Fin 2) K)).Normal
  have simpleQ : IsSimpleGroup (GL (Fin 2) K ⧸ Z) := by
    let ψ : Matrix.SpecialLinearGroup (Fin 2) K →* GL (Fin 2) K ⧸ Z :=
      (QuotientGroup.mk' Z).comp Matrix.SpecialLinearGroup.toGL
    have inj : Function.Injective ψ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro s hs
      have hz : Matrix.SpecialLinearGroup.toGL s ∈ Z := (QuotientGroup.eq_one_iff _).1 hs
      have : Matrix.SpecialLinearGroup.toGL s ∈ N ⊓ Z := ⟨⟨s, rfl⟩, hz⟩
      rw [hNZ, Subgroup.mem_bot] at this
      rw [Subgroup.mem_bot]
      exact Matrix.SpecialLinearGroup.toGL_injective (this.trans (map_one _).symm)
    have surj : Function.Surjective ψ := fun x => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z x
      obtain ⟨n, ⟨s, rfl⟩, z, hz, h⟩ := hsup g
      refine ⟨s, ?_⟩
      have z1 : (QuotientGroup.mk' Z) z = 1 := (QuotientGroup.eq_one_iff _).2 hz
      rw [← h, map_mul, z1, mul_one]
      rfl
    let q := MulEquiv.ofBijective ψ ⟨inj, surj⟩
    have : Nontrivial (GL (Fin 2) K ⧸ Z) := q.symm.toEquiv.nontrivial
    exact IsSimpleGroup.isSimpleGroup_of_surjective q.toMonoidHom q.surjective
  exact ⟨cG, cZ, simpleQ, Nn, cN, N2, N1, Ztop, hNZ, ⟨e⟩, by rw [G', NN], G', G' ▸ N1⟩

/-! ### No `LU` decomposition of the swap -/

/-- grp.linear.false-lu-decomposition.witness -/
theorem swapHasNoLU (K : Type*) [Field K] :
    let s : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]
    s.det ≠ 0 ∧ IsUnit s ∧
    (∀ L U : Matrix (Fin 2) (Fin 2) K, L 0 1 = 0 → U 1 0 = 0 → s = L * U →
      (∀ i, L i i ≠ 0) ∧ (∀ i, U i i ≠ 0) ∧ (L * U) 0 0 = L 0 0 * U 0 0 ∧
        L 0 0 * U 0 0 ≠ 0) ∧
    (¬ ∃ L U : Matrix (Fin 2) (Fin 2) K, L 0 1 = 0 ∧ U 1 0 = 0 ∧ s = L * U) ∧
    (¬ ∀ g : Matrix (Fin 2) (Fin 2) K, IsUnit g → ∃ L U : Matrix (Fin 2) (Fin 2) K,
      L 0 1 = 0 ∧ U 1 0 = 0 ∧ g = L * U) := by
  intro s
  have hd : s.det ≠ 0 := by simp [s, det_fin_two]
  have hu : IsUnit s := (Matrix.isUnit_iff_isUnit_det s).2 (isUnit_iff_ne_zero.2 hd)
  have h00 : ∀ L U : Matrix (Fin 2) (Fin 2) K, L 0 1 = 0 → (L * U) 0 0 = L 0 0 * U 0 0 :=
    fun L U h => by simp [Matrix.mul_apply, Fin.sum_univ_two, h]
  have diag : ∀ L U : Matrix (Fin 2) (Fin 2) K, L 0 1 = 0 → U 1 0 = 0 → s = L * U →
      (∀ i, L i i ≠ 0) ∧ (∀ i, U i i ≠ 0) := by
    intro L U hL hU h
    have := congrArg det h
    rw [det_mul, det_fin_two L, det_fin_two U, hL, hU] at this
    simp only [zero_mul, mul_zero, sub_zero] at this
    rw [this] at hd
    obtain ⟨a, b⟩ := mul_ne_zero_iff.1 hd
    obtain ⟨a0, a1⟩ := mul_ne_zero_iff.1 a
    obtain ⟨b0, b1⟩ := mul_ne_zero_iff.1 b
    exact ⟨Fin.forall_fin_two.2 ⟨a0, a1⟩, Fin.forall_fin_two.2 ⟨b0, b1⟩⟩
  have no : ¬ ∃ L U : Matrix (Fin 2) (Fin 2) K, L 0 1 = 0 ∧ U 1 0 = 0 ∧ s = L * U := by
    rintro ⟨L, U, hL, hU, h⟩
    obtain ⟨a, b⟩ := diag L U hL hU h
    have : (L * U) 0 0 = 0 := by rw [← h]; simp [s]
    rw [h00 L U hL] at this
    exact mul_ne_zero (a 0) (b 0) this
  refine ⟨hd, hu, fun L U hL hU h => ?_, no, fun h => no (h s hu)⟩
  obtain ⟨a, b⟩ := diag L U hL hU h
  exact ⟨a, b, h00 L U hL, mul_ne_zero (a 0) (b 0)⟩

end Arche.Lessons.Sol.L4.B9
